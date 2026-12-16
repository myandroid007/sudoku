/**
 * app.js — UI layer for the sudoku.wang replica.
 * Handles board rendering, input (mouse + keyboard), notes, undo, hint,
 * timer, mistakes, overlays and localStorage persistence.
 *
 * Depends on sudoku-engine.js (window.SudokuEngine).
 */
(function () {
  'use strict';

  var engine = window.SudokuEngine;
  if (!engine) throw new Error('sudoku-engine.js must load before app.js');

  var SIZE = 9;
  var MAX_MISTAKES = 3;
  var STORAGE_KEY = 'sudoku-replica:game:v1';
  var LEVELS_KEY = 'sudoku-replica:levels:v1';
  var DAILY_KEY = 'sudoku-replica:daily:v1';
  var MAX_HISTORY = 200;

  var PEERS = Array.from({ length: 81 }, function (_, i) { return engine.peersOf(i); });

  /* ------------------------------ DOM refs ------------------------------ */
  function $(id) { return document.getElementById(id); }

  var dom = {
    board: $('board'),
    numpad: $('numpad'),
    select: $('difficulty-select'),

    mistakesStat: $('stat-mistakes'),
    mistakesCount: $('mistakes-count'),
    timer: $('timer'),
    btnPause: $('btn-pause'),

    btnUndo: $('btn-undo'),
    btnErase: $('btn-erase'),
    btnNotes: $('btn-notes'),
    btnHint: $('btn-hint'),

    levelNum: $('level-num'),
    winTitle: $('win-title'),

    overlayLoading: $('overlay-loading'),
    overlayPause: $('overlay-pause'),
    overlayWin: $('overlay-win'),
    overlayOver: $('overlay-over'),

    btnResume: $('btn-resume'),
    winDifficulty: $('win-difficulty'),
    winTime: $('win-time'),
    winMistakes: $('win-mistakes'),
    btnWinNew: $('btn-win-new'),
    btnWinClose: $('btn-win-close'),
    btnRetry: $('btn-retry'),
    btnOverNew: $('btn-over-new'),

    modalDifficulty: $('modal-difficulty'),
    difficultyGrid: $('difficulty-grid'),
    btnDifficultyClose: $('btn-difficulty-close'),

    btnHeaderNew: $('btnHeaderNew'),
    burger: $('btnBurger'),
    nav: document.querySelector('.main-nav'),

    navPlay: $('navPlay'),
    navDaily: $('navDaily'),

    dailyBadge: $('daily-badge'),
    dailyBadgeDate: $('daily-badge-date'),
    levelBadge: document.querySelector('.level-badge'),

    dailyDifficulty: $('daily-difficulty'),
    btnPlayDaily: $('btn-play-daily'),
    dailyStatus: $('daily-status'),
    streakCurrent: $('streak-current'),
    streakCurrentLabel: $('streak-current-label'),
    streakBest: $('streak-best'),
    streakTotal: $('streak-total'),
    calPrev: $('cal-prev'),
    calNext: $('cal-next'),
    calMonth: $('cal-month'),
    calGrid: $('cal-grid')
  };

  /* ------------------------------ state ------------------------------ */
  var state = null;
  /** Level number per difficulty — each difficulty keeps its own endless counter. */
  var levels = { easy: 1, medium: 1, hard: 1, expert: 1, master: 1, extreme: 1 };
  var cellEls = [];
  var valueEls = [];
  var noteEls = [];          // noteEls[i] -> array of 9 spans
  var noteCache = new Array(81).fill(-1);
  var padEls = [];
  var padCountEls = [];
  var tickerId = null;

  function boxOf(row, col) { return ((row / 3) | 0) * 3 + ((col / 3) | 0); }

  function freshState(game) {
    return {
      difficulty: game.difficulty,
      level: game.level || 1,
      daily: game.daily || null,   // 'YYYY-MM-DD' when this is a daily puzzle
      solution: game.solution.slice(),
      values: game.puzzle.slice(),
      notes: new Array(81).fill(0),
      given: game.puzzle.map(function (v) { return v ? 1 : 0; }),
      selected: -1,
      notesMode: false,
      mistakes: 0,
      hintsUsed: 0,
      elapsedMs: 0,
      startedAt: null,
      paused: false,
      finished: false,
      history: []
    };
  }

  /* ------------------------------ helpers ------------------------------ */
  function toggleClass(node, cls, on) {
    if (!node) return;
    if (!!on) node.classList.add(cls);
    else node.classList.remove(cls);
  }

  function showOverlay(node) { if (node) node.hidden = false; }
  function hideOverlay(node) { if (node) node.hidden = true; }

  function hideAllOverlays() {
    hideOverlay(dom.overlayLoading);
    hideOverlay(dom.overlayPause);
    hideOverlay(dom.overlayWin);
    hideOverlay(dom.overlayOver);
  }

  function formatTime(ms) {
    var total = Math.floor(ms / 1000);
    var m = Math.floor(total / 60);
    var s = total % 60;
    if (m > 99) m = 99;
    return (m < 10 ? '0' : '') + m + ':' + (s < 10 ? '0' : '') + s;
  }

  function elapsed() {
    if (!state) return 0;
    return state.elapsedMs + (state.startedAt ? Date.now() - state.startedAt : 0);
  }

  function countOf(digit) {
    var n = 0;
    for (var i = 0; i < 81; i++) if (state.values[i] === digit) n++;
    return n;
  }

  /* ------------------------------ daily puzzle ------------------------------ */
  /**
   * A daily puzzle is derived from its date: same date + same difficulty always
   * produces the same grid, so every player gets the identical puzzle that day.
   */
  function dateKey(date) {
    var y = date.getFullYear();
    var m = date.getMonth() + 1;
    var d = date.getDate();
    return y + '-' + (m < 10 ? '0' : '') + m + '-' + (d < 10 ? '0' : '') + d;
  }

  function keyToDate(key) {
    var parts = /^(\d{4})-(\d{2})-(\d{2})$/.exec(key || '');
    if (!parts) return null;
    var d = new Date(Number(parts[1]), Number(parts[2]) - 1, Number(parts[3]));
    return isNaN(d.getTime()) ? null : d;
  }

  function todayKey() { return dateKey(new Date()); }

  function addDays(date, n) {
    var d = new Date(date.getFullYear(), date.getMonth(), date.getDate());
    d.setDate(d.getDate() + n);
    return d;
  }

  /** FNV-1a — turns the date string into a stable 32-bit seed. */
  function hashString(str) {
    var h = 0x811c9dc5;
    for (var i = 0; i < str.length; i++) {
      h ^= str.charCodeAt(i);
      h = (h + ((h << 1) + (h << 4) + (h << 7) + (h << 8) + (h << 24))) >>> 0;
    }
    return h >>> 0;
  }

  /** mulberry32 — small deterministic PRNG so a date always yields one puzzle. */
  function seededRandom(seed) {
    var a = seed >>> 0;
    return function () {
      a = (a + 0x6d2b79f5) >>> 0;
      var t = a;
      t = Math.imul(t ^ (t >>> 15), t | 1);
      t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }

  function dailyRand(key, difficulty) {
    return seededRandom(hashString('sudoku-daily|' + key + '|' + difficulty));
  }

  /* --- solved-day records: { 'YYYY-MM-DD': { difficulty, timeMs, mistakes } } --- */
  function loadDaily() {
    var raw;
    try { raw = localStorage.getItem(DAILY_KEY); } catch (e) { return {}; }
    if (!raw) return {};
    var data;
    try { data = JSON.parse(raw); } catch (e) { return {}; }
    if (!data || typeof data !== 'object') return {};

    var out = {};
    Object.keys(data).forEach(function (key) {
      var rec = data[key];
      if (!keyToDate(key) || !rec || typeof rec !== 'object') return; // drop junk
      out[key] = {
        difficulty: engine.difficulties[rec.difficulty] ? rec.difficulty : 'hard',
        timeMs: typeof rec.timeMs === 'number' && rec.timeMs >= 0 ? rec.timeMs : 0,
        mistakes: typeof rec.mistakes === 'number' && rec.mistakes >= 0 ? Math.floor(rec.mistakes) : 0
      };
    });
    return out;
  }

  function saveDaily(records) {
    try { localStorage.setItem(DAILY_KEY, JSON.stringify(records)); } catch (e) { /* ignore */ }
  }

  function recordDaily(key, difficulty, timeMs, mistakes) {
    var records = loadDaily();
    var prev = records[key];
    // keep the faster solve if the day is replayed at another difficulty
    if (prev && prev.timeMs > 0 && prev.timeMs <= timeMs) return false;
    records[key] = { difficulty: difficulty, timeMs: timeMs, mistakes: mistakes };
    saveDaily(records);
    return true;
  }

  /** Consecutive solved days ending today (or yesterday — the day isn't over yet). */
  function currentStreak(records) {
    var cursor = new Date();
    var streak = 0;
    if (!records[dateKey(cursor)]) cursor = addDays(cursor, -1);
    while (records[dateKey(cursor)]) {
      streak++;
      cursor = addDays(cursor, -1);
    }
    return streak;
  }

  function bestStreak(records) {
    var keys = Object.keys(records).map(keyToDate).filter(Boolean).sort(function (a, b) { return a - b; });
    var best = 0;
    var run = 0;
    var prev = null;
    for (var i = 0; i < keys.length; i++) {
      var day = keys[i];
      run = (prev && Math.round((day - prev) / 86400000) === 1) ? run + 1 : 1;
      if (run > best) best = run;
      prev = day;
    }
    return best;
  }

  var MONTH_NAMES = ['January', 'February', 'March', 'April', 'May', 'June',
    'July', 'August', 'September', 'October', 'November', 'December'];
  var MONTH_SHORT = ['Jan', 'Feb', 'Mar', 'Apr', 'May', 'Jun',
    'Jul', 'Aug', 'Sep', 'Oct', 'Nov', 'Dec'];

  /** '2026-11-01' -> 'Nov 1' */
  function shortDate(key) {
    var date = keyToDate(key);
    if (!date) return '';
    return MONTH_SHORT[date.getMonth()] + ' ' + date.getDate();
  }

  var calCursor = null;   // first day of the displayed month

  function renderDailyStats() {
    var records = loadDaily();
    var streak = currentStreak(records);
    var best = bestStreak(records);

    dom.streakCurrent.textContent = String(streak);
    dom.streakBest.textContent = String(Math.max(best, streak));
    dom.streakTotal.textContent = String(Object.keys(records).length);

    var done = !!records[todayKey()];
    dom.dailyStatus.textContent = done
      ? 'Today’s puzzle is solved. Come back tomorrow for a new one.'
      : 'Today’s puzzle is waiting for you.';
    toggleClass(dom.dailyStatus, 'is-done', done);
    dom.btnPlayDaily.textContent = done ? 'Play again' : 'Play today’s puzzle';
  }

  function renderCalendar() {
    if (!calCursor) calCursor = new Date(new Date().getFullYear(), new Date().getMonth(), 1);

    var year = calCursor.getFullYear();
    var month = calCursor.getMonth();
    dom.calMonth.textContent = MONTH_NAMES[month] + ' ' + year;

    var records = loadDaily();
    var today = todayKey();
    var first = new Date(year, month, 1);
    var daysInMonth = new Date(year, month + 1, 0).getDate();
    // Monday-first offset
    var lead = (first.getDay() + 6) % 7;

    var frag = document.createDocumentFragment();

    for (var b = 0; b < lead; b++) {
      var blank = document.createElement('div');
      blank.className = 'cal-day is-blank';
      blank.setAttribute('aria-hidden', 'true');
      frag.appendChild(blank);
    }

    for (var d = 1; d <= daysInMonth; d++) {
      var date = new Date(year, month, d);
      var key = dateKey(date);
      var isFuture = key > today;
      var isToday = key === today;
      var solved = !!records[key];

      var cell = document.createElement('button');
      cell.type = 'button';
      cell.className = 'cal-day';
      cell.dataset.key = key;
      cell.textContent = String(d);

      if (isToday) cell.classList.add('is-today');
      if (solved) cell.classList.add('is-solved');
      else if (isFuture) cell.classList.add('is-future');
      else if (!isToday) cell.classList.add('is-missed');

      if (isToday) {
        cell.classList.add('is-playable');
        cell.setAttribute('aria-label', solved
          ? 'Day ' + d + ', solved — play again'
          : 'Day ' + d + ', today — play the daily puzzle');
      } else {
        cell.disabled = true;
        cell.setAttribute('aria-label', 'Day ' + d + (solved ? ', solved' : isFuture ? ', upcoming' : ', missed'));
      }

      frag.appendChild(cell);
    }

    dom.calGrid.textContent = '';
    dom.calGrid.appendChild(frag);
  }

  function refreshDailyView() {
    renderDailyStats();
    renderCalendar();
  }

  function startDaily() {
    var key = todayKey();
    var difficulty = dom.dailyDifficulty.value;
    if (!engine.difficulties[difficulty]) difficulty = 'hard';

    setView('play');
    newGame(difficulty, { daily: key, rand: dailyRand(key, difficulty) });
  }

  /* ------------------------------ view switching ------------------------------ */
  var currentView = 'play';

  function setView(name) {
    currentView = name === 'daily' ? 'daily' : 'play';

    var views = document.querySelectorAll('[data-view]');
    for (var i = 0; i < views.length; i++) {
      views[i].hidden = views[i].dataset.view !== currentView;
    }

    toggleClass(dom.navPlay, 'is-active', currentView === 'play');
    toggleClass(dom.navDaily, 'is-active', currentView === 'daily');
    if (dom.nav) dom.nav.classList.remove('is-open');
    if (dom.burger) dom.burger.setAttribute('aria-expanded', 'false');

    if (currentView === 'daily') refreshDailyView();
  }

  /** Mirrors the nav to the hash so links, reloads and back/forward all agree. */
  function routeFromHash() {
    var hash = (window.location.hash || '').replace(/^#/, '');
    if (hash === 'daily') { setView('daily'); return true; }
    if (hash === 'about' || hash === 'how-to-play' || hash === 'tips') {
      setView('play');
      var target = document.getElementById(hash);
      if (target) target.scrollIntoView({ behavior: 'smooth', block: 'start' });
      return true;
    }
    return false;
  }

  /* ------------------------------ build UI ------------------------------ */
  function buildBoard() {
    var frag = document.createDocumentFragment();

    for (var i = 0; i < 81; i++) {
      var row = (i / SIZE) | 0;
      var col = i % SIZE;

      var cell = document.createElement('button');
      cell.type = 'button';
      cell.className = 'cell';
      cell.dataset.index = String(i);
      cell.dataset.row = String(row);
      cell.dataset.col = String(col);
      cell.setAttribute('role', 'gridcell');
      cell.tabIndex = -1;
      if (col % 3 === 2) cell.classList.add('is-box-right');
      if (row % 3 === 2) cell.classList.add('is-box-bottom');

      var value = document.createElement('span');
      value.className = 'cell-value';

      var notes = document.createElement('div');
      notes.className = 'cell-notes';
      var spans = [];
      for (var d = 1; d <= 9; d++) {
        var s = document.createElement('span');
        s.textContent = '';
        notes.appendChild(s);
        spans.push(s);
      }

      cell.appendChild(value);
      cell.appendChild(notes);
      frag.appendChild(cell);

      cellEls.push(cell);
      valueEls.push(value);
      noteEls.push(spans);
    }
    dom.board.appendChild(frag);
  }

  function buildNumpad() {
    var frag = document.createDocumentFragment();
    for (var d = 1; d <= 9; d++) {
      var btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'pad';
      btn.dataset.value = String(d);
      btn.setAttribute('aria-label', 'Place ' + d);

      var num = document.createElement('span');
      num.textContent = String(d);

      var count = document.createElement('span');
      count.className = 'pad-count';
      count.textContent = '9';

      btn.appendChild(num);
      btn.appendChild(count);
      frag.appendChild(btn);

      padEls.push(btn);
      padCountEls.push(count);
    }
    dom.numpad.appendChild(frag);
  }

  /* ------------------------------ render ------------------------------ */
  function renderNotes(i) {
    var mask = state.notes[i];
    var spans = noteEls[i];
    for (var d = 1; d <= 9; d++) {
      var on = (mask & (1 << d)) !== 0;
      var txt = on ? String(d) : '';
      if (spans[d - 1].textContent !== txt) spans[d - 1].textContent = txt;
    }
    noteCache[i] = mask;
  }

  function render() {
    if (!state) return;

    var sel = state.selected;
    var selVal = sel >= 0 ? state.values[sel] : 0;
    var selRow = sel >= 0 ? ((sel / SIZE) | 0) : -1;
    var selCol = sel >= 0 ? sel % SIZE : -1;
    var selBox = sel >= 0 ? boxOf(selRow, selCol) : -1;

    for (var i = 0; i < 81; i++) {
      var cell = cellEls[i];
      var row = (i / SIZE) | 0;
      var col = i % SIZE;
      var box = boxOf(row, col);
      var v = state.values[i];
      var isSelected = i === sel;

      var text = v ? String(v) : '';
      if (valueEls[i].textContent !== text) valueEls[i].textContent = text;

      if (noteCache[i] !== state.notes[i]) renderNotes(i);

      var isPeer = sel >= 0 && (row === selRow || col === selCol || box === selBox);
      var isSame = selVal !== 0 && v === selVal && i !== sel;
      var isError = v !== 0 && v !== state.solution[i];

      toggleClass(cell, 'is-given', state.given[i] === 1);
      toggleClass(cell, 'is-peer', isPeer && !isSelected);
      toggleClass(cell, 'is-same', isSame && !isSelected);
      toggleClass(cell, 'is-selected', isSelected);
      toggleClass(cell, 'is-error', isError);
      toggleClass(cell, 'has-value', v !== 0);

      cell.setAttribute(
        'aria-label',
        'Row ' + (row + 1) + ', column ' + (col + 1) + ', ' +
        (state.given[i] === 1 ? 'given ' : '') + (v ? v : 'empty') +
        (isError ? ', incorrect' : '')
      );

      if (isSelected) cell.tabIndex = 0;
      else if (cell.tabIndex === 0) cell.tabIndex = -1;
    }

    for (var d = 1; d <= 9; d++) {
      var left = SIZE - countOf(d);
      padCountEls[d - 1].textContent = left > 0 ? String(left) : '0';
      padEls[d - 1].disabled = left <= 0 || state.finished;
    }

    dom.btnUndo.disabled = state.history.length === 0 || state.finished;
    dom.btnHint.disabled = state.finished;
    dom.btnErase.disabled = sel < 0 || state.given[sel] === 1 || state.finished;
    toggleClass(dom.btnNotes, 'is-on', state.notesMode);
    dom.btnNotes.setAttribute('aria-pressed', state.notesMode ? 'true' : 'false');

    dom.timer.textContent = formatTime(elapsed());
    dom.mistakesCount.textContent = String(state.mistakes);
    dom.levelNum.textContent = String(state.level);
    toggleClass(dom.mistakesStat, 'is-danger', state.mistakes >= MAX_MISTAKES - 1);

    // a daily puzzle shows its date in the toolbar instead of a level number
    var isDaily = !!state.daily;
    if (dom.dailyBadge) {
      dom.dailyBadge.hidden = !isDaily;
      if (isDaily) dom.dailyBadgeDate.textContent = shortDate(state.daily);
    }
    if (dom.levelBadge) dom.levelBadge.hidden = isDaily;
  }

  /* ------------------------------ timer ------------------------------ */
  function startClock() {
    if (state.startedAt || state.paused || state.finished) return;
    state.startedAt = Date.now();
    if (tickerId === null) {
      tickerId = setInterval(function () {
        if (state && state.startedAt && !state.paused && !state.finished) {
          dom.timer.textContent = formatTime(elapsed());
        }
      }, 500);
    }
  }

  function stopClock() {
    if (state && state.startedAt) {
      state.elapsedMs += Date.now() - state.startedAt;
      state.startedAt = null;
    }
  }

  /* ------------------------------ persistence ------------------------------ */
  /** Level counters are stored separately so a new game can reuse them. */
  function loadLevels() {
    var raw;
    try { raw = localStorage.getItem(LEVELS_KEY); } catch (e) { return; }
    if (!raw) return;
    var data;
    try { data = JSON.parse(raw); } catch (e) { return; }
    if (!data || typeof data !== 'object') return;

    Object.keys(levels).forEach(function (key) {
      var n = data[key];
      if (typeof n === 'number' && isFinite(n) && n >= 1) levels[key] = Math.floor(n);
    });
  }

  function saveLevels() {
    try { localStorage.setItem(LEVELS_KEY, JSON.stringify(levels)); } catch (e) { /* ignore */ }
  }

  function save() {
    if (!state) return;
    try {
      localStorage.setItem(STORAGE_KEY, JSON.stringify({
        difficulty: state.difficulty,
        level: state.level,
        daily: state.daily,
        solution: state.solution,
        values: state.values,
        notes: state.notes,
        given: state.given,
        mistakes: state.mistakes,
        hintsUsed: state.hintsUsed,
        elapsedMs: elapsed(),
        finished: state.finished,
        notesMode: state.notesMode,
        selected: state.selected
      }));
    } catch (e) { /* storage unavailable (private mode) — ignore */ }
  }

  function load() {
    var raw;
    try { raw = localStorage.getItem(STORAGE_KEY); } catch (e) { return null; }
    if (!raw) return null;

    var data;
    try { data = JSON.parse(raw); } catch (e) { return null; }
    if (!data || !Array.isArray(data.solution) || data.solution.length !== 81) return null;
    if (!Array.isArray(data.values) || data.values.length !== 81) return null;
    if (!Array.isArray(data.given) || data.given.length !== 81) return null; // can't rebuild givens -> drop
    if (!Array.isArray(data.notes) || data.notes.length !== 81) return null;
    if (!engine.difficulties[data.difficulty]) return null;

    return {
      difficulty: data.difficulty,
      level: typeof data.level === 'number' && data.level >= 1 ? Math.floor(data.level) : 1,
      daily: typeof data.daily === 'string' && keyToDate(data.daily) ? data.daily : null,
      solution: data.solution,
      values: data.values,
      notes: data.notes,
      given: data.given,
      selected: typeof data.selected === 'number' ? data.selected : -1,
      notesMode: !!data.notesMode,
      mistakes: typeof data.mistakes === 'number' ? data.mistakes : 0,
      hintsUsed: typeof data.hintsUsed === 'number' ? data.hintsUsed : 0,
      elapsedMs: typeof data.elapsedMs === 'number' ? data.elapsedMs : 0,
      startedAt: null,
      paused: false,
      finished: !!data.finished,
      history: []
    };
  }

  function clearSaved() {
    try { localStorage.removeItem(STORAGE_KEY); } catch (e) { /* ignore */ }
  }

  /* ------------------------------ actions ------------------------------ */
  function pushHistory() {
    state.history.push({
      values: state.values.slice(),
      notes: state.notes.slice(),
      mistakes: state.mistakes
    });
    if (state.history.length > MAX_HISTORY) state.history.shift();
  }

  function selectCell(index) {
    if (index < 0 || index > 80) return;
    state.selected = index;
    render();
    save();
  }

  function animate(index) {
    var cell = cellEls[index];
    if (!cell) return;
    cell.classList.remove('pop');
    // force reflow so the animation restarts
    void cell.offsetWidth;
    cell.classList.add('pop');
  }

  function removeNotesFromPeers(index, digit) {
    var bit = ~(1 << digit);
    var peers = PEERS[index];
    for (var k = 0; k < peers.length; k++) {
      var j = peers[k];
      if (state.given[j] === 1 || state.values[j] !== 0) continue;
      if (state.notes[j] & (1 << digit)) state.notes[j] &= bit;
    }
  }

  function input(digit) {
    if (!state || state.finished || state.paused) return;
    var i = state.selected;

    // nothing selected -> put the number into the first empty cell (nice for keyboard flow)
    if (i < 0) {
      for (var k = 0; k < 81; k++) {
        if (state.given[k] === 0 && state.values[k] === 0) { i = k; break; }
      }
      if (i < 0) return;
      state.selected = i;
    }

    if (state.given[i] === 1) return;

    if (state.notesMode && state.values[i] === 0) {
      pushHistory();
      state.notes[i] ^= (1 << digit);
      animate(i);
      render();
      save();
      return;
    }

    if (state.values[i] === digit) { eraseCell(); return; } // press twice to clear

    pushHistory();
    state.values[i] = digit;
    state.notes[i] = 0;
    removeNotesFromPeers(i, digit);
    startClock();
    animate(i);

    if (digit !== state.solution[i]) {
      state.mistakes++;
      if (state.mistakes >= MAX_MISTAKES) {
        render();
        save();
        endGame(false);
        return;
      }
    }

    render();
    save();
    checkWin();
  }

  function eraseCell() {
    if (!state || state.finished || state.paused) return;
    var i = state.selected;
    if (i < 0 || state.given[i] === 1) return;
    if (state.values[i] === 0 && state.notes[i] === 0) return;

    pushHistory();
    state.values[i] = 0;
    state.notes[i] = 0;
    render();
    save();
  }

  function undo() {
    if (!state || state.finished || state.history.length === 0) return;
    var snap = state.history.pop();
    state.values = snap.values;
    state.notes = snap.notes;
    state.mistakes = snap.mistakes;
    render();
    save();
  }

  function hint() {
    if (!state || state.finished) return;

    var target = state.selected;
    if (target < 0 || state.given[target] === 1 || state.values[target] === state.solution[target]) {
      target = -1;
      for (var i = 0; i < 81; i++) {
        if (state.values[i] !== state.solution[i]) { target = i; break; }
      }
    }
    if (target < 0) return;

    pushHistory();
    state.selected = target;
    state.values[target] = state.solution[target];
    state.notes[target] = 0;
    state.hintsUsed++;
    removeNotesFromPeers(target, state.solution[target]);
    startClock();
    animate(target);
    render();
    save();
    checkWin();
  }

  function checkWin() {
    for (var i = 0; i < 81; i++) {
      if (state.values[i] !== state.solution[i]) return false;
    }
    endGame(true);
    return true;
  }

  function endGame(won) {
    state.finished = true;
    stopClock();
    render();
    save();

    if (won) {
      if (state.daily) {
        // a daily puzzle is not part of the endless level counters
        recordDaily(state.daily, state.difficulty, elapsed(), state.mistakes);
        var streak = currentStreak(loadDaily());
        dom.winTitle.textContent = 'Daily Sudoku solved!';
        dom.winDifficulty.textContent = engine.difficulties[state.difficulty].label +
          ' · streak ' + streak;
      } else {
        // finishing a level advances that difficulty's counter
        levels[state.difficulty] = state.level + 1;
        saveLevels();
        dom.winTitle.textContent = 'Level ' + state.level + ' solved!';
        dom.winDifficulty.textContent = engine.difficulties[state.difficulty].label;
      }
      dom.winTime.textContent = formatTime(elapsed());
      dom.winMistakes.textContent = String(state.mistakes);
      showOverlay(dom.overlayWin);
      var btn = dom.btnWinNew;
      if (btn) btn.focus();
    } else {
      showOverlay(dom.overlayOver);
      if (dom.btnRetry) dom.btnRetry.focus();
    }
  }

  function setPaused(paused) {
    if (!state || state.finished) return;
    state.paused = paused;
    if (paused) {
      stopClock();
      render();
      showOverlay(dom.overlayPause);
      toggleClass(dom.btnPause, 'is-on', true);
    } else {
      hideOverlay(dom.overlayPause);
      toggleClass(dom.btnPause, 'is-on', false);
      startClock();
      render();
    }
    save();
  }

  /* ------------------------------ game lifecycle ------------------------------ */
  /** @param {object} [opts] { daily: 'YYYY-MM-DD', rand: function } for daily puzzles */
  function newGame(difficulty, opts) {
    difficulty = engine.difficulties[difficulty] ? difficulty : 'easy';
    opts = opts || {};

    hideOverlay(dom.overlayWin);
    hideOverlay(dom.overlayOver);
    hideOverlay(dom.overlayPause);
    showOverlay(dom.overlayLoading);

    // yield once so the loading overlay can paint before the (fast) generation blocks
    setTimeout(function () {
      var game;
      try {
        game = opts.rand
          ? engine.generate(difficulty, opts.rand)
          : engine.generate(difficulty);
      } catch (e) {
        hideOverlay(dom.overlayLoading);
        return;
      }

      game.level = levels[difficulty] || 1;
      if (opts.daily) game.daily = opts.daily;
      state = freshState(game);
      noteCache.fill(-1);
      hideOverlay(dom.overlayLoading);
      toggleClass(dom.btnPause, 'is-on', false);
      dom.select.value = difficulty;
      startClock();
      render();
      save();
    }, 30);
  }

  function restartSamePuzzle() {
    if (!state) return;
    var curLevel = state.level; // retrying stays on the same level

    // keep only the original givens, everything else back to empty
    var puzzle = state.values.map(function (v, i) {
      return state.given[i] === 1 ? v : 0;
    });

    state = freshState({
      puzzle: puzzle,
      solution: state.solution,
      difficulty: state.difficulty,
      level: curLevel,
      daily: state.daily
    });

    noteCache.fill(-1);
    hideAllOverlays();
    toggleClass(dom.btnPause, 'is-on', false);
    startClock();
    render();
    save();
  }

  function openDifficultyModal() {
    var cards = dom.difficultyGrid.querySelectorAll('.diff-card');
    for (var i = 0; i < cards.length; i++) {
      var isCurrent = state && cards[i].dataset.diff === state.difficulty;
      toggleClass(cards[i], 'is-current', isCurrent);

      var chip = cards[i].querySelector('.diff-level');
      if (chip) chip.textContent = 'Level ' + levels[cards[i].dataset.diff];
    }
    showOverlay(dom.modalDifficulty);
    var first = cards[0];
    if (first) first.focus();
  }

  function closeDifficultyModal() {
    hideOverlay(dom.modalDifficulty);
    if (!state) newGame('easy');
  }

  function init() {
    loadLevels();
    buildBoard();
    buildNumpad();

    // --- delegates
    dom.board.addEventListener('click', function (e) {
      var cell = e.target.closest ? e.target.closest('.cell') : null;
      if (!cell) return;
      selectCell(Number(cell.dataset.index));
    });

    dom.numpad.addEventListener('click', function (e) {
      var pad = e.target.closest ? e.target.closest('.pad') : null;
      if (!pad || pad.disabled) return;
      input(Number(pad.dataset.value));
    });

    dom.btnUndo.addEventListener('click', undo);
    dom.btnErase.addEventListener('click', eraseCell);
    dom.btnHint.addEventListener('click', hint);
    dom.btnNotes.addEventListener('click', function () {
      state.notesMode = !state.notesMode;
      render();
      save();
    });

    dom.btnPause.addEventListener('click', function () {
      setPaused(!state.paused);
    });
    dom.btnResume.addEventListener('click', function () { setPaused(false); });

    dom.select.addEventListener('change', function () { newGame(dom.select.value); });
    dom.btnHeaderNew.addEventListener('click', openDifficultyModal);
    dom.btnWinNew.addEventListener('click', openDifficultyModal);
    dom.btnWinClose.addEventListener('click', function () { hideOverlay(dom.overlayWin); });
    dom.btnOverNew.addEventListener('click', openDifficultyModal);
    dom.btnRetry.addEventListener('click', restartSamePuzzle);
    dom.btnDifficultyClose.addEventListener('click', closeDifficultyModal);

    dom.difficultyGrid.addEventListener('click', function (e) {
      var card = e.target.closest ? e.target.closest('.diff-card') : null;
      if (!card) return;
      hideOverlay(dom.modalDifficulty);
      newGame(card.dataset.diff);
    });

    dom.modalDifficulty.addEventListener('click', function (e) {
      if (e.target === dom.modalDifficulty) closeDifficultyModal();
    });

    var navPlay = $('navPlay');
    if (navPlay) {
      navPlay.addEventListener('click', function () {
        setView('play');
        window.scrollTo({ top: 0, behavior: 'smooth' });
        if (!state) openDifficultyModal();
      });
    }

    // every link pointing at the daily view switches page instead of scrolling
    var dailyLinks = document.querySelectorAll('a[href="#daily"]');
    for (var l = 0; l < dailyLinks.length; l++) {
      dailyLinks[l].addEventListener('click', function (e) {
        e.preventDefault();
        setView('daily');
        window.scrollTo({ top: 0, behavior: 'smooth' });
        if (window.location.hash !== '#daily' && window.history.replaceState) {
          window.history.replaceState(null, '', '#daily');
        }
      });
    }

    if (dom.btnPlayDaily) dom.btnPlayDaily.addEventListener('click', startDaily);

    if (dom.calPrev) {
      dom.calPrev.addEventListener('click', function () {
        var base = calCursor || new Date();
        calCursor = new Date(base.getFullYear(), base.getMonth() - 1, 1);
        renderCalendar();
      });
    }
    if (dom.calNext) {
      dom.calNext.addEventListener('click', function () {
        var base = calCursor || new Date();
        calCursor = new Date(base.getFullYear(), base.getMonth() + 1, 1);
        renderCalendar();
      });
    }
    if (dom.calGrid) {
      dom.calGrid.addEventListener('click', function (e) {
        var cell = e.target.closest ? e.target.closest('.cal-day') : null;
        if (!cell || cell.disabled || !cell.classList.contains('is-playable')) return;
        startDaily();
      });
    }

    window.addEventListener('hashchange', routeFromHash);

    dom.burger.addEventListener('click', function () {
      var open = dom.nav.classList.toggle('is-open');
      dom.burger.setAttribute('aria-expanded', open ? 'true' : 'false');
    });

    // --- keyboard
    document.addEventListener('keydown', function (e) {
      if (currentView !== 'play') return;   // the daily page has no board to drive
      if (!state) return;
      if (!dom.modalDifficulty.hidden) return; // the modal owns the keyboard

      var tag = e.target && e.target.tagName;
      if (tag === 'INPUT' || tag === 'SELECT' || tag === 'TEXTAREA') return;

      if (e.key === 'Escape') {
        if (!dom.modalDifficulty.hidden) { closeDifficultyModal(); return; }
        if (!dom.overlayWin.hidden) { hideOverlay(dom.overlayWin); return; }
        return;
      }

      if ((e.ctrlKey || e.metaKey) && (e.key === 'z' || e.key === 'Z')) {
        e.preventDefault(); undo(); return;
      }

      if (e.key === 'p' || e.key === 'P') { setPaused(!state.paused); return; }

      if (e.key >= '1' && e.key <= '9') {
        e.preventDefault(); input(Number(e.key)); return;
      }
      if (e.key === '0' || e.key === 'Backspace' || e.key === 'Delete') {
        e.preventDefault(); eraseCell(); return;
      }
      if (e.key === 'n' || e.key === 'N') {
        e.preventDefault();
        state.notesMode = !state.notesMode;
        render(); save(); return;
      }
      if (e.key === 'h' || e.key === 'H') { e.preventDefault(); hint(); return; }

      var map = { ArrowUp: -9, ArrowDown: 9, ArrowLeft: -1, ArrowRight: 1 };
      if (map[e.key] !== undefined) {
        e.preventDefault();
        var cur = state.selected < 0 ? 0 : state.selected;
        var row = (cur / SIZE) | 0;
        var col = cur % SIZE;

        if (e.key === 'ArrowUp' || e.key === 'ArrowDown') row = (row + (map[e.key] / 9) + SIZE) % SIZE;
        else col = (col + map[e.key] + SIZE) % SIZE;

        selectCell(row * SIZE + col);
        cellEls[state.selected].focus();
      }
    });

    // save progress if the tab is closed mid-game
    window.addEventListener('beforeunload', save);

    // --- boot: honour the hash first, then resume a saved puzzle
    var routed = routeFromHash();
    if (!routed) setView('play');

    var saved = load();
    if (saved && saved.daily && saved.daily !== todayKey()) {
      saved = null;          // yesterday's daily expired at midnight
      clearSaved();
    }

    if (saved && saved.finished === false) {
      state = saved;
      noteCache.fill(-1);
      dom.select.value = state.difficulty;
      startClock(); // resumes ticking; elapsed time from the previous session is kept
      render();
    } else {
      clearSaved();
      if (!routed) openDifficultyModal();
    }
  }

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', init);
  } else {
    init();
  }
}());
