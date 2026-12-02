"use strict";
var is_fullscreen = false;
var fullscreen_scroll_y = 0;   // where the page was before fullscreen, restored afterwards
// Fullscreen for the game player. Uses the browser's Fullscreen API where it exists (computers, Android, iPad)
// and falls back to stretching the player over the page where it doesn't (iPhone, in-app browsers).
(function () {
	var css = document.createElement('style');
	css.textContent =
		'#game-player.fs-fallback{position:fixed!important;top:0;left:0;width:100vw!important;height:100vh!important;height:100dvh!important;min-height:0!important;z-index:2147483000!important;background:#000;display:block!important}' +
		'#game-player:fullscreen,#game-player.fs-fallback{width:100vw;height:100vh}' +
		'#game-player:-webkit-full-screen{width:100vw;height:100vh}' +
		'#game-player:fullscreen #mobile-back-button,#game-player:-webkit-full-screen #mobile-back-button,#game-player.fs-fallback #mobile-back-button{display:flex!important;z-index:2147483001}' +
		'body.fs-lock{overflow:hidden!important}';
	document.head.appendChild(css);
	function on_change() {
		var el = fullscreen_element();
		if (!el && is_fullscreen && !document.body.classList.contains('fs-lock')) is_fullscreen = false;   // left with Esc / back gesture
		if (!el && !is_fullscreen) restore_page_scroll();
		notify_game_fullscreen();
	}
	document.addEventListener('fullscreenchange', on_change);
	document.addEventListener('webkitfullscreenchange', on_change);
})();
// Games pinned to the top of every page's "Hot Game" list. Paths are relative to the site root.
var PINNED_HOT_GAMES = [
	{ name: 'Flappy Snake', page: 'play/flappy-snake.html', img: 'images/flappy-snake.png' },
	{ name: 'The Backrooms - Level 0', page: 'play/backrooms-level-0.html', img: 'images/backrooms-level-0.png' },
	{ name: 'Pixel Playground', page: 'play/pixel-playground.html', img: 'images/pixel-playground.png' },
	{ name: 'Flappy Bird Arcade', page: 'play/flappy-bird-arcade.html', img: 'images/flappy-bird-arcade.png' },
	{ name: 'Bayside Heat', page: 'play/bayside-heat.html', img: 'images/bayside-heat.png' }
];
var SITE_ROOT = (function () {
	var s = document.currentScript && document.currentScript.src;
	return s ? new URL('../', s).href : new URL('/', location.href).href;   // script.js lives in /js/
})();
function add_pinned_hot_games() {
	var heading = Array.prototype.find.call(document.querySelectorAll('h3'), function (h) { return h.textContent.trim() === 'Hot Game'; });
	if (!heading) return;
	var box = heading.closest('[align="center"]') || heading.parentElement.parentElement;
	var list = box && box.querySelector('.vex_x');
	if (!list) return;
	PINNED_HOT_GAMES.slice().reverse().forEach(function (g) {
		var href = new URL(g.page, SITE_ROOT).href;
		var have = Array.prototype.some.call(list.querySelectorAll('a'), function (a) { return a.href === href; });
		if (have) return;
		var card = document.createElement('div');
		card.className = 'col-lg-12 col-md-4 col-6 list-grid';
		card.innerHTML = '<a title="' + g.name + '" href="' + href + '"><div class="list-game">' +
			'<div class="list-thumbnail"><img src="' + new URL(g.img, SITE_ROOT).href + '" class="small-thumb img-rounded" alt="' + g.name + '"></div>' +
			'<div style="color: white;"><strong>' + g.name + '</strong></div></div></a>';
		list.insertBefore(document.createElement('br'), list.firstChild);
		list.insertBefore(card, list.firstChild);
	});
}
if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', add_pinned_hot_games);
else add_pinned_hot_games();
function fullscreen_element() {
	return document.fullscreenElement || document.webkitFullscreenElement || document.mozFullScreenElement || document.msFullscreenElement || null;
}
function open_fullscreen() {
	if (window.event && window.event.preventDefault) window.event.preventDefault();   // don't jump to the top of the page
	let player = document.getElementById("game-player");
	if (!player) return;
	let back = document.getElementById("mobile-back-button");
	if (is_fullscreen || fullscreen_element()) {
		// Exit fullscreen
		is_fullscreen = false;
		player.classList.remove('fs-fallback');
		document.body.classList.remove('fs-lock');
		if (back) back.style.display = "";
		if (fullscreen_element()) {
			let exit = document.exitFullscreen || document.webkitExitFullscreen || document.mozCancelFullScreen || document.msExitFullscreen;
			if (exit) exit.call(document);
		}
		restore_page_scroll();
		notify_game_fullscreen();
		return;
	}
	// Enter fullscreen
	is_fullscreen = true;
	fullscreen_scroll_y = window.scrollY;
	let request = player.requestFullscreen || player.webkitRequestFullscreen || player.mozRequestFullScreen || player.msRequestFullscreen;
	let fallback = function () {
		player.classList.add('fs-fallback');
		document.body.classList.add('fs-lock');
		window.scrollTo(0, 0);
	};
	if (request) {
		try {
			let r = request.call(player);
			if (r && r.catch) r.catch(fallback);   // blocked (e.g. in-app browsers): use the fallback instead
		} catch (e) { fallback(); }
	} else {
		fallback();
	}
	notify_game_fullscreen();
	focus_game();   // keys should go to the game, not to the Fullscreen button that was just pressed
}
// Games hosted on this site run in a same-origin frame, so the site can help them:
// - their own fullscreen buttons use the site's fullscreen above, which hides the site's bars on every
//   device (the browser can't fullscreen a frame on iPhone, and elsewhere it often fills only the frame);
// - Space, arrows and paging keys pressed in the game don't scroll the page around it.
// Games loaded from other sites can't be touched this way and are left as they are.
var GAME_SCROLL_KEYS = { ' ': 1, 'Spacebar': 1, 'ArrowUp': 1, 'ArrowDown': 1, 'ArrowLeft': 1, 'ArrowRight': 1, 'PageUp': 1, 'PageDown': 1, 'Home': 1, 'End': 1 };
function game_frame_window() {
	let frame = document.getElementById('game-area');
	try { return frame && frame.contentWindow && frame.contentWindow.document && frame.contentWindow; } catch (e) { return null; }
}
function restore_page_scroll() {
	// browsers sometimes jump the page when fullscreen ends; put it back where it was
	[60, 250].forEach(function (ms) { setTimeout(function () { if (!is_fullscreen) window.scrollTo(0, fullscreen_scroll_y); }, ms); });
}
function focus_game() {
	setTimeout(function () {
		let frame = document.getElementById('game-area'), win = game_frame_window();
		if (!frame) return;
		try { frame.focus({ preventScroll: true }); } catch (e) { frame.focus(); }
		if (win) try { win.focus(); } catch (e) {}
	}, 60);
}
function notify_game_fullscreen() {
	setTimeout(function () {
		let win = game_frame_window();
		if (!win) return;
		['fullscreenchange', 'webkitfullscreenchange'].forEach(function (type) { win.document.dispatchEvent(new win.Event(type)); });
		win.dispatchEvent(new win.Event('resize'));
	}, 60);
}
function bridge_game_frame() {
	let frame = document.getElementById('game-area');
	if (!frame) return;
	let hook = function () {
		let win = game_frame_window();
		if (!win || win.__siteBridge) return;
		win.__siteBridge = true;
		let doc = win.document, EP = win.Element.prototype, DP = win.Document.prototype;
		let active = function () { return is_fullscreen || !!fullscreen_element(); };
		let request = function () { if (!active()) open_fullscreen(); return win.Promise.resolve(); };
		let exit = function () { if (active()) open_fullscreen(); return win.Promise.resolve(); };
		['requestFullscreen', 'webkitRequestFullscreen', 'webkitRequestFullScreen', 'mozRequestFullScreen', 'msRequestFullscreen'].forEach(function (k) { EP[k] = request; });
		['exitFullscreen', 'webkitExitFullscreen', 'webkitCancelFullScreen', 'mozCancelFullScreen', 'msExitFullscreen'].forEach(function (k) { DP[k] = exit; });
		['fullscreenElement', 'webkitFullscreenElement', 'webkitCurrentFullScreenElement', 'mozFullScreenElement', 'msFullscreenElement'].forEach(function (k) {
			try { Object.defineProperty(DP, k, { configurable: true, get: function () { return active() ? doc.documentElement : null; } }); } catch (e) {}
		});
		['fullscreenEnabled', 'webkitFullscreenEnabled'].forEach(function (k) {
			try { Object.defineProperty(DP, k, { configurable: true, get: function () { return true; } }); } catch (e) {}
		});
		if (doc.documentElement) doc.documentElement.style.overscrollBehavior = 'contain';   // wheel/touch scrolling stops at the game
		win.addEventListener('keydown', function (e) {
			if (!GAME_SCROLL_KEYS[e.key] || e.defaultPrevented) return;
			let t = e.target, tag = t && t.tagName;
			if (tag === 'INPUT' || tag === 'TEXTAREA' || tag === 'SELECT' || tag === 'BUTTON' || (t && t.isContentEditable)) return;
			e.preventDefault();
		});
	};
	frame.addEventListener('load', hook);
	hook();   // already loaded (or still about:blank, which the load listener covers)
}
if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', bridge_game_frame);
else bridge_game_frame();
function is_mobile_device(){
	if (navigator.userAgent.match(/Android/i)
	|| navigator.userAgent.match(/webOS/i)
	|| navigator.userAgent.match(/iPhone/i)
	|| navigator.userAgent.match(/iPad/i)
	|| navigator.userAgent.match(/iPod/i)
	|| navigator.userAgent.match(/BlackBerry/i)
	|| navigator.userAgent.match(/Windows Phone/i)) {
		return true;
	} else {
		return false;
	}
}
if($('iframe#game-area').length){
	load_leaderboard({type: 'top', amount: 10});
	drag_back_btn(document.getElementById("mobile-back-button"));
	if(is_mobile_device()){
		if($('#allow_mobile_version').length && document.getElementById('mobile-play')){
			document.getElementById('mobile-play').style.display = 'block';
			document.getElementById('game-player').style.display = 'none';
		}
	}
}
function drag_back_btn(elem) {
	let is_drag = false;
	let pos_1 = 0, pos_2 = 0;
	let last_y = elem.style.top;
	let touchstart_y = 0;
	elem.addEventListener("touchend", function(e) {
		if(is_drag){
			is_drag = false;
		}
	}, false);
	elem.addEventListener("touchmove", function(e) {
		e.preventDefault();
		let touch = e.changedTouches[0];
		if(!is_drag){
			if(touchstart_y < touch.clientY+5 || touchstart_y > touch.clientY-5){
				// Trigger "dragstart"
				pos_2 = e.clientY;
				is_drag = true;
			}
		}
		if(is_drag){
			pos_1 = pos_2 - touch.clientY;
			pos_2 = touch.clientY;
			elem.style.top = (pos_2) + "px";
		}
	}, false);
	elem.addEventListener("touchstart", function(e) {
		let touch = e.changedTouches[0];
		last_y = elem.style.top;
		touchstart_y = touch.clientY;
	}, false);
	elem.addEventListener("click", function(e) {
		e.preventDefault();
		if(last_y == elem.style.top){
			open_fullscreen();
		}
	}, false);
}
function load_leaderboard(conf){
	if($('#content-leaderboard').length){
		let g_id = $('#content-leaderboard').data('id');
		$.ajax({
			url: '/includes/api.php',
			type: 'POST',
			dataType: 'json',
			data: {'action': 'get_scoreboard', 'game-id': g_id, 'conf': JSON.stringify(conf)},
			complete: function (data) {
				if(data.responseText){
					if(JSON.parse(data.responseText).length){
						show_leaderboard(JSON.parse(data.responseText));
					}
				}
			}
		});
	}
}
function show_leaderboard(data){
	let html = '<table class="table table-striped table-dark"><thead class="thead-dark"><tr><th scope="col">#</th><th scope="col">Username</th><th scope="col">Score</th><th scope="col">Date</th></tr></thead><tbody>';
	let index = 1;
	data.forEach((item)=>{
		html += '<tr><th scope="row">'+index+'</th><td>'+item.username+'</td><td>'+item.score+'</td><td>'+item.created_date.substr(0, 10)+'</td></tr>';
		index++;
	});
	html += '</tbody></table>';
	$('#content-leaderboard').html(html);
}
(function(){
	let last_offset = $("#new-games-section").children().length;
	let load_amount = 12;
	$('#load-more1').click((e)=>{
		e.preventDefault();
		$(this).addClass('disabled');
		fetch_games(load_amount, 'new');
	});
	function fetch_games(amount, sort_by) {
		$.ajax({
			url: "/includes/fetch.php",
			type: 'POST',
			dataType: 'json',
			data: {amount: amount, offset: last_offset, sort_by: sort_by},
			complete: function (data) {
				append_content(JSON.parse(data.responseText));
			}
		});
	}
	function append_content(data){
		last_offset += data.length;
		data.forEach((game)=>{
			let rating = 0;
			game['upvote'] = Number(game['upvote']);
			game['downvote'] = Number(game['downvote']);
			let total_revs = game['upvote']+game['downvote'];
			if(total_revs > 0){
				rating = (Math.round((game['upvote']/(game['upvote']+game['downvote'])) * 5) / 10);
			}
			let html = '<div class="col-md-2 col-sm-3 col-4 grid-1">';
			html += '<a href="/game/'+game['slug']+'/">';
			html += '<div class="game-item">'
			html += '<div class="list-game">';
			html += '<div class="list-thumbnail"><img src="'+game['thumb_2']+'" class="small-thumb img-rounded" alt="'+game['title']+'"></div>';
			html += '<div class="list-info">';
			html += '<div class="list-title">'+game['title']+'</div>';
			html += '</div></div></div></a></div>';
			$("#new-games-section").append(html);
			$("#new-games-section .column:hidden").slice(0, load_amount).slideDown();
		});
		if(data.length < load_amount){
			$("#load-more1").text("No More Games").addClass("noContent disabled");
		} else {
			$("#load-more1").removeClass('disabled');
		}
	}
	$('#mobile-play-btn').on('click', function(e) {
		open_fullscreen();
	});
	$('.b-action #favorite').on('click', function(e) {
		e.preventDefault();
		let data_id = $('.game-content').attr('data-id');
		let btn = $(this);
		$.ajax({
			url: '/includes/vote.php',
			type: 'POST',
			dataType: 'json',
			data: {'favorite': true, 'action': 'favorite', 'id': data_id},
			success: function (data) {
				//console.log(data.responseText);
			},
			error: function (data) {
				//console.log(data.responseText);
			},
			complete: function (data) {
				console.log(data.responseText);
				btn.addClass('active');
				btn.addClass('disabled');
			}
		});
	});
	$('.b-action #upvote').on('click', function(e) {
		e.preventDefault();
		let data_id = $('.game-content').attr('data-id');
		let btn = $(this);
		$.ajax({
			url: '/includes/vote.php',
			type: 'POST',
			dataType: 'json',
			data: {'vote': true, 'action': 'upvote', 'id': data_id},
			success: function (data) {
				//console.log(data.responseText);
			},
			error: function (data) {
				//console.log(data.responseText);
			},
			complete: function (data) {
				console.log(data.responseText);
				btn.addClass('active');
				btn.addClass('disabled');
			}
		});
	});
	$('.b-action #downvote').on('click', function(e) {
		e.preventDefault();
		let data_id = $('.game-content').attr('data-id');
		let btn = $(this);
		$.ajax({
			url: '/includes/vote.php',
			type: 'POST',
			dataType: 'json',
			data: {'vote': true, 'action': 'downvote', 'id': data_id},
			success: function (data) {
				//console.log(data.responseText);
			},
			error: function (data) {
				//console.log(data.responseText);
			},
			complete: function (data) {
				console.log(data.responseText);
				btn.addClass('active');
				btn.addClass('disabled');
			}
		});
	});
	$('.user-avatar').on('click', function(){
		
		let element = $(this).next();
		if (element.is(":hidden")) {
			element.removeClass('hidden');
		} else element.addClass('hidden');
	});
	$('#btn_prev').on('click', function() {
		$('.profile-gamelist ul').animate({
			scrollLeft: '-=150'
		}, 300, 'swing');
	});
	$('#btn_next').on('click', function() {
		$('.profile-gamelist ul').animate({
			scrollLeft: '+=150'
		}, 300, 'swing');
	});
	$('#f_prev').on('click', function() {
		$('.favorite-gamelist ul').animate({
			scrollLeft: '-=150'
		}, 300, 'swing');
	});
	$('#f_next').on('click', function() {
		$('.favorite-gamelist ul').animate({
			scrollLeft: '+=150'
		}, 300, 'swing');
	});
	$('#t-prev').on('click', function() {
		$('.list-1-wrapper').animate({
			scrollLeft: '-=150'
		}, 300, 'swing');
	});
	
	$('#t-next').on('click', function() {
		$('.list-1-wrapper').animate({
			scrollLeft: '+=150'
		}, 300, 'swing');
	});
	$('.delete-comment').on('click', function() {
		let id = $(this).attr('data-id');
		$.ajax({
			url: '/includes/comment.php',
			type: 'POST',
			dataType: 'json',
			data: {'delete': true, 'id': id},
			success: function (data) {
				//console.log(data.responseText);
			},
			error: function (data) {
				//console.log(data.responseText);
			},
			complete: function (data) {
				if(data.responseText === 'deleted'){
					$('.id-'+id).remove();
				}
			}
		}, this);
	});
	let game_id;
	if($('#comments').length){
		game_id = $('.game-content').attr('data-id');
		$.ajax({
			url: '/includes/comment.php',
			type: 'POST',
			dataType: 'json',
			data: {'load': true, 'game_id': game_id},
			success: function (data) {
				//console.log(data.responseText);
			},
			error: function (data) {
				//console.log(data.responseText);
			},
			complete: function (data) {
				let comments = JSON.parse(data.responseText);
				load_comments(convert_comments(comments));
			}
		});
	}
	function convert_comments(array){
		let data = [];
		array.forEach((item)=>{
			let arr = {
				id: Number(item.id),
				created: item.created_date,
				content: item.comment,
				fullname: item.sender_username,
				profile_picture_url: item.avatar,
			};
			if(Number(item.parent_id)){
				arr.parent = Number(item.parent_id);
			}
			if(!arr.fullname){
				arr.fullname = 'Anonymous';
			}
			data.push(arr);
		});
		return data;
	}
	function load_comments(array){
		let read_only = false;
		let avatar = $('.user-avatar img').attr('src');
		if(!avatar){
			avatar = '/images/default_profile.png';
			read_only = true;
		}
		$('#comments').comments({
			enableUpvoting:false,
			roundProfilePictures: true,
			popularText: '',
			profilePictureURL: avatar,
			readOnly: read_only,
			getComments: function(success, error) {
				success(array);
			},
			postComment: function(commentJSON, success, error) {
				commentJSON.source = 'jquery-comments';
				commentJSON.send = true;
				commentJSON.game_id = game_id;
				$.ajax({
					type: 'post',
					url: '/includes/comment.php',
					data: commentJSON,
					success: function(comment) {
						console.log(comment);
						success(commentJSON)
					},
					error: error
				});
			}
		});
	}
})();