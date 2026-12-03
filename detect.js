(function () {
  var params = new URLSearchParams(location.search);
  var force = params.get('view');
  if (force === 'desktop' || force === 'mobile') {
    try { sessionStorage.setItem('fr_view', force); } catch (e) {}
  } else {
    try { force = sessionStorage.getItem('fr_view'); } catch (e) {}
  }

  var uaMobile = /Android|webOS|iPhone|iPod|BlackBerry|IEMobile|Opera Mini/i.test(navigator.userAgent);
  var ipadOS = navigator.platform === 'MacIntel' && navigator.maxTouchPoints > 1;
  var coarse = window.matchMedia && window.matchMedia('(pointer: coarse)').matches;
  var smallScreen = Math.min(window.screen.width || 9999, window.innerWidth || 9999) <= 820;

  var isMobile = force === 'mobile'
    ? true
    : force === 'desktop'
      ? false
      : (uaMobile || ipadOS || (coarse && smallScreen));

  var onMobilePage = /\/mobile(\.html)?$/i.test(location.pathname);

  if (isMobile && !onMobilePage) {
    location.replace('/mobile.html' + location.search + location.hash);
  } else if (!isMobile && onMobilePage) {
    location.replace('/' + location.search + location.hash);
  }
})();
