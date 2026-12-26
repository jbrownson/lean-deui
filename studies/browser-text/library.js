/* Synchronous worker-local JS imports; do NOT add __proxy. */
addToLibrary({
 $DeuiBrowserABI:{
  decode:function(p,n){p=p>>>0;return new TextDecoder('utf-8',{fatal:true}).decode(HEAPU8.slice(p,p+n));},
  copy:function(a,p,cap){if(a.length>cap)throw Error('Browser text output capacity');let j=(p>>>0)/4;for(const x of a)HEAPU32[j++]=x>>>0;return a.length;}
 },
 db_trace:function(phase,who){globalThis.__progredTextTrace?.('c-phase',{phase,who});},
 db_fonts_ready:function(){return globalThis.ProgredBrowserText.fontsReady()?1:0;},
 db_thread_role:function(){return self.name?.startsWith('em-pthread')?1:0;},
 db_width__deps:['$DeuiBrowserABI'],
 db_width:function(f,z,p,n){return globalThis.ProgredBrowserText.width(f,z,DeuiBrowserABI.decode(p,n));},
 db_height:function(f,z){return globalThis.ProgredBrowserText.metrics(f,z).height;},
 db_rise:function(f,z){return globalThis.ProgredBrowserText.metrics(f,z).rise;},
 db_carets__deps:['$DeuiBrowserABI'],
 db_carets:function(f,z,p,n,out,cap){return DeuiBrowserABI.copy(globalThis.ProgredBrowserText.carets(f,z,DeuiBrowserABI.decode(p,n)),out,cap);},
 db_breaks__deps:['$DeuiBrowserABI'],
 db_breaks:function(k,p,n,out,cap){return DeuiBrowserABI.copy(globalThis.ProgredBrowserText.breaks(k,DeuiBrowserABI.decode(p,n)),out,cap);}
});
