import {NativeTransport} from './transport.mjs';
import {openEditor,closeEditor,closeBeacon,hasChanges,isOpen} from './client.mjs';
const $=id=>document.getElementById(id);
const gallery=$('gallery'),editor=$('editor'),cards=$('cards');
const transportFactory=()=>new NativeTransport();
let catalog=[],selected=null,opening=false,view='gallery';
function element(tag,className,text){const e=document.createElement(tag);if(className)e.className=className;if(text!==undefined)e.textContent=text;return e;}
function showCards(){
 cards.replaceChildren();
 for(const doc of catalog){
  const a=element(doc.available?'a':'div','card'+(doc.available?'':' unavailable'));
  if(doc.available){a.href='?doc='+encodeURIComponent(doc.slug);a.addEventListener('click',e=>{if(e.button===0&&!e.ctrlKey&&!e.metaKey&&!e.shiftKey&&!e.altKey){e.preventDefault();navigate(doc);}});}
  else a.setAttribute('aria-disabled','true');
  const media=element('div','card-image '+doc.accent);
  media.append(element('span','stamp',doc.available?'Actual editor / '+doc.number:'Document not installed'));
  if(doc.image&&doc.available){
    const image=element('img');image.alt='Actual Progred editor showing '+doc.title;image.loading='lazy';image.src=doc.image;
    image.addEventListener('error',()=>image.replaceWith(element('span','empty','Open the live editor to see this document.')));
    media.append(image);
  }else media.append(element('span','empty',doc.available?'Open the live document':'This example will appear when its .gid is installed.'));
  const body=element('div','card-body');body.append(element('p','eyebrow',doc.number+' / '+doc.kind),element('h3','',doc.title),element('p','',doc.description),element('span','card-arrow','↗'));
  a.append(media,body);cards.append(a);
 }
}
function showGallery(){
 gallery.hidden=false;editor.hidden=true;document.body.classList.remove('editor-open','immersive');$('expand').setAttribute('aria-pressed','false');view='gallery';
 document.title='Progred · A structured editor';
}
function showEditor(doc){
 gallery.hidden=true;editor.hidden=false;document.body.classList.add('editor-open');view='editor';
 $('doc-title').textContent=doc.title;$('doc-kind').textContent=doc.kind;
 $('doc-prompt').textContent=doc.prompt;$('backend-label').textContent=transportFactory().label;
 document.title=doc.title+' · Progred';window.scrollTo(0,0);
}
async function navigate(doc,{historyMode='push',force=false}={}){
 if(opening||!doc?.available)return false;
 if(selected?.slug!==doc.slug&&hasChanges()&&!confirm('Open a different example? Your unsaved changes will be discarded. Download the .gid first to keep them.'))return false;
 opening=true;
 try{
  showEditor(doc);
  if(historyMode==='push')history.pushState({doc:doc.slug},'', '?doc='+encodeURIComponent(doc.slug));
  else if(historyMode==='replace')history.replaceState({doc:doc.slug},'', '?doc='+encodeURIComponent(doc.slug));
  if(force||selected?.slug!==doc.slug||!isOpen()){
   await closeEditor();selected=doc;await openEditor(transportFactory(),doc.slug);
  }
  return true;
 }finally{opening=false;}
}
function returnToGallery(updateHistory=true){
 if(opening)return;
 showGallery();if(updateHistory)history.pushState({},'',location.pathname+'#examples');
 if(location.hash==='#examples')document.getElementById('examples').scrollIntoView();
}
$('home').addEventListener('click',e=>{if(view==='editor'){e.preventDefault();returnToGallery();}});
$('back').addEventListener('click',()=>returnToGallery());
$('expand').addEventListener('click',()=>{const value=document.body.classList.toggle('immersive');$('expand').setAttribute('aria-pressed',String(value));});
$('retry').addEventListener('click',()=>navigate(selected,{historyMode:'none',force:true}));
window.addEventListener('popstate',async()=>{
 const slug=new URLSearchParams(location.search).get('doc');
 if(!slug){returnToGallery(false);return;}
 const doc=catalog.find(x=>x.slug===slug);
 if(doc?.available){if(!await navigate(doc,{historyMode:'none'})){if(view==='editor'&&selected)history.replaceState({doc:selected.slug},'','?doc='+encodeURIComponent(selected.slug));else history.replaceState({},'',location.pathname+'#examples');}}
 else returnToGallery(false);
});
window.addEventListener('pagehide',closeBeacon);
window.addEventListener('beforeunload',e=>{if(hasChanges()){e.preventDefault();e.returnValue='';}});
try{
 const data=await transportFactory().documents();catalog=data.documents;showCards();
 const slug=new URLSearchParams(location.search).get('doc');
 const doc=catalog.find(x=>x.slug===slug);
 if(doc?.available)await navigate(doc,{historyMode:'none'});
 else if(slug){history.replaceState({},'',location.pathname+'#examples');}
}catch(e){cards.replaceChildren(element('p','catalog-loading','Could not load the local example catalog: '+e.message));}
