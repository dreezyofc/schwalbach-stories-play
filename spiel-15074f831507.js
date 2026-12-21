
'use strict';
const D=window.ssCity;D.hessen=window.ssRegion;delete window.ssCity;delete window.ssRegion;
const HP=D.hessen;
document.getElementById('modelCount').textContent=HP.stats.models.toLocaleString('de-DE');
const $=id=>document.getElementById(id),game=$('game'),c=game.getContext('2d',{alpha:false}),mini=$('mini'),mc=mini.getContext('2d'),fm=$('fullmap'),fc=fm.getContext('2d');
const cat={shop:['Geschäft','#d1a14c','S'],food:['Gastronomie','#c7674c','G'],hotel:['Hotel','#8271a8','H'],public:['Öffentlicher Ort','#5d8397','Ö'],leisure:['Freizeit','#637f50','F'],station:['Bahnhof','#5871a5','B'],other:['Weiterer Ort','#7d807b','O'],road:['Straße','#707779','R']};
const [xmin,ymin]=D.bounds,xmax=Math.max(D.bounds[2],...HP.boundary.map(p=>p[0]))+3,
  ymax=Math.max(D.bounds[3],...HP.boundary.map(p=>p[1]))+3;
let showNames=false,debugRoads=false,driving=false,car=null,carSpeed=0;
let pos={x:D.spawn[0],y:D.spawn[1]},cam={...pos},zoom=12.0,angle=0,walk=0,active=false,mapOpen=false,target=null,keys=new Set(),W=0,H=0,dpr=1,last=0,nearTimer=0,nearStreet='Marktplatz',nearPOI='',moving=false,pointerWorld={...pos},debugFps=0,debugFrames=0,debugStamp=performance.now();
const TILE=120,tiles=new Map();
const bb=p=>[Math.min(...p.map(v=>v[0])),Math.min(...p.map(v=>v[1])),Math.max(...p.map(v=>v[0])),Math.max(...p.map(v=>v[1]))];
let paintOrder=0;
function add(obj,kind,b){obj.box=b;obj.order=paintOrder++;for(let x=Math.floor(b[0]/TILE);x<=Math.floor(b[2]/TILE);x++)for(let y=Math.floor(b[1]/TILE);y<=Math.floor(b[3]/TILE);y++){let key=x+','+y;if(!tiles.has(key))tiles.set(key,{b:[],h:[],r:[],a:[],l:[],t:[],g:[],d:[],e:[],p:[]});tiles.get(key)[kind].push(obj)}}
const baseWidths={trunk:7.4,trunk_link:3.5,primary:7,secondary:6.7,secondary_link:3.4,tertiary:6.1,tertiary_link:3.3,residential:5.2,living_street:4.2,unclassified:4.8,service:2.55,track:2.2,footway:1.15,path:.85,steps:1.15,cycleway:1.55,pedestrian:2.35,platform:2.1};const gameplayWidths={trunk:9.4,trunk_link:4.6,primary:8.6,secondary:8,secondary_link:4.5,tertiary:7.4,tertiary_link:4.4,residential:6.8,living_street:5.8,unclassified:6.4};
const foot=new Set(['footway','path','steps','cycleway','pedestrian','platform','track']);
function num(s){const m=String(s).match(/^\s*(\d+(?:[.,]\d+)?)/);return m?Number(m[1].replace(',','.')):NaN}
const meta=r=>r[14]||{};
function roadKind(r){let t=meta(r);if(r[6])return 'area';if(r[1]==='steps')return 'steps';if(r[1]==='track'||r[1]==='path')return 'trail';if(['footway','cycleway','platform'].includes(r[1]))return 'path';if(r[1]==='pedestrian')return 'pedestrian';if(r[1]==='service')return t.service==='driveway'?'driveway':t.service==='parking_aisle'?'parking':t.service==='emergency_access'?'emergency':'service';return 'street'}
function isCarRoad(r){let t=meta(r);return !foot.has(r[1])&&!r[6]&&!['no','private','permit'].includes(t.motor_vehicle||t.motorcar||t.vehicle||t.access)&&!['driveway','parking_aisle','drive-through','emergency_access'].includes(t.service)}
function physicalRoadWidth(r){let t=meta(r),w=num(r[4]);if(w>0)return Math.min(20,Math.max(.45,w));if(foot.has(r[1]))return baseWidths[r[1]]||.9;if(r[1]==='service'){if(t.service==='driveway')return ['private','no'].includes(t.access)?1.8:2.1;if(t.service==='parking_aisle')return 3;if(t.service==='drive-through')return 2.6;if(t.service==='emergency_access')return 2.2;return 2.55}let lanes=num(r[5]);return lanes?Math.min(16,lanes*(r[1]==='residential'?2.55:3.0)):r[12]==='yes'?Math.min(3.5,baseWidths[r[1]]||3.2):baseWidths[r[1]]||3.5}
function roadWidth(r){let real=physicalRoadWidth(r);if(foot.has(r[1])||r[1]==='service')return real;let minimum=gameplayWidths[r[1]]||4.8;if(r[12]==='yes')minimum=Math.min(minimum,4.6);return Math.min(20,Math.max(real,minimum))}
function prepareWear(r){let out=[];if(r.kind!=='street'||r.w<3.8)return out;for(let i=1;i<r[0].length&&out.length<2;i++){let a=r[0][i-1],b=r[0][i],dx=b[0]-a[0],dy=b[1]-a[1],l=Math.hypot(dx,dy);if(l<12||(r.seed+i)%4!==0)continue;let t=.34+seeded(r.seed+i*31)*.32,side=(seeded(r.seed+i*67)-.5)*r.w*.38;out.push({x:a[0]+dx*t-dy/l*side,y:a[1]+dy*t+dx/l*side,a:Math.atan2(dy,dx),manhole:(r.seed+i)%9===0})}return out}
const replacedOsm=new Set(HP.replaced);
const osmBlocks=D.b.filter(b=>!replacedOsm.has(b[4]));
const playZone=new Path2D();
playZone.rect(xmin,ymin,D.bounds[2]-xmin,D.bounds[3]-ymin);
const cityRing=HP.boundary;
const winding=cityRing.slice(1).reduce((a,p,i)=>a+cityRing[i][0]*p[1]-p[0]*cityRing[i][1],0);
playZone.addPath(buildingPath([winding<0?[...cityRing].reverse():cityRing]));
const beyondMap=(x,y)=>(x>D.bounds[2]||y>D.bounds[3])&&!inside(x,y,cityRing);
const southColors={forest:'#344735',farmland:'#635f42',grass:'#495a3e',water:'#305466',industrial:'#55524a',residential:'#49503d',road:'#666665'};
const south=HP.landuse.map(([p,k])=>[buildingPath(p),southColors[k]]);
function southernGround(ctx){

  ctx.save();
  ctx.beginPath();ctx.rect(xmin,D.bounds[3],xmax-xmin,ymax-D.bounds[3]);ctx.clip();
  for(const [shape,color] of south){ctx.fillStyle=color;ctx.fill(shape,'evenodd')}
  ctx.restore();
}
let pointerOffset={x:0,y:0};
function roadAndBuildingDebug(v){
  pointerWorld={x:cam.x+pointerOffset.x/zoom,y:cam.y+pointerOffset.y/zoom};
  drawDebugRoads(v);
  const {x,y}=pointerWorld;
  // Match the foremost visible face, including projected eaves outside the footprint.
  const hit=face=>ac.isPointInPath(face.shape,x,y,'evenodd');
  for(const b of [...v.h].sort((a,b)=>b.box[3]-a.box[3])){
    if(b[11]){
      if(!modelViews.get(b)?.some(p=>p.roofs.some(hit)||p.walls.some(hit)))continue;
    }else if(!ac.isPointInPath(b.plans[0],x,y,'evenodd'))continue;
    let message='HVBG · '+b[9]+' · '+debugFps+' FPS';
    if(b[11]){
      const model=modelViews.get(b)||prepareModel(b);
      const roofs=model.flatMap(p=>p.roofs);
      message+='\nLoD2 · '+model.length+(model.length===1?' Gebäudeteil':' Gebäudeteile')+' · '+roofs.length+(roofs.length===1?' Dachfläche':' Dachflächen');
      message+='\nHöhe '+b[8].toFixed(1)+' m · max. Dachneigung '+Math.round(Math.max(...roofs.map(r=>r.slope)))+'°';
    }else message+='\nALKIS-Grundriss · stilisiertes Dach';
    $('debugPanel').textContent=message;
    break;
  }
}
for(const b of osmBlocks)add(b,'b',bb(b[0]));
for(const b of HP.buildings){
  b.polygons=[[b[0],...b[10]],...b[12]];
  b.plans=b.polygons.map(buildingPath);
  add(b,'h',bb(b.polygons.flatMap(p=>p[0])));
}
for(const r of D.r){r.realW=physicalRoadWidth(r);r.w=roadWidth(r);r.kind=roadKind(r);r.seed=Number(r[15])||Math.abs(Math.round(r[0][0][0]*31+r[0][0][1]*17));r.wear=prepareWear(r);let b=bb(r[0]),pad=r.w+4;add(r,'r',[b[0]-pad,b[1]-pad,b[2]+pad,b[3]+pad])}
for(const a of D.a)add(a,'a',bb(a[0]));
for(let i=0;i<D.l.length;i++){let l=D.l[i];l.meta=D.railmeta[i]||['','',0];add(l,'l',bb(l))}
for(const t of D.t)add(t,'t',[t[0]-5,t[1]-5,t[0]+5,t[1]+5]);for(let g of D.gardens)add(g,'g',bb(g[0]));for(let e of D.extras)add(e,'e',bb(e[0]));for(let p of D.props)add(p,'p',[p[0]-5,p[1]-5,p[0]+5,p[1]+5]);for(let p of D.decor)add(p,'d',[p[0]-4,p[1]-4,p[0]+4,p[1]+4]);
function visible(x1,y1,x2,y2){let out={b:new Set(),h:new Set(),r:new Set(),a:new Set(),l:new Set(),t:new Set(),g:new Set(),d:new Set(),e:new Set(),p:new Set()};for(let x=Math.floor(x1/TILE);x<=Math.floor(x2/TILE);x++)for(let y=Math.floor(y1/TILE);y<=Math.floor(y2/TILE);y++){let q=tiles.get(x+','+y);if(q)for(let k in out)for(let o of q[k])if(o.box[0]<=x2&&o.box[2]>=x1&&o.box[1]<=y2&&o.box[3]>=y1)out[k].add(o)}return out}
function path(ctx,p,close=false){ctx.beginPath();ctx.moveTo(p[0][0],p[0][1]);for(let i=1;i<p.length;i++)ctx.lineTo(...p[i]);if(close)ctx.closePath()}function line(ctx,p,w,color){path(ctx,p);ctx.lineWidth=w;ctx.strokeStyle=color;ctx.stroke()}
const areaColors={forest:'#344735',wood:'#334536',scrub:'#4d5b42',grass:'#556246',grassland:'#4d5941',meadow:'#596448',allotments:'#46563d',park:'#4c6043',pitch:'#45664c',swimming_pool:'#356b79',water:'#315b6c',water_park:'#486656',farmland:'#655f45',sports_centre:'#4c604d',common:'#4c5a43',dog_park:'#4b5941',village_green:'#496044',recreation_ground:'#4c6047'};
const orderA=a=>['water','swimming_pool','pitch'].includes(a[1])?2:0;const roof=['#704437','#7b4c3b','#67473b','#80523f','#62554c','#745343','#594039'];function roofColor(b){return /garage|shed|industrial|commercial|office|retail|school|civic/.test(b[1])?'#565d5d':roof[b[4]%roof.length]}
function seeded(n){let a=Math.sin(n*127.1+311.7)*43758.5453;return a-Math.floor(a)}
const palette=['#a25e45','#b9805b','#915947','#a7957c','#6e7478','#9b705c','#745e55'];
const roofNew=b=>/garage|shed|industrial|commercial|office|retail|school|civic/.test(b[1])?['#858b88','#a1a39a','#777e7a'][b[4]%3]:palette[b[4]%palette.length];
const noise=document.createElement('canvas');noise.width=noise.height=96;let nc=noise.getContext('2d');for(let i=0;i<2400;i++){nc.fillStyle=i%3?'#ffffff09':'#05090b18';nc.fillRect(seeded(i)*96,seeded(i+3000)*96,1+seeded(i+19)*2,1)}
const lampGlow=document.createElement('canvas');lampGlow.width=lampGlow.height=64;{let lc=lampGlow.getContext('2d'),g=lc.createRadialGradient(32,32,1,32,32,31);g.addColorStop(0,'#e1aa5d30');g.addColorStop(.38,'#c47d3820');g.addColorStop(1,'#b4682400');lc.fillStyle=g;lc.fillRect(0,0,64,64)}
function surface(ctx,p,color){path(ctx,p,true);ctx.fillStyle=color;ctx.fill()}
// Paint each grade separately. All surfaces in a pass are drawn before the next pass.
function roadLayer(ctx,roads,detail,bridge=false){
 const areas=roads.filter(r=>r[6]&&r[0].length>=4),paths=roads.filter(r=>!r[6]&&foot.has(r[1])),cars=roads.filter(r=>!r[6]&&!foot.has(r[1]));
 const paved=r=>/^(asphalt|paved|concrete|concrete:plates|paving_stones|sett|cobblestone)$/.test(r[3]);
 const loose=r=>/gravel|fine_gravel|compacted|dirt|ground|earth|sand|pebblestone|unpaved/.test(r[3]);
 const pathColor=r=>{if(r[1]==='steps')return'#847d70';if(r[3]==='grass')return'#536047';if(loose(r))return'#796c50';if(r[1]==='track'||r[1]==='path')return paved(r)?'#746f64':'#70654e';if(r[1]==='cycleway')return'#667276';if(r[1]==='platform')return'#777168';return r[3]==='asphalt'?'#666b6e':/paving_stones|sett|cobblestone/.test(r[3])?'#7b7468':'#747067'};
 const carColor=r=>{let t=meta(r);if(loose(r))return'#716750';if(/paving_stones|sett|cobblestone/.test(r[3]))return'#6e6961';if(/concrete|concrete:plates/.test(r[3]))return'#686b69';if(r[1]==='living_street')return'#626463';if(r[1]==='service')return t.service==='driveway'?'#5e5b55':t.service==='parking_aisle'?'#55585a':'#5b5e60';return['residential','unclassified'].includes(r[1])?'#565b5e':'#484e53'};
 function offset(p,d){return p.map((a,i)=>{let b=p[Math.max(0,i-1)],z=p[Math.min(p.length-1,i+1)],dx=z[0]-b[0],dy=z[1]-b[1],l=Math.hypot(dx,dy)||1;return[a[0]-dy/l*d,a[1]+dx/l*d]})}
 function sidewalk(r,side){let t=meta(r),v=t['sidewalk:'+side]||t['sidewalk:both'];if(v)return!['no','separate','none'].includes(v);return t.sidewalk==='both'||t.sidewalk===side||t.sidewalk==='yes'}
 function wear(r){for(let mark of r.wear){ctx.save();ctx.translate(mark.x,mark.y);ctx.rotate(mark.a);ctx.fillStyle='#25292c55';ctx.fillRect(-1.25,-Math.min(.75,r.w*.18),2.5,Math.min(1.5,r.w*.36));ctx.strokeStyle='#6b625622';ctx.lineWidth=.08;ctx.strokeRect(-1.25,-Math.min(.75,r.w*.18),2.5,Math.min(1.5,r.w*.36));ctx.restore();if(mark.manhole){ctx.beginPath();ctx.arc(mark.x,mark.y,.34,0,7);ctx.fillStyle='#24282a';ctx.fill();ctx.strokeStyle='#777269';ctx.lineWidth=.07;ctx.stroke();ctx.beginPath();ctx.arc(mark.x,mark.y,.19,0,7);ctx.strokeStyle='#111416';ctx.stroke()}}}
 for(let r of areas){let color=r[1]==='platform'?'#55524c':r[1]==='pedestrian'?(/sett|paving_stones/.test(r[3])?'#555047':'#494a48'):'#4b4b47';surface(ctx,r[0],color);if(detail){strokePoly(ctx,r[0],.12,'#292a28');let pat=ctx.createPattern(noise,'repeat');if(pat){ctx.save();path(ctx,r[0],true);ctx.clip();pat.setTransform(new DOMMatrix().scale(.075));ctx.globalAlpha=.72;ctx.fillStyle=pat;ctx.fillRect(r.box[0],r.box[1],r.box[2]-r.box[0],r.box[3]-r.box[1]);ctx.restore()}}}
 if(bridge){ctx.save();ctx.translate(.55,.75);for(let r of roads)if(!r[6])line(ctx,r[0],r.w+.65,'#090d1190');ctx.restore()}
 // Gehwege entstehen nur aus expliziten Sidewalk-Tags oder eigener OSM-Geometrie.
 for(let r of cars){for(let[side,sign]of[['left',-1],['right',1]])if(sidewalk(r,side)){let p=offset(r[0],sign*(r.w/2+.58));line(ctx,p,1.28,'#242725');line(ctx,p,1.10,'#67635a');line(ctx,p,.84,'#5c5a53')}}
 for(let r of paths){line(ctx,r[0],r.w+.16,'#282b2955');line(ctx,r[0],r.w,pathColor(r));if(detail&&r[1]==='track'&&!paved(r)&&r.w>1.7){for(let z of[-1,1])line(ctx,offset(r[0],z*r.w*.27),.28,'#302f2a88')}if(detail&&r[1]==='steps'){for(let i=1;i<r[0].length;i++){let a=r[0][i-1],b=r[0][i],dx=b[0]-a[0],dy=b[1]-a[1],l=Math.hypot(dx,dy);for(let d=.18;d<l;d+=.34){let x=a[0]+dx/l*d,y=a[1]+dy/l*d;line(ctx,[[x-dy/l*r.w/2,y+dx/l*r.w/2],[x+dy/l*r.w/2,y-dx/l*r.w/2]],.07,'#272927')}}}}
 // Alle Konturen zuerst, dann alle Flächen: gleichrangige Kreuzungen bleiben offen.
 for(let r of cars){let edge=r.kind==='street'?'#171a1d':r.kind==='driveway'?'#35342f':'#292d2f';line(ctx,r[0],r.w+(r.kind==='street'?.66:.18),edge)}for(let r of cars)if(r.kind==='street')line(ctx,r[0],r.w+.30,'#8a806f');for(let r of cars)line(ctx,r[0],r.w,carColor(r));
 if(!detail)return;
 let pat=ctx.createPattern(noise,'repeat');if(pat){pat.setTransform(new DOMMatrix().scale(.05));ctx.save();ctx.globalAlpha=.88;for(let r of cars)line(ctx,r[0],r.w,pat);ctx.restore()}
 for(let r of cars)wear(r);
 // Markierungen nur bei passender Straßenklasse bzw. explizitem Tag; an Knoten unterbrechen.
 for(let r of cars){let t=meta(r);if(t.lane_markings==='no'||r[12]==='yes'||r.w<5.4||(!['primary','secondary','tertiary','trunk'].includes(r[1])&&t.lane_markings!=='yes'))continue;let p=r[0];for(let i=1;i<p.length;i++){let a=p[i-1],b=p[i],dx=b[0]-a[0],dy=b[1]-a[1],l=Math.hypot(dx,dy);if(l<7)continue;for(let z=3;z+2<l-2;z+=6){let mid=[a[0]+dx*(z+1)/l,a[1]+dy*(z+1)/l];if(cars.some(q=>q!==r&&q[0].some((v,j)=>j>0&&distSeg(mid[0],mid[1],q[0][j-1],v)<q.w/2+1.3)))continue;line(ctx,[[a[0]+dx*z/l,a[1]+dy*z/l],[a[0]+dx*(z+2)/l,a[1]+dy*(z+2)/l]],.10,'#aaa896')}}}
 if(bridge)for(let r of roads)if(r[8]&&!r[6])for(let sign of[-1,1]){let p=offset(r[0],sign*(r.w/2+.15));line(ctx,p,.20,'#25282a');line(ctx,p,.08,'#9b9486')}
}
function rail(ctx,l,detail){if(l.meta?.[1])return;line(ctx,l,4.8,'#928674');line(ctx,l,3.8,'#6e6557');if(detail){ctx.setLineDash([.22,.7]);line(ctx,l,2.7,'#b9a58b');ctx.setLineDash([]);for(let i=1;i<l.length;i++){let a=l[i-1],b=l[i],dx=b[0]-a[0],dy=b[1]-a[1],d=Math.hypot(dx,dy);if(d<.1)continue;for(let z of [-1,1])line(ctx,[[a[0]-dy/d*.72*z,a[1]+dx/d*.72*z],[b[0]-dy/d*.72*z,b[1]+dx/d*.72*z]],.14,'#c5c6bd')}}}
function portal(ctx,r){let p=Array.isArray(r[0][0])?r[0]:r;if(p.length<2)return;let w=r.w||4;for(let j of [0,p.length-1]){let a=p[j],b=p[j===0?1:j-1],ang=Math.atan2(b[1]-a[1],b[0]-a[0]);ctx.save();ctx.translate(...a);ctx.rotate(ang);ctx.fillStyle='#77746b';ctx.fillRect(-.65,-w/2-.6,1.3,w+1.2);ctx.fillStyle='#242b2a';ctx.fillRect(-.48,-w/2,.9,w);ctx.fillStyle='#b9b29f';ctx.fillRect(-.75,-w/2-.65,.24,w+1.3);ctx.restore()}}
function building(ctx,b,detail){let p=b[0],height=Math.min(13,Math.max(2,(num(b[3])||2)*1.15)),ox=-height*.17,oy=-height*.30,roof=roofNew(b);if(!detail){surface(ctx,p,roof);return}let q=p.map(([x,y])=>[x+ox,y+oy]);ctx.save();ctx.translate(height*.34,height*.46);surface(ctx,p,'#162b2050');ctx.restore();for(let i=1;i<p.length;i++){let a=p[i-1],z=p[i];surface(ctx,[a,z,q[i],q[i-1]],z[0]>a[0]?'#857963':'#a39982');let len=Math.hypot(z[0]-a[0],z[1]-a[1]);if(len>3&&height>2.5){let n=Math.min(24,Math.floor(len/3));for(let j=1;j<=n;j++){let t=j/(n+1),x=a[0]+(z[0]-a[0])*t+ox*.38,y=a[1]+(z[1]-a[1])*t+oy*.38;ctx.fillStyle='#484e4d';ctx.fillRect(x-.36,y-.44,.72,.75)}}}surface(ctx,q,roof);ctx.save();path(ctx,q,true);ctx.clip();let bx=b.box,ww=bx[2]-bx[0],hh=bx[3]-bx[1],mx=(bx[0]+bx[2])/2+ox,my=(bx[1]+bx[3])/2+oy;let flat=/office|industrial|commercial|retail|garage|shed/.test(b[1])||b[2]==='flat';if(flat){ctx.fillStyle='#ffffff24';ctx.fillRect(bx[0]+ox+1,bx[1]+oy+1,Math.max(0,ww-2),Math.max(0,hh-2));if(ww>6&&hh>6){ctx.fillStyle='#545e5d';ctx.fillRect(mx-1.2,my-1,2.4,2);ctx.fillStyle='#c0c1b6';ctx.fillRect(mx-1,my-.8,2,1.6)}}else{let edge=[1,0],maxEdge=0;for(let i=1;i<p.length;i++){let dx=p[i][0]-p[i-1][0],dy=p[i][1]-p[i-1][1],l=Math.hypot(dx,dy);if(l>maxEdge){maxEdge=l;edge=[dx/l,dy/l]}}let ang=Math.atan2(edge[1],edge[0]),len=Math.hypot(ww,hh)+5;ctx.save();ctx.translate(mx,my);ctx.rotate(ang);ctx.fillStyle='#00000028';ctx.fillRect(-len,0,len*2,len);ctx.fillStyle='#ffffff0f';ctx.fillRect(-len,-len,len*2,len);ctx.strokeStyle='#e2b79a99';ctx.lineWidth=.25;ctx.beginPath();ctx.moveTo(-len,0);ctx.lineTo(len,0);ctx.stroke();ctx.strokeStyle='#35292025';ctx.lineWidth=.10;for(let z=-Math.min(80,len);z<Math.min(80,len);z+=.55){ctx.beginPath();ctx.moveTo(-len,z);ctx.lineTo(len,z);ctx.stroke()}ctx.restore();if(ww>5&&hh>5&&b[4]%3===0){ctx.fillStyle='#694b3b';ctx.fillRect(mx+.7,my-1.2,.9,1.3);ctx.fillStyle='#c1a08a';ctx.fillRect(mx+.7,my-1.2,.9,.28)}}ctx.restore();path(ctx,q,true);ctx.strokeStyle='#4a443b';ctx.lineWidth=.18;ctx.stroke()}
function tree(ctx,t,detail){let x=t[0],y=t[1],r=2.3+seeded(x+y)*1.6;ctx.fillStyle='#243b2860';ctx.beginPath();ctx.ellipse(x+1.4,y+1.8,r*1.1,r*.8,0,0,7);ctx.fill();ctx.fillStyle='#38593a';ctx.beginPath();ctx.arc(x,y,r,0,7);ctx.fill();if(detail)for(let i=0;i<6;i++){let a=i*1.047;ctx.fillStyle=['#557746','#69834a','#496a3c'][i%3];ctx.beginPath();ctx.arc(x+Math.cos(a)*r*.43,y+Math.sin(a)*r*.43,r*.63,0,7);ctx.fill()}}
const roofTile=document.createElement('canvas');roofTile.width=40;roofTile.height=38;{let r=roofTile.getContext('2d');r.strokeStyle='#171416aa';r.lineWidth=2.2;r.beginPath();r.moveTo(0,0);r.lineTo(40,0);r.moveTo(0,19);r.lineTo(40,19);r.moveTo(0,0);r.lineTo(0,19);r.moveTo(20,0);r.lineTo(20,19);r.moveTo(10,19);r.lineTo(10,38);r.moveTo(30,19);r.lineTo(30,38);r.stroke();r.fillStyle='#e2b46d0c';r.fillRect(2,2,16,14);r.fillRect(22,2,16,14);r.fillRect(12,21,16,14)}const palettes={alt:{roof:['#754332','#663629','#80523a','#59433f','#70432f'],wall:['#997b59','#92836e','#806b59','#9b8969']},limes:{roof:['#4b4c4a','#575752','#444949','#615c54'],wall:['#757168','#7c796f','#8a806e','#6b6b68']},gewerbe:{roof:['#484e50','#5d5d58','#696961','#3e4547'],wall:['#666b6b','#77736d','#5b6265']},zentrum:{roof:['#554b43','#4b514f','#656158','#6b3f32'],wall:['#807160','#73726e','#847d6e']},wohnen:{roof:['#713e2e','#794a35','#53372e','#3f4143','#604938','#623a2e'],wall:['#927b60','#816f5d','#8e826b','#786f62','#8f704f']}};
function shade(hex,k){if(!/^#[\da-f]{6}$/i.test(hex))return hex;let v=parseInt(hex.slice(1),16);return '#'+[v>>16,(v>>8)&255,v&255].map(n=>Math.max(0,Math.min(255,Math.round(n*k))).toString(16).padStart(2,'0')).join('')}
function validColor(s){if(/^#[0-9a-f]{6}$/i.test(s))return s;return {red:'#a6533d',brown:'#795545',grey:'#797a77',gray:'#797a77',black:'#4e4b49',white:'#e4ddc9',beige:'#d6c3a5',green:'#647d50',orange:'#c78246',yellow:'#d8c187',terracotta:'#a65d43'}[s]||null}
function strokePoly(ctx,p,w,col){path(ctx,p,true);ctx.lineWidth=w;ctx.strokeStyle=col;ctx.stroke()}
function groundArt(ctx,v){for(let g of v.g){path(ctx,g[0],true);for(let h of g[1]){ctx.moveTo(...h[0]);for(let p of h.slice(1))ctx.lineTo(...p);ctx.closePath()}ctx.fillStyle=['#35432f','#414b37','#484c3b','#514f3e'][g[2]];ctx.fill('evenodd');ctx.strokeStyle='#252d2444';ctx.lineWidth=.12;ctx.stroke()}for(let e of v.e){if(e[1]==='parking'){surface(ctx,e[0],'#414240');strokePoly(ctx,e[0],.22,'#252729');ctx.save();path(ctx,e[0],true);ctx.clip();let b=e.box;ctx.strokeStyle='#aaa08255';ctx.lineWidth=.10;let edge=e[0][1],a=e[0][0],angle=Math.atan2(edge[1]-a[1],edge[0]-a[0]);ctx.translate((b[0]+b[2])/2,(b[1]+b[3])/2);ctx.rotate(angle);let r=Math.min(100,Math.hypot(b[2]-b[0],b[3]-b[1]));ctx.beginPath();for(let y=-r;y<r;y+=11)for(let x=-r;x<r;x+=2.6){ctx.moveTo(x,y);ctx.lineTo(x,y+4.6)}ctx.stroke();ctx.restore()}else if(e[1]==='stream'){line(ctx,e[0],1.6,'#283f44');line(ctx,e[0],1.1,'#3f636b')}}}
function comicBuilding(ctx,b,detail){let p=b[0],box=b.box,ww=box[2]-box[0],hh=box[3]-box[1],id=b[4],style=palettes[b[5]]||palettes.wohnen,industrial=/industrial|commercial|office|retail|school|hospital|civic/.test(b[1]),small=/garage|shed|roof/.test(b[1]),levels=num(b[3])||(small?1:industrial?2:b[1]==='apartments'?4:2),height=Math.min(28,num(b[8])||levels*2.8),roof=validColor(b[6])||((industrial||small)?palettes.gewerbe.roof[id%4]:style.roof[id%style.roof.length]),wall=validColor(b[7])||style.wall[id%style.wall.length];if(!detail){surface(ctx,p,roof);strokePoly(ctx,p,.18,'#242126');return}let lift=Math.min(4.5,Math.max(.7,height*.16)),ox=-lift*.55,oy=-lift,q=p.map(([x,y])=>[x+ox,y+oy]);ctx.save();ctx.translate(1.15,1.35);surface(ctx,p,'#0b1014a8');ctx.restore();for(let i=1;i<p.length;i++){let a=p[i-1],z=p[i];surface(ctx,[a,z,q[i],q[i-1]],shade(wall,z[0]>a[0]?.68:.86));strokePoly(ctx,[a,z,q[i],q[i-1]],.16,'#1b191c')}surface(ctx,q,roof);strokePoly(ctx,q,.28,'#211d20');let mx=(box[0]+box[2])/2+ox,my=(box[1]+box[3])/2+oy,flat=industrial||small||levels>=4||b[2]==='flat';ctx.save();path(ctx,q,true);ctx.clip();ctx.fillStyle='#fff3c512';ctx.fillRect(box[0]+ox,box[1]+oy,ww,Math.max(1,hh*.42));ctx.fillStyle='#11151a14';ctx.fillRect(box[0]+ox,box[1]+oy+hh*.58,ww,hh*.42);if(flat&&ww>5&&hh>5){let units=Math.min(4,Math.max(1,Math.floor(ww*hh/150)));for(let i=0;i<units;i++){let x=mx+(i-(units-1)/2)*2.5,y=my+.3;ctx.fillStyle='#252a2d';ctx.fillRect(x-1,y-.65,2.1,1.45);ctx.fillStyle='#a9a58f';ctx.fillRect(x-.82,y-.82,1.75,1.12)}}else{let edge=[1,0],maxEdge=0;for(let i=1;i<p.length;i++){let dx=p[i][0]-p[i-1][0],dy=p[i][1]-p[i-1][1],l=Math.hypot(dx,dy);if(l>maxEdge){maxEdge=l;edge=[dx/l,dy/l]}}ctx.translate(mx,my);ctx.rotate(Math.atan2(edge[1],edge[0]));ctx.strokeStyle='#241d20';ctx.lineWidth=.24;ctx.beginPath();ctx.moveTo(-Math.hypot(ww,hh),0);ctx.lineTo(Math.hypot(ww,hh),0);ctx.stroke();ctx.strokeStyle='#f0c48b66';ctx.lineWidth=.11;ctx.beginPath();ctx.moveTo(-Math.hypot(ww,hh),-.18);ctx.lineTo(Math.hypot(ww,hh),-.18);ctx.stroke()}ctx.restore();}
function comicTree(ctx,t,detail){let x=t[0],y=t[1],r=2+seeded(x+y)*1.6;ctx.fillStyle='#11181288';ctx.beginPath();ctx.ellipse(x+r*.68,y+r*.58,r*1.2,r*.84,0,0,7);ctx.fill();ctx.beginPath();ctx.arc(x,y,r,0,7);ctx.fillStyle='#29392b';ctx.fill();if(detail){for(let i=0;i<8;i++){let a=i*.785,rr=r*(.52+seeded(i+x)*.2);ctx.beginPath();ctx.arc(x+Math.cos(a)*r*.44,y+Math.sin(a)*r*.44,rr,0,7);ctx.fillStyle=['#405138','#4d583b','#344635','#394a31'][i%4];ctx.fill();ctx.strokeStyle='#18261d99';ctx.lineWidth=.12;ctx.stroke()}ctx.fillStyle='#777b4c55';ctx.beginPath();ctx.arc(x-r*.28,y-r*.35,r*.44,0,7);ctx.fill()}}
function streetProps(ctx,v){
 for(let e of v.e){if(e[1]==='hedge'){line(ctx,e[0],.85,'#243226');line(ctx,e[0],.58,'#43533a')}else if(['wall','retaining_wall','fence'].includes(e[1])){line(ctx,e[0],.38,'#222225');line(ctx,e[0],.19,e[1]==='fence'?'#6d5b49':'#746d63')}}
 for(let p of v.d){if([...v.r].some(r=>!r[9]&&!r[7]&&r[10]===0&&r[0].some((a,i)=>i>0&&distSeg(p[0],p[1],r[0][i-1],a)<r.w/2+1.2)))continue;if(p[2]==='smalltree')comicTree(ctx,[p[0],p[1]],true);else{ctx.fillStyle='#1d2c20';ctx.beginPath();ctx.arc(p[0],p[1],.72,0,7);ctx.fill();ctx.fillStyle=p[2]==='planter'?'#674837':'#455638';ctx.beginPath();ctx.arc(p[0]-.12,p[1]-.15,.52,0,7);ctx.fill()}}
 for(let p of v.p){let[x,y,k]=p;ctx.save();ctx.translate(x,y);if(k==='street_lamp'){ctx.drawImage(lampGlow,-4.2,-4.2,8.4,8.4);line(ctx,[[.2,.3],[1.2,1.7]],.23,'#11131588');ctx.fillStyle='#292826';ctx.fillRect(-.12,-.14,.24,.28);ctx.fillStyle='#e0b56d';ctx.fillRect(-.24,-.42,.48,.28)}else if(k==='traffic_signals'){ctx.fillStyle='#242426';ctx.fillRect(-.26,-.32,.52,.64);ctx.fillStyle='#b45039';ctx.fillRect(-.17,-.22,.34,.19);ctx.fillStyle='#58784f';ctx.fillRect(-.17,.03,.34,.18)}else if(k==='bench'){ctx.fillStyle='#29241f';ctx.fillRect(-.9,-.35,1.8,.7);ctx.fillStyle='#765534';ctx.fillRect(-.8,-.25,1.6,.18);ctx.fillRect(-.8,.02,1.6,.18)}else if(k==='bus_stop'){ctx.fillStyle='#b49756';ctx.fillRect(-.2,-.25,.4,.5);if(p[3]==='yes'){ctx.fillStyle='#303638';ctx.fillRect(.4,-1.2,1.3,2.4);ctx.fillStyle='#566c6b';ctx.fillRect(.55,-1.05,1,2.1)}}else if(k==='bicycle_parking'){ctx.strokeStyle='#77776f';ctx.lineWidth=.12;for(let i=-1;i<=1;i++)ctx.strokeRect(i*.5,-.4,.32,.8)}else if(k==='crossing'&&(p[4]==='zebra'||p[5]==='zebra')){let best=Infinity,ang=0,w=4;for(let r of v.r){if(foot.has(r[1])||r[9]||r[7])continue;for(let i=1;i<r[0].length;i++){let a=r[0][i-1],b=r[0][i],d=distSeg(x,y,a,b);if(d<best){best=d;ang=Math.atan2(b[1]-a[1],b[0]-a[0]);w=r.w}}}if(best<2){ctx.rotate(ang);ctx.fillStyle='#aaa58f';for(let j=-w/2+.3;j<w/2-.2;j+=.55)ctx.fillRect(-1.1,j,2.2,.30)}}else if(k==='level_crossing'){ctx.fillStyle='#a9a28d';ctx.fillRect(-.2,-.2,.4,.4)}ctx.restore()}
}

// LoD2: immutable indexed XYZ surfaces in centimetres, prepared only when visible.
const modelViews=new WeakMap();
function buildingPath(rings){
  const shape=new Path2D();
  for(const p of rings){
    shape.moveTo(p[0][0],p[0][1]);
    for(let i=1;i<p.length;i++)shape.lineTo(p[i][0],p[i][1]);
    shape.closePath();
  }
  return shape;
}
function prepareModel(b){
  const [,xyz,parts]=b[11],v=[],zScale=.245/(1+Math.max(0,b[8]-12)*.033);
  // One parallel projection per building preserves shared eaves, hips and ridges.
  for(let i=0;i<xyz.length;i+=3){
    const h=xyz[i+2]/100;
    v.push([xyz[i]/100-h*zScale*.46,xyz[i+1]/100-h*zScale,h]);
  }
  const style=palettes[b[5]]||palettes.wohnen,id=b[4];
  const wall=validColor(b[7])||style.wall[id%style.wall.length];
  const flatBase=['#626971','#747472','#5e6263','#73706b'][id%4];
  const tiles=style.roof[id%style.roof.length];
  const result=[];
  for(const faces of parts){
    const walls=[],roofs=[];
    let depth=-Infinity,top=0;
    for(const [kind,...rings] of faces){
      const ids=rings[0],p=ids.map(i=>v[i]);
      const shape=buildingPath(rings.map(r=>r.map(i=>v[i])));
      if(kind<0){
        for(const [x,y,h] of p)depth=Math.max(depth,y+x*.46+h*zScale);
        continue;
      }
      let nx=0,ny=0,nz=0,longest=0,edge=0,low=Infinity,high=-Infinity;
      for(let j=0;j<ids.length;j++){
        const a=ids[j]*3,b=ids[(j+1)%ids.length]*3;
        const x=xyz[a],y=xyz[a+1],z=xyz[a+2],u=xyz[b],w=xyz[b+1],t=xyz[b+2];
        nx+=y*t-z*w;ny+=z*u-x*t;nz+=x*w-y*u;
        low=Math.min(low,z/100);high=Math.max(high,z/100);
        const length=Math.hypot(u-x,w-y)/100;
        if(length>longest){longest=length;edge=Math.atan2(w-y,u-x)}
      }
      top=Math.max(top,high);
      const box=bb(p),mx=(box[0]+box[2])/2,my=(box[1]+box[3])/2;
      if(!kind){
        const color=shade(wall,Math.sin(edge)*Math.cos(edge)>.02?.66:.9);
        walls.push({shape,color,edge,mx,my,length:longest,height:(high-low)*zScale,depth:my+.46*mx});
        continue;
      }
      const slope=Math.atan2(Math.hypot(nx,ny),Math.abs(nz));
      const flat=slope<.07;
      const light=(nx*.48+ny*.88)*Math.sign(nz)/(Math.hypot(nx,ny,nz)||1);
      const base=validColor(b[6])||(flat?flatBase:tiles);
      const color=shade(base,flat?1:1.13+.55*light);
      const axis=flat?edge:Math.atan2(nx,-ny);
      roofs.push({shape,color,axis,mx,my,flat,area:Math.abs(nz)/20000,
        span:Math.hypot(box[2]-box[0],box[3]-box[1]),slope:slope*180/Math.PI});
    }
    walls.sort((a,b)=>a.depth-b.depth);
    result.push({walls,roofs,depth,top});
  }
  result.sort((a,b)=>a.top-b.top||a.depth-b.depth);
  modelViews.set(b,result);
  return result;
}
function drawModel(ctx,b){
  const model=modelViews.get(b)||prepareModel(b),id=b[4];
  ctx.save();
  for(const part of model){
    for(const w of part.walls){
      ctx.fillStyle=w.color;ctx.fill(w.shape);
      ctx.strokeStyle='#241f22';ctx.lineWidth=.12;ctx.stroke(w.shape);
      if(w.length<3.6||w.height<.94||zoom<6)continue;
      ctx.save();ctx.clip(w.shape);ctx.translate(w.mx,w.my);ctx.rotate(w.edge);
      const count=Math.max(1,Math.floor(w.length/2.5));
      const rows=Math.min(8,Math.max(1,Math.round(w.height/1.05)));
      for(let j=0;j<count;j++)for(let k=0;k<rows;k++){
        const x=w.length*((j+.5)/count-.5)-.49,y=w.height*((k+.5)/rows-.5)-.24;
        ctx.fillStyle='#252126';ctx.fillRect(x,y,.99,.51);
        ctx.fillStyle=(j*19+id+k*13)%7===0?'#ffbf6a':'#536573';
        ctx.fillRect(x+.09,y+.10,.80,.30);
      }
      ctx.restore();
    }
    for(const r of part.roofs){
      ctx.fillStyle=r.color;ctx.fill(r.shape,'evenodd');
      if(zoom>=5&&r.area>4){
        ctx.save();ctx.clip(r.shape,'evenodd');
        ctx.translate(r.mx,r.my);ctx.rotate(r.axis);
        const gap=r.flat?3.5:.62;
        ctx.fillStyle=r.flat?'#171a231f':'#24121626';
        for(let t=-Math.ceil(r.span/gap);t*gap<r.span;t++)
          ctx.fillRect(-r.span,t*gap,2*r.span,.075);
        if(r.flat&&r.area>65){
          for(let i=0;i<Math.min(3,Math.ceil(r.area/350));i++){
            const x=-1.05+i*3;
            ctx.fillStyle='#191e2799';ctx.fillRect(x+.38,-.3,2.1,1.56);
            ctx.fillStyle='#aba99f';ctx.fillRect(x,-.75,2.1,1.45);
            ctx.fillStyle='#444b51';ctx.fillRect(x+.22,-.54,1.66,1);
            ctx.fillStyle='#858986';for(let j=0;j<4;j++)ctx.fillRect(x+.32+j*.4,-.54,.18,1);
          }
        }else if(!r.flat&&r.area>40&&id%4!==0){
          ctx.fillStyle='#201e26aa';ctx.fillRect(.45,.22,1.1,1.15);
          ctx.fillStyle='#412e28';ctx.fillRect(0,-.55,.93,1.33);
          ctx.fillStyle='#bd9676';ctx.fillRect(-.08,-.63,1.05,.86);
          ctx.fillStyle='#38292a';ctx.fillRect(.1,-.45,.69,.49);
        }
        ctx.restore();
      }
      ctx.strokeStyle='#221f24';ctx.lineWidth=.18;ctx.stroke(r.shape);
      ctx.save();ctx.clip(r.shape,'evenodd');ctx.strokeStyle=r.flat?'#d1c9a98c':'#f1bb835e';
      ctx.lineWidth=r.flat?.48:.29;ctx.stroke(r.shape);ctx.restore();
    }
  }
  ctx.restore();
}
function drawBlocks(ctx,v,detail){
  const blocks=[...v.b,...v.h].sort((a,b)=>a.box[3]-b.box[3]);
  if(detail)for(const b of v.h){
    if(!b[11])continue;
    ctx.save();ctx.translate(Math.min(4,b[8]*.22),Math.min(6,b[8]*.31));
    ctx.fillStyle='#0b10148c';
    for(const p of b.plans)ctx.fill(p,'evenodd');
    ctx.restore();
  }
  for(const b of blocks){
    if(!b[11])comicBuilding(ctx,b,detail);
    else if(detail&&hallSite.ids.has(b[9])){
      if(b[9]===hallSite.main)hallSite.draw(ctx);
    }
    else if(detail)drawModel(ctx,b);
    else{
      ctx.fillStyle=validColor(b[6])||roofColor(b);
      for(const p of b.plans)ctx.fill(p,'evenodd');
    }
  }
}
// BEGIN RABEN
const pubSite=(()=>{
// Coordinates are local game metres. The site follows OSM 381892550 and the
// measured LoD2 solids. Brickwork, courtyard furniture and well are interpretations.
let rise=.245,lean=.46,style=1,g,previewCar=true;
const ink='#201921';
const P=(x,y,z=0)=>[x-z*rise*lean,y-z*rise];
function rect(x,y,w,h,col){g.fillStyle=col;g.fillRect(x,y,w,h)}
function poly(points,fill,edge,width=.04){
  g.beginPath();for(const [x,y] of points)g.lineTo(x,y);g.closePath();
  if(fill){g.fillStyle=fill;g.fill()}if(edge){g.lineWidth=width;g.strokeStyle=edge;g.stroke()}
}
function pen(points,col,w=.045){g.beginPath();for(const [x,y] of points)g.lineTo(x,y);g.strokeStyle=col;g.lineWidth=w;g.stroke()}
function circ(x,y,r,col,edge,w=.04){g.beginPath();g.arc(x,y,r,0,Math.PI*2);g.fillStyle=col;g.fill();if(edge){g.lineWidth=w;g.strokeStyle=edge;g.stroke()}}
function glow(x,y,r,inner,mid='#ff9a2738'){
  const a=g.createRadialGradient(x,y,0,x,y,r);a.addColorStop(0,inner);a.addColorStop(.4,mid);a.addColorStop(1,'#ffb73f00');
  rect(x-r,y-r,2*r,2*r,a);
}
function txt(word,x,y,size,color,face='bold',max=50){
  g.save();g.translate(x,y);g.scale(.01,.01);g.fillStyle=color;
  g.font=face+' '+Math.round(100*size)+'px "Trebuchet MS",Arial,sans-serif';
  g.textAlign='center';g.textBaseline='middle';g.fillText(word,0,0,max*100);g.restore();
}
function raven(x,y,s,color='#161520'){
  g.save();g.translate(x,y);g.scale(s/100,s/100);
  for(const k of [-1,1]){
    g.save();g.scale(k,1);g.fillStyle=color;
    g.fill(new Path2D('M 9 2 Q 34 -43 64 -23 L 59 -3 L 54 -17 L 49 -6 L 44 -15 L 39 -5 L 35 -12 Q 19 -3 10 17 Z'));g.restore()
  }
  g.fillStyle=color;g.fill(new Path2D('M-16 5 Q-23 -29 0 -33 L-1 -42 L5 -34 L11 -39 L10 -30 Q24 -25 15 10 L3 15Z'));
  for(const k of [-1,1]){circ(k*7,-11,5,'#fff7dd');circ(k*7+1,-11,2,ink)}
  poly([[-10,1],[0,-4],[11,1],[3,18],[-1,18]],'#f6a82a','#6e361e',1.25);
  pen([[-5,1],[4,2]],'#ffe197',2);g.restore()
}
function facade(a,b,z,paint){
  const u=P(...a,z),v=P(...b,z),w=Math.hypot(b[0]-a[0],b[1]-a[1]);
  g.save();g.transform((v[0]-u[0])/w,(v[1]-u[1])/w,lean*rise,rise,...u);
  const c=g.createLinearGradient(0,0,0,z);c.addColorStop(0,'#956338');
  c.addColorStop(.28,'#e5b534');c.addColorStop(1,'#b77a28');
  rect(0,0,w,z,c);g.strokeStyle=ink;g.lineWidth=.085;g.strokeRect(0,0,w,z);
  for(let i=0;i<200;i++)rect(seeded(i+4)*w,seeded(i+1)*z,.02+seeded(i)*.07,.02,i%2?'#ffe9bd30':'#6f3a2526');
  rect(0,z-.28,w,.28,'#5b5048');rect(0,z-.29,w,.037,'#b29772');
  for(const x of [0,w-.12])rect(x,0,.12,z,'#3a2820');
  rect(0,0,w,.17,'#382423');rect(0,.17,w,.13,'#271b2080');paint(w,z);g.restore()
}
function windowPane(x,y,w,h,lit=true){
  rect(x-.08,y-.05,w+.16,h+.14,'#291c22');rect(x-.04,y-.03,w+.08,h+.07,'#bdbeb1');
  rect(x+.045,y+.045,w-.09,h-.09,'#301e1a');
  const shade=g.createLinearGradient(0,y,0,y+h);
  shade.addColorStop(0,lit?'#92421e':'#222535');shade.addColorStop(.75,lit?'#ffb24c':'#495765');shade.addColorStop(1,lit?'#ffe7a4':'#313b47');
  rect(x+.115,y+.12,w-.23,h-.23,shade);
  if(lit){
    for(let i=0;i<7;i++){const f=(w-.23)/7;rect(x+.115+f*i,y+.12,f-.02,h*.24,'#fff4c35c');circ(x+.115+f*(i+.5),y+.12+h*.24,f*.48,'#fff2bf94')}
    for(let i=0;i<5;i++){const u=x+.14+(w-.36)*i/4,k=.09+i%3*.045;
      rect(u,y+h-.12-k,.065,k,'#4e2f23');rect(u+.02,y+h-.16-k,.022,.05,'#4e2f23')}
  }
  rect(x+w*.5-.026,y+.1,.052,h-.19,'#412720');rect(x+.09,y+h*.43,w-.18,.055,'#3a2724');
  rect(x-.1,y+h,w+.2,.09,'#a6a296');rect(x-.1,y+h+.09,w+.2,.075,'#462d2699');
}
function pubSign(w){
  const bg='#fff6d8';
  rect(.2,.72,w-.18,1.08,'#3a1c24a0');rect(.1,.59,w-.2,1.07,ink);rect(.15,.64,w-.3,.95,bg);
  rect(.16,1.51,w-.32,.055,'#ac965e');
  {
    txt('Zum',.85,1.18,.61,'#181619','italic 900',1.24);
    txt('Raben',2.98,1.17,.65,'#181619','italic 900',1.91);
    raven(1.713,.974,.96);
    for(let j=0;j<3;j++){rect(4.01+j*.48,.92,.4,.32,['#e2cb91','#215546','#a75332'][j]);rect(4.06+j*.48,1.038,.3,.055,'#fff4d8')}
  }
  for(const p of [.12,.375,.63,.88]){
    const x=p*w;
    pen([[x,.14],[x-.12,.43],[x-.12,.72]],'#4d3e2e',.047);
    rect(x-.26,.42,.3,.15,'#27272d');rect(x-.24,.55,.26,.055,'#fffbd9');
    poly([[x-.21,.6],[x-.05,.6],[x+.42,1.54],[x-.61,1.54]],'#fff7bd54');
    glow(x-.1,.64,.65,'#fffacc94','#ffdc8429')
  }
}
function wing(w,z){
  for(const f of [.18,.415,.64,.88])rect(w*f,.04,.1,.76,'#46312a');
  pubSign(w);
  windowPane(w*.44,1.99,1.19,1.93);windowPane(w*.718,1.99,1.19,1.93);
  rect(.29,1.92,.55,.57,'#e1ba7d');rect(.35,1.98,.43,.45,'#463628');
  for(let j=0;j<6;j++)rect(.35,2+j*.065,.43,.018,'#a5a18e');
  rect(.64,2.96,1.27,1.44,'#241e1e');rect(.7,3.01,1.15,1.28,'#818982');rect(.73,3.05,1.09,.24,'#eee4c6');
  rect(1.48,3.4,.26,.62,'#393742');
  for(let j=0;j<3;j++)for(let i=0;i<4;i++)rect(.77+i*.17,3.43+j*.19,.12,.12,['#ecd7a2','#9c473b','#3b625d'][i%3]);
  rect(.96,4.07,.46,.12,'#201929');
}
function entrance(w,z){
  rect(.24,2.05,1.56,2.85,'#432623');rect(.36,2.17,1.32,2.73,'#205047');
  windowPane(.49,2.35,1.06,1.46);rect(.51,4,.98,.69,'#153e37');circ(1.49,4,.065,'#ffd168');
  windowPane(2.05,2.26,.98,1.62);windowPane(.46,.51,.89,1.13,false);windowPane(1.96,.51,.89,1.13,true);
  rect(1.68,1.76,.52,.45,'#10282c');txt('11',1.94,1.99,.32,'#fff6dc','800');
  rect(.02,1.87,.35,.72,'#382622');rect(.07,1.98,.25,.5,'#fff4bd');glow(.18,2.15,.86,'#fff8c36b');
}
function tiledRoof(pts,hue,ang){
  const r=pts.map(p=>P(...p));
  const box=bb(r),x=(box[0]+box[2])/2,y=(box[1]+box[3])/2;
  poly(r,hue,ink,.088);g.save();g.clip();g.translate(x,y);g.rotate(ang);
  const radius=Math.ceil(Math.hypot(box[2]-box[0],box[3]-box[1])/2)+1;
  for(let i=-Math.ceil(radius/.31);i<radius/.31;i++){
    const t=i*.31;
    rect(-radius,t,2*radius,.035,'#30172260');rect(-radius,t+.035,2*radius,.028,'#ffcd934a');
    for(let j=-Math.ceil(radius/.32);j<radius/.32;j++){
      const left=.32*j+(i%2?.15:0),k=seeded(i*276+j);
      rect(left,t+.022,.023,.274,'#3f1b1e49');
      rect(left+.024,t+.06,.291,.239,k>.5?'#ffcc8730':'#42182426')
    }
  }
  g.restore();poly(r,null,'#321f24',.07)
}
function roofs(b,partIndex=0,ang=0){
  const [,xyz,parts]=b[11];
  const colors=['#7c3e30','#ae5036','#8c4230'];
  let i=0;
  for(const [kind,ring] of parts[partIndex])if(kind===1){
    const pts=ring.map(j=>xyz.slice(3*j,3*j+3).map(v=>v/100));
    tiledRoof(pts,colors[(i++)%3],ang);
  }
  const ridge=[...new Set(parts[partIndex].flatMap(f=>f[0]===1?f[1]:[]))].filter(i=>xyz[i*3+2]>=Math.round(b[8]*100)-1);
  if(ridge.length===2){
    const a=ridge.map(j=>P(...xyz.slice(j*3,j*3+3).map(v=>v/100)));
    pen(a,'#542c25',.18);pen(a,'#e39061',.085)
  }
}
const parked={x:245.25,y:730.3,a:.31},fountain={x:236.12,y:722.67,r:.90};
function yardBlocked(x,y){
  if(Math.abs(x-240)>9||Math.abs(y-726)>9)return false;
  const dx=x-parked.x,dy=y-parked.y,cs=Math.cos(parked.a),sn=Math.sin(parked.a);
  return (previewCar && Math.abs(dx*cs+dy*sn)<1.07 && Math.abs(dy*cs-dx*sn)<2.33)
    ||Math.hypot(x-fountain.x,y-fountain.y)<fountain.r+.18;
}
function paving(){
  const pts=[[231.96,719.11],[235.49,715.26],[241.88,719.75],[249.65,727.61],
    [246.73,735.39],[245.33,735.33],[238.2,727.53],[232.24,720.72]];
  g.save();poly(pts,'#676461','#37373b',.073);g.clip();
  // Subdued, weathered paving. Leave the corner around the well open.
  g.save();g.translate(236,722);g.rotate(.822);
  for(let i=-22;i<24;i++)for(let j=-13;j<33;j++){
    const x=j*.53+(i%2?.265:0),y=i*.335;
    rect(x,y,.514,.319,['#ddd4b920','#080b1518','#dbcdaa14','#d9cdb412'][Math.floor(seeded(i*99+j)*4)])
  }
  g.restore();
  for(let k=0;k<4;k++){
    const x=parked.x-k*1.95,y=parked.y-k*1.82;
    for(const side of [-.61,.61]){
      const ax=x+side*.952,ay=y+side*.305;
      pen([[ax-.49,ay+1.52],[ax+.5,ay-1.58]],'#2a292c1f',.22)
    }
  }
  for(let j=0;j<5;j++){
    const x=parked.x+(.5-j)*1.95,y=parked.y+(.5-j)*1.82;
    g.save();g.translate(x,y);g.rotate(parked.a);
    rect(-.055,-2.36,.11,4.72,'#e1ddc2b9');
    for(let i=0;i<34;i++)rect(-.06,-2.36+4.64*seeded(j*58+i),seeded(88+i)*.13,.02+.12*seeded(i+71),'#605e57a6');
    rect(j===4?0:-.29,-2.36,j===4||j===0?.29:.58,.092,'#e4dfc5bf');g.restore()
  }
  g.restore();
  pen([[232.26,720.66],[245.4,735.22],[246.51,735.27]],'#b1a895',.17);
  poly([[233.77,721.34],[236.41,719.3],[236.91,719.96],[234.24,722]],'#493838',ink);
  for(let i=0;i<2;i++)pen([[234.06-i*.16,721.77-i*.21],[236.75-i*.16,719.74-i*.21]],'#d3b27e',.18);
  glow(235.66,721.38,3.8,'#ffb34172');glow(239.5,722,4.2,'#ffaf473d')
}
function dryBasin(){
  const {x,y,r}=fountain;
  const [u,v]=P(x,y,.6);
  circ(x+.2,y+.15,r+.09,'#1713188c');
  for(let j=0;j<12;j++){
    const t=j/12;
    circ(...P(x,y,t*.58),r-.045,j%4===0?'#423f39':['#706857','#706756','#817560'][Math.floor(j/4)],j===0?ink:null,.05)
  }
  for(let i=0;i<3;i++)for(let j=0;j<6;j++){
    const a=(j+.21+(i%2)*.49)*Math.PI/6;
    const dx=x+Math.cos(a)*.852,dy=y+Math.sin(a)*.852;
    pen([P(dx,dy,i*.19),P(dx,dy,i*.19+.17)],'#4c463d',.026)
  }
  circ(u,v,r,'#443e36','#1f1b1b',.055);
  circ(u,v,.686,'#2c2725');
  g.save();g.clip();
  // Recessed dirt floor, inner stone courses and scattered dead leaves.
  const floor=g.createRadialGradient(u-.09,v+.45,.02,u,v,.82);
  floor.addColorStop(0,'#79644b');floor.addColorStop(.68,'#48382e');floor.addColorStop(1,'#211d1a');
  circ(u-.09,v+.17,.571,floor);
  for(let j=0;j<30;j++){
    const a=seeded(j)*6.28,dist=Math.sqrt(seeded(j+72))*.49;
    const tx=u-.06+Math.cos(a)*dist,ty=v+.13+Math.sin(a)*dist;
    const r=.014+.045*seeded(j+68);
    circ(tx,ty,r,['#4a4031','#9a7951','#4c4a34','#292422','#675743'][j%5])
  }
  for(let i=0;i<6;i++)pen([[u-.18+i*.105,v+.13],[u-.18+i*.105,v+.27]],'#1c1817',.041);
  g.restore();
  const stone=(a,p)=>[u+Math.cos(a)*p,v+Math.sin(a)*p];
  for(let i=0;i<15;i++){
    const a=i/15*Math.PI*2+.014,b=(i+1)/15*Math.PI*2-.014,m=(a+b)/2;
    const q=.66+.04*seeded(i);
    const rim=[stone(a,q),stone(a,.881),stone(m,i===5||i===12?.802:.89+seeded(42+i)*.026),stone(b,.877),stone(b,q),stone(m,q-.022)];
    poly(rim,['#ae9b7f','#90816c','#aa9e85','#88796a','#a39880'][i%5],'#51483f',.016);
    pen(rim.slice(1,4),'#d0bfa077',.025);
    if(i%3===0)pen([stone(a+.18,q),stone(a+.14,.746),stone(a+.24,.79),stone(a+.19,.84)],'#51483d',.024);
    if(i===14||i===9||i===8||i===3)for(let k=0;k<12;k++)circ(...stone(a+.34*seeded(k),q+.10*seeded(k+7)),.02+.03*seeded(55+k),'#535231bd')
  }
  for(let j=0;j<23;j++){
    const t=j*.28,ax=x+.92*Math.cos(t),ay=y+.92*Math.sin(t);
    if(j<5||j>8&&j<13)pen([[ax,ay],[ax+.1*seeded(j),ay-.12*seeded(j+10)]],'#73713d',.04)
  }
}
function parkedCar(){
  const {x,y,a}=parked;
  const cos=Math.cos(a),sin=Math.sin(a);
  const local=(u,v,z)=>P(x+u*cos-v*sin,y+v*cos+u*sin,z);
  const panel=(vertices,color,edge=ink,weight=.055)=>poly(vertices.map(p=>local(...p)),color,edge,weight);
  const shape=[[-.86,-1.9],[-.65,-2.14],[.64,-2.14],[.88,-1.91],[.91,1.77],[.75,2.1],[-.72,2.1],[-.91,1.86]];
  poly(shape.map(([u,v])=>local(u+.24,v+.32,0)),'#11101a88');
  for(let j=0;j<6;j++)poly(shape.map(([u,v])=>local(u,v,.09+j*.13)),j===0?'#201e23':j===1?'#434249':'#989792',j===0?ink:null,.075);
  poly(shape.map(([u,v])=>local(u,v,.8)),'#d7d5ca',ink,.065);
  const top=[[-.704,-.57,1.41],[.704,-.57,1.41],[.703,1.09,1.4],[-.703,1.09,1.4]];
  panel([[-.8,-1.37,.81],[.8,-1.37,.81],top[1],top[0]],'#364955');
  for(const s of [-1,1]){
    panel([[.81*s,-1.27,.83],[.7*s,-.6,1.41],[.7*s,1.06,1.41],[.82*s,1.49,.8]],'#2a363e');
    pen([local(.7*s,.25,1.39),local(.825*s,.25,.83)],'#b9bbaf',.055);
    pen([local(.77*s,-1.19,.84),local(1.02*s,-.97,.85)],'#33363a',.107);
    pen([local(.67*s,-1.93,.84),local(.37*s,-2.01,.84)],'#fff0bb',.105);
    pen([local(.71*s,2.03,.73),local(.42*s,2.03,.73)],'#9e3529',.14)
  }
  panel([top[2],top[3],[-.75,1.68,.82],[.75,1.68,.82]],'#303944');
  panel(top,'#e5e3d8','#685e59',.048);
  pen([local(-.54,-.48,1.42),local(-.54,.99,1.42)],'#ffffffbb',.09);
  pen([local(-.28,2.06,.53),local(.28,2.06,.53)],'#f3eddc',.12);
}
function shrub(x,y,r){
  circ(x+.2,y+.18,r*1.14,'#140c1c6b');
  circ(x,y,r,'#1c2a22',ink,.032);
  for(let j=0;j<20;j++){
    const a=seeded(j)*6.28,k=Math.sqrt(seeded(j+4))*.8;
    circ(x+Math.cos(a)*r*k,y+Math.sin(a)*r*k,r*(.2+.22*seeded(j+25)),['#2d4736','#445c37','#586c3a','#334f33'][j%4]);
    if(j%4===1)circ(x+Math.cos(a)*r*k,y+Math.sin(a)*r*k,.048,'#b76645')
  }
}
function blade(){
  const [x,y]=P(230.38,718.32,4.1);
  pen([[x+.92,y-.12],[x-.2,y-.12],[x-.2,y+.45]],ink,.083);
  circ(x,y+.49,.8,ink,ink,.055);circ(x,y+.49,.728,'#edc167','#f6d692',.065);
  raven(x,y+.5,.98,ink);txt('RABEN',x,y+.87,.195,ink,'900')
}
function landmark(){
  const b=id=>HP.buildings.find(o=>o[9]==='DEHE06200000'+id);
  const house=b('jq9V'),porch=b('jq9Y'),joint=b('jq9Z'),annex=b('jqa0');
  // The neighbouring flat roof belongs to the same cadastral object as the pub wing.
  paving();
  const parts=modelViews.get(annex)||prepareModel(annex);
  modelViews.set(annex,parts.filter(p=>p.top<5));
  drawModel(g,annex);
  modelViews.set(annex,parts);
  for(let j=0;j<9;j++)shrub(242.14+.72*j,722.73+.645*j,.55);
  const L=[229.52,716.34],C=[232.66,720.13],R=[240.65,714.01];
  facade(L,C,6.66,(w,z)=>{
    for(let j=0;j<3;j++){
      windowPane(.46+j*1.44,.8,.93,1.86,j===1);
      windowPane(.46+j*1.44,3.9,.93,1.95,j!==1)
    }
    for(const x of [.15,1.63,3.07,w-.22])rect(x,0,.1,3.56,'#40261e');
    rect(0,3,w,.17,'#3e2a23');rect(0,3.29,w,.09,'#63402d');
  });
  const peak=P(231.09,718.24,9.35);
  poly([P(...L,6.66),peak,P(...C,6.66)],'#c88c34',ink,.09);
  pen([peak,P(231.09,718.24,6.66)],'#452b23',.12);
  facade(C,R,6.66,(w,z)=>{
    for(let i=0;i<4;i++){windowPane(.47+i*2.35,.61,1.02,1.84,i!==2);rect(.1+i*2.38,0,.11,3.13,'#442d22')}
    rect(0,2.74,w,.15,'#482721')
  });
  roofs(house,0,-.674);
  facade([235.44,718.01],[236.23,719.02],4.31,()=>{});
  facade([236.23,719.02],[237.58,718.01],4.31,()=>{});
  poly(joint[0].map(p=>P(...p,4.31)),'#614a3b',ink);
  facade([232.8,720.02],[233.8,721.35],4.91,(w,z)=>{rect(.15,1.9,w-.35,1.68,'#232a28');txt('BAR',w/2,2.6,.41,'#ffe095')});
  facade([233.8,721.35],[236.44,719.35],4.91,entrance);
  roofs(porch,0,-.638);
  facade([237.58,718.01],[241.79,721.8],4.62,wing);
  poly([P(241.79,721.8,4.62),P(243.5,720.02,6.75),P(245.14,718.24,4.75)],'#875833',ink,.08);
  roofs(annex,1,.735);
  if(rise<.5)blade();
  shrub(233.96,721.67,.43);shrub(237.34,720.02,.37);
  dryBasin();if(previewCar)parkedCar()
}
function drawDistrict(ctx,v,detail){
  if(!style||!detail){drawBlocks(ctx,v,detail);return}
  // The old generated tree overlapped the parked car. Keep the hedge along the wall.
  v.d=[...v.d].filter(p=>!(p[2]==='smalltree'&&p[0]===244.83&&p[1]===727.92));
  g=ctx;
  const ids=new Set(['jq9V','jq9Y','jq9Z','jqa0'].map(n=>'DEHE06200000'+n));
  drawBlocks(ctx,{...v,h:[...v.h].filter(b=>!ids.has(b[9]))},detail);
  g.save();g.lineJoin='round';g.lineCap='round';landmark();g.restore()
}

previewCar=false;
return {draw:drawDistrict,blocked:yardBlocked,parked}})();
// END RABEN
// BEGIN RATHAUS
// Fachwerkstudie in Metern. Lokaler Nullpunkt ist die Vorderkante der Laube.
// x nach rechts, y auf den Vorplatz, z nach oben. Näherung der LoD2-Körper
// DEHE06200000jqfA, jqfB und jqfw. Die Nachbarbebauung ist ausgeblendet.
const Rathaus = (() => {
  const site = { origin: [334.37,616.94], right:[.8904,-.4552], out:[.4552,.8904], osm:381892397 };
  function draw(ctx, {azimuth,elevation,night,scale,dx,dy,street=null}) {
    const g=ctx, a=azimuth*Math.PI/180, e=elevation*Math.PI/180;
    const c=Math.cos(a),s=Math.sin(a);
    let l=street?1:Math.sin(e),h=street?street.rise:Math.cos(e);
    const P=([x,y,z=0])=>[x*c-y*s,(x*s+y*c)*l-z*h];
    const tone=(d,n)=>night?n:d, ink='#1c1822', wood=tone('#39272a','#281e26'), gold='#f5cb84';
    let seed=81425;
    function R(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296}
    const pick=arr=>arr[Math.floor(R()*arr.length)];
    g.save();g.translate(dx,dy);g.scale(scale,scale);g.lineCap='round';g.lineJoin='round';
    function path(q,close=true){g.beginPath();for(const [x,y] of q)g.lineTo(x,y);if(close)g.closePath()}
    function poly(q,b,k,w=.035){path(q);if(b){g.fillStyle=b;g.fill()}if(k){g.lineWidth=w;g.strokeStyle=k;g.stroke()}}
    function line(q,k,w=.04){path(q,false);g.lineWidth=w;g.strokeStyle=k;g.stroke()}
    function face(q,b,k,w){poly(q.map(P),b,k,w)}
    function bar(q,k,w){line(q.map(P),k,w)}
    function rect(x,y,w,b,col){g.fillStyle=col;g.fillRect(x,y,w,b)}
    function oval(x,y,rx,ry,col,edge,w=.02){g.beginPath();g.ellipse(x,y,rx,ry,0,0,2*Math.PI);g.fillStyle=col;g.fill();if(edge){g.strokeStyle=edge;g.lineWidth=w;g.stroke()}}
    function grad(x,y,X,Y,...colors){
      const gr=g.createLinearGradient(x,y,X,Y);colors.forEach((v,i)=>gr.addColorStop(i/(colors.length-1),v));return gr
    }
    function halo(x,y,r,col,mid,aspect=1){
      g.save();g.translate(x,y);g.scale(1,aspect);
      const gr=g.createRadialGradient(0,0,0,0,0,r);
      gr.addColorStop(0,col);gr.addColorStop(.38,mid);gr.addColorStop(1,'#00000000');
      rect(-r,-r,r*2,r*2,gr);g.restore()
    }
    function light(p,r){
      if(!night)return;
      const [x,y]=P(p);g.save();g.globalCompositeOperation='lighter';
      halo(x,y,r,'#ffb94688','#ff86232c');halo(x,y,r*.33,'#fff6baa3','#ffad4944');g.restore()
    }
    // Draw any flat detail in two local coordinates on a projected 3D plane.
    function plane(o,u,v,f){
      const [x,y]=P(o),[ux,uy]=P(u),[vx,vy]=P(v);
      if(Math.abs(ux*vy-uy*vx)<.00001)return;
      g.save();g.transform(ux,uy,vx,vy,x,y);f();g.restore()
    }
    const front=(y,f)=>plane([0,y,0],[1,0,0],[0,0,1],f);
    const side=(x,f)=>plane([x,0,0],[0,1,0],[0,0,1],f);
    const floor=(z,f)=>plane([0,0,z],[1,0,0],[0,1,0],f);
    function word(str,x,y,size,color,width,style='bold',family='Georgia'){
      g.save();g.translate(x,y);g.scale(.005,-.005);g.fillStyle=color;
      g.textAlign='center';g.textBaseline='middle';g.font=style+' '+Math.round(200*size)+'px '+family+', serif';g.fillText(str,0,0,200*width);g.restore();
    }
    function box(x,y,z,w,d,b,top,fr,rt,edge=ink,weight=.024){
      face([[x+w,y,z],[x+w,y+d,z],[x+w,y+d,z+b],[x+w,y,z+b]],rt,edge,weight);
      face([[x,y+d,z],[x+w,y+d,z],[x+w,y+d,z+b],[x,y+d,z+b]],fr,edge,weight);
      face([[x,y,z+b],[x+w,y,z+b],[x+w,y+d,z+b],[x,y+d,z+b]],top,edge,weight)
    }
    const beam=(x,y,X,Y,t=.14)=>{
      line([[x,y-.025],[X,Y-.025]],'#241a26a6',t+.03);
      line([[x,y],[X,Y]],wood,t);
      line([[x-t*.24,y+t*.22],[X-t*.24,Y+t*.22]],'#c6946e52',.018)
    };
    function shadow(x,y,w,d){
      floor(.01,()=>{path(base);g.clip();oval(x+.06,y+.06,w,d,'#100d235e');oval(x,y,w*.77,d*.77,'#130d2352')})
    }
    const base=street?street.perimeter:[[-7.16,-9.95],[-1.85,-9.95],[-.65,-7.42],[7.99,-7.42],[7.99,2.52],[6.26,4.27],[-5.28,5.86],[-7.16,4.42]];
    function paving(){
      if(!street){
      const bottom=base.map(([x,y])=>[x,y,-.44]);
      g.save();
      g.shadowColor='#03040bd9';g.shadowBlur=scale*.74;g.shadowOffsetY=scale*.4;
      face(bottom,'#141422');g.restore();
      for(let i=1;i<base.length-1;i++){
        face([bottom[i],bottom[i+1],base[i+1],base[i]], i<4?'#151725':'#2a2a3a',ink,.03);
        bar([base[i],base[i+1]],'#9c806d',.13)
      }
      }
      floor(0,()=>{
        path(base);g.clip();rect(-9,-12,20,20,tone('#938073','#434054'));
        const palette=night?['#575163','#4a495c','#494b61','#545568','#48465a','#565264']:['#c6af98','#b4a090','#c6b5a2','#bda795','#c4b39b'];
        for(let j=-38;j<25;j++)for(let i=-16;i<17;i++){
          const x=i*.51+(j%2)*.255,y=j*.265;
          rect(x,y,.493,.251,pick(palette));rect(x,y,.49,.013,'#fff4dd30')
        }
        // Border stones and small fan-shaped paving course around the tree.
        line(base.concat([base[0]]),tone('#998779','#39374b'),.52);
        for(let j=0;j<base.length;j++){
          const [x,y]=base[j],[X,Y]=base[(j+1)%base.length];
          const n=Math.ceil(Math.hypot(X-x,Y-y)/.53);
          for(let i=0;i<n;i++){
            const t=(i+.05)/n,T=(i+.96)/n;
            line([[x+(X-x)*t,y+(Y-y)*t],[x+(X-x)*T,y+(Y-y)*T]],tone('#ddc9ae','#696678'),.185)
          }
        }
        oval(-5.84,1.42,.97,.97,'#392b2b','#a59882',.13);
        for(let i=0;i<32;i++){
          const A=i*.19635;line([.9,1.04].map(r=>[-5.84+Math.cos(A)*r,1.42+Math.sin(A)*r]),'#3a3038',.027)
        }
        poly([[-6.3,-2.62],[7.4,-5.2],[7.4,-1.47],[4.3,.32],[.56,1.5],[-5,1.17],[-7.8,.4]],'#10112642');
        for(const [x,y,w] of [[3,-1.52,10],[-3.72,-2.64,5.16],[1.45,-.04,5]]){
          rect(x-w/2,y-.4,w,1.65,grad(0,y-.1,0,y+1.25,'#17101cd0','#1b15244d','#00000000'))
        }
        if(!night){
          poly([[-6.3,-2.62],[7.28,-1.47],[7.96,-.44],[7.96,.6],[5.66,.35],[4.96,1.56],[2.12,1.56],[1.76,1.14],[.99,1.24],[.03,.82],[-1.11,-1.05],[-5.37,-1.05]],'#1c19353b');
          for(let i=0;i<18;i++)oval(-4.9+Math.cos(1.43*i)*1.23,2.4+Math.sin(1.43*i),1.03,.9,'#29223613');
          line([[5.56,2.39],[6.38,3.79]],'#34253d67',.094);oval(6.38,3.79,.23,.22,'#34253d72')
        }
        if(night){
          rect(-9,-12,20,20,'#10173543');
          halo(.2,.48,4.54,'#ffc45ba6','#f98f364f');
          halo(-3.65,-1.74,2.5,'#ffc57094','#f58a3439');
          halo(...(street?street.lantern:[5.47,2.76]),4.15,'#ffd481bc','#ffb04e61')
        }
        for(let i=0;i<95;i++){
          const x=R()*13-6.6,y=R()*7.65-2.5;
          if(x<-4.2||y>3.9)line([[x,y],[x+.048,y+R()*.072]],pick(['#b18143','#402a32','#998349']),.043)
        }
      });
    }
    function plaster(x,y,w,b,lit=false){
      rect(x,y,w,b,grad(x,y,x+w*.4,y+b,...(lit?
        [tone('#caaa82','#866051'),tone('#fff0ce','#ebc18a'),tone('#ddc29d','#8a6e66')]:
        [tone('#b8a382','#655562'),tone('#ecdeb9','#aa9586'),tone('#c0a789','#695968')])));
      for(let i=0;i<w*b*7;i++)rect(x+R()*w,y+R()*b,.018+R()*.042,.015,R()>.4?'#4b354415':'#fcdeac29')
    }
    function windowPane(x,z,w,b,on=true){
      rect(x-.11,z-.12,w+.22,b+.19,'#2a172381');
      rect(x-.075,z-.07,w+.15,b+.14,ink);
      rect(x-.04,z-.04,w+.08,b+.08,'#873e2f');
      rect(x,z,w,b,grad(x,z,x+w*.4,z+b,...(night&&on?['#ffb34e','#ffe6a4','#bb5936']:['#283243','#607584','#1e2133'])));
      for(let i=0;i<2;i++){
        rect(x+w*(.06+i*.5),z+.04,w*.065,b-.06,'#fff5b531');
        rect(x+w*(.38+i*.5),z+.02,w*.08,b*.52,'#481c263b')
      }
      if(night&&on){
        for(let i=0;i<6;i++)rect(x+w*(.075+.16*i),z,w*.047,b*.62,'#ffc58561');
        rect(x,z+b*.59,w,.036,'#ffe9b871')
      }
      rect(x+w*.48-.016,z,.062,b,'#492427');rect(x,z+b*.64,w,.049,'#502426');
      rect(x-.12,z-.094,w+.24,.08,'#382832');rect(x-.12,z-.04,w+.24,.027,'#e5af78')
    }
    function door(x,z,w,b){
      rect(x-w/2-.13,z,w+.26,b+.13,'#160f1b');
      rect(x-w/2-.065,z,w+.13,b+.08,'#57332b');
      rect(x-w/2,z,w,b,grad(x,z,x,z+b,'#41232a','#834530','#452527'));
      for(let i=0;i<10;i++)rect(x-w*.5+i*w/10,z,.013,b,'#22162283');
      if(x===0&&z>2){
        rect(x-w*.43,z+b*.42,.86*w,b*.53,'#432129');
        rect(x-w*.39,z+b*.45,.78*w,b*.46,tone('#4c505c','#662e1e'));
        for(let i=0;i<6;i++)rect(x-w*.36+i*.13*w,z+b*.45,w*.03,b*.46,'#301e23');
      }
      if(x>4){
        rect(x-w*.43,z+.12,w*.86,b-.21,'#2c252d');
        rect(x-w*.4,z+.18,w*.8,b-.34,grad(x,z,x,z+b,'#191625','#63423a','#272435'));
        rect(x-.025,z+.19,.05,b-.24,'#31232b');
        rect(x-w*.42,z+b*.73,w*.84,.064,'#936551');
        for(let i=0;i<7;i++)rect(x-w*.34+i*.114,z+.3,.026,b-.59,'#25182498')
      }
      for(const mid of (x>4?[]:z>2||x<0?[.26]:[.27,.72]))for(const v of [.42,.335,.245,.15]){
        const Y=z+b*mid;const q=[[x-v*w,Y],[x,Y+v*b*.49],[x+v*w,Y],[x,Y-v*b*.49]];
        poly(q,'#532d2545','#291d24',.035);line(q.slice(0,3),'#cb8151',.018)
      }
      rect(x+w*.3,z+b*.39,.068,.23,'#d7a262');oval(x+w*.32,z+b*.46,.05,.05,gold,ink);
      if(!x&&z<2){rect(x-.17,z+b*.67,.34,.19,'#452e2c');rect(x-.145,z+b*.68,.29,.15,'#b19161')}
      rect(x-w*.6,z-.033,w*1.2,.06,'#b99477')
    }
    // Roof planes: overlapping rows, copper ridge and a line of snow guards.
    function tiles(x0,x1,yTop,yBottom,zTop,zBottom,shade=false){
      const run=yBottom-yTop,dz=zBottom-zTop,len=Math.hypot(run,dz);
      plane([0,yTop,zTop],[1,0,0],[0,run/len,dz/len],()=>{
        rect(x0,0,x1-x0,len,'#542d36');
        const shades=shade?['#673539','#703c3d','#884339','#85463a']:night?['#9b4640','#a45142','#a55647','#93423c','#843e40','#ab5949']:['#bc6040','#ce724b','#db8053','#ae573d','#c26a4b'];
        g.beginPath();g.rect(x0,0,x1-x0,len);g.clip();
        const n=Math.ceil(len/.227),step=len/n;
        for(let j=n-1;j>=0;j--){
          const z=j*step;
          for(let x=x0-.21*(j%2)/2;x<x1;x+=.21){
            const w=.207;
            poly([[x,z],[x+w,z],[x+w,z+step-.024],[x+w*.74,z+step+.012],[x+w*.24,z+step+.012],[x,z+step-.024]],pick(shades),'#4a263583',.013);
            line([[x+.018,z+step-.042],[x+.06,z+step-.013],[x+.15,z+step-.013]],'#ffba7966',.018)
          }
        }
        rect(x0,0,x1-x0,len,grad(0,0,0,len,...(night?['#42294638','#26183363','#2319329c']:['#ffdba927','#ad402000','#1f122533'])));
        if(night&&x0<-3)halo(-3.3,len+1.22,2.7,'#f8a05257','#ca634023')
      });
      const rim=[[x0,yBottom,zBottom],[x1,yBottom,zBottom]];
      bar(rim,ink,.12);bar(rim,tone('#79423a','#63383a'),.069);
      const ridge=[[x0,yTop,zTop],[x1,yTop,zTop]];
      bar(ridge,ink,.166);bar(ridge,'#a75942',.112);bar(ridge.map(([x,y,z])=>[x,y,z+.046]),'#eb9662',.034)
    }
    function rail(x1,x2,y,z){
      for(const dz of [0,.16])bar([[x1,y,z+dz],[x2,y,z+dz]],'#332736',.036);
      for(let x=x1;x<x2;x+=.115)bar([[x,y,z],[x,y,z+.16]],'#564850',.022);
      bar([[x1,y,z+.17],[x2,y,z+.17]],'#c1a699',.023)
    }
    function annex(){
      side(-1.07,()=>{
        poly([[-9.5,0],[-2.65,0],[-2.65,2.95],[-6.3,6.74],[-9.5,3.16]],tone('#aa8569','#584359'),ink,.07);
        beam(-9.36,3.06,-2.65,3.06);beam(-6.3,3.06,-6.3,6.61)
      });
      front(-2.65,()=>{
        plaster(-6.28,0,5.23,3.04);
        rect(-6.28,0,5.23,.25,'#4e4243');
        rect(-6.28,2.23,5.23,.85,grad(0,2.23,0,3.02,'#24182200','#170e21b0'));
        windowPane(-5.71,.89,1,1.3);windowPane(-2.68,1.34,.51,.89,false);
        door(-3.75,.12,1.02,2.01);
        oval(-3.75,1.56,.248,.248,'#956643',ink,.04);oval(-3.75,1.56,.197,.197,tone('#526476','#ffb554'),ink,.03);
        for(let x=-6.11;x<-1.08;x+=.5)rect(x,2.67,.086,.28,wood);
        if(night)halo(-3.08,2.21,1.7,'#ffc471ac','#ffb94761')
      });
      box(-4.53,-2.66,0,1.57,.48,.12,'#b19b7e','#6d5755','#4f4040');
      tiles(-6.65,-1.03,-6.28,-9.91,6.77,3.03,true);
      tiles(-6.65,-1.02,-6.28,-2.32,6.77,2.9);
      bar([[-1.02,-9.91,3.03],[-1.02,-6.28,6.77],[-1.02,-2.33,2.91]],wood,.14);
      rail(-6.44,-1.61,-2.83,3.46);
      bar([[-6.17,-2.35,2.88],[-6.17,-2.56,2.55],[-6.17,-2.56,.21]],'#494044',.11);
      bar([[-3.08,-2.56,2.93],[-3.08,-2.56,2.4]],ink,.025);
      lamp(-3.08,-2.51,2.21,.46)
    }
    function gableEnd(){
      side(7.28,()=>{
        plaster(-6.76,0,5.28,6.61);
        poly([[-6.76,6.58],[-4.2,9.78],[-1.48,6.58]],tone('#c8b596','#847076'),wood,.14);
        rect(-6.76,0,5.28,.28,'#4d3e48');
        for(let z of [.32,2.58,2.86,3.69,5.15,6.49])beam(-6.72,z,-1.54,z,.15);
        for(let y of [-6.68,-5.24,-3.02,-1.55])beam(y,.18,y,6.56,.18);
        for(let [y,Y] of [[-6.64,-5.27],[-3.02,-1.59]]){
          beam(y,.38,Y,2.55);beam(Y,3.74,y,5.1);beam(y,3.74,Y,5.1);beam(y,5.16,Y,6.46)
        }
        windowPane(-4.76,.88,1.25,1.32,false);windowPane(-4.76,3.79,1.25,1.29);
        beam(-4.2,6.63,-4.2,9.66);beam(-5.4,8,-2.96,8);beam(-4.2,6.6,-5.35,8);beam(-4.2,6.6,-3.04,8);
        rect(-6.82,0,5.44,6.65,tone('#19152c51','#16122984'))
      })
    }
    function timber(){
      front(-1.49,()=>{
        plaster(-1.15,0,8.48,6.61,true);
        rect(-1.15,0,8.48,.29,'#56454d');
        for(const z of [.29,1.48,2.65,2.91,3.12,4.27,5.36,6.5])beam(-1.1,z,7.23,z,z===2.91?.22:.125);
        for(let x of [-1.04,.99,1.97,3.06,4.06,5.39,6.48,7.19])beam(x,.18,x,6.58,.15);
        for(let [x,z,X,Z] of [[1.94,3.17,2.93,5.33],[3.1,3.17,4.04,4.3],[4,3.13,3.1,4.23],[4.05,3.13,5.39,4.24],[5.39,3.13,4.05,4.24],[6.48,3.13,7.19,4.23],[7.19,3.16,6.48,4.26],[1.04,4.3,1.97,5.32],[4.09,.29,5.4,2.65],[6.51,.3,7.18,2.64],[2.98,.29,4.04,2.61]])beam(x,z,X,Z,.145);
        rect(4.09,4.25,3,1.33,'#5e3a32');windowPane(4.26,4.29,1.22,1.06);windowPane(5.71,4.29,1.21,1.06,false);
        door(5.94,.11,1.02,2.21);
        rect(6.75,.9,.42,.71,ink);rect(6.79,.96,.34,.49,'#ecd4a7');
        for(let i=0;i<5;i++)rect(6.83,1.01+i*.088,.24,.016,'#765440');
        rect(-1.1,4.55,5.15,.84,grad(0,4.55,0,5.39,'#3b242600','#1e1021cd'));
        rect(4,4.96,3.28,.79,grad(0,4.96,0,5.75,'#1f162500','#221320d9'));
        if(night){
          rect(-1.1,0,8.35,5.42,grad(1,1,7.23,3,'#20193622','#22183435','#14142b77'));
          halo(4.96,4.69,1.35,'#ffd57b73','#ffa64836')
        }
        if(night){halo(1.41,2.49,2.45,'#ffcc7eac','#ed772043');halo(5.06,2.39,1.51,'#ffc87d82','#fc8e343e')}
      });
      // Front plane under the staircase, with a triangular half-timbered spandrel.
      front(-.175,()=>{
        poly([[.89,0],[4.48,0],[.89,2.88]],tone('#f1e2c6','#c39d78'),wood,.12);
        beam(.94,.22,4.03,.22);beam(1,1.11,2.93,1.11);beam(2.11,.16,2.11,1.83);
        rect(1.26,.59,.63,.36,'#6c4a36');oval(1.575,.936,.18,.083,'#6c4a36');
        for(let i=0;i<3;i++)rect(1.35,.67+.081*i,.43,.015,'#c39b60')
      })
    }
    function roof(){
      tiles(-1.47,7.56,-4.18,-7,9.82,6.52,true);
      face([[4.14,.19,5.05],[4.14,-1.15,5.57],[4.14,-4.18,9.82]],'#53333a',ink,.04);
      // The lower eaves extend over the external stair. On the right a shallower
      // run above the paired windows leaves space for the gallery.
      tiles(-1.45,4.15,-4.18,.19,9.82,5.05);
      tiles(4.14,7.57,-4.18,-1.15,9.82,5.57);
      bar([[7.57,-7,6.52],[7.57,-4.18,9.82],[7.57,-1.15,5.57]],ink,.135);
      bar([[7.57,-7,6.55],[7.57,-4.18,9.85],[7.57,-1.15,5.6]],'#ae6547',.071);
      rail(-1.28,3.93,-.13,5.47);rail(4.36,7.4,-1.55,6.23);
      bar([[4.05,.17,5.07],[4.05,.17,.18],[4.21,.19,.09]],'#312735',.129);
      bar([[4.016,.205,5],[4.016,.205,.19]],'#ad9891',.032);
      for(const z of [.44,2.86,4.78])bar([[3.98,.17,z],[4.12,.17,z]],ink,.05)
    }
    function turret(){
      // The silver roof lantern is interpreted from the aerial view.
      const x=-1.24,y=-4.25,z=10.14,w=1.99;
      const [u,v]=P([x-.41,y+.75,7.62]);
      halo(u,v,1.32,'#17101abb','#230f207a',.59);
      const f=y+w/2,t=y-w/2,L=x-w/2,B=x+w/2;
      face([[L,f,7.29],[B,f,7.29],[B,f,z],[L,f,z]],'#51485a',ink);
      face([[B,f,7.29],[B,t,7.29],[B,t,z],[B,f,z]],'#302d40',ink);
      face([[L,t,z],[B,t,z],[B,f,z],[L,f,z]],'#605152',ink);
      front(y+w/2,()=>{
        for(let j=0;j<20;j++){
          const X=x-.96+j*.098,D=7.32;
          rect(X,D,.039,z-D,j%2?'#24253668':'#95838342')
        }
        for(const u of [x-.68,x+.1]){
          rect(u,9.07,.58,.82,ink);
          for(let j=0;j<7;j++)rect(u+.047,9.12+j*.111,.48,.046,'#7c7378')
        }
        rect(x-.98,8.89,1.96,.07,ink)
      });
      for(let j=0;j<18;j++){
        const Y=t+.064+j*.108,Z=7.32;
        bar([[B,Y,Z],[B,Y,z]],'#4e4350',.032)
      }
      for(const q of [7.31,7.39])bar([[L-.025,f+.03,q],[B+.03,f+.03,q],[B+.03,t,q]],q<7.36?ink:'#827a7b',q<7.36?.107:.035);
      const p=[x,y,11.86],r=1.19;
      const corners=[[x-r,y-r,z],[x+r,y-r,z],[x+r,y+r,z],[x-r,y+r,z]];
      for(let i of [3,0,1,2]){
        const A=corners[i],B=corners[(i+1)%4];
        face([A,B,p],['#78879b','#435269',tone('#b8c2c2','#8496ac'),'#8398ab'][i],ink,.049);
        for(let j=1;j<6;j++)bar([A.map((v,k)=>v+(B[k]-v)*j/6),p],'#26344960',.023);
        bar([A,p,B],'#f4e3c677',.032)
      }
      bar([p,[x,y,12.34]],ink,.044);
      oval(...P([x,y,12.03]),.09,.09,'#dfbe74',ink)
    }
    function stairs(){
      const n=16, rise=2.78/n,run=3.36/n,start=1.02;
      for(let i=0;i<n;i++){
        const x=start+i*run,z=2.78-i*rise;
        box(x,-1.32,z-rise,run,1.28,rise,'#966450','#573a36','#382732',ink,.014);
        bar([[x+run,-1.31,z],[x+run,-.035,z]],'#c6926e',.029);
        const X=x+run*.48,Z=z+.82-rise*.48;
        bar([[X,-.002,z],[X,-.002,Z]],'#201a24',.044);
        bar([[X,-.002,z+.21],[X,-.002,z+.45]],'#2f2128',.071);
        for(let j of [.22,.42,.64])oval(...P([X,0,z+j]),.046,.046,'#271d27')
      }
      for(const y of [.04]){
        bar([[1,y,3.61],[4.4,y,.83]],ink,.113);
        bar([[1,y,3.66],[4.4,y,.88]],'#b24c36',.067);
        bar([[1,y,3.7],[4.4,y,.92]],'#f6a269',.019)
      }
      bar([[1.02,.04,2.72],[4.35,.04,.055]],ink,.194);
      bar([[1.02,.04,2.73],[4.35,.04,.065]],'#4b3432',.115);
      bar([[4.37,.04,.06],[4.37,.04,1.06]],wood,.148);
      oval(...P([4.37,.04,1.12]),.103,.1,'#6e473a',ink)
    }
    function porch(){
      side(-.965,()=>rect(-1.4,0,1.52,5.28,'#221720'));
      front(street?-.33:-1.34,()=>{
        rect(-1.04,0,2.06,5.41,'#38242b');
        rect(-.89,2.95,1.76,2.33,'#a98362');
        door(0,.1,1.14,2.17);door(0,2.94,1.08,1.93);
        rect(-1.04,0,2.06,5.38,grad(-1,0,1,0,'#1a1025b0','#25132213','#22142591'));
        if(night)for(let z of [2.26,4.84])halo(-.24,z,1.54,'#ffc467e0','#f17c2c55')
      });
      const back=street?-.33:-1.42;
      floor(.042,()=>rect(-1.01,back,2.03,.1-back,'#66504b'));
      if(elevation<49){
        bar([[0,-.52,5.32],[0,-.52,4.961]],ink,.026);lamp(0,-.52,4.75,.47);
        light([0,-.52,4.75],1.28)
      }
      if(elevation<42)light([0,-.47,2.19],1.16);
      box(-.82,-.24,.014,1.64,.52,.094,'#c6a882','#746055','#45383a');
      box(-1.09,back,2.75,2.18,.14-back,.164,'#96654b','#3a2729','#372631');
      if(street){
        light([0,-.08,4.27],.69);
        light([-.37,-.04,1.91],.61)
      }
      for(const x of [-.99,.99]){
        box(x-.107,-.105,.12,.214,.24,5.17,'#614133','#44302d','#211821');
        for(let z of [.04,.21,.53,1.85,2.57,2.81,3.61,4.9,5.18]){
          const w=z===.04?.356:.282;
          box(x-w/2,.006-w/2,z,w,w,.098,'#93674d','#4b332e','#271c24',ink,.018)
        }
      }
      front(.148,()=>{
        for(const m of [-1,1]){
          for(let z of [2.55,5.23]){
            poly([[m*1,z],[m*1,z-.55],[m*.876,z-.52],[m*.8,z-.31],[m*.68,z-.18],[m*.51,z-.105],[m*.43,z]],'#382831',ink);
            oval(m*.88,z-.173,.024,.024,'#e3b57c')
          }
        }
        rect(-1.045,2.74,2.09,.87,tone('#fff0ce','#f7d39b'));
        for(let a of [-.985,0]){
          beam(a,2.79,a+.96,3.57,.105);beam(a,3.57,a+.96,2.79,.105)
        }
        for(const z of [2.53,2.7,3.63,5.12,5.31])beam(-1.054,z,1.054,z,.154);
        rect(-1.067,3.67,2.134,.05,'#b14b33');
        poly([[-1.09,5.35],[0,6.94],[1.09,5.35]],tone('#fff0ce','#ead3ac'),ink,.101);
        beam(0,5.36,0,6.83,.116);beam(-.68,5.88,.68,5.88,.113);
        beam(-.35,5.39,-.66,5.9,.096);beam(.35,5.39,.66,5.9,.096);
        word('2',.988,2.055,.186,'#edc589',.15)
      });
      // Separate pitched gable, oriented perpendicular to the primary ridge.
      for(const m of [-1,1]){
        const k=1.34*m;
        face([[0,.47,7.11],[0,-1.87,7.11],[k,-.006,5.28],[k,.47,5.28]],m<0?'#693238':'#b45339',ink,.05);
        for(let i=0;i<11;i++){
          const t=i/11;
          bar([[k*t,.47,7.11-1.83*t],[k*t,-1.87+1.864*t,7.11-1.83*t]],'#632e2f',.024)
        }
        bar([[0,.48,7.12],[k,.48,5.26]],ink,.168);
        bar([[0,.48,7.15],[k,.48,5.29]],'#bf6445',.088);
        bar([[0,.48,7.189],[k,.48,5.329]],'#ffac71',.024)
      }
      bar([[-1.32,.42,5.29],[0,.49,7.13],[1.32,.42,5.29]],'#8f4335',.045);
      bar([[0,.53,7.13],[0,-1.86,7.13]],'#c76a4a',.111);
      bar([[-.95,.22,2.94],[-1.69,.22,2.94]],ink,.067);
      for(const x of [-1.57,-1.29])bar([[x,.22,2.94],[x,.22,2.67]],ink,.021);
      front(.235,()=>{
        oval(-1.42,2.34,.39,.45,'#251e29',ink,.05);
        oval(-1.42,2.34,.339,.391,'#30242b','#efc37a',.02);
        word('Historisches',-1.42,2.435,.104,gold,.57,'italic');word('Rathaus',-1.42,2.265,.153,'#ffebc5',.571)
      });
      front(.222,()=>{
        poly([[-.839,2.43],[-.839,2.858],[-.44,2.963],[0,3.016],[.44,2.963],[.839,2.858],[.839,2.43],[0,2.517]],'#4b3026','#eab970',.031);
        if(street)word('RATHAUS',0,2.72,.38,'#fff5c4',1.54,'900','Arial');
        else word('Herzlich Willkommen',0,2.725,.147,'#fff5c4',1.52,'italic bold');
        for(let x of [-.61,.61]){
          rect(x-.057,2.97,.115,.131,ink);
          if(night){poly([[x-.04,2.985],[x+.04,2.985],[x+.32,2.43],[x-.33,2.43]],grad(0,2.43,0,3,'#ffb23f00','#ffdc7f87'));halo(x,2.88,.65,'#ffda88b3','#ffc5654f')}
        }
      });
      if(night&&elevation<37)for(const u of [-.61,.61])light([u,.26,2.99],.24)
    }
    function lamp(x,y,z,w=1){
      const [X,Y]=P([x,y,z]);g.save();g.translate(X,Y);g.scale(w,w);
      poly([[-.195,-.258],[.195,-.258],[.116,.21],[-.116,.21]],tone('#e2d3ac','#fff7cc'),ink,.035);
      line([[.063,-.235],[.033,.2]],'#774930',.023);
      poly([[-.256,-.249],[0,-.394],[.256,-.249]],'#363344',ink,.026);
      line([[-.227,-.25],[0,-.379],[.176,-.29]],'#b39a79',.018);
      oval(0,-.42,.041,.046,'#c29d6c',ink);
      line([[-.124,.225],[0,.331],[.124,.225],[-.124,.225]],ink,.051);g.restore();
      light([x,y,z],2.04*w)
    }
    function lantern(x,y){
      shadow(x,y,.38,.28);
      for(const [z,Z,r] of [[0,3.54,.088],[0,.15,.336],[.11,.36,.226],[.32,.53,.158],[.55,.61,.176],[2.99,3.1,.14],[3.18,3.32,.17]]){
        bar([[x,y,z],[x,y,Z]],'#151822',r);
        bar([[x-.023,y,z],[x-.023,y,Z]],'#7f7470',r*.28)
      }
      lamp(x,y,3.82,1.27)
    }
    function umbrella(x,y){
      shadow(x,y,.52,.33);box(x-.22,y-.22,.026,.44,.44,.091,'#907d6f','#605958','#3a3238');
      bar([[x,y,.11],[x,y,2.9]],wood,.046);
      const k=P([x,y,2.77]);
      for(let j=0;j<7;j++){
        const d=(j-3)*.06;
        poly([[k[0]+d*.28,k[1]],[k[0]+d,k[1]+1.09*h],[k[0]+d*1.35+.057,k[1]+1.71*h],[k[0]+d*1.35+.14,k[1]+1.66*h],[k[0]+d+.078,k[1]+1.09*h],[k[0]+d*.28+.034,k[1]]],
          j%2?tone('#eee1c6','#c7a687'):tone('#ae362c','#a3302a'),'#462031',.012)
      }
      bar([[x-.17,y,1.65],[x+.26,y,1.65]],'#702735',.064)
    }
    function table(x,y){
      shadow(x,y,.96,.53);
      for(let X of [x-.48,x+.48]){
        bar([[X,y-.27,0],[X,y+.27,.723]],ink,.045);
        bar([[X,y+.27,0],[X,y-.27,.723]],'#3a3038',.045)
      }
      box(x-.71,y-.353,.736,1.42,.706,.064,'#ad6842','#754333','#4d2e2f');
      floor(.807,()=>{
        for(let i=0;i<8;i++){
          rect(x-.69+i*.174,y-.338,.157,.676,i%2?'#c78456':'#ad643e');
          rect(x-.69+i*.174,y-.338,.012,.676,'#ffc079')
        }
        oval(x,y,.118,.114,'#603734')
      });
      bar([[x,y,.817],[x,y,.969]],'#edc492',.121);light([x,y,.948],.37)
    }
    function chair(x,y,dir){
      shadow(x,y,.31,.26);
      for(let dx of [-.218,.218])for(let dy of [-.193,.193]){
        bar([[x+dx,y+dy,0],[x+dx*.92,y+dy,.49]],'#281d28',.036)
      }
      box(x-.231,y-.22,.43,.462,.44,.06,'#aa7854','#7d4938','#614337',ink,.017);
      const X=x+dir*.238;
      box(X-.033,y-.223,.451,.066,.451,.493,'#deb379','#744239','#906449',ink,.018);
      for(let j=0;j<6;j++)bar([[X+.038,y-.213,.548+j*.058],[X+.038,y+.219,.548+j*.058]],'#362437',.014)
    }
    function menu(x,y){
      shadow(x,y,.55,.3);
      for(let i of [-.37,.37])bar([[x+i,y-.25,0],[x+i,y,.98],[x+i,y+.189,0]],wood,.066);
      front(y+.07,()=>{
        poly([[x-.364,.165],[x+.364,.165],[x+.364,1.023],[x-.364,1.023]],'#1b222a','#a97147',.051);
        word('Heute',x,.856,.157,'#ffdea4',.55,'italic bold');
        for(let i=0;i<5;i++)line([[x-.246,.71-i*.089],[x+.081+R()*.17,.715-i*.089]],'#fbe5be',.013);
        word('✧',x,.247,.12,gold,.4)
      })
    }
    function planter(x,y,w){
      shadow(x,y,w*.736,.54);
      for(let i=0;i<4;i++)box(x-w/2,y-.297,.039+i*.117,w,.596,.116,'#a07053','#745043','#503239',ink,.015);
      floor(.516,()=>rect(x-w*.48,y-.248,w*.96,.496,'#3c2928'));
      for(let j=0;j<Math.ceil(w*26);j++){
        const X=x+(R()-.5)*w*.96,Y=y+R()*.53-.25,Z=.5+.4*R(),d=(R()-.5)*.37;
        bar([[X,Y,.49],[X+d,Y,Z]],pick(['#57733e','#777c3c','#364e35','#6f823b']),.041);
        if(j%3===0)oval(...P([X+d,Y,Z]),.071,.067,pick(['#eab152','#e16749','#ffcf70','#f4dac4']), '#552425',.012)
      }
    }
    function tree(x,y){
      seed=423762;
      shadow(x,y,1.79,1.2);
      bar([[x,y,0],[x+.09,y,1.48],[x-.11,y+.08,3.8]],ink,.338);
      bar([[x-.061,y,.08],[x+.021,y,1.48],[x-.17,y+.08,3.8]],'#634237',.157);
      for(let j=0;j<7;j++){
        const t=j*.895;
        bar([[x,y,1.88],[x+.46*Math.cos(t),y+.38*Math.sin(t),2.58],[x+1.35*Math.cos(t),y+1.25*Math.sin(t),3.22]],'#382637',.1)
      }
      const crowns=[];
      for(let i=0;i<52;i++){
        const t=R()*Math.PI*2,r=1.69*Math.sqrt(R()),z=3.33+(1-r/1.76)*1.56+R()*.72;
        crowns.push([x+r*Math.cos(t),y+r*Math.sin(t),z,.54+R()*.47])
      }
      crowns.sort((a,b)=>(a[1]-b[1])*h+(a[2]-b[2])*l);
      for(let [X,Y,z,r] of crowns){
        const [u,v]=P([X,Y,z]);
        oval(u,v,r,r*.79,tone('#344838','#152736'),'#101b25',.028);
        const pal=night?['#1b3840','#294744','#394f42','#516243','#78804a']:['#395238','#536b38','#708843','#91a64c','#acb951'];
        for(let j=0;j<38;j++){
          const t=R()*6.283,D=R()*.78,dx=Math.sin(t)*D,dy=Math.cos(t)*D*.8;
          const i=Math.min(4,Math.max(0,Math.floor(1.48+R()*1.8-2.7*dy-1.42*dx)));
          const rr=r*(.074+R()*.18);
          oval(u+dx*r,v+dy*r,rr,rr*.76,pal[i])
        }
      }
    }
    function forecourt(){
      seed=123456;
      const objects=[];
      const place=(fn,x,y,...p)=>objects.push([x*s+y*c,()=>fn(x,y,...p)]);
      const layout=street||{
        tables:[[-3.15,.283],[2.75,1.705],[-1.88,2.71]],
        umbrellas:[[3.57,1.011],[-4.32,-.64]],menu:[1.038,.655],lantern:[5.56,2.39],
        planters:[[-2.36,4.43,1.59],[-4.26,4.7,1.62],[2.37,3.7,1.61]],
        posts:[-5.64,-3.3,-1.2,.84,3.58,4.94].map(x=>[x,4.649-.137*x]),tree:[-5.84,1.42]
      };
      for(const [x,y] of layout.tables){
        place(table,x,y);place(chair,x-.974,y,-1);place(chair,x+.974,y,1)
      }
      for(const p of layout.umbrellas)place(umbrella,...p);
      place(menu,...layout.menu);place(lantern,...layout.lantern);
      for(const p of layout.planters)place(planter,...p);
      for(const point of layout.posts)place((x,y)=>{
        shadow(x,y,.166,.11);
        for(let [z,Z,col,r] of [[0,.77,'#363846',.095],[.025,.629,'#87858a',.073],[.59,.806,'#ba403a',.083],[.646,.718,'#eee2cb',.086],[.826,.849,'#aaa5a2',.119]])bar([[x,y,z],[x,y,Z]],col,r)
      },...point);
      place(tree,...layout.tree);
      objects.sort((a,b)=>a[0]-b[0]).forEach(([,fn])=>fn())
    }
    paving();
    // Reserve room for the characteristic stair and trusses at play zoom.
    // Only the building art is foreshortened. The plaza stays in map metres.
    if(street){l=.84;h=.55}
    annex();gableEnd();timber();
    if(elevation>40){stairs();roof()}else{roof();stairs()}
    turret();porch();
    if(street){l=1;h=street.rise}
    forecourt();
    g.restore()
  }
  return {draw,site}
})();

// Match the porch front to the midpoint and bearing of LoD2 body jqfB.
// The office building behind the ridge (jqft) keeps its original roof.
const hallSite=(()=>{
  const {origin:[ox,oy],right:[u,v]}=Rathaus.site;
  const length=Math.hypot(u,v),c=u/length,s=v/length;
  const ids=new Set(['DEHE06200000jqfA','DEHE06200000jqfB','DEHE06200000jqfw']);
  const world=(x,y)=>[ox+c*x-s*y,oy+s*x+c*y];
  const entry=world(-.12,2.28);
  // Align the test car with the original Schulstraße segment at the near kerb.
  const parking={x:337.08,y:621.62,a:Math.atan2(-13.55,-11.44)};
  const street={
    // The front edge follows the widened playable Schulstraße near Kirchgasse.
    perimeter:[[-7,-9.6],[-2.4,-9.8],[-1.42,-6.84],[7.54,-6.56],[7.68,.22],
      [6.36,2.11],[-5.65,4.9],[-7,4.15]],
    rise:.39,
    tables:[[-3.14,-.07],[2.8,1.18],[-2.46,2.01]],
    umbrellas:[[3.48,.63],[-4.48,-.93]],menu:[.99,.78],lantern:[5.51,1.42],
    planters:[[-2.1,3.54,1.56],[-4.14,4.01,1.61],[2.32,2.43,1.47]],
    tree:[-5.84,1.42],
    posts:[-5.76,-3.22,-.99,1.05,3.55,5.98].map(x=>[x,3.31-.232*x])
  };
  // Drawing and collision use the same local centres. The three original
  // cadastral building polygons are still solid in the normal spatial index.
  const furniture=[
    ...street.tables.map(([x,y])=>[x,y,1.32,.49]),
    ...street.planters.map(([x,y,w])=>[x,y,w/2+.11,.39]),
    ...street.umbrellas.map(p=>[...p,.275,.275]),[...street.menu,.44,.28]
  ];
  const round=[[...street.tree,.55],[...street.lantern,.32],...street.posts.map(p=>[...p,.22])];
  function blocked(x,y){
    x-=ox;y-=oy;
    if(x < -8 || x>8 || y < -5 || y>8)return false;
    const X=x*c+y*s,Y=y*c-x*s;
    for(const [a,b,w,d] of furniture)if(Math.abs(X-a)<w&&Math.abs(Y-b)<d)return true;
    for(const [a,b,r] of round)if((X-a)**2+(Y-b)**2<r*r)return true;
    return false
  }
  let image;
  function draw(ctx){
    // Bake once in world orientation. Tile boundaries sample the same pixels
    // and no roof tiles or furniture get regenerated while driving or zooming.
    const res=48, left=319, top=600, size=28;
    if(!image){
      image=document.createElement('canvas');
      image.width=image.height=size*res;
      const brush=image.getContext('2d');
      brush.setTransform(res*c,res*s,-res*s,res*c,(ox-left)*res,(oy-top)*res);
      Rathaus.draw(brush,{azimuth:0,elevation:75,night:true,scale:1,dx:0,dy:0,street});
    }
    ctx.save();ctx.imageSmoothingQuality='high';
    ctx.drawImage(image,left,top,size,size);ctx.restore()
  }
  return {draw,blocked,entry,parking,ids,main:'DEHE06200000jqfw',poi:6001905899}
})();
// END RATHAUS
// BEGIN ORTE
// Coordinates follow the axis of the pedestrian precinct, centred on the spawn.
const marketSquare=(()=>{
  const a=Math.cos(.698132),b=Math.sin(.698132);
  const xy=(u,v)=>[-179+a*u-b*v,16+b*u+a*v];
  function tunnel(x,y){
    x+=179;y-=16;
    const u=a*x+b*y,v=a*y-b*x;
    return u>169&&u<181&&v> -23&&v<5
  }
  function paint(g,l,t,r,d,signs){
    if(r< -289||l> -20||d< -81||t>156)return;
    g.save();g.translate(-179,16);g.rotate(.698132);
    const rect=(x,y,w,h,col)=>{g.fillStyle=col;g.fillRect(x,y,w,h)};
    function dot(x,y,r,col){g.fillStyle=col;g.beginPath();g.arc(x,y,r,0,Math.PI*2);g.fill()}
    function label(x,y,w,text,col,fg='#fff0ce'){
      rect(x-w/2+.24,y-1.1,w,3.3,'#20162f99');rect(x-w/2,y-1.6,w,3.2,'#2b1938');
      rect(x-w/2+.13,y-1.47,w-.26,2.94,col);rect(x-w/2+.15,y+1.24,w-.3,.2,'#ffb25d');
      g.fillStyle=fg;g.textAlign='center';g.textBaseline='middle';g.font='900 1.65px system-ui';g.fillText(text,x,y,w-.7)
    }
    function tree(x,y){
      dot(x+.64,y+1.1,2.2,'#3e213f55');dot(x,y,1.96,'#282338');dot(x,y-.15,1.8,'#315461');
      dot(x-.3,y-.65,1.37,'#43867b');dot(x+.48,y-.94,.88,'#82b678');dot(x-.48,y-1.35,.56,'#b3c881')
    }
    function bench(x,y){
      rect(x-1.85,y-.57,3.7,1.36,'#35253c');
      for(let j=0;j<3;j++)rect(x-1.68,y-.45+j*.35,3.36,.25,'#ea9860')
    }
    if(!signs){
      for(const [x,y,w,h] of [[-105,-10,86,14],[-22,-16,48,31],[-9,-32,33,18],[19,-17,43,26],[34,0,53,24],[83,-22,54,23],[79,0,33,35],[132,-19,30,18]]){
        g.save();g.beginPath();g.rect(x,y,w,h);g.clip();
        rect(x,y,w,h,'#987880');
        for(let i=0;i<w;i+=2)for(let j=0;j<h;j+=2)rect(x+i,y+j,1.94,1.94,['#d5af94','#d9b8a0','#d3ac99','#cda793'][(i*3+j)/2%4]);
        rect(x,y+1,w,.35,'#f8ddad');rect(x,y+h-1.6,w,.34,'#ab7978');g.restore()
      }
      for(const x of [-99,-91,-84,-77,-69]){
        const y=x< -80?-5.7:-3.7;
        for(let i=-1;i<=1;i+=2)dot(x+1.6*i,y,.48,'#493044');
        dot(x+.3,y+.45,1.65,'#35233966');dot(x,y,1.46,'#41233f');
        for(let j=0;j<8;j++){g.fillStyle=j%2?'#ffebc4':x< -80?'#ce4465':'#3e9397';g.beginPath();g.moveTo(x,y);g.arc(x,y,1.34,j*Math.PI/4,(j+1)*Math.PI/4);g.fill()}
      }
      for(const [x,y] of [[-15,-12],[-7,-13],[1,-13],[9,-13],[17,-13],[-15,10],[-7,10],[1,10],[9,10],[17,10],[42,6],[56,6]])tree(x,y);
      for(const x of [-12,3,14,42,55])bench(x,8);
      rect(89,-16,41,12,'#946878');rect(89.5,-15.5,40,11,'#ebc59e');
      for(let x=93;x<129;x+=8){tree(x,-14);tree(x,-6);bench(x,-10)}
      for(const [radius,col] of [[16,'#54324d'],[15.6,'#ad7579'],[14,'#f7d29d'],[13.55,'#ce9e8d'],[9,'#f6cfaa'],[8.75,'#dfb798']])dot(96,18,radius,col);
      for(let i=0;i<6;i++){let p=.25+i*.49;tree(96+14.8*Math.cos(p),18+14.8*Math.sin(p))}
      for(let j=0;j<5;j++){rect(6+j*1.1,2,.22,2.1,'#483451');rect(6.1+j*1.1,2,.1,2,'#ffe9b6')}
      for(const x of [6.6,9.9]){dot(x,2.4,.48,'#36233b');dot(x,3.7,.48,'#36233b');rect(x-.14,2.35,.28,1.45,'#f37862')}
    }else{
      for(const args of [[-94,-11,19,'PASTA LA VISTA','#9b354e'],[-72,-9,21,'✚ LIMES-APOTHEKE','#177363'],[-53,-7,11,'POST','#ffbd43','#331f3a'],[-68,4,15,'EISDIELE','#167584'],[-29,3,15,'BÄCKEREI','#9c503a'],[6,-32,17,'WOOLWORTH','#af2849'],[39,-18,12,'NETTO','#dd373d'],[74,-5,18,'STADTBÜCHEREI','#4c4079'],[93,-25,11,'NEW LOOK','#374961'],[106,-23,14,'JIMMY’S TREFF','#ac385f'],[125,-22,16,'MUSIKSCHULE','#614486'],[87,49,21,'RAT- & BÜRGERHAUS','#6c425e']])label(...args);
      for(let i=0;i<16;i++)rect(99+i*.88,-21.5,.9,1.5,i%2?'#ffce99':'#b84269');
      // Glass over the station entrance, including the old graffiti wall.
      rect(22,12,10,26,'#36293e');rect(22.3,12.3,9.4,25.4,'#598294');
      for(let i=0;i<9;i++)rect(22.3,12.4+i*3,9.4,.2,'#c6ebdd');
      for(let x=22.6;x<32;x+=2.2)rect(x,12.3,.24,25.4,'#ecdaba');
      label(27,16,12,'S  LIMES','#106959');label(26,35,10,'★  S T Y L E','#673379','#ff96b6');
      rect(167,-19,16,20,'#38243d');rect(169,-21,12,24,'#534661');
      for(let y=-20;y<3;y+=4)rect(174.86,y,.28,2,'#f5cb92');
      for(const x of [168,181.4])for(let y=-19;y<2;y+=3)rect(x,y,.62,1.7,'#ffce81');
      label(175,-18,15,'AVRILLÉSTR. ↓','#583251');label(175,-1,15,'↑ TUNNEL','#583251')
    }
    g.restore()
  }
  return {xy,tunnel,paint}
})();

// Modellstudien für Schwalbach Stories. Maße in lokalen Metern.
// X entlang der Schauseite, Y zum Betrachter, Z nach oben.
// Gemessene Gebäudehüllen aus dem örtlichen Spielbestand, Ausstattung als eigene Grafik.
const Viertel=(()=>{
const sites=[
 {id:'city',title:'City Kebap Haus & Kiosk',short:'Kebap & Kiosk',line:'Burgstraße · Schwalbacher Kiosk und City Kebap Haus',ids:['jqRD','jqRG'],bounds:[-19,-12,21,6.6],peak:[[-4,-11,13.7],[19.4,-11,13.7],[-18,-9,4.4]],cam:[16,19],detail:[1.35,0,3.55,33.6,10]},
 {id:'eiche',title:'Kult Eiche',short:'Kult Eiche',line:'Hauptstraße 11 · Alt-Schwalbach',ids:['jqaN','jqaQ'],bounds:[-7,-8.7,8,4.8],peak:[[-5.7,-3.6,9.5],[6.9,-4.8,9.7],[-2.2,-3.8,11.4]],cam:[-31,22],detail:[-1.6,.65,2.95,11,7]},
 {id:'petro',title:'Pizza Petro',short:'Pizza Petro',line:'Am Brater 13 · Ecke Friedrich-Ebert-Straße',ids:['jtue'],bounds:[-18.2,-13.5,8,5.6],peak:[[-16.6,-7,10.8],[7,-10,10.4],[2,-9,11.2]],cam:[-26,21],detail:[1.6,.5,2.1,13,6.9]},
 {id:'forst',title:'Zum Forsthaus',short:'Zum Forsthaus',line:'Gartenstraße 4a · Fassadenentwurf nach Gebäudedaten',ids:['jsdU','jsdX'],bounds:[-14.4,-15.8,14.4,5],peak:[[-6.3,-6.2,7.35],[6.3,-6.2,7.35],[-10.23,-15,4.93],[-13.43,-12.24,7.63]],cam:[23,29],detail:[.2,.7,2.62,14.8,7.4]},
 {id:'bad',title:'Naturbad Schwalbach',short:'Naturbad',line:'Wilhelm-Leuschner-Straße · Eingang und Badelandschaft',ids:['UmK6','UmK7','UmK8'],bounds:[-46,-34,46,34],peak:[[-32,-24,5],[25,-22,4]],cam:[10,47],detail:[0,0,2.12,34,11.7]},
 {id:'reise',title:'Reisecafé SelectedTravel',short:'Reisecafé',line:'Schulstraße · Alt-Schwalbach · Entwurf nach deinen Vorlagen',ids:['jqdi'],bounds:[-11.05,-12.58,10.68,5.08],peak:[[-9.87,-11.19,9.52],[-5.2,-11.09,10.73],[-1.24,-10.51,9.57],[8.93,-6.61,7.01],[8.62,-3.18,7.96],[-7.6,3.01,9.06]],cam:[18,25],detail:[3.05,.34,3.16,12.95,7.78]},
];
const rad=n=>n*Math.PI/180;
function render(canvas,index,opt={}){
  const site=sites[index],{id}=site;
  const {night=true,view=0,zoom=1,panX=0,panY=0,az=0,tilt=0,mini=false}=opt;
  const detail=view===1, overview=view===2, bath=id==='bad',entry=bath&&detail;
  // In the game the map rotates the finished sprite. Preserve metric ground coordinates.
  const play=opt.play;
  const azimuth=play?0:(detail?(entry?5:site.cam[0]*.37):overview?site.cam[0]*.62:site.cam[0])+az;
  const elevation=Math.max(6,Math.min(83,(detail?11:overview?71:site.cam[1])+tilt));
  const a=rad(azimuth),e=rad(elevation),c=Math.cos(a),s=Math.sin(a),l=play?1:Math.sin(e),h=play?play.rise:Math.cos(e);
  const basePt=([x,y,z=0])=>[x*c-y*s,(x*s+y*c)*l-z*h];
  let P=basePt, V=basePt;
  const [L,T,B,D]=site.bounds, [tx,ty,tz,tw,th]=site.detail;
  const projected=[...site.peak,[L,T,0],[B,T,0],[L,D,-.6],[B,D,-.6]].map(P);
  const xs=projected.map(v=>v[0]),ys=projected.map(v=>v[1]);
  const fit=(values)=>[Math.max(...values)-Math.min(...values),(Math.max(...values)+Math.min(...values))/2];
  const [w,mx]=fit(xs),[hh,my]=fit(ys);
  const W=canvas.width,H=canvas.height,g=canvas.getContext('2d');
  const scale=play?play.res:zoom*(mini?.91:.931)*Math.min(W/(detail?tw:w),H/(detail?th:hh));
  const [cx,cy]=detail?P([tx,ty,tz]):[mx,my];
  const dx=play?-play.L*scale:W*(.5+panX)-cx*scale,dy=play?-play.T*scale:H*(.5+panY)-cy*scale;
  g.resetTransform();g.clearRect(0,0,W,H);

    const tone=(d,n)=>night?n:d, ink='#1c1822', wood=tone('#39272a','#281e26'), gold='#f5cb84';
    let seed=81425;
    function R(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296}
    const pick=arr=>arr[Math.floor(R()*arr.length)];
    g.save();g.translate(dx,dy);g.scale(scale,scale);g.lineCap='round';g.lineJoin='round';
    function path(q,close=true){g.beginPath();for(const [x,y] of q)g.lineTo(x,y);if(close)g.closePath()}
    function poly(q,b,k,w=.035){path(q);if(b){g.fillStyle=b;g.fill()}if(k){g.lineWidth=w;g.strokeStyle=k;g.stroke()}}
    function line(q,k,w=.04){path(q,false);g.lineWidth=w;g.strokeStyle=k;g.stroke()}
    function face(q,b,k,w){poly(q.map(P),b,k,w)}
    function bar(q,k,w){line(q.map(P),k,w)}
    function rect(x,y,w,b,col){g.fillStyle=col;g.fillRect(x,y,w,b)}
    function oval(x,y,rx,ry,col,edge,w=.02){g.beginPath();g.ellipse(x,y,rx,ry,0,0,2*Math.PI);g.fillStyle=col;g.fill();if(edge){g.strokeStyle=edge;g.lineWidth=w;g.stroke()}}
    function grad(x,y,X,Y,...colors){
      const gr=g.createLinearGradient(x,y,X,Y);colors.forEach((v,i)=>gr.addColorStop(i/(colors.length-1),v));return gr
    }
    function halo(x,y,r,col,mid,aspect=1){
      g.save();g.translate(x,y);g.scale(1,aspect);
      const gr=g.createRadialGradient(0,0,0,0,0,r);
      gr.addColorStop(0,col);gr.addColorStop(.38,mid);gr.addColorStop(1,'#00000000');
      rect(-r,-r,r*2,r*2,gr);g.restore()
    }
    function light(p,r){
      if(!night)return;
      const [x,y]=P(p);g.save();g.globalCompositeOperation='lighter';
      halo(x,y,r,'#ffb94688','#ff86232c');halo(x,y,r*.33,'#fff6baa3','#ffad4944');g.restore()
    }
    // Draw any flat detail in two local coordinates on a projected 3D plane.
    function plane(o,u,v,f){
      const [x,y]=P(o),[ux,uy]=V(u),[vx,vy]=V(v);
      if(Math.abs(ux*vy-uy*vx)<.00001)return;
      g.save();g.transform(ux,uy,vx,vy,x,y);f();g.restore()
    }
    const front=(y,f)=>plane([0,y,0],[1,0,0],[0,0,1],f);
    const side=(x,f)=>plane([x,0,0],[0,1,0],[0,0,1],f);
    const floor=(z,f)=>plane([0,0,z],[1,0,0],[0,1,0],f);
    function word(str,x,y,size,color,width,style='bold',family='Georgia'){
      g.save();g.translate(x,y);g.scale(.005,-.005);g.fillStyle=color;
      g.textAlign='center';g.textBaseline='middle';g.font=style+' '+Math.round(200*size)+'px '+family+', serif';g.fillText(str,0,0,200*width);g.restore();
    }
    function box(x,y,z,w,d,b,top,fr,rt,edge=ink,weight=.024){
      const X=V([1,0,0])[1]>=0?x+w:x;
      face([[X,y,z],[X,y+d,z],[X,y+d,z+b],[X,y,z+b]],rt,edge,weight);
      face([[x,y+d,z],[x+w,y+d,z],[x+w,y+d,z+b],[x,y+d,z+b]],fr,edge,weight);
      face([[x,y,z+b],[x+w,y,z+b],[x+w,y+d,z+b],[x,y+d,z+b]],top,edge,weight)
    }
    function shadow(x,y,w,d){
      floor(.01,()=>{oval(x+.06,y+.06,w,d,'#100d235e');oval(x,y,w*.77,d*.77,'#130d2352')})
    }
    function tiles(x0,x1,yTop,yBottom,zTop,zBottom,shade=false){
      const run=yBottom-yTop,dz=zBottom-zTop,len=Math.hypot(run,dz);
      plane([0,yTop,zTop],[1,0,0],[0,run/len,dz/len],()=>{
        rect(x0,0,x1-x0,len,'#542d36');
        const shades=id==='forst'?(shade?['#3a3541','#413b46','#453e42']:night?['#534a52','#62525b','#544851','#564953']:['#736970','#69666b','#7e7171']):id==='eiche'?(shade?['#3c3036','#55434a','#614946','#5c4840']:night?['#785853','#574447','#694b44','#614643','#765446']:['#a48874','#856956','#90735e','#b0957e']):shade?['#673539','#703c3d','#884339','#85463a']:night?['#9b4640','#a45142','#a55647','#93423c','#843e40','#ab5949']:['#bc6040','#ce724b','#db8053','#ae573d','#c26a4b'];
        g.beginPath();g.rect(x0,0,x1-x0,len);g.clip();
        const n=Math.ceil(len/.227),step=len/n;
        for(let j=n-1;j>=0;j--){
          const z=j*step;
          for(let x=x0-.21*(j%2)/2;x<x1;x+=.21){
            const w=.207;
            poly([[x,z],[x+w,z],[x+w,z+step-.024],[x+w*.74,z+step+.012],[x+w*.24,z+step+.012],[x,z+step-.024]],pick(shades),'#4a263583',.013);
            line([[x+.018,z+step-.042],[x+.06,z+step-.013],[x+.15,z+step-.013]],'#ffba7966',.018)
          }
        }
        rect(x0,0,x1-x0,len,grad(0,0,0,len,...(night?['#42294638','#26183363','#2319329c']:['#ffdba927','#ad402000','#1f122533'])));
        if(night&&x0<-3)halo(-3.3,len+1.22,2.7,'#f8a05257','#ca634023')
      });
      const rim=[[x0,yBottom,zBottom],[x1,yBottom,zBottom]];
      bar(rim,ink,.12);bar(rim,tone('#79423a','#63383a'),.069);
      const ridge=[[x0,yTop,zTop],[x1,yTop,zTop]];
      bar(ridge,ink,.166);bar(ridge,id==='eiche'?'#70564b':'#a75942',.112);bar(ridge.map(([x,y,z])=>[x,y,z+.046]),'#eb9662',.034)
    }
    function lamp(x,y,z,w=1){
      const [X,Y]=P([x,y,z]);g.save();g.translate(X,Y);g.scale(w,w);
      poly([[-.195,-.258],[.195,-.258],[.116,.21],[-.116,.21]],tone('#e2d3ac','#fff7cc'),ink,.035);
      line([[.063,-.235],[.033,.2]],'#774930',.023);
      poly([[-.256,-.249],[0,-.394],[.256,-.249]],'#363344',ink,.026);
      line([[-.227,-.25],[0,-.379],[.176,-.29]],'#b39a79',.018);
      oval(0,-.42,.041,.046,'#c29d6c',ink);
      line([[-.124,.225],[0,.331],[.124,.225],[-.124,.225]],ink,.051);g.restore();
      light([x,y,z],2.04*w)
    }
    function lantern(x,y){
      shadow(x,y,.38,.28);
      for(const [z,Z,r] of [[0,3.54,.088],[0,.15,.336],[.11,.36,.226],[.32,.53,.158],[.55,.61,.176],[2.99,3.1,.14],[3.18,3.32,.17]]){
        bar([[x,y,z],[x,y,Z]],'#151822',r);
        bar([[x-.023,y,z],[x-.023,y,Z]],'#7f7470',r*.28)
      }
      lamp(x,y,3.82,1.27)
    }
    function umbrella(x,y){
      shadow(x,y,.52,.33);box(x-.22,y-.22,.026,.44,.44,.091,'#907d6f','#605958','#3a3238');
      bar([[x,y,.11],[x,y,2.9]],wood,.046);
      const k=P([x,y,2.77]);
      for(let j=0;j<7;j++){
        const d=(j-3)*.06;
        poly([[k[0]+d*.28,k[1]],[k[0]+d,k[1]+1.09*h],[k[0]+d*1.35+.057,k[1]+1.71*h],[k[0]+d*1.35+.14,k[1]+1.66*h],[k[0]+d+.078,k[1]+1.09*h],[k[0]+d*.28+.034,k[1]]],
          j%2?tone('#eee1c6','#c7a687'):tone('#ae362c','#a3302a'),'#462031',.012)
      }
      bar([[x-.17,y,1.65],[x+.26,y,1.65]],'#702735',.064)
    }
    function table(x,y){
      shadow(x,y,.96,.53);
      for(let X of [x-.48,x+.48]){
        bar([[X,y-.27,0],[X,y+.27,.723]],ink,.045);
        bar([[X,y+.27,0],[X,y-.27,.723]],'#3a3038',.045)
      }
      box(x-.71,y-.353,.736,1.42,.706,.064,'#ad6842','#754333','#4d2e2f');
      floor(.807,()=>{
        for(let i=0;i<8;i++){
          rect(x-.69+i*.174,y-.338,.157,.676,i%2?'#c78456':'#ad643e');
          rect(x-.69+i*.174,y-.338,.012,.676,'#ffc079')
        }
        oval(x,y,.118,.114,'#603734')
      });
      bar([[x,y,.817],[x,y,.969]],'#edc492',.121);light([x,y,.948],.37)
    }
    function chair(x,y,dir){
      shadow(x,y,.31,.26);
      for(let dx of [-.218,.218])for(let dy of [-.193,.193]){
        bar([[x+dx,y+dy,0],[x+dx*.92,y+dy,.49]],'#281d28',.036)
      }
      box(x-.231,y-.22,.43,.462,.44,.06,'#aa7854','#7d4938','#614337',ink,.017);
      const X=x+dir*.238;
      box(X-.033,y-.223,.451,.066,.451,.493,'#deb379','#744239','#906449',ink,.018);
      for(let j=0;j<6;j++)bar([[X+.038,y-.213,.548+j*.058],[X+.038,y+.219,.548+j*.058]],'#362437',.014)
    }
    function planter(x,y,w){
      shadow(x,y,w*.736,.54);
      for(let i=0;i<4;i++)box(x-w/2,y-.297,.039+i*.117,w,.596,.116,'#a07053','#745043','#503239',ink,.015);
      floor(.516,()=>rect(x-w*.48,y-.248,w*.96,.496,'#3c2928'));
      for(let j=0;j<Math.ceil(w*26);j++){
        const X=x+(R()-.5)*w*.96,Y=y+R()*.53-.25,Z=.5+.4*R(),d=(R()-.5)*.37;
        bar([[X,Y,.49],[X+d,Y,Z]],pick(['#57733e','#777c3c','#364e35','#6f823b']),.041);
        if(j%3===0)oval(...P([X+d,Y,Z]),.071,.067,pick(['#eab152','#e16749','#ffcf70','#f4dac4']), '#552425',.012)
      }
    }
    function tree(x,y){
      seed=423762+Math.floor(x*103+y*1201);
      shadow(x,y,1.79,1.2);
      bar([[x,y,0],[x+.09,y,1.48],[x-.11,y+.08,3.8]],ink,.338);
      bar([[x-.061,y,.08],[x+.021,y,1.48],[x-.17,y+.08,3.8]],'#634237',.157);
      for(let j=0;j<7;j++){
        const t=j*.895;
        bar([[x,y,1.88],[x+.46*Math.cos(t),y+.38*Math.sin(t),2.58],[x+1.35*Math.cos(t),y+1.25*Math.sin(t),3.22]],'#382637',.1)
      }
      const crowns=[];
      for(let i=0;i<52;i++){
        const t=R()*Math.PI*2,r=1.69*Math.sqrt(R()),z=3.33+(1-r/1.76)*1.56+R()*.72;
        crowns.push([x+r*Math.cos(t),y+r*Math.sin(t),z,.54+R()*.47])
      }
      crowns.sort((a,b)=>(a[1]-b[1])*h+(a[2]-b[2])*l);
      for(let [X,Y,z,r] of crowns){
        const [u,v]=P([X,Y,z]);
        oval(u,v,r,r*.79,tone('#344838','#152736'),'#101b25',.028);
        const pal=night?['#1b3840','#294744','#394f42','#516243','#78804a']:['#395238','#536b38','#708843','#91a64c','#acb951'];
        for(let j=0;j<38;j++){
          const t=R()*6.283,D=R()*.78,dx=Math.sin(t)*D,dy=Math.cos(t)*D*.8;
          const i=Math.min(4,Math.max(0,Math.floor(1.48+R()*1.8-2.7*dy-1.42*dx)));
          const rr=r*(.074+R()*.18);
          oval(u+dx*r,v+dy*r,rr,rr*.76,pal[i])
        }
      }
    }
    function menu(x,y){
      shadow(x,y,.55,.3);
      for(let i of [-.37,.37])bar([[x+i,y-.25,0],[x+i,y,.98],[x+i,y+.189,0]],wood,.066);
      front(y+.07,()=>{
        poly([[x-.364,.165],[x+.364,.165],[x+.364,1.023],[x-.364,1.023]],'#1b222a','#a97147',.051);
        word('Heute',x,.856,.157,'#ffdea4',.55,'italic bold');
        for(let i=0;i<5;i++)line([[x-.246,.71-i*.089],[x+.081+R()*.17,.715-i*.089]],'#fbe5be',.013);
        word('✧',x,.247,.12,gold,.4)
      })
    }

    const pale=tone('#f2e7cf','#cabbaa'),wall=tone('#e3d8c6','#a09794'),edge=tone('#fff0d6','#e4cbb1'),dark='#272537',shade=tone('#9a9392','#57566b'),metal='#373745',golden='#ffcd7a';
    function local(x,y,z,k,deg,fn){
      const o=P([x,y,z]),co=Math.cos(rad(deg)),si=Math.sin(rad(deg)),p=P,v=V;
      V=([X,Y,Z=0])=>v([k*(X*co-Y*si),k*(Y*co+X*si),k*Z]);
      P=q=>{const [u,t]=V(q);return [o[0]+u,o[1]+t]};
      fn();V=v;P=p
    }
    const group=(x,y,k,f)=>local(x,y,0,k,0,f);
    const slab=(x,y,z,w,d,b=.13)=>box(x,y,z,w,d,b,pale,wall,shade,ink,.028);
    function trim(x,y,w,b,col,t=.035){poly([[x,y],[x+w,y],[x+w,y+b],[x,y+b]],null,col,t)}
    function glass(x,z,w,b,on=true,bars=1){
      rect(x-.075,z-.075,w+.15,b+.155,'#242334');
      rect(x-.047,z-.04,w+.094,b+.095,pale);
      const warm=night&&on;
      rect(x,z,w,b,grad(x,z,x+w*.22,z+b,...(warm?['#a65537','#ffbe65','#ffe0a2','#683938']:night?['#202639','#46546a','#252738']:['#39445a','#8193a5','#394459'])));
      for(let j=0;j<7;j++){
        rect(x+w*(j+.16)/7,z+b*.04,.025+R()*.044,b*(.72+R()*.24),warm?'#8a2c2844':'#d6ecf53a');
      }
      poly([[x,z+b*.4],[x+w*.57,z+b],[x+w*.92,z+b],[x,z+b*.13]],'#fbe5c71b');
      for(let j=1;j<=bars;j++)rect(x+w*j/(bars+1)-.027,z,.054,b,pale);
      rect(x-.08,z-.105,w+.16,.08,shade);rect(x-.086,z-.045,w+.172,.032,edge)
    }
    function blind(x,z,w,b,col=shade){
      rect(x,z,w,b,col);
      for(let j=.04;j<b;j+=.072)rect(x,z+j,w,.013,'#1c1d2b72');
      rect(x,z,w,.049,ink)
    }
    function panel(x,y,z,w,b,name,bg,fg,size,face='Georgia'){
      box(x-w/2,y,z,w,.14,b,'#c6af8a',bg,'#453038',ink,.04);
      front(y+.149,()=>{
        trim(x-w/2+.065,z+.065,w-.13,b-.13,fg+'98',.021);
        word(name,x,z+b*.52,size,fg,w-(name==='Kult Eiche'?1.53:name==='City Kebap Haus'?1.62:.32),'bold',face);
        if(night)rect(x-w*.48,z+.03,.96*w,b-.06,grad(0,z,0,z+b,'#ffb34e22','#ffffff00','#ffebad21'))
      })
    }
    function flat(x,y,w,d,z,n=4,col=tone('#d7d1c8','#8e8d9b')){
      box(x,y,z,w,d,.19,col,shade,'#605967',ink,.038);
      floor(z+.2,()=>{
        for(let i=1;i<n;i++)line([[x+w*i/n,y+.08],[x+w*i/n,y+d-.08]],'#36324640',.038);
        trim(x+.15,y+.15,w-.3,d-.3,'#15182642',.11);
        line([[x,y+d],[x+w,y+d],[x+w,y]],edge,.07);
        for(let j=0;j<w*d*.54;j++)rect(x+.1+R()*(w-.2),y+.1+R()*(d-.2),.07,.041,'#31263525')
      })
    }
    function vent(x,y,z,w=1){
      floor(z,()=>rect(x+.22,y+.18,w,w,'#0e122349'));
      box(x,y,z,w,w,.45,'#c8bdaf','#837983','#514f5c');
      floor(z+.46,()=>{
        oval(x+w/2,y+w/2,w*.36,w*.36,'#292d3a','#574f5b',.033);
        for(let j=-2;j<3;j++)line([[x+w*.23,y+w*(.5+j*.09)],[x+w*.77,y+w*(.5+j*.09)]],'#908d93',.026)
      })
    }
    function mat(x,y,w,b,col){floor(.012,()=>rect(x,y,w,b,col))}
    const base=play?play.perimeter:[[L+.72,T],[B-.72,T],[B,T+.72],[B,D-.72],[B-.72,D],[L+.72,D],[L,D-.72],[L,T+.72]];
    function pad(grass=false){
      if(!play){
      const bot=base.map(([x,y])=>[x,y,grass?-1.28:-.46]);
      g.save();g.shadowColor='#03040ccb';g.shadowBlur=scale*(grass?2.45:.83);g.shadowOffsetY=scale*.36;face(bot,'#171725');g.restore();
      for(let j=0;j<8;j++){
        const i=(j+1)%8;face([base[j],base[i],bot[i],bot[j]],j%2?'#35323c':'#242735',ink,.04)
      }
      }
      if(play&&grass){path(base.map(P));g.clip()}
      floor(0,()=>{
        path(base);g.clip();
        if(!play||!grass)rect(L-4,T-5,B-L+8,D-T+10,grass?tone('#6a8a54','#354b44'):tone('#b3a092','#49495b'));
        if(!grass){
          const q=mini?1.26:.61;
          for(let j=0;j<(D-T)/(q*.54);j++)for(let i=-1;i<(B-L)/q;i++){
            const x=L+(i+(j%2)*.5)*q,y=T+j*q*.54;
            rect(x,y,q-.019,q*.54-.018,pick(['#e4d8c518','#36193611','#ffefc521','#3128361e','#fff2c62d']));
            rect(x,y,q,.014,'#ffe6b31f')
          }
          if(!play){
          rect(L,D-.83,B-L,.64,shade);
          for(let i=L;i<B;i+=.92)rect(i,D-.76,.89,.53,wall);
          }
        }else for(let j=0;j<1400;j++){
          const x=L+R()*(B-L),y=T+R()*(D-T);
          oval(x,y,.19+R()*.56,.07+R()*.24,j%2?'#ddf0950c':'#13241618')
        }
        if(!play||!grass)line([...base,base[0]],'#efdaae6c',grass?.31:.118)
      })
    }
    function cast(x,y,w,d,depth=1.5){
      floor(.02,()=>{path(base);g.clip();rect(x+.45,y+.42,w+.14,d+.28,'#13122564');
        rect(x,y+d-.31,w,depth+.31,grad(0,y+d-.1,0,y+d+depth,'#110e23ca','#14112300'))})
    }
    function glow(x,y,r=3){if(night)floor(.03,()=>{path(base);g.clip();halo(x,y,r,'#ffd075bb','#fe984144')})}
    function bollard(x,y){
      shadow(x,y,.2,.17);
      for(const [z,Z,r,b] of [[.06,.9,.09,metal],[.15,.84,.065,'#898692'],[.56,.86,.084,'#c8322d'],[.64,.72,.096,'#fcf1da'],[.88,.93,.12,pale]])bar([[x,y,z],[x,y,Z]],b,r)
    }
    function pot(x,y,k=1){
      group(x,y,k,()=>{
        shadow(0,0,.51,.36);box(-.34,-.32,.03,.68,.64,.48,'#292233','#82533c','#4f3733');
        box(-.38,-.36,.41,.76,.72,.094,'#543529','#a9724f','#624336');
        for(let j=0;j<22;j++){
          const u=(R()-.5)*1.25,v=R()-.5,z=.99+R()*.64;
          bar([[0,0,.48],[u*.6,v*.53,z]],'#46612e',.034);
          for(let i=0;i<5;i++){
            const Y=z-.14+.24*R();
            const p=[u*.61,v*.59,Y];
            bar([p,[p[0]+(R()-.5)*.49,p[1]+(R()-.5)*.23,Y+.167*R()]],pick(['#3a532e','#59763d','#779649','#364c2b']),.073*k)
          }
        }
      })
    }
    function auto(x,y,deg=0,paint='#35475b',hi='#63768e',k=1){
      local(x,y,.01,k,deg,()=>{
        floor(.02,()=>{oval(0,.12,2.39,1.14,'#110f2082');rect(-2,.0,4,.93,'#13142480')});
        for(const X of [-1.34,1.31])for(const Y of [-.84,.84]){
          oval(...P([X,Y,.35]),.34*k,.335*k,'#181721',ink,.041);
          oval(...P([X,Y,.35]),.206*k,.205*k,'#89929a','#292333',.028);
          oval(...P([X,Y,.35]),.119*k,.118*k,'#3b3e50','#b5ada4',.03)
        }
        const ring=(w,d,z,o=0)=>[[-w+.23,-d],[w-.19,-d],[w,-d+.24],[w,d-.24],[w-.19,d],[-w+.23,d],[-w,d-.23],[-w,-d+.23]].map(([X,Y])=>[X+o,Y,z]);
        const shell=(A,B,cols)=>{
          for(let i=0;i<8;i++){const j=(i+1)%8;face([A[i],A[j],B[j],B[i]],cols[i%cols.length],ink,.023)}
          face(B,hi,ink,.032)
        };
        const low=ring(2.12,.876,.47),belt=ring(2.08,.88,.84),waist=ring(1.47,.847,.88,.22),roof=ring(1.025,.721,1.47,.28);
        shell(low,belt,[paint,paint,paint,paint,paint,paint,paint,paint]);
        shell(waist,roof,['#29323d','#5a7584','#263043','#38475c','#202936','#344359','#577181','#364657']);
        for(let side of [-1,1]){
          if(V([0,side,0])[1]<0)continue;
          bar([[-.1,.857*side,.87],[.01,.71*side,1.48]],ink,.089);
          bar([[.894,.849*side,.87],[.8,.721*side,1.446]],paint,.056);
          bar([[-.117,.897*side,.487],[-.117,.897*side,.8]],'#1815238f',.026);
          for(const x of [-.42,.51])bar([[x,.9*side,.72],[x+.176,.9*side,.72]],'#181823af',.026);
          bar([[-1.85,.89*side,.494],[1.83,.89*side,.494]],metal,.061);
          for(let X of [-1.34,1.31]){
            const [u,v]=P([X,side*.901,.343]);
            oval(u,v,.323*k,.323*k,'#161824',ink,.032);
            oval(u,v,.205*k,.205*k,'#a39c97','#3f4456',.018);
            for(let i=0;i<6;i++)oval(u+.125*k*Math.cos(i*1.047),v+.125*k*Math.sin(i*1.047),.048*k,.048*k,'#262632')
          }
        }
        for(const X of [-2.083,2.083]){
          if(V([X,0,0])[1]>0){
            bar([[X,-.69,.548],[X,.69,.548]],dark,.119);
            bar([[X,-.252,.61],[X,.252,.61]],'#d8d1c5',.104)
          }
        }
        bar([[-1.95,.881,.83],[1.8,.881,.83]],'#f6e5d38c',.035);
        for(const Y of [-.66,.66]){if(V([0,Y,0])[1]<0&&elevation<36)continue;
          bar([[-2.038,Y,.858],[-1.832,Y,.858]],'#fff0bb',.147);
          bar([[2.06,Y,.799],[1.95,Y,.805]],'#e03332',.155)
        }
        bar([[-.6,.49,1.493],[1.04,.49,1.493]],'#ffffff47',.045)
      })
    }
    function cafe(x,y){
      table(x,y);chair(x-.95,y,-1);chair(x+.95,y,1)
    }
    function acacia(x,y,k=1){group(x,y,k,()=>tree(0,0))}
    function shadeArea(x,y,w,d){
      floor(.025,()=>{path(base);g.clip();rect(x,y,w,d,'#19152b57')})
    }

    function city(){
      // jqRD 24.2 × 11 m, Hauptbau mit vier Balkonachsen. jqRG ist der niedrige Nachbarflügel.
      pad();cast(-18,-10.9,37.35,11.76);shadeArea(-4.9,-4,24.3,5.75);
      for(const x of [-10.2,-2.1,8.35,12.5])glow(x,1.1,4.1);
      const frosting=tone('#f2e7ce','#d3c4aa');
      box(-18,-10.9,.05,13.2,9.6,3.22,'#686270',wall,shade);
      front(-1.27,()=>{
        rect(-18,.09,13.2,.25,shade);
        glass(-17.54,.56,2.52,1.94,false);
        glass(-14.53,.1,1.32,2.48);glass(-12.72,.42,7.53,2.26,true,3);
        rect(-12.6,.41,7.27,.64,'#702d31');
        for(let i=0;i<5;i++){
          const x=-12.46+i*1.41;
          rect(x,2.03,1.31,.53,'#392131');
          oval(x+.31,2.29,.194,.17,'#d7ad60');
          oval(x+.31,2.32,.154,.102,i%2?'#96341e':'#74914a');
          for(let j=0;j<3;j++)rect(x+.61,2.19+.108*j,.54,.028,'#ffecb9');
        }
        // Warm counter light, shelves and an open hatch.
        rect(-11.89,1.1,5.86,.15,'#2b1d22');
        for(let j=0;j<8;j++)rect(-11.71+j*.604,1.245,.49,.138,'#604536');
        rect(-5.71,.16,.51,1.96,'#35262d')
      });
      const cap=[[-18.15,-11.2,3.32],[-4.7,-11.2,3.32],[-4.7,-1.03,3.32],[-18.15,-1.03,3.32]];
      const r1=[-14.65,-6.2,4.15],r2=[-5.01,-6.2,4.15];
      face([cap[0],cap[1],r2,r1],'#45424f',ink,.06);face([cap[0],r1,cap[3]],'#706975',ink,.065);
      face([r1,r2,cap[2],cap[3]],tone('#85828a','#565264'),ink,.07);
      for(let j=0;j<11;j++)bar([[-14.64+j*.953,-6.16,4.18],[-18.12+j*1.31,-1.07,3.36]],'#bda29459',.052);
      bar([r1,r2],'#958980',.11);vent(-16,-7,3.93,1.08);vent(-11,-6.84,4.16,.91);
      slab(-17.99,-1.39,2.79,13.18,1.76,.18);
      panel(-9.13,.37,2.91,8.13,1.04,'City Kebap Haus','#961f30','#ffecd3',.797);
      for(let x of [-12.8,-5.51])front(.56,()=>{
        oval(x,3.42,.352,.351,'#e1ac55','#ffe393',.038);
        oval(x,3.42,.272,.261,'#8e2a21');
        for(let j=0;j<7;j++)oval(x+R()*.33-.16,3.28+R()*.31,.065,.052,j%2?'#98ac47':'#ffb43f')
      });
      for(let i=0;i<15;i++){
        const X=-13.21+i*.536;
        face([[X,.48,2.86],[X+.53,.48,2.86],[X+.53,1.61,2.61],[X,1.61,2.61]],i%2?'#f2d8af':'#a72c33',ink,.02);
        front(1.61,()=>rect(X,2.43,.526,.18,i%2?'#edc28f':'#83212a'))
      }
      for(const x of [-13,-5.32])bar([[x,1.38,.05],[x,1.38,2.71]],metal,.087);
      for(const x of [-11.42,-7.95])cafe(x,1.6);
      pot(-13.77,.57,1.19);pot(-5.01,1.42,.88);
      // The middle bay stays open all the way through to the yard.
      mat(.52,-10.82,3.67,10.96,'#4e4b54');mat(.52,-10.82,3.67,9.51,'#17142380');
      box(-4.8,-11,0,5.32,9.53,3.72,'#775f63',wall,shade);
      box(4.18,-11,0,15.17,9.6,3.72,shade,wall,shade);
      front(-1.424,()=>{
        rect(.52,.02,3.72,3.74,grad(0,0,0,3.75,'#645a59','#453e43','#292738'));
        poly([[.52,0],[1.49,.648],[1.49,2.28],[.52,3.64]],shade);
        poly([[4.19,0],[3.57,.648],[3.57,2.28],[4.19,3.64]],'#494351');
        rect(1.48,.648,2.101,1.62,grad(0,.648,0,2.26,'#94826c','#486644','#9eadae'));
        for(let j=0;j<21;j++)oval(1.62+R()*1.77,1.38+R()*.58,.189,.181,pick(['#637440','#758943','#425634']));
        rect(1.626,.733,1.43,.41,'#292d38');
        for(const x of [1.73,2.51])rect(x,.897,.31,.16,'#f3d9b2');
        for(const x of [1.29,3.81])rect(x,2.381,.31,.084,'#ffdea3')
      });
      front(-1.38,()=>{
        glass(-4.48,.3,3.34,2.28,true,2);glass(-.87,.13,1.1,2.44);
        rect(4.25,.04,14.95,.36,'#615461');
        glass(6.89,.18,2.0,2.46,true,1);glass(9.2,.49,5.4,2.15,true,2);
        for(let i=0;i<3;i++){
          const z=.655+i*.44;
          for(let j=0;j<27;j++){
            const X=9.33+j*.189;
            rect(X,z,.131,.15+R()*.2,pick(['#b84337','#72864d','#f69b4c','#484364','#f4e4aa']))
          }
          rect(9.28,z-.034,5.15,.048,'#43282c')
        }
        word('2a',5.344,1.94,.595,ink,1.21,'bold','Arial');
        rect(4.86,.85,.58,.67,'#285695');word('P',5.15,1.182,.51,'#fcf2d7',.47);
        glass(15.27,.18,1.51,2.41,false);
        rect(17.68,.17,1.26,2.26,'#615c63')
      });

      for(const x of [-4.56,3.14,9.57,18.97]){
        shadow(x,.18,.48,.32);box(x-.133,-.21,.021,.266,.47,3.74,pale,wall,shade)
      }
      // Three residential floors with individual balcony railings and awnings.
      box(-4.8,-11.01,3.61,24.15,11.01,8.94,wall,frosting,shade);
      side(19.364,()=>{
        for(let j=0;j<3;j++)for(let y of [-9,-6,-2.81])glass(y,4.47+j*2.83,1.22,1.37,j!==0&&y< -5,0);
        rect(-10.52,3.81,.091,8.59,metal)
      });
      const bays=[-4.48,1.42,9.35,15.27];
      front(.02,()=>{
        for(let j=0;j<3;j++){
          const z=3.92+j*2.868;
          rect(-4.75,z-.34,24.02,.37,'#a4948736');
          for(let i=0;i<4;i++){const X=bays[i];glass(X,z+.19,3.39,2.01,(i+j)%3!==1,2);if(j===2&&i===0)blind(X,z+1.085,3.41,1.12)}
          for(let [i,X] of [-.54,5.49,7.46,13.38].entries())glass(X,z+.77,1.42,1.45,(i+j)%2===0,1)
        }
      });
      slab(-5.04,-.2,3.59,24.65,2.11,.275);
      for(let j=0;j<3;j++){
        const z=3.865+j*2.866;
        for(let i=0;i<4;i++){
          const x=bays[i]-.16,w=3.76;
          if(j)slab(x-.035,-.08,z-.21,w+.066,1.86,.18);
          front(1.783,()=>{
            rect(x,z,w,.918,'#27202a2b');
            if(i!==1||j!==1){
              rect(x,z,w,.874,grad(x,z,x+w,z+.1,wall,pale,wall));
              for(let a=0;a<w;a+=.172)rect(x+a,z,.021,.86,'#52403966')
            }else for(let a=0;a<w;a+=.174)rect(x+a,z,.029,.88,metal);
            rect(x,z+.848,w,.073,'#534c51');rect(x,z+.91,w,.038,edge)
          });
          for(const X of [x,x+w]){
            bar([[X,.01,z+.9],[X,1.8,z+.9]],metal,.044);
            bar([[X,1.786,z],[X,1.786,z+.89]],shade,.077)
          }
          if(!j&&i===1){
            face([[x,.06,z+2.65],[x+w,.06,z+2.65],[x+w,1.671,z+1.6],[x,1.671,z+1.6]],pale,shade,.03);
            for(let k=0;k<16;k++)bar([[x+k*.235,.07,z+2.65],[x+k*.235,1.685,z+1.6]],'#ad958580',.04)
          }
          if(j===2){
            for(const X of [x+.06,x+w-.06])bar([[X,1.68,z],[X,1.68,12.82]],shade,.071);
            slab(x-.066,-.02,12.74,w+.12,2.02,.116);
            for(let a=0;a<15;a++)bar([[x+.233*a,.02,12.875],[x+.233*a,1.99,12.875]],'#8679768a',.046)
          }
          if(j===1&&i===0||j===2&&i===2){
            for(let b=0;b<4;b++){
              const X=x+.32+b*.9;box(X,1.75,z+.674,.73,.279,.265,'#694340','#784133','#4e302f');
              for(let t=0;t<14;t++)oval(...P([X+R()*.73,1.997,z+.955+R()*.175]),.103,.075,t%4?'#5c793e':pick(['#f6ce6b','#df6653','#ebd7dc']))
            }
          }
        }
        if(!j)front(1.811,()=>{for(const [x,w] of [[-.94,2.21],[5,4.24],[12.95,2.16]]){rect(x,z,w,.892,wall);rect(x,z+.872,w,.054,metal);for(let i=.08;i<w;i+=.168)rect(x+i,z,.022,.867,'#787070')}})
      }
      panel(10.62,1.841,2.831,8.323,.788,'Schwalbacher Kiosk','#25314b','#ffe3aa',.642,'Arial');
      flat(-4.91,-11.08,24.38,11.04,12.55,13,tone('#e7decf','#bbb2a4'));
      for(let i=0;i<3;i++)flat(-2.8+6.01*i,-3.04,5.69,2.34,12.77,3);
      box(3.84,-7.96,12.744,5.31,4.47,.813,pale,wall,shade);
      flat(3.79,-7.99,5.42,4.54,13.56,3);vent(7.43,-7.46,13.776);
      for(const X of [-2.4,1.03,10.1])vent(X,-8.71,12.78,.803);
      for(const X of [-9,-1.66,8.43,12.58])light([X,.65,2.958],1.61);
      for(const X of [15.91,16.88,17.92])pot(X,.49,.85);
      box(18.14,.318,.05,1.56,1.05,1.02,'#5d85bc','#32578a','#254064');box(18.062,.273,1.064,1.72,1.12,.14,'#5478aa','#324f7b','#254064');
      bar([[15.71,1.62,0],[15.71,1.62,3.68]],metal,.089);panel(15.71,1.65,2.72,1.61,.835,'KIOSK','#faf0cb','#383144',.367,'Arial');
      if(!play){
      auto(4.53,3.181,0,'#2e3946','#5e7180');auto(10.82,3.181,0,'#43444b','#77777c');
      auto(-12.92,4.7,0,'#b7b9b1','#e1dfce');
      }
      acacia(-16.3,play?.55:1.81,1.24);
      for(let X of [1.32,5.74,10.13,14.5])bollard(X,5.14);
    }

    function eiche(){
      // Street gable on the left. The second ridge continues over the narrower courtyard wing.
      pad();cast(-5.3,-7.2,8.2,7.21);cast(2.9,-7.17,4.27,4.6);
      glow(-3.3,.32,4);glow(4.41,-.36,3.8);
      const plaster=tone('#ddc9b0','#bfa896'), brick=tone('#dfceac','#c3ae93');
      function siding(x,w,z,H){
        rect(x,z,w,H-z,grad(x,z,x+w,H,wall,plaster,pale));
        for(let Z=z+.31;Z<H;Z+=.319){
          rect(x,Z,w,.02,'#483c4688');rect(x,Z+.025,w,.015,'#fff6dd9c');
          for(let X=x+(Math.round(Z/.319)%2)*.61;X<x+w;X+=1.229)rect(X,Z-.291,.012,.29,'#4e404332')
        }
        rect(x,0,w,.276,'#643730')
      }
      function brownWindow(x,z,w,b,pct=.43,on=true){
        rect(x-.096,z-.1,w+.19,b+.2,'#633326');glass(x,z,w,b,on,0);
        if(pct)blind(x,z+b*(1-pct),w,b*pct,'#7c5545')
      }
      box(2.82,-7.2,0,4.25,4.66,5.67,shade,wall,shade);
      front(-2.51,()=>{siding(2.82,4.25,.04,5.71);brownWindow(5.62,3.35,.76,1.56,.74);brownWindow(4.12,.14,1.02,2.24,0,false);rect(6.76,0,.117,5.59,'#713c30')});
      tiles(2.74,7.31,-4.88,-7.45,9.51,5.68,true);tiles(2.74,7.31,-4.88,-2.27,9.51,5.68);
      box(-5.31,-7.21,0,8.22,7.21,5.34,wall,plaster,shade);
      side(-5.322,()=>{
        siding(-7.21,7.21,0,5.38);
        poly([[-7.21,5.36],[-3.62,9.27],[0,5.36]],plaster,ink,.05);
        for(let i=0;i<11;i++){const t=i/11;line([[-7.17+3.51*t,5.41+3.48*t],[-.12-3.52*t,5.41+3.48*t]],'#65515277',.019)}
        rect(-7.2,.25,7.2,2.4,brick);
        for(let j=0;j<20;j++){
          rect(-7.19,.25+j*.119,7.16,.009,'#4d435c59');
          for(let i=0;i<22;i++)rect(-7.16+(j%2)*.16+i*.319,.256+j*.119,.009,.114,'#53444644')
        }
        for(const y of [-6.14,-4.1,-2.13])brownWindow(y,.86,.848,1.52,.9,false);
        for(const y of [-5.48,-3.63])brownWindow(y,3.4,.899,1.45,.49);
        for(const y of [-4.78,-3.14])brownWindow(y,6.53,.61,1.08,.14,false);
        rect(-7.2,.06,7.17,5.31,'#1c1c3935')
      });
      front(.012,()=>{
        siding(-5.3,8.2,0,5.33);
        brownWindow(-3.41,3.72,.84,1.3,.69);
        brownWindow(1.33,3.56,.64,1.36,.33,false);
        brownWindow(-3.48,.105,1.09,2.23,.12);
        rect(-3.39,.18,.913,1.95,'#2b2532');rect(-3.281,.88,.681,.91,'#603426');
        rect(-3.3,.259,.739,.493,'#53332f');
        brownWindow(1.54,.892,.7,1.144,.64);
        rect(-5.29,5.08,8.21,.26,'#642f28');
        rect(-5.29,4.8,8.21,.286,grad(0,4.8,0,5.09,'#20142700','#21152b8a'));
        rect(-5.3,0,.118,5.24,'#854537');
        if(night)halo(-2.38,2.86,3.1,'#ffb96698','#ec983556')
      });
      tiles(-5.52,3.17,-3.63,-7.51,9.29,5.19,true);
      tiles(-5.52,3.17,-3.63,.32,9.29,5.19);
      if(s<0)side(-5.54,()=>{
        poly([[-7.38,5.198],[-3.63,9.253],[.186,5.198]],tone('#c9b5a0','#a88f82'),wood,.042);
        for(let i=0;i<12;i++){
          const t=i/12;
          line([[-7.318+3.68*t,5.23+3.931*t],[.141-3.77*t,5.23+3.931*t]],'#65515277',.017)
        }
        for(const y of [-4.78,-3.14])brownWindow(y,6.53,.61,1.08,.14,false)
      });
      bar([[-5.54,-7.5,5.17],[-5.54,-3.63,9.32],[-5.54,.32,5.16]],ink,.176);
      bar([[-5.54,-7.5,5.17],[-5.54,-3.63,9.32],[-5.54,.32,5.16]],'#994d34',.109);
      for(const x of [-5.221,2.522]){
        bar([[x,.25,5.184],[x,.13,4.71],[x,.122,.18]],'#663a32',.098);
        bar([[x-.036,.256,5.184],[x-.036,.153,.24]],'#e09f70',.023)
      }
      box(.26,-4.44,8.46,.56,.58,1.48,'#342436','#924938','#653329');
      slab(.22,-4.49,9.94,.65,.68);
      bar([[-2.64,-3.69,9.18],[-2.64,-3.69,11.23]],ink,.044);
      for(let j=0;j<4;j++)bar([[-3.33,-3.9+j*.15,11.12],[-1.95,-3.9+j*.15,11.12]],metal,.024);
      bar([[-2.54,-3.68,9.15],[-1.87,-2.86,8.94]],metal,.067);oval(...P([-1.9,-2.86,9.18]),.256,.427,'#afa399',ink,.034);
      panel(-2.23,.057,2.68,3.98,.843,'Kult Eiche','#e6ce9d','#312337',.528);
      front(.211,()=>{
        for(const [x,col] of [[-3.79,'#176042'],[-.66,'#193d76']]){
          oval(x,3.1,.312,.312,col,'#b88343',.041);
          word('✦',x,3.102,.362,'#f8e4a6',.4)
        }
      });
      side(-5.37,()=>{
        rect(-1.72,2.715,1.38,.644,ink);
        word('Kult Eiche',-1.026,3.02,.224,'#fff2cd',1.25);
        oval(-1.021,3.72,.51,.547,'#d4c597',ink,.029);word('✦',-1.02,3.74,.51,'#2c6947',.66)
      });
      light([-2.29,.19,2.88],1.3);
      umbrella(-2.18,.715);cafe(.21,.778);
      // Perforated windscreen with the brass number on the street side.
      for(let i=0;i<3;i++){
        const X=-5.15+1.341*i;
        box(X,1.84,.045,1.31,.092,1.914,metal,i===0?'#42393c':'#403e48',ink);
        front(1.948,()=>{
          for(let j=0;j<12;j++)for(let k=0;k<6;k++)oval(X+.12+j*.098,1.41+k*.082,.026,.026,ink);
          if(!i){rect(X+.18,1.018,.92,.196,'#c6af8a');rect(X+.25,.478,.73,.11,'#aa8d6a');word('11',X+.65,1.63,.325,'#ffe6b7',.54,'bold','Arial')}
        })
      }
      box(-1.137,.26,.05,.101,1.66,1.901,metal,metal,metal);
      for(const [x,y,k] of [[1.87,.42,.683],[2.61,.39,1],[3.22,-.46,1.31],[5.49,-1.92,.963],[6.36,-1.97,1.36]])pot(x,y,k);
      for(let x of [1.55,4.18])bar([[x,.25,.31],[x,.25,1.784]],'#435232',.061);
      for(let t=0;t<=18;t++){
        const X=1.55+t*.146,Z=1.695+Math.sin(Math.PI*t/18)*.9;
        oval(...P([X,.26,Z]),.133,.163,pick(['#65752f','#8a9634','#334228']))
      }
      if(play)lantern(-5.45,1.18);
      else{lantern(-6.37,1.18);bollard(-6.52,-2.19);bollard(-6.52,-5.88)}
    }

    function petro(){
      // jtue. The corner at Am Brater is round, the shop itself sits in the straight bay.
      pad();glow(2,1.04,5.51);glow(-6.42,-.8,3.8);
      const outline=[[6.82,0],[-6.3,0],[-7.4,-.067],[-8.9,-.35],[-10.1,-.817],[-11.26,-1.31],[-12.7,-2.36],[-14.56,-4.41],[-16.62,-6.9],[-10,-11.55],[-8.34,-12.63],[-6.4,-9.897],[6.82,-9.897]];
      const ring=(z)=>outline.map(([x,y])=>[x,y,z]);
      floor(.014,()=>poly(outline.map(([x,y])=>[x+.48,y+.89]),'#160f2488'));
      // Segmented bays follow the bend, each with its own local wall direction.
      for(let j=7;j>=1;j--){
        const [X,Y]=outline[j+1],[x,y]=outline[j],L=Math.hypot(x-X,y-Y);
        local(X,Y,0,1,Math.atan2(y-Y,x-X)*180/Math.PI,()=>{
          front(0,()=>{
            rect(-.014,0,L+.023,9.79,grad(0,0,L,9.79,shade,wall));
            for(const z of [.32,3.14,6.17,9.47])rect(0,z,L,.075,shade);
            if(L>.9)for(let f=0;f<3;f++){
              const z=.85+f*3.1;glass(.18,z,L-.36,1.54,j%3===0,0);
              if(f===2&&j%2)blind(.18,z+.5,L-.36,1.055)
            }
          })
        })
      }
      front(.008,()=>{
        rect(-6.32,0,13.16,9.775,grad(0,0,1,9.75,wall,pale,wall));
        rect(-6.32,0,13.16,.27,shade);
        for(let i=0;i<2;i++){
          const z=4.05+i*3.1;
          for(const [x,w] of [[-5.8,1.62],[-3.4,1.7],[-.83,1.85],[1.21,2.1],[4.03,2.04]]){
            glass(x,z,w,1.66,x<1,1);
            if(x>1||i===0)blind(x,z+(i?.81:.39),w,i?.85:1.27)
          }
        }
        rect(-6.28,2.46,13.09,.82,grad(0,2.46,0,3.28,'#0e122300','#1b192a9c'));
        // Recessed aluminium frames with a violet pinstripe and clipped glass corners.
        for(const [x,w] of [[-2.86,3.81],[3,2.69]]){
          rect(x,.565,w,2.152,'#655f64');rect(x+.038,.628,w-.076,2.04,'#928985');
          const q=[[x+.153,.81],[x+w-.144,.81],[x+w-.144,2.23],[x+w-.413,2.489],[x+.439,2.489],[x+.153,2.23]];
          poly(q,grad(0,.8,0,2.49,...(night?['#512830','#ffb54d','#5f2f28','#1e2134']:['#1f2832','#53616c','#292e3a','#2e3344'])),'#502f68',.067);
          line([q[0],q[5],q[4],q[3]],'#c399ea',.024);
          for(let t=0;t<6;t++)rect(x+.26+t*(w-.58)/6,.835,.084,.813,'#48223277');
          rect(x+.166,.891,w-.31,.094,'#d3b89e');
          poly([[x+.265,.978],[x+w-.163,2.053],[x+w-.16,2.243],[x+w-.409,2.44],[x+.25,1.302]],'#ded5dc1c');
          const letters='PIZZA PETRO';
          for(let i=0;i<letters.length;i++){
            const t=i/(letters.length-1)-.5;
            word(letters[i],x+w*(.5+t*.737),2.026-t*t*1.15,.282,'#fff0cd',w*.07,'bold','Georgia')
          }
          if(x>0)for(let i=0;i<3;i++){rect(x+.22+i*.391,1.038,.37,.548,['#d5a246','#46b5b3','#c64d43'][i]);for(let j=0;j<4;j++)rect(x+.257+i*.391,1.115+j*.081,.25,.033,'#ffe2b6')}
          else for(let j=0;j<3;j++)rect(x+.59+.091*j,1.09,.094,.294,['#32964e','#ffebdb','#c63b36'][j])
        }
        glass(1.405,.162,1.197,2.377,true,0);
        rect(1.431,1.06,1.159,.083,pale);rect(1.51,.97,.066,.516,ink);
        word('PIZZA PETRO',2.006,2.05,.132,'#ffecdb',1.067);
        word('13',6.224,2,.459,ink,.68,'bold','Arial');
        for(const X of [.8,5.53])oval(X,2.347,.134,.161,'#e1bc79',ink);
        glass(-5.76,.46,1.971,2.11,false,1)
      });
      // Shallow grey flat roof with folded seams over the curved facade.
      face(ring(9.79),tone('#959698','#626679'),ink,.07);
      floor(9.808,()=>{
        g.save();path(outline);g.clip();
        for(let i=-16;i<7;i+=1.17){line([[i,-14],[i,.2]],'#2826385e',.046);line([[i+.06,-14],[i+.06,.2]],'#e3d8c757',.037)}
        for(let i=0;i<205;i++)rect(R()*24-17,-R()*13,.089,.057,'#1c1e2b30');
        g.restore();line([...outline,outline[0]],'#c2bdaf',.119)
      });
      for(let i=0;i<8;i++){
        const [x,y]=outline[i],[X,Y]=outline[i+1];
        bar([[x,y,9.59],[X,Y,9.59]],metal,.087);
        bar([[x,y,9.73],[X,Y,9.73]],edge,.071)
      }
      flat(-4.81,-7.812,3.17,3.31,9.823,3,'#828797');vent(-2.87,-6.527,10.05,1.056);
      for(const x of [-9,-7.65,2.51])vent(x,-4.16,9.81,.808);
      for(let j=0;j<2;j++){
        const z=3.38+3.066*j;
        slab(-4.511,-.04,z,7.99,1.385,.186);
        box(-4.509,1.271,z+.147,7.986,.118,.884,'#c7af9c',tone('#b8a091','#926f71'),'#776471');
        front(1.412,()=>{
          for(let i=0;i<22;i++)rect(-4.419+i*.355,z+.163,.013,.82,'#63444344');
          rect(-4.456,z+.182,7.821,.042,'#f1cebd79')
        })
      }
      slab(-6.38,0,3.19,13.39,1.251,.139);panel(1.854,1.25,2.69,5.26,.611,'P I Z Z A   P E T R O','#f5e1b5','#2a2438',.393);
      for(const x of [.771,3.057]){pot(x,.559,1.04);light([x,.223,2.48],1.28)}
      slab(1.29,-.026,0,1.44,.423,.127);
      if(!play)auto(4.62,3.684,0,'#d4d0c3','#eee8de');
      pot(-5.382,1.07,1.17);lantern(-8.99,1.119);

    }

    function forst(){
      // jsdU and jsdX, widths and ridge heights taken from the local LoD2 data.
      // Only a roof view was supplied. The entrance, materials and windows are a design proposal.
      pad();
      if(play){
        // The narrow measured wing follows the rear property edge. The lot is already in the game.
        cast(5.85,-17.04,3.54,9.54);
        box(5.85,-17.04,0,3.54,9.54,3.6,pale,wall,shade);
        flat(5.8,-17.09,3.64,9.64,3.6,6);vent(7.46,-14.51,3.82,.76)
      }else{
      mat(2.42,-15.52,11.49,18.79,tone('#757371','#3c4051'));
      mat(-13.83,-15.38,16.33,2.52,'#4e5057');
      floor(.044,()=>{
        for(let i=0;i<6;i++)line([[9.32,-14.53+2.55*i],[13.62,-14.53+2.55*i]],'#f6e1baac',.078);
        line([[13.65,-14.56],[13.65,-1.64]],'#efe2c494',.064);
        line([[8.44,-.48],[7.54,.425],[8.44,1.311]],'#f6e1baad',.097)
      });
      for(let j=0;j<20;j++){
        const Y=-14.82+j*.779;
        box(13.932,Y,.02,.394,.813,.867,'#66763c','#4f5c39','#273832',ink,.02);
        for(let b=0;b<8;b++)oval(...P([14.015+R()*.38,Y+R()*.76,.87]),.184,.174,pick(['#5c793e','#3f5533','#749247']))
      }
      cast(-10.22,-14.91,9.45,3.54);
      box(-10.22,-14.91,0,9.45,3.54,3.6,pale,wall,shade);flat(-10.31,-14.96,9.59,3.62,3.6,6);
      vent(-9.01,-13.78,3.82,.76);
      auto(-10.91,-8.37,0,'#33475c','#697486');
      auto(-10.91,-4.58,0,'#babab5','#ddd9cb');
      acacia(-12.31,-11.95,1.087);
      }
      cast(-6.19,-12.47,12.37,12.47,2.379);glow(.07,1.036,5.51);
      // A restrained natural palette keeps the unverified front easy to replace.
      const warm=tone('#f2d9ad','#ceac87'),pine=tone('#2d5145','#263e35');
      box(-6.19,-12.47,0,12.37,12.47,4.731,wall,warm,shade);
      side(6.191,()=>{
        poly([[-12.47,4.73],[-6.23,7.29],[0,4.73]],warm,wood,.087);
        rect(-12.47,.03,12.47,.61,'#604235');
        for(let y=-11.3;y<-1;y+=2.69){glass(y,.99,1.51,1.818,true,2);rect(y-.11,.848,1.74,.139,pine)}
        for(let j=0;j<10;j++){const v=j*.094;line([[-12.4+6.17*v,4.8+2.4*v],[-.07-6.16*v,4.8+2.4*v]],'#483b387d',.051)}
        oval(-6.216,5.62,.514,.514,pine,wood,.057);
        oval(-6.216,5.62,.396,.396,'#f3c987','#d4c397',.04)
      });
      front(.01,()=>{
        rect(-6.18,.03,12.35,.609,'#68493d');
        for(const x of [-5.62,-3.28,1.4,3.73]){
          glass(x,.887,1.851,1.957,true,2);
          rect(x,2.239,1.852,.048,pale);
          for(const X of [x-.207,x+1.87])rect(X,.858,.169,2,pine);
          rect(x-.096,.755,2.051,.119,wood)
        }
        rect(-1.019,.102,2.038,2.933,pine);
        for(const x of [-.896,.051]){glass(x,.716,.818,2.081,true,0);rect(x,.144,.827,.46,wood)}
        rect(-6.18,3.798,12.35,.943,grad(0,3.798,0,4.741,'#42253200','#20132ad0'));
        for(const X of [-5.85,-1.114,1.114,5.84])rect(X-.056,.05,.112,4.651,'#48332c')
      });
      tiles(-6.512,6.51,-6.233,-12.86,7.29,4.593,true);
      tiles(-6.512,6.51,-6.233,.451,7.29,4.593);
      side(6.517,()=>{
        poly([[-12.825,4.6],[-6.23,7.302],[.425,4.6]],tone('#a38c75','#7a615a'),ink,.052);
        for(let j=0;j<10;j++){const v=j*.094;line([[-12.8+6.53*v,4.6+2.641*v],[.401-6.64*v,4.6+2.641*v]],'#483b387d',.051)}
        oval(-6.216,5.62,.514,.514,pine,wood,.057);
        oval(-6.216,5.62,.396,.396,'#f3c987','#d4c397',.04)
      });
      bar([[6.526,-12.86,4.604],[6.526,-6.23,7.326],[6.526,.451,4.604]],ink,.176);
      bar([[6.534,-12.86,4.633],[6.534,-6.23,7.345],[6.534,.451,4.633]],'#a45638',.089);
      for(const x of [-4.6,2.34]){
        box(x,-7.33,6.738,.932,.87,1.343,'#99523b','#803d32','#582f2c');
        box(x-.104,-7.451,8.084,1.14,1.105,.18,pale,wall,shade)
      }
      for(const x of [-3.88,2.372])face([[x,-4.32,6.606],[x+1.56,-4.32,6.606],[x+1.56,-2.841,6.028],[x,-2.841,6.028]],'#4b5864','#d6b69a',.107);
      // Four timber posts and a covered restaurant entrance.
      for(const x of [-5.822,-1.36,1.36,5.822])box(x-.071,.961,.014,.142,.133,3.142,wood,'#80543c',wood);
      for(let j=0;j<27;j++){
        const x=-6.065+j*.452;
        face([[x,0,3.596],[x+.449,0,3.596],[x+.449,1.484,3.146],[x,1.484,3.146]],j%2?pine:'#38604b',ink,.026)
      }
      panel(0,1.508,2.652,6.02,.928,'Zum Forsthaus',pine,'#ffdea2',.687);
      for(const x of [-4.65,-2.41,2.41,4.65]){planter(x,.441,1.56);lamp(x,1.161,2.759,.581)}
      if(!play){
      auto(11.42,-10.67,0,'#33475c','#697486');auto(11.42,-5.561,0,'#babab5','#ddd9cb');
      acacia(-11.29,1.19,1.24);
      }
      menu(1.954,1.889);lantern(-6.93,2.024);pot(-1.694,1.579,1.04);pot(4.69,1.655,.93)
    }

    function bad(){
      // Pool contours and the entrance wings are in map metres relative to (-617,51).
      const {pools,blocks}={"pools":[[[20,0],[22.07,28.08],[25.86,29.42],[29.52,27.59],[30.87,25.51],[30.62,22.09],[31.96,19.9],[32.69,17.57],[31.59,14.77],[29.52,14.16],[26.84,14.03],[25,13.91],[23.17,12.09],[22.93,9.77],[23.66,7.08],[24.88,4.76],[25.24,2.2],[24.03,0.36],[21.95,0]],[[-35.19,-12.22],[-41.54,4.52],[-31.16,12.21],[-19.68,17.57],[-11.99,-3.05]],[[-9.92,-2.2],[3.27,1.95],[17.8,0.24],[17.68,28.33],[2.66,28.45],[-3.32,22.09],[-14.43,18.55],[-11.75,8.55]]],"blocks":[[214782285,[[18.6,-19.03],[5.77,-19.24],[5.2,-11.13],[5.06,-9.4],[8.13,-9.34],[8.15,-9.99],[16.44,-9.83],[16.42,-9.19],[19.23,-9.13],[19.13,-10.71],[18.7,-17.43]]],[214782289,[[24.28,-18.23],[18.7,-17.43],[19.13,-10.71],[25.44,-11.51]]],[214782291,[[0.57,-20.03],[-5.07,-21.75],[-8.68,-11.67],[-1.84,-9.43],[-1.31,-11.89]]],[214782293,[[-12.93,-21.72],[-18.96,-23.59],[-21.67,-16.15],[-22.31,-14.42],[-14.89,-12.05]]],[214782294,[[-17.96,-26.34],[-22.05,-28],[-27.08,-18.93],[-21.67,-16.15],[-18.96,-23.59]]],[214782295,[[-25.05,-31.3],[-21.5,-28.9],[-22.05,-28],[-27.08,-18.93],[-27.41,-18.38],[-31.64,-20.83]]],[214782296,[[5.85,-20.67],[0.81,-21.28],[0.57,-20.03],[-1.31,-11.89],[5.2,-11.13],[5.77,-19.24]]],[214782297,[[-4.53,-23.24],[-8.76,-24.55],[-12.13,-25.6],[-12.93,-21.72],[-14.89,-12.05],[-15.16,-10.86],[-9.72,-8.89],[-8.68,-11.67],[-5.07,-21.75]]]]};
      const white=tone('#f2e6cf','#bcb7af'), steel='#263040',sky=tone('#2278c8','#438ed2');
      function gate(reverse){
        front(-2.861,()=>{
          rect(-3.85,0,7.7,3.54,grad(0,0,0,3.54,'#67594b','#a1b99b','#445843','#1f2938'));
          for(let i=0;i<70;i++)oval(-3.63+R()*7.261,1.42+R()*1.7,.17+R()*.22,.28,pick(['#788548','#557446','#2c4b35','#617851']));
          rect(-3.8,.85,7.6,.245,'#85d5cc');
          poly([[-1.661,0],[-.481,1.793],[.461,1.793],[1.613,0]],'#d5bc8a')
        });
        for(let x of [-4.02,4.02]){
          box(x-.137,-7,.01,.274,9.12,3.54,white,shade,shade);
          for(let y of [-6.6,-2.61,2.964])bar([[x,y,0],[x,y,4.315]],steel,.18)
        }
        for(const y of [-2.7,.22]){
          const W=y< -2?3.908:1.65;
          for(const k of [-1,1]){
            for(let i=0;i<13;i++)bar([[k*(3.92-W*i/12),y,0],[k*(3.92-W*i/12),y,2.73]],steel,.041);
            for(const z of [.09,.82,2.61])bar([[k*3.94,y,z],[k*(3.92-W),y,z]],steel,.062)
          }
        }
        for(const x of [-3.491,3.491]){
          box(x-.2,-.08,.04,.42,.841,1.067,shade,'#53677a',steel);
          bar([[x,-.06,1.13],[x,.56,1.13]],edge,.104)
        }
        for(let j=0;j<20;j++){
          const y=-8.82+j*.619;
          box(-4.37,y,4.029,8.74,.106,.236,'#d7c6a9','#8b6546','#614836',ink,.026)
        }
        for(let x of [-4,-2,0,2,4])bar([[x,-8.92,4.08],[x,3.31,4.08]],wood,.12);
        flat(-4.65,-9.41,9.31,12.88,4.255,9,tone('#777a82','#526175'));
        for(let k=0;k<21;k++)box(-4.3+k*.426,2.57,3.848,.193,1.094,.337,'#ba9862','#bd925b','#68402c',ink,.026);
        box(-4.36,3.056,3.619,8.732,.212,.226,wood,'#543826','#3b2b26');
        panel(0,3.52,3.094,5.47,.698,'N A T U R B A D','#1b4550','#f4e4b7',.421,'Arial');
        for(let x of [-3.34,3.34])light([x,3.54,3.47],1.53)
      }
      function bench(x,y,deg=0){
        local(x,y,0,1,deg,()=>{
          box(-2.51,-.319,0,5.02,.64,.41,white,wall,shade);
          for(let j=0;j<4;j++)box(-2.49,-.315+j*.158,.41,4.98,.146,.072,'#b67e4e','#96603c','#774731',ink,.013)
        })
      }
      function cycle(x,y){
        for(let X of [x-.52,x+.52]){const [u,v]=P([X,y,.37]);oval(u,v,.327,.317,'#00000000',steel,.047);oval(u,v,.041,.046,ink)}
        bar([[x-.52,y,.37],[x,y,.41],[x+.42,y,.77],[x-.16,y,.77],[x-.52,y,.37]],'#993632',.047);
        bar([[x-.15,y,.96],[x,y,.41]],metal,.061);bar([[x+.52,y,.37],[x+.35,y,1.04],[x+.53,y,1.04]],metal,.058);
        bar([[x-.28,y,.95],[x-.09,y,.95]],ink,.089)
      }
      if(entry){
        floor(0,()=>{
          rect(-78,-52,156,79,tone('#5a7a4e','#2a4941'));
          for(let j=0;j<23;j++)for(let i=-50;i<50;i++){
            const x=i*.75+.375*(j%2),y=-2+j*.46;
            rect(x,y,.76,.465,pick(night?['#54505f','#454555','#4b4c5d']:['#bcb195','#c9baa5','#c6b8a1']));rect(x,y,.733,.033,'#372e3553')
          }
          rect(-68,8.42,136,18.55,shade);
          rect(-30,8.293,62,.134,white);
          rect(-5.1,-13.02,10.19,16.75,'#aaa089');
          rect(-5.1,-11,10.18,13.43,'#15152b85')
        });
        acacia(.22,-16,1.43);acacia(-2.55,-17,1.64);
        for(let X of [-24.8,4.08]){
          box(X,-8.611,0,20.72,8.55,3.726,white,wall,shade);
          front(-.059,()=>{
            rect(X,.071,20.71,.211,shade);
            for(let j=0;j<5;j++){
              const u=X+1.251+j*4.28;
              if(j===1||j===3){glass(u,.114,1.393,2.698,false,1);rect(u+.16,1.01,.066,.52,edge)}
              else glass(u,1.429,1.249,.917,true,0)
            }
          });
          flat(X-.15,-8.96,21.03,9.01,3.732,16);
          for(let i=0;i<3;i++)vent(X+4+i*4,-5.27,3.96,.97)
        }
        glow(-4,1.3,4);glow(4,1.3,4);
        for(const X of [-7.93,8.638]){shadeArea(X+(X<0?-.63:1.04)-2.01,1.93,4.22,2.11);auto(X+(X<0?-.63:1.04),2.73,X<0?-19:17,'#323744','#555f6a')}
        floor(.036,()=>{
          oval(-.08,4.063,.469,.476,'#716769',metal,.084);
          for(let j=0;j<7;j++)rect(-.341,3.819+j*.084,.52,.021,metal)
        });
        for(let j=0;j<5;j++)cycle(-13.76+.467*j,2.142+j*.29);
        gate(true);
        for(const x of [-5.69,6.37,-14.5,14.15]){
          mat(x-.865,4.07,1.734,1.74,'#413637');
          acacia(x,4.97,x===6.37?.807:.904)
        }
        for(const x of [-9.19,9.21])bench(x,6.83);
        return
      }
      pad(true);
      floor(.009,()=>{
        path(base);g.clip();
        const sand=tone('#d7bc91','#958376');
        poly([[-38,-33],[-6,-28],[31,-23],[32,-12],[35,-4],[29,7],[30,25],[8,30],[-19,20],[-37,9],[-41,-9]],sand);
        oval(35.3,12.57,9.64,12.077,sand);
        line([[-45,11],[-25,21],[-17,21],[-7,26],[4,32],[17,32],[25,28],[33,24],[39,19]],sand,1.817);
        line(play?[[-6.3,-33.5],[-8.76,-24.55],[-13.65,-6.45],[11,-6.45],[29,-5]]:[[-13,-33],[-10,-26],[-16,-6],[11,-6],[29,-5]],white,3.16);
        if(play){
          line([[31.5,-11],[25,-7],[19,-6]],sand,2.1);
          line([[-16.29,13.8],[-17.63,19.5],[-21.74,22.94]],sand,2.37)
        }
        for(let i=0;i<12;i++){
          const a=-31+i*5.41;
          line([[a,-16],[a-1.4,-5]],'#5546624a',.074)
        }
        for(const [j,q] of pools.entries()){
          line([...q,q[0]],white,1.44);
          poly(q,grad(-13,0,0,24,...(j===1?[tone('#1f9684','#15556b'),tone('#09798c','#103557')]:[tone('#72c7a6','#48a9a8'),tone('#27bcac','#086a82'),tone('#22a994','#0a455c')])),'#164e5d',.29);
          g.save();path(q);g.clip();
          if(j===2){poly([[-14,-5],[25,-3],[25,11],[8,9],[-10,7]],'#d4c38c85')}
          if(j===1){
            for(let i=0;i<5;i++){
              const x=-35+3.99*i,y=-10.58+1.59*i;
              line([[x,y],[x-8.67,y+22.71]],'#1c344b73',.236);
              for(let k=0;k<57;k++)oval(x-.153*k+1.79,y+.4*k+.65,.067,.088,k%8<3?'#ebdfb5ca':'#ac5347bb')
            }
          }
          const X=Math.min(...q.map(p=>p[0])),Y=Math.min(...q.map(p=>p[1]));
          const width=Math.max(...q.map(p=>p[0]))-X;
          for(let h=0;h<width*29;h++){
            const u=X+R()*width,v=Y+31*R();
            line([[u,v],[u+.21,v-.04],[u+.52+R()*.483,v+.064]],pick(['#cffffc6e','#b9ffff4e','#17447433','#a6f6ec3a']),R()*.057+.029)
          }
          for(let k=0;k<Math.min(6,q.length);k++){
            const X=q[k][0],Y=q[k][1];if(night)halo(X,Y,5,'#57fff494','#3ee1e252')
          }
          g.restore()
        }
        for(let i=0;i<60;i++){
          const x=-9.2+R()*26.3,y=(i%2?(x<3.25?.314*x+.9:2.328-.113*x):(x<2.66?.72*x+25.8:28.24))+R()*1.043;
          const rr=.25+R()*.58;
          oval(x,y,rr,rr*.657,pick(['#9b9282','#645c62','#b5a68d']),'#544b50',.061)
        }
      });
      // Solar panels follow the individual roof polygons.
      for(const [n,q] of blocks.sort((a,b)=>a[1][0][0]-b[1][0][0])){
        const z=n===214782297?4.1:3.72;
        const upper=q.map(([x,y])=>[x,y,z]);
        for(let i=0;i<q.length;i++){const j=(i+1)%q.length;face([q[i],q[j],upper[j],upper[i]],i%2?wall:shade,ink,.066)}
        face(upper,white,ink,.098);
        floor(z+.056,()=>{
          g.save();path(q);g.clip();
          if([214782291,214782293,214782294,214782295].includes(n)){
            g.translate(...q[0]);g.rotate(.294);
            for(let ix=-8;ix<10;ix++)for(let iy=-7;iy<7;iy++){
              const X=ix*1.044,Y=iy*1.695;
              rect(X,Y,.949,1.58,pick(['#294667','#385575','#30466b']));
              rect(X+.45,Y,.022,1.59,'#85aaca');rect(X,Y+.82,.95,.037,'#6e91b3')
            }
          }else if(n===214782297)rect(-17,-31,17,26,'#565d73');
          else{for(let j=0;j<18;j++)rect(-5+R()*31,-23+R()*12,.46,.43,'#595963')}
          g.restore();line([...q,q[0]],white,.33)
        })
      }
      if(play){
        // Street entrance and the covered passage between the two wings.
        local(-8.76,-24.55,0,1,16,()=>{
          for(const x of [-4.25,4.25]){
            glow(x,-1.3,3);bench(x,-2.35,90);
            box(x*.74,-.25,0,.24,.25,4.16,metal,wood,ink)
          }
          for(let j=0;j<13;j++)slab(-2.87,.08+j*1.07,4.18,5.74,.117,.086);
          floor(4.35,()=>{
            rect(-3.23,.19,6.46,1.86,'#12505d');
            g.translate(0,1.07);g.scale(1,-1);word('NATURBAD',0,0,.96,white,5.63,'bold','Arial')
          });
        });
      }
      // Pool-side dressing rooms, gates and shaded windows.
      for(const [x,y,X,Y,count] of [[-31.64,-20.71,-27.16,-18.96,2],[-27.02,-18.96,-22.34,-16.16,2],[-21.99,-16.14,-14.98,-12.1,3],[-8.75,-11.67,-1.89,-9.41,3],[5.18,-11.09,18.56,-9.17,6]]){
        local(x,y,0,1,Math.atan2(Y-y,X-x)*180/Math.PI,()=>{
          const d=Math.hypot(X-x,Y-y)/count;
          for(let i=0;i<count;i++)front(.02,()=>glass(d*i+.29,.619,d-.59,1.907,i%3===0,0))
        })
      }
      local(-12.075,-9.671,0,1,19,()=>{
        if(!play)front(.04,()=>{rect(-2.77,.17,5.54,3.221,'#293338');for(let i=0;i<19;i++)rect(-2.69+i*.29,.14,.08,3.32,shade)});
        panel(0,.098,2.496,5.51,.854,'NATURBAD','#124956','#fff2c2',.64,'Arial')
      });
      for(const X of [-24,-21.5,-18.95])group(X,-12.1,1.27,()=>cafe(0,0));
      for(const [x,y] of [[-21.42,-11.03],[-10.79,-3.39]]){
        bar([[x,y,0],[x,y,2.8]],ink,.119);
        for(let i=0;i<8;i++){
          const t=Math.PI*.25*i;
          face([[x,y,3.24],[x+2.42*Math.cos(t),y+2.42*Math.sin(t),2.29],[x+2.42*Math.cos(t+.7854),y+2.42*Math.sin(t+.7854),2.29]],i%2?'#b43d30':'#f06746',ink,.097)
        }
      }
      for(let j=0;j<8;j++){
        const x=-4+j*2.52,y=-4.85;
        slab(x,y,.21,1.66,3.156,.22);face([[x,y,1.45],[x+1.66,y,1.45],[x+1.66,y+.98,.44],[x,y+.98,.44]],j%2?'#26869d':'#d18b3b',ink,.041)
      }
      // Footbridge and low slide into the shallow basin.
      local(play?-4.3:0,0,0,1,0,()=>{
      box(-12.2,15.78,.31,9.57,2.91,.54,white,shade,ink);
      for(const y of [15.78,18.67])bar([[-12.38,y,1.7],[-2.66,y,.74]],white,.332);
      for(let j=0;j<3;j++)slab(-12.15,13.71+j*.707,j*.244+.121,1.89,.707,.16);
      for(const y of [15.86,18.64]){
        for(let i=0;i<7;i++)bar([[-12+i*1.14,y,.86],[-12+i*1.14,y,1.66-i*.111]],metal,.087);
        bar([[-12,y,1.71],[-4.8,y,1.03]],steel,.091)
      }
      });
      const posts=[[23.71,-.19,6.27],[23.58,18.44,4.87],[32.66,11.27,4.1],[28.116,21.81,5.06],[23.81,7.178,6.45]];
      for(const [x,y,z] of posts)bar([[x,y],[x,y,z]],steel,.241);
      for(const [a,b,c,k] of [[0,2,4,'#e1dab3'],[1,2,3,'#e8dfb2'],[4,2,1,sky]]){
        const q=[posts[a],posts[b],posts[c]];floor(0,()=>poly(q.map(([x,y])=>[x+1.84,y+1.89]),'#18193366'));
        face(q,k,white,.14);
        if(k===sky)face([q[0],q[1],[26.291,11.13,4.26]],'#175096')
      }
      for(let i=0;i<2;i++){
        const x=34.42+i*3.9,y=6.01+i*8.46;
        for(const k of [-1,1])bar([[x-1.2,y+k*2.32,0],[x,y+k*2.32,3.33],[x+1.2,y+k*2.32,0]],wood,.209);
        bar([[x,y-2.32,3.33],[x,y+2.32,3.33]],'#bb5038',.211);
        for(const k of [-1,1]){bar([[x,y+k*1.23,3.33],[x+.32,y+k*1.23,.816]],ink,.071);slab(x-.04,y+k*1.23-.51,.763,.733,1.004)}
      }
      if(!play){
      box(28.14,24.78,0,4.49,4.69,2.76,'#b43634',wall,shade);
      flat(27.994,24.615,4.789,5,2.76,3,'#bd4937');
      }
      for (const [x,y,a] of [[-36,15,28],[-28,18,28],[7,30,0],[38,1,57],[30,-7,66]])bench(x,y,a);
      for (let i=0;i<5;i++) {
        const X=-35.6+i*3.04,Y=-16.95+i*1.28;
        slab(X,Y,.02,1.23,1.892,.163)
      }
      const trees=play?[[-39,-22,1.56],[-41,14,1.24],[-21,26,1.41],[32,-4,1.4],[36,25,1.06],[-37,22,1.4],[23,-23,1.2],[11,-24,1.41],[-2,-27,1.22]]:
        [[-40,-23,1.667],[-41,14,1.237],[-21,26,1.41],[41,-15,1.53],[40,-8,1.22],[37,28,1.36],[-39,23,1.44],[27,-27,1.67],[12,-28,1.58],[-2,-28,1.24]];
      for(const [x,y,k] of trees)acacia(x,y,k);
      for(const [x,y] of [[-33,-13.52],[-14,-5.22],[17,-6],[30,.44],[22,31.29],[-21.74,18.7]]){
        glow(x,y,3.6);group(x,y,1.15,()=>lantern(0,0))
      }
    }

    function reise(){
      // jqdi. Local x follows the east storefront, y increases towards the street.
      // Origin (295.09144,651.36158), basis u=(.84630105,-.53270492).
      // Approximate upper storeys. The LoD2 roof has an implausible eave at ground level.
      const rose=tone('#e9977f','#c67966'),salmon=tone('#ffbaa0','#e49679'),rust=tone('#af5848','#823e38'),
        lead=tone('#4b515d','#343340'),sill=tone('#eee7dd','#d6c6af'),aqua=tone('#68b8be','#49969f'),
        roofHi=tone('#cdd5dc','#8f9baf'),roofLo=tone('#8a9baa','#505e78'),rail='#302e37',cream='#ffefc7';
      const sheet=(a,b,c,d,steps,base,hi)=>{
        face([a,b,c,d],base,ink,.06);
        const mid=(p,q,k)=>p.map((v,j)=>v+(q[j]-v)*k);
        for(let i=0;i<steps;i++){
          const v=i/steps,t=(i+1)/steps;
          const p=mid(a,b,v),q=mid(d,c,v);
          face([p,mid(a,b,t),mid(d,c,t),q],i%4===0?'#d2ebff10':'#23304408');
          bar([p,q],'#151e385f',.053);
          bar([mid(a,b,v+.006),mid(d,c,v+.006)],hi,.025)
        }
        bar([a,b,c,d,a],rail,.08);bar([d,c],hi,.05)
      };
      function renderPlaster(x,z,w,b,c){
        rect(x,z,w,b,c);
        if(!mini)for(let i=0;i<Math.floor(w*b*13);i++){
          rect(x+R()*(w-.036),z+R()*(b-.04),.009+R()*.027,.006+R()*.024,i%2?'#3f2a271e':'#ffce931e')
        }
      }
      function upstairs(x,z,w,h,on,shut=.25){
        rect(x-.075,z-.166,w+.21,h+.186,'#442d365e');
        rect(x-.062,z-.07,w+.124,h+.13,rust);rect(x,z,w,h,lead);
        rect(x+.053,z+.054,w-.106,h-.11,grad(x,z,x+w*.55,z+h,...(night&&on?['#8f422b','#fcae54','#fee4a4','#ac6756']:['#1d303c','#496073','#899da4'])));
        for(let j=0;j<13;j++){
          const a=x+.06+j*(w-.12)/13;
          rect(a,z+.06,(w-.12)/13+.004,h*(.41+R()*.049),j%3===0?'#efeee492':j%3===1?'#e7d6c78a':'#faf2d0b9')
        }
        rect(x,z+h*.5,w,.039,'#582c29');rect(x,z+h*.5+.039,w,.018,sill);
        blind(x+.05,z+h*(1-shut),w-.1,h*shut,tone('#b5bdbe','#737580'));
        rect(x-.104,z-.079,w+.208,.074,sill);rect(x-.11,z-.027,w+.22,.025,cream)
      }
      function blocks(x,z,w,h){
        rect(x,z,w,h,'#325965');
        const cols=Math.round(w/.253),rows=Math.round(h/.253),cw=w/cols,ch=h/rows;
        for(let j=0;j<rows;j++)for(let i=0;i<cols;i++){
          const a=x+i*cw,b=z+j*ch,lit=night&&(i<2||j<3||j>rows-5);
          rect(a+.006,b+.006,cw-.014,ch-.014,lit?pick(['#7ac1c4','#70a39d','#b0d1bf']):pick([aqua,'#4e8d9b','#658f96','#42818f']));
          rect(a+.039,b+.036,cw-.078,ch-.078,'#142d4c43');
          line([[a+.022,b+.019],[a+.018,b+ch-.028],[a+cw-.02,b+ch-.028]],'#e4faf886',.018);
          line([[a+.054,b+.039],[a+cw-.02,b+.039],[a+cw-.02,b+ch-.047]],'#1b2f4877',.023)
        }
        poly([[x,z],[x+w*.43,z],[x+w,z+h],[x+w*.72,z+h]],'#d2faff1c');
        trim(x,z,w,h,lead,.054);rect(x-.022,z-.068,w+.044,.06,sill)
      }
      function stone(x,z,w,b){
        rect(x,z,w,b,'#958f90');
        const rows=Math.floor(b/.246),dy=b/rows;
        for(let j=0;j<rows;j++)for(let i=-1;i<=w/.53;i++){
          const X=x+(i+(j%2)*.5)*.53,start=Math.max(x,X),end=Math.min(x+w,X+.518);
          if(end>start)rect(start,z+j*dy,end-start,dy-.012,(j>>1)%2?pick(['#706e76','#696a74','#757581']):pick(['#b9b3a5','#aca9a3','#bab6ad']))
        }
      }
      function signature(x,z,w){
        g.save();g.translate(x,z);g.scale(w,w);
        g.beginPath();g.moveTo(-.39,.18);g.bezierCurveTo(-.25,-.53,.14,-.47,.405,.071);
        g.lineCap='round';g.lineWidth=.134;g.strokeStyle='#7c2431';g.stroke();
        g.translate(-.007,.03);g.lineWidth=.108;g.strokeStyle='#eb443b';g.stroke();
        line([[-.50,.223],[-.228,.223]],'#ed453a',.109);
        oval(.429,.391,.102,.107,'#9b2932');oval(.425,.419,.101,.1,'#ff5842');g.restore()
      }
      pad();cast(-8.66,-11.53,17.41,12.21,2.52);cast(-7.76,-4.06,7.85,6.32,1.53);
      glow(1.11,1.1,3.82);glow(6,.27,4.36);
      // Garden fence and service alley at the right of the shop.
      for(let j=0;j<5;j++){
        const Y=-11.66+j*2.39;
        box(10.03,Y,.04,.14,.15,1.81,wall,wood,wood);
        for(let k=0;k<8;k++)box(9.991,Y,.14+k*.205,.09,2.381,.169,'#977552','#6a4d3e','#6a5041',ink,.013)
      }
      for(const y of [-10.5,-8.25,-5.84])acacia(9.45,y,.75);
      // Narrow court between pitched roofs. Stair and glazed landing.
      box(-9.8,-11.55,0,18.64,4.77,3.99,shade,wall,lead);
      floor(4,()=>{
        rect(-9.8,-11.55,18.57,4.72,'#665f67');
        for(let j=0;j<8;j++)line([[-9.8,-11.48+j*.58],[8.77,-11.48+j*.58]],'#222739',.026)
      });
      for(let i=0;i<9;i++)slab(-.8,-7.77-i*.39,4.04+.182*i,2,.396,.198);
      for(const x of [-.8,1.19])bar([[x,-7.58,4.93],[x,-11.05,6.49]],metal,.067);
      for(const x of [-7.81,-5.99,3.66,6.15])vent(x,-10.48,4.02,.833);
      box(2.45,-11.86,3.94,5.78,.42,1.1,sill,wall,shade);
      // West wing follows the angled front line, about nine degrees off the shop axis.
      local(-7.44,2.98,0,1,-9,()=>{
        box(0,-13.83,.012,4.52,13.83,8.35,roofLo,wall,shade);
        side(4.524,()=>{
          for(const j of [1.01,4.17,6.72])for(const x of [-12.7,-10.32,-8.04,-5.68,-3.448,-1.34])
            glass(x,j,.86,1.13,j<5&&x!==-8.04,0)
        });
        front(.018,()=>{
          stone(0,0,4.525,3.43);renderPlaster(0,3.43,4.525,4.926,salmon);
          for(const x of [.46,2.43]){
            upstairs(x,3.842,1.49,1.717,x>2,.52);
            upstairs(x,6.32,1.49,1.51,x<2,.28)
          }
          rect(.32,.08,1.54,2.562,rail);glass(.434,.25,1.32,2.25,true,0);
          rect(.86,.95,.16,.03,cream);glass(2.31,.86,1.72,1.72,false,1);
          rect(.01,.012,4.49,.136,lead);rect(0,3.34,4.5,.088,sill);
          rect(.012,8.045,4.49,.32,'#3326374f');
          poly([[0,8.35],[4.52,8.35],[4.52,9.61]],salmon,ink,.061)
        });
        sheet([-.12,-12.4,8.36],[-.12,.21,8.36],[4.56,.21,9.68],[4.56,-12.4,9.68],31,roofHi,'#d9e3eb');
        bar([[.1,.059,.14],[.1,.059,8.27],[-.063,.09,8.4]],metal,.084);
        for(const y of [-12.27,-8.27,-4.27,-.27])bar([[.012,y,8.44],[4.55,y,9.678]],'#64687566',.031)
      });
      // Recessed stairwell with glass blocks and a grey banded masonry base.
      box(-4.27,-10.65,.03,4.24,10.87,8.39,roofLo,wall,shade);
      front(.236,()=>{
        stone(-4.29,0,4.33,3.64);blocks(-4.29,3.64,4.33,4.74);
        rect(-4.25,.04,4.21,.153,lead)
      });
      sheet([-4.9,-10.63,9.68],[-4.53,1.62,9.68],[.16,.41,8.37],[.16,-10.63,8.37],29,roofLo,'#96acbf');

      // Street shop behind the projecting upper floor.
      box(0,-6.52,.053,7.61,5.69,3.126,lead,'#242334','#373741');
      front(-.819,()=>{
        rect(.186,.122,7.228,2.964,grad(0,.122,.18,3.05,...(night?['#402738','#ea9452','#ad633c','#412c35']:['#33212a','#825749','#523b33','#241f2b'])));
        // Backlit horizon and a cut-paper palm on the wall behind the desk.
        rect(.386,1.123,2.37,1.26,cream);
        rect(.427,1.166,2.288,1.174,grad(.4,1.168,.4,2.34,'#1c7986','#57ccc1','#f5cd81','#f78d54','#596692'));
        oval(1.944,1.754,.219,.219,'#ffe9a8');
        poly([[.43,1.347],[1.68,1.387],[2.701,1.33],[2.701,1.17],[.43,1.17]],'#eacc92');
        line([[.847,1.285],[.924,1.63],[1.085,1.966]],'#222d35',.055);
        for(let j=0;j<7;j++){
          const a=j*1.1;
          poly([[1.085,1.954],[1.085+.312*Math.cos(a+.422),1.978+.184*Math.sin(a+.422)],[1.085+.396*Math.cos(a),1.932+.247*Math.sin(a)]],'#203635')
        }
        rect(.368,.515,3.34,.448,'#6a3d2c');rect(.308,.966,3.434,.105,'#cf9562');
        for(let j=0;j<26;j++)rect(.413+j*.125,.54,.063,.382,'#321e25');
        for(let j=0;j<4;j++){
          const x=2.94+j*.18;
          rect(x,1.077,.15,.284,['#ffd782','#b7433f','#3d9b8a','#f7a155'][j]);
          rect(x+.012,1.284,.125,.043,cream)
        }
        for(const x of [1.223,3.269,6.927]){
          rect(x-.008,2.61,.016,.53,ink);
          poly([[x-.146,2.478],[x-.047,2.667],[x+.047,2.667],[x+.146,2.478]],lead,ink,.024);
          oval(x,2.462,.145,.034,'#ffdea2');if(night)halo(x,2.438,.739,'#ffdb85b7','#ffad473e')
        }
        // Striped curtain and recessed entrance to the right of the display.
        rect(4.716,.082,1.59,2.304,'#30232c');
        for(let i=0;i<19;i++){
          const x=4.81+i*.071;
          rect(x,.158,.073,2.138,['#b1a294','#776e6d','#dfbc97','#81949b','#8e7158'][i%5]);
          rect(x,.165,.023,2.124,'#14213160')
        }
        rect(4.78,1.118,.014,.457,sill);
        oval(5.47,2.624,.401,.162,'#f4dbb5',ink,.026);
        word('REISEN',5.47,2.619,.132,lead,.62,'bold','Arial');
        for(let j=0;j<3;j++){
          const x=[.164,4.708,6.315][j],w=[4.544,1.607,1.097][j];
          rect(x,.135,w,2.941,grad(x,.115,x+w*.35,3.016,...(night?['#17203889','#21173414','#0d153453']:['#2a415782','#5860776c','#1d2639a3'])));
          poly([[x+.03,1.267],[x+w*.74,3.066],[x+w-.067,3.066],[x+.068,.674]],'#ffe0c42b');
          line([[x+.04,.29],[x+.04,3.034],[x+w-.06,3.034]],'#b9dbec71',.021)
        }
        for(const x of [.171,1.535,2.772,4.024,4.711,6.311,7.396]){
          rect(x-.038,.051,.081,3.059,'#15141c');rect(x-.036,.07,.009,3.047,'#aa8e7c')
        }
        for(const z of [.054,1.512,3.012]){
          rect(.138,z,4.56,.058,ink);rect(6.317,z,1.098,.058,ink)
        }
        rect(4.718,2.376,1.589,.074,ink);
        rect(4.8,1.017,.031,.416,'#edd5ab');rect(4.797,1.213,.142,.037,'#e6cdba');
        rect(4.129,.151,.426,1.023,'#bc4a36');rect(4.149,.591,.387,.563,'#ffeacc');
        for(let i=0;i<5;i++)rect(4.19,.942-.051*i,.218+.091*R(),.012,lead);
        word('TOUR',4.34,.399,.113,'#ffffcd',.378,'bold','Arial');
        word('Die schönsten',.878,2.512,.127,sill,1.025,'normal','Arial');
        word('Urlaube der Welt',.878,2.346,.119,sill,1.046,'normal','Arial');
        signature(.822,.466,.616);
        for(let i=0;i<4;i++){
          const x=1.86+i*.48;
          word('AIDA'[i],x+.022,.369,.626,ink,.546,'900','Arial');
          word('AIDA'[i],x,.399,.626,['#68d2ea','#f47163','#ffce46','#91d052'][i],.546,'900','Arial')
        }
      });
      // Open return and a dark metal frame below the overhang.
      side(7.624,()=>{
        rect(-6.48,.117,5.651,2.988,'#282936');
        for(let j=0;j<4;j++)glass(-6.314+j*1.39,.33,1.16,2.34,j===2,0)
      });
      box(-.032,-6.47,3.092,8.666,6.591,3.766,roofLo,rose,rust,ink,.055);
      side(8.642,()=>{
        for(const y of [-5.64,-3.11])upstairs(y,4.214,1.352,1.653,false,.83);
        rect(-6.471,6.55,6.578,.304,'#31223445');
        poly([[-6.47,6.84],[-3.14,7.989],[.119,6.84]],rust,ink,.054);
        rect(-.367,3.1,.086,3.691,lead)
      });
      front(.126,()=>{
        renderPlaster(-.023,3.118,8.626,3.729,grad(-.023,3.106,1.219,6.809,rust,rose,salmon));
        rect(-.014,6.57,8.611,.297,grad(0,6.57,0,6.83,'#44213600','#471e3261'));
        upstairs(1.283,4.424,1.223,1.787,true,.446);
        rect(.026,3.113,8.567,.061,rust);
        oval(8.29,5.122,.051,.051,cream);rect(8.265,5.045,.043,.045,rail);
        if(night)for(const x of [1.814,4.63,6.437])halo(x,3.854,1.93,'#ffedc17a','#ff974437',.74)
      });
      // The shallow standing-seam roof returns into the taller glazed wing.
      sheet([-.243,-6.655,6.856],[8.788,-6.655,6.856],[8.788,-3.14,8.034],[-.243,-3.14,8.034],29,roofLo,'#98aabb');
      sheet([-.243,-3.14,8.034],[8.788,-3.14,8.034],[8.788,.346,6.891],[-.243,.346,6.891],29,roofHi,'#dbe1de');
      bar([[-.25,-3.14,8.051],[8.797,-3.14,8.051]],lead,.141);
      bar([[-.25,-3.14,8.136],[8.797,-3.14,8.136]],'#d2d7d2',.065);
      bar([[-.25,.354,6.82],[8.797,.354,6.82]],metal,.103);
      // Three cylindrical columns and the illuminated sign with its blue end panel.
      for(const x of [.161,4.047,8.119]){
        shadow(x,.335,.245,.201);
        const w=.265;
        bar([[x,.333,.04],[x,.333,3.148]],ink,w+.052);
        front(.341,()=>{
          rect(x-w*.5,.014,w,3.11,grad(x-w*.5,0,x+w*.5,0,'#2c2831','#635e62','#494550','#24232c'));
          rect(x-w*.38,.156,.016,2.831,'#efd5ba61')
        });
        oval(...P([x,.335,.055]),.138,.061,'#353441')
      }
      box(1.323,.153,3.143,5.692,.215,1.157,'#e3dbcf',cream,'#8da6b6',ink,.043);
      front(.377,()=>{
        rect(1.331,3.151,5.675,1.138,grad(1.331,3.15,1.331,4.285,'#eddcc8','#fff8e6','#fffff6'));
        rect(1.337,3.16,1.115,1.121,grad(1.33,3.16,1.33,4.278,'#789fe2','#c6e7fb'));
        signature(1.889,3.675,.836);
        word('Reisecafé SelectedTravel',4.725,3.899,.363,'#296574',4.201,'bold','Arial');
        word('Ihr Reisebüro & Café',3.784,3.488,.222,'#40738c',2.277,'bold','Arial');
        rect(2.449,3.156,.009,1.126,'#5e6672');trim(1.327,3.151,5.677,1.136,'#45404c',.015)
      });
      floor(.042,()=>{
        rect(4.738,-.695,1.625,.786,'#36323b');trim(4.766,-.669,1.561,.716,'#937867',.021);
        for(let i=0;i<13;i++)rect(4.798,-.646+i*.05,1.492,.016,'#b3a68a40')
      });
      if(night)for(const x of [2.002,5.655,6.747])light([x,-.31,2.874],1.086);

      // One glass bistro table and the two curved wire chairs against the block wall.
      const steelGrey='#a79d91';
      function seat(x,y,turn){
        local(x,y,0,1,turn,()=>{
          shadow(0,0,.382,.334);
          for(const j of [-1,1])for(const i of [-1,1])
            bar([[i*.264,j*.249,.033],[i*.168,j*.172,.482]],steelGrey,.026);
          const arc=(r,z)=>Array.from({length:18},(_,i)=>{const a=i*Math.PI/17;return [r*Math.cos(a),-r*Math.sin(a),z+.066*Math.sin(a)]});
          for(let j=0;j<11;j++)bar(arc(.291,.515+j*.034),'#2d2932',.028);
          for(let j=0;j<=16;j+=2)bar([arc(.248,.477)[j],arc(.291,.887)[j]],metal,.034);
          bar(arc(.299,.894),steelGrey,.035);
          floor(.472,()=>oval(0,0,.289,.264,'#39333a',steelGrey,.032));
          for(const i of [-1,1])bar([[i*.285,-.029,.873],[i*.285,.17,.648],[i*.209,.212,.475]],steelGrey,.029)
        })
      }
      seat(-2.499,1.017,-38);seat(-.647,1.326,64);
      shadow(-1.589,1.36,.51,.359);
      for(let j=0;j<4;j++){
        const a=j*1.571+.275;
        bar([[-1.589+.394*Math.cos(a),1.36+.394*Math.sin(a),.019],[-1.589,1.36,.308],[-1.589,1.36,.753]],steelGrey,.032)
      }
      floor(.759,()=>{
        oval(-1.589,1.36,.484,.484,'#7c9b9cac',ink,.032);
        oval(-1.589,1.36,.451,.451,'#acc4b929','#d4e5e1',.018);
        line([[-1.886,1.541],[-1.567,1.025]],'#fbe5c792',.061)
      });
      pot(-2.978,2.218,.762)
    }

    ({city,eiche,petro,forst,bad,reise})[id]();
    // Tilt the sign fascia towards the steep game camera at its actual position.
    // The full-size gallery keeps the vertical signs and their original lettering.
    if(play&&!bath){
      function fascia(x,y,w,b,name,bg,fg){
        g.save();g.translate(x,y);
        if(play.matrix[0]<0)g.rotate(Math.PI);
        rect(-w/2-.06,-b/2-.05,w+.12,b+.18,ink);
        rect(-w/2,-b/2,w,b,bg);
        trim(-w/2+.06,-b/2+.06,w-.12,b-.12,fg,.033);
        for(const t of [-1,1])oval(t*(w/2-.23),0,.072,.072,fg);
        g.scale(1,-1);word(name,0,-.015,b*.81,fg,w-.76,'bold','Arial');
        g.restore()
      }
      if(id==='city'){
        fascia(-9.13,-1.23,8.27,1.01,'City Kebap Haus','#7d1d2c','#ffe4ab');
        fascia(10.62,.24,9.3,.99,'Schwalbacher Kiosk','#20263c','#ffda91')
      }
      if(id==='reise')fascia(4.17,-1,7.43,.97,'SelectedTravel','#f5eadd','#255268');
      if(id==='petro')fascia(1.84,-.23,6.52,.98,'PIZZA PETRO','#efd7ae','#302735');
      if(id==='eiche')fascia(-2.23,-1.04,5.51,.91,'Kult Eiche','#ebcc96','#282333');
      if(id==='forst')fascia(0,.01,6.65,1.02,'Zum Forsthaus','#213930','#ffe1a3')
    }
    g.restore()
  }
  return {sites,render}
})();

// Registration of the gallery models in game metres. The forward and inverse
// transforms are shared by rendering, walkable openings, props and travel.
const placesArt=(()=>{
  const sites=[
    {id:'city',at:[507.0964,634.1952,.818,.574],rise:.5,res:34,
      rect:[-21,-20,22,8],
      perimeter:[[-18.6,-11.8],[19.9,-11.5],[20,5.9],[0,6.1],[-9,5.25],[-15,3.2],[-18.6,1.3]],
      items:[[-16.3,.55,.49],[-13.77,.57,.53],[-11.42,1.6,1.13],[-7.95,1.6,1.13],[-5.01,1.42,.51],
        [15.71,1.62,.31],[17.71,.76,2.19,.76],...[1.32,5.74,10.13,14.5].map(x=>[x,5.14,.28])],
      bays:[[4.53,3.18],[10.82,3.18]],
      arrivals:[['city','City Kebap Haus',4762775061,-8.65,4.04,16,[-9.14,7.53,1,.24]],['kiosk','Schwalbacher Kiosk','kiosk',8,3.23,17,[8.1,8.05,1,-.027]]]},
    {id:'eiche',at:[389.16241,666.56272,.411,.912],rise:.36,res:42,rect:[-8,-12,9,6],
      perimeter:[[-5.62,-7.41],[7.38,-7.75],[7.5,3.71],[2.5,4.45],[-5.74,4.1]],
      items:[[-3.1,1.88,2.26,.26],[-1.09,1,.26,1],[-5.45,1.18,.27],[.21,.78,.9],[2.49,.28,1,.55],[5.87,-1.92,.93,.49]],
      arrivals:[['eiche','Kult Eiche',381892494,-4,3.38,19,[-7.74,3.41,-.135,1]]]},
    {id:'petro',at:[204.41236,600.9931,-.298,-.955],rise:.42,res:36,rect:[-19,-19,9,5],
      perimeter:[[-17,-6.9],[-8.37,-12.97],[7.17,-10.25],[7.17,3.01],[-6.3,3.12],[-10,2.54],[-13.7,.32],[-16.97,-4.5]],
      items:[[.77,.56,.47],[3.06,.56,.47],[-5.38,1.07,.55],[-8.99,1.12,.29]],
      arrivals:[['petro','Pizza Petro',2083978780,1.97,2.04,19]]},
    {id:'forst',at:[231.13,762.085,-.542,-.841],rise:.49,res:40,rect:[-10,-21,11,6],
      perimeter:[[-7.48,-12.62],[6.35,-12.62],[6.35,.2],[3.02,1.1],[2.35,2.6],[-7.46,3.12]],
      items:[[-6.93,2.02,.29],[-1.69,1.58,.51],[4.69,1.65,.42],[1.95,1.89,.43],
        ...[-4.65,-2.41,2.41,4.65].map(x=>[x,.44,.89,.49])],
      arrivals:[['forst','Zum Forsthaus',4756753282,.07,3.32,19,[3.57,5.48,.118,1]]]},
    {id:'reise',at:[295.09144,651.36158,.84630105,-.53270492],rise:.45,res:40,rect:[-12,-18,13,6],
      perimeter:[[-9.94,-10.98],[9.2,-11.85],[10.24,-10.58],[10.24,1.04],[.06,2.52],[-3.4,2.98],[-7.61,3.54]],
      items:[[-2.98,2.22,.39],[-2.49,1.02,.37],[-1.59,1.36,.52],[-.65,1.33,.36],
        [.16,.34,.29],[4.05,.34,.29],[8.12,.34,.29],[10.04,-5.64,.18,6.12]],
      arrivals:[['reise','Reisecafé SelectedTravel','reise',5.49,1.21,19,[5.87,3.32,1,-.132]]]},
    {id:'bad',at:[-617,51,1,0],rise:.46,res:18,rect:[-46,-38,46,35],
      perimeter:[[-45,-23],[-36,-37],[-20,-34],[-6,-31.6],[23,-27],[26,-26],[31,-11],[42,-5],[45,3],[45,25],[36,33],[-31,33],[-45,21]],
      items:[[-21.45,-11.9,3.8,1.04],[-10.79,-3.39,.38],[34.42,6.01,1.19,2.56],[38.32,14.47,1.19,2.56],
        ...Array.from({length:8},(_,j)=>[-3.17+j*2.52,-3.27,.91,1.69]),
        ...[[-33,-13.52],[-14,-5.22],[17,-6],[30,.44],[22,31.29],[-21.74,18.7],[23.71,-.19],[23.58,18.44],
          [32.66,11.27],[28.116,21.81],[23.81,7.18],[-21,26],[-41,14],[-37,22],[11,-24],[-2,-27],[-39,-22],[32,-4],[36,25],[23,-23]].map(([x,y])=>[x,y,.39])],
      arrivals:[['bad','Naturbad Schwalbach',206727858,-1,-6.45,8],['eingang','Naturbad · Eingang',null,-7.6,-29.85,15,[-7.2,-34.69,1,.192]]]}
  ];
  const entries=new Map(),bays=[],owners=new Map();
  for(const s of sites){
    s.index=Viertel.sites.findIndex(model=>model.id===s.id);
    for(const suffix of Viertel.sites[s.index].ids)
      owners.set((s.id==='bad'?'DEHE06200001':'DEHE06200000')+suffix,s);
    const [ox,oy,a,b]=s.at,len=Math.hypot(a,b),u=a/len,v=b/len;
    s.world=(x,y)=>[ox+u*x-v*y,oy+v*x+u*y];
    s.local=(x,y)=>[u*(x-ox)+v*(y-oy),u*(y-oy)-v*(x-ox)];
    s.matrix=[u,v,-v,u,ox,oy];
    const [L,T,R,B]=s.rect;
    s.L=L;s.T=T;
    const points=[s.world(L,T),s.world(R,T),s.world(L,B),s.world(R,B)];
    const xs=points.map(p=>p[0]),ys=points.map(p=>p[1]);
    s.box=[Math.min(...xs),Math.min(...ys),Math.max(...xs),Math.max(...ys)];
    for(const [x,y] of s.bays||[]){
      const [X,Y]=s.world(x,y);bays.push({x:X,y:Y,a:Math.atan2(u,-v)});
    }
    for(const [id,title,poi,x,y,scale,curb] of s.arrivals){
      const xy=s.world(x,y);
      let parking;
      if(curb){
        const [px,py,dx,dy]=curb,[cx,cy]=s.world(px,py);
        parking={x:cx,y:cy,a:Math.atan2(u*dx-v*dy,-v*dx-u*dy)};
      }
      entries.set(id,{title,xy,scale,parking});
      // Direct the map to a reachable forecourt. Never edit the raw map export.
      if(poi===null)continue;
      const p=D.p.find(p=>p[4]===poi);
      if(p){p[0]=title;p[2]=xy[0];p[3]=xy[1]}
      else if(id==='kiosk'||id==='reise')D.p.push([title,'shop',...xy,poi]);
    }
  }
  // Shell am Westring. Ursprung an der gemeinsamen Ecke von Shop und Dach.
  const shellRoof='DEHE06200000jtwS',shellShop='DEHE06200000jtwW',shellWash='DEHE06200000jtwV';
  const shellIds=new Set([shellRoof,shellShop,shellWash]);
  const theta=Math.atan2(4.48,5.31),cs=Math.cos(theta),sn=Math.sin(theta);
  const localShell=(x,y)=>[(x+264.49)*cs+(y-33.86)*sn,(y-33.86)*cs-(x+264.49)*sn];
  const shellPoint=(x,y)=>[-264.49+x*cs-y*sn,33.86+x*sn+y*cs];
  const door=shellPoint(3.35,1.65),[px,py]=shellPoint(-3.48,9.3);
  entries.set('shell',{title:'Shell Select · Westring',xy:door,scale:17,parking:{x:px,y:py,a:theta,model:'vw'}});
  for(const p of D.p)if(p[4]===315669161||p[4]===315669157){p[2]=door[0];p[3]=door[1]}
  const pumps=[[-6,5],[-1,5],[-6,13],[-1,13]];
  function drawShell(g,v){
    const red='#c61d26',gold='#ffd423',ink='#241d28',white='#fffcde';
    g.save();g.translate(-264.49,33.86);g.rotate(theta);
    function rect(x,y,w,h,color){g.fillStyle=color;g.fillRect(x,y,w,h)}
    function text(x,y,size,str,color){
      g.fillStyle=color;g.textAlign='center';g.textBaseline='middle';g.font='900 '+size+'px Arial';g.fillText(str,x,y)
    }
    function fan(x,y,r){
      g.save();g.translate(x,y);g.scale(r,r);
      g.beginPath();g.arc(0,0,.91,Math.PI,2*Math.PI);
      g.lineTo(.55,.65);g.lineTo(-.55,.65);g.closePath();g.fillStyle=gold;g.fill();
      g.lineWidth=.11;g.strokeStyle=red;g.stroke();
      for(let j=-2;j<=2;j++){
        g.beginPath();g.moveTo(j*.09,.5);g.lineTo(j*.34,-.76+Math.abs(j)*.16);g.stroke()
      }
      g.restore()
    }
    // Zufahrt und Markierungen zwischen den Inseln.
    rect(-8,.1,15,17.9,'#817f80');
    for(let i=0;i<6;i++)rect(.64+i,1.24,.58,.18,white);
    for(const y of [3,7,11,15])for(const x of [1.25,4]){
      rect(x,y,1.25,1.25,'#d9cdb6');rect(x+.15,y+.15,.95,.95,'#857e79')
    }
    // Flachdach, Fensterfront und Automatiktür.
    function building(x,y,w,h,name){
      rect(x-.2,y-h-1.6,w+.4,h+1.75,ink);
      rect(x,y-h-1.42,w,h,'#b9b6b1');
      for(let i=1;i<w;i+=1.2)rect(x+i,y-h-1.4,.05,h,'#8a888b');
      rect(x,y-1.52,w,.49,gold);rect(x,y-1.03,w,.13,red);
      rect(x,y-.88,w,.83,'#34414a');
      for(let i=.15;i<w-.5;i+=1.28)rect(x+i,y-.85,1.1,.64,'#94bfca');
      text(x+w/2,y-h/2-1.4,.84,name,ink)
    }
    building(-6.9,-8.4,10,5,'CAR WASH');
    building(-6.8,0,14,8.35,'Shell Select');
    rect(2.24,-1.7,2.22,1.8,white);rect(2.34,-1.54,2.02,1.55,'#325065');
    rect(3.3,-1.54,.1,1.55,white);rect(2.35,.1,2,.56,red);
    text(3.35,.39,.33,'SHOP',white);
    // Offene Dachansicht für die spielbare Fahrspur.
    rect(-7.52,.1,8.17,18.3,'#211d304d');
    for(const [x,y] of pumps){
      rect(x-.72,y-1.57,1.45,3.14,ink);rect(x-.61,y-1.42,1.22,2.84,'#cdccca');
      rect(x-.47,y-1.15,.94,2.3,white);rect(x-.44,y-.9,.88,1.8,gold);
      rect(x-.37,y-.56,.74,1.12,ink);rect(x-.28,y-.44,.55,.44,'#abddcf');
      rect(x-.26,y+.2,.19,.28,'#46bc67');rect(x+.07,y+.2,.19,.28,red);
      rect(x-.18,y-1.49,.36,.33,red)
    }
    for(const x of [-7.32,.08]){
      rect(x,.1,.36,18.1,gold);rect(x+.3,.1,.1,18.1,red);
      for(let i=1;i<18;i+=2)rect(x+.05,i,.19,.64,white)
    }
    rect(-7.48,16.56,8.12,1.85,ink);
    rect(-7.32,16.66,7.8,1.33,gold);rect(-7.32,17.99,7.8,.29,red);
    text(-3.1,17.36,1.14,'Shell',red);fan(-5.86,17.38,.68);
    rect(4.15,12.25,2.88,5.72,ink);rect(4.27,12.35,2.63,5.5,white);
    fan(5.58,13.43,1.05);
    for(const [j,label] of ['E10  1.89⁹','E5   1.95⁹','D    2.08⁹'].entries()){
      rect(4.41,14.57+j*.66,2.35,.59,'#371d24');text(5.58,14.88+j*.66,.4,label,'#ffb294')
    }
    rect(4.38,16.7,2.41,.94,red);text(5.58,17.16,.5,'V-Power',white);
    g.restore();
    const keep=([x,y])=>{const [u,w]=localShell(x,y);return u< -8||u>7.2||w< -13.6||w>18.5};
    return {...v,h:[...v.h].filter(b=>!shellIds.has(b[9])),t:[...v.t].filter(keep),d:[...v.d].filter(keep),p:[...v.p].filter(keep)}
  }


  entries.set('brater',{title:'Am Brater · Mustang & Taxi',xy:[215.96,640.2],scale:18,parking:{x:222.16,y:641.35,a:2.775}});
  // Directly outside the door, left of the old fountain.
  entries.set('raben',{title:'Zum Raben',xy:[234.78,721.96],scale:19});
  D.p.push(['Parkplatz Am Brater','other',215.96,640.2,'brater']);
  const pub=D.p.find(p=>p[4]===381892550);
  if(pub){pub[2]=234.97;pub[3]=724.12}
  $('poiCount').textContent=D.p.length;
  function covers(s,x,y){
    return x>=s.box[0]&&x<=s.box[2]&&y>=s.box[1]&&y<=s.box[3];
  }
  function blocked(x,y){
    if(x> -287&&x< -251&&y>24&&y<55){
      const [u,w]=localShell(x,y);
      if(pumps.some(([a,b])=>Math.abs(u-a)<.72&&Math.abs(w-b)<1.57)||
         Math.abs(u-5.58)<1.44&&Math.abs(w-17.5)<.51)return true
    }
    for(const s of sites){
      if(!covers(s,x,y))continue;
      const [X,Y]=s.local(x,y);
      for(const [cx,cy,w,h] of s.items){
        if(h?Math.abs(X-cx)<w&&Math.abs(Y-cy)<h:(X-cx)**2+(Y-cy)**2<w*w)return true;
      }
    }
    return false;
  }
  function passage(id,x,y){
    if(marketSquare.tunnel(x,y))return true;
    if(id===shellRoof)return true;
    if(id!=='DEHE06200000jqRD'&&id!=='DEHE06200001UmK8')return false;
    const [X,Y]=owners.get(id).local(x,y);
    return id==='DEHE06200000jqRD'?X>1.08&&X<3.63:Math.abs(X+8.76+.285*(Y+24.55))<2.1;
  }
  function sprite(s){
    if(!s.image){
      const canvas=document.createElement('canvas');
      canvas.width=(s.rect[2]-s.L)*s.res;canvas.height=(s.rect[3]-s.T)*s.res;
      Viertel.render(canvas,s.index,{play:s});
      s.image=canvas;
    }
    return s.image;
  }
  function paint(ctx,v,left,top,right,bottom){
    marketSquare.paint(ctx,left,top,right,bottom,false);
    if(left< -249&&right> -286&&top<56&&bottom>12)v=drawShell(ctx,v);
    const hits=sites.filter(({box:b})=>b[0]<right&&b[1]<bottom&&b[2]>left&&b[3]>top);
    if(!hits.length)return v;
    for(const s of hits){
      const image=sprite(s);
      ctx.save();ctx.transform(...s.matrix);
      ctx.imageSmoothingEnabled=true;ctx.imageSmoothingQuality='high';
      ctx.drawImage(image,s.L,s.T,image.width/s.res,image.height/s.res);
      ctx.restore();
    }
    const keep=([x,y])=>!hits.some(s=>covers(s,x,y)&&inside(...s.local(x,y),s.perimeter));
    return {...v,h:[...v.h].filter(b=>!hits.includes(owners.get(b[9]))),
      d:[...v.d].filter(keep),t:[...v.t].filter(keep),p:[...v.p].filter(keep)};
  }
  function visit(id){
    const p=entries.get(id);
    if(!p||mapOpen||!city.allowed)return;
    active=true;$('start').hidden=true;target=null;$('target').hidden=true;
    zoom=framedZoom(Math.max(3,Math.min(p.scale,W/(id==='bad'?105:id==='city'||id==='kiosk'?58:34),H/(id==='bad'?91:38))));
    $('toolMenu').setAttribute('aria-expanded','false');
    if(id==='raben'){
      zoom=framedZoom(Math.min(p.scale,W/20,H/16));
      teleport(...(city.solid(...p.xy)?[234.97,724.12]:p.xy));angle=0
    }else teleport(...p.xy);
  }
  {
    const el=$('visitPlaces');
    for(const [id,p] of entries)el.add(new Option(p.title,id));
    el.onchange=()=>{const id=el.value;el.selectedIndex=0;el.blur();visit(id)};
  }
  function parkingAt(x,y){
    for(const entry of entries.values())if(entry.xy[0]===x&&entry.xy[1]===y)return entry.parking;
  }
  return {paint,blocked,passage,bays,visit,entries,parkingAt,owns:id=>owners.has(id)||shellIds.has(id)};
})();
// END ORTE
function world(ctx,v,detail=true,rect){
 const [left,top,right,bottom]=rect||[xmin,ymin,xmax,ymax];
 const outside=left<xmin||top<ymin||right>D.bounds[2]||bottom>D.bounds[3];
 ctx.save();
 if(outside){
   if(rect){ctx.fillStyle='#151a1c';ctx.fillRect(left-1,top-1,right-left+2,bottom-top+2)}
   ctx.clip(playZone);
 }
 ctx.fillStyle='#30372f';ctx.fillRect(left-1,top-1,right-left+2,bottom-top+2);
 if(bottom>D.bounds[3])southernGround(ctx);
 ctx.lineJoin='round';ctx.lineCap='round';for(let a of [...v.a].sort((a,b)=>orderA(a)-orderA(b))){surface(ctx,a[0],areaColors[a[1]]||'#4b5744');if(detail&&a[1]==='pitch'){path(ctx,a[0],true);ctx.strokeStyle='#9ca98c';ctx.lineWidth=.18;ctx.stroke()}}if(detail){ctx.save();ctx.globalAlpha=.48;let pat=ctx.createPattern(noise,'repeat');if(pat){let m=new DOMMatrix().scale(.15);pat.setTransform(m);ctx.fillStyle=pat;ctx.fillRect(left-1,top-1,right-left+2,bottom-top+2)}ctx.restore()}if(detail)groundArt(ctx,v);let roads=[...v.r].sort((a,b)=>a.w-b.w),ground=roads.filter(r=>!r[9]&&!r[7]&&!r[8]&&r[10]===0&&meta(r).indoor!=='yes'),over=roads.filter(r=>!r[9]&&!r[7]&&meta(r).indoor!=='yes'&&(r[8]||r[10]>0));roadLayer(ctx,ground,detail);for(let l of v.l)if(!l.meta?.[0]&&!(l.meta?.[2]>0))rail(ctx,l,detail);if(detail)v=placesArt.paint(ctx,v,left,top,right,bottom);if(detail&&left<258&&right>225&&top<737&&bottom>704)pubSite.draw(ctx,v,detail);else drawBlocks(ctx,v,detail);for(let level of [...new Set(over.map(r=>Math.max(1,r[10])).concat([...v.l].filter(l=>l.meta?.[0]||l.meta?.[2]>0).map(l=>Math.max(1,l.meta[2]))))].sort((a,b)=>a-b)){roadLayer(ctx,over.filter(r=>Math.max(1,r[10])===level),detail,true);for(let l of v.l)if((l.meta?.[0]||l.meta?.[2]>0)&&Math.max(1,l.meta[2])===level)rail(ctx,l,detail)}for(let t of v.t)comicTree(ctx,t,detail);if(detail)streetProps(ctx,v);ctx.restore()
}
function allWorld(){return {a:D.a,b:osmBlocks,h:HP.buildings,r:D.r,l:D.l,t:D.t,g:D.gardens,d:D.decor,e:D.extras,p:D.props}}const atlas=document.createElement('canvas');atlas.width=1250;atlas.height=1250;const ac=atlas.getContext('2d'),as=Math.min(1250/(xmax-xmin),1250/(ymax-ymin));ac.fillStyle='#151a1c';ac.fillRect(0,0,1250,1250);ac.setTransform(as,0,0,as,-xmin*as,-ymin*as);world(ac,allWorld(),false);ac.resetTransform();function framedZoom(value){return Math.max(3,Math.min(19,value*(W<H ? .90 : 1)))}
function resize(){const portrait=W<H;dpr=Math.min(devicePixelRatio||1,2);W=innerWidth;H=innerHeight;if(portrait!==(W<H))zoom=framedZoom(zoom/(portrait ? .90 : 1));game.width=Math.round(W*dpr);game.height=Math.round(H*dpr);if(mapOpen)drawMap()}addEventListener('resize',resize);resize();function sx(x){return (x-cam.x)*zoom+W/2}function sy(y){return (y-cam.y)*zoom+H/2}function distSeg(x,y,a,b){let dx=b[0]-a[0],dy=b[1]-a[1],q=Math.max(0,Math.min(1,((x-a[0])*dx+(y-a[1])*dy)/(dx*dx+dy*dy||1)));return Math.hypot(x-a[0]-dx*q,y-a[1]-dy*q)}function inside(x,y,p){let ok=false;for(let i=0,j=p.length-1;i<p.length;j=i++){let a=p[i],b=p[j];if((a[1]>y)!==(b[1]>y)&&x<(b[0]-a[0])*(y-a[1])/(b[1]-a[1])+a[0])ok=!ok}return ok}
function blocked(x,y){return city.solid(x,y)||city.occupied(x,y)}
function safePoint(x,y){if(!blocked(x,y))return{x,y};for(let d=2;d<=100;d+=2)for(let a=0;a<Math.PI*2;a+=Math.PI/8){let xx=x+Math.cos(a)*d,yy=y+Math.sin(a)*d;if(!blocked(xx,yy))return{x:xx,y:yy}}return {...pos}}
function roadDistance(r,x,y){let best=Infinity;for(let i=1;i<r[0].length;i++)best=Math.min(best,distSeg(x,y,r[0][i-1],r[0][i]));return best}
const atmosphereCache=document.createElement('canvas');function drawAtmosphere(){if(atmosphereCache.width!==game.width||atmosphereCache.height!==game.height){const W=game.width,H=game.height;atmosphereCache.width=W;atmosphereCache.height=H;let a=atmosphereCache.getContext('2d'),cool=a.createLinearGradient(0,0,W,H);cool.addColorStop(0,'#1b2b3818');cool.addColorStop(.55,'#11192308');cool.addColorStop(1,'#29170f18');a.fillStyle=cool;a.fillRect(0,0,W,H);let vignette=a.createRadialGradient(W/2,H/2,Math.min(W,H)*.24,W/2,H/2,Math.max(W,H)*.72);vignette.addColorStop(0,'#00000000');vignette.addColorStop(.72,'#05080b18');vignette.addColorStop(1,'#03050770');a.fillStyle=vignette;a.fillRect(0,0,W,H)}c.save();c.resetTransform();c.drawImage(atmosphereCache,0,0);c.restore()}
function debugColor(r){return r.kind==='street'?'#ff875f':r.kind==='driveway'?'#f4cc62':r.kind==='parking'?'#d89f55':r.kind==='pedestrian'?'#7cc7c0':r.kind==='steps'?'#bd8de0':r.kind==='trail'?'#7eaf72':'#72a8dc'}
function drawDebugRoads(v){let roads=[...v.r].filter(r=>meta(r).indoor!=='yes'),nearestRoad=null,best=Infinity;c.save();c.lineCap='round';for(let r of roads){path(c,r[0].map(p=>[sx(p[0]),sy(p[1])]));c.lineWidth=1.6;c.strokeStyle=debugColor(r);c.stroke();let d=roadDistance(r,pointerWorld.x,pointerWorld.y);if(d<best){best=d;nearestRoad=r}}if(nearestRoad&&best<18/zoom){path(c,nearestRoad[0].map(p=>[sx(p[0]),sy(p[1])]));c.lineWidth=4;c.strokeStyle='#fff1a8';c.stroke();let t=meta(nearestRoad),access=t.motor_vehicle||t.motorcar||t.vehicle||t.access||'—';$('debugPanel').textContent=`OSM WAY ${nearestRoad[15]||'ohne ID'} · ${debugFps} FPS\n${nearestRoad[1]}${nearestRoad[2]?' · '+nearestRoad[2]:''} · Klasse ${nearestRoad.kind}\nSpielbreite ${nearestRoad.w.toFixed(2)} m · reale/OSM-Breite ${nearestRoad.realW.toFixed(2)} m${nearestRoad[4]?' ('+nearestRoad[4]+')':''} · Belag ${nearestRoad[3]||'unbekannt'}\nService ${t.service||'—'} · Access ${access} · Layer ${nearestRoad[10]}\nBridge ${nearestRoad[8]||'—'} · Tunnel ${nearestRoad[7]||'—'} · Area ${nearestRoad[6]?'ja':'nein'}`}else $('debugPanel').textContent=`Geodaten · ${debugFps} FPS\nMaus über ein Gebäude oder eine farbige Mittellinie bewegen.`;c.restore()}
function toggleDebug(){debugRoads=!debugRoads;$('debugPanel').hidden=!debugRoads;$('debugBtn').classList.toggle('active',debugRoads)}
// BEGIN SPIEL
function nearest(){let v=visible(pos.x-65,pos.y-65,pos.x+65,pos.y+65),best=Infinity,n='Freie Erkundung';for(let r of v.r)if(r[2])for(let i=1;i<r[0].length;i++){let d=distSeg(pos.x,pos.y,r[0][i-1],r[0][i]);if(d<best){best=d;n=r[2]}}nearStreet=best<55?n:'Freie Erkundung';let p=D.p.map(p=>[p,Math.hypot(p[2]-pos.x,p[3]-pos.y)]).sort((a,b)=>a[1]-b[1])[0];nearPOI=p&&p[1]<85?p[0][0]+' · '+Math.round(p[1])+' m':'Schwalbach und Umgebung';$('street').textContent=nearStreet;$('nearby').textContent=nearPOI+(car?' · Auto '+Math.round(Math.hypot(car.x-pos.x,car.y-pos.y))+' m':'')}
function labels(v){let names=new Map();for(let r of v.r){if(!r[2]||r[7])continue;for(let i=1;i<r[0].length;i++){let a=r[0][i-1],b=r[0][i],len=Math.hypot(b[0]-a[0],b[1]-a[1])*zoom,x=sx((a[0]+b[0])/2),y=sy((a[1]+b[1])/2);if(x<30||x>W-30||y<45||y>H-25||len<18)continue;let score=Math.min(len,300)+r.w*2;if(!names.has(r[2])||names.get(r[2]).score<score)names.set(r[2],{x,y,a:Math.atan2(b[1]-a[1],b[0]-a[0]),score})}}let used=[];c.font='600 12px system-ui';c.textAlign='center';c.textBaseline='middle';for(let [n,k] of [...names].sort((a,b)=>b[1].score-a[1].score)){let w=c.measureText(n).width+8;if(used.some(q=>Math.abs(k.x-q.x)<(q.w+w)/2&&Math.abs(k.y-q.y)<19))continue;used.push({...k,w});let a=k.a;if(a>Math.PI/2||a< -Math.PI/2)a+=Math.PI;c.save();c.translate(k.x,k.y);c.rotate(a);c.strokeStyle='#1f2925';c.lineWidth=3;c.strokeText(n,0,0);c.fillStyle='#f1eddb';c.fillText(n,0,0);c.restore()}}
function marker(ctx,x,y,p,r=10,withName=true){let [_,color,symbol]=cat[p[1]]||cat.other;ctx.beginPath();ctx.arc(x,y,r,0,Math.PI*2);ctx.fillStyle=color;ctx.fill();ctx.strokeStyle='#fff9e8';ctx.lineWidth=1.5;ctx.stroke();ctx.font='800 '+(r+1)+'px system-ui';ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillStyle='#fff';ctx.fillText(symbol,x,y+.5);if(withName){ctx.font='700 11px system-ui';let w=ctx.measureText(p[0]).width+10;ctx.fillStyle='#25382eea';ctx.fillRect(x-w/2,y+r+4,w,17);ctx.fillStyle='#fff';ctx.fillText(p[0],x,y+r+12)}}
function spawnCar(){let best=Infinity,chosen=null;for(let r of D.r){if(!isCarRoad(r)||r[9]||r[7]||r[8]||r[10]!==0||meta(r).indoor==='yes')continue;for(let i=1;i<r[0].length;i++){let a=r[0][i-1],b=r[0][i],dx=b[0]-a[0],dy=b[1]-a[1],l=Math.hypot(dx,dy);if(l<5)continue;let t=Math.max(.15,Math.min(.85,((pos.x-a[0])*dx+(pos.y-a[1])*dy)/(l*l))),x=a[0]+dx*t-dy/l*r.w*.23,y=a[1]+dy*t+dx/l*r.w*.23,d=Math.hypot(x-pos.x,y-pos.y);if(d<best&&!blocked(x,y)){best=d;chosen={x,y,a:Math.atan2(dx,-dy)}}}}car=chosen||{x:pos.x+3,y:pos.y,a:0}}
let mission=null,cash=50,comicUntil=0;
function say(title,msg){let el=$('comic');el.replaceChildren();let b=document.createElement('b');b.textContent=title+' — ';el.append(b,document.createTextNode(msg));el.hidden=false;comicUntil=performance.now()+8000}
function formAction(){if(!active||mapOpen)return;if(!mission){let point=null,best=Infinity;let v=visible(pos.x-135,pos.y-135,pos.x+135,pos.y+135);for(let r of v.r){if(r[7]||r[9]||r[10]!==0||r[6])continue;for(let i=1;i<r[0].length;i++){let a=r[0][i-1],b=r[0][i],len=Math.hypot(b[0]-a[0],b[1]-a[1]);for(let t=.15;t<.9;t+=Math.min(.5,8/(len||1))){let x=a[0]+(b[0]-a[0])*t,y=a[1]+(b[1]-a[1])*t,d=Math.hypot(x-pos.x,y-pos.y);if(d>60&&d<125&&Math.abs(d-90)<best&&!blocked(x,y)){best=Math.abs(d-90);point={x,y}}}}}if(!point){say('AMT FÜR ALLES','Hier ist leider kein Platz für einen weiteren Vorgang. Geh ein paar Meter weiter.');return}mission=point;$('missionHUD').textContent='FORMULAR 27B · '+cash+' €';say('AMT FÜR ALLES (FIKTIV)','Bring Formular 27B zum gelben Punkt. Es bestätigt, dass du das Formular beantragen darfst. Belohnung: 25 € in Spielgeld.');return}if(Math.hypot(pos.x-mission.x,pos.y-mission.y)<6){cash+=25;mission=null;$('missionHUD').textContent='FREIES SPIEL · '+cash+' €';say('AMT FÜR ALLES (FIKTIV)','Ausgezeichnet. Das Formular ist eingegangen. Für die Bearbeitung fehlt nur noch das Formular über den Eingang. +25 €');}else say('FORMULAR 27B','Noch '+Math.round(Math.hypot(pos.x-mission.x,pos.y-mission.y))+' m Luftlinie. Am gelben Punkt E drücken.')}
function drawMission(){if(comicUntil&&performance.now()>comicUntil){$('comic').hidden=true;comicUntil=0}if(!mission)return;let x=sx(mission.x),y=sy(mission.y),d=Math.hypot(mission.x-pos.x,mission.y-pos.y);x=Math.max(26,Math.min(W-26,x));y=Math.max(100,Math.min(H-100,y));c.save();c.translate(x,y);c.rotate(Math.PI/4);c.fillStyle='#edbd57';c.strokeStyle='#30231d';c.lineWidth=3;c.fillRect(-9,-9,18,18);c.strokeRect(-9,-9,18,18);c.restore();c.fillStyle='#251e1a';c.font='900 11px system-ui';c.textAlign='center';c.fillText('!',x,y+4)}


// Compact game silhouettes, in metres. Limits are tuned for this map, not specifications.
const fleet=(()=>{
  const cars={
    vw:['VW Golf GTI',141,8.2,'hatch','#319dcc'],
    audi:['Audi RS 6',184,9.3,'estate','#8797af'],
    ferrari:['Ferrari 488',219,11.4,'berlinetta','#e53b31'],
    lambo:['Lamborghini Huracán',226,11.8,'wedge','#a6cb38'],
    benz:['Mercedes C-Klasse',161,8.3,'sedan','#cdc6b4'],
    bmw:['BMW M3',192,10,'coupe','#4162c6'],
    kia:['Kia Sportage',132,7.3,'suv','#388b78'],
    opel:['Opel Corsa',119,6.9,'compact','#cbac50'],
    mustang:['Ford Mustang GT',198,10.3,'fastback','#ff711d'],
    taxi:['Mercedes Taxi',148,7.9,'sedan','#edd9a6'],
    police:['Streifenwagen',177,10,'estate','#ece7d7']
  };
  const draws=['vw','kia','opel','benz','audi','vw','bmw','opel','kia','benz','audi','bmw','ferrari','lambo'];
  function pick(id,taxi=false){return taxi?'taxi':draws[Math.floor(seeded(id+216)*draws.length)]}
  const cache=new Map();
  function sprite(model,paint){
    const type=cars[model][3],key=model+paint;
    if(cache.has(key))return cache.get(key);
    const cv=document.createElement('canvas');cv.width=90;cv.height=158;
    const g=cv.getContext('2d');g.translate(45,79);g.scale(32,32);g.lineJoin='round';
    const black='#12131e',glass='#182431',chrome='#e1ddd2',white='#ffefc0';
    function box(x,y,w,h,t){g.fillStyle=t;g.fillRect(x,y,w,h)}
    function shape(points,f,k=black,t=.05){
      g.beginPath();for(const p of points)g.lineTo(...p);g.closePath();g.fillStyle=f;g.fill();
      if(k){g.lineWidth=t;g.strokeStyle=k;g.stroke()}
    }
    const fast=['berlinetta','wedge','fastback'].includes(type),short=['hatch','compact'].includes(type);
    const nose=type==='wedge'?.53:type==='berlinetta'?.61:.71;
    const hood=type==='fastback'?-.81:short?-1.42:fast?-1.31:-1.18;
    const rear=short||type==='estate'||type==='suv'?1.73:fast?1.32:1.55;
    const roof=fast?.51:.63;
    g.scale(type==='compact'?.93:fast?1.04:1,short?.92:1.015);
    for(const i of [-1,1])for(const j of [-1,1])box(i*.843-.118,j*1.275-.331,.236,.662,black);
    shape([[-nose,-2.015],[nose,-2.015],[.862,-1.7],[.898,-1.27],[.83,-.4],[.88,1.58],[.765,1.98],[-.765,1.98],[-.88,1.58],[-.83,-.4],[-.898,-1.27],[-.862,-1.7]],paint,black,.091);
    const gloss=g.createLinearGradient(-.81,0,.81,.08);
    [[0,'#1f0e2055'],[.12,'#fff6d653'],[.36,'#ffffff0d'],[.78,'#240c2015'],[1,'#100d2854']].forEach(([p,t])=>gloss.addColorStop(p,t));
    box(-.8,-1.76,1.6,3.54,gloss);
    for(const i of [-1,1]){
      g.save();g.scale(i,1);
      shape([[.29,-1.932],[nose,-1.93],[.8,-1.66],[.48,fast?-1.775:-1.84]],white,black,.025);
      shape([[.58,-1.66],[.46,-1.68],[.57,hood],[.638,hood]],'#fff9cd4d',null);
      shape([[.795,hood+.11],[.804,rear-.132],[roof,.72],[roof,hood+.64]],glass,black,.029);
      shape([[.798,hood+.43],[1.04,hood+.56],[1.015,hood+.694],[.8,hood+.58]],paint,black,.043);
      if(!fast)box(.649,.19,.184,.076,black);
      if(type==='suv'||type==='estate')box(.563,-.51,.062,1.64,chrome);
      if(type==='wedge'||type==='berlinetta')shape([[.69,.55],[.869,.38],[.836,1.18],[.69,1.3]],black,null);
      if(type==='fastback')for(let j=0;j<3;j++)box(.344+j*.142,1.736,.082,.195,'#c22f32');
      else box(.347,1.771,.413,.138,'#a72236');
      g.restore();
    }
    shape([[-.711,hood],[0,hood-.083],[.711,hood],[roof-.041,hood+.622],[-roof+.041,hood+.622]],glass);
    shape([[-.65,hood+.048],[0,hood-.013],[.639,hood+.048],[-.38,hood+.23],[-.568,hood+.47]],'#6290a3',null);
    const back=rear-(fast?.644:.442);
    shape([[-roof+.043,back],[roof-.043,back],[.701,rear],[-.701,rear]],glass);
    box(-.51,back+.073,1.02,.079,'#578291');
    if(fast&&model!=='mustang')for(let i=0;i<4;i++)box(-.497,back+.24+i*.1,.994,.045,'#879598');
    if(model==='mustang')for(const x of [-.22,.04]){
      box(x,-1.96,.18,1.04,black);box(x,-.145,.18,.79,black);box(x,1.35,.18,.571,black)
    }
    if(model==='bmw'||model==='audi')box(-.466,hood+.68,.932,.59,model==='bmw'?'#262533':'#374652');
    if(model==='vw')box(-.434,-1.935,.868,.066,'#e34442');
    if(model==='opel')box(-.563,-.721,1.126,1.857,'#1e2133');
    if(model==='ferrari'||model==='lambo')box(-.798,1.64,1.596,.102,black);
    box(-.184,1.824,.368,.087,chrome);
    if(model==='taxi'||model==='police'){
      for(const i of [-1,1]){
        box(i*.805-.059,-1.41,.118,2.966,model==='taxi'?black:'#2364a6');
        if(model==='taxi')for(let k=0;k<11;k++)box(i*.804-.05,k*.218-1.159,.10,.118,chrome)
      }
      box(-.612,-.32,1.224,.569,black);box(-.57,-.27,1.14,.47,model==='taxi'?'#ffcd30':'#1c5db4');
      g.fillStyle=model==='taxi'?black:'white';g.font='900 0.375px Arial';g.textAlign='center';g.textBaseline='middle';
      g.fillText(model==='taxi'?'TAXI':'POLIZEI',0,-.013,1.026);
      if(model==='police'){box(-.664,.375,1.328,.207,'#175bc1');box(-.78,-1.755,1.56,.228,'#14529a')}
    }
    cache.set(key,cv);return cv
  }
  function draw(o,time=0,alarm=false){
    const x=sx(o.x),y=sy(o.y);
    if(x<-66||x>W+66||y<-66||y>H+66)return;
    const key=o.model||'vw',img=sprite(key,o.color||cars[key][4]);
    c.save();c.translate(x,y);c.scale(zoom,zoom);
    c.save();c.translate(.18,.217);c.rotate(o.a);c.fillStyle='#08091670';c.beginPath();c.roundRect(-.949,-1.91,1.93,4.037,.361);c.fill();c.restore();
    c.rotate(o.a);c.drawImage(img,-45/32,-79/32,90/32,158/32);
    if(o.wreck){
      c.fillStyle='#1b181ef2';c.beginPath();c.roundRect(-.93,-1.98,1.86,3.96,.32);c.fill();
      c.strokeStyle='#625751';c.lineWidth=.095;c.stroke();
      for(const y of [-1.4,-.54,.38,1.22]){
        c.fillStyle='#090a10';c.fillRect(-.73,y,1.46,.63);
        c.beginPath();c.moveTo(-.71,y);c.lineTo(.18,y+.45);c.lineTo(.7,y+.1);c.stroke()
      }
      c.restore();return
    }
    if(o.hits>=3){
      c.save();c.translate(0,-1.35);c.rotate(-o.a);
      for(let i=0;i<5;i++){
        const t=(performance.now()/1150+i*.2)%1;
        c.globalAlpha=(1-t)*.83;c.fillStyle=o.hits===4?'#201a20':'#615656';
        c.beginPath();c.arc(.48*Math.sin(t*5),-t*2.75,.28+t*.62,0,Math.PI*2);c.fill()
      }
      c.restore()
    }
    if(o.braking||o.stall>.08||o===car&&carSpeed>1&&(keys.has('s')||keys.has('arrowdown'))){
      c.fillStyle='#ff544b';for(const i of [-1,1])c.fillRect(i*.56-.197,key==='opel'||key==='vw'?1.59:1.809,.394,.156)
    }
    if(o.cop&&alarm){
      const X=Math.floor(time*7)%2?.49:-.49;
      c.fillStyle='#c1fcff';c.fillRect(X-.21,.34,.42,.29);
      const flash=c.createRadialGradient(X,.42,0,X,.42,3.25);
      flash.addColorStop(0,'#72deffed');flash.addColorStop(1,'#1358ff00');c.fillStyle=flash;c.fillRect(-4,-3.01,8,7.01)
    }
    c.restore()
  }
  return {cars,draw,pick,model:o=>cars[o?.model||'vw']};
})();

// Foreshortened people with independent strides, upper garments and headwear.
// Used at street scale and in the larger pub view.
function drawCitizen(g,x,y,unit,heading,step,id,jacket,cop=false,hero=false){
  const skin=['#b66b4c','#d6996b','#ecb17b','#83482f','#e9b38d','#995b40'][id%6];
  const hair=['#47271d','#241c23','#a54927','#d29442','#4a3831','#1d1b25','#958d7f'][id%7];
  const ink='#14141e',pants=cop?'#192237':id%3?'#29354c':'#493638';
  const gait=Math.sin(step),style=hero?0:cop?1:2+id%6;
  g.save();g.translate(x,y);g.scale(unit,unit);g.lineCap='round';g.lineJoin='round';
  function oval(x,y,w,h,t,edge=0){
    g.beginPath();g.ellipse(x,y,w,h,0,0,Math.PI*2);g.fillStyle=t;g.fill();
    if(edge){g.lineWidth=edge;g.strokeStyle=ink;g.stroke()}
  }
  function line(x,y,X,Y,w,t){g.strokeStyle=t;g.lineWidth=w;g.beginPath();g.moveTo(x,y);g.lineTo(X,Y);g.stroke()}
  oval(.114,.193,.396,.32,'#06091569');
  g.rotate(heading);
  const coat=style===4||style===7;
  for(const s of [-1,1]){
    const f=s*gait*.225;
    line(.102*s,.035,.126*s,.146+f,.164,ink);
    line(.102*s,.04,.12*s,.13+f,.126,pants);
    oval(s*.129,.123+f,.079,.119,ink);
    line(.105*s,.054+f,.153*s,.054+f,.029,hero?'#fff5ce':'#a2a3a0');
  }
  if(coat)oval(0,.147,.268,.203,jacket,.057);
  g.rotate(gait*.069);
  for(const s of [-1,1]){
    const f=-s*gait*.17;
    line(s*.201,-.066,s*.302,f+.049,.178,ink);
    line(s*.201,-.066,s*.297,f+.044,.13,jacket);
    oval(s*.305,.039+f,.058,.068,skin,.028);
    line(s*.195,-.121,s*.269,f-.058,.033,'#fff7dd71')
  }
  oval(0,-.038,.269,.229,jacket,.044);
  if(style===3||style===6)line(-.207,.065,.207,.079,.098,style===3?'#f0aa43':'#e3ddd1');
  if(hero||cop){
    line(-.216,.025,.216,.025,.064,cop?'#d8ecae':'#412425');
    line(-.158,.085,-.156,-.113,.065,ink);line(.158,.085,.156,-.113,.065,ink)
  }
  if(style===2||hero){line(-.161,-.041,.131,.164,.054,'#2b2026');oval(.065,.127,.158,.104,hero?'#9e462c':'#4a4952',.034);line(-.013,.09,.154,.09,.026,'#e1b06c')}
  if(style===5)oval(0,-.133,.239,.23,hair,.036);
  oval(0,-.189,.181,.194,skin,.032);oval(0,-.381,.042,.034,skin);
  for(const i of [-1,1])oval(i*.174,-.212,.031,.048,skin);
  oval(0,-.139,.189,.151,hair,.024);
  if(cop||style===4||hero){
    const cap=cop?'#21417a':hero?'#222b35':'#87334a';
    oval(0,-.213,.19,.175,cap,.036);oval(0,-.349,.155,.069,cap,.022);
    line(-.095,-.195,.089,-.195,.041,cop?'#adcee9':hero?'#ffc261':'#ef9c80')
  }else{
    oval(-.077,-.218,.091,.069,hair);
    line(-.111,-.199,-.07,-.129,.026,'#ffecb65c');
    if(style===5)oval(.103,.024,.094,.1,hair,.032);
    if(style===6){oval(.113,-.035,.112,.102,hair,.032);oval(-.093,-.055,.084,.085,hair)}
  }
  g.restore()
}


// Player and traffic share a model catalogue. Speeds are in m/s until displayed.
const reverseLimit=5.56,hud=document.querySelector('.hud');
function updateSpeedometer(){
  const [name,max]=fleet.model(car);
  const speed=(carSpeed<0?'R ':'')+Math.round(Math.abs(carSpeed)*3.6);
  if($('driveSpeed').textContent!==speed)$('driveSpeed').textContent=speed;
  const limit='MAX '+(carSpeed<0?20:max);
  if($('driveLimit').textContent!==limit)$('driveLimit').textContent=limit;
  if($('driveName').textContent!==name)$('driveName').textContent=name;
  $('speedFill').style.transform='scaleX('+Math.min(1,Math.abs(carSpeed)*3.6/(carSpeed<0?20:max))+')'
}
function setDriving(on){
  city.unhold();driving=on;carSpeed=0;hud.classList.toggle('driving',on);updateSpeedometer()
}
function toggleCar(){
  if(!active||mapOpen||city.detained||adventure.locked)return;
  if(driving){
    const sn=Math.sin(car.a),cs=Math.cos(car.a);
    let next;
    for(const [w,l] of [[1.82,0],[-1.82,0],[1.68,1.52],[-1.68,1.52],[0,-2.86],[0,2.86]]){
      const x=car.x+w*cs+l*sn,y=car.y+w*sn-l*cs;
      if(!city.walkBlocked(x,y)){next={x,y};break}
    }
    if(!next){say('AUSSTIEG','Beide Seiten sind blockiert. Fahr ein Stück weiter.');return}
    pos=next;setDriving(false);
  }else{
    const a=city.closest();
    if(!a){say('EINSTEIGEN','Geh näher an ein Auto. Am Brater findest du ein Taxi und den Mustang.');return}
    if(mission?.type==='taxi'&&a!==car){say('FAHRGAST','Nimm dein Taxi oder beende den Auftrag über I.');return}
    city.take(a);
    pos={x:car.x,y:car.y};angle=car.a;setDriving(true);
    if(car.model==='taxi'&&!mission)say('TAXIFUNK','E nimmt eine Fahrt an. Halte an der gelben Markierung, um den Gast einzusammeln.')
  }
  nearest()
}
function drawCar(){
  if(car&&!car.wreck)fleet.draw(car);
  if(!active||driving)return;
  const a=city.closest();
  if(!a)return;
  const x=sx(a.x),y=sy(a.y)-zoom*2.35-8;
  c.save();c.font='700 11px system-ui';c.textAlign='center';c.textBaseline='middle';
  const label='F · '+fleet.model(a)[0],w=c.measureText(label).width+16;
  c.fillStyle='#10151deb';c.fillRect(x-w/2,y-9,w,18);c.fillStyle=a===car?'#a1def2':'#ffd691';c.fillText(label,x,y);c.restore()
}
function moveCar(dt){
  const gas=Number(keys.has('w')||keys.has('arrowup'))-Number(keys.has('s')||keys.has('arrowdown'));
  const steer=Number(keys.has('d')||keys.has('arrowright'))-Number(keys.has('a')||keys.has('arrowleft'));
  const [,max,accel]=fleet.model(car),limit=max/3.6;
  const brake=keys.has(' ');
  if(brake)carSpeed=Math.sign(carSpeed)*Math.max(0,Math.abs(carSpeed)-18.5*dt);
  else if(gas<0)carSpeed=Math.max(-reverseLimit,carSpeed-(carSpeed>0?14:5.7)*dt);
  else if(!gas)carSpeed*=Math.pow(.18,dt);
  else carSpeed=Math.min(limit,carSpeed+(carSpeed<0?14:accel*(1-.38*carSpeed/limit))*dt);
  // Beim Anfahren kann der erste Schritt bei 120 Hz noch unter 0,05 m/s liegen.
  if((brake||!gas)&&Math.abs(carSpeed)<.05)carSpeed=0;

  // Kleinere Lenkschritte bei hohem Tempo und maximal 48 cm zwischen Kollisionsprüfungen.
  const turnRate=2.55/(1+Math.max(0,Math.abs(carSpeed)-12)*.032);
  const steps=Math.max(1,Math.ceil(Math.abs(carSpeed)*dt/.48));
  for(let i=0;i<steps&&carSpeed!==0;i++){
    car.a+=steer*turnRate*dt/steps*Math.min(1,Math.abs(carSpeed)/2.8)*Math.sign(carSpeed);
    const sin=Math.sin(car.a),cos=Math.cos(car.a);
    const x=car.x+sin*carSpeed*dt/steps,y=car.y-cos*carSpeed*dt/steps;
    let ok=true;
    for(const off of [-1.45,0,1.45])for(const side of [-.56,.56]){
      if(blocked(x+sin*off+cos*side,y-cos*off+sin*side))ok=false;
    }
    if(!ok||city.bumper(x,y,sin,cos)){carSpeed=0;break}
    city.impact(x,y,car.a,carSpeed);
    car.x=x;
    car.y=y;
  }
  pos={x:car.x,y:car.y};
  angle=car.a;
  updateSpeedometer();
}


// Traffic and pedestrians use directed links between the map's original vertices.
// Only the neighbourhood around the player is simulated. Coordinates are metres.
const city=(()=>{
  const radius=45, grace=5, actors=[], parked=[], fx=[], shots=[];
  const roads=new Map(),walks=new Map(),spots=new Map(),parking=new Map(),bins=new Map();
  const colors=['#cd6a46','#b5b39f','#496476','#ae4139','#457e69','#dac176','#92828f','#898d94'];
  const clothes=['#cf6c49','#4f9a86','#9a7090','#4088ae','#e1b34f','#904c49','#c0c3ab'];
  const dist=(a,b)=>Math.hypot(a.x-b.x,a.y-b.y);
  const key=(x,y,n=40)=>Math.floor(x/n)+','+Math.floor(y/n);
  const rnd=seeded;
  let time=0,serial=0,spawnTimer=0,playing=false,weapon=0,fireWait=0,aim=null,held=false;
  let wanted=false,away=0,contact=0,reason='',notice='',noticeUntil=0,routeTimer=0;
  let arrestDelay=0,enabled=true,people=false,traffic=false,lots=true;
  const fixedBays=[
    {bay:'orange',x:217.54,y:644.05,a:1.2011,model:'mustang',color:'#ff711d'},
    {bay:'cab',x:214.44,y:636.35,a:1.2011,model:'taxi'}
  ];
  const gear=[
    {name:'Unbewaffnet',color:'#f5cf82'},
    {name:'Pistole',color:'#ffb34e',delay:.37,speed:45,range:32,spread:[0]},
    {name:'Ebbelwoi Kanone',color:'#92e3d7',delay:.65,speed:31,range:18,spread:[-.23,-.115,0,.115,.23]},
    {name:'Marlboro Blaster',color:'#ed99e4',delay:.13,speed:38,range:25,spread:[0]}
  ];
  function put(map,o){
    const k=key(o.x,o.y);if(!map.has(k))map.set(k,[]);map.get(k).push(o);
  }
  function nearby(map,range,fn){
    const x=Math.floor(pos.x/40),y=Math.floor(pos.y/40),n=Math.ceil(range/40);
    for(let i=x-n;i<=x+n;i++)for(let j=y-n;j<=y+n;j++){
      const list=map.get(i+','+j);if(list)for(const o of list)if(dist(o,pos)<range)fn(o);
    }
  }
  // Avoid allocating sets for each separate wheel, person and arcade projectile.
  function solid(x,y,projectile=false){
    // Der niedrige Brunnen vor dem Raben blockiert nur den Weg am Boden.
    if(x<xmin+2||x>xmax-2||y<ymin+2||y>ymax-2||beyondMap(x,y)||(!projectile&&pubSite.blocked(x,y))||hallSite.blocked(x,y)||placesArt.blocked(x,y))return true;
    const k=key(x,y,12);let q=bins.get(k);
    if(!q){
      const l=Math.floor(x/12)*12,t=Math.floor(y/12)*12,v=visible(l-1,t-1,l+13,t+13);
      q={b:[...v.b,...v.h],water:[...v.a].filter(a=>a[1]==='water'||a[1]==='swimming_pool')};
      bins.set(k,q);
    }
    for(const b of q.b){
      const box=b.box;
      if(x<box[0]-.7||x>box[2]+.7||y<box[1]-.7||y>box[3]+.7)continue;
      if(placesArt.passage(b[9],x,y))continue;
      for(const rings of b.polygons||[[b[0]]]){
        if(inside(x,y,rings[0])&&!rings.slice(1).some(h=>inside(x,y,h)))return projectile?b:true;
        for(const ring of rings)for(let i=1;i<ring.length;i++)
          if(distSeg(x,y,ring[i-1],ring[i])<.6)return projectile?b:true;
      }
    }
    for(const a of q.water)if(inside(x,y,a[0]))return true;
    return false;
  }
  function contains(a,x,y,pad=0){
    const dx=x-a.x,dy=y-a.y,cs=Math.cos(a.a),sn=Math.sin(a.a);
    return Math.abs(dx*cs+dy*sn)<.91+pad&&Math.abs(dy*cs-dx*sn)<2.06+pad;
  }
  // Walking clearance is separate from driving so the player car never hits itself.
  function walkBlocked(x,y){
    if(solid(x,y)||occupied(x,y,.34)||contains(car,x,y,.34))return true;
    return actors.some(a=>!a.walk&&!a.gone&&Math.abs(a.x-x)<3&&Math.abs(a.y-y)<3&&contains(a,x,y,.34))
  }
  function overlap(p,q){
    const dx=p.x-q.x,dy=p.y-q.y;
    if(dx*dx+dy*dy>25)return false;
    const co=Math.abs(Math.cos(p.a-q.a)),si=Math.abs(Math.sin(p.a-q.a));
    for(const a of [p.a,q.a]){
      const x=dx*Math.cos(a)+dy*Math.sin(a),y=dy*Math.cos(a)-dx*Math.sin(a);
      if(Math.abs(x)>1.03+co+2.12*si||Math.abs(y)>2.17+2.12*co+si)return false
    }
    return true
  }
  function occupied(x,y,pad=.15){
    for(const p of parked)if(Math.abs(p.x-x)<3&&Math.abs(p.y-y)<3&&contains(p,x,y,pad))return true;
    return false;
  }
  // Forward-only contact lets the player reverse away immediately.
  function bumper(x,y,sin,cos){
    const side=Math.sign(carSpeed),fx=x+side*sin*1.72,fy=y-side*cos*1.72;
    for(const a of actors){
      if(a.walk||a.gone||Math.abs(a.x-fx)>3||Math.abs(a.y-fy)>3)continue;
      if(((a.x-car.x)*sin-(a.y-car.y)*cos)*side<=0)continue;
      if(contains(a,fx+cos*.6,fy+sin*.6)||contains(a,fx-cos*.6,fy-sin*.6)){
        if(Math.abs(carSpeed)>4){
          mark(fx,fy,'#ffb74c');
          if(a.cop)offence('Streife gerammt');
        }
        return true;
      }
    }
    return false;
  }
  function node(net,p){
    const k=p.join(',');
    if(!net.has(k))net.set(k,{x:p[0],y:p[1],out:[],links:[]});
    return net.get(k);
  }
  function link(a,b,offset,allow){
    const dx=b.x-a.x,dy=b.y-a.y,len=Math.hypot(dx,dy),ox=-dy*offset/len,oy=dx*offset/len;
    const e={a,b,len,offset,ox,oy,heading:Math.atan2(dx,-dy)};
    a.links.push(e);if(allow)a.out.push(e);
    return e;
  }
  function point(e,t){
    return {x:e.a.x+(e.b.x-e.a.x)*t+e.ox,y:e.a.y+(e.b.y-e.a.y)*t+e.oy};
  }
  function addLinks(net,r,p,q,road,seed){
    const a=node(net,p),b=node(net,q),walk=net===walks;
    const off=walk?(road?r.w/2+.63:.12):(r.w>5?Math.min(1.7,r.w*.207):.91);
    const dir=walk?'':(meta(r).oneway||r[12]);
    const e=link(a,b,off,dir!=='-1'),f=link(b,a,off,!['yes','1','true'].includes(dir));
    e.back=f;f.back=e;e.street=f.street=r[2];
    e.limit=f.limit=(parseFloat(meta(r).maxspeed)||(r[1]==='living_street'?10:30))/3.6;
    if(e.len<3)return;
    const count=Math.ceil(e.len/(walk?8:14));
    for(let j=0;j<count;j++){
      const id=seed+j*19,edge=dir==='-1'?f:!a.out.includes(e)?f:!b.out.includes(f)||rnd(id)>.5?e:f;
      const t=(j+.2+.6*rnd(id+10))/count;
      put(spots,{...point(edge,t),edge,t,walk,id});
      if(!walk&&r.w>=5.6&&['residential','unclassified'].includes(r[1])&&rnd(id+121)<.63&&Math.min(t,1-t)*edge.len>6){
        const {x,y}=point(edge,t),k=(r.w/2+.66)/off-1;
        put(parking,{x:x+edge.ox*k,y:y+edge.oy*k,a:edge.heading,id});
      }
    }
  }
  for(const [index,r] of D.r.entries()){
    if(r[6]||r[7]||r[8]||r[9]||r[10]!==0||meta(r).indoor==='yes')continue;
    const road=isCarRoad(r)&&r.w>=3.7&&r.kind==='street';
    const walk=!['no','private','permit'].includes(meta(r).foot||meta(r).access)&&
      (['footway','path','pedestrian','steps','platform'].includes(r[1])||
      (road&&!['trunk','trunk_link','secondary_link'].includes(r[1])&&meta(r).sidewalk!=='no'));
    for(let j=1;j<r[0].length;j++){
      const p=r[0][j-1],q=r[0][j],seed=index*1009+j*37;
      if(Math.hypot(q[0]-p[0],q[1]-p[1])<.03)continue;
      if(road)addLinks(roads,r,p,q,true,seed);
      if(walk)addLinks(walks,r,p,q,road,seed+7);
    }
  }
  // Use one traffic layer for all cars, including the landmark forecourts.
  for(const p of [pubSite.parked,...placesArt.bays])put(parking,{...p,lot:true,id:p.x*83+p.y});
  // Prefer existing car parks, aligned with the drawn bays.
  for(const e of D.extras)if(e[1]==='parking'){
    const [l,t,r,b]=e.box,cx=(l+r)/2,cy=(t+b)/2;
    const [p,q]=e[0],a=Math.atan2(q[1]-p[1],q[0]-p[0]),sn=Math.sin(a),cs=Math.cos(a);
    const size=Math.min(100,Math.hypot(r-l,b-t));
    for(let v=-size+2.3;v<size;v+=11)for(let u=-size+1.3;u<size;u+=2.6){
      const x=cx+cs*u-sn*v,y=cy+sn*u+cs*v,id=x*83+y;
      if(rnd(id)>.62||!inside(x,y,e[0]))continue;
      if([[-1,-2],[1,2],[-1,2],[1,-2]].every(([i,j])=>inside(x+i*cs-j*sn,y+i*sn+j*cs,e[0])))
        put(parking,{x,y,a:a+(rnd(id+1)>.5?Math.PI:0),id,lot:true});
    }
  }
  function fits(x,y,a){
    const cs=Math.cos(a),sn=Math.sin(a);
    for(const i of [-.8,.8])for(const j of [-1.8,1.8])
      if(solid(x+i*cs-j*sn,y+i*sn+j*cs))return false;
    return true;
  }
  function repopulate(start){
    const range=Math.min(520,Math.max(150,Math.hypot(W,H)/zoom*.55+51));
    const visibleNow=o=>Math.abs(o.x-pos.x)<W/zoom*.5+5&&Math.abs(o.y-pos.y)<H/zoom*.5+5;
    for(const list of [actors,parked])for(let i=list.length-1;i>=0;i--){
      const a=list[i];
      if(a.gone||!a.wreck&&dist(a,pos)>range+58&&!(a.cop&&wanted))list.splice(i,1);
    }
    // Dedicated bays follow the long edge of the large lot on Am Brater.
    if(lots)for(const p of fixedBays){
      if(dist(p,pos)>range||overlap(p,car)||contains(p,pos.x,pos.y,.45)||
         parked.some(o=>o.bay===p.bay||overlap(o,p))||actors.some(o=>!o.walk&&!o.gone&&dist(o,p)<4))continue;
      parked.push({...p,lot:true})
    }
    const bays=[];
    if(lots)nearby(parking,range,p=>{if((start||!visibleNow(p))&&!fixedBays.some(f=>dist(f,p)<4.74))bays.push(p)});
    bays.sort((a,b)=>dist(a,pos)-dist(b,pos));
    for(const p of bays){
      if(parked.length>=68&&parked.filter(a=>!a.wreck).length>=68)break;
      if(dist(p,pos)<5||dist(p,car)<6||parked.some(q=>overlap(q,p))||
        actors.some(q=>dist(q,p)<4)||!fits(p.x,p.y,p.a))continue;
      if(!p.lot){
        const at=visible(p.x-5,p.y-5,p.x+5,p.y+5);
        if([...at.r].some(r=>foot.has(r[1])&&roadDistance(r,p.x,p.y)<1.9))continue;
      }
      const model=fleet.pick(p.id,rnd(p.id+345)<.063);
      const color=['taxi','ferrari','lambo'].includes(model)?undefined:colors[Math.floor(rnd(p.id+23)*colors.length)];
      parked.push({...p,model,color});
    }
    const pool=[];
    nearby(spots,range,s=>{if(start||!visibleNow(s))pool.push(s)});
    pool.sort((a,b)=>dist(a,pos)-dist(b,pos));
    function seed(kind,amount,gap){
      let count=actors.filter(a=>a.kind===kind).length;
      const walk=kind==='ped',cop=kind==='police';
      for(const s of pool){
        if(count>=amount)break;
        if(s.walk!==walk||dist(s,pos)<(walk?4:cop?16:9)||dist(s,car)<(walk?3:8))continue;
        if(!walk){
          if(s.edge.blockedUntil>time)continue;
          // Don't add new traffic at a junction with a queue or in a blocked lane.
          const ahead=point(s.edge,Math.min(1,s.t+5/s.edge.len));
          if(occupied(ahead.x,ahead.y,.83)||solid(ahead.x,ahead.y)||
             actors.some(o=>!o.walk&&!o.gone&&o.stall>1.2&&dist(o,s)<34))continue
        }
        if(actors.some(a=>dist(a,s)<(a.kind===kind?gap:walk||a.walk?2.8:10)))continue;
        if(solid(s.x,s.y)||occupied(s.x,s.y,.5)||!walk&&!fits(s.x,s.y,s.edge.heading))continue;
        const id=++serial,model=cop?'police':walk?null:fleet.pick(id,count===2||id%18===0);
        actors.push({x:s.x,y:s.y,id,kind,walk,cop,model,speed:0,a:s.edge.heading,edge:s.edge,join:false,
          color:walk?clothes[id%clothes.length]:['police','taxi','lambo','ferrari'].includes(model)?undefined:colors[id%colors.length],
          pace:walk?1.05+rnd(id)*.6:5.7+rnd(id)*3.25,step:rnd(id)*5,travel:0,stall:0});
        count++;
      }
    }
    // Keep the pursuit continuous. No new patrol may spawn on an escape route.
    if(traffic&&!wanted)seed('police',2,75);
    if(traffic)seed('car',21,24);if(people)seed('ped',52,8);
  }
  // Choose destinations on the same connected directed road network as the pickup.
  // Stop on a straight segment, away from the intersection, near an open kerb.
  let dispatchNumber=0;
  function routeStop(minimum,maximum){
    let start=null,best=Infinity;
    for(const n of roads.values()){
      if(!n.out.length)continue;
      const d=dist(n,pos);
      if(d<best){best=d;start=n}
    }
    if(!start)return;
    const queue=[start],seen=new Map([[start,0]]),options=[];
    for(let i=0;i<queue.length&&i<1200;i++){
      const n=queue[i];
      for(const e of n.out){
        const len=seen.get(n)+e.len;
        if(len<=maximum*1.6&&!seen.has(e.b)){seen.set(e.b,len);queue.push(e.b)}
        if(!e.street||e.len<12||len>maximum*1.95)continue;
        const p=point(e,.5),d=dist(pos,p);
        if(d>maximum||d<minimum||solid(p.x,p.y)||!fits(p.x,p.y,e.heading))continue;
        const k=1.84/e.offset,x=p.x+e.ox*k,y=p.y+e.oy*k;
        const ok=!solid(x,y)&&!occupied(x,y);
        options.push({x:ok?x:p.x,y:ok?y:p.y,street:e.street,d:Math.round(d),a:e.heading})
      }
    }
    return options[Math.floor(rnd(++dispatchNumber*43+time)*options.length)]
  }
  // A shared distance field leads patrols back along connected roads to the player.
  let costs=new Map();
  function routes(){
    costs=new Map();
    const queue=[];
    function relax(n,cost){
      if(cost<(costs.get(n)??Infinity)&&cost<450){costs.set(n,cost);queue.push(n)}
    }
    for(const n of roads.values()){
      const d=dist(n,pos);
      if(d<100)relax(n,d*2.7);
    }
    for(let i=0;i<queue.length;i++){
      const n=queue[i];for(const e of n.links)relax(e.b,costs.get(n)+e.len);
    }
  }
  // Look beyond short OSM segments before committing to a turn. Traffic
  // costs are local to this junction and never change the street graph.
  function congestion(first,actor){
    let edge=first,length=0,cost=0;
    for(let i=0;i<6&&length<28;i++){
      if(edge.blockedUntil>time)cost+=18;
      for(const o of actors){
        if(o===actor||o.walk||o.gone||o.edge!==edge)continue;
        const distance=length+dist(o,point(edge,0));
        if(distance<30)cost+=(o.speed<1.2?10:2.4)*(1-distance/36)
      }
      length+=edge.len;
      const out=edge.b.out.filter(next=>next!==edge.back);
      if(!out.length&&length<28)cost+=9;
      if(out.length!==1)break;
      edge=out[0]
    }
    return cost
  }
  function changeLink(a,turn=false){
    const e=a.edge,n=e.b;
    let out=n.out.filter(f=>f!==e.back);
    if(turn)a.edge=e.back;
    else if(a.cop&&wanted){
      const cost=f=>(costs.get(f.b)??dist(f.b,pos)*3)+f.len*.34+(f===e.back?4:0);
      a.edge=n.links.reduce((best,f)=>cost(f)<cost(best)?f:best);
    }else if(out.length){
      const forward=out.filter(f=>Math.cos(f.heading-e.heading)>.76);
      a.travel++;
      if(!a.walk&&out.length>1){
        let cheapest=Infinity;
        for(const [i,f] of out.entries()){
          const cost=congestion(f,a)+(forward.includes(f)?0:1.55)+rnd(a.id*187+a.travel+43*i)*4;
          if(cost<cheapest){a.edge=f;cheapest=cost}
        }
      }else{
        const prefer=forward.length&&rnd(a.travel*353+a.id)<.65?forward:out;
        a.edge=prefer[Math.floor(rnd(a.id*187+a.travel)*prefer.length)]
      }
    }else if(a.walk||n.out.includes(e.back))a.edge=e.back;
    else {a.gone=true;return}
    a.join=!turn;a.stall=0;
  }
  // Look ahead in metres. Only the current neighbourhood participates.
  // Reserve junctions briefly so simultaneous arrivals proceed in turn.
  function approach(a,dt,alert){
    const e=a.edge,ux=(e.b.x-e.a.x)/e.len,uy=(e.b.y-e.a.y)/e.len;
    const distance=dist(a,point(e,1)),v=a.speed||0;
    let desired=alert?14.4:Math.min(e.limit,a.pace);
    const near=distance<Math.max(6,v*1.1);
    if(a.join||near&&e.b.links.length>2)desired=Math.min(desired,alert?8:4.7);
    if(near&&e.b.links.length===2){
      const f=e.b.links.find(t=>t!==e.back);
      if(f&&Math.cos(f.heading-e.heading)<.78)desired=Math.min(desired,4.35)
    }
    const before=desired;

    function yieldTo(o,human=false){
      if(o===a||o.gone)return;
      const dx=o.x-a.x,dy=o.y-a.y;
      if(Math.abs(dx)>23||Math.abs(dy)>23)return;
      const along=ux*dx+uy*dy,across=uy*dx-ux*dy;
      if(along<=0||along>22||Math.abs(across)>(human?1.31:1.75))return;
      const same=!human&&Math.cos(o.a-e.heading)>.67;
      // Cross traffic leaves the lane before the next car reaches it.
      // A shared priority order prevents two arriving cars both yielding forever.
      if(!human&&!same&&o!==car){
        const ahead=dx*Math.sin(o.a)-dy*Math.cos(o.a);
        const crossing=Math.abs(Math.sin(o.a-e.heading))>.52;
        if(crossing&&along>5.4&&o.speed>2&&along/Math.max(1,v)>1.3)return;
        if(crossing&&ahead<0&&along>3.5&&a.id<o.id&&o.speed<1.2)return;
      }
      const gap=along-(human?2.84:same?4.48:4.75);
      const closing=same?Math.max(0,o===car?carSpeed:o.speed||0):0;
      if(gap<.15)desired=0;
      else desired=Math.min(desired,Math.sqrt(Math.max(0,closing**2+8.8*gap)),gap*1.12+closing*.77);
    }
    yieldTo(car);
    if(!alert&&!driving)yieldTo(pos,true);
    for(const o of actors)yieldTo(o,o.walk);
    if(distance<6.9&&e.b.links.length>2){
      const j=e.b;
      if(j.owner!==a.id&&time<j.until&&!alert)desired=Math.min(desired,Math.max(0,distance-3.06)*1.5);
      else if(desired>.65&&distance<5.6){j.owner=a.id;j.until=time+.85}
      else if(j.owner===a.id&&a.stall>.65)j.until=time
    }
    a.braking=desired<before-.81;
    a.speed=desired<.18?0:Math.min(desired,Math.max(0,v+dt*(alert?6:3.1)));
    return a.speed
  }
  function recover(a,alert){
    if(alert||a.stall<1.6)return;
    const e=a.edge;
    e.blockedUntil=time+8;
    if(e.b.owner===a.id)e.b.until=time;
    // Give the lead car time to clear the road. Never let a
    // stopped car reserve an intersection or turn into another waiting car.
    const queuedBehind=actors.some(o=>o!==a&&!o.walk&&!o.gone&&dist(a,o)<7.5&&
      Math.cos(o.a-e.heading)>.7&&(o.x-a.x)*Math.sin(e.heading)-(o.y-a.y)*Math.cos(e.heading)>0);
    if(queuedBehind&&a.stall<4.4)return;
    // Only turn around on two-way streets when the return lane is clear.
    if(a.stall>2.65&&e.a.out.includes(e)&&e.b.out.includes(e.back)&&e.len>5&&
      (!a.turned||time-a.turned>6)&&!actors.some(o=>o!==a&&!o.gone&&!o.walk&&dist(o,a)<4.4)){
      const dx=-2*e.ox,dy=-2*e.oy,x=a.x+dx,y=a.y+dy;
      if(fits(x,y,e.back.heading)&&!occupied(x,y,.9)&&!contains(car,x,y,.98)&&
         !actors.some(o=>o!==a&&!o.gone&&Math.hypot(o.x-x,o.y-y)<(o.walk?2:6))){
        a.turned=time;changeLink(a,true);return
      }
    }
    if(a.stall>4.5&&(Math.abs(a.x-pos.x)>W/zoom*.5+7||Math.abs(a.y-pos.y)>H/zoom*.5+7))a.gone=true
  }
  function advance(a,dt){
    if(a.gone||a.officer)return;
    const alert=a.cop&&wanted;
    let budget=dt*(a.walk?a.pace*(wanted&&dist(a,pos)<25?2:1):approach(a,dt,alert));
    if(!a.walk&&a.speed===0){
      a.stall+=dt;a.speed=0;recover(a,alert);return
    }
    for(let i=0;i<5&&budget>.00001;i++){
      const t=point(a.edge,a.join?0:1),d=dist(t,a);
      if(d<.02){if(a.join)a.join=false;else changeLink(a);if(a.gone)return;continue}
      const u=(t.x-a.x)/d,v=(t.y-a.y)/d,step=Math.min(d,budget);
      const x=a.x+u*step,y=a.y+v*step;
      const lastAngle=a.a;
      const da=(a.join&&!a.walk?a.edge.heading:Math.atan2(u,-v))-a.a;
      a.a+=Math.max(-dt*5.2,Math.min(dt*5.2,Math.atan2(Math.sin(da),Math.cos(da))));
      let stop=solid(x,y)||occupied(x,y,a.walk?.24:.75);
      if(a.walk){
        stop=stop||contains(car,x,y,.28)||actors.some(o=>o!==a&&!o.gone&&Math.abs(o.x-x)<3&&Math.abs(o.y-y)<3&&
          (o.walk?o.id<a.id&&Math.hypot(x-o.x,y-o.y)<.64:contains(o,x,y,.25)));
        if(stop){
          // Keep the chosen side until clear, then rejoin the path.
          const side=a.avoid||((a.id%2)*2-1);
          for(const k of [side,-side]){
            const X=a.x-v*step*k,Y=a.y+u*step*k;
            if(!solid(X,Y)&&!occupied(X,Y,.26)&&!contains(car,X,Y,.29)&&
              !actors.some(o=>!o.walk&&!o.gone&&contains(o,X,Y,.25))){
              a.x=X;a.y=Y;a.avoid=k;a.step+=step*6;break
            }
          }
        }else a.avoid=0
      }else{
        if(!driving&&Math.abs(x-pos.x)<3&&Math.abs(y-pos.y)<3&&contains({x,y,a:a.a},pos.x,pos.y,.35)){
          a.a=lastAngle;stop=true
        }
        // Last-resort clearance while crossing a junction or changing lanes.
        for(const o of actors){
          if(o===a||o.walk||o.gone||Math.abs(o.x-x)>2||Math.abs(o.y-y)>2)continue;
          if(Math.hypot(o.x-x,o.y-y)<1.86&&Math.hypot(o.x-x,o.y-y)<dist(a,o))stop=true
        }
        const sn=Math.sin(a.a),cs=Math.cos(a.a);
        for(const k of [-.78,.78]){
          const X=x+1.78*sn+k*cs,Y=y-1.78*cs+k*sn;
          if(solid(X,Y)||occupied(X,Y,.12)||contains(car,X,Y,.02))stop=true
        }
      }
      if(stop){
        a.stall+=dt;a.speed=0;
        if(a.walk&&a.stall>2.4||alert&&a.stall>3.1)changeLink(a,true);
        else if(!a.walk)recover(a,alert);
        break
      }
      a.stall=0;a.x=x;a.y=y;budget-=step;a.step+=step*6;
    }
  }
  // Officers leave a stopped patrol car for courtyards or pedestrian areas.
  function footRoute(o){
    const stride=1.35, N=75, mid=(N*N-1)/2;
    const prev=new Int32Array(N*N),queue=[mid],start={x:o.x,y:o.y};
    const at=i=>({x:start.x+(i%N-37)*stride,y:start.y+(Math.floor(i/N)-37)*stride});
    prev[mid]=-1;let best=mid,bestD=dist(o,pos);
    for(let j=0;j<queue.length&&j<1900&&bestD>1.3;j++){
      const i=queue[j];
      for(const delta of [1,-1,N,-N,N+1,N-1,-N-1,1-N]){
        const k=i+delta;
        if(k<N||k>=N*N-N||k%N===0||k%N===N-1||prev[k])continue;
        const z=at(k);
        if(solid(z.x,z.y)||occupied(z.x,z.y))continue;
        prev[k]=i;queue.push(k);const d=dist(z,pos);
        if(d<bestD){bestD=d;best=k}
      }
    }
    const route=[];
    while(best!==mid){route.push(at(best));best=prev[best]}
    return route;
  }
  function onFoot(a,dt){
    const o=a.officer;if(!o)return;
    if(!wanted||dist(o,pos)>56){
      if(dist(o,a)<1.5||dist(o,pos)>62){a.officer=null;return}
      o.path=[];
    }
    const goal=wanted?pos:a;
    if((o.repath-=dt)<=0){
      o.repath=.55;
      const d=dist(o,goal);o.path=[];
      for(let i=1;i<d;i+=.75){
        const x=o.x+(goal.x-o.x)*i/d,y=o.y+(goal.y-o.y)*i/d;
        if(solid(x,y)||occupied(x,y)){if(wanted)o.path=footRoute(o);else a.officer=null;break}
      }
    }
    while(o.path.length&&dist(o,o.path.at(-1))<.32)o.path.pop();
    const p=o.path.at(-1)||goal,d=dist(p,o);
    if(d>.15){
      const f=Math.min(1,dt*5.9/d),x=o.x+(p.x-o.x)*f,y=o.y+(p.y-o.y)*f;
      if(!solid(x,y)&&!occupied(x,y)){
        o.a=Math.atan2(x-o.x,o.y-y);o.x=x;o.y=y;o.step+=dt*14;
      }
    }
  }
  function patrols(){return actors.filter(a=>a.cop&&!a.gone)}
  function notify(s,sec=2.4){notice=s;noticeUntil=time+sec}
  function offence(label){
    if(!traffic)return;
    if(!wanted){
      wanted=true;contact=0;routeTimer=0;
      for(const a of patrols()){
        const end=point(a.edge,1);
        if(dist(end,pos)>dist(a,pos)+5)changeLink(a,true);
      }
    }
    reason=label;away=0;
  }
  function release(caught){
    const charge=reason;wanted=false;away=0;contact=0;reason='';
    if(caught){
      carSpeed=0;updateSpeedometer();keys.clear();weapon=0;aim=null;held=false;shots.length=0;arrestDelay=1.6;
      noticeUntil=0;adventure.arrest(charge);
    }else notify('ENTKOMMEN · Fahndung beendet',2.6);
  }
  function pursue(dt){
    let inRange=false,touch=false;
    for(const p of patrols()){
      const distance=dist(p,pos);
      if(wanted&&!p.officer&&!(p.recover>time)&&(!driving&&distance<29||distance<13&&Math.abs(carSpeed)<2)){
        const spot=safePoint(p.x+Math.cos(p.a)*1.45,p.y+Math.sin(p.a)*1.45);
        p.officer={...spot,a:p.a,step:0,repath:0,path:[],cop:true,color:'#284d89',id:p.id};
      }
      onFoot(p,dt);
      const foot=p.officer?dist(p.officer,pos):Infinity;
      if(Math.min(distance,foot)<=radius)inRange=true;
      if(foot<(driving?2.45:1.55)&&Math.abs(carSpeed)<3.5)touch=true;
    }
    if(!wanted)return;
    away=inRange?0:away+dt;
    contact=touch?contact+dt:0;
    if(contact>=1.55)release(true);
    else if(away>=grace)release(false);
  }
  function mark(x,y,color,down=false){
    fx.push({x,y,color,down,at:time});
  }
  function hit(a,vehicle){
    if(a.walk){a.gone=true;mark(a.x,a.y,a.color,true)}
    else mark(a.x,a.y,'#ffc471');
    offence(vehicle?'Person angefahren':a.walk?'Person getroffen':a.cop?'Streife getroffen':'Sachschaden');
  }
  let hitNote='',hitUntil=0;
  function feedback(text){
    hitNote=text;hitUntil=time+2.5
  }
  // Schnitt der tatsächlichen Flugstrecke mit der gedrehten Karosserie.
  // Im Fahrzeugkoordinatensystem bewegt sich die Kugel relativ zum Wagen.
  function carContact(s,length,dt){
    let first=null,limit=1;
    function check(a,moving){
      if(a.gone||a.walk)return;
      const x=moving?a.prevX:a.x,y=moving?a.prevY:a.y;
      const dx=s.x-x,dy=s.y-y;
      const fraction=length/(s.w.speed*dt);
      const vx=s.dx*length-(a.x-x)*fraction,vy=s.dy*length-(a.y-y)*fraction;
      if(Math.abs(dx)>3+Math.abs(vx)||Math.abs(dy)>3+Math.abs(vy))return;
      const cs=Math.cos(a.a),sn=Math.sin(a.a);
      let enter=0,leave=limit;
      function axis(p,v,r){
        if(Math.abs(v)<1e-9)return Math.abs(p)<=r;
        const t1=(-r-p)/v,t2=(r-p)/v;
        enter=Math.max(enter,Math.min(t1,t2));
        leave=Math.min(leave,Math.max(t1,t2));
        return enter<=leave
      }
      if(axis(dx*cs+dy*sn,vx*cs+vy*sn,.96)&&axis(dy*cs-dx*sn,vy*cs-vx*sn,2.11)){
        first=a;limit=enter
      }
    }
    if(!driving)check(car,false);
    for(const a of parked)check(a,false);
    for(const a of actors)check(a,true);
    return first?{vehicle:first,distance:length*limit}:null
  }
  // Nur getroffene Gebäude erhalten einen Zustand. Die Kartenkacheln bleiben unverändert.
  const damaged=new Map();
  function hitBuilding(b,s){
    let d=damaged.get(b);
    if(!d){
      d={hits:0,marks:[],x:s.x,y:s.y};
      damaged.set(b,d)
    }
    if(d.hits===50)return;
    d.hits++;
    const n=d.hits;
    if(n<=10||n%5===0){
      const h=.38+(n*7%11)*.065;
      d.marks.push([s.x+s.dx*.55-h*.46+Math.sin(n*4)*.43,s.y+s.dy*.55-h])
    }
    if(n===25){d.x=s.x+s.dx*.65;d.y=s.y+s.dy*.65}
    if(n===50){
      d.burnt=time;
      fx.push({x:s.x,y:s.y,at:time,blast:true});
      for(const [x,y] of d.marks.slice(0,8).filter((_,i)=>i%3===0))
        fx.push({x,y,at:time,blast:true})
    }
    feedback(n===50?'Gebäude ausgebrannt':n===25?'Gebäudebrand · 25 / 50':n===10?'Fenster zerstört · 10 / 50':'Gebäudetreffer · '+n+' / 50');
    if(n===10||n===25||n===50)offence('Sachschaden')
  }
  function brokenWindow(x,y,angle){
    c.save();c.translate(x,y);c.rotate(angle);
    c.fillStyle='#100e19';c.fillRect(-.49,-.25,.98,.51);
    c.fillStyle='#99bac5';c.beginPath();c.moveTo(-.45,-.21);
    c.lineTo(-.13,-.21);c.lineTo(-.32,-.04);c.lineTo(-.44,.14);
    c.moveTo(.45,.22);c.lineTo(.18,.22);c.lineTo(.45,-.11);c.fill();
    c.restore()
  }
  function facade(b,d){
    const burnt=d.hits===50;
    const model=b[11]&&!hallSite.ids.has(b[9])&&!placesArt.owns(b[9])&&(modelViews.get(b)||prepareModel(b));
    let nearest,dist2=Infinity;
    if(model){
      for(const part of model){
        for(const w of part.walls){
          c.fillStyle=burnt?'#100c13df':'#33142436';c.fill(w.shape);
          if(w.length<3.6||w.height<.94)continue;
          const cols=Math.floor(w.length/2.5),rows=Math.min(8,Math.max(1,Math.round(w.height/1.05)));
          for(let j=0;j<cols;j++){
            const t=w.length*((j+.5)/cols-.5),h=w.height*(.5-.5/rows);
            const x=w.mx+t*Math.cos(w.edge)-h*Math.sin(w.edge);
            const y=w.my+t*Math.sin(w.edge)+h*Math.cos(w.edge);
            const r=(x-d.x)**2+(y-d.y)**2;
            if(r<dist2){nearest=[x,y,w.edge];dist2=r}
            if(burnt)brokenWindow(x,y,w.edge)
          }
        }
        if(burnt)for(const roof of part.roofs){c.fillStyle='#1a121acd';c.fill(roof.shape,'evenodd')}
      }
    }else if(burnt){
      const lift=b[11]?Math.min(4,b[8]*.245):Math.min(4.5,Math.max(.7,(num(b[8])||5.6)*.16));
      c.fillStyle='#150e16a8';
      for(const rings of b.polygons||[[b[0]]]){
        const path=buildingPath(rings);
        c.fill(path,'evenodd');c.save();c.translate(-lift*.5,-lift);c.fill(path,'evenodd');c.restore()
      }
    }
    if(nearest)brokenWindow(...nearest);
    else brokenWindow(...d.marks[0],0);
    for(const [x,y] of d.marks){
      c.fillStyle='#1a1119';c.beginPath();c.arc(x,y,.115,0,Math.PI*2);c.fill();
      c.strokeStyle='#d5bbb389';c.lineWidth=.043;c.stroke()
    }
  }
  function drawDamage(){
    if(!damaged.size)return;
    c.save();c.translate(sx(0),sy(0));c.scale(zoom,zoom);
    for(const [b,d] of damaged){
      if(d.hits<10)continue;
      const [l,t,r,bottom]=b.box;
      if(sx(r+6)<0||sx(l-8)>W||sy(bottom+4)<0||sy(t-12)>H)continue;
      facade(b,d);
      if(d.hits<25)continue;
      const fade=d.hits<50?1:Math.max(0,1-(time-d.burnt)/7);
      if(!fade)continue;
      c.save();c.translate(d.x-.32,d.y-.65);
      for(let i=0;i<9;i++){
        const p=(time*.46+i/9)%1;
        c.globalAlpha=fade*(1-p)*.67;c.fillStyle=i%2?'#312632':'#524451';
        c.beginPath();c.arc(p*1.6+.32*Math.sin(i+time),-p*6,.42+p*1.06,0,Math.PI*2);c.fill()
      }
      if(d.hits<50){
        c.globalAlpha=1;
        for(let i=0;i<5;i++){
          const x=(i-2)*.48,h=1.35+.55*Math.sin(time*8+i*5);
          c.fillStyle='#f95721';c.beginPath();c.moveTo(x-.44,0);
          c.quadraticCurveTo(x-.65,-.8,x+.28,-h);c.quadraticCurveTo(x+.72,-.42,x+.32,0);c.fill();
          c.fillStyle='#ffdb59';c.beginPath();c.ellipse(x,-.25,.21,h*.29,0,0,Math.PI*2);c.fill()
        }
      }
      c.restore()
    }
    c.restore()
  }
  function shootCar(a,s){
    if(a.wreck)return;
    mark(s.x,s.y,'#ffc471');
    a.hitAt=time;
    a.hits=(a.hits||0)+1;
    feedback(a.hits>=5?'5 / 5 · Auto zerstört':'Autotreffer · '+a.hits+' / 5');
    if(a.hits>=5){
      a.wreck=true;
      if(a.edge){
        a.gone=true;a.officer=null;
        parked.push({x:a.x,y:a.y,a:a.a,model:a.model,wreck:true})
      }
      fx.push({x:a.x,y:a.y,at:time,blast:true});
      if(a===car&&mission?.type==='taxi'){
        adventure.endTaxi();say('TAXI','Taxi zerstört. Die Fahrt ist beendet.')
      }
    }
    offence(a.cop?'Streife getroffen':a.wreck?'Auto zerstört':'Sachschaden')
  }
  function officerHit(p){
    mark(p.officer.x,p.officer.y,p.officer.color,true);
    p.officer=null;p.recover=time+3;
    offence('Streife getroffen');
  }
  function select(n){hitUntil=0;weapon=n;aim=null;held=false;fireWait=0;updatePanel()}
  function fire(){
    if(!weapon||driving||fireWait>0||arrestDelay>0)return;
    const w=gear[weapon];
    let dir=angle;
    if(aim)dir=Math.atan2(aim.x-sx(pos.x),sy(pos.y)-aim.y);
    else if(weapon!==1){
      const best=actors.filter(a=>a.walk&&!a.gone&&dist(a,pos)<w.range)
        .sort((a,b)=>dist(pos,a)-dist(pos,b))[0];
      if(best)dir=Math.atan2(best.x-pos.x,pos.y-best.y)
    }
    angle=dir;fireWait=w.delay;
    for(const spread of w.spread)shots.push({x:pos.x,y:pos.y,dx:Math.sin(dir+spread),dy:-Math.cos(dir+spread),w,left:w.range});
  }
  function projectiles(dt){
    fireWait=Math.max(0,fireWait-dt);if(held||keys.has(' '))fire();
    for(let j=shots.length-1;j>=0;j--){
      const s=shots[j],distance=Math.min(s.left,s.w.speed*dt);
      if(distance<=0)continue;
      const contact=carContact(s,distance,dt);
      let len=contact?contact.distance:distance,blocked=false;
      while(len>0){
        const h=Math.min(.18,len);len-=h;
        s.x+=h*s.dx;s.y+=h*s.dy;
        const obstacle=solid(s.x,s.y,true);
        if(obstacle){
          mark(s.x,s.y,'#eee3c5');
          if(obstacle!==true)hitBuilding(obstacle,s);
          else if(s.w===gear[1])feedback('Schuss blockiert');
          blocked=true;break
        }
        const unit=actors.find(a=>a.officer&&dist(a.officer,s)<.64);
        if(unit){officerHit(unit);blocked=true;break}
        const person=actors.find(a=>a.walk&&!a.gone&&dist(a,s)<.6);
        if(person){hit(person,false);blocked=true;break}
      }
      if(contact&&!blocked)shootCar(contact.vehicle,s);
      s.left=blocked||contact?0:s.left-distance;
      if(s.left<=0)shots.splice(j,1);
    }
    while(fx.length&&time-fx[0].at>1.8)fx.shift();
  }
  function restart(){
    actors.length=parked.length=fx.length=shots.length=0;playing=false;spawnTimer=0;
    held=false;aim=null;
  }
  function impact(x,y,angle,speed){
    if(Math.abs(speed)<=2.1)return;
    const body={x,y,a:angle};
    for(const a of actors){
      if(!a.gone&&a.walk&&contains(body,a.x,a.y,.18))hit(a,true);
      if(a.officer&&contains(body,a.officer.x,a.officer.y,.18))officerHit(a)
    }
  }
  function tick(dt){
    time+=dt;arrestDelay=Math.max(0,arrestDelay-dt);
    if(!enabled){updatePanel();return;}
    if((spawnTimer-=dt)<=0){repopulate(!playing);playing=true;spawnTimer=.66}
    if(wanted&&(routeTimer-=dt)<=0){routes();routeTimer=.58}
    for(const a of actors){
      if(!a.walk){a.prevX=a.x;a.prevY=a.y}
      advance(a,dt)
    }
    projectiles(dt);pursue(dt);updatePanel();
  }
  function vehicle(a){fleet.draw(a,time,wanted)}
  function person(a){
    const x=sx(a.x),y=sy(a.y);
    if(x<-18||y<-18||x>W+18||y>H+18)return;
    drawCitizen(c,x,y,Math.max(11,zoom*1.41),a.a,a.stall?0:a.step,a.id,a.color,a.cop)
  }
  function ring(ctx,x,y,r){
    ctx.save();ctx.beginPath();ctx.arc(x,y,r,0,Math.PI*2);
    ctx.fillStyle=ctx===mc?'#5180f143':'#5180f10c';ctx.fill();ctx.strokeStyle='#7faeffde';ctx.lineWidth=1.6;
    ctx.setLineDash([6,4]);ctx.stroke();ctx.restore()
  }
  function draw(){
    if(!active)return;
    drawDamage();
    if(wanted)for(const p of patrols())for(const o of (p.officer?[p,p.officer]:[p]))
      ring(c,sx(o.x),sy(o.y),radius*zoom);
    if(car.wreck)vehicle(car);
    for(const a of parked)vehicle(a,true);
    for(const a of actors)if(!a.gone&&!a.walk)vehicle(a);
    for(const a of actors)if(!a.gone){
      if(a.walk)person(a);if(a.officer)person(a.officer)
    }
    c.save();c.lineCap='round';
    for(const s of shots){
      c.strokeStyle=s.w.color;c.lineWidth=3.5;c.beginPath();c.moveTo(sx(s.x),sy(s.y));
      c.lineTo(sx(s.x-s.dx*.98),sy(s.y-s.dy*.98));c.stroke();
      c.fillStyle='#fff8e4';c.fillRect(sx(s.x)-1.5,sy(s.y)-1.5,3,3);
    }
    for(const e of fx){
      const t=time-e.at;
      if(e.blast){
        c.save();c.translate(sx(e.x),sy(e.y));c.scale(zoom,zoom);
        for(let i=0;i<13;i++){
          const a=i*2.4,r=(1-Math.exp(-7*t))*(1.1+i%4*.53);
          const x=Math.cos(a)*r,y=Math.sin(a)*r-t*1.6;
          c.globalAlpha=Math.max(0,1-t/1.8);
          c.fillStyle=t<.32?'#e83f19':i%2?'#39313a':'#5d5150';
          c.beginPath();c.arc(x,y,.6+.65*t,0,Math.PI*2);c.fill();
          if(t<.65){
            c.globalAlpha=1-t/.65;c.fillStyle=i%2?'#ff8b16':'#fff696';
            c.beginPath();c.arc(x*.7,y*.7,1.35-t,0,Math.PI*2);c.fill();
            c.fillRect(x*2,y*2,.21,.21)
          }
        }
        c.restore();continue
      }
      if(e.down){
        c.save();c.globalAlpha=Math.min(1,(1.8-t)*2);c.translate(sx(e.x),sy(e.y));c.rotate(-.8);
        c.fillStyle='#181723';c.fillRect(-zoom*.64,-zoom*.22,zoom*1.2,zoom*.44);
        c.fillStyle=e.color;c.fillRect(-zoom*.5,-zoom*.24,zoom*.7,zoom*.48);c.restore();
      }
      if(t<.38){
        c.save();c.globalAlpha=1-t/.38;
        for(let i=0;i<8;i++){
          const a=i*Math.PI/4,x=sx(e.x)+Math.cos(a)*t*54,y=sy(e.y)+Math.sin(a)*t*54;
          c.fillStyle=i%2?e.color:'#ffda7c';c.fillRect(x-2,y-2,4,4);
        }
        c.restore();
      }
    }
    if(weapon&&!driving){
      const direction=aim?Math.atan2(aim.x-sx(pos.x),sy(pos.y)-aim.y):angle;
      c.save();c.translate(sx(pos.x),sy(pos.y));c.rotate(direction);
      c.scale(Math.max(.8,zoom/7.5),Math.max(.8,zoom/7.5));
      c.fillStyle='#191920';c.fillRect(2.6,-10,4,10);
      c.fillStyle=gear[weapon].color;c.fillRect(3.2,-9.5,2.8,6);
      if(weapon===2)c.fillRect(1.7,-10,5.8,2);
      if(weapon===3){c.fillStyle='#fff0cc';c.fillRect(4,-11,1.3,4)}
      c.restore();
    }
    if(weapon&&!driving)for(const a of [car,...parked,...actors]){
      if(!a.hits||a.gone||a.wreck||time-a.hitAt>2.5)continue;
      const x=sx(a.x),y=sy(a.y)-zoom*2.35-27;
      c.save();c.fillStyle='#1f112bea';c.fillRect(x-25,y-10,50,20);
      c.fillStyle=a.hits>=3?'#ff8b68':'#ffdf97';c.textAlign='center';c.textBaseline='middle';
      c.font='900 13px system-ui';c.fillText(a.hits+' / 5',x,y);c.restore()
    }
    if(weapon&&!driving&&aim){
      c.strokeStyle=gear[weapon].color;c.lineWidth=1.8;
      c.beginPath();c.arc(aim.x,aim.y,8,0,Math.PI*2);c.stroke();
      c.fillStyle=c.strokeStyle;c.fillRect(aim.x-1,aim.y-1,2,2);
    }
    c.restore()
  }
  function mini(){
    if(!active)return;
    const x=a=>96+(a.x-pos.x)*.25,y=a=>96+(a.y-pos.y)*.25;
    mc.save();
    for(const p of parked)if(p.bay){
      mc.fillStyle=p.bay==='orange'?'#ff7924':'#ffdd61';mc.fillRect(x(p)-2,y(p)-2,4,4)
    }
    for(const p of patrols())for(const q of p.officer?[p,p.officer]:[p]){
      if(wanted)ring(mc,x(q),y(q),radius*.25);
      mc.fillStyle='#181c2f';mc.fillRect(x(q)-3.5,y(q)-3.5,7,7);
      mc.fillStyle=wanted&&Math.floor(time*5)%2?'#ff735d':'#65b6ff';
      mc.fillRect(x(q)-2.5,y(q)-2.5,5,5);
    }
    mc.restore()
  }
  const panel=$('pursuit'),loadout=$('loadout');
  function label(el,str){if(el.textContent!==str)el.textContent=str}
  function updatePanel(){
    loadout.hidden=!enabled||!active||driving||mapOpen;
    if(!loadout.hidden){
      label($('toolTitle'),time<hitUntil?hitNote:weapon?weapon+' · '+gear[weapon].name:'1 – 3 · Waffe wählen');
      label($('toolKeys'),weapon?'Zielen und feuern · 5 Autotreffer · 0 wegstecken':'Pistole  /  Ebbelwoi Kanone  /  Marlboro Blaster');
      loadout.style.setProperty('--tone',gear[weapon].color);
    }
    game.style.cursor=weapon&&!driving&&active?'crosshair':'default';
    for(const id of ['travel','visitPub','visitHall','visitPlaces','reset'])if($(id).disabled!==Boolean(wanted||mission))$(id).disabled=Boolean(wanted||mission);
    panel.hidden=mapOpen||!active||!wanted&&time>=noticeUntil;
    if(panel.hidden)return;
    panel.className=!wanted?'clear':contact?'capture':away?'evade':'chase';
    label($('pursuitName'),!wanted?notice:contact?'POLIZEI · ZUGRIFF':away?'AUSSER REICHWEITE':'POLIZEI · VERFOLGUNG');
    label($('pursuitDetail'),!wanted?'':contact?'Abstand gewinnen':away?'Noch '+(grace-away).toFixed(1).replace('.',',')+' s bis zum Entkommen':reason+' · Radius '+radius+' m');
    $('pursuitBar').style.transform='scaleX('+(!wanted?1:contact?contact/1.55:away?1-away/grace:1)+')';
  }
  function input(k){
    if(!enabled||!active||mapOpen||driving)return false;
    if(/^[0-3]$/.test(k)){select(+k);return true}
    if(k==='q'){select((weapon+1)%4);return true}
    return false;
  }
  const cursor=e=>{const b=game.getBoundingClientRect();return {x:(e.clientX-b.left)*W/b.width,y:(e.clientY-b.top)*H/b.height}};
  game.addEventListener('pointermove',e=>{if(weapon&&!driving)aim=cursor(e)});
  game.addEventListener('pointerdown',e=>{
    if(!weapon||driving||!active||mapOpen||adventure.locked||e.button!==0)return;
    aim=cursor(e);held=true;
    fire();
    if(game.hasPointerCapture&&!game.hasPointerCapture(e.pointerId)&&e.buttons)game.setPointerCapture(e.pointerId);
  });
  const unhold=()=>{held=false};
  for(const name of ['pointerup','pointercancel','lostpointercapture'])game.addEventListener(name,unhold);
  addEventListener('blur',unhold);document.addEventListener('visibilitychange',unhold);
  loadout.onclick=()=>input('q');
  function switchState(){
    enabled=people||traffic||lots;
    for(const [id,title,on] of [['lifeBtn','Stadtleben',enabled],['walkBtn','Fußgänger',people],['trafficBtn','Verkehr',traffic],['lotBtn','Parkplätze',lots]]){
      const el=$(id);
      el.setAttribute('aria-pressed',String(on));el.textContent=title+(on?' an':' aus')
    }
    if(!traffic){
      wanted=false;away=contact=routeTimer=arrestDelay=noticeUntil=0;reason='';
      costs.clear()
    }
    for(let i=actors.length-1;i>=0;i--)if(actors[i].walk?!people:!traffic)actors.splice(i,1);
    if(!lots)parked.length=0;
    fx.length=shots.length=0;playing=false;spawnTimer=0;held=false;aim=null;
    if(!enabled)select(0);
    updatePanel()
  }
  for(const id of ['lifeBtn','walkBtn','trafficBtn','lotBtn'])$(id).onclick=()=>{
    $(id).blur();
    if(id==='lifeBtn')traffic=people=lots=!enabled;
    if(id==='walkBtn')people=!people;
    if(id==='trafficBtn')traffic=!traffic;
    if(id==='lotBtn')lots=!lots;
    switchState()
  };
  function closest(){
    let best=car.wreck?null:car,d=best?dist(car,pos):Infinity;
    for(const list of [parked,actors])for(const a of list){
      if(a.gone||a.wreck||a.cop||a.walk)continue;
      const r=dist(a,pos);
      if(r<d&&r<=(a.edge?3.2:4.65)){best=a;d=r}
    }
    return d<=5?best:null
  }
  function take(a){
    if(a===car||a.wreck)return;
    const owner=a.mine;
    if(a.edge)a.gone=true;
    else{const i=parked.indexOf(a);if(i<0)return;parked.splice(i,1)}
    if(car.wreck||lots&&!overlap(car,a))parked.push({...car,mine:true,lot:true});
    car={x:a.x,y:a.y,a:a.a,model:a.model,color:a.color,hits:a.hits||0};
    if(!owner&&traffic&&(a.edge||patrols().some(p=>dist(p,pos)<17)))offence('Fahrzeug entwendet');
    select(0)
  }
  return {draw,mini,tick,routeStop,restart,solid,occupied,walkBlocked,bumper,impact,input,unhold,updatePanel,actors,parked,closest,take,disarm:()=>select(0),
    get enabled(){return enabled},get people(){return people},get traffic(){return traffic},get lots(){return lots},
    get wanted(){return wanted},get away(){return away},get contact(){return contact},
    get armed(){return !!weapon&&!driving},get weapon(){return weapon},get detained(){return arrestDelay>0},
    get allowed(){return !wanted&&!mission&&!adventure.locked}};
})();


// A tournament lasts for the current game session, including breaks outside the pub.
function createRabenCup({score,enricoAim,start}){
  const friends=['Christian','André','Lars','Matthias','Dirk','Stefan'];
  const names=['Viertelfinale','Halbfinale','Finale'];
  const pot=80;
  let rounds=[],current=null,winner='',rock,party=false,ui;
  function simulate(pair){
    const rest=[501,501];
    for(let turn=0;turn<240;turn++){
      const i=turn%2,base=rest[i];
      for(let left=3;left;left--){
        const [hit,,double]=score(...enricoAim(rest[i],left)),next=rest[i]-hit;
        if(!next&&double)return pair[i];
        if(next<2){rest[i]=base;break}
        rest[i]=next
      }
    }
    return pair[Number(rest[1]<rest[0])]
  }
  function advance(field){
    const round=[];
    rounds.push(round);current=null;
    for(let i=0;i<field.length;i+=2){
      const pair=field.slice(i,i+2),match={pair,winner:''};
      round.push(match);
      if(pair.includes('Du')){
        current=match;match.opponent=pair.find(n=>n!=='Du')
      }else match.winner=simulate(pair)
    }
    if(!current)next()
  }
  function next(){
    const field=rounds[rounds.length-1].map(m=>m.winner);
    if(field.length>1)return advance(field);
    winner=field[0];current=null;
    if(winner==='Du'){cash+=pot;ui.wallet();document.dispatchEvent(new Event('ss-save'))}
  }
  function join(){
    if(current||cash<10)return;
    const field=['Du','Enrico',...friends];
    for(let i=7;i>0;i--){
      const k=Math.floor(Math.random()*(i+1));[field[k],field[i]]=[field[i],field[k]]
    }
    cash-=10;ui.wallet();document.dispatchEvent(new Event('ss-save'));
    rounds=[];winner='';advance(field);party=true;pubRoom.cupMusic();tree()
  }
  function play(){
    const match=current;if(!match)return;
    start('dart',{...ui,cupMatch:match,roundTitle:names[rounds.length-1],onFinish(won){
      if(current!==match||match.winner)return;
      match.winner=won?'Du':match.opponent;next()
    },tree})
  }
  function tree(){
    const {open,options,item,panel}=ui;
    const headline=winner?(winner==='Du'?'Du holst den Pokal!':winner+' gewinnt!'):names[rounds.length-1];
    open('ZUM RABEN  /  DARTTURNIER',headline,winner?(winner==='Du'?'80 € wurden dir gutgeschrieben.':winner+' bekommt die 80 € aus dem Topf.'):'Du gegen '+current.opponent+' · 1 Leg 501 · Double Out · 80 € im Topf');
    const bracket=document.createElement('div');bracket.className='cupTree';
    for(let r=0;r<3;r++){
      const col=document.createElement('div');bracket.append(col);
      const h=document.createElement('strong');h.textContent=names[r];col.append(h);
      for(let i=0;i<(4>>r);i++){
        const match=rounds[r]?.[i],card=document.createElement('div');col.append(card);
        if(match&&match===current)card.className='upNext';
        for(let side=0;side<2;side++){
          const n=match?.pair[side]||rounds[r-1]?.[i*2+side]?.winner||'…';
          const row=document.createElement('span');row.textContent=n;
          if(n===match?.winner)row.className='cupWin';
          else if(match?.winner)row.className='cupOut';
          card.append(row)
        }
      }
    }
    options.append(bracket);
    if(current)item(current.saved?'Leg fortsetzen':'Mein Leg starten','501  ›',play,'special');
    else item('Zurück zu Enrico','›',()=>{party=false;pubRoom.cupMusic();menu(ui)},'special');
    item(winner?'Mitfeiern':'Pause in der Dartstube','Zum Raum',ui.shut);
    panel.scrollTop=0
  }
  function menu(context){
    ui=context;
    if(current)return tree();
    const {open,item}=ui;
    open('ZUM RABEN  /  DARTSTUBE','Enrico','„Na, ein schnelles 501 oder gleich das ganze Turnier? Acht Leute, jeder legt einen Zehner hin. Wer gewinnt, nimmt alles mit!“');
    item('Dartturnier starten',cash>=10?'10 € → 80 €':'Dir fehlen '+(10-cash)+' €',cash>=10?join:null,'special');
    item('Einzelspiel gegen Enrico','Gratis',()=>start('dart',ui));
    if(winner)item('Letzter Turnierbaum',winner,tree)
  }
  function crowd(t,unit,tag){
    if(!party)return;
    const coats=['#f26556','#3e90b0','#68a663','#a5599e','#b89154','#5e64ae'];
    for(let i=0;i<6;i++){
      const a=t*(.66+i*.04)+i*2.7;
      const x=820+(i%3)*62+17*Math.sin(a),y=166+Math.floor(i/3)*56+9*Math.sin(a*1.35);
      const step=Math.abs(Math.cos(a))>.35?t*9:0;
      drawCitizen(c,x,y,30,Math.atan2(Math.cos(a),-.4*Math.cos(a*1.35)),step,30+i,coats[i]);
      c.save();c.translate(x,y);
      const lift=Math.max(0,Math.sin(t*1.7+i))**7;
      c.fillStyle='#ffcb60';c.strokeStyle='#321c29';c.lineWidth=1.1;
      c.fillRect(10-lift*7,-8,6,10);c.strokeRect(10-lift*7,-8,6,10);
      c.fillStyle='#fff7d6';c.fillRect(10-lift*7,-8,6,3);
      if(i%2===0){
        c.fillRect(-18,1,9,1.8);c.fillStyle='#ff7451';c.fillRect(-19,1,2,2);
        for(let j=0;j<5;j++){
          const k=(t*.57+j/5)%1;c.fillStyle='rgba(236,225,249,'+(.43*(1-k))+')';
          c.beginPath();c.arc(-18+4*Math.sin(k*8+i+t),1-k*30,1+4*k,0,Math.PI*2);c.fill()
        }
      }
      c.restore();
      if(unit>.85)tag(friends[i],x,y+17,'#ffd397')
    }
    if(unit>.85&&t%5<2.6){
      const lines=['Gude, Enrico!','Einmal die 180!','Wer hat mein Bier?','Marinaaaa!','Doppel eins!','Der zählt!'];
      tag(winner?(winner==='Du'?'Prost, Champion!':'Prost, '+winner+'!'):lines[Math.floor(t/5)%6],889,144,'#92ffcf')
    }
  }
  function soundtrack(audio){
    if(rock)return rock;
    const rate=22050,step=60/148/2;
    rock=audio.createBuffer(1,Math.round(64*step*rate),rate);
    const data=rock.getChannelData(0),tau=Math.PI*2;
    for(let i=0;i<64;i++){
      const n=[0,0,5,0,7,5,3,7][i>>3]+[0,0,0,3,0,0,7,5][i%8];
      const hz=82.41*2**(n/12),offset=Math.round(i*step*rate);
      for(let j=0;j<rate*.45;j++){
        const t=j/rate,p=t*tau*hz;
        const chord=Math.tanh(2.4*(Math.sin(p)+.72*Math.sin(p*1.498)+.35*Math.sin(2.005*p)));
        const noise=Math.random()-.5;
        let v=(.057*chord+.073*Math.sin(p*.5))*Math.min(1,t*480)*Math.exp(-(i%4===0?8:17)*t);
        if(i%4===0||i%8===5)v+=.14*Math.sin(tau*(52*t+1-Math.exp(-60*t)))*Math.exp(-18*t);
        if(i%4===2)v+=(.14*noise+.05*Math.sin(tau*176*t))*Math.exp(-17*t);
        v+=noise*.046*Math.exp(-52*t);
        data[(offset+j)%data.length]+=v
      }
    }
    return rock
  }
  return {menu,crowd,soundtrack,get party(){return party},get running(){return !!current},leave(){if(winner)party=false}}
}


// Zum Raben · fictional bar stories and cabinet games using only the local game wallet.
const rabenClub=(()=>{
  const stories=[
    'Ich wollte aus der DDR rüber in die Bundesrepublik. Hab „Ausreise“ aufs Formular geschrieben. Sagt der Mann, da fehlt ein Stempel aus Frankfurt am Main. „Na, dann muss ich wohl kurz hin.“ Er hat mir sogar den Weg zum Bahnhof erklärt.',
    'Ich bin mit dem Fahrrad aus der DDR geflüchtet. In der Bundesrepublik angekommen, wollt ich Mutti Bescheid sagen. Sie war schneller. Da hing schon ’n Zettel am Gepäckträger. „Peter, wenn du drüben bist, bring Kaffee mit.“',
    'Mein Fluchtauto war ein Trabi. An der Grenze fragt der Mann, ob ich was zu verzollen hab. Sag ich „Nur den Wagen.“ Er geht zweimal drumrum, klopft aufs Dach und winkt uns durch. „Verpackung zählt nicht.“',
    'Ich hab bei der Blaskapelle die große Trommel gespielt. Beim ersten Auftritt im Westen haben sie mich beim Rückweg glatt vergessen. Wie das geht? Das Stück hatte 86 Takte Pause. Ich hab mir in der Zeit eine Wohnung gesucht.',
    'Ich bin mit ’nem selbst genähten Ballon aus der DDR geflüchtet. Laut Plan sollte ich bei Kassel landen. Dann sah ich von oben zwei freie Parkplätze in Schwalbach. So eine Gelegenheit kommt kein zweites Mal.',
    'Ich hab mich damals bei einem Brieftaubenzüchter in der DDR abgemeldet. „Wie willst du denn rüberkommen, Peter?“ Sag ich „Mit der Taube.“ Er lacht. Dabei hat die bloß den Brief mit meiner Bewerbung getragen. Die Firma hat mich abgeholt.',
    'Die haben mich an der Grenze dreimal gefragt, wo ich hinwill. Dreimal hab ich „Nach Hause“ gesagt. Beim vierten Mal sagt einer „Dann geh doch endlich!“ Da hab ich mir drüben in Hessen ganz schnell ein Zuhause gesucht. Damit’s stimmt.',
    'Ich bin aus der DDR in einem Schrank in den Westen gereist. In Frankfurt macht einer die Tür auf und fragt „Sind Sie der Monteur?“ Ich hab Ja gesagt. Was soll ich dir sagen, nach dreißig Jahren haben sie mich mit ’ner goldenen Wasserwaage verabschiedet.',
    'Ich sollte einen Fußball aus dem Westen zurückholen. Bin also hinterher. Auf der anderen Seite hat einer gerufen „Peter, bleib vorne!“ Hab ich gemacht. Meine erste Wohnung drüben war im Abseits.',
    'Die ganze Flucht war auf die Minute geplant. Punkt acht an der Grenze, neun in Hessen. Hat auch geklappt. Dann hab ich am Schwalbacher Bahnhof auf einen Bekannten gewartet. Der stand in Bad Schwalbach. Wir reden heute noch nicht miteinander.',
    'Ich bin mit ’nem Koffer voll einzelner Socken aus der DDR abgehauen. Der Grenzer guckt rein und fragt „Wo ist denn die andere Hälfte?“ Sag ich „Schon drüben.“ Familienzusammenführung. War in fünf Minuten erledigt.',
    'Ich hab damals einen Tunnel bis nach Hessen gegraben. Als ich endlich oben war, saß da einer mit Klemmbrett. „Haben Sie für das Loch eine Genehmigung?“ Seitdem lauf ich dem Formular 27B hinterher. Du auch?',
    'Auf der Flucht hatte ich nur eine Mark und die Telefonnummer von meinem Onkel im Westen. Ruf ich ihn an, sagt er „Peter, du klingst so nah!“ Da stand ich in der Telefonzelle vorm Haus. Er hat mich trotzdem abholen müssen. Ich hatte die Tür verklemmt.',
    'Ich hab meiner Schwester versprochen, ich schick ihr eine Karte, sobald ich aus der DDR raus bin. In Hessen fragt mich die Frau am Kiosk „Was für eine Karte?“ Hab die Speisekarte vom Raben geschickt. Meine Schwester hat zwei Bier bestellt.'
  ];
  let deck=[],previous=-1;
  function story(){
    if(!deck.length){
      deck=stories.map((_,i)=>i);
      for(let i=deck.length-1;i>0;i--){
        const j=Math.floor(Math.random()*(i+1));
        [deck[i],deck[j]]=[deck[j],deck[i]]
      }
      const last=deck.length-1;
      if(deck[last]===previous)[deck[0],deck[last]]=[deck[last],deck[0]]
    }
    previous=deck.pop();return '„'+stories[previous].replaceAll('„','‚').replaceAll('“','‘')+'“'
  }
  function disk(g,x,y,w,h,fill,stroke){
    g.beginPath();g.ellipse(x,y,w,h,0,0,Math.PI*2);g.fillStyle=fill;g.fill();
    if(stroke){g.strokeStyle=stroke;g.lineWidth=1.6;g.stroke()}
  }
  function portrait(title,peter=false){
    const pic=document.createElement('canvas'),g=pic.getContext('2d');
    pic.className='rabenFace';pic.width=pic.height=180;pic.setAttribute('aria-hidden','true');
    title.before(pic);g.scale(2,2);
    const ink='#241d24',skin=peter?'#e4a77b':'#f1bb8b',hair=peter?'#ded6c4':'#733628';
    const dot=(x,y,w,h,color,line)=>disk(g,x,y,w,h,color,line);
    function line(x,y,u,v,col,size=2){
      g.strokeStyle=col;g.lineCap='round';g.lineWidth=size;g.beginPath();g.moveTo(x,y);g.lineTo(u,v);g.stroke()
    }
    g.fillStyle=peter?'#31504d':'#874534';g.fillRect(0,0,90,90);
    dot(43,43,38,38,peter?'#698274':'#d18b4d');
    dot(45,93,37,25,peter?'#30574e':'#a33945',ink);
    for(const i of [-1,1])line(45+i*16,74,45+i*12,91,peter?'#acc6a3':'#342334',6);
    dot(45,65,11,12,'#c67b58',ink);
    if(!peter){dot(58,15,14,13,hair,ink);dot(45,39,29,30,hair,ink)}
    for(const i of [-1,1])dot(45+i*23,47,5,7,skin,ink);
    dot(45,44,23,27,skin,ink);
    if(peter){
      for(const i of [-1,1])dot(45+i*21,34,4,10,hair);
      line(37,27,53,27,'#c88a67',1);line(39,30,51,30,'#c88a67',1);
      line(35,42,55,42,ink)
    }else{
      dot(36,24,16,9,hair);dot(58,27,9,10,hair);line(25,27,36,19,'#b8633a',3);
      dot(45,59,7,3,'#ab4143')
    }
    for(const i of [-1,1]){
      const x=45+i*10;
      if(peter)dot(x,44,8,7,'#f5c99a',ink);
      else dot(45+i*24,54,2.4,3,'#ffdb6c',ink);
      dot(x,44,2.1,3.3,ink);dot(x+.5,43,1,1,'#fff5cd');
      line(x-4,36-i,x+4,36+i,peter?hair:ink,peter?3.5:2)
    }
    line(44,45,42,51,'#b36a4c');line(42,51,46,52,'#b36a4c');
    g.beginPath();g.moveTo(38,58);g.quadraticCurveTo(45,64,53,57);g.strokeStyle=ink;g.stroke();
    if(peter){
      dot(39,56,7,3.8,hair);dot(51,56,7,3.8,hair);line(41,65,49,65,'#bd7f5a',1)
    }
  }
  let dispose;
  function stop(){
    if(dispose){dispose();dispose=null}
    $('counter').querySelector('.rabenFace')?.remove()
  }
  function text(g,word,x,y,size,color){
    g.fillStyle=color;g.textAlign='center';g.textBaseline='middle';
    g.font='900 '+size+'px system-ui';g.fillText(word,x,y)
  }
  function machine({g,info,options,item,status,wallet}){
    const oak=pubRoom.eiche,jackpot=oak?'♣♣♣':'777';
    const symbols=oak?['♣','★','♥','◆','♠','7','☀']:['7','★','♥','◆','♠','♣','☀'];
    const colors=[oak?'#18623b':'#bc293f','#da801a','#ce3e68','#138988','#302841','#277d54','#e6592a'];
    const positions=[1,0,3],buttons=[];
    const stakes=document.createElement('div');stakes.className='stakes';options.append(stakes);
    let stake=1,spin=null,time=0;
    for(const n of [1,2,5,10]){
      const b=document.createElement('button');b.textContent=n+' €';
      b.onclick=()=>{if(!spin){stake=n;sync();playButton.focus({preventScroll:true})}};buttons.push([n,b]);stakes.append(b)
    }
    const playButton=item('','Drehen',activate,'special');
    function sync(){
      for(const [n,b] of buttons){b.disabled=!!spin||n>cash;b.setAttribute('aria-pressed',String(n===stake))}
      playButton.disabled=!!spin||cash<stake;
      playButton.firstChild.textContent=spin?'Die Walzen laufen …':cash<1?'Zu wenig Spielgeld':stake+' € einsetzen';
      playButton.lastChild.textContent=spin?'':cash?'Leertaste':''
    }
    function paint(){
      g.fillStyle=oak?'#123e31':'#201825';g.fillRect(0,0,360,196);
      for(let i=0;i<18;i++)for(const y of [10,186]){
        disk(g,10+i*20,y,3,3,(Math.floor(time*6)+i)%3?'#a2563b':'#ffdd83')
      }
      const shade=g.createLinearGradient(0,22,0,174);
      for(const [u,color] of [[0,'#805d59'],[.28,'#f3d9aa'],[.48,'#fff6d8'],[.73,'#f3d9aa'],[1,'#75565e']])
        shade.addColorStop(u,color);
      for(let i=0;i<3;i++){
        const x=75+105*i,v=positions[i];
        g.fillStyle=Number.isInteger(v)?'#78d2b2':'#ffb654';
        g.fillRect(x-50,18,100,160);
        g.save();g.beginPath();g.rect(x-47,21,94,154);g.clip();
        g.fillStyle=shade;g.fillRect(x-47,21,94,154);
        for(let j=Math.floor(v)-1;j<=Math.floor(v)+2;j++){
          const y=98+(j-v)*67,id=(j+symbols.length)%symbols.length;
          text(g,symbols[id],x+1,y+3,53,'#392131');
          text(g,symbols[id],x,y,53,colors[id])
        }
        g.restore()
      }
      g.strokeStyle='#e65d42';g.lineWidth=1.5;g.strokeRect(17,66,326,64);
      for(const [x,dir] of [[6,1],[354,-1]]){
        g.fillStyle='#ffd06d';g.beginPath();g.moveTo(x,88);g.lineTo(x+dir*16,98);g.lineTo(x,108);g.fill()
      }
    }
    // Three independent draws. Each winning combination pays once, including the stake.
    function activate(){
      if(spin||cash<stake)return;
      const result=Array.from({length:3},()=>Math.floor(Math.random()*symbols.length));
      const count=new Set(result).size;
      const multiple=count===1?(result[0]===0?14:8):count===2?2:0;
      cash-=stake;wallet();if(!oak)gamePhone.finishJob('slots');
      spin={bet:stake,result,multiple,from:positions.slice(),elapsed:0};
      status.textContent='Einsatz  ·  '+stake+' €';sync()
    }
    function settle(){
      if(!spin)return;
      const {bet,result,multiple}=spin;spin=null;
      cash+=bet*multiple;wallet();
      positions.splice(0,3,...result);
      status.textContent=multiple?(multiple===14?jackpot+'!':multiple===8?'Dreier!':'Paar!')+
        '  '+(bet*multiple)+' € ausgezahlt  ·  +'+(bet*(multiple-1))+' €':'Kein Treffer  ·  −'+bet+' €';
      if(stake>cash)stake=1;
      sync()
    }
    function frame(dt){
      if(!spin)return;
      time+=dt;spin.elapsed+=dt;
      for(let i=0;i<3;i++){
        const progress=Math.min(1,spin.elapsed/(.94+i*.43)),start=spin.from[i];
        const distance=(2+i)*symbols.length+spin.result[i]-start;
        positions[i]=start+(1-(1-progress)**2)*distance
      }
      if(spin.elapsed>=1.8)settle();
      paint()
    }
    info.textContent='Spielgeld · Paar 2×, Dreier 8×, '+jackpot+' 14×. Der Einsatz ist in der Auszahlung enthalten.';
    status.textContent=cash?'Einsatz wählen und drehen':'Kein Spielgeld mehr';
    paint();sync();
    return {frame,activate,button:playButton,close:settle}
  }
  // The face and the hit test share the same clockwise sectors and ring radii.
  const numbers=[20,1,18,4,13,6,10,15,2,17,3,19,7,16,8,11,14,9,12,5];
  const turn=Math.PI/10,outer=116,double=110,triple=74,inner=68;
  // One geometry for drawing, aiming, scoring and the hit highlight.
  const rings=[[11,inner,1],[inner,triple,3],[triple,double,1],[double,outer,2]];
  const angleOf=i=>i*turn-Math.PI/2;
  function score(x,y){
    const r=Math.hypot(x,y);
    if(r>outer)return [0,'Vorbei',false];
    if(r<4.4)return [50,'Bullseye',true,-1,[0,4.4]];
    if(r<11)return [25,'Bull',false,-1,[4.4,11]];
    const i=(Math.floor(Math.atan2(x,-y)/turn+.5)+20)%20;
    const ring=rings.find(([,end])=>r<end)||rings[3],m=ring[2],n=numbers[i];
    return [n*m,(m===1?'Einfach ':m===2?'Doppel ':'Triple ')+n,m===2,i,ring]
  }
  function sector(g,i,[lo,hi]){
    const a=i<0?0:angleOf(i)-turn/2,b=i<0?2*Math.PI:a+turn;
    g.beginPath();g.arc(0,0,hi,a,b);
    if(lo)g.arc(0,0,lo,b,a,true);
    g.closePath()
  }
  function highlight(g,u,v,color){
    const [hit,label,,i,ring]=score(u,v);
    if(!ring)return;
    sector(g,i,ring);
    g.fillStyle=color+'60';g.fill();g.strokeStyle=color;g.lineWidth=1.35;g.stroke();
    if(i>=0){
      const a=angleOf(i);
      text(g,numbers[i],Math.cos(a)*129,Math.sin(a)*129,15,color)
    }
  }
  function board(){
    const face=document.createElement('canvas'),g=face.getContext('2d');
    face.width=720;face.height=588;g.scale(2,2);
    g.fillStyle='#14232a';g.fillRect(0,0,360,294);
    g.translate(180,147);
    disk(g,0,0,143,143,'#17171c','#c89e64');
    for(let i=0;i<20;i++){
      const a=angleOf(i),ring=i%2?'#278975':'#bf3b3e',bed=i%2?'#efdfb3':'#29222a';
      for(const band of rings){
        sector(g,i,band);
        g.fillStyle=band[2]===1?bed:ring;g.fill();g.strokeStyle='#b8aa94';g.lineWidth=.55;g.stroke()
      }
      text(g,numbers[i],Math.cos(a)*129,Math.sin(a)*129,13,'#fff3d4')
    }
    disk(g,0,0,11,11,'#1c8668','#e5cc99');disk(g,0,0,4.4,4.4,'#c13342');
    return face
  }
  // Legal double-out combinations, shortest route first. Bullseye counts as double 25.
  const beds=[...Array.from({length:20},(_,i)=>20-i)];
  const targets=[
    ...beds.map(n=>({n,r:71,value:n*3,label:'T'+n})),
    ...beds.map(n=>({n,r:92,value:n,label:String(n)})),
    {n:25,r:7.7,value:25,label:'25'}
  ];
  const doubles=[16,20,18,12,10,8,4,2,1,14,6,5,9,13,15,17,19,7,11,3]
    .map(n=>({n,r:113,value:2*n,label:'D'+n}));
  doubles.push({n:25,r:0,value:50,label:'Bullseye'});
  const finishes=new Map(doubles.map(d=>[d.value,[d]]));
  for(let size=2;size<=3;size++){
    for(const [rest,tail] of [...finishes]){
      if(tail.length!==size-1)continue;
      for(const bed of [...targets,...doubles]){
        const total=rest+bed.value;
        if(!finishes.has(total))finishes.set(total,[bed,...tail])
      }
    }
  }
  function enricoAim(rest,left){
    const path=finishes.get(rest);
    let bed;
    if(path&&path.length<=left)bed=path[0];
    else if(rest>100){
      // Try to leave a finish for the next visit.
      bed=targets.slice(0,4).find(t=>rest-t.value>170||finishes.has(rest-t.value))||targets[0]
    }else{
      bed=targets.find(t=>rest-t.value===32)||targets.find(t=>rest-t.value===40)||
        targets.find(t=>rest-t.value>=2&&(rest-t.value)%2===0&&rest-t.value<=40)||targets[0]
    }
    const a=bed.n===25?Math.random()*2*Math.PI:numbers.indexOf(bed.n)*turn;
    // Enrico actually throws at the board. A miss can hit a neighbouring field or go out.
    const spread=5.45*Math.sqrt(-2*Math.log(1-Math.random())),dir=Math.random()*Math.PI*2;
    return [Math.sin(a)*bed.r+spread*Math.cos(dir),-Math.cos(a)*bed.r+spread*Math.sin(dir)]
  }
  function darts({g,canvas,info,options,item,status,cupMatch,onFinish,tree}){
    const face=board(),players=['Du',cupMatch?cupMatch.opponent:pubRoom.eiche?'Automat':'Enrico'],rest=[501,501],shots=[];
    const scores=document.createElement('div');scores.className='dartScores';options.before(scores);
    const tiles=players.map(name=>{
      const tile=document.createElement('div');tile.textContent=name;
      tile.append(document.createElement('strong'));scores.append(tile);return tile
    });
    const button=item('Werfen','Leertaste',activate,'special');
    const history=tiles.map(tile=>{
      const log=document.createElement('small');tile.lastChild.before(log);return log
    });
    let switching=false,preview=false,aimX=0,aimY=0,x=0,y=0,who=0,start=501,delay=0,done=false,pointer=null;
    const limit=v=>Math.min(126,Math.max(-126,v));
    function update(message){
      for(const [i,tile] of tiles.entries()){
        tile.classList.toggle('turn',who===i);tile.lastChild.textContent=rest[i]
      }
      const left=3-shots.length,path=finishes.get(rest[who]);
      const suggestion=path&&path.length<=left?' · '+path.map(p=>p.label).join(' → '):'';
      info.textContent=done?(who?players[1]+' gewinnt!':'Du gewinnst!')+'  '+message:
        switching?'Aufnahme beendet · '+(who?'Du bist':players[1]+' ist')+' gleich dran':
        (who?players[1]+' wirft':'Du wirfst')+' · '+(shots.length+1)+'/3'+suggestion;
      status.textContent=message;
      button.disabled=!done&&(who===1||switching);
      button.firstChild.textContent=done?(cupMatch?'Turnierbaum':'Revanche'):switching?'Spielerwechsel …':who?players[1]+' ist dran …':'Werfen';
      button.lastChild.textContent=button.disabled?'':'Leertaste'
    }
    function throwAt(u,v){
      const [hit,label,double]=score(u,v),next=rest[who]-hit;
      preview=false;
      shots.push([u,v,hit]);if(!who&&players[1]==='Enrico')gamePhone.finishJob('dart');
      const bust=next<0||next===1||next===0&&!double;
      rest[who]=bust?start:next;
      history[who].textContent=shots.map(p=>p[2]).join(' + ')+(bust?' · Überwurf':'');
      const result=players[who]+' · '+label+' = '+hit+(bust?' · Überwurf':'')+' · Rest '+rest[who];
      done=next===0&&!bust;
      if(done&&cupMatch)onFinish(who===0);
      switching=!done&&(bust||shots.length===3);
      delay=cupMatch?(switching?0.65:0.48):switching?1.65:1.28;
      update(result);paint()
    }
    function activate(){
      if(done){
        if(cupMatch){tree();return}
        who=0;rest[0]=rest[1]=start=501;done=false;shots.length=0;
        history.forEach(el=>el.textContent='');switching=false;preview=false;delay=aimX=aimY=0;update('501 · Mit einem Doppel auf null');paint()
      }else if(!who&&!switching)throwAt(x,y)
    }
    function nudge(k){
      if(done||who||switching)return;
      preview=true;
      if(k==='arrowleft')aimX=limit(aimX-4);
      if(k==='arrowright')aimX=limit(aimX+4);
      if(k==='arrowup')aimY=limit(aimY-4);
      if(k==='arrowdown')aimY=limit(aimY+4);
      paint()
    }
    function paint(){
      x=aimX;y=aimY;
      g.drawImage(face,0,0,360,294);g.save();g.translate(180,147);
      if(shots.length){
        const [u,v]=shots[shots.length-1];
        highlight(g,u,v,'#ffcf55');
        g.beginPath();g.arc(u,v,5,0,2*Math.PI);g.lineWidth=1.5;g.strokeStyle='#ffcf55';g.stroke()
      }
      if(preview&&!done&&!who&&!switching)highlight(g,x,y,'#7bfff2');
      for(const [a,b] of shots){
        g.strokeStyle='#f6deac';g.lineWidth=2;g.beginPath();g.moveTo(a,b);g.lineTo(a+6,b-11);g.stroke();
        disk(g,a+6,b-11,3,5,who?'#85bbec':'#ffb453','#451e27');disk(g,a,b,2.4,2.4,'#271926','#ffcf69')
      }
      if(!done&&!who&&!switching){
        if(preview){
          const [hit,label]=score(x,y);
          button.lastChild.textContent=label+' = '+hit
        }
        g.translate(x,y);
        for(const [width,color] of [[4,'#0c1220'],[1.8,'#7bfff2']]){
          g.strokeStyle=color;g.lineWidth=width;g.beginPath();g.arc(0,0,7,0,2*Math.PI);
          g.moveTo(-11,0);g.lineTo(-4,0);g.moveTo(11,0);g.lineTo(4,0);
          g.moveTo(0,11);g.lineTo(0,4);g.moveTo(0,-11);g.lineTo(0,-4);g.stroke()
        }
      }
      g.restore()
    }
    function frame(dt){
      if(done)return;
      if(switching){
        delay-=dt;
        if(delay<=0){
          switching=false;who=1-who;start=rest[who];shots.length=0;delay=cupMatch?0.48:1.05;
          update(status.textContent);paint()
        }
      }else if(who){
        delay-=dt;if(delay<=0)throwAt(...enricoAim(rest[who],3-shots.length))
      }
    }
    function aim(e){
      preview=true;
      const b=canvas.getBoundingClientRect();
      aimX=limit((e.clientX-b.left)*360/b.width-180);
      aimY=limit((e.clientY-b.top)*294/b.height-147);paint()
    }
    canvas.onpointermove=e=>{
      if(!done&&!who&&!switching&&(pointer===e.pointerId||pointer===null&&e.pointerType==='mouse'))aim(e)
    };
    canvas.onpointerdown=e=>{
      if(done||who||switching||pointer!==null||e.button!==0)return;
      pointer=e.pointerId;canvas.setPointerCapture(pointer);aim(e)
    };
    canvas.onpointerup=e=>{
      if(pointer!==e.pointerId)return;
      pointer=null;
      if(!done&&!who&&!switching)activate()
    };
    canvas.onlostpointercapture=canvas.onpointercancel=e=>{if(pointer===e.pointerId)pointer=null};
    const snap=cupMatch?.saved;
    if(snap){
      rest.splice(0,2,...snap.rest);shots.push(...snap.shots);
      ({who,start,switching,delay}=snap);history.forEach((el,i)=>el.textContent=snap.history[i])
    }
    update(snap?'Leg fortgesetzt':'Zielen und loslassen · Doppel zum Schluss');paint();
    return {button,frame,activate,nudge,close(){
      if(cupMatch&&!done)cupMatch.saved={rest,shots,who,start,switching,delay,history:history.map(el=>el.textContent)};
      scores.remove()
    }}
  }
  function start(kind,ui){
    const {open,panel,options}=ui,dart=kind==='dart';
    const oak=pubRoom.eiche;
    open((oak?'KULT EICHE':'ZUM RABEN')+'  /  '+(dart?(oak?'E-DART':'DARTSTUBE'):'SPIELGELD'),
      dart?(ui.cupMatch?ui.roundTitle+' · 501':'501 · Double Out'):oak?'Eichen-Trio':'Raben-Trio','');
    panel.classList.add('cabinet');panel.classList.toggle('cupLeg',!!ui.cupMatch);panel.classList.toggle('match',dart);
    const canvas=document.createElement('canvas'),g=canvas.getContext('2d');
    canvas.width=720;canvas.height=dart?588:392;g.scale(2,2);
    canvas.setAttribute('aria-label',dart?'Zielen mit Finger, Maus oder Pfeiltasten. Loslassen oder Leertaste wirft.':'Spielautomat mit drei Walzen');
    canvas.className=dart?'dartFace':'reelFace';options.append(canvas);
    const status=document.createElement('div');status.className='cabinetScore';
    status.setAttribute('aria-live','polite');options.append(status);
    const session=(dart?darts:machine)({...ui,canvas,g,status});
    let last=performance.now(),frameId;
    function frame(t){
      session.frame(Math.max(0,Math.min(.06,(t-last)/1000)));last=t;
      frameId=requestAnimationFrame(frame)
    }
    function key(e){
      if(e.altKey||e.ctrlKey||e.metaKey)return;
      const k=e.key.toLowerCase();
      if(k===' '||k==='enter'){
        if(e.target===$('closeCounter')||e.target.closest?.('.stakes'))return;
        e.preventDefault();if(!e.repeat)session.activate()
      }else if(dart&&k.startsWith('arrow')){
        e.preventDefault();session.nudge(k)
      }
    }
    addEventListener('keydown',key,true);
    dispose=()=>{
      cancelAnimationFrame(frameId);removeEventListener('keydown',key,true);
      session.close();panel.classList.remove('cabinet','match','cupLeg');options.replaceChildren()
    };
    frameId=requestAnimationFrame(frame);session.button.focus({preventScroll:true});panel.scrollTop=0
  }
  const cup=createRabenCup({score,enricoAim,start});
  return {start,stop,story,portrait,cup}
})();


function makeLocalRooms(rectDist){
  const kiosk={title:'Schwalbacher Kiosk',origin:[15,8],bounds:[432,413],floorParts:[[40,40,420,390]],
    plan:new Path2D('M40 40H420V390H40Z'),circles:[],surfaces:[],spawn:[245,345],
    fixtures:[[40,40,150,350],[190,40,230,40],[380,80,40,238],[302,322,118,68]],
    get label(){return 'Buggy & Bagira'},hint:'Kasse links · DPD rechts vom Ausgang'};
  const tables=[430,534,638];
  const hall={title:'Historisches Rathaus',origin:[14,8],bounds:[720,365],spawn:[315,289],
    floorParts:[[40,92,302,196],[262,168,360,330],[360,166,380,244],[380,40,706,330]],
    plan:new Path2D('M40 92H302V168H360V166H380V40H706V330H380V244H360V330H262V196H40Z'),
    circles:[],surfaces:[[422,272],[510,272],[610,272]],
    fixtures:[[40,92,262,34],[40,126,34,70],[380,264,277,66],[657,206,49,124],[380,40,326,34],
      ...tables.flatMap(x=>[[x-20,83,40,80],[x-44,95,24,52],[x+20,95,24,52],[x-13,163,26,23]])],
    hint:'Küche links · Schankraum rechts · Ausgang im Flur'};
  let t=0,table=null,stage='',queue=[],server,notice=0;
  const reply='Suche selbst da vorn, ich nix Paket!';
  function reset(){
    t=0;table=null;stage='';queue=[];notice=0;server={x:398,y:244,face:0}
  }
  function task(step,points){stage=step;queue=points}
  function visit(dt,room,seated){
    t+=dt;
    if(room===kiosk)return;
    if(!seated&&!adventure.tray.length&&table!==null){
      task('home',[[server.x,211],[398,211],[398,244]]);table=null
    }
    if(!queue.length)return;
    const [x,y]=queue[0],dx=x-server.x,dy=y-server.y,d=Math.hypot(dx,dy),step=dt*105;
    server.face=Math.atan2(dx,-dy);
    if(d>step){server.x+=dx*step/d;server.y+=dy*step/d;return}
    server.x=x;server.y=y;queue.shift();
    if(queue.length)return;
    if(stage==='approach'){
      stage='order';server.face=0;
      if(seated)order()
    }else if(stage==='kitchen'){
      task('serve',[[305,181],[315,211],[table+25,211],[table+25,185]])
    }else if(stage==='serve'){
      stage='ready';say('BEDIENUNG','Guten Appetit!');queue=[[server.x,211],[398,211],[398,244]]
    }
  }
  function order(){
    adventure.hiraOrder(()=>task('kitchen',[[server.x,211],[315,211],[305,181],[194,151]]))
  }
  function seat(guest){
    const x=tables.find(x=>Math.hypot(x-guest.x,176-guest.y)<60);
    if(x===undefined)return;
    if(table!==null&&x!==table){say('BEDIENUNG','Deine Bestellung wartet am Tisch '+(tables.indexOf(table)+1)+'.');return}
    if(table===null){table=x;task('approach',[[398,211],[x+25,211],[x+25,185]])}
    const s={standing:{x:guest.x,y:guest.y}};
    Object.assign(guest,{x,y:175,face:0,walk:0});return s
  }
  function interaction(room,x,y,seated){
    if(room===kiosk){
      if(y>356&&x<295)return 'exit';
      if(rectDist(x,y,kiosk.fixtures[3])<34)return 'parcel';
      if(x<238)return 'checkout';
      if(y<115||x>343&&y<315)return 'shelf';
      return
    }
    if(seated){
      if(stage==='order')return 'waitress';
      if(stage==='ready')return adventure.tray.length?'meal':'stand';
      return 'waiting'
    }
    if(y>297&&x<360)return 'exit';
    if(tables.some(u=>Math.hypot(u-x,176-y)<60))return 'dine';
    if(x>380&&x<657&&y>224)return 'hiraBar'
  }
  function decor(room,{g,box,line,oval,dot,word,wood,glow,gradient,random}){
    const shop=room===kiosk,ink='#211720',cream='#ffedbd';
    g.lineWidth=15;g.strokeStyle=ink;g.stroke(room.plan);g.save();g.clip(room.plan);
    box(30,30,710,390,shop?'#83858d':'#623b32');
    for(let y=40;y<398;y+=21)for(let x=40;x<710;x+=21){
      box(x,y,20.2,20.2,shop?(random()<.5?'#dbd6bc':'#e5e1cb'):(random()<.5?'#b87852':'#c38962'));
      line(x,y,x+19,y,'#ffffff50')
    }
    function sign(x,y,w,s,col='#852537'){
      box(x,y,w,16,ink,2);box(x+1,y+1,w-2,14,col,2);word(x+w/2,y+8,9,s,cream,'system-ui',w-5)
    }
    if(shop){
      box(40,40,104,350,'#827562');
      box(42,41,95,42,ink,3);sign(45,83,88,'INDIA TV','#432151');
      box(43,104,57,102,'#6d3884',6);
      for(let j=0;j<4;j++)oval(71,154,6+j*4,11+j*7,'#c67acf38');
      word(71,154,11,'YOGA',cream);
      for(let j=0;j<4;j++){box(103+j*8,110,7,70,['#ce4560','#32999a','#dca342','#864984'][j],3);dot(106+j*8,112,3,ink)}
      box(40,220,35,170,ink);
      for(let j=0;j<13;j++)for(let i=0;i<3;i++){
        box(42+11*i,223+12*j,9,10,'#eee4ce');box(42+11*i,223+12*j,9,4,['#ba2534','#243455','#ba8434'][(i+j)%3])
      }
      g.save();g.translate(57,302);g.rotate(-Math.PI/2);sign(-39,-8,78,'ZIGARETTEN');g.restore();
      wood(139,80,51,310,true);box(164,81,25,307,'#25313d',2);
      for(let j=0;j<28;j++)for(let i=0;i<2;i++)box(166+i*11,84+j*10.8,9,8,['#ea4664','#ffcb42','#86cba2','#864eb6'][Math.floor(random()*4)],1);
      box(164,80,25,310,'#bdfaff28');line(165,81,165,389,'#fbfff7',1.3);
      box(115,291,44,55,ink,3);box(119,296,36,13,'#64c0a3');sign(116,315,42,'KASSE','#324550');
      function fridge(x,y,n){
        box(x,y,n*46,40,ink);
        for(let i=0;i<n;i++){
          const a=x+i*46;
          box(a+2,y+2,42,36,'#416678');
          for(let k=0;k<5;k++)for(let j=0;j<3;j++){
            const u=a+6+k*8,v=y+8+j*11;dot(u,v,4,'#102637');dot(u,v,3,['#fa3932','#e1b645','#79cb9f','#99d4ff'][(j+i)&3]);dot(u-1,v-1,1,'white')
          }
          box(a+2,y+2,42,36,'#76eaff30');line(a+3,y+3,a+43,y+3,'#b7ffff',2);line(a+5,y+33,a+28,y+4,'#ffffff50',3)
        }
      }
      fridge(190,40,5);g.save();g.translate(420,80);g.rotate(Math.PI/2);fridge(0,0,5);g.restore();
      for(let j=0;j<3;j++)for(let i=0;i<4;i++){
        g.save();g.translate(316+i*29,334+j*22);g.rotate((random()-.5)*.24);
        box(-14,-10,31,24,'#38241fcc',2);box(-14,-11,28,21,i%2?'#b17745':'#d99e61',1);
        box(-2,-11,5,21,'#efd59c');box(-11,-6,15,10,'#fff8df');word(-4,-1,6,'dpd','#bc1535','Arial');g.restore()
      }
      sign(324,365,76,'DPD · ABHOLUNG','#ad1236');
    }else{
      box(40,92,262,34,'#47342c');box(43,94,255,28,'#a4a9a7');
      for(let i=0;i<4;i++){dot(64+i*30,108,11,ink);dot(64+i*30,108,7,'#c76939')}
      box(188,98,51,21,'#485963',4);box(192,102,43,13,'#809ba4',4);
      box(40,126,34,70,'#c7c7bc');sign(82,164,70,'KÜCHE','#385352');
      sign(275,230,67,'FLUR','#75412b');
      box(380,40,326,34,'#ebc8a4');
      for(const x of tables){
        wood(x-51,40,7,34);line(x-46,72,x-23,40,ink,4);
        box(x-21,42,45,28,ink);box(x-18,44,39,23,'#ffe7bb');
        line(x+1,43,x+1,68,'#614234',2);line(x-19,54,x+23,54,'#614234',2);
        for(const u of [x-16,x+18])box(u-3,44,6,24,'#fffdf3aa');
        glow(x,74,63,'#ffecaa88','#ffbb7438');
        for(const [u,v] of [[x-32,109],[x-32,137],[x+32,109],[x+32,137],[x,175]]){
          wood(u-12,v-12,24,24);box(u-9,v-9,18,18,'#852738',4);dot(u,v,1.3,'#4d1925')
        }
        box(x-18,87,42,80,'#3b1a1b77',3);wood(x-20,83,40,80);box(x-16,85,32,76,'#20121170');
        for(const v of [100,146]){dot(x,v,9,cream);dot(x,v,7,'#dac6ad');line(x-12,v-6,x-12,v+6,'#ddd8c9')}
        box(x-9,115,18,6,'#fff4d6');dot(x,126,4,'#fff6b8');glow(x,126,22,'#ffed93bb','#ffbb5233')
      }
      wood(380,264,277,66);box(382,287,274,42,'#392325');wood(380,264,278,24,true);
      for(let i=0;i<16;i++){dot(393+i*16,321,5,'#182927');dot(393+i*16,320,3,i%2?'#60945a':'#d9aa57')}
      sign(470,268,98,'HIRA · TRESEN','#492124');
      wood(657,206,49,124);wood(626,305,80,25);
      for(let y=210;y<321;y+=28){box(662,y,37,25,'#892e35',5);dot(680,y+12,2,'#531b22')}
      for(let i=0;i<3;i++){box(692,86+i*37,14,24,ink);box(694,88+i*37,10,20,'#dfb681')}
      line(703,40,703,203,ink,6);line(699,76,699,201,'#ffd484',2)
    }
    g.restore();sign(shop?201:277,shop?380:320,shop?86:76,'▼ AUSGANG','#175946')
  }
  function cast(room,unit,cx,cy,roomH){
    c.save();
    function person(x,y,id,color,face=0,walk=0){drawCitizen(c,x,y,32,face,walk,id,color)}
    function circle(x,y,r,col){c.fillStyle=col;c.beginPath();c.arc(x,y,r,0,Math.PI*2);c.fill()}
    function text(x,y,label,col='#fff7d0',size=10){
      c.textBaseline='middle';c.textAlign='center';c.font='900 '+size+'px system-ui';c.fillStyle=col;c.fillText(label,x,y)
    }
    function bubble(x,y,lines){
      const size=Math.max(10,12/unit),h=lines.length*size*1.25+8;
      c.font='900 '+size+'px system-ui';
      const w=Math.min(W/unit-16,16+Math.max(...lines.map(s=>c.measureText(s).width)));
      const a=Math.max(cx-W/unit/2+w/2+6,Math.min(cx+W/unit/2-w/2-6,x));
      const b=Math.max(cy-roomH/unit/2+4,Math.min(cy+roomH/unit/2-h-4,y-h-25));
      c.fillStyle='#ffefc7';c.strokeStyle='#321529';c.lineWidth=2;c.beginPath();c.roundRect(a-w/2,b,w,h,7);c.fill();c.stroke();
      lines.forEach((s,i)=>text(a,b+4+size*(i+.5)*1.25,s,'#421938',size))
    }
    if(room===kiosk){
      c.fillStyle=Math.floor(t/5)%2?'#8f317b':'#da532e';c.fillRect(46,45,87,33);
      for(let i=0;i<3;i++){
        const x=65+i*24+3*Math.sin(t*5+i),y=60+2*Math.cos(t*7);
        circle(x,y-5,4,'#421828');circle(x,y-4,3,'#ecaa76');
        c.fillStyle=['#ffd555','#34c6b5','#ed6991'][i];c.fillRect(x-4,y,8,9);
        c.strokeStyle='#ffd38f';c.lineWidth=2;c.beginPath();c.moveTo(x-9,y+Math.sin(t*6)*6);c.lineTo(x,y+2);c.lineTo(x+9,y-Math.sin(t*6)*6);c.stroke()
      }
      text(89,74,'संगीत  ·  LIVE','#fff',6);
      person(108,271,17,'#379b95',1.57);person(108,203,26,'#d53979',1.57);
      for(const [y,n] of [[271,'Buggy'],[203,'Bagira']]){
        c.fillStyle='#24142b';c.fillRect(85,y+17,46,13);text(108,y+23,n)
      }
      person(339,141+24*Math.sin(t*.6),19,'#ef9543',1.57,Math.sin(t*5));
      person(278+25*Math.sin(t*.5),108,11,'#75345c',0,Math.cos(t*5));
      const cycle=t%22,part=Math.floor(t/22),route=[[0,244,385],[2,244,278],[3,214,278],[10,214,278],[12,276,302],[14,283,343],[18,283,343],[20,242,385]];
      for(let i=1;i<route.length;i++){
        const [start,x,y]=route[i-1],[end,X,Y]=route[i];
        if(cycle<start||cycle>=end)continue;
        const f=(cycle-start)/(end-start);
        person(x+(X-x)*f,y+(Y-y)*f,12+part%9,'#4966a3',X===x&&Y===y?(i===3?-1.57:1.57):Math.atan2(X-x,y-Y),X===x&&Y===y?0:t*12)
      }
      if(notice>t||cycle>=6&&cycle<10)bubble(110,part%2?203:271,[part%2?'Bagira':'Buggy','Suche selbst da vorn,','ich nix Paket!']);
      else if(cycle>=3&&cycle<6)bubble(222,275,['Ich möchte mein','Paket abholen!']);
      else if(cycle<3||cycle>=11&&cycle<15||cycle>=17&&cycle<21){
        const i=(part*3+(cycle<3?0:cycle<15?1:2))%6;
        bubble(110,i%2?203:271,[i%2?'Bagira':'Buggy',['Arre, wo ist der Bon?','Chalo, Chai ist fertig!','Kasse piept Tango!','Achha! Yoga-Pause!','Namaste, Nachbarschaft!','Dingdong! Noch ein Paket!'][i]])
      }
    }else{
      person(192,134,13,'#fff6df',0);person(573,300,27,'#ede6d9',0);
      person(398,109,12,'#405957',1.57);person(566,137,19,'#a34438',-1.57);person(606,109,24,'#485174',1.57);
      person(server.x,server.y,26,'#fcf1da',server.face,queue.length?t*13:0);
      if(stage==='serve'||stage==='ready'){
        const x=stage==='serve'?server.x+9:table,y=stage==='serve'?server.y-8:146;
        if(adventure.tray.some(n=>!needs.isDrink(n))){circle(x,y,10,'#fff6dd');circle(x,y,7,'#c57224');circle(x+4,y-4,3,'#86aa47')}
        if(adventure.tray.some(needs.isDrink)){circle(x+12,y-11,4,'white');circle(x+12,y-11,3,'#eba643')}
      }
      if(stage==='approach')bubble(server.x,server.y,['Ich komme gleich!'])
    }
    c.restore()
  }
  function music(room,audio){
    if(room.tune)return room.tune;
    const india=room===kiosk,rate=22050,beat=india ? .36 : .48;
    const chords=[0,0,0,0,5,5,0,0,7,5,0,7];
    const buf=audio.createBuffer(1,Math.round(48*beat*rate),rate),data=buf.getChannelData(0);
    function tone(at,n,len,vol,kind){
      const hz=110*2**(n/12),start=Math.round(at*beat*rate);
      for(let j=0;j<len*rate;j++){
        const u=j/rate,p=Math.PI*2*hz*u,a=p+(kind===1 ? .7*Math.sin(30*u):0);
        const env=Math.min(1,u*190)*Math.exp(-4*u/len)*Math.min(1,(len-u)*80);
        const v=kind===2?Math.sin(p+6*(1-Math.exp(-45*u))):kind===3?Math.random()-.5:
          Math.sin(a)+.32*Math.sin(2*a)+.17*Math.sin(3*a)+(kind===1 ? .22*Math.sin(4.01*a):0);
        data[(start+j)%data.length]+=v*env*vol
      }
    }
    for(let i=0;i<48;i++){
      const root=chords[i>>2];
      if(india){
        if(i%4===0){tone(i,0,1.7,.04);tone(i,7,1.6,.024)}
        const scale=[0,2,4,7,9,12,14],j=[0,2,3,4,3,2,1,0,3,5,6,5,4,3,1,2][i%16];
        tone(i,24+scale[j],.61,.045,1);if(i%3)tone(i+.5,24+scale[(j+1)%7],.28,.031,1);
        tone(i,i%2?7:-6,.23,.09,2);tone(i+.5,12,.1,.047,2)
      }else{
        tone(i,root+[0,4,7,9][i%4],.48,.085);
        if(i%2){tone(i,0,.19,.05,3);for(const n of [12,16,19,22])tone(i,root+n,.32,.022)}
        tone(i+2/3,0,.08,.026,3);
        if(i%8!==7)tone(i,24+root+[0,3,4,7,9,7,4,0][i%8],.58,.044);
        if(i%4===2)tone(i+2/3,31+root,.25,.034)
      }
    }
    return room.tune=buf
  }
  return {kiosk,hall,decor,cast,music,interaction,reset,visit,seat,order,
    parcel(){notice=t+4;say('BUGGY & BAGIRA',reply)}}
}


// Zum Raben · Maßverhältnisse der Skizze. 32 Zeicheneinheiten ≈ 1 Spielmeter.
// Die Kontur wird sowohl für die Wandkanten als auch für die Durchgänge genutzt.
const pubRoom=(()=>{
  let inside=false,bg,guest,overview=false,camX=0,camY=0;
  const outline=[[55,53],[571,53],[571,222],[779,222],[779,42],[1056,42],
    [1056,259],[571,259],[571,252],[229,252],[229,292],[161,292],[161,252],[55,252]];
  const plan=new Path2D();
  for(const [x,y] of outline)plan.lineTo(x,y);
  plan.closePath();
  const floorParts=[[55,53,571,252],[161,252,229,292],[571,222,779,259],[779,42,1056,259]];
  const woodTables=[[76,54,71,76],[317,73,86,37],[481,74,89,36]];
  const peter=[128,206],peterTable=[128,235],enrico=[984,151];
  const roundTables=[[413,236],[458,236],[503,236],peterTable];
  const bars=[[180,53,27,89],[289,53,27,89],[207,116,82,26],[779,90,190,21]];
  const railSeats=[[201,160],[231,163],[262,165],[293,165],[806,126],[838,126],[875,126],[914,129]];
  const seats=[...railSeats,[89,145],[134,145],[339,126],[381,126],[502,126],[546,126],
    [413,207],[458,207],[503,207],peter];
  const jukebox=[55,149,68,21],slots=[[55,229,39,23],[550,188,21,36]];
  const dartBoards=[[1015,159,41,39],[1015,212,41,40]];
  const fixtures=[...bars,...woodTables,jukebox,...slots,...dartBoards,[207,53,82,61],[779,42,190,48]];
  const circles=[[...enrico,10],...seats.map(([x,y])=>[x,y,10]),...roundTables.map(([x,y])=>[x,y,16])];
  const origin=[30,5],bounds=[1050,331],TAU=Math.PI*2;
  const clamp=(n,lo,hi)=>lo>hi?(lo+hi)/2:Math.min(hi,Math.max(lo,n));
  const rectDist=(x,y,[X,Y,w,h])=>Math.hypot(x-clamp(x,X,X+w),y-clamp(y,Y,Y+h));
  function free(x,y){
    const r=9.4;
    for(const a of [-r,r])for(const b of [-r,r]){
      if(!room.floorParts.some(([l,t,R,B])=>x+a>=l&&x+a<=R&&y+b>=t&&y+b<=B))return false;
    }
    return !room.fixtures.some(f=>rectDist(x,y,f)<r)&&!room.circles.some(([X,Y,R])=>(x-X)**2+(y-Y)**2<(R+r)**2)
  }
  function changeView(e){
    if(!inside||adventure.panel||gamePhone.visible||$('phoneSettings').open||e.repeat||e.ctrlKey||e.altKey||e.metaKey)return;
    if(e.key.toLowerCase()==='g')drink();
    if(e.key.toLowerCase()==='h')putGlass();
    if(e.key.toLowerCase()==='m'){overview=!overview;keys.delete('m')}
  }
  // A glass stays on its table until the player picks it up or leaves the pub.
  const surfaces=[[193,124],[244,133],[301,128],[819,104],[866,104],[946,104],
    [115,114],[358,97],[523,97],...roundTables];
  const oak={
    circles:[],origin:[20,4],bounds:[590,436],
    plan:new Path2D('M46 58H232V224H248V40H584V410H248V276H46Z'),
    floorParts:[[46,58,232,276],[232,224,248,276],[248,40,584,410]],
    bar:[328,40,44,154],tables:[[470,40,46,112],[470,186,46,112]],
    bench:[536,40,48,370],slots:[[250,370,58,40],[310,370,58,40]],dart:[372,332,84,78],
    surfaces:[[350,62],[350,123],[350,177],[493,80],[493,131],[493,213],[493,273]]
  };
  oak.fixtures=[oak.bar,...oak.tables,oak.bench,...oak.slots,oak.dart,[248,40,80,138]];
  const raven={origin,bounds,plan,floorParts,fixtures,circles,surfaces};
  const shop={
    origin:[16,6],bounds:[684,778],plan:new Path2D('M40 40H640V274H680V386H640V760H40Z'),
    floorParts:[[40,40,640,760],[640,274,680,386]],circles:[],
    counter:[40,142,460,80],fridge:[500,176,120,46],
    tables:[[84,288],[84,396],[272,288],[272,396],[438,348],
      ...[510,660].flatMap(y=>[84,272,438].map(x=>[x,y]))].map(([x,y])=>[x,y,48,94]),
    surfaces:[[110,208],[256,208],[420,208]],benches:[],chairs:[]
  };
  for(const [x,y] of shop.tables){
    shop.benches.push([x-32,y,23,94]);
    for(const dy of [10,58])shop.chairs.push([x+58,y+dy,24,26]);
    shop.surfaces.push([x+24,y+47])
  }
  shop.fixtures=[[40,40,600,102],shop.counter,shop.fridge,...shop.tables,...shop.benches,...shop.chairs];
  const fuel={
    origin:[18,9],bounds:[538,261],floorParts:[[40,40,530,235]],circles:[],surfaces:[],
    plan:new Path2D('M40 40H530V235H40Z'),counter:[135,97,44,138],shelves:[40,40,490,43]
  };
  fuel.fixtures=[fuel.shelves,fuel.counter,[40,83,95,152]];
  const office={
    origin:[18,10],bounds:[650,270],floorParts:[[40,40,644,255]],circles:[],surfaces:[],
    plan:new Path2D('M40 40H644V255H40Z'),
    desk:[402,105,205,26],table:[60,94,226,80],rack:[40,228,245,27]
  };
  office.fixtures=[office.desk,office.rack,[60,66,226,137],[444,140,30,34],[521,140,30,34],
    [477,65,35,40],[596,55,32,31],[593,205,32,31],[295,218,30,33]];
  const locals=makeLocalRooms(rectDist),{kiosk,hall}=locals;
  const localRoom=()=>room===kiosk||room===hall;
  let room=raven,eiche=false,kebap=false;
  const roomName=()=>localRoom()?room.title:room===fuel?'Shell Select':room===office?'Selected Travel':kebap?'City Kebap Haus':eiche?'Kult Eiche':'Zum Raben';
  const glasses=new Map();
  let sips=0,sipTime=0,drinkName='',capacity=3;
  const liquid=()=>({Bier:'#f8ba37',Apfelwein:'#d78b1c',Jägermeister:'#693821',
    Kümmel:'#cfddbe',Linie:'#c58035',Ayran:'#fff9e6',Wasser:'#75b6d2',Vodka:'#cad2db'}[drinkName]);
  function drink(){
    if(!inside||adventure.panel||!sips||sipTime>0)return;
    sipTime=.95;$('sip').disabled=true;$('glassDown').disabled=true
  }
  function pour(name){
    drinkName=name;capacity=needs.shots.has(name)?1:3;sips=capacity;
    $('sip').hidden=false;$('sip').textContent=name+' · Prost!';
    drink();glassButtons()
  }
  function nearestSurface(pickup){
    let best,d=76;
    for(const table of room.surfaces){
      if(glasses.has(table)!==pickup)continue;
      const distance=Math.hypot(table[0]-guest.x,table[1]-guest.y);
      if(distance<d){best=table;d=distance}
    }
    return best
  }
  function glassButtons(){
    const b=$('glassDown'),pick=!drinkName&&nearestSurface(true);
    b.hidden=!drinkName&&!pick;
    const label=pick?'Glas nehmen':sips?'Glas abstellen':'Leeres Glas abstellen';
    if(b.textContent!==label)b.textContent=label;
    b.disabled=sipTime>0
  }
  function putGlass(){
    if(!inside||adventure.panel||sipTime>0)return;
    const table=nearestSurface(!drinkName);
    if(!table){say(roomName(),'Geh näher an einen Tisch oder den Tresen.');return}
    if(drinkName){
      if(sips)glasses.set(table,{name:drinkName,sips});
      drinkName='';sips=0;$('sip').hidden=true
    }else{
      const p=glasses.get(table);glasses.delete(table);
      drinkName=p.name;sips=p.sips;capacity=needs.shots.has(drinkName)?1:3;
      $('sip').hidden=false;$('sip').textContent='Trinken · '+sips
    }
    glassButtons()
  }
  function drawGlasses(){
    for(const [[x,y],glass] of glasses){
      c.save();c.translate(x,y);
      for(const [r,col] of [[6,'#93ecdd'],[4.8,'#251f22'],[4,'#fffada'],[3,glass.name==='Ayran'?'#fff9e6':glass.name==='Wasser'?'#86bdde':'#df982d']]){
        c.fillStyle=col;c.beginPath();c.arc(0,0,r,0,TAU);c.fill()
      }
      c.restore()
    }
  }
  function showGlass(){
    const lift=sipTime>0?Math.sin(sipTime/.95*Math.PI):0;
    c.save();c.translate(guest.x,guest.y);c.rotate(guest.face);
    const x=13-9*lift,y=-6-6*lift;
    c.lineCap='round';c.beginPath();c.moveTo(10,1);c.lineTo(x,y);
    c.strokeStyle='#251a1b';c.lineWidth=7;c.stroke();c.strokeStyle='#eb963a';c.lineWidth=4;c.stroke();
    c.translate(x,y);c.rotate(-.53*lift);if(capacity===1)c.scale(.77,.74);
    function oval(y,w,h,color){
      c.beginPath();c.ellipse(0,y,w,h,0,0,TAU);c.fillStyle=color;c.fill()
    }
    oval(2,5.4,4.2,'#191725');oval(2,4.4,3.4,'#acc4ca');
    c.fillStyle='#cee0dccc';c.fillRect(-4.4,-5,8.8,7);
    const level=8*sips/capacity;
    if(sips){c.fillStyle=liquid();c.fillRect(-3.8,3-level,7.6,level);oval(3-level,3.8,2.25,liquid())}
    c.lineWidth=.65;c.strokeStyle='#fffae7bc';
    for(const dir of [-1,1])for(let i=-1;i<=1;i++){
      c.beginPath();c.moveTo(i*2.6-dir*1.6,-4);c.lineTo(i*2.6+dir*1.6,3);c.stroke()
    }
    c.beginPath();c.ellipse(0,-5,4.7,3,0,0,TAU);c.strokeStyle='#fbfff5';c.lineWidth=1.25;c.stroke();
    oval(-5.3,1.3,.85,'#fff9e6');c.restore()
  }
  // Eigene Melodie im 9/8-Takt (2+2+2+3), gezupfte Saiten und Trommel.
  let audio,loop,source,jig;
  // Eigener Jig in D-Dur, AABB. Flöte, Fiddle, gezupfte Akkorde und Bodhrán.
  function pubMusic(){
    const rate=22050,step=Math.round(rate*60/(106*3));
    const a=['DFAdAF','EFAECA','DFAdfe','dBAFGE','GBdBAG','FAfdAF','EAGFEC','D--DFA'];
    const b=['dfeafd','efgecA','dfeafd','gfeBAG','GBdgfe','fedeAF','GECAFE','D--A-B'];
    const bars=[...a,...a,...b,...b];
    const notes={C:-1,D:0,E:2,F:4,G:5,A:7,B:9,c:11,d:12,e:14,f:16,g:17,a:19};
    const chords=[[0,4,7],[7,11,14],[0,4,7],[9,12,16],[5,9,12],[0,4,7],[7,11,14],[0,4,7]];
    const buffer=audio.createBuffer(1,bars.length*6*step,rate),out=buffer.getChannelData(0);
    const samples=new Map();
    function play(at,n,beats,voice,volume){
      const key=[n,beats,voice].join('/');
      if(!samples.has(key)){
        const wave=new Float32Array(Math.round(step*beats)),f=293.665*2**(n/12);
        for(let i=0;i<wave.length;i++){
          const t=i/rate,v=TAU*f*t+.13*Math.sin(33*t);
          const env=Math.min(1,t*75,(wave.length-i)/950);
          let value;
          if(voice===0)value=Math.sin(v)+.21*Math.sin(2*v)+.07*Math.sin(3*v);
          if(voice===1)value=Math.sin(v)+.43*Math.sin(2*v)+.32*Math.sin(3*v)+.18*Math.sin(4*v)+.1*Math.sin(5*v);
          if(voice===2)value=Math.exp(-9*t)*(Math.sin(v)+.56*Math.sin(2.004*v)+.23*Math.sin(3*v));
          if(voice===3)value=Math.exp(-17*t)*(Math.sin(TAU*(78*t+1-Math.exp(-60*t)))+.2*Math.sin(992*t));
          wave[i]=value*env
        }
        samples.set(key,wave)
      }
      const wave=samples.get(key);
      for(let j=0;j<wave.length;j++)out[(at+j)%out.length]+=volume*wave[j]
    }
    bars.forEach((bar,i)=>{
      const chord=chords[i%8],fiddle=i>=8&&i<24;
      for(let j=0;j<6;j++){
        const at=(6*i+j)*step;
        if(j%3===0){
          play(at,0,1.8,3,j ? .038 : .065);
          play(at,chord[0]-24+(j?7:0),2.6,2,.048)
        }else if(j%3===2){
          chord.forEach((n,k)=>play(at+k*125,n-12,1.8,2,.022))
        }
        if(bar[j]==='-')continue;
        let length=1;
        while(bar[j+length]==='-')length++;
        const n=notes[bar[j]];
        play(at,n,length,fiddle?1:0,j%3 ? .037 : .049);
        if(i>=24||length>1)play(at,n-12,length,1,.018);
        if(i%8===6&&j===3)play(at-770,n+2,.2,0,.033)
      }
    });
    for(let i=step*2;i<out.length;i++)out[i]+=.12*out[i-step*2];
    return buffer
  }
  function startMusic(){
    const Audio=window.AudioContext||window.webkitAudioContext;
    if(!Audio)return;
    try{
      audio??=new Audio();audio.resume().catch(()=>{});
      if(kebap&&!loop){
        const rate=22050,beat=.195;
        const notes=[0,1,4,5,7,5,4,1,0, 4,5,7,8,7,5,4,5,4,
          7,8,10,12,10,8,7,5,4, 5,4,1,4,1,0,-2,1,0,
          0,4,5,7,8,7,5,4,5, 7,10,12,13,12,10,8,7,5,
          8,7,5,4,5,7,4,1,4, 5,4,1,0,-2,1,0,0,-12];
        loop=audio.createBuffer(1,Math.round(notes.length*beat*rate),rate);
        const data=loop.getChannelData(0);
        notes.forEach((n,i)=>{
          const f=293.66*2**(n/12),accent=i%9,start=Math.round(i*beat*rate);
          for(let j=0;j<rate*.56;j++){
            const t=j/rate,a=TAU*f*t,env=Math.min(1,t*280)*Math.exp(-10*t);
            let v=.053*env*(Math.sin(a)+.46*Math.sin(2.003*a)+.22*Math.sin(3*a));
            if(accent===0||accent===4)v+=.079*Math.sin(TAU*(82*t+1-Math.exp(-45*t)))*Math.exp(-18*t);
            if([2,6,8].includes(accent))v+=.04*(Math.random()-.5)*Math.exp(-45*t);
            data[(start+j)%data.length]+=v
          }
        })
      }
      if(!localRoom()&&!kebap&&!jig)jig=pubMusic();
      source=audio.createBufferSource();source.buffer=room===raven&&rabenClub.cup.party?rabenClub.cup.soundtrack(audio):localRoom()?locals.music(room,audio):kebap?loop:jig;source.loop=true;
      source.playbackRate.value=eiche ? .94 : 1;
      source.connect(audio.destination);source.start(0,eiche?jig.duration/2:0)
    }catch{source=null}
  }
  function cupMusic(){
    if(!inside||room!==raven)return;
    if(source){source.stop();source.disconnect();source=null}
    startMusic()
  }
  function stopMusic(){
    if(source){source.stop();source.disconnect();source=null}
    audio?.suspend().catch(()=>{})
  }
  function enter(kind='pub'){
    eiche=kind==='eiche';kebap=kind==='kebap';room=kind==='kiosk'?kiosk:kind==='hira'?hall:kind==='shell'?fuel:kind==='reise'?office:kebap?shop:eiche?oak:raven;
    keys.clear();city.disarm();$('comic').hidden=true;
    if(localRoom())locals.reset();
    guest=kind==='cup'?{x:962,y:171,face:.85,walk:0}:localRoom()?{x:room.spawn[0],y:room.spawn[1],face:0,walk:0}:room===fuel?{x:456,y:187,face:0,walk:0}:room===office?{x:412,y:201,face:0,walk:0}:{x:kebap?606:eiche?130:195,y:kebap?330:eiche?112:235,face:kebap?-Math.PI/2:eiche?Math.PI:0,walk:0};camX=guest.x;camY=guest.y;
    overview=false;fillRoom();bg=decor(city.people);inside=true;
    document.body.classList.add('inPub');if(room===raven)gamePhone.insideHint();
    if(localRoom()||kebap||eiche||room===raven)startMusic();
    addEventListener('keydown',changeView)
  }
  let seated=null;
  function exit(){
    if(room===raven)rabenClub.cup.leave();
    if(kebap||room===hall){adventure.packTray();seated=null}
    glasses.clear();drinkName='';sips=0;sipTime=0;$('sip').hidden=$('glassDown').hidden=true;
    if(room===office)adventure.travelOffice.stop();
    adventure.dismissEntry();if(source)stopMusic();
    inside=false;eiche=kebap=false;room=raven;keys.clear();bg=null;removeEventListener('keydown',changeView);
    $('comic').hidden=true;document.body.classList.remove('inPub');nearest()
  }
  function decor(withGuests){
    const {origin,bounds}=room;
    const b=document.createElement('canvas'),res=3;
    b.width=bounds[0]*res;b.height=bounds[1]*res;
    const g=b.getContext('2d');g.scale(res,res);g.translate(-origin[0],-origin[1]);
    g.lineJoin='round';g.lineCap='round';
    let seed=72931;
    const random=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296};
    const pick=colors=>colors[Math.floor(random()*colors.length)];
    const ink='#160f16',dark='#301c1b',brass='#ba8245',cream='#ffe2a1';
    function box(x,y,w,h,t,r=0){
      g.fillStyle=t;
      if(!r){g.fillRect(x,y,w,h);return}
      g.beginPath();g.roundRect(x,y,w,h,r);g.fill()
    }
    function line(x,y,X,Y,t,w=1){
      g.beginPath();g.moveTo(x,y);g.lineTo(X,Y);g.strokeStyle=t;g.lineWidth=w;g.stroke()
    }
    function oval(x,y,rx,ry,t){
      g.beginPath();g.ellipse(x,y,rx,ry,0,0,TAU);g.fillStyle=t;g.fill()
    }
    const dot=(x,y,r,t)=>oval(x,y,r,r,t);
    function word(x,y,size,str,t,font='Georgia',width=300){
      g.font='900 '+size+'px '+font;g.textAlign='center';g.textBaseline='middle';
      g.fillStyle=t;g.fillText(str,x,y,width)
    }
    function gradient(x,y,X,Y,...colors){
      const gr=g.createLinearGradient(x,y,X,Y);
      colors.forEach((v,i)=>gr.addColorStop(i/(colors.length-1),v));return gr
    }
    function glow(x,y,r,color,fall){
      const gr=g.createRadialGradient(x,y,0,x,y,r);gr.addColorStop(0,color);gr.addColorStop(.38,fall);
      gr.addColorStop(1,'#ffb35a00');dot(x,y,r,gr)
    }
    if(localRoom()){
      locals.decor(room,{g,box,line,oval,dot,word,wood,glow,gradient,random});return b
    }
    function wood(x,y,w,h,top=false){
      box(x,y,w,h,gradient(x,y,x+1,y+h,...(top?['#ddb078','#cf9059','#b77845']:['#7f482d','#4b2b21','#331d1e'])),1.6);
      g.save();g.beginPath();g.rect(x,y,w,h);g.clip();
      for(let j=0;j<w*h/18;j++){
        const X=x+random()*w,Y=y+random()*h;
        line(X,Y,X+2+random()*w*.36,Y+random()*.65-.32,j%3?'#451b1145':'#ffd9a33b',.36)
      }
      g.restore();
      line(x+1,y+.8,x+w-1,y+.8,top?'#ffe9af':'#b37b4c',.85)
    }
    if(room===fuel){
      box(31,28,508,217,ink,3);box(35,32,500,209,'#fff6d8');
      for(let y=40;y<235;y+=15)for(let x=40;x<530;x+=15)
        box(x,y,14.55,14.55,pick(['#bfb9ab','#d6d1c5','#d0c8b7']));
      box(40,34,490,49,ink);box(40,34,490,11,'#ffcb13');
      box(40,45,490,3,'#cb2622');
      for(let j=0;j<7;j++){
        const X=43+j*69;
        shelf(X,57,65);
        line(X+4,52,X+22,73,'#c7ffff55',2);
        box(X+59,56,1.8,12,'#e1e2dc');box(X,76,65,6,'#323044');
        word(X+32,79,5,['WASSER','BIER','APFELWEIN','VODKA','JÄGERMEISTER','KÜMMEL','LINIE'][j],cream,'Arial',61)
      }
      box(42,94,20,131,'#3b3334');
      for(let j=0;j<12;j++)for(let i=0;i<2;i++){
        box(43+i*9,96+j*10.6,8,9.5,pick(['#b33532','#456187','#d6ae5b']));
        box(43+i*9,96+j*10.6,8,3.8,'#eee4d0')
      }
      box(130,92,55,144,'#19152499',3);box(...fuel.counter,ink,2);
      box(137,99,39,133,'#ebe1ce',2);box(171,99,6,134,'#d62026');box(167,99,4,134,'#ffcd1b');
      box(141,109,22,32,'#393744',2);box(144,112,15,24,'#8bd3cb');
      box(144,147,19,21,'#37323a',2);
      for(let j=0;j<4;j++)for(let i=0;i<3;i++)box(146+i*5,149+j*4,4,3,j===3?'#49bc7c':'#d9d3c4');
      box(139,179,26,45,'#6a3425');
      for(let j=0;j<7;j++)box(141,181+j*6,22,5,j%2?'#f7af23':'#bf3732');
      box(185,141,49,19,ink,2);word(209,151,10,'KASSE','#ffd841','Arial');
      box(268,129,106,47,'#d32528',4);box(270,131,102,39,'#ffcf1f',3);
      word(321,146,19,'Shell','#c41921','Arial');word(321,163,10,'SELECT',ink,'Arial');
      for(const x of [185,239,293,347]){
        box(x,229,50,6,'#92cedb');line(x,230,x+26,230,'#f8fffe',1.5)
      }
      box(405,219,102,28,ink,2);box(407,221,98,24,'#bd2822',2);
      word(456,233,11,'AUSGANG ↓','#fffbe1','Arial');
      return b
    }


    if(room===office){
      box(32,27,620,237,ink,4);box(37,34,610,225,'#d7bb8c',3);
      for(let x=40;x<644;x+=20)for(let y=40;y<255;y+=20)
        box(x,y,19.4,19.4,pick(['#c8af8d','#d5bd98','#d0b596']));
      for(let x=41;x<408;x+=6)wood(x,35,5,16,true);
      box(65,30,219,38,'#254769',2);word(174,43,12,'GUERNSEY',cream);
      word(174,57,7,'SARK  &  HERM','#f5c780');
      box(406,31,188,23,'#214566');word(500,43,13,'SELECTED TRAVEL',cream);
      for(let y=50;y<247;y+=40){
        box(636,y,8,36,'#a5e3ef');line(638,y+3,638,y+31,'#fffdea',2)
      }
      function chair(x,y){
        box(x,y+2,30,34,ink,5);box(x+1,y+1,28,30,'#835438',4);
        box(x+1,y+23,28,9,'#513335',3);line(x+4,y+22,x+26,y+22,'#bb835a')
      }
      for(const x of [81,154,229]){chair(x,66);chair(x,171)}
      chair(444,140);chair(521,140);chair(479,67);
      for(const f of [office.table,office.desk]){
        const [x,y,w,h]=f;box(x-2,y+2,w+5,h+2,ink,2);wood(...f,true)
      }
      for(const x of [88,211]){box(x,117,24,32,'#fff3d4');box(x+3,121,18,14,'#547295');mug(x+32,135)}
      for(const x of [161,374,588]){
        const y=x===161?129:113;
        glow(x,y,69,'#ffec9388','#ffe47355');dot(x,y,15,'#ae6834');
        for(let i=0;i<12;i++)line(x,y,x+14*Math.cos(i*TAU/12),y+14*Math.sin(i*TAU/12),'#ffe7a2',2);
        dot(x,y,7,'#fff7c0')
      }
      box(410,105,49,26,ink,2);box(412,107,45,22,'#245274');
      word(434,118,7,'BUCHEN','#ffecae','Arial',41);
      box(463,112,23,13,'#fff4d7');box(511,106,43,9,ink,1);box(514,118,36,9,'#484042');mug(568,117);
      for(const [x,y] of [[612,70],[61,64],[609,222]]){
        dot(x,y,12,'#53312a');
        for(let j=0;j<9;j++)oval(x+11*Math.cos(j*2.1),y+12*Math.sin(j*2.1),6,9,j%2?'#477347':'#214d42')
      }
      wood(...office.rack);box(40,245,245,12,'#183b57');
      for(let i=0;i<12;i++){
        const x=45+i*20;box(x,226,16,19,ink);box(x+1,227,14,16,['#fc6f9e','#8163ca','#2d9ab4','#ffb254'][i%4]);
        dot(x+10,231,2.4,cream);line(x+3,240,x+12,240,cream,1)
      }
      word(161,251,9,'REISEPROSPEKTE',cream);
      box(364,241,104,20,'#214566');word(416,251,9,'AUSGANG ↓',cream);
      // Pinker Flamingo am Prospektregal.
      line(307,233,307,252,'#863452',2);line(312,233,323,241,'#863452',2);
      line(323,241,314,245,'#863452',2);oval(306,230,13,7,'#ef4478');
      g.beginPath();g.moveTo(316,229);g.bezierCurveTo(323,222,308,208,325,209);
      g.strokeStyle='#ff6594';g.lineWidth=4;g.stroke();dot(326,209,5,'#ff8dac');dot(327,208,1,ink);line(331,210,334,214,ink,3);
      return b
    }


    if(kebap){
      g.strokeStyle=ink;g.lineWidth=16;g.stroke(shop.plan);
      g.strokeStyle='#f0e2d0';g.lineWidth=9;g.stroke(shop.plan);
      // Warme Dielen innen, heller Terrassenboden mit anthrazitfarbenem Laufgang.
      g.save();g.clip(shop.plan);
      box(40,40,600,720,'#57473b');
      for(let y=222;y<760;y+=14)for(let x=40-random()*94;x<640;x+=95){
        const shade=y<495?pick(['#966d50','#85644e','#ad8461','#b49172']):pick(['#b9a489','#cfba9e','#ad9b85']);
        box(x,y,94.5,13.4,shade);
        for(let j=0;j<12;j++){
          const X=x+random()*59,Y=y+random()*13;
          line(X,Y,X+random()*35,Y+.2,j%2?'#49271833':'#fff4d936',.6)
        }
      }
      for(let y=496;y<760;y+=44)for(let x=534;x<640;x+=36){
        box(x,y,35.4,43.4,pick(['#292831','#34343a','#25262a']));
        line(x+3,y+8,x+32,y+13,'#fffaff25',.6)
      }
      g.restore();
      // Weiß gerahmte Glastür und weinrotes Ladenschild.
      g.save();g.translate(659,330);g.rotate(-Math.PI/2);
      box(-56,-21,112,42,'#f8f3e8');box(-52,-18,104,34,'#53626a');
      for(const x of [-29,29])box(x,-18,3,34,'#f8f3e8');
      line(-48,-14,-34,5,'#cdecf588',2);line(22,-6,22,6,'#fff6df',2);
      word(0,0,9,'AUSGANG', '#fff9e7','Arial',42);
      box(-54,21,108,18,'#641c29');word(0,30,11,'City Kebap Haus','#ffe5bb');
      g.restore();
      for(const x of [40,640]){
        for(const y of [230,399]){
          const h=y===230?41:92;
          box(x-4,y,8,h,'#603e6d');box(x-2,y,4,h,'#e27778');
          for(let j=8;j<h;j+=20)glow(x,y+j,27,'#ff838a60','#8760ff35')
        }
      }
      box(36,491,608,5,'#221f23');
      for(let x=40;x<640;x+=100){
        box(x,755,100,10,ink);box(x+2,757,96,6,'#b7d1d0');
        line(x+8,758,x+38,758,'#f3ffff',1.5);
        for(const y of [494,760]){
          dot(x+50,y,2,'#fff9ee');glow(x+50,y,38,'#fffce687','#ffeeb940')
        }
      }
      for(const x of [40,640])for(let y=496;y<760;y+=44){
        box(x-5,y,10,44,ink);box(x-3,y+2,6,40,'#aec3c3')
      }
      box(258,606,164,24,'#252328',3);word(340,618,15,'Wintergarten','#f8f1dc');
      for(const [x,y,w,h] of shop.benches){
        box(x-2,y+2,w+5,h+2,'#301d19',3);
        box(x,y,w,h,gradient(x,y,x+w,y,'#523326','#906349','#674633','#ac8160','#79523a'),3);
        for(let j=8;j<h-4;j+=13){
          line(x+1,y+j-6,x+11,y+j+6,'#41241899',.9);
          line(x+1,y+j+6,x+11,y+j-6,'#40241899',.9);
          dot(x+6,y+j,1.4,'#352118');dot(x+6,y+j-1,.6,'#e0b993')
        }
      }
      for(const [x,y,w,h] of shop.chairs){
        box(x,y,w,h,y<496?'#38231f':'#696568',3);
        box(x+2,y+2,w-5,h-4,y<496?'#ae876a':'#242326',2);
        if(y>=496)for(let j=4;j<h-2;j+=3)line(x+3,y+j,x+18,y+j,'#68605f',.8);
        box(x+w-4,y,4,h,ink,1)
      }
      for(const [x,y,w,h] of shop.tables){
        box(x-3,y+1,w+6,h+4,ink,2);
        if(y<496){
          wood(x,y,w,h,true);box(x,y,w,h,'#f7e5c595')
        }else{
          box(x,y,w,h,'#29282c');line(x+1,y+1,x+w-1,y+1,'#858186',1)
        }
        for(const dx of [18,29]){
          dot(x+dx,y+49,5,ink);dot(x+dx,y+48,4,'#c3c4bc');
          dot(x+dx,y+48,2.7,dx===18?'#f8efe2':'#433930')
        }
        if(random()<.7){dot(x+24,y+17,12,'#faf1ca');oval(x+24,y+17,10,6,'#b56329');line(x+18,y+16,x+30,y+16,'#82a738',3)}
      }
      // Natursteinakzent und Fernseher an der linken Wand.
      box(25,298,23,130,'#967a64');
      for(let i=0;i<60;i++)oval(30+random()*14,303+random()*120,4,5,pick(['#c3ac96','#ddcdbb','#ad9580']));
      box(22,333,28,55,ink,2);box(24,335,24,51,gradient(24,335,48,386,'#12253a','#71a1b9','#151826'));
      line(29,338,32,383,'#ddf5ff',1);
      box(40,40,600,102,'#c7b9aa');box(40,40,600,47,'#e7d8c5');
      box(164,42,308,40,'#641c29');word(318,61,24,'City Kebap Haus','#fff0d6');
      for(const [i,name] of ['DÖNER','PIZZA','GETRÄNKE'].entries()){
        const X=168+i*103;
        box(X,13,99,27,'#201e25',1);word(X+49,20,7,name,'#f2ca7e','Arial');
        for(let j=0;j<3;j++)for(const dx of [5,51]){
          line(X+dx,26+j*4,X+dx+28,26+j*4,'#aea8a5',1);
          line(X+dx+32,26+j*4,X+dx+39,26+j*4,'#d59d60',1)
        }
      }
      // Grill mit Spieß und glühender Steinofen.
      box(62,46,87,92,ink,4);box(69,52,73,80,'#77342a');
      for(let x=75;x<143;x+=14)line(x,56,x,128,'#ff8238',4);
      line(106,43,106,141,'#ddd7c0',4);
      for(let i=0;i<23;i++)oval(106,60+i*3,26-i*.65+random()*2,4,pick(['#b9602c','#88351d','#e4974b']));
      oval(106,57,27,6,'#d88742');dot(106,55,4,ink);glow(106,93,64,'#ffae6044','#ff762624');
      box(484,46,136,88,'#a0452d',6);
      for(let j=0;j<4;j++)for(let i=0;i<6;i++)box(486+i*22,48+j*21,20,19,pick(['#773329','#b45b34']),2);
      box(496,58,112,70,ink,18);box(502,65,100,57,'#70221a',14);
      for(let i=0;i<9;i++)oval(514+i*9,88,5,8+random()*12,i%2?'#ffc943':'#ff6823');
      oval(552,108,38,12,'#ffce70');for(let i=0;i<8;i++)dot(527+i*7,105+i%3*3,3,'#b33323');
      glow(552,98,78,'#ffcd6544','#ff752c33');
      box(...shop.counter,'#262427');box(44,146,452,63,'#adb5a7',3);
      for(const [i,col] of ['#75a837','#c53726','#d6b3d2','#ede8bd','#47834b','#f2ca63','#914426','#fff6cb'].entries()){
        const x=50+i*55;box(x,151,51,52,'#394348',4);box(x+3,154,45,46,col,3);
        for(let j=0;j<50;j++)oval(x+6+random()*39,158+random()*38,3,1.6,j%2?'#fff3bc66':'#441e2238')
      }
      box(44,146,452,63,'#a1e2f321');line(46,195,493,195,'#e6fffd99',3);
      for(const x of [48,268,491])line(x,146,x,209,'#d6dbd8',3);
      box(500,176,120,46,'#dedfdd',3);box(503,179,114,40,'#293948',2);
      shelf(504,186,112);word(560,214,9,'AYRAN  ·  WASSER','#c9fbff');
      return b
    }
    if(eiche){
      g.lineWidth=15;g.strokeStyle=ink;g.stroke(oak.plan);
      g.lineWidth=9;g.strokeStyle='#e7d4b8';g.stroke(oak.plan);
      g.save();g.clip(oak.plan);
      // Versetzte Dielen in Honig-, Nuss- und Graubraun.
      box(40,40,550,370,'#483426');
      for(let x=40;x<584;x+=13){
        for(let y=40-random()*95;y<410;y+=96){
          box(x,y,12.5,95.4,pick(['#936a46','#ab8057','#8d7259','#bf9565','#795c45','#a78865']));
          line(x+.6,y,x+.6,y+95,'#ffdea05e',.7);
          for(let j=0;j<14;j++){
            const X=x+1+random()*10,Y=y+random()*63;
            line(X,Y,X+random()*.7,Y+random()*32,j%3?'#3e221939':'#ffe6b54d',.5)
          }
        }
      }
      box(46,58,186,218,'#4e2f203b');
      box(227,224,26,52,brass);wood(230,224,20,52,true);
      g.restore();
      box(96,48,68,42,ink,3);box(99,51,62,36,'#943e22',2);
      word(130,69,9,'AUSGANG ↑',cream);
      word(138,208,12,'Vorraum',cream);
      box(50,130,178,53,'#552617',2);box(52,131,174,49,'#963e21',2);
      word(138,155,23,'KULT EICHE',cream,'Georgia',163);
      line(69,174,207,174,brass,2);
      box(373,27,96,23,'#8e391f',1);
      word(421,38,12,'Bitte lächeln','#ffe8c7','Georgia',88);
      shelf(251,49,74);
      wood(...oak.bar,true);line(369,42,369,191,brass,3);
      tap(350,100);mug(341,151);bottle(357,151,'#376339');
      box(...oak.bench,'#4b2319');
      const seatLeather=gradient(539,0,569,0,'#b75624','#ffb365','#ef903e','#bf5925');
      const backLeather=gradient(569,0,581,0,'#73311c','#fca54b','#d86a29','#82351e');
      for(let i=0;i<8;i++){
        const Y=43+i*45.5;
        box(539,Y,42,44,'#542316',4);box(540,Y+1,30,41,seatLeather,3);
        box(569,Y+1,12,42,backLeather,3);line(543,Y+2,566,Y+2,'#ffd397',.8)
      }
      for(const [x,y,w,h] of oak.tables){
        box(x-5,y+4,w+6,h+2,'#36201ca8',3);box(x-2,y,w+4,h,'#271d19',1);
        wood(x,y,w,h);box(x,y,w,h,'#271e19aa');
        box(x+10,y,w-20,h,'#eee1c6');
        for(const X of [x+12,x+14,x+w-14,x+w-12])line(X,y,X,y+h,'#b26b58',.7);
        ashtray(x+22,y+56);
        mug(x+34,y+33);bottle(x+12,y+88,'#43602f')
      }
      for(const f of oak.slots)slot(...f);
      box(253,350,112,17,dark,3);word(309,359,10,'EICHEN-TRIO',cream);
      g.save();g.translate(373,332);g.scale(2,2);cabinet(0,0,41,39);g.restore();
      box(380,311,68,17,dark,3);word(414,320,10,'E-DART',cream);
      for(const [x,y] of [[137,92],[350,115],[493,95],[493,245]])
        glow(x,y,83,'#ffde8644','#f39b3921');
      return b
    }
    // A glimpse of the two detached tables in the sketch, outside the playable contour.
    box(382,270,198,62,'#191821',3);
    for(let i=0;i<17;i++)for(let j=0;j<7;j++)
      box(384+i*11.4,272+j*8.15,10.64,7.36,pick(['#2c282c','#2b2627','#332e2b']));
    for(const x of [391,481]){
      box(x+3,305,89,20,ink,1);wood(x,302,89,19);line(x+1,311,x+88,311,dark);
      for(const X of [x+4,x+85])dot(X,307,1,brass)
    }
    box(382,269,198,64,'#14142349');
    // Terracotta squares and dark grout. All decoration is deterministic.
    g.save();g.translate(3,8);g.strokeStyle='#05060bcc';g.lineWidth=16;g.stroke(plan);g.restore();
    g.save();g.clip(plan);
    box(50,41,1010,260,'#422c28');
    for(let j=0;j<19;j++)for(let i=0;i<76;i++){
      const x=51+i*13.6,y=40+j*13.6;
      box(x,y,12.84,12.84,pick(['#945c3e','#a36a4a','#965f44','#ad7049','#9b6b51','#b57952','#985636','#93624b']),.81);
      line(x+.9,y+1,x+11.8,y+1,'#f3bf8559',.61);
      for(let k=0;k<6;k++)dot(x+1+random()*10.7,y+1+random()*10.7,.45,k%3?'#250f1323':'#f7d29a32');
    }
    box(50,37,1012,260,'#2012213b');
    for(const [x,y] of [[225,193],[452,162],[137,112],[863,176],[978,151],[686,235]])
      glow(x,y,155,'#ffca7954','#e7ae5d28');
    for(const [w,color] of [[39,'#1c11201c'],[24,'#1c112039'],[14,'#140c1840']]){
      g.strokeStyle=color;g.lineWidth=w;g.stroke(plan)
    }
    g.restore();
    for(const [w,t] of [[12,ink],[8,'#593322'],[4.4,'#814c30'],[1.2,'#d49156']]){
      g.strokeStyle=t;g.lineWidth=w;g.stroke(plan)
    }
    // Exposed cream plaster, low oak wall panels and dark beam ends.
    function wall(x,y,w){
      box(x,y-20,w,22,ink);box(x+1,y-17,w-2,15,'#baa37d');
      box(x,y-21,w,4,'#3a211b');box(x,y-3,w,6,dark);
      line(x,y-2,x+w,y-2,'#9b6138',1);
      const n=Math.ceil(w/59);
      for(let i=0;i<=n;i++){const X=x+i*w/n;box(X-2.4,y-22,5,26,ink);box(X-1.6,y-21,2.4,21,'#70442e')}
    }
    wall(55,53,516);wall(571,222,208);wall(779,42,277);
    for(const [x,y,w] of [[55,252,106],[229,252,342],[779,259,277]]){
      for(let i=0;i<w-9;i+=12){box(x+i,y-4,10,7,dark,1);box(x+i+1,y-2,8,2,'#865136')}
    }
    function sconce(x,y){
      box(x-1,y-8,2,9,ink);oval(x,y,5,4,brass);oval(x,y+1.3,4,3,'#fff2bb');
      glow(x,y+3,38,'#ffdd8cac','#fcae4853')
    }
    for(const x of [68,162,326,461,557])sconce(x,46);
    for(const x of [592,681,756])sconce(x,216);
    for(const x of [796,947,1038])sconce(x,34);
    for(const x of [604,669,739]){
      box(x-2,223,4,34,'#130e172b');line(x-1,223,x-1,257,'#ffe7a022',.9)
    }
    // Door mat and threshold.
    box(166,246,58,40,ink,2);box(168,248,54,36,'#373432');
    for(let j=0;j<12;j++)line(169,249+j*3,221,249+j*3,'#111720a0',1.23);
    word(195,262,6.7,'AUSGANG',cream,'Arial');word(195,274,10,'↓',cream);
    box(168,285,54,3,brass);line(170,285,220,285,cream,.8);
    glow(195,290,38,'#f7b25882','#f4ac5225');
    function bottle(x,y,col){
      box(x-1.6,y-6,3.2,6,ink,.7);box(x-1.28,y-5.8,2.52,5.5,col,.65);
      box(x-.59,y-8.3,1.18,3,col);box(x-.87,y-8.7,1.74,.72,brass);
      box(x-1.19,y-4.3,2.39,2.5,'#efd39f');line(x-.82,y-5.3,x-.82,y-.8,'#fffae277',.34)
    }
    function shelf(x,y,w){
      box(x-1,y-9,w+2,29,ink,1);box(x,y-8,w,25,'#4c2b21');
      const n=Math.floor(w/44);
      for(let j=0;j<n;j++){
        const X=x+j*w/n+1,W=w/n-2;
        box(X,y-6,W,21,gradient(0,y-6,0,y+14,'#335253','#67b3a5','#284144'));
        for(let i=0;i<5;i++)line(X+2+i*5,y+14,X+10+i*5,y-6,'#a8feff1b',2);
        for(let k=0;k<2;k++){
          for(let t=3;t<W-1;t+=5.2)bottle(X+t,y+3+k*10,pick(['#4d693a','#a34825','#398382','#803d28','#394636']));
          box(X,y+3+k*10,W,1.45,dark);box(X,y+3+k*10,W,.56,'#c7ece3')
        }
      }
      glow(x+w*.5,y+9,w*.51,'#48eefd42','#3ecbca2b')
    }
    function mug(x,y){
      dot(x+1.6,y+1.5,4.52,'#170d1759');dot(x,y,4.05,'#e3cf9d');dot(x,y,3.44,'#4e3422');
      dot(x+.21,y,2.97,'#f8e6bf');dot(x+.32,y+.07,2.39,'#d17b20');
      dot(x-.68,y-.49,1.02,'#fff6d8');oval(x+3.03,y,.63,1.3,'#fff4d29c')
    }
    function ashtray(x,y){
      dot(x+.92,y+1.05,4.8,'#1c112669');dot(x,y,4.35,'#c2b69a');dot(x,y,3.77,'#807265');dot(x,y,2.68,'#48382e');
      for(const i of [0,1.57,3.14,4.71])line(x+2.9*Math.cos(i),y+2.9*Math.sin(i),x+4.4*Math.cos(i),y+4.4*Math.sin(i),'#faf0ce',.88)
    }
    function stool(x,y){
      oval(x+2.1,y+4,10.26,9,'#190e19a8');dot(x,y,8.35,ink);dot(x,y,7.36,'#95877c');dot(x,y,6.41,'#382b2b');
      dot(x,y-1.66,9.12,ink);dot(x,y-2.51,8.37,'#704934');dot(x,y-3.42,8.12,'#0c201e');
      const tuft=g.createRadialGradient(x-3,y-7,.32,x,y-3.5,8);
      tuft.addColorStop(0,'#527569');tuft.addColorStop(.63,'#22453f');tuft.addColorStop(1,'#0b292a');
      dot(x,y-3.54,7.52,tuft);oval(x-2.31,y-7.38,3.23,.87,'#aadebd6b')
    }
    function panelFront(x,y,w){
      box(x,y,w,12,ink,1.7);
      const n=Math.ceil(w/14);
      for(let j=0;j<n;j++){
        const X=x+j*w/n,W=w/n;
        box(X+.63,y+.87,W-1.26,9.3,'#713e26');box(X+1.95,y+1.6,W-3.42,7.26,'#291517');
        box(X+2.6,y+2.2,W-4.75,5.9,'#4f2c21');line(X+1.2,y+2,X+1.2,y+9,'#be80526b',.67)
      }
      line(x,y+11,x+w,y+11,'#21161a',2.4);line(x+1,y+10,x+w-1,y+10,brass,.89)
    }
    function counter(x,y,w,h){
      box(x+1,y+2,w+3,h+4,'#140c17b0',3);panelFront(x,y+h-11,w);
      box(x-1.41,y-8.6,w+2.82,h-1,ink,2.56);
      wood(x-.2,y-7.51,w+.4,h-3.6,true);
      box(x-.25,y+h-12,w+.5,1.69,'#eabd7d',.5)
    }
    function tap(x,y){
      oval(x+1,y+3,11,3,'#43241f78');box(x-9,y-.89,18,2,ink);
      for(const i of [-6,0,6]){
        box(x+i-1.6,y-10,3.2,11,'#2c2525');box(x+i-.81,y-10,1.6,10,'#dab279');
        dot(x+i,y-9,3.1,ink);dot(x+i,y-9,2.31,i===0?'#b84224':'#f0d182')
      }
    }
    shelf(207,53,82);shelf(809,42,128);
    // Handwoven supporters' scarves in club colours.
    function scarf(x,y,w,name,base,trim,letter){
      const left=x-w/2;
      box(left-1,y-7,w+2,17,'#150f1699',1.5);
      box(left,y-8,w,16,base,1);
      for(const side of [-1,1]){
        const end=x+side*w/2;
        for(let i=0;i<8;i++)line(end,y-7+i*2,end+side*(2+i%3),y-6+i*2,i%2?trim:base,1.4);
        for(const offset of [2,6])box(end-side*offset-1,y-8,2,16,trim)
      }
      for(const d of [-6.4,6.4])line(left+1,y+d,left+w-1,y+d,trim,1.2);
      word(x,y+.4,7.8,name,letter,'Arial',w-19);
      for(let j=0;j<w;j+=2)line(left+j,y-7,left+j,y+7,'#fff6df15',.5)
    }
    scarf(112,42,82,'EINTRACHT FRANKFURT','#171419','#dc2739','#fff8e6');
    scarf(248,38,103,'KICKERS OFFENBACH','#bf2330','#fff3e5','#fff9ec');
    scarf(391,42,105,'WEST HAM UNITED','#782443','#92cfea','#ffeac7');
    scarf(508,42,78,'HOLSTEIN KIEL','#21458e','#ec4244','#fffafa');
    scarf(993,32,80,'BORUSSIA DORTMUND','#ffd02f','#17151a','#151414');
    scarf(873,26,100,'HAMBURGER SV','#0755a1','#fff','#fff');
    for(const x of [833,913]){
      g.save();g.translate(x,26);g.rotate(Math.PI/4);
      box(-3.3,-3.3,6.6,6.6,'#fff');box(-2.2,-2.2,4.4,4.4,ink);g.restore()
    }
    if(withGuests){
      drawCitizen(g,903,74,32,Math.PI,0,15,'#703f2e')
    }
    // A continuous U and a short straight counter with four upholstered seats each.
    counter(180,56,27,86);counter(289,56,27,86);counter(180,116,136,26);
    counter(...bars[3]);tap(232,122);tap(851,96);
    for(const [x,y] of [[194,83],[198,119],[265,117],[273,119],[802,92],[882,94],[924,94]])mug(x,y);
    for(const x of [295,936]){
      const y=x===295?112:87;
      box(x,y,15,12,ink,1.2);box(x+1,y+1,13,9,'#494144',1);box(x+2,y+2,10,3,'#a3d8b8');
      for(let j=0;j<4;j++)box(x+2+j*2.7,y+6,1.42,2,'#d6c6a9')
    }
    for(const [x,y] of [[195,64],[302,66],[216,115],[284,115],[824,88],[913,88]]){
      glow(x,y,49,'#ffd98991','#ffc05836');oval(x,y,4.24,2.12,'#ffeeb7')
    }
    // Pale timber wall tables, four small circular tops at the opposite wall.
    for(const [x,y,w,h] of woodTables){
      box(x+2,y+4,w+2,h,'#1c101999',3);box(x-1,y-4,w+2,h+4,ink,2.36);
      box(x,y-2,w,h,'#854831',2);wood(x,y-4,w,h-1,true);
      line(x+1.5,y-2,x+w-1.5,y-2,'#fae3b6',.81);ashtray(x+w*.5,y+h*.46);
      mug(x+13,y+h-13);mug(x+w-16,y+h-18)
    }
    for(const [x,y] of roundTables){
      oval(x+3,y+1,17,14.2,'#100d15a4');oval(x,y,16,13.21,ink);oval(x,y-1,15.2,13,'#774127');
      oval(x,y-3.16,15,13,gradient(x,y-16,x,y+9,'#ebc98e','#c38049'));
      ashtray(x+4,y-4);mug(x-6,y-4)
    }
    for(const p of seats)stool(...p);
    function slot(x,y,w,h){
      box(x,y,w,h,ink,1.2);box(x+2,y+1,w-4,h-3,'#713528',1);
      box(x+3,y+2,w-6,h*.61,'#191a28',1);
      for(let j=0;j<3;j++){
        const X=x+5+j*(w-8)/3;
        box(X,y+4,(w-12)/3,h*.61-3,'#e6be7a',.6);
        word(X+(w-12)/6,y+2+h*.31,eiche?12:6.56,eiche?'♣':'7','#be3b21','Arial')
      }
      for(let j=0;j<5;j++)dot(x+5+j*(w-10)/4,y+h-4,1.24,j===3?'#5ddaaa':'#f99434');
      glow(x+w*.5,y+h*.5,19,'#ff894538','#fb6c2214')
    }
    slot(...slots[0]);g.save();g.translate(571,188);g.rotate(Math.PI*.5);slot(0,0,36,21);g.restore();
    // The jukebox remains on the west wall. Peter's table is next to the slot machine.
    {
      const [x,y,w,h]=jukebox;
      box(x,y,w,h,ink,1.85);wood(x+1,y+1,w-2,h-2);
      for(let i=0;i<12;i++){
        const X=x+4+5*i;
        box(X,y+3,4,8,pick(['#ab8068','#b45e43','#d0b46a','#847d6b']),.5);box(X,y+5,4,1.91,'#eadcb9')
      }
      box(x+4,y+12,w-8,6,'#252128',1);line(x+9,y+15,x+19,y+15,'#c4ad71',1.23);
      box(x+w-14,y+13,7,3,'#90bd8b')
    }
    // Coin-op electronic dart cabinets, with alternating single, double and triple rings.
    for(const f of dartBoards)cabinet(...f);
    function cabinet(x,y,w,h){
      box(x-3,y+1,w+1,h,'#1c11209e',3);box(x,y-2,w,h+1,ink,1.9);
      box(x+1.54,y-.5,w-3,h-2.7,'#313043',1.42);box(x+3,y+1,6,h-6,'#15141c',1);
      const X=x+24,Y=y+17;
      dot(X,Y,15,ink);
      for(let j=0;j<20;j++){
        const a=(j-.5)*Math.PI/10-Math.PI/2;
        for(const [r,t] of [[13,j%2?'#c9493b':'#42a585'],[11.71,j%2?'#181621':'#e2cb92'],
          [8.52,j%2?'#c9493b':'#42a585'],[7.43,j%2?'#181621':'#e2cb92']]){
          g.beginPath();g.moveTo(X,Y);g.arc(X,Y,r,a,a+Math.PI/10);g.closePath();g.fillStyle=t;g.fill()
        }
      }
      dot(X,Y,2,'#21856a');dot(X,Y,1.01,'#f9594a');
      g.save();g.translate(x+6,y+14);g.rotate(-Math.PI/2);word(0,0,4.56,'501','#ff7155','monospace');g.restore();
      dot(x+6,y+27,1.45,'#96ede9');line(x+.53,y+3,x+.53,y+34,'#3fbace',.86);
      glow(x,y+21,28,'#42b9e632','#329fcb13')
    }
    for(const [x,y] of [[172,53],[363,63],[522,63],[420,246],[503,246],[814,46],[1020,68]])glow(x,y,57,'#ffe49356','#e9922f28');
    return b
  }
  // Guests enter through the vestibule and follow the aisle between the stools.
  const guestSeats=[0,1,2,3,4,5,6,7,10,11,12,13,14,15,16];
  const coats=['#954636','#546477','#805e39','#655278','#447163','#a66645','#3c4359'];
  const patrons=[];
  let changeIn=0,callIn=0,caller=null,callLeft=0;
  // Wege vom Eingang über die Bestellung bis zum Sitzplatz.
  oak.visitorSeats=[86,128,220,268].map(y=>[555,y]);
  shop.visitorSeats=shop.tables.map(([x,y])=>[x+70,y+23]);
  function routeTo(i,leaving=false){
    if(room!==raven){
      const [x,y]=room.visitorSeats[i];
      if(eiche)return [[130,70],[130,250],[417,250],...(leaving?[]:[[417,158],[391,158,3],[417,158],[417,250]]),
        [417,310],[526,310],[526,y],[x,y]];
      const lane=x+42;
      return [[663,330],[563,330],[563,252],...(leaving?[]:[[335,252,3]]), [lane,252],[lane,y],[x,y]]
    }
    const [x,y]=seats[i],route=[[195,268],[195,186]];
    if(i>=4&&i<=7)route.push([535,186],[535,237],[795,237],[x,182]);
    else route.push([x,186]);
    route.push([x,y]);return route
  }
  function arrive(seated){
    const available=(room===raven?guestSeats:room.visitorSeats.map((_,i)=>i)).filter(i=>!patrons.some(p=>p.seat===i));
    if(!available.length)return;
    const seat=available[Math.floor(Math.random()*available.length)],route=routeTo(seat);
    const [x,y]=seated?route[route.length-1]:route.shift();
    const id=11+Math.floor(Math.random()*58);
    patrons.push({id,seat,x,y,walking:seated?[]:route,leaving:false,face:0,step:0})
  }
  function fillRoom(){
    caller=null;callLeft=0;callIn=6+Math.random()*5;
    patrons.length=0;if(localRoom()||room===office||room===fuel)return;changeIn=10+Math.random()*9;
    if(room!==raven){
      for(let n=kebap?5:2;n>0;n--)arrive(true);
      arrive(false);changeIn=5;return
    }
    if(!city.people){
      for(const seat of [1,3]){
        const [x,y]=seats[seat];
        patrons.push({id:42+seat,seat,x,y,walking:[],face:0,step:0})
      }
    }else for(let n=2+Math.floor(Math.random()*4);n>0;n--)arrive(true)
  }
  function visit(dt){
    if(localRoom()){locals.visit(dt,room,seated);return}
    if(room===fuel||room===office||room===raven&&!city.people)return;
    changeIn-=dt;
    if(changeIn<=0&&!patrons.some(p=>p.walking.length)){
      changeIn=room===raven?13+10*Math.random():4+Math.random()*4;
      if(room!==raven?patrons.length<(kebap?6:3):patrons.length<2||(patrons.length<7&&Math.random()<.54))arrive(false);
      else{
        const p=patrons[Math.floor(Math.random()*patrons.length)];
        p.walking=routeTo(p.seat,true).reverse().slice(1);p.leaving=true
      }
    }
    for(let i=patrons.length-1;i>=0;i--){
      const p=patrons[i];
      if(!p.walking.length)continue;
      if(p.wait>0){p.wait-=dt;continue}
      const [x,y,pause]=p.walking[0],dx=x-p.x,dy=y-p.y,dist=Math.hypot(dx,dy),delta=dt*76;
      if(dist<=delta){
        p.x=x;p.y=y;p.walking.shift();
        if(pause){p.wait=pause;p.face=kebap?0:-Math.PI/2}
        if(p.leaving&&!p.walking.length)patrons.splice(i,1)
      }else{
        p.face=Math.atan2(dx,-dy);p.step+=dt*12;
        p.x+=dx*delta/dist;p.y+=dy*delta/dist
      }
    }
  }
  function drawPatrons(unit,centerX,centerY,top,roomH,compact){
    if(localRoom()){locals.cast(room,unit,centerX,centerY,roomH);return}
    const t=performance.now()/1000;
    for(const p of patrons){
      const moving=p.walking.length>0&&!(p.wait>0);
      const a=moving||p.wait>0?p.face:room!==raven?-Math.PI/2+.1*Math.sin(t+p.id):(p.seat>=14?Math.PI:0)+Math.sin(t*.92+p.id)*.16;
      drawCitizen(c,p.x,p.y,30,a,moving?p.step:0,p.id,coats[p.id%coats.length])
    }
    if((room===raven||eiche)&&!adventure.panel){
      if(callIn<=0){
        const choices=patrons.filter(p=>!p.walking.length&&Math.abs(p.x-centerX)*unit<W/2-24&&
          Math.abs(p.y-centerY)*unit<roomH/2-14);
        if(choices.length){
          caller=choices[Math.floor(Math.random()*choices.length)];
          callLeft=2.6;callIn=19+Math.random()*24
        }else callIn=1
      }
      if(callLeft>0&&caller&&patrons.includes(caller)&&!caller.walking.length){
        c.save();c.translate(caller.x,caller.y);c.scale(1/unit,1/unit);
        const label=eiche?'Dianaaaa!':'Marinaaaa!';
        c.font='italic 900 '+(compact?14:17)+'px system-ui';c.textAlign='center';c.textBaseline='middle';
        const w=c.measureText(label).width+22,screenX=W/2+(caller.x-centerX)*unit;
        const x=clamp(screenX,8+w/2,W-8-w/2)-screenX;
        const below=roomH/2+(caller.y-centerY)*unit<53+12*unit;
        const y=(below?1:-1)*(12*unit+26+Math.sin(t*7)*1.5);
        c.fillStyle='#fff4c9';c.strokeStyle='#291324';c.lineWidth=2.4;
        c.beginPath();c.roundRect(x-w/2,y-15,w,30,10);c.stroke();c.fill();
        const edge=y+(below?-14:14);
        c.beginPath();c.moveTo(-7,edge);c.lineTo(0,(below?1:-1)*12*unit);c.lineTo(7,edge);c.stroke();c.fill();
        c.fillStyle='#8c2330';c.fillText(label,x,y);c.restore()
      }
    }
    if(room===fuel){
      drawCitizen(c,111,144,35,Math.PI/2+.1*Math.sin(t),0,26,'#ce2923');
      oval(112,144,8,7,'#e42926');oval(119,144,4,6,'#ffd53d');return
    }
    if(room===office){
      const ink='#381625',gold='#ffbc35';
      c.save();c.translate(494,103);c.lineCap='round';
      function stroke(x,y,u,v,col,w){
        c.beginPath();c.moveTo(x,y);c.lineTo(u,v);c.strokeStyle=col;c.lineWidth=w;c.stroke()
      }
      oval(0,20,20,5,ink);oval(0,18,19,4,'#cb3341');
      oval(0,8,15,14,ink);oval(0,8,14,13,gold);
      for(const side of [-1,1]){
        const x=side*10;
        c.fillStyle=ink;c.beginPath();c.moveTo(x,-24);c.lineTo(x*1.52,-10);c.lineTo(x*.12,-12);c.fill();
        stroke(x,-20,x,-12,'#ff8360',4)
      }
      oval(0,-7,16,12,ink);oval(0,-7,15,11,'#ffd663');
      oval(0,-3,10,5,'#fff0bd');
      for(const side of [-1,1]){
        c.beginPath();c.arc(side*6,-7,2.4,Math.PI,2*Math.PI);c.strokeStyle=ink;c.lineWidth=1.5;c.stroke();
        for(const y of [-4,-1])stroke(side*9,y,side*14,y+1,ink,.8)
      }
      oval(0,-4,1.8,1.3,'#da4043');stroke(-10,4,10,4,'#d32732',3);
      oval(0,12,7,7,ink);oval(0,12,5.6,5.6,'#7b5541');
      for(const y of [9,12,15])stroke(-3,y,3,y,ink,1.6);
      c.save();c.translate(-12,10);c.rotate(-.43+.4*Math.sin(t*5));
      stroke(0,0,0,-18,ink,11);stroke(0,0,0,-18,gold,9);
      oval(0,-19,5.8,6.6,ink);oval(0,-19,4.8,5.6,'#fff0bd');oval(0,-19,2.6,2.4,'#ee8661');c.restore();
      if(adventure.travelOffice.speaking)for(const r of [20,25,30]){
        c.beginPath();c.arc(0,10,r+Math.sin(t*14)*2,-.37,.37);c.strokeStyle='#ffeca1';c.lineWidth=1.6;c.stroke()
      }
      c.restore();
      // Sprechblase in Bildschirmgröße, bei wenig Platz neben der Katze.
      const ax=W/2+(494-centerX)*unit,ay=top+roomH/2+(103-centerY)*unit;
      if(ax>0&&ax<W&&ay>top&&ay<top+roomH){
        c.save();c.translate(494,103);c.scale(1/unit,1/unit);
        const size=compact?12:15;
        c.font='italic 800 '+size+'px system-ui';
        const lines=['Willkommen im Selected Travel.','Schauen Sie sich die Prospekte an.'];
        const width=Math.min(W-24,Math.ceil(c.measureText(lines[1]).width)+30),h=size*2+24;
        const above=ay-top>h+29*unit+12;
        const left=clamp(ax-(above?width/2:width+25*unit),10,W-width-10)-ax;
        const y=above?-h-28*unit-10:top+3-ay;
        const tip=clamp(-left,24,width-24)+left;
        c.fillStyle='#fff2ca';c.strokeStyle='#27152b';c.lineWidth=2.5;
        c.beginPath();c.roundRect(left,y,width,h,14);c.stroke();c.fill();
        c.beginPath();
        if(above){
          c.moveTo(tip-11,y+h-1);c.lineTo(0,-24*unit);c.lineTo(tip+9,y+h-1)
        }else{
          c.moveTo(left+width-1,y+h/2-9);c.lineTo(-16*unit,-6*unit);c.lineTo(left+width-1,y+h/2+9)
        }
        c.stroke();c.fill();
        c.textAlign='center';c.textBaseline='middle';c.fillStyle='#301731';
        lines.forEach((line,i)=>c.fillText(line,left+width/2,y+10+size/2+i*(size+4),width-18));
        c.restore()
      }
      return
    }
    if(room!==raven){
      if(kebap){
        drawCitizen(c,335,116,34,Math.PI+.08*Math.sin(t),0,23,'#f8eaca');
        oval(335,111,8,6,'#352025');oval(335,108,8,3,'#d43729');
        tag('Mehmet',335,90,'#ffd77a')
      }
      for(const p of patrons)if(p.wait>0)tag(kebap?'Mit allem, bitte!':'Ein Bier, bitte!',p.x,p.y-22,'#fff3ba');
      return
    }
    function oval(x,y,w,h,color){
      c.beginPath();c.ellipse(x,y,w,h,0,0,TAU);c.fillStyle=color;c.fill()
    }
    rabenClub.cup.crowd(t,unit,tag);
    drawCitizen(c,251,96,34,Math.PI+.09*Math.sin(t),0,16,'#a33945');
    oval(251,100,7,6,'#562b23');oval(251,94,5,4,'#e69a54');
    oval(251,92,4.7,4.2,'#763e27');oval(249,91,2,1,'#b87140');
    const [x,y]=peter;
    drawCitizen(c,...enrico,33,1.94+.08*Math.sin(t),0,17,'#37558a');
    c.save();c.translate(x,y);c.rotate(Math.PI);c.translate(-x,-y);
    drawCitizen(c,x,y,32,.06*Math.sin(t*.6),0,34,'#366459');
    oval(x,y-5,6.6,5.2,'#d7cdb5');oval(x,y-7,4.6,3.8,'#d99d75');
    c.restore();
    if(unit<.68)return;
    function tag(name,X,Y,color){
      c.save();c.translate(X,Y);c.scale(1/unit,1/unit);
      c.font='800 11px system-ui';c.textAlign='center';c.textBaseline='middle';
      const width=c.measureText(name).width+14;
      c.fillStyle='#15141bea';c.fillRect(-width/2,-9,width,18);
      c.fillStyle=color;c.fillRect(-width/2,8,width,1.5);c.fillText(name,0,0);c.restore()
    }
    tag('Marina',251,72,'#ffc687');tag('Peter',x,y-19,'#aeecd7');tag('Enrico',enrico[0],enrico[1]-21,'#adceff')
  }
  function move(dt){
    visit(dt);
    if(room===raven||eiche){callIn-=dt;callLeft-=dt}
    if(sipTime>0&&(sipTime=Math.max(0,sipTime-dt))===0){
      needs.consume(drinkName,1/capacity);
      sips--;$('sip').disabled=false;$('sip').hidden=!sips;
      $('sip').textContent='Trinken · '+sips
    }
    glassButtons();
    const dx=Number(keys.has('d')||keys.has('arrowright'))-Number(keys.has('a')||keys.has('arrowleft'));
    const dy=Number(keys.has('s')||keys.has('arrowdown'))-Number(keys.has('w')||keys.has('arrowup'));
    let moved=false;
    if(dx||dy){
      if(seated){Object.assign(guest,seated.standing);seated=null}
      const k=dt*106/Math.hypot(dx,dy);
      // The corridor has a small step at the left jamb. Ease against the door
      // frame when moving horizontally, without passing through any furniture.
      let Y=guest.y+dy*k;
      if(room===raven&&dx&&!dy&&guest.x>531&&guest.x<805&&Math.abs(guest.y-237)<17)
        Y=guest.y+clamp(237-guest.y,-k,k);
      if(Y!==guest.y&&free(guest.x,Y)){guest.y=Y;moved=true}
      if(dx&&free(guest.x+dx*k,guest.y)){guest.x+=dx*k;moved=true}
      guest.face=Math.atan2(dx,-dy)
    }
    guest.walk=moved?guest.walk+dt*13:0;
    const blend=1-Math.exp(-dt*10);
    camX+=(guest.x-camX)*blend;camY+=(guest.y-camY)*blend
  }
  const prompts={exit:'Rausgehen',peter:'Mit Peter reden',marina:'Bei Marina bestellen',
    bar:'An der Theke bestellen',slots:'Raben-Trio spielen',dart:'501 gegen Enrico'};
  function nearestChair(){
    // Gäste nehmen den ersten Stuhl, der zweite bleibt für den Spieler frei.
    let best,distance=72;
    for(const [x,y] of shop.tables){
      const d=Math.hypot(guest.x-x-70,guest.y-y-71);
      if(d<distance){distance=d;best={x:x+70,y:y+71}}
    }
    return best
  }
  function interaction(){
    if(localRoom())return locals.interaction(room,guest.x,guest.y,seated);
    const {x,y}=guest;
    if(room===fuel){
      if(y>203&&x>390&&x<520)return 'exit';
      if(rectDist(x,y,fuel.counter)<49)return 'checkout';
      if(rectDist(x,y,fuel.shelves)<36)return 'shelf';
      return
    }
    if(room===office){
      if(y>219&&x>352&&x<480)return 'exit';
      if(rectDist(x,y,office.rack)<48)return 'prospects';
      if(rectDist(x,y,office.desk)<61)return x<462?'terminal':'dirk';
      return
    }
    if(room===raven&&x>153&&x<237&&y>215)return 'exit';
    if(kebap){
      if(x>620&&y>274&&y<386)return 'exit';
      if(seated)return adventure.tray.length?'meal':'stand';
      if(adventure.tray.length)return nearestChair()?'sit':'carry';
      if(rectDist(x,y,shop.counter)<52||rectDist(x,y,shop.fridge)<48)return 'kebap';
      return
    }
    if(eiche){
      if(x>87&&x<173&&y<102)return 'exit';
      const dart=rectDist(x,y,oak.dart),slot=Math.min(...oak.slots.map(f=>rectDist(x,y,f)));
      if(Math.min(dart,slot)<36)return dart<slot?'dart':'slots';
      if(rectDist(x,y,oak.bar)<48)return 'diana';
      return
    }
    const dPeter=Math.min(Math.hypot(x-peter[0],y-peter[1]),Math.hypot(x-peterTable[0],y-peterTable[1]));
    const dSlot=Math.min(...slots.map(b=>rectDist(x,y,b)));
    if(dPeter<36&&dPeter<=dSlot+6)return 'peter';
    if(x<571&&dSlot<34)return 'slots';
    const byBoard=dartBoards.some(b=>rectDist(x,y,b)<37);
    if(Math.hypot(x-enrico[0],y-enrico[1])<34||byBoard&&rabenClub.cup.running)return 'enrico';
    if(byBoard)return 'dart';
    if(rectDist(x,y,bars[3])<48)return 'bar';
    if(bars.slice(0,3).some(b=>rectDist(x,y,b)<52))return 'marina'
  }
  function actionKind(){
    const kind=interaction();if(kind==='enrico')return kind;
    if(room===raven&&!kind&&stickers.pubSticker(guest)>=0)return 'sticker';
    if(!document.body.classList.contains('phoneUI')||kind==='exit')return kind;
    if(drinkName&&nearestSurface(false))return sipTime>0?'busy':'put';
    if(!drinkName&&nearestSurface(true))return 'pick';
    return kind
  }
  function prompt(){
    const kind=actionKind();
    if(kind==='parcel')return 'DPD-Paket abholen';
    if(kind==='dine')return 'Hinsetzen · Bedienung rufen';
    if(kind==='waitress')return 'Bei der Bedienung bestellen';
    if(kind==='waiting')return 'Bedienung unterwegs';
    if(kind==='hiraBar')return 'Am Tresen bestellen';
    if(room===kiosk&&kind==='checkout')return 'Bei Buggy & Bagira einkaufen';
    if(kind==='sticker')return stickers.pubLabel(stickers.pubSticker(guest));
    if(kind==='put')return sips?'Glas abstellen':'Leeres Glas abstellen';
    if(kind==='pick')return 'Glas nehmen';
    if(eiche&&kind==='slots')return 'Eichen-Trio spielen';
    if(kind==='enrico')return rabenClub.cup.running?'Turnierbaum · Enrico':'Mit Enrico reden';
    if(eiche&&kind==='dart')return 'E-Dart · 501';
    if(kind==='sit')return 'An den Tisch setzen';
    if(kind==='stand')return 'Aufstehen';
    if(kind==='carry')return 'Tisch suchen';
    if(kind==='meal'){
      const name=adventure.tray[0];
      return name+(needs.isDrink(name)?' trinken':' essen')
    }
    if(kind==='checkout')return 'An der Kasse einkaufen';
    if(kind==='shelf')return 'Getränkeregal ansehen';
    if(kind==='terminal')return 'Buchungsterminal';
    if(kind==='dirk')return 'Winkekatze Dirk';
    if(kind==='prospects')return 'Reiseprospekte ansehen';
    if(kind==='kebap')return 'Bei Mehmet bestellen';
    if(kind==='diana')return 'Bei Diana bestellen';
    return prompts[kind]||''
  }
  function action(){
    const kind=actionKind();
    if(kind==='parcel')return locals.parcel();
    if(kind==='dine'){seated=locals.seat(guest)||null;return}
    if(kind==='waitress')return locals.order();
    if(kind==='waiting')return;
    if(kind==='hiraBar')return adventure.hiraCounter();
    if(room===kiosk&&kind==='checkout')return adventure.kioskCounter();
    if(localRoom()&&!kind)return say(room.title,room.hint);
    if(kind==='sticker')return stickers.pastePub(guest);
    if(kind==='busy')return;
    if(kind==='put'||kind==='pick')putGlass();
    else if(kind==='exit')exit();
    else if(kind==='peter')adventure.talkPeter();
    else if(kind==='enrico')adventure.enrico();
    else if(kind==='slots'||kind==='dart')adventure.play(kind);
    else if(kind==='sit'){
      const chair=nearestChair();
      seated={standing:{x:guest.x,y:guest.y}};
      Object.assign(guest,chair,{face:-Math.PI/2,walk:0});
      $('comic').hidden=true
    }
    else if(kind==='stand'){Object.assign(guest,seated.standing);seated=null}
    else if(kind==='meal')adventure.eatAtTable();
    else if(kind==='carry')say('TABLETT','Geh zu einem goldfarben markierten Stuhl und drücke Aktion.');
    else if(kind==='checkout')adventure.shellCounter();
    else if(kind==='shelf')say('GETRÄNKE','Wasser, Bier, Apfelwein und Spirituosen. Bezahlt wird links an der Kasse.');
    else if(room===fuel)say('SHELL SELECT','Links an der Kasse gibt’s das gleiche Sortiment wie am Kiosk.');
    else if(kind==='dirk')adventure.travelOffice.cat();
    else if(kind==='terminal')adventure.travelOffice.desk();
    else if(kind==='prospects')adventure.travelOffice.catalogue();
    else if(room===office)say('SELECTED TRAVEL','Prospekte beim Flamingo unten links · Buchungsterminal neben der Winkekatze')
    else if(kind==='kebap')adventure.kebapCounter();
    else if(kind)adventure.counter(kind==='marina');
    else if(kebap)say('CITY KEBAP HAUS','Bestell oben bei Mehmet. Unten geht’s in den Wintergarten.');
    else if(eiche)say('KULT EICHE','Diana ist am Tresen. Eichen-Trio und E-Dart findest du unten.')
    else say('ZUM RABEN','Peter sitzt links vom Ausgang am runden Tisch. Marina ist am Tresen, Enrico in der Dartstube.')
  }
  function draw(){
    const {origin,bounds,plan}=room;
    const touch=document.body.classList.contains('phoneUI'),wide=touch&&H<=540&&W>H;
    const phone=W<620,top=wide?54:phone?61:66,bottom=wide?100:touch?Math.min(H*.37,260):H<510?59:86;
    const roomH=Math.max(80,H-top-bottom),roomW=Math.max(120,W-16);
    // Keep the player between both thumbs, including at the ends of the room.
    const inset=wide?Math.min(190,W*.31):0;
    const fit=Math.min((roomW-inset*2)/bounds[0],roomH/bounds[1]);
    const marinaZoom=wide?clamp(roomH/235,.97,1.58):
      Math.min(3.2,Math.max(roomW/raven.bounds[0],Math.min(roomW/(phone?308:596),roomH/320)));
    const unit=overview?fit:(room===office||room===fuel)?Math.min(marinaZoom,Math.max(fit,roomH/280)):marinaZoom*(kebap ? .78 : eiche ? .9 : 1);
    const halfW=(roomW-inset*2)/(unit*2),halfH=roomH/(unit*2);
    const lookLeft=eiche&&!overview&&camX>372&&camX<456&&camY<204?Math.min(42,halfW*.32)*clamp((456-camX)/52,0,1)*clamp((204-camY)/40,0,1):0;
    const centerX=clamp(camX-lookLeft,origin[0]+halfW,origin[0]+bounds[0]-halfW);
    // An der Theke bleibt der Bereich hinter der Ausgabe im Bild.
    const lookUp=kebap&&!overview?Math.min(68,halfH*.38)*clamp((335-camY)/70,0,1):0;
    const centerY=clamp(camY-lookUp,origin[1]+halfH,origin[1]+bounds[1]-halfH);
    c.save();c.fillStyle='#100f15';c.fillRect(0,0,W,H);
    c.save();c.beginPath();c.rect(0,top-4,W,roomH+8);c.clip();
    c.translate(W/2-centerX*unit,top+roomH/2-centerY*unit);c.scale(unit,unit);
    c.imageSmoothingEnabled=true;
    c.drawImage(bg,...origin,...bounds);if(room===raven)stickers.drawPub();drawGlasses();if(room===hall||eiche)gamePhone.album.draw(eiche?'eiche':'hira');drawPatrons(unit,centerX,centerY,top,roomH,phone||wide);
    if(eiche){
      drawCitizen(c,302,119,34,Math.PI/2+.1*Math.sin(performance.now()/960),0,16,'#228674');
      c.fillStyle='#45241d';c.beginPath();c.arc(296,119,7,0,TAU);c.fill();
      c.fillStyle='#ffdb95';c.font='bold 11px system-ui';c.textAlign='center';c.fillText('Diana',300,96)
    }
    c.strokeStyle='#ffcb70';c.lineWidth=1.6/unit;
    c.beginPath();c.ellipse(guest.x,guest.y,14,12,0,0,TAU);c.stroke();
    drawCitizen(c,guest.x,guest.y,34,guest.face,guest.walk,8,'#e49838',false,true);
    if(kebap&&adventure.tray.length){
      c.save();
      if(!seated)for(const [x,y] of shop.tables){
        c.strokeStyle='#ffdf79';c.lineWidth=1.6/unit;
        c.beginPath();c.arc(x+70,y+71,13,0,TAU);c.stroke()
      }
      c.translate(guest.x-(seated?46:0),guest.y+(seated?0:12));
      c.fillStyle='#261622';c.fillRect(-18,-11,36,22);
      c.fillStyle='#b14832';c.fillRect(-16,-9,32,18);
      const dot=(x,r,color)=>{c.fillStyle=color;c.beginPath();c.arc(x,0,r,0,TAU);c.fill()};
      if(adventure.tray.some(n=>!needs.isDrink(n))){
        dot(-6,8,'#fff2cd');dot(-6,6,'#dd8c42');c.fillStyle='#659345';c.fillRect(-11,-1,10,2)
      }
      if(adventure.tray.some(needs.isDrink)){dot(9,5,'#438bc5');dot(9,3,'#fffde6')}
      c.restore()
    }
    if(drinkName)showGlass();
    needs.smokeArt(guest.x,guest.y,34,guest.face);
    c.restore();
    // Compact plan in the heading, with the player in gold.
    const label=room===kiosk?'Buggy & Bagira':room===hall?(guest.x<262?'Küche':guest.x<380?'Flur':'Schankraum'):room===fuel?'Tankstelle':room===office?'Reisebüro':kebap?(guest.y>=496?'Wintergarten':'Gastraum'):eiche?(guest.x<240?"Vorraum":"Schankraum"):guest.x<571?'Schankraum':guest.x<779?'Flur':'Dartstube';
    c.textBaseline='middle';c.textAlign='left';c.fillStyle='#ffcf80';c.font='bold 17px Georgia';
    c.fillText(roomName(),16,21);
    c.fillStyle='#e2d4be';c.font='700 11px system-ui';c.fillText(label+'  ·  '+cash+' €',16,42);
    const scale=localRoom() ? .09 : room===fuel ? .13 : room===office ? .105 : kebap ? .06:eiche ? .105:Math.min(.162,Math.max(.064,(W-190)/1030));
    const mx=phone?W-16-1001*scale:W/2-500*scale,my=phone?20:29;
    c.save();c.translate(room!==raven?(phone?W-74:W/2-33):mx-55*scale,room!==raven?4:my-145*scale);c.scale(scale,scale);
    c.fillStyle='#5e493a';c.fill(plan);c.lineWidth=1/scale;c.strokeStyle='#c39865';c.stroke(plan);
    c.fillStyle='#ffce62';c.beginPath();c.arc(guest.x,guest.y,3.54/scale,0,TAU);c.fill();c.restore();
    c.textAlign='right';c.fillStyle='#e5c7a6';c.font='600 11px system-ui';
    if(!touch)c.fillText((overview?'M · Nahansicht':'M · Grundriss')+'    Esc · Raus',W-16,phone?45:28);
    if(!touch&&!prompt()&&!adventure.panel){
      c.textAlign='center';c.font='600 12px system-ui';c.fillStyle='#dac9b3';
      c.fillText(localRoom()?room.hint:room===fuel?'← Kasse links   ·   Getränke oben   ·   Ausgang rechts unten':room===office?'← Prospekte beim Flamingo   ·   Terminal rechts oben   ·   Ausgang unten':kebap?'Theke oben   ·   Wintergarten unten   ·   Ausgang rechts':eiche?'Ausgang im Vorraum links   ·   Diana oben   ·   Automaten unten':guest.x<571?'Theke oben   ·   Zur Dartstube rechts unten →':guest.x<779?'← Schankraum     ·     Dartstube →':'← Zum Schankraum links unten',W/2,H-42,W-30)
    }
    c.restore();
    if(performance.now()>comicUntil)$('comic').hidden=true
  }
  $('sip').onclick=drink;$('glassDown').onclick=putGlass;
  return {cupMusic,get kiosk(){return room===kiosk},get hira(){return room===hall},get shell(){return room===fuel},get kebap(){return kebap},get eiche(){return eiche},enter,exit,move,action,prompt,draw,pour,get holding(){return sips>0},
    overview(){overview=!overview},ownStickerInfo(){return room===raven?stickers.ownPubLabel(guest):''},get albumPoint(){return room===hall||eiche?{room:eiche?'eiche':'hira',x:guest.x,y:guest.y}:null},get inside(){return inside}}
})();


// Saved meters. Zero has no movement, health or mission penalty.
const needs=(()=>{
  const drinks=[['Bier',3],['Apfelwein',4],['Vodka',4],['Jägermeister',4],['Kümmel',3],['Linie',4],['Wasser',2]];
  const shots=new Set(['Vodka','Jägermeister','Kümmel','Linie']);
  const isDrink=name=>name==='Ayran'||drinks.some(([label])=>name===label);
  const values=[90,88,0],minutes=[60,45,20],bars=[];
  let puff=0;
  for(const [i,name] of ['Hunger','Durst','Nikotin'].entries()){
    const row=document.createElement('span'),bar=document.createElement('i');
    row.textContent=name;row.append(bar);$('vitals').append(row);bars.push(bar)
  }
  function paint(){
    for(let i=0;i<bars.length;i++){
      const n=Math.round(values[i]);
      if(bars[i].dataset.value!==String(n)){
        bars[i].dataset.value=n;bars[i].style.setProperty('--level',n+'%');
        bars[i].parentNode.title=bars[i].parentNode.firstChild.textContent+' · '+n+' %'
      }
    }
  }
  function consume(name,fraction=1,meal=false){
    const i=name==='Zigaretten'?2:isDrink(name)?1:0;
    const gain=i===2?100:i===1?(shots.has(name)?12:40):meal?100:name==='Honig'?24:48;
    values[i]=Math.min(100,values[i]+gain*fraction);
    if(i===2)puff=5;
    paint()
  }
  function tick(dt){
    const visible=active&&!mapOpen&&!adventure.panel&&!controls.paused;
    if($('personal').hidden===visible)$('personal').hidden=!visible;
    if(!visible)return;
    for(let i=0;i<3;i++)values[i]=Math.max(0,values[i]-dt*100/(minutes[i]*60));
    puff=Math.max(0,puff-dt);paint()
  }
  function smokeArt(x,y,unit,face){
    if(!puff)return;
    const dx=x-unit*.33*Math.cos(face),dy=y-unit*.33*Math.sin(face);
    c.save();c.translate(dx,dy);c.scale(unit,unit);c.rotate(face);
    c.fillStyle='#ffecc9';c.fillRect(-.13,-.07,.15,.046);c.fillStyle='#fe7942';c.fillRect(-.15,-.07,.04,.05);
    c.translate(-.15,-.05);c.rotate(-face);
    for(let i=0;i<5;i++){
      const k=(5-puff+i*.23)%1;
      c.globalAlpha=(1-k)*.63;c.fillStyle='#e3ded2';c.beginPath();
      c.arc(Math.sin(6*k+i)*.075,-k*.68,.035+k*.09,0,Math.PI*2);c.fill()
    }
    c.restore()
  }
  paint();
  return {restore(saved){
    if(Array.isArray(saved))values.forEach((v,i)=>{if(Number.isFinite(saved[i]))values[i]=Math.max(0,Math.min(100,saved[i]))});
    paint()
  },level:i=>Math.round(values[i]),drinks,shots,isDrink,consume,tick,smokeArt,get smoking(){return puff>0}}
})();


// Selected Travel · Prospekte und kurze spielbare Reisen.
function selectedTravel({open,item,options,panel,info,inventory,shut}){
  const destinations=`Bielefeld|Entdecken Sie das Unentdeckbare|Eine Reise ins Ungewisse.|9
Erleben Sie eine der geheimnisvollsten Destinationen Europas. Seit Jahrzehnten diskutieren Wissenschaftler, Verschwörungstheoretiker und gelangweilte Büroangestellte über die tatsächliche Existenz dieser Stadt.
Schlendern Sie durch die möglicherweise vorhandene Altstadt, genießen Sie einen Kaffee in einem angeblich existierenden Café und entdecken Sie Sehenswürdigkeiten, von denen Ihnen zu Hause ohnehin niemand glauben wird.
Als besonderes Highlight erhalten Sie bei Ihrer Abreise ein offizielles Existenzzertifikat.
Unser Tipp: Buchen Sie ohne Reiserücktrittsversicherung. Eine Reise, die möglicherweise nie stattgefunden hat, kann auch nicht ausfallen.
Am Bahnhof fehlt das Ortsschild. Wie beweist du, dass du da warst?|Selfie machen|Auf dem Foto sieht man nur den Bahnsteig. Du warst wohl kurz weg.|Kaffee bestellen|Auf dem Kassenbon steht „Filiale unbekannt“.|Existenzzertifikat

Offenbach|Die Perle des Ostmaingebiets|Wo andere umkehren, beginnt Ihr Abenteuer.|6
Tauchen Sie ein in eine pulsierende Metropole voller kultureller Vielfalt, automobiltechnischer Meisterwerke und unvorhersehbarer Begegnungen.
Genießen Sie eine traditionelle Stadtrundfahrt im tiefergelegten BMW, entdecken Sie die internationale Gastronomie rund um den Marktplatz oder erleben Sie das faszinierende Nachtleben zwischen Wettbüro und Shisha-Bar.
Für Abenteuerlustige empfehlen wir einen geführten Spaziergang mit Frankfurt-Trikot.
Exklusivleistung: Bei erfolgreicher Rückkehr erhalten Sie eine Erinnerungsurkunde und eine Dose Äppler.
Der tiefergelegte BMW steht vor einer Bodenschwelle. Was jetzt?|Aussteigen|Mit 80 Kilo weniger schafft er es. Der Fahrer winkt dir aus der Ferne.|Zu Fuß weiter|Dein Frankfurt-Trikot sorgt für eine persönliche Stadtführung bis zur S-Bahn.|Erinnerungsurkunde

Wuppertal|Das Disneyland des öffentlichen Nahverkehrs|Schweben statt leben.|10
Warum mehrere Hundert Euro für einen Freizeitpark ausgeben, wenn Sie in Wuppertal bereits zum Preis eines Tagestickets über einen Fluss schweben können?
Erleben Sie rasante Kurven, spektakuläre Ausblicke auf Industriegebäude und das authentische Lebensgefühl eines Berufspendlers am Montagmorgen.
Nach einem aufregenden Tag in der Schwebebahn erwartet Sie eine romantische Wanderung über die zahlreichen Steigungen der Stadt, die selbst erfahrene Alpinisten an ihre Grenzen bringen.
Besonderheit: Die Hauptattraktion ist gleichzeitig Ihr Flughafentransfer, Ihre Stadtrundfahrt und Ihr Abendprogramm.
Vor dem Fenster zieht zum dritten Mal dieselbe Fabrik vorbei.|Sitzen bleiben|Der Fahrer kennt dich jetzt beim Vornamen. Morgen darfst du vorne sitzen.|Aussteigen|Die Treppe zum Hotel hat eine eigene Postleitzahl.|Entwertetes Schwebebahnticket

Saarland|Urlaub bei der Großfamilie|Ankommen als Fremder. Abreisen als Verwandter.|11
Entdecken Sie ein charmantes Bundesland, in dem persönliche Beziehungen noch einen ganz besonderen Stellenwert haben.
Die überschaubare Größe ermöglicht Ihnen, bereits nach einem Wochenende sämtliche Sehenswürdigkeiten, Einwohner und Grillplätze kennengelernt zu haben.
Lassen Sie sich bei einem traditionellen Schwenker in die Geheimnisse der saarländischen Lebenskunst einführen. Mit etwas Glück werden Sie bereits am zweiten Urlaubstag zu einer Familienfeier eingeladen, von der niemand genau weiß, warum sie stattfindet.
Premium-Angebot: Große Landesrundfahrt mit Mittagspause. Gesamtdauer 90 Minuten.
Am Schwenker drückt dir jemand eine Schürze in die Hand.|Grill übernehmen|Du bist jetzt für alle Geburtstage bis 2038 eingetragen.|Nach dem Gastgeber fragen|„Ei, du doch!“ Alle klatschen. Du hältst eine Rede.|Familienschürze

Dubai|Mehr Geld als Geschmack|Hier ist selbst die Bescheidenheit vergoldet.|24
Willkommen in der Stadt, in der natürliche Landschaften als unnötige Platzverschwendung gelten.
Entdecken Sie künstliche Inseln, gigantische Einkaufszentren, klimatisierte Bushaltestellen und beeindruckende Gebäude, deren einziger Zweck darin besteht, größer als andere beeindruckende Gebäude zu sein.
Genießen Sie einen Cappuccino mit Blattgold, während Ihr gemieteter Lamborghini im Stau steht und die Außentemperatur langsam den Schmelzpunkt Ihres Smartphones erreicht.
Unser Luxuspaket: Sie werden am Flughafen von einem Influencer abgeholt, der Ihnen innerhalb von 20 Minuten erklärt, wie Sie finanziell frei werden.
Dein Mietwagen steckt im Stau. Der Influencer filmt schon.|Fenster öffnen|Die Hitze klebt den Parkschein aufs Armaturenbrett. Jetzt ist er laminiert.|Bus nehmen|Die Haltestelle hat einen Concierge. Er parkt deinen Koffer.|Vergoldeter Kaffeelöffel

Ballermann|Die internationale Kulturhauptstadt|Tradition, Gemeinschaft und Gedächtnislücken.|16
Erleben Sie einen einzigartigen kulturellen Austausch unter der mediterranen Sonne Mallorcas.
Das abwechslungsreiche Tagesprogramm beginnt bereits morgens mit einem traditionellen Eimerfrühstück und führt Sie über musikalische Fortbildungen bis hin zu anspruchsvollen Gruppenaktivitäten an der Schinkenstraße.
Unsere erfahrenen Reiseleiter sorgen dafür, dass Sie jeden Abend zumindest das richtige Hotel erreichen. Zimmernummer und Etage liegen in Ihrer eigenen Verantwortung.
Im Reisepreis enthalten: Sonnenbrand, mindestens ein verlorener Flip-Flop und zahlreiche neue Bekanntschaften, an die Sie sich nicht erinnern können.
Deine Zimmerkarte öffnet nur den Getränkeautomaten.|Rezeption fragen|Das Hotel gehört dir gar nicht. Der Nachtportier kennt dich trotzdem.|Auf die Rückseite schauen|Da steht „Fundbüro Schwalbach“. Dirk hat mitgedacht.|Ein einzelner Flip-Flop

Slough|Die Malediven Großbritanniens|50 Shades of Grey – jetzt auch als Wettervorhersage.|13
Erleben Sie die unvergleichliche Schönheit englischer Gewerbegebiete und lassen Sie Ihren Blick über endlose Reihen historisch bedeutsamer Bürogebäude schweifen.
Das angenehme maritime Klima sorgt dafür, dass Ihre Kleidung niemals vollständig austrocknet.
Besuchen Sie traditionelle britische Supermärkte, probieren Sie die lokale Spezialität einer mikrowellengewärmten Fleischpastete und genießen Sie den Sonnenuntergang hinter einem Logistikzentrum.
Romantikpaket für Paare: Zwei Regenschirme, ein Fensterplatz im Bus und ein gemeinsamer Blick auf den Tesco-Parkplatz.
Die Sonne kommt für acht Sekunden raus.|Foto machen|Das Handy erkennt die Sonne als defekten Pixel.|Schirm schließen|Du stellst einen neuen örtlichen Trockenheitsrekord auf.|Nasser Regenschirm

Eisenhüttenstadt|Zurück in die Zukunft von 1974|Wo die Zeit aus Gründen der Effizienz stehen geblieben ist.|12
Entdecken Sie die zeitlose Eleganz sozialistischer Stadtplanung. Breite Straßen, geometrisch perfektionierte Wohnblöcke und beruhigend repetitive Fassaden schaffen eine Atmosphäre vollkommen vorhersehbarer Entspannung.
Unsere Unterkünfte überzeugen durch funktionale Einrichtung, großzügig bemessene Flure und einen beeindruckenden Ausblick auf weitere Unterkünfte.
Eine geführte Architekturwanderung vermittelt Ihnen, warum Individualität bei der Gestaltung von Gebäuden gelegentlich überschätzt wird.
All-inclusive-Paket: Brigadeabend, Soljanka und eine originalgetreue Warteschlange.
Vor Block 7 steht eine Schlange. Niemand weiß, wofür.|Anstellen|Nach einer Stunde bekommst du eine Nummer für Block 8.|Vorne fragen|Du wirst zum Schlangenbeauftragten gewählt.|Wartenummer 1974

Death Valley|Wellness am Limit|Entdecken Sie Ihren inneren Brathähnchenmodus.|20
Vergessen Sie überfüllte Wellnesshotels und teure Saunalandschaften. Im Death Valley genießen Sie eine natürliche Ganzkörpererwärmung unter freiem Himmel.
Die weitläufige Landschaft bietet absolute Ruhe, da sich selbst Tiere bei diesen Temperaturen lieber anderweitig beschäftigen.
Erleben Sie beeindruckende Salzflächen, endlose Straßen und eine vollkommen neue Wertschätzung für funktionierende Klimaanlagen.
Exklusives Wellnessprogramm: Jede Minute außerhalb des klimatisierten Reisebusses zählt als Saunaaufguss.
Für besonders spontane Gäste bieten wir eine Rückreise am selben Tag an.
Der Bus hält für die große Wellnesspause.|Eine Minute aussteigen|Der Reiseleiter wendet dich nach 30 Sekunden.|Im Bus bleiben|Du findest die letzte kühle Stelle Nordamerikas unter Sitz 14.|Saunadiplom

Castrop-Rauxel|Die Côte d’Azur des Ruhrgebiets|Mediterranes Lebensgefühl zwischen A42 und Trinkhalle.|10
Entdecken Sie einen der bestgehüteten touristischen Geheimtipps Nordrhein-Westfalens.
Flanieren Sie über malerische Kreisverkehre, genießen Sie internationale Spezialitäten mit Knoblauchsoße und erleben Sie die herzliche Gastfreundschaft der örtlichen Trinkhallenkultur.
Ehemalige Industrieanlagen bilden die perfekte Kulisse für romantische Urlaubsfotos, während der dezente Duft frisch zubereiteter Currywurst Ihre Sinne verwöhnt.
Unser Premium-Paket: Geführte Büdchentour mit Verkostung regionaler Dosengetränke und abschließendem Besuch einer exklusiven Spielhalle.
Die Büdchentour endet genau da, wo sie angefangen hat.|Nach der Route fragen|„Wir sind einmal um die Kühltruhe.“ Laut Schrittzähler stimmt das.|Currywurst bestellen|Der Wirt malt dir mit Soße die A42 auf den Teller.|Büdchenöffner

East London|Heimat der Hammers|Fußball ist Religion. Der Pub ist die Kirche.|15
Willkommen im Herzen des englischen Fußballs, wo Generationen von West-Ham-Anhängern gelernt haben, dass Hoffnung und Enttäuschung erstaunlich gut zusammenpassen.
Entdecken Sie traditionelle Backsteinsiedlungen, historische Pubs mit leicht klebrigen Fußböden und Einheimische, die Ihnen bereits nach dem ersten Pint erklären, warum West Ham eigentlich jedes Jahr um die Meisterschaft spielen müsste.
Singen Sie gemeinsam mit den Bewohnern, bewundern Sie die aufwendig gepflegte Fußballkultur und erleben Sie 90 Minuten zwischen grenzenlosem Optimismus und fundamentaler Lebenskrise.
Im Reisepreis enthalten:
• Traditionelles englisches Frühstück mit Bohnen.
• Einführung in den gepflegten Londoner Fußballwortschatz.
• Drei Stunden Diskussion über einen fragwürdigen Elfmeter.
• Ein emotionaler Zusammenbruch am Samstag.
• Neue Hoffnung am Sonntagmorgen.
Dresscode: Claret & Blue. Tottenham-Trikots werden ausdrücklich nicht empfohlen.
Nachspielzeit. Der ganze Pub schaut dich an. War das ein Elfmeter?|„Ganz klar!“|Sechs Leute nicken. Sieben holen ihre Handys für den Videobeweis.|„Nie im Leben!“|Du hast die Nachbesprechung eröffnet. Sie dauert bis Sonntag.|Schal in Claret & Blue

Kiel|Die Wiege des ewigen Lebens|Wo selbst die Jugend bereits im Ruhestand ist.|12
Entdecken Sie Deutschlands faszinierendste Seniorenmetropole, in der das biologische Alter offenbar nur eine unverbindliche Empfehlung darstellt.
Wissenschaftler vermuten, dass die Kombination aus salzhaltiger Ostseeluft, Fischbrötchen und konsequenter körperlicher Entschleunigung für die außergewöhnliche Lebenserwartung der Kieler Bevölkerung verantwortlich sein könnte.
Spazieren Sie entlang der Förde, beobachten Sie die örtlichen Nachwuchssenioren beim Nordic Walking und genießen Sie ab 14 Uhr das pulsierende Nachtleben der zahlreichen Kurcafés.
Wer unter 65 Jahre alt ist, gilt hier als aufstrebendes Nachwuchstalent und erhält gegebenenfalls noch einen Kinderteller.
Unsere Highlights:
• Ü80-Singles-Abend mit musikalischer Begleitung durch ein Akkordeon.
• Rollator-Rallye entlang der Kieler Förde.
• Geführte Besichtigung historischer Heizdecken.
• Traditionelles Abendessen um 16:30 Uhr.
• Exklusive Aftershowparty bis 19:15 Uhr.
Besonderheit: Für Gäste unter 70 Jahren ist die schriftliche Einverständniserklärung eines Erziehungsberechtigten erforderlich.
Um 19:14 Uhr bittet dich die Kapelle um einen letzten Wunsch.|Zugabe rufen|Der Akkordeonist schaut streng auf die Uhr und spielt einen einzigen Ton.|Zur Rallye anmelden|Du wirst in die Jugendklasse eingeteilt. Der jüngste Gegner ist 68.|Goldene Rollatorklingel`.split('\n\n').map((block,id)=>{
    const lines=block.split('\n'),[name,title,motto,price]=lines.shift().split('|');
    const [question,a,answerA,b,answerB,gift]=lines.pop().split('|');
    return {id,name,title,motto,price:+price,lines,question,choices:[[a,answerA],[b,answerB]],gift}
  });
  const seen=new Set(),passport=new Map();
  let selected=null;
  const phrase='Schauen Sie sich die Prospekte an.';
  const speaker=new Audio();speaker.preload='none';speaker.src='dirk-902c940e9afb.wav';
  speaker.volume=.75;
  function announce(){
    if(!speaker.paused)return;
    speaker.currentTime=0;speaker.play().catch(()=>{})
  }
  function cat(){
    announce();
    page('Dirk · Winkekatze','„'+phrase+'“');
    panel.classList.add('dirkTalk');
    if(!seen.size)$('closeCounter').hidden=true;
    item('Prospekte ansehen','→',catalogue,'special').focus({preventScroll:true});
    if(seen.size)item('Buchungsterminal öffnen','↗',desk)
  }
  function page(title,line){
    open('SELECTED TRAVEL  /  '+passport.size+' VON 12',title,line);
    panel.classList.add('travelStory')
  }
  function picture(host,d){
    const art=document.createElement('div');
    art.className='tripArt';art.setAttribute('aria-hidden','true');
    drawIntroArt(art,'trip'+d.id);
    art.innerHTML=art.innerHTML.replaceAll('comic','travel'+d.id+'comic');
    host.prepend(art)
  }
  function catalogue(){
    page('Fernwehregal','Prospekt öffnen, Ziel vormerken und am Terminal auf dem Schreibtisch buchen.');
    options.classList.add('travelGrid');
    for(const d of destinations){
      const btn=item(d.name,(passport.has(d)?'✓ ':'')+d.price+' €',()=>brochure(d));
      picture(btn,d)
    }
  }
  function brochure(d){
    seen.add(d);
    page(d.name,d.title);
    const paper=document.createElement('article');
    paper.className='travelPaper';picture(paper,d);
    for(const line of [d.motto,...d.lines]){
      const p=document.createElement('p');p.textContent=line;paper.append(p)
    }
    options.append(paper);
    item('Reiseziel vormerken',d.price+' €',()=>{
      selected=d;shut();say('SELECTED TRAVEL',d.name+' ist vorgemerkt. Am Terminal rechts oben buchen.')
    },'special');
    item('Alle Prospekte','↩',catalogue)
  }
  function pass(){
    page(passport.size===12?'Goldener Flamingo':'Flamingo-Reisepass','Ein Stempel je Reiseziel. Alle zwölf bringen dir den Goldenen Flamingo und 50 € Reisekasse.');
    const book=document.createElement('div');book.className='travelGrid';
    for(const d of destinations){
      const stamp=document.createElement('div');stamp.className='tripStamp';
      stamp.textContent=passport.has(d)?'🦩 '+d.name+' · '+d.gift:'○ '+d.name;
      if(passport.has(d))stamp.classList.add('visited');
      book.append(stamp)
    }
    options.append(book);item('Zum Buchungsterminal','↩',desk)
  }
  function desk(){
    if(!seen.size)return cat();
    page('Buchungsterminal','Reiseziel auswählen. Verpflegung inklusive. Für jedes neue Ziel gibt es einen Flamingo-Stempel.');
    for(const d of new Set([selected,...seen]))if(d)
      item((passport.has(d)?'✓ ':'')+d.name,d.price+' €',()=>offer(d),d===selected?'special':'');
    item('Flamingo-Reisepass',passport.size+' / 12',pass)
  }
  function offer(d){
    page(d.name,d.motto+' · '+d.price+' € inklusive Verpflegung und '+d.gift+'.');
    picture(options,d);
    if(cash>=d.price)item('Verbindlich buchen',d.price+' €',()=>{
      if(cash<d.price||!panel.open)return;
      cash-=d.price;
      const first=!passport.has(d);
      passport.set(d,d.gift);
      needs.consume('Reisemenü',1,true);needs.consume('Wasser',2.5);
      if(d.id===1)inventory.set('Apfelwein',(inventory.get('Apfelwein')||0)+1);
      const bonus=first&&passport.size===12;
      if(bonus)cash+=50;
      page(d.name,d.question);picture(options,d);
      for(const [choice,answer] of d.choices)item(choice,'→',()=>{
        page('Zurück in Schwalbach',answer);
        picture(options,d);
        const receipt=document.createElement('div');receipt.className='tripStamp visited';
        receipt.textContent='🦩 '+d.name+' · '+d.gift+(d.id===1?' · Äppler in der Tasche':'')+' · Hunger und Durst aufgefüllt'+(bonus?' · Goldener Flamingo +50 €':'');
        options.append(receipt);item('Reisepass ansehen',passport.size+' / 12',pass);item('Zurück ins Büro','✓',shut,'special')
      })
    },'special');
    else info.textContent+=' Dir fehlen '+(d.price-cash)+' €.';
    item('Zum Buchungsterminal','↩',desk)
  }
  return {catalogue,desk,cat,announce,phrase,get speaking(){return !speaker.paused},stop(){speaker.pause()}}
}



// Local, session-only economy. Prices, pay and penalties are game values.
const adventure=(()=>{
  const inventory=new Map([['Zigaretten',10]]),panel=$('counter'),options=$('choices'),title=$('counterTitle'),info=$('counterInfo');
  const snacks=[['Döner',7],['Dönerbox',6],['Cheeseburger',5],['Dönerpizza',9],['Ayran',2],['Wasser',2]];
  const pizza=[['Pizza Salami',9],['Pizza Schinken',9],['Nudeln',8]];
  const goods=[['Bier',3],['Vodka',14],['Jägermeister',16],['Apfelwein',4],['Zigaretten',8],['Wasser',2],['Kümmel',3],['Linie',4]];
  const menus={pizza,kebap:snacks,market:goods,
    forst:[['Diplomatenplatte',19],['Schnitzel',13],['Ćevapčići',12],...needs.drinks],
    hira:[['Handkäs',7],['Frankfurter Schnitzel',15],...needs.drinks]};
  const places=[];
  for(const [id,kind] of [['city','kebap'],['kiosk','kiosk'],['petro','pizza'],['raben','pub'],['forst','forst'],['eiche','eiche'],['reise','reise'],['shell','shell']]){
    const p=placesArt.entries.get(id);
    places.push({x:p.xy[0],y:p.xy[1],name:p.title,kind})
  }
  places.push({x:hallSite.entry[0],y:hallSite.entry[1],kind:'hira',name:'Hira · Historisches Rathaus'});
  const station=D.p.find(p=>p[4]===24536238);
  // Large stores often have their POI at the centre of a solid building.
  // Use the same accessible position for the map icon, travel and interaction.
  for(const p of D.p){
    if(p[1]!=='shop'||!(/^(PENNY|Aldi|REWE|Lidl|Nahkauf|Mis Supermarkt|Netto |Green Mart)/i.test(p[0])))continue;
    const point=safePoint(p[2],p[3]);
    if(Math.hypot(point.x-p[2],point.y-p[3])>99)continue;
    p[2]=point.x;p[3]=point.y;
    places.push({...point,kind:'market',name:p[0]})
  }
  const market=places.find(p=>p.name==='REWE')||places.find(p=>p.name.startsWith('PENNY'));
  if(market){
    placesArt.entries.set('markt',{title:'Supermarkt · '+market.name,xy:[market.x,market.y],scale:16});
    $('visitPlaces').add(new Option('Supermarkt · '+market.name,'markt'))
  }
  let ticket=false;
  function setText(el,t){if(el.textContent!==t)el.textContent=t}
  function wallet(){
    $('purse').textContent=cash+' €';
    if(!mission)setText($('missionHUD'),'FREIES SPIEL · '+cash+' €')
  }
  function shut(){
    if(ticket)return;
    entry?.remove();rabenClub.stop();if(panel.open)panel.close();
    keys.clear();document.activeElement?.blur();wallet();gamePhone.notifyJob()
  }
  function open(kicker,heading,message){
    panel.classList.remove('kebapStory','travelStory','dirkTalk');options.classList.remove('travelGrid');
    entry?.remove();rabenClub.stop();
    keys.clear();city.unhold();$('comic').hidden=true;
    options.replaceChildren();setText($('counterKind'),kicker);
    title.textContent=heading;info.textContent=message;
    $('closeCounter').hidden=ticket;
    $('counter').classList.toggle('arrested',ticket);
    wallet();if(!panel.open)panel.showModal();panel.scrollTop=0
  }
  function item(name,detail,run,kind=''){
    const b=document.createElement('button'),l=document.createElement('span'),r=document.createElement('strong');
    b.type='button';b.className=kind;l.textContent=name;r.textContent=detail;b.append(l,r);
    b.disabled=!run;if(run)b.onclick=run;
    options.append(b);return b
  }
  function take(name){
    const n=inventory.get(name)||0;
    if(n===0)return false;
    if(n===1)inventory.delete(name);else inventory.set(name,n-1);
    $('smoke').hidden=!inventory.has('Zigaretten');
    return true
  }
  function smoke(){
    if(!active||mapOpen||ticket||city.detained)return;
    if(needs.smoking){if(panel.open)info.textContent='Du rauchst gerade.';return}
    if(!take('Zigaretten')){say('TASCHE','Zigaretten gibt es am Kiosk oder im Supermarkt.');return}
    if(panel.open)shut();
    const before=needs.level(2);
    needs.consume('Zigaretten');consumption('Zigaretten',before);say('RAUCHPAUSE','Noch '+(inventory.get('Zigaretten')||0)+' Zigaretten in der Tasche.')
  }
  // A separate modal preserves the current shop, scroll position and Peter's story.
  const order=document.createElement('dialog');
  order.id='purchase';order.setAttribute('aria-labelledby','purchaseTitle');
  order.innerHTML='<div id="productArt" hidden></div><h2 id="purchaseTitle"></h2><p></p><div class="orderButtons"><button id="cancelOrder" autofocus>Abbrechen</button><button id="confirmOrder">Kaufen</button></div>';
  document.body.append(order);
  const art=$('productArt'),heading=$('purchaseTitle'),detail=order.querySelector('p');
  let receiptTimer;
  function dismiss(){
    clearTimeout(receiptTimer);order.classList.remove("consuming");order.close();art.replaceChildren();$('confirmOrder').onclick=null
  }
  $('cancelOrder').onclick=dismiss;
  order.oncancel=e=>{e.preventDefault();dismiss()};
  function consumption(name,before){
    const smoking=name==='Zigaretten',drink=needs.isDrink(name),level=needs.level(smoking?2:drink?1:0);
    order.classList.add('consuming');
    $('confirmOrder').hidden=true;$('cancelOrder').textContent='Weiter';
    heading.textContent=smoking?'Rauchpause':name;
    detail.textContent=(smoking?'Nikotin':drink?'Durst':'Hunger')+' · '+level+' %';
    order.style.setProperty('--from',before+'%');
    order.style.setProperty('--to',level+'%');
    drawIntroArt(art,name,!drink);art.hidden=false;
    order.showModal();order.scrollTop=0;
    receiptTimer=setTimeout(dismiss,2000)
  }
  function buy(name,cost,serve=false,marina=false){
    if(order.open)return;
    const pub=pubRoom.inside&&!pubRoom.shell&&!pubRoom.kiosk&&needs.isDrink(name);
    if(cash<cost){info.textContent='Dir fehlen '+(cost-cash)+' €.';return}
    if(pub&&pubRoom.holding){info.textContent='Trink erst aus oder stell dein Glas ab.';return}
    art.hidden=true;
    heading.textContent=name+' kaufen?';
    detail.textContent=cost+' € · Danach hast du noch '+(cash-cost)+' €.';
    $('cancelOrder').textContent='Abbrechen';
    const ok=$('confirmOrder');
    ok.hidden=false;ok.textContent='Kaufen · '+cost+' €';
    ok.onclick=()=>{
      if(!order.open||!panel.open||cash<cost)return;
      ok.onclick=null;

      completePurchase(name,cost,serve);
      if(marina&&name==='Apfelwein')gamePhone.finishJob('apple');

      ok.hidden=true;$('cancelOrder').textContent='Weiter';
      heading.textContent=name;
      detail.textContent=pub||serve?(needs.isDrink(name)?'Prost!':'Guten Appetit!'):'In deiner Tasche · '+inventory.get(name)+' × '+name;
      receiptTimer=setTimeout(dismiss,1800);
      drawIntroArt(art,name);art.hidden=false;order.scrollTop=0
    };
    order.showModal()
  }
  function completePurchase(name,cost,serve){
    if(cash<cost){info.textContent='Dir fehlen '+(cost-cash)+' €.';return}
    if(pubRoom.inside&&!pubRoom.shell&&!pubRoom.kiosk&&needs.isDrink(name)){
      if(pubRoom.holding){info.textContent='Trink erst aus oder stell dein Glas ab.';return}
      cash-=cost;shut();pubRoom.pour(name);return
    }
    cash-=cost;wallet();
    if(serve){
      needs.consume(name);
      info.textContent=name+(needs.isDrink(name)?' getrunken.':' gegessen.')+' · '+cash+' € übrig.';
      return
    }
    const count=(inventory.get(name)||0)+(name==='Zigaretten'?10:1);
    inventory.set(name,count);$('smoke').hidden=!inventory.has('Zigaretten');
    info.textContent=name+' gekauft. In deiner Tasche sind jetzt '+count+' × '+name+'.'
  }
  function talkPeter(){
    open('ZUM RABEN  /  PETERS PLATZ','Peter',rabenClub.story());
    rabenClub.portrait(title,true);
    item('Ein Glas Honig kaufen','5 €',()=>buy('Honig',5));
    item('Erzähl noch eine!','↻',()=>{info.textContent=rabenClub.story();panel.scrollTop=0},'special').focus({preventScroll:true});
    panel.scrollTop=0
  }
  function store(name,items,delivery=false,marina=false,serve=false){
    if(marina){
      open('ZUM RABEN  /  AM TRESEN','Marina','„Gude! Was darf’s sein?“ Du trinkst direkt aus dem Glas. Kurze sind ein Schluck.');
      rabenClub.portrait(title)
    }else if(pubRoom.eiche)open('KULT EICHE  /  AM TRESEN','Diana','„Gude! Was darf ich dir einschenken?“');

    else if(pubRoom.kiosk)open('SCHWALBACHER KIOSK','Buggy & Bagira','„Namaste! Was darf’s sein?“ Deine Einkäufe kommen in die Tasche.');
    else if(pubRoom.hira)open('HISTORISCHES RATHAUS','Am Tresen','Hier direkt bestellen oder am Tisch bedienen lassen.');
    else if(pubRoom.shell)open('SHELL SELECT  /  WESTRING','Kasse','Was darf’s sein? Deine Einkäufe kommen in die Tasche.');
    else if(pubRoom.inside)open('ZUM RABEN  /  DARTSTUBE',name,'Getränke gibt’s direkt im Glas. Kurze sind ein Schluck.');

    else if(serve)open('SPEISEKARTE',name,'Gerichte und Getränke werden direkt am Tisch serviert.');
    else open(delivery?'PIZZERIA  /  THEKE':'BESTELLUNG',name,'Wähle einen Artikel und bestätige den Kauf. Alle Preise sind Spielpreise.');
    if(delivery)item('Pizza ausliefern','Auftrag  ↗',()=>{shut();dispatch('pizza')},'special');
    for(const [label,cost] of items){
      const suffix=label==='Zigaretten'?' · 10 Stück':needs.shots.has(label)&&(serve||(pubRoom.inside&&!pubRoom.shell&&!pubRoom.kiosk)||['Kümmel','Linie'].includes(label))?' · 2 cl':
        pubRoom.inside&&!pubRoom.shell&&!pubRoom.kiosk&&needs.isDrink(label)?' · Glas':'';
      item(label+suffix,cost+' €',()=>buy(label,cost,serve,marina),pubRoom.inside&&!pubRoom.shell&&!pubRoom.kiosk&&label==='Apfelwein'?'special':'')
    }
    item('Tasche öffnen','I',bag,'subtle')
  }
  const tray=[];
  function packTray(){
    for(const name of tray)inventory.set(name,(inventory.get(name)||0)+1);
    tray.length=0
  }
  function kebapFrame(heading,line,scenes=[]){
    open('CITY KEBAP HAUS',heading,line);
    panel.classList.add('kebapStory');
    const strip=document.createElement('div');strip.className='kebapFrames';
    for(const [i,scene] of ['mehmet',...scenes].entries()){
      const frame=document.createElement('div');
      drawIntroArt(frame,scene);
      frame.innerHTML=frame.innerHTML.replaceAll('comic','kebap'+i+'comic');
      strip.append(frame)
    }
    options.append(strip)
  }
  function hiraOrder(deliver){
    const cart=[];
    function menu(){
      const total=cart.reduce((sum,row)=>sum+row[1],0);
      open('HISTORISCHES RATHAUS · AM TISCH','Bedienung',
        cart.length?cart.map(r=>r[0]).join(' · ')+' — '+total+' €':'„Gude! Was darf ich Ihnen bringen?“');
      if(cart.length){
        item(total>cash?'Nicht genug Geld':'Bestellung aufgeben',total+' €',total>cash?null:()=>{
          if(!panel.open||cash<total||tray.length)return;
          cash-=total;tray.push(...cart.map(r=>r[0]));shut();deliver()
        },'special');
        item('Letzte Auswahl entfernen','−',()=>{cart.pop();menu()},'subtle')
      }
      for(const row of menus.hira)item(row[0],row[1]+' €',()=>{cart.push(row);menu()})
    }
    menu()
  }
  function kebapCounter(){
    if(tray.length){say('MEHMET','Dein Tablett ist noch voll. Such dir einen Platz am Tisch.');return}
    let here=false,paid=false;
    const cart=[];
    function start(){
      cart.length=0;
      kebapFrame('Mehmet','„Gude! Zum Mitnehmen oder hier essen?“',['Döner']);
      item('Hier essen','Tablett',()=>{here=true;food()},'special');
      item('Zum Mitnehmen','Tasche',()=>{here=false;food()})
    }
    function food(){
      kebapFrame('Mehmet','„Was darf’s für dich sein?“',['Dönerbox','Dönerpizza']);
      for(const row of snacks)if(!needs.isDrink(row[0]))
        item(row[0],row[1]+' €',()=>{cart.push(row);drinks()});
      item('Nur ein Getränk','→',drinks);
      item('Zurück','↶',start,'subtle')
    }
    function drinks(){
      kebapFrame('Mehmet','„Darf’s noch was zu trinken sein?“',['Ayran','Wasser']);
      for(const row of snacks)if(needs.isDrink(row[0]))
        item(row[0],row[1]+' €',()=>{cart.push(row);checkout()});
      if(cart.length)item('Nein, danke','→',checkout);
      item('Neu wählen','↶',start,'subtle')
    }
    function checkout(){
      const total=cart.reduce((sum,row)=>sum+row[1],0);
      const names=cart.map(row=>row[0]);
      kebapFrame(here?'Hier essen':'Zum Mitnehmen',names.join(' + ')+' · „Das macht '+total+' €. Passt das so?“',names.slice(-2));
      if(total<=cash)item('Bezahlen',total+' €',()=>{
        if(paid||cash<total)return;
        paid=true;cash-=total;tray.push(...names);
        if(!here)packTray();
        kebapFrame('Mehmet',here?'„Hier ist dein Tablett! Geh an einen Tisch und setz dich mit Aktion hin.“':'„Alles eingepackt. Lass es dir schmecken!“',here?names.slice(-2):['bag']);
        item(here?'Platz suchen':'Mitnehmen','→',shut,'special')
      },'special');
      else info.textContent+=' Dir fehlen '+(total-cash)+' €.';
      item('Noch etwas bestellen','+',food);
      item('Letzten Artikel entfernen','−',()=>{cart.pop();if(cart.length)checkout();else food()},'subtle');
      item('Neu wählen','↶',start,'subtle')
    }
    start()
  }
  function eatAtTable(){
    const name=tray.shift();
    if(!name)return;
    const drink=needs.isDrink(name),before=needs.level(drink?1:0);
    needs.consume(name,1,true);
    consumption(name,before)
  }
  function bag(){
    if(!active||mapOpen||ticket)return;
    const count=[...inventory.values()].reduce((a,b)=>a+b,0);
    open('INVENTAR', 'Deine Tasche',count?count+' Artikel · Wähle aus, was du verwenden möchtest.':'Die Tasche ist leer. Vorräte gibt es am Kiosk oder im Supermarkt, Honig bei Peter.');
    const meters=document.createElement('div');meters.className='bagMeters';
    for(const bar of $('vitals').querySelectorAll('span')){
      const summary=document.createElement('span');
      summary.textContent=bar.firstChild.textContent+' '+bar.lastChild.dataset.value+' %';
      meters.append(summary)
    }
    options.append(meters);
    for(const [name,n] of inventory){
      const label=name==='Zigaretten'?'Zigaretten · Rauchen':name+(needs.isDrink(name)?' trinken':' essen');
      item(label,n+' ×',()=>{
        if(name==='Zigaretten'){smoke();return}
        if(!take(name))return;
        const before=needs.level(0);
        needs.consume(name,1,true);bag();
        if(!needs.isDrink(name))consumption(name,before);
        info.textContent=name+(needs.isDrink(name)?' getrunken.':' gegessen.')+' Noch '+(n-1)+' in der Tasche.'
      })
    }
    if(mission)item('Auftrag abbrechen','Ohne Lohn',()=>{end();shut()},'danger');
    if(pubRoom.inside)item('Zum Ausgang','↘',()=>{shut();pubRoom.exit()});
    item('Zurück ins Spiel','Esc',shut,'subtle')
  }
  function end(){
    mission=null;wallet();city.updatePanel()
  }
  function arrest(charge){
    ticket=true;end();
    const fine=Math.min(cash,25);cash-=fine;wallet();
    open('POLIZEI  /  VORGANG 27-B','Festgesetzt',charge+'. Der laufende Auftrag endet. Du wirst an der Wache in Eschborn entlassen und bekommst deinen Startwagen zurück.');
    item('Geldstrafe','−'+fine+' €',null,'danger');
    item('Restguthaben',cash+' €',null);
    item('An der Wache weiter','Freilassung  →',()=>{
      ticket=false;shut();target=null;$('target').hidden=true;
      car={model:'vw'};teleport(...(station?[station[2],station[3]]:D.spawn));
      say('WIEDER FREI','Dein Wagen steht in der Nähe. Der Durchschlag der Verwarnung folgt per Fax.')
    },'special')
  }
  function dispatch(type){
    if(mission||city.wanted)return;
    const taxi=type==='taxi';
    const dest=city.routeStop(taxi?46:95,taxi?191:340)||city.routeStop(28,450);
    if(!dest){say('FUNK','Kein erreichbarer Haltepunkt. Versuch es von der nächsten Straße aus.');return}
    mission={...dest,type,pickup:taxi};
    city.updatePanel();
    say(taxi?'TAXI · ABHOLUNG':'PIZZA PETRO',taxi?'Hol den Fahrgast an der Straße „'+dest.street+'“ ab. Anhalten und E drücken.':'Lieferung nach „'+dest.street+'“. Am gelben Punkt E drücken. Du kannst zu Fuß oder mit einem Auto liefern.')
  }
  function progress(){
    if(!mission)return;
    if(mission.type==='schaff')return gamePhone.business.progress();
    if(!mission.type){formAction();city.updatePanel();return}
    const d=Math.hypot(pos.x-mission.x,pos.y-mission.y),taxi=mission.type==='taxi';
    if(taxi&&(!driving||car.model!=='taxi')){say('TAXI','Steig wieder in dein Taxi ein.');return}
    if(d>8.5){say(taxi?'TAXIFUNK':'LIEFERUNG',mission.street+' · '+Math.round(d)+' m. Den Auftrag kannst du über I abbrechen.');return}
    if(Math.abs(carSpeed)>1.4){say('HALTEPUNKT','Halte an und drücke E. Die Leertaste bremst.');return}
    if(mission.pickup){
      const dest=city.routeStop(119,375)||city.routeStop(42,500);
      if(!dest){say('TAXIFUNK','Kein Ziel frei. Versuche es erneut oder brich über I ab.');return}
      mission={...dest,type:'taxi',pickup:false};
      say('FAHRGAST','Bitte zur Straße „'+dest.street+'“. Am Ziel anhalten und E drücken.');return
    }
    const pay=(taxi?20:12)+Math.round(mission.d/(taxi?10:17));
    cash+=pay;end();
    say(taxi?'FAHRT ABGESCHLOSSEN':'PIZZA GELIEFERT','+'+pay+' € · '+(taxi?'Mit E nimmst du die nächste Fahrt an.':'Weitere Lieferungen gibt es bei Pizza Petro.'))
  }
  const welcome=document.createElement('dialog');
  welcome.id='travelWelcome';welcome.setAttribute('aria-label','Willkommen bei Selected Travel');
  document.body.append(welcome);
  welcome.onclick=()=>welcome.close();
  welcome.onclose=()=>{welcome.replaceChildren();keys.clear()};
  let entry;
  function dismissEntry(){entry?.remove();entry=null}
  function entryComic(p,host){
    entry?.remove();
    const [scene,line]=({
      kiosk:['bag','Buggy & Bagira · „Namaste! Pakete rechts!“'],
      shell:['bag','„Gude! Die Kasse ist links.“'],
      reise:['luckyCat','Dirk · „'+travelOffice.phrase+'“'],
      pub:['marina','Marina: „Gude!“'],eiche:['diana','Diana: „Was darf’s sein?“'],
      kebap:['mehmet','Mehmet: „Mit allem?“'],pizza:['pizza','Frisch aus dem Ofen!'],
      hira:['Handkäs','Handkäs mit Musik!'],forst:['Schnitzel','Guten Appetit!']
    })[p.kind]||['bag','Was fehlt noch?'];
    const strip=entry=document.createElement('div'),caption=document.createElement('strong');
    strip.className='entryStrip';strip.setAttribute('aria-hidden','true');
    drawIntroArt(strip,scene);strip.innerHTML=strip.innerHTML.replaceAll('comic','entryComic');
    caption.textContent=p.name;const bubble=document.createElement('em');bubble.textContent=line;
    caption.append(bubble);strip.append(caption);host.append(strip);
    if(p.kind==='reise'){
      travelOffice.announce();strip.removeAttribute('aria-hidden');
      const next=document.createElement('button');next.textContent='Weiter ›';
      caption.append(next);welcome.replaceChildren(strip);welcome.showModal();next.focus();return
    }
    // Über Canvas und modalen Ladenmenüs, ohne Tastatur- oder Touchfokus.
    if(strip.showPopover){
      strip.popover='manual';
      try{strip.showPopover()}catch{strip.removeAttribute('popover')}
    }
    requestAnimationFrame(()=>requestAnimationFrame(()=>{
      if(!strip.isConnected)return;
      strip.classList.add('arriving');
      setTimeout(()=>strip.remove(),4400)
    }));

  }
  function spot(){
    return places.find(p=>Math.hypot(pos.x-p.x,pos.y-p.y)<((p.kind==='market'||p.kind==='kiosk')?6:5.25))
  }
  function action(){
    if(!active||mapOpen||panel.open||city.detained)return;
    if(gamePhone.album.collect()){wallet();return}
    if(pubRoom.inside){pubRoom.action();return}
    if(city.wanted){say('FAHNDUNG','Schüttle erst die Streifen ab.');return}
    if(mission){progress();return}
    if(gamePhone.dating.hint()){gamePhone.dating.meet();return}
    if(driving&&car.model==='taxi'){dispatch('taxi');return}
    const patch=stickers.close();if(patch){stickers.paste(patch);return}
    const p=spot();
    if(!p){
      if(document.body.classList.contains('phoneUI')){
        say('AKTION',driving?'Halte bei einem Ziel an und steig aus.':'Geh an einen Eingang oder einen Aufkleber. Der Vereinszähler zeigt alle Stellen.');
        return
      }
      formAction();city.updatePanel();return
    }
    if(driving){say(p.name,document.body.classList.contains('phoneUI')?'Steig aus und tippe dann auf Aktion.':'Steig mit F aus und drücke dann E.');return}
    if(['pub','eiche','kebap','reise','shell','kiosk','hira'].includes(p.kind)){
      pubRoom.enter(p.kind);entryComic(p,document.body);return
    }
    store(p.name,menus[p.kind],p.kind==='pizza',false,p.kind==='hira'||p.kind==='forst');entryComic(p,panel)
  }
  function hint(){
    const el=$('actHint');
    if(!active||mapOpen||panel.open||city.wanted||city.armed){el.hidden=true;return}
    const p=spot();
    let t='';
    if(gamePhone.album.near()>=0)t='Goldene Karte einsammeln';
    else if(pubRoom.inside)t=pubRoom.prompt();
    else if(mission?.type==='schaff'){
      if(Math.hypot(pos.x-mission.x,pos.y-mission.y)<=5)t=driving&&Math.abs(carSpeed)>1.4?'Anhalten':mission.pickup?'Bei '+mission.job.sender+' abholen':'An '+mission.job.recipient+' übergeben'
    }
    else if(mission&&Math.hypot(pos.x-mission.x,pos.y-mission.y)<(mission.type?8.5:6))t=mission.type==='taxi'?(mission.pickup?'Gast aufnehmen':'Gast absetzen'):mission.type==='pizza'?'Pizza abgeben':'Formular abgeben';
    else if(mission)t='';
    else if(gamePhone.dating.hint())t=gamePhone.dating.hint();
    else if(driving&&car.model==='taxi')t='Taxifahrt annehmen';
    else if(!(t=stickers.nearbyLabel())&&p&&!driving)t=p.kind==='kiosk'?'Schwalbacher Kiosk betreten':p.kind==='hira'?'Historisches Rathaus betreten':p.kind==='shell'?'Shell Select betreten':p.kind==='reise'?'Selected Travel betreten':p.kind==='pub'?'Zum Raben betreten':p.kind==='eiche'?'Kult Eiche betreten':p.kind==='kebap'?'City Kebap Haus betreten':p.name+(p.kind==='market'?' · Einkaufen':' · Bestellen');
    if(!t){
      const info=pubRoom.inside?pubRoom.ownStickerInfo():stickers.ownLabel();
      if(info){el.hidden=false;setText(el,info);return}
    }
    el.hidden=!t;if(t)setText(el,(document.body.classList.contains('phoneUI')?'Aktion · ':'E · ')+t)
  }
  function draw(){
    hint();gamePhone.dating.draw();
    if(!mission)return;
    const dx=mission.x-pos.x,dy=mission.y-pos.y,d=Math.hypot(dx,dy);
    if(mission.type==='schaff')gamePhone.business.draw();
    const name=mission.type==='schaff'?(mission.pickup?'ABHOLEN':'BRINGEN'):mission.type==='taxi'?(mission.pickup?'ABHOLUNG':'TAXI'):mission.type==='pizza'?'LIEFERUNG':'FORMULAR 27B';
    setText($('missionHUD'),name+' · '+(mission.street?mission.street+' · ':'')+Math.round(d)+' m · '+cash+' €');
    const x=sx(mission.x),y=sy(mission.y);
    if(mission.type==='taxi'&&mission.pickup&&city.people&&d<70)drawCitizen(c,x+zoom*.44,y,Math.max(11,zoom*1.41),mission.a,0,9,'#dc8442');
    if(d>10){
      c.save();c.translate(sx(pos.x),sy(pos.y));c.rotate(Math.atan2(dy,dx));c.translate(48,0);
      c.fillStyle='#ffcb54';c.strokeStyle='#322236';c.lineWidth=2;c.beginPath();c.moveTo(10,0);c.lineTo(-5,-6);c.lineTo(-2,0);c.lineTo(-5,6);c.closePath();c.fill();c.stroke();c.restore()
    }
    mc.save();mc.beginPath();mc.moveTo(96,96);mc.lineTo(96+dx*.25,96+dy*.25);mc.setLineDash([4,3]);mc.strokeStyle='#ffca63';mc.lineWidth=2;mc.stroke();
    mc.fillStyle='#ffce55';mc.fillRect(Math.min(184,Math.max(2,93+dx*.25)),Math.min(184,Math.max(2,93+dy*.25)),6,6);mc.restore()
  }
  $('closeCounter').onclick=shut;
  panel.oncancel=e=>{e.preventDefault();shut()};
  $('smoke').hidden=false;
  $('handSmoke').onclick=$('smoke').onclick=smoke;
  $('handBag').onclick=$('vitals').onclick=bag;
  $('bagBtn').onclick=bag;$('actHint').onclick=action;
  wallet();
  const travelOffice=selectedTravel({open,item,options,panel,info,inventory,shut});
  return {wallet,savedBag:()=>[...inventory],restoreBag(items){
    if(!Array.isArray(items))return;
    inventory.clear();
    for(const entry of items)if(Array.isArray(entry)&&typeof entry[0]==='string'&&Number.isInteger(entry[1])&&entry[1]>0)inventory.set(entry[0],entry[1]);
    $('smoke').hidden=!inventory.has('Zigaretten');wallet()
  },hiraOrder,hiraCounter:()=>store('Hira',menus.hira,false,false,true),
    kioskCounter:()=>store('Schwalbacher Kiosk',menus.market),shellCounter:()=>store('Shell Select',menus.market),travelOffice,endTaxi:end,dismissEntry,draw,action,hint,arrest,bag,talkPeter,smoke,
    kebapCounter,packTray,eatAtTable,get tray(){return tray},
    counter:marina=>store(pubRoom.eiche?'Kult Eiche':'Zum Raben',needs.drinks,false,marina),
    enrico:()=>rabenClub.cup.menu({open,panel,info,options,item,wallet,shut}),
    play:kind=>rabenClub.start(kind,{open,panel,info,options,item,wallet}),
    get locked(){return panel.open||pubRoom.inside},get panel(){return welcome.open||panel.open||(order.open&&order.classList.contains('consuming'))}}
})();


const roadItems=new Map();for(const r of D.r)if(r[2]){let length=0;for(let i=1;i<r[0].length;i++)length+=Math.hypot(r[0][i][0]-r[0][i-1][0],r[0][i][1]-r[0][i-1][1]);if(!roadItems.has(r[2])||roadItems.get(r[2]).len<length){let p=r[0][Math.floor(r[0].length/2)];roadItems.set(r[2],{item:[r[2],'road',...p],len:length})}}
function setTarget(p){const [x,y]=p[4]===hallSite.poi?hallSite.entry:[p[2],p[3]];target={x,y,name:p[0]};$('target').hidden=false;updateTarget();if(mapOpen)drawMap()}
function updateTarget(){if(!target)return;let d=Math.hypot(target.x-pos.x,target.y-pos.y);$('target').textContent='Ziel: '+target.name+' · '+Math.round(d)+' m (Luftlinie)'}

const cityMap=(()=>{
  // Camera in world metres. Keep the point between two fingers (or under the mouse) fixed.
  const dx=xmax-xmin,dy=ymax-ymin,center={x:xmin+dx/2,y:ymin+dy/2};
  const touches=new Map(),clamp=(n,a,b)=>Math.max(a,Math.min(b,n));
  let view={...center},factor=1,pending=0,tap=null,icons=[];
  function geometry(){
    const {width:w,height:h}=fm.getBoundingClientRect();
    const fit=Math.max(.001,Math.min((w-16)/dx,(h-16)/dy)),s=fit*factor;
    const spanX=Math.max(0,(dx-w/s)/2),spanY=Math.max(0,(dy-h/s)/2);
    view.x=clamp(view.x,center.x-spanX,center.x+spanX);
    view.y=clamp(view.y,center.y-spanY,center.y+spanY);
    return {w,h,s,ox:w/2-view.x*s,oy:h/2-view.y*s}
  }
  function redraw(){
    if(!pending&&mapOpen)pending=requestAnimationFrame(()=>{pending=0;if(mapOpen)paint()})
  }
  function focus(p,z){
    view={x:p.x,y:p.y};factor=z;geometry();redraw()
  }
  function shift(ratio,from,to=from){
    const {s,w,h,ox,oy}=geometry();
    from??={x:w/2,y:h/2};to??=from;
    const prev=factor;factor=clamp(factor*ratio,1,64);
    const scale=s*factor/prev;
    view.x=(from.x-ox)/s-(to.x-w/2)/scale;
    view.y=(from.y-oy)/s-(to.y-h/2)/scale;
    geometry();redraw()
  }
  function paint(){
    const {w,h,s,ox,oy}=geometry();
    if(!w||!h)return;
    if(fm.width!==Math.round(w*dpr))fm.width=Math.round(w*dpr);
    if(fm.height!==Math.round(h*dpr))fm.height=Math.round(h*dpr);
    fc.setTransform(dpr,0,0,dpr,0,0);
    fc.fillStyle='#141b20';fc.fillRect(0,0,w,h);
    const X=x=>ox+x*s,Y=y=>oy+y*s;
    const left=-ox/s,top=-oy/s,right=(w-ox)/s,bottom=(h-oy)/s;
    let parts;
    if(s>=.95){
      parts=visible(left-8,top-8,right+8,bottom+8);
      fc.save();fc.translate(ox,oy);fc.scale(s,s);
      world(fc,parts,false,[left,top,right,bottom]);fc.restore()
    }else{
      fc.drawImage(atlas,0,0,dx*as,dy*as,X(xmin),Y(ymin),dx*s,dy*s)
    }
    const here=X(pos.x),there=Y(pos.y),skip=[];
    function label(name,x,y,color,priority=false){
      fc.font='700 11px system-ui';fc.textBaseline='middle';fc.textAlign='center';
      const size=Math.min(fc.measureText(name).width,156)/2+4;
      if(x<-size||x>w+size||y<0||y>h)return;
      if(!priority&&(x<size||x>w-size||y<9||y>h-9||skip.some(([a,b,r])=>Math.abs(a-x)<r+size+4&&Math.abs(b-y)<19)))return;
      skip.push([x,y,size]);fc.lineWidth=3.5;fc.strokeStyle='#10161b';fc.lineJoin='round';
      fc.strokeText(name,x,y,156);fc.fillStyle=color;fc.fillText(name,x,y,156)
    }
    function route(p,color,dashed){
      const x=X(p.x),y=Y(p.y);
      fc.save();fc.lineWidth=2;fc.strokeStyle=color;
      fc.setLineDash(dashed?[6,6]:[2,4]);fc.beginPath();fc.moveTo(here,there);fc.lineTo(x,y);fc.stroke();fc.restore()
    }
    if(mission)route(mission,'#ffb85b',false);
    if(target)route(target,'#75eed9',true);
    const filter=$('filter').value;
    icons=[];
    for(const p of filter==='sticker'?stickers.points:filter==='all'&&s>.72?[...D.p,...stickers.points]:D.p){
      if(filter!=='all'&&filter!==p[1])continue;
      const x=X(p[2]),y=Y(p[3]);
      if(x<-8||x>w+8||y<-8||y>h+8)continue;
      icons.push({x,y,p});if(p[1]==='sticker')stickers.icon(fc,x,y,p,s>.7?8:s>.22?6:3.3);else marker(fc,x,y,p,s>.7?7:5,false)
    }
    function flag(p,name,color){
      const x=X(p.x),y=Y(p.y);
      fc.beginPath();fc.arc(x,y,10,0,Math.PI*2);fc.strokeStyle='#11161a';fc.lineWidth=5;fc.stroke();
      fc.strokeStyle=color;fc.lineWidth=2.5;fc.stroke();
      label(name,x,y-21,color,true)
    }
    if(mission)flag(mission,'Auftrag','#ffbd5b');
    if(target)flag(target,target.name,'#79ffe0');
    fc.beginPath();fc.arc(here,there,6,0,Math.PI*2);fc.fillStyle='#fefefe';fc.fill();
    fc.strokeStyle='#172129';fc.lineWidth=2;fc.stroke();
    if(s>.65)label('Du',here,there+17,'#fff');
    if(s>.85)for(const {x,y,p} of icons)if(p[0]!==target?.name)label(p[0],x,y-16,'#f8eaca');
    if(parts){
      const drawn=new Set();
      for(const r of parts.r){
        const name=r[2];if(!name||drawn.has(name))continue;
        for(let i=1;i<r[0].length;i++){
          const [a,b]=r[0][i-1],[u,v]=r[0][i];
          const x=X((a+u)/2),y=Y((b+v)/2);
          if(x<40||x>w-40||y<20||y>h-20)continue;
          const before=skip.length;label(name,x,y,'#ced4d2');
          if(skip.length>before){drawn.add(name);break}
        }
      }
    }
    const meters=[1,2,5,10,20,50,100,200,500,1000,2000].filter(m=>m*s<92).pop()||1;
    fc.fillStyle='#0f151bea';fc.fillRect(9,h-34,meters*s+16,26);
    fc.textAlign='left';fc.textBaseline='middle';fc.font='bold 11px system-ui';fc.fillStyle='#e7e9db';
    fc.fillText(meters+' m',17,h-24);fc.fillRect(17,h-15,meters*s,2);
    $('mapIn').disabled=factor>=64;$('mapOut').disabled=factor<=1;
    $('mapStatus').textContent=target?target.name+' · '+Math.round(Math.hypot(target.x-pos.x,target.y-pos.y))+' m Luftlinie':'Klicken setzt ein Ziel. Zum Verschieben ziehen.';
    $('mapClear').hidden=$('mapGoal').hidden=!target;
    $('travel').disabled=!target||!city.allowed
  }

  function pick({x,y}){
    const {s,ox,oy}=geometry(),mx=(x-ox)/s,my=(y-oy)/s;
    let selected=null,distance=11;
    for(const icon of icons){
      const d=Math.hypot(x-icon.x,y-icon.y);
      if(d<distance){distance=d;selected=icon.p}
    }
    if(selected)setTarget(selected);
    else if(mx>=xmin&&mx<=xmax&&my>=ymin&&my<=ymax&&!beyondMap(mx,my))
      setTarget(['Kartenpunkt','road',mx,my])
  }
  function point(e){
    const box=fm.getBoundingClientRect();
    return {x:e.clientX-box.left,y:e.clientY-box.top}
  }
  function gesture(){
    const [a,b]=touches.values();
    return b?{x:(a.x+b.x)/2,y:(a.y+b.y)/2,d:Math.max(1,Math.hypot(b.x-a.x,b.y-a.y))}:{...a,d:1}
  }
  function release(){
    tap=null;touches.clear();fm.classList.remove('dragging')
  }
  fm.addEventListener('wheel',e=>{
    e.preventDefault();tap=null;
    shift(Math.exp(-clamp(e.deltaY*(e.deltaMode?16:1)*.0025,-.65,.65)),point(e))
  },{passive:false});
  fm.onpointerdown=e=>{
    if(e.button!==0||touches.size>=2)return;
    const a=point(e);fm.setPointerCapture(e.pointerId);
    touches.set(e.pointerId,a);tap=touches.size===1?a:null
  };
  fm.onpointermove=e=>{
    if(!touches.has(e.pointerId))return;
    const a=point(e);
    if(tap&&Math.hypot(tap.x-a.x,tap.y-a.y)<5)return;
    tap=null;fm.classList.add('dragging');
    const before=gesture();touches.set(e.pointerId,a);
    const after=gesture();shift(after.d/before.d,before,after)
  };
  fm.onpointerup=e=>{
    if(!touches.delete(e.pointerId))return;
    const a=point(e);
    if(tap&&Math.hypot(tap.x-a.x,tap.y-a.y)<5)pick(a);
    tap=null;if(!touches.size)release()
  };
  fm.onpointercancel=fm.onlostpointercapture=e=>{if(touches.has(e.pointerId))release()};
  $('mapIn').onclick=()=>shift(1.5);$('mapOut').onclick=()=>shift(1/1.5);
  $('mapAll').onclick=()=>focus(center,1);
  $('mapMe').onclick=()=>focus(pos,Math.max(factor,12));
  $('mapGoal').onclick=()=>{if(target)focus(target,Math.max(factor,12))};
  $('mapClear').onclick=()=>{target=null;$('target').hidden=true;redraw()};
  function key(e,k){
    if(e.ctrlKey||e.altKey||e.metaKey)return;
    if(k==='m'){if(!e.repeat)showMap(false)}
    else if(k==='+'||k==='=')shift(1.35);
    else if(k==='-')shift(1/1.35);
    else if(k==='0')focus(center,1);
    else if(k.startsWith('arrow')){
      const x=Number(k==='arrowleft')-Number(k==='arrowright');
      const y=Number(k==='arrowup')-Number(k==='arrowdown');
      shift(1,{x:0,y:0},{x:x*55,y:y*55})
    }else return;
    e.preventDefault()
  }
  return {key,redraw,release,select(p){setTarget(p);focus(target,Math.max(12,factor))}}
})();
function drawMap(){cityMap.redraw()}
function renderList(){let q=$('search').value.toLocaleLowerCase('de').replace('kebab','kebap'),f=$('filter').value;let places=(f==='sticker'||q?[...D.p,...stickers.points]:D.p).filter(p=>(f==='all'||f===p[1])&&p[0].toLocaleLowerCase('de').includes(q));if(f==='road'||(f==='all'&&q))places.push(...[...roadItems.values()].map(v=>v.item).filter(p=>p[0].toLocaleLowerCase('de').includes(q)));places.sort((a,b)=>f==='sticker'?Number(a[0].startsWith('✓'))-Number(b[0].startsWith('✓'))||Math.hypot(a[2]-pos.x,a[3]-pos.y)-Math.hypot(b[2]-pos.x,b[3]-pos.y):a[0].localeCompare(b[0],'de'));$('results').replaceChildren();for(const p of places){let b=document.createElement('button');b.textContent=p[0];let t=document.createElement('small');t.textContent=p[1]==='sticker'?Math.round(Math.hypot(p[2]-pos.x,p[3]-pos.y))+' m':cat[p[1]][0];b.append(t);b.onclick=()=>cityMap.select(p);$('results').append(b)}drawMap()}
function showMap(state){if(adventure.locked)return;mapOpen=state;city.unhold();city.updatePanel();keys.clear();$('mapOverlay').hidden=!state;if(state){renderList()}else{cityMap.release();document.activeElement?.blur()}}


function createStickerNetwork({teams,total,choose,completed,refresh,place}){
  let db,profile,channel,timer,live=false,busy=false,pending=false,rows=[],generation=0;
  const own=r=>!!profile&&r?.player_id===profile.player_id;
  const unwrap=({error,data})=>{if(error)throw error;return data};
  const menu=document.createElement('div'),popup=document.createElement('dialog');
  menu.id='stickerMode';
  menu.innerHTML='<strong>Lokal · nur auf diesem Gerät</strong> <button type="button">Online anmelden</button>';
  $('spotCount').closest('p').before(menu);
  popup.addEventListener('close',()=>{if(!active&&!$('chooseClub').hidden)$('start').querySelector('.menuPage').scrollTop=0});
  popup.id='stickerLogin';popup.setAttribute('aria-labelledby','loginTitle');
  popup.innerHTML=`
    <form>
      <small>SCHWALBACH STORIES · AUFKLEBER</small>
      <h2 id="loginTitle">Online spielen</h2>
      <p>Teile 360 Klebestellen mit anderen Spielern. Überklebe ihre Aufkleber live und erobere mit deinem Verein die Rangliste im Spielhandy.</p>
      <p class="privacy">Nur fürs Spiel. Kein echter Name, keine E-Mail nötig. Andere sehen Spielnamen, Verein, Klebestellen und Zeiten im Verlauf. Supabase speichert diese Daten und eine Spieler-ID. Technische Verbindungsdaten können protokolliert werden.</p>
      <div id="loginFields">
        <label>Spielername<input name="nickname" autocomplete="off" maxlength="24" placeholder="Dein Spitzname"></label>
        <label id="loginPass">Spielpasswort<input name="gamepass" type="password" autocomplete="current-password" placeholder="Für bestehende Profile"></label>
        <label id="loginTeam">Nur für neue Profile · Verein<select name="team"><option value="">Bitte wählen …</option></select></label>
        <p id="teamTip">Neues Profil? Lass das Passwort leer, wähle den Verein und lege danach dein Spielpasswort fest. Die Anmeldung bleibt im Browser.</p>
      </div>
      <div id="restoreFields" hidden>
        <label>Privater Einmalcode<input name="secret" type="password" maxlength="48" autocomplete="off" placeholder="Code einfügen"></label>
        <p>Der Code überträgt dein Profil auf diesen Browser und setzt dein Spielpasswort zurück. Die alte Anmeldung verliert den Zugriff. Ohne Code brauchst du Hilfe vom Spielbetreiber.</p>
      </div>
      <div role="status"></div>
      <button class="primary" type="submit">Online anmelden</button>
      <button type="button" id="restoreSwitch">Kein Passwort? Einmalcode verwenden</button>
      <button type="button" id="stayLocal">Lokal spielen · nur auf diesem Gerät</button>
    </form>`;
  document.body.append(popup);
  const form=popup.querySelector('form'),nick=form.elements.nickname,team=form.elements.team,secret=form.elements.secret;
  const status=form.querySelector('[role=status]'),submit=form.querySelector('.primary');
  for(const [i,t] of teams.entries())team.add(new Option(t[1],String(i)));
  const backup=document.createElement('details');
  backup.id='profileBackup';
  backup.innerHTML='<summary>Profil sichern · Einmalcode</summary><p>Notfallcode für vergessene Passwörter. Bewahre ihn privat auf. Ein neuer Code ersetzt den alten.</p><button type="button">Neuen Code erstellen</button><input readonly hidden aria-label="Privater Einmalcode"><p role="status"></p>';
  $('changeClub').after(backup);backup.hidden=true;
  const issue=backup.querySelector('button'),output=backup.querySelector('input'),hint=backup.querySelector('[role=status]');
  const password=form.elements.gamepass;
  const setup=document.createElement('form');
  setup.innerHTML='<label>Spielpasswort festlegen<input type="password" name="first" autocomplete="new-password" placeholder="Mindestens 10 Zeichen" required></label><input type="password" name="second" aria-label="Passwort wiederholen" autocomplete="new-password" placeholder="Passwort wiederholen" required><button>Passwort speichern</button><p role="status"></p>';
  backup.querySelector('summary').after(setup);
  const saved=setup.querySelector('p');
  setup.onsubmit=async e=>{
    e.preventDefault();
    const pass=setup.elements.first.value,epoch=generation;
    if(!profile||setup.querySelector('button').disabled)return;
    if([...pass.trim()].length<10||new TextEncoder().encode(pass).length>72){saved.textContent='Mindestens 10 Zeichen, höchstens 72 UTF-8-Bytes.';return}
    if(pass!==setup.elements.second.value){saved.textContent='Passwörter stimmen nicht überein.';return}
    setup.querySelector('button').disabled=true;
    try{
      unwrap(await db.rpc('ss_password',{p_pass:pass}));
      if(epoch===generation){setup.reset();setup.hidden=true;backup.querySelector('summary').textContent='Passwort gespeichert · Notfallcode'}
    }catch{saved.textContent='Passwort konnte nicht gespeichert werden. Prüfe die Supabase-Einrichtung.'}
    finally{setup.querySelector('button').disabled=false}
  };
  async function checkPassword(epoch){
    setup.reset();saved.textContent='';setup.hidden=true;backup.open=false;
    const title=backup.querySelector('summary');
    title.textContent='Profil sichern · Einmalcode';
    try{
      const set=unwrap(await db.rpc('ss_password',{}));
      if(epoch!==generation)return;
      setup.hidden=set;backup.open=!set;
      title.textContent=set?'Passwort aktiv · Notfallcode':'Jetzt Spielpasswort festlegen'
    }catch{}
  }
  issue.onclick=async()=>{
    if(!profile||issue.disabled)return;
    const epoch=generation;
    issue.disabled=true;hint.textContent='';output.hidden=true;output.value='';
    try{
      const code=unwrap(await db.rpc('ss_issue_code'));
      if(epoch!==generation)return;
      output.value=code;output.hidden=false;output.select();
      hint.textContent='Jetzt kopieren und sicher aufbewahren. Nicht weitergeben.'
    }catch{hint.textContent='Code nicht verfügbar. Verbindung und Supabase-Einrichtung prüfen.'}
    finally{issue.disabled=false}
  };
  output.onclick=()=>output.select();
  let restore=false,remembered='',hasSession=false;
  function fields(recover){
    restore=recover;
    const resume=hasSession&&!restore;
    $('loginFields').hidden=resume;
    $('loginPass').hidden=$('loginTeam').hidden=$('teamTip').hidden=restore;
    $('restoreFields').hidden=!restore;
    $('restoreSwitch').hidden=resume;
    $('restoreSwitch').textContent=restore?'Zurück zur Anmeldung':'Kein Passwort? Einmalcode verwenden';
    submit.textContent=restore?'Profil übernehmen':resume?(remembered?'Online weiter als '+remembered:'Gespeichertes Profil laden'):'Online anmelden';
    status.textContent='';secret.value='';password.value=''
  }
  function promptMode(auto=false){
    if(popup.open||active)return;
    remembered='';
    try{hasSession=!!localStorage.getItem('schwalbach.stickers.auth.v1');if(hasSession)remembered=localStorage.getItem('schwalbach.stickers.name')||''}catch{}
    fields(false);popup.showModal();popup.scrollTop=0;
    if(auto===true&&hasSession&&!busy)login()
  }
  function stop(){
    generation++;clearInterval(timer);live=false;profile=null;rows=[];
    if(channel)db.removeChannel(channel);channel=null;db?.auth.stopAutoRefresh();
    backup.hidden=true;backup.open=false;output.value='';output.hidden=true;hint.textContent='';
    secret.value='';password.value='';setup.reset();popup.close()
  }
  menu.querySelector('button').onclick=()=>promptMode();
  $('stayLocal').onclick=stop;
  popup.oncancel=e=>{e.preventDefault();stop()};
  popup.onkeydown=e=>e.stopPropagation();
  $('restoreSwitch').onclick=()=>fields(!restore);
  form.onsubmit=e=>{e.preventDefault();login()};
  async function connect(){
    if(!db){
      if(!window.supabase)await new Promise((resolve,reject)=>{
        const script=document.createElement('script');
        script.onload=resolve;script.onerror=reject;
        script.src='online-9c0e1efbee2d.js';document.head.append(script)
      });
      db=window.supabase.createClient('https://nsdnmmiixmiciktvucsp.supabase.co','sb_publishable_fEq22obWuVImsLQ7IRyDIA_OpqPcUDY',
        {auth:{persistSession:true,autoRefreshToken:true,detectSessionInUrl:false,storageKey:'schwalbach.stickers.auth.v1'}})
    }
    await db.auth.startAutoRefresh();
    if(!unwrap(await db.auth.getSession()).session)unwrap(await db.auth.signInAnonymously())
  }
  async function login(){
    if(busy)return;
    const name=nick.value.trim(),code=secret.value.trim();
    if((!hasSession||restore)&&(!name||!/^[A-Za-z0-9ÄÖÜäöüßÉéÀàÁáÈèÇç._ -]{2,24}$/.test(name))){
      status.textContent='Bitte gib einen Spielnamen mit 2 bis 24 Zeichen ein.';nick.focus();return
    }
    if(restore&&!code){status.textContent='Bitte gib deinen Einmalcode ein.';secret.focus();return}
    const epoch=++generation;
    busy=submit.disabled=$('restoreSwitch').disabled=true;
    status.textContent='Verbinde mit Schwalbach …';
    try{
      await connect();if(epoch!==generation)return;
      let user=unwrap(await db.rpc('ss_profile'));
      if(epoch!==generation)return;
      if(!user&&hasSession){
        hasSession=false;
        if(!remembered){fields(false);return}
        nick.value=remembered;remembered='';fields(false);
        status.textContent='Bitte melde dich mit deinem Spielpasswort an. Ohne Passwort nutze den Einmalcode.';return
      }
      if(!user){
        if(!restore&&password.value){
          const result=unwrap(await db.rpc('ss_signin',{p_name:name,p_pass:password.value}));
          if(epoch!==generation)return;
          if(result.error){
            status.textContent=result.error==='wait'?'Bitte warte nach fünf Fehlversuchen fünf Minuten.':'Name oder Passwort stimmt nicht. Ohne eingerichtetes Passwort nutze den Einmalcode.';
            return
          }
          user=result
        }else if(!restore&&team.value===''){
          status.textContent='Für ein neues Profil bitte deinen Verein auswählen. Schon dabei? Nutze die Wiederherstellung.';return
        }
        if(!user)user=unwrap(restore?await db.rpc('ss_restore',{p_name:name,p_code:code}):
          await db.rpc('ss_profile',{p_name:name,p_club:Number(team.value)}))
      }
      if(epoch!==generation)return;
      secret.value='';
      password.value='';try{localStorage.setItem('schwalbach.stickers.name',user.nickname)}catch{}
      const initial=await snapshot();if(epoch!==generation)return;
      rows=initial;profile=user;backup.hidden=false;popup.close();choose(user.club);checkPassword(epoch);
      channel=db.channel('schwalbach-stickers-'+epoch)
        .on('postgres_changes',{event:'UPDATE',schema:'public',table:'ss_stickers'},e=>{
          if(epoch===generation)merge([e.new])
        }).subscribe(state=>{
          if(epoch!==generation)return;
          live=state==='SUBSCRIBED';refresh();if(live)sync()
        });
      timer=setInterval(()=>{if(!document.hidden&&!live)sync()},30000)
    }catch(e){
      if(epoch!==generation)return;
      if(e.code==='23505'){
        fields(false);team.value='';status.textContent='Name vergeben. Melde dich mit Spielpasswort oder Einmalcode an.';password.focus()
      }else status.textContent=e.message==='Code ungueltig'?'Name oder Einmalcode stimmt nicht. Wurde der Code schon verwendet?':
        e.code==='PGRST202'?'Das SQL-Update fehlt noch. Die bisherige Anmeldung bleibt verfügbar.':
        /anonymous/i.test(e.message||e.code)?'Anonyme Anmeldung ist deaktiviert.':'Verbindung fehlgeschlagen. Bitte erneut versuchen oder lokal spielen.'
    }finally{busy=submit.disabled=$('restoreSwitch').disabled=false}
  }
  async function snapshot(){
    const data=unwrap(await db.from('ss_stickers').select('*').order('id'));
    if(data.length!==total||data.some((r,i)=>r.id!==i||!teams[r.club]))throw Error('Klebestellen fehlen');
    return data
  }
  async function sync(){
    const epoch=generation;
    try{const data=await snapshot();if(epoch===generation)merge(data)}
    catch{if(epoch===generation){live=false;refresh()}}
  }
  document.addEventListener('visibilitychange',()=>{if(profile&&!document.hidden)sync()});
  window.addEventListener('online',()=>{if(profile)sync()});
  function merge(batch){
    let changed=false;
    for(const row of batch){
      const old=rows[row.id];if(!old||row.revision<=old.revision)continue;
      if(own(old)&&!own(row))say('Überklebt!',row.nickname+' · '+place(row.id));
      rows[row.id]=row;changed=true;
      if(own(row))completed.add(row.id);else completed.delete(row.id)
    }
    if(changed){
      refresh();if(mapOpen){renderList();drawMap()}
      if(board&&!board.hidden&&$('gamePhone').open)renderBoard()
    }
  }
  function age(r){
    const m=Math.max(0,Math.floor((Date.now()-Date.parse(r.pasted_at))/60000));
    return m<1?'gerade eben':m<60?'vor '+m+' Min.':m<1440?'vor '+Math.floor(m/60)+' Std.':'vor '+Math.floor(m/1440)+' T.'
  }
  function label(id){
    const r=rows[id];
    return (own(r)?'Dein Aufkleber':pending?'Speichere …':'Überkleben')+' · '+teams[r.club][1]+
      (r.nickname?' · Geklebt von '+r.nickname+' · '+age(r):' · Startbestand')+' · '+r.revision+'× überklebt'
  }
  async function paste(id){
    if(pending||own(rows[id]))return;
    pending=true;
    try{
      const data=unwrap(await db.rpc('ss_paste',{p_spot:id,p_revision:rows[id].revision}));
      merge(Array.isArray(data)?data:[data]);
      if(own(rows[id]))say(teams[profile.club][1],place(id)+' · '+completed.size+' eigene Aufkleber')
    }catch(e){
      say('Aufkleber',e.message==='Bitte kurz warten'?'Bitte kurz warten.':e.message==='Stand aktualisieren'?'Jemand war schneller.':'Kleben nicht bestätigt. Stand wird neu geladen.');
      await sync()
    }finally{pending=false}
  }
  let board,view=0,historyId=null,request=0;
  function phone(page){
    const tab=document.createElement('button');tab.innerHTML='<b>★</b>Aufkleber';tab.id='stickerTab';tab.hidden=true;
    $('phoneApps').append(tab);board=document.createElement('section');board.hidden=true;board.id='stickerBoard';$('phoneScroll').append(board);
    tab.onclick=()=>{page(board.id);view=0;historyId=null;renderBoard()};
    return ()=>{tab.hidden=!profile}
  }
  function renderBoard(){
    const ticket=++request;
    board.replaceChildren();
    function add(tag,text,click){
      const el=document.createElement(tag);el.textContent=text;if(click)el.onclick=click;board.append(el);return el
    }
    add('h3',profile.nickname+' · '+teams[profile.club][0]+' · '+completed.size+'/'+total);
    ['Vereine','Spieler','Meine','Verlauf'].forEach((name,i)=>{
      add('button',name,()=>{view=i;historyId=null;renderBoard();$('phoneScroll').scrollTop=0}).disabled=view===i&&historyId===null
    });
    if(historyId!==null){
      add('h4',place(historyId));const line=add('div','Lade Verlauf …');
      db.from('ss_history').select('*').eq('spot',historyId).order('revision',{ascending:false}).limit(50).then(({data,error})=>{
        if(ticket!==request)return;
        line.textContent=error?'Verlauf nicht erreichbar.':data.length?'Letzte '+data.length+' Einträge':'Noch nicht überklebt.';
        for(const r of data||[])add('div','#'+r.revision+' · '+r.nickname+' · '+teams[r.club][0]+' · '+age(r))
      });return
    }
    if(view<2){
      const scores=new Map();
      if(!view)teams.forEach((t,i)=>scores.set(i,{name:t[1],n:0}));
      for(const r of rows){
        if(view&&r.player_id===null)continue;
        const key=view?r.player_id:r.club;
        if(!scores.has(key))scores.set(key,{name:r.nickname+' · '+teams[r.club][0],n:0});
        scores.get(key).n++
      }
      if(!scores.size)add('div','Noch keine Spieler mit Aufklebern.');
      [...scores.values()].sort((a,b)=>b.n-a.n).forEach((r,i)=>add('div',(i+1)+'. '+r.name+' · '+r.n))
    }else{
      const list=rows.filter(r=>view===2?own(r):r.revision).sort((a,b)=>Date.parse(b.pasted_at)-Date.parse(a.pasted_at));
      if(!list.length)add('div','Hier gibt es noch keine Aufkleber.');
      for(const r of list)add('button',place(r.id)+' · '+r.nickname+' ›',()=>{historyId=r.id;renderBoard();$('phoneScroll').scrollTop=0})
    }
  }
  return {stop,phone,paste,label,promptMode,select:choose,get profile(){return profile},
    get live(){return live},get rows(){return rows},owned:()=>rows.filter(own).map(r=>r.id)}
}


// Fictional fan challenge. Keep save IDs independent of the actual sticking surfaces.
const stickers=(()=>{
  const teams=[
    ['WHU','West Ham United','#79213d','#97d4ee','#ffedb9'],
    ['SGE','Eintracht Frankfurt','#161419','#df3543','#fff7e6'],
    ['OFC','Kickers Offenbach','#bf2431','#fff4e7','#fff8e9'],
    ['KSV','Holstein Kiel','#204c9e','#ee4347','#fff'],
    ['BVB','Borussia Dortmund','#ffd12b','#15171c','#15171c'],
    ['HSV','Hamburger SV','#0755a1','#f5fbff','#fff'],
    ['FCB','FC Bayern München','#ce1239','#427cca','#fff'],
    ['BSC','BSC Schwalbach','#0a0a0a','#fff','#fff'],
    ['FCS','FC Schwalbach','#e31323','#fff','#fff']
  ];
  const streets=[
    ['Marktplatz',...D.spawn],['Berliner Straße',-82,7],['Westring',-216,110],
    ['Wilhelm-Leuschner-Straße',-590,18],['Johanna-Tesch-Straße',-411,103],
    ['Frankenstraße',-582,-216],['Ostpreußenstraße',-848,-142],['Hessenstraße',-789,-341],
    ['Badener Straße',-357,-477],['Thüringer Straße',-568,-616],
    ['Am Kronberger Hang',192,-826],['Friedrich-Stoltze-Straße',171,67],
    ['Taunusstraße',247,385],['Am Brater',220,633],['Burgstraße',504,645],
    ['Schulstraße',306,649],['Salzbornstraße',74,691],['Sodener Straße',-392,575],
    ['Schützenstraße',166,948],['Höhenstraße',16,760],
    // Old centre
    ["Altkönigstraße",509,406],["Pfingstbrunnenstraße",57,506],["Sauererlenstraße",245,799],
    ["Nordstraße",338,495],["Friedrich-Ebert-Straße",191,504],["Ringstraße",442,539],
    ["Friedrich-Ebert-Straße",115,408],["Schulstraße",132,790],["Jahnstraße",106,593],
    ["Wiesenweg",366,403],["Hauptstraße",409,647],["Borngasse",270,556],
    ["Altkönigstraße",548,492],["Hardtbergstraße",214,715],["Sauererlenstraße",314,737],
    ["Hainstraße",344,571],["Burgstraße",489,723],["Hardtbergstraße",148,664],
    ["Feldstraße",251,453],["Kirchgasse",400,588],["Pfingstbrunnenstraße",196,569],
    ["Jahnstraße",143,543],["Ringstraße",396,485],["Gartenstraße",254,749],
    ["Salzbornstraße",112,733],["Hauptstraße",358,639],["Ringstraße",471,588],
    ["Friedrich-Ebert-Straße",149,453],["Am Brater",246,673],["Taunusstraße",292,486],
    ["Schulstraße",171,758],["Sauererlenstraße",343,687],["Ringstraße",303,432],
    ["Altkönigstraße",550,435],["Hardtbergstraße",58,606],["Hauptstraße",456,638],
    ["Höhenstraße",106,659],["Hainstraße",388,548],["Friedrich-Ebert-Straße",80,461],
    ["Borngasse",304,534],
    // Surrounding streets in Alt-Schwalbach
    ["Europaring",-243,1076],["Am Flachsacker",317,1182],
    ["Breslauer Straße",-349,830],["Am Erlenborn",455,969],["Limesspange",-288,352],
    ["Ober der Röth",-180,657],["Europaring",1,1110],["Hofheimer Straße",-151,887],
    ["Staufenstraße",559,246],["Am Erlenborn",614,871],["Pfingstbrunnenstraße",-66,318],
    ["Sulzbacher Straße",2,934],["Neustraße",301,999],["Olkuszstraße",-125,1177],
    ["Sulzbacher Straße",155,1150],["An der Mühl",283,252],["Karlsbader Straße",-223,784],
    ["Lauenburger Straße",-58,643],["Insterburger Straße",-111,753],["Breslauer Straße",-272,925],
    ["Friedrich-Ebert-Straße",76,246],["Am Sulzbacher Pfad",-99,977],["Limesspange",-355,465],
    ["Sodener Straße",-294,645],["Altkönigstraße",424,279],["Schützenstraße",83,1019],
    ["Niederdorfstraße",211,1033],["Hardtbergstraße",-80,517],["Waldstraße",-317,735],
    ["Limesspange",-243,247],["Am Schollengarten",573,340],["Gartenstraße",292,889],
    ["Mammolshainer Weg",174,339],["Hauptstraße",612,688],["Yarmstraße",-155,1100],
    ["Niederdorfstraße",108,875],["Grüneburgweg",312,325],["Pfingstbrunnenstraße",-14,411],
    ["Ober der Röth",-137,584],["Am Flachsacker",309,1083],["Am Erlenborn",541,928],
    ["Sodener Straße",-59,865],
    // South and east
    ["Fasanenweg",1114,1338],["Sachsenhausener Straße",1118,665],
    ["Am Sandring",951,1015],["Sossenheimer Weg",821,1280],["Bockenheimer Straße",856,553],
    ["Höchster Straße",909,787],["Sossenheimer Weg",907,1485],
    // Limesstadt and northern districts
    ["Im Kronthal",-1139,-1429],
    ["Frankfurter Straße",543,-519],["Schlesienstraße",-1079,-692],["Odenwaldstraße",778,-133],
    ["Albert-Richter-Weg",-921,208],["Limesstraße",893,197],["Sachsenstraße",-796,-820],
    ["Friedrich-Stoltze-Straße",189,-253],["Ostpreußenstraße",-1089,-383],["Am Taunusblick",546,-17],
    ["Ostring",-264,-229],["Frankfurter Straße",416,-728],["Am Kronberger Hang",313,-516],
    ["Rheinlandstraße",-952,-534],["Niederräder Straße",974,382],["Bahnstraße",777,374],
    ["Bremer Straße",-753,-620],["Kronberger Straße",737,104],["Nelly-Sachs-Weg",275,-71],
    ["Frankfurter Straße",329,-981],["Kronthaler Weg",869,8],["Pommernstraße",-631,-369],
    ["Danziger Straße",-942,-761],["Friedrich-Stoltze-Straße",35,-141],["Schlesienstraße",-1153,-540],
    ["Avrilléstraße",-77,163],["Mecklenburger Straße",-933,-320],["Am Kronberger Hang",402,-361],
    ["Adolf-Damaschke-Straße",-121,-238],["Ostring",-226,-382],["Württemberger Straße",-548,-479],
    ["Westring",-703,-92],["Steinweg",694,253],["Berliner Straße",312,101],
    ["Marktplatz",-272,-86],["Feldbergstraße",668,475],["Brandenburger Straße",-865,-669],
    ["Am Kronberger Hang",257,-667],["Grabenstraße",632,155],["Wilhelm-Leuschner-Straße",-465,-13],
    ["Rhönstraße",710,-45],
    // IDs 151–215 in Alt-Schwalbach
    ["Hardtbergstraße",18,584],["Gartenstraße",285,825],["Salzbornstraße",5,642],
    ["Schulstraße",90,823],["Schulstraße",53,853],["Sauererlenstraße",75,930],
    ["Sauererlenstraße",164,859],["Sauererlenstraße",201,830],["Schützenstraße",233,902],
    ["Altkönigstraße",584,533],["Pfingstbrunnenstraße",25,486],["Niederhöchstädter Pfad",408,389],
    ["Gartenstraße",295,924],["Burgstraße",530,662],["Kirchgasse",366,603],
    ["Schulstraße",25,876],["Sauererlenstraße",101,909],["Ringstraße",373,447],
    ["Taunusstraße",267,430],["Am Schollengarten",586,394],["Hauptstraße",570,677],
    ["Schulstraße",243,700],["Friedrich-Ebert-Straße",98,384],["Schulstraße",320,621],
    ["Friedrich-Ebert-Straße",197,552],["Gartenstraße",281,793],["Burgstraße",490,679],
    ["Sauererlenstraße",335,704],["Kirchgasse",428,581],["Höhenstraße",41,730],
    ["Schützenstraße",205,922],["Altkönigstraße",532,457],["Pfingstbrunnenstraße",104,529],
    ["Gartenstraße",276,773],["Hauptstraße",443,640],["Hauptstraße",343,621],
    ["Taunusstraße",333,582],["Taunusstraße",303,512],["Nordstraße",341,470],
    ["Salzbornstraße",131,754],["Sauererlenstraße",145,874],["Ringstraße",419,513],
    ["Ringstraße",461,563],["Wiesenweg",366,385],["Altkönigstraße",587,424],
    ["Jahnstraße",125,567],["Am Erlenborn",563,910],["Hardtbergstraße",169,679],
    ["Pfingstbrunnenstraße",42,498],["Schulstraße",273,630],["Niederhöchstädter Pfad",380,395],
    ["Friedrich-Ebert-Straße",193,524],["Gartenstraße",233,726],["Gartenstraße",289,858],
    ["Am Brater",214,607],["Am Brater",229,652],["Höhenstraße",3,772],
    ["Höhenstraße",84,679],["Salzbornstraße",33,662],["Schulstraße",7,891],
    ["Sauererlenstraße",229,809],["Schützenstraße",260,883],["Niederdorfstraße",86,847],
    ["Ringstraße",386,472],["Altkönigstraße",499,383],
    // Remaining districts
    ["Hardtbergstraße",-20,562],
    ["Am Flachsacker",320,1226],["Am Flachsacker",290,1258],["Wiesenweg",393,144],
    ["Wiesenweg",362,214],["Bahnstraße",740,487],["Bahnstraße",729,538],
    ["Bahnstraße",710,593],["Bahnstraße",669,638],["Am Kronberger Hang",209,-872],
    ["Am Kronberger Hang",227,-919],["Bahnstraße",811,322],["Bahnstraße",836,282],
    ["Am Park",696,742],["Am Park",725,638],["Am Park",754,671],
    ["Fuchstanzstraße",519,88],["Fuchstanzstraße",578,73],["Fuchstanzstraße",621,62],
    ["Fuchstanzstraße",685,45],["Fuchstanzstraße",744,13],["Fuchstanzstraße",840,-44],
    ["Frankfurter Straße",512,-562],["Sulzbacher Straße",37,977],["Sulzbacher Straße",104,1057],
    ["Sulzbacher Straße",129,1100],["Sulzbacher Straße",177,1191],["Sulzbacher Straße",200,1233],
    ["Höhenstraße",-59,826],["Schützenstraße",117,990],["Niederdorfstraße",185,981],
    ["Meisenstraße",867,917],["Am Erlenborn",338,989],["Am Erlenborn",387,981],
    ["Fasanenweg",864,1363],
    // New street anchors. The first six indoor save IDs stay reserved.
    ["Hardtbergstraße",124,647],["Taunusstraße",279,455],["Salzbornstraße",51,675],
    ["Salzbornstraße",85,704],["Schulstraße",109,808],["Grüneburgweg",285,389],
    ["Pfingstbrunnenstraße",177,565],["Hardtbergstraße",46,599],["Friedrich-Ebert-Straße",137,437],
    ["Jahnstraße",167,521],["Ringstraße",430,527],["Taunusstraße",256,406],
    ["Altkönigstraße",522,437],["Jahnstraße",90,617],["Hardtbergstraße",99,629],
    ["Friedrich-Ebert-Straße",207,585],["Am Brater",252,689],["Niederhöchstädter Pfad",427,381],
    ["Fasanenweg",926,1341],["Fasanenweg",984,1319],["Fasanenweg",1048,1296],
    ["Fasanenweg",930,1401],["Spechtstraße",774,1108],["Spechtstraße",846,1110],
    ["Spechtstraße",904,1114],["Spechtstraße",966,1123],["Spechtstraße",1028,1140],
    ["Lerchenstraße",979,1186],["Lerchenstraße",999,1249],["Schwalbenstraße",936,1256],
    ["Schwalbenstraße",914,1167],["Am Sandring",952,948],["Finkenweg",810,1031],
    ["Finkenweg",794,959],["Finkenweg",744,921],["Limesspange",312,-328],
    ["Johanna-Tesch-Straße",-291,53],["Johanna-Tesch-Straße",-363,81],["Johanna-Tesch-Straße",-408,171],
    ["Wilhelm-Leuschner-Straße",-707,-16],["Westring",-886,-250],["Schlesienstraße",-1108,-431],
    ["Schlesienstraße",-1188,-483],["Schlesienstraße",-1092,-540],["Kronthaler Weg",914,112],
    ["Kronberger Straße",785,223],["Grabenstraße",510,185],["Grabenstraße",574,169],
    ["Staufenstraße",485,264],["Feldbergstraße",630,259],["Feldbergstraße",645,325],
    ["Feldbergstraße",660,393],["Rödelheimer Straße",777,585],["Rödelheimer Straße",838,628],
    ["Rödelheimer Straße",885,675],["Höchster Straße",780,729],["Höchster Straße",967,813],
    ["Frankfurter Straße",1023,762],["Frankfurter Straße",1017,697],["Frankfurter Straße",973,576],
    ["Frankfurter Straße",930,526],["Frankfurter Straße",878,469],["Bockenheimer Straße",939,647],
    ["Ginnheimer Straße",872,325],["Ginnheimer Straße",901,387],["Hausener Weg",962,292],
    ["Sachsenhausener Straße",979,458],["Sachsenhausener Straße",1014,514],["Sachsenhausener Straße",1057,578],
    ["Gärtnerweg",180,147],["Breslauer Straße",-305,881],["Europaring",-147,1008],
    ["Olkuszstraße",-74,1105],["Hessenstraße",-738,-448],["Hessenstraße",-811,-282],
    ["Sachsenstraße",-751,-749],["Sachsenstraße",-859,-846],["Sachsenstraße",-923,-841],
    ["Avrilléstraße",-7,70],["Pommernstraße",-721,-161],["Pommernstraße",-703,-218],
    ["Pommernstraße",-677,-279],["Rheinlandstraße",-1009,-399],["Frankenstraße",-618,-73],
    ["Frankenstraße",-611,-133],["Frankenstraße",-549,-276],["Bremer Straße",-703,-662],
    ["Württemberger Straße",-456,-564],["Adolf-Damaschke-Straße",-151,-176],["Adolf-Damaschke-Straße",-183,-93],
    ["Ostring",-694,-810],["Limesspange",-515,706],["Limesspange",-479,651],
    ["Limesspange",-568,796],["Hofheimer Straße",-295,991],["Am Taunusblick",536,-77],
    ["Am Kronberger Hang",125,-1193],["Am Kronberger Hang",89,-1252],["Am Kronberger Hang",315,-670],
    ["Meisenstraße",669,830],["Meisenstraße",730,855]
  ];
  const points=[],completed=new Set();
  let club=-1,ready=false;
  cat.sticker=['Vereinsaufkleber','#d5a750','★'];
  // The map and interaction use the standing point. The paper has a separate
  // projected centre and angle, so it can sit on a wall above the pavement.
  function findPlace([name,x,y]){
    const entrances=[hallSite.entry,...Array.from(placesArt.entries.values(),p=>p.xy)];
    for(const range of [24,48,96]){
      const pad=range+14,v=visible(x-pad,y-pad,x+pad,y+pad);
      const roads=[...v.r],choices=[];
      function clear(px,py,gap){
        // Use the rendered widths of ALL roads, including crossing segments,
        // parallel lanes, paths, service roads and filled pedestrian squares.
        for(const r of roads){
          const [l,t,h,b]=r.box;
          if(px<l-gap||px>h+gap||py<t-gap||py>b+gap)continue;
          if(r[6]&&inside(px,py,r[0]))return false;
          if(roadDistance(r,px,py)<gap+(r[6]?0:r.w/2))return false
        }
        return true
      }
      function addSpot(px,py,dx,dy,a,wall){
        const d=Math.hypot(px-x,py-y);
        if(d>range||!Number.isFinite(d))return;
        if(a>Math.PI/2)a-=Math.PI;
        if(a<-Math.PI/2)a+=Math.PI;
        choices.push({x:px,y:py,dx,dy,a,wall,score:d+(wall?0:15)})
      }
      for(const b of [...v.h,...v.b]){
        if(hallSite.ids.has(b[9])||placesArt.owns(b[9])||/garage|shed|roof|carport/.test(b[1])||(+b[8]>0&&+b[8]<3.8))continue;
        const lean=b[11] ? .46 : .55;
        for(const [ring] of b.polygons||[[b[0]]]){
          for(let j=1;j<ring.length;j++){
            const [u,w]=ring[j-1],[X,Y]=ring[j],vx=X-u,vy=Y-w,L=Math.hypot(vx,vy);
            if(L<3||distSeg(x,y,ring[j-1],ring[j])>range+1)continue;
            let nx=-vy/L,ny=vx/L;
            if(ny+lean*nx<0){nx=-nx;ny=-ny}
            if(ny+lean*nx<.83)continue;
            const t=Math.max(1.25/L,Math.min(1-1.25/L,((x-u)*vx+(y-w)*vy)/(L*L)));
            const bx=u+vx*t,by=w+vy*t;
            if(inside(bx+nx*.12,by+ny*.12,ring)||Math.hypot(bx-240,by-720)<13)continue;
            addSpot(bx+nx*1.15,by+ny*1.15,bx-lean*.46,by-.46,Math.atan2(vy,vx),true)
          }
        }
      }
      for(const r of roads){
        if(r[2]!==name||r[6]||r[7]||r[8]||r[9]||r[10]!==0)continue;
        const tags=meta(r);
        if(['no','private','permit'].includes(tags.access)||tags.foot==='no'||tags.indoor==='yes')continue;
        for(let j=1;j<r[0].length;j++){
          const [u,w]=r[0][j-1],[X,Y]=r[0][j],vx=X-u,vy=Y-w,L=Math.hypot(vx,vy);
          if(L<1||distSeg(x,y,r[0][j-1],r[0][j])>range+10)continue;
          const t=Math.max(0,Math.min(1,((x-u)*vx+(y-w)*vy)/(L*L)));
          for(const shift of [0,-5,5])for(const side of [1,-1]){
            const f=t+shift/L;
            if(f<0||f>1)continue;
            const offset=side*(r.w/2+2.55)/L;
            const px=u+vx*f-vy*offset,py=w+vy*f+vx*offset;
            addSpot(px,py,px,py,Math.atan2(vy,vx),false)
          }
        }
      }
      function valid(p){
        const {x:px,y:py,dx,dy,wall}=p;
        if(!clear(dx,dy,1.45)||wall&&!clear(px,py,1.35))return false;
        if(!inside(px,py,cityRing)||city.solid(px,py))return false;
        if(entrances.some(([u,w])=>Math.hypot(px-u,py-w)<5.5))return false;
        if(points.some(q=>Math.hypot(px-q[2],py-q[3])<14))return false;
        if(wall)return !city.solid(px+(px-dx)*.45,py+(py-dy)*.45);
        return [[1,0],[-1,0],[0,1],[0,-1]].every(([u,w])=>!city.solid(px+u*.72,py+w*.72))
      }
      const best=choices.sort((a,b)=>a.score-b.score).find(valid);
      if(best)return best;
      // At dense junctions the closest verge can belong to a different street.
      // Only accept a fully checked, empty patch outside the road surfaces.
      for(let d=2;d<=range;d+=2)for(let k=0;k<24;k++){
        const a=k*Math.PI/12,px=x+Math.cos(a)*d,py=y+Math.sin(a)*d;
        const p={x:px,y:py,dx:px,dy:py,a:-.14,wall:false};
        if(valid(p))return p
      }
    }
    throw Error('Keine freie Klebestelle bei '+name+' ('+x+', '+y+')')
  }
  const indoor=[[63,191],[442,61],[342,244],[679,229],[859,251],[1048,95],[265,244],[740,252],[1001,51]];
  const total=streets.length+indoor.length;
  // Save IDs 0–249 and 250–255 belong to the original streets and pub.
  const pubId=i=>i<6?250+i:streets.length+i;
  const streetId=i=>i<250?i:i+6;
  function place(id){
    const i=indoor.findIndex((_,j)=>pubId(j)===id);
    if(i>=0)return 'Zum Raben · #'+(i+1);
    const j=id<250?id:id-6;
    return streets[j][0]+' · #'+(j+1)
  }
  const network=createStickerNetwork({teams,total,choose,completed,refresh,place});
  function pubSticker({x,y}){
    return indoor.findIndex(([u,v],i)=>!completed.has(pubId(i))&&Math.hypot(u-x,v-y)<30)
  }
  function drawPub(){
    indoor.forEach(([x,y],i)=>{
      const done=completed.has(pubId(i)),t=teams[network.rows[pubId(i)]?.club??(done?club:i)];
      c.save();c.translate(x,y);c.rotate(i===0||i===5?Math.PI/2:-.06);
      c.fillStyle='#160c1d';c.fillRect(-18,-8,36,16);
      c.fillStyle=done?'#80ffcc':'#fff4d7';c.fillRect(-17,-7,34,14);
      c.fillStyle=t[2];c.fillRect(-16,-6,32,12);
      c.fillStyle=t[3];c.fillRect(-16,-6,3,12);c.fillRect(13,-6,3,12);
      c.fillStyle=t[4];c.textAlign='center';c.font='900 10px Arial';
      c.fillText(t[0]+(done?'✓':''),0,4,25);c.restore()
    })
  }
  function pubLabel(i){if(network.profile)return network.label(pubId(i));return teams[i][0]+(i===club?' erneuern':' überkleben')}
  function pastePub(guest){
    const i=pubSticker(guest);
    if(i>=0)saveSpot(pubId(i),'Zum Raben · '+teams[i][0]+(i===club?' erneuert':' überklebt'))
  }
  function storage(i){return 'schwalbach.fans.v1.'+teams[i][0]}
  function read(i){
    try{
      const data=JSON.parse(localStorage.getItem(storage(i)));
      if(Array.isArray(data))return [...new Set(data.filter(id=>Number.isInteger(id)&&id>=0&&id<total))]
    }catch{}
    return []
  }
  function teamOf(i){if(network.profile)return network.rows[streetId(i)].club;return completed.has(streetId(i))?club:(club+1+i%(teams.length-1))%teams.length}
  function refresh(){
    for(const [i,p] of points.entries()){
      p[0]=(completed.has(streetId(i))?'✓ ':'★ ')+streets[i][0]+' · '+teams[teamOf(i)][0]+' · #'+(i+1)
    }
    const el=$('fanProgress'),t=teams[club];
    el.style.setProperty('--club',t[2]);el.style.setProperty('--accent',t[4]);
    el.textContent=(network.profile?(network.live?'● Online ':'↻ Online '):'Lokal ')+t[0]+'  ★  '+completed.size+' / '+total;
    el.setAttribute('aria-label',t[1]+' · '+completed.size+' von '+total+' Aufklebern · Karte öffnen')
  }
  function choose(i){
    club=i;completed.clear();for(const id of (network.profile?network.owned():read(i)))completed.add(id);
    if(!points.length)for(const [id,street] of streets.entries()){
      const {x,y,dx,dy,a}=findPlace(street);
      points.push(['','sticker',x,y,'patch-'+id,id,dx,dy,a])
    }
    refresh();ready=true;
    $('chooseClub').hidden=true;$('chooseStart').hidden=false;
    $('changeClub').textContent=network.profile?'Online · '+network.profile.nickname+' · '+teams[i][0]+' · Modus wechseln':'Lokal · '+teams[i][1]+' · Wechseln';
    $('start').querySelector('.dialog').scrollTop=0;
    $('start').querySelector('.menuPage').scrollTop=0;
    if(stickers.onChoose?.(i))return;
    const shortcuts={kiosk:'kioskStart',eiche:'eicheStart',raben:'pubStart',rathaus:'hallStart'};
    const id=location.hash.slice(1);
    if(Object.hasOwn(shortcuts,id))$(shortcuts[id]).click()
  }
  function reset(){ready=false;network.stop();$('chooseStart').hidden=true;$('chooseClub').hidden=false}
  $('changeClub').onclick=()=>{reset();network.promptMode()};
  $('spotCount').textContent=total;
  for(const [i,[initials,name,bg,border,fg]] of teams.entries()){
    const btn=document.createElement('button'),badge=document.createElement('strong'),value=document.createElement('small');
    btn.dataset.club=initials;btn.onclick=()=>network.select(i);
    badge.textContent=initials;badge.style.cssText='background:'+bg+';border-color:'+border+';color:'+fg;
    value.textContent=read(i).length+' / '+total;
    btn.append(badge,name,value);$('clubs').append(btn)
  }
  $('fanProgress').onclick=()=>{
    if(!active||pubRoom.inside||adventure.panel)return;
    $('filter').value='sticker';$('search').value='';showMap(true);$('mapAll').click()
  };
  function close(){
    if(!ready||driving||pubRoom.inside||mission||city.wanted)return null;
    return points.find(p=>!completed.has(streetId(p[5]))&&Math.hypot(p[2]-pos.x,p[3]-pos.y)<=3.1)
  }
  function nearbyLabel(){
    const p=close();
    if(p)return network.profile?network.label(streetId(p[5])):'Aufkleber kleben';
    return ''
  }
  function ownLabel(){
    if(!network.profile||!ready||driving||mission||city.wanted)return '';
    const p=points.find(p=>completed.has(streetId(p[5]))&&Math.hypot(p[2]-pos.x,p[3]-pos.y)<=3.1);
    return p?network.label(streetId(p[5])):''
  }
  function paste(p){
    if(!p||close()!==p)return;
    if(target&&Math.hypot(target.x-p[2],target.y-p[3])<1){target=null;$('target').hidden=true}
    saveSpot(streetId(p[5]),streets[p[5]][0]+' überklebt')
  }
  function saveSpot(id,message){
    if(network.profile)return network.paste(id);
    completed.add(id);refresh();
    let saved=true;try{localStorage.setItem(storage(club),JSON.stringify([...completed]))}catch{saved=false}
    const won=completed.size===total;
    say(won?'ALLE AUFKLEBER!':teams[club][1],(won?'Ganz Schwalbach trägt deine Farben!':
      message+' · '+completed.size+' von '+total)+(saved?'':' · Nur für diese Sitzung gespeichert.'))
  }
  function icon(ctx,x,y,p,r){
    const i=p[5],t=teams[teamOf(i)];
    ctx.save();ctx.translate(x,y);ctx.rotate(-.11);
    ctx.fillStyle=t[2];ctx.strokeStyle=completed.has(streetId(i))?'#76efcc':'#fff3c9';ctx.lineWidth=1.6;
    ctx.beginPath();ctx.roundRect(-r,-r,r*2,r*2,2);ctx.fill();ctx.stroke();
    ctx.fillStyle=t[4];ctx.textBaseline='middle';ctx.textAlign='center';ctx.font='900 '+r*1.35+'px system-ui';
    ctx.fillText(completed.has(streetId(i))?'✓':'★',0,0);ctx.restore()
  }
  function draw(){
    if(!ready)return;
    for(const p of points){
      const x=sx(p[6]),y=sy(p[7]);
      if(x<-24||x>W+24||y<-24||y>H+24)continue;
      const i=p[5],t=teams[teamOf(i)],done=completed.has(streetId(i));
      // A 1.64 × .68 m decal. Its whole footprint stays within the 1.45 m buffer.
      c.save();c.translate(x,y);c.rotate(p[8]);c.scale(zoom/100,zoom/100);
      c.fillStyle='#160f20';c.fillRect(-82,-34,164,68);
      c.fillStyle=done?'#80ffcc':'#fff3d3';c.fillRect(-78,-30,156,60);
      c.fillStyle=t[2];c.fillRect(-73,-25,146,50);
      c.fillStyle=t[3];c.fillRect(-70,-25,10,50);c.fillRect(60,-25,10,50);
      c.fillStyle=t[4];c.font='900 48px Arial';c.textAlign='center';c.textBaseline='middle';
      c.fillText(t[0],0,3,111);
      c.fillStyle='#ffeecf';c.beginPath();c.moveTo(59,-30);c.lineTo(78,-11);c.lineTo(59,-11);c.fill();
      if(done){
        c.beginPath();c.arc(61,14,20,0,Math.PI*2);c.fillStyle='#7bf6c4';c.fill();
        c.beginPath();c.moveTo(50,14);c.lineTo(59,22);c.lineTo(73,5);
        c.strokeStyle='#142332';c.lineWidth=7;c.stroke()
      }
      c.restore()
    }
  }
  function mini(){
    for(const p of points){
      const x=96+(p[2]-pos.x)*.25,y=96+(p[3]-pos.y)*.25;
      if(x>1&&x<191&&y>1&&y<191&&!completed.has(streetId(p[5])))icon(mc,x,y,p,5)
    }
  }
  function ownPubLabel({x,y}){
    if(!network.profile)return '';
    const i=indoor.findIndex(([u,v],i)=>completed.has(pubId(i))&&Math.hypot(u-x,v-y)<30);
    return i<0?'':network.label(pubId(i))
  }
  return {teams,choose,reset,network,ownPubLabel,nearbyLabel,ownLabel,drawPub,pubSticker,pubLabel,pastePub,draw,mini,icon,points,close,paste,get ready(){return ready},get count(){return completed.size}}
})();


// TaunusMatch · Alle Profile und Kontakte sind fiktiv und bleiben in der Spielrunde.
function createTaunusMatch({page,close,ride,restriction,openPhone}){
  const sheets=["match0-e59639c2263a.jpg","match1-d34f119871ad.jpg","match2-61578d92332e.jpg","match3-055b1646e91f.jpg","match4-0245c7dca59a.jpg"];
  const people=[
    ["Chantal, 27","Die Luxusprinzessin","Unternehmerin | Bad Soden","„Ich bin sehr bodenständig, solange der Boden aus italienischem Marmor besteht. Suche einen Mann mit Zielen, Humor und mindestens einer Eigentumswohnung.“","Fährt einen geleasten Fiat, erwartet aber einen Porsche.","reise","Was liegt bei dir im Flur?","Marmor. Also fast. Marmorkuchen.","Ein Satz Winterreifen."],
    ["Luna, 31","Die spirituell Erleuchtete","Selbstständige Energieberaterin für Chakren","„Ich bin auf der Suche nach meiner Zwillingsflamme. Wenn du nicht weißt, was dein Aszendent ist, verschwende bitte nicht meine Lebensenergie.“","Merkur ist schuld. Immer.","forst","Was ist dein Aszendent?","Ich frag den Mond und melde mich.","Diesel, Euro 6."],
    ["Vanessa, 29","Die Fitnessfanatikerin","Personal Trainerin | 6-mal pro Woche im Gym","„Mein Herz schlägt für Cardio. Unser erstes Date besteht aus 120 Kniebeugen und einem Proteinshake. Männer ohne Trainingsplan bitte nach links.“","Wiegt beim romantischen Abendessen die Nudeln ab.","city","Was machst du am Beintag?","Treppen am Marktplatz. Zweimal!","Ich nehme den Aufzug."],
    ["Sabrina, 33","Die Auswärtsfahrerin","Frankfurterin | Dauerkarte seit 2008","„Suche jemanden fürs Leben oder zumindest für die nächste Europapokalreise. Hochzeit grundsätzlich nur in der Sommerpause.“","Hat ihren Ex wegen eines Stadionverbots verlassen.","raben","Heiraten im Mai?","Nur wenn das Finale abgesagt wird.","Klar, am letzten Spieltag."],
    ["Uschi, 48","Die Kneipenkönigin","Professionelle Thekenphilosophin | Schwalbach","„Bin unkompliziert, direkt und meistens dienstags bis sonntags anzutreffen. Suche einen Mann, der beim Darts rechnen kann und seine eigene Deckelrechnung bezahlt.“","Kennt den Bürgermeister nur aus der Kneipe.","eiche","40 Rest. Wohin zielst du?","Doppel 20. Verlierer zahlt.","Auf den Automaten nebenan."],
    ["Katharina, 34","Die Karrierefrau","Senior Executive irgendwas | Frankfurt","„Beziehungen sind für mich strategische Partnerschaften mit langfristigem Wachstumspotenzial. Schick mir bitte vor unserem ersten Date deinen Lebenslauf.“","Erstes Date mit PowerPoint-Präsentation und anschließendem Feedbackgespräch.","reise","Was ist dein Ziel für unser erstes Quartal?","Zwei Dates und ein gemeinsamer Urlaub.","Erst mal sechs Wochen Probezeit."],
    ["Michelle, 24","Die Influencerin","Content Creatorin | 387 Follower","„Mein Leben ist eine Reise, auf die ich euch gerne mitnehme. Suche einen Freund mit guten Fotografie-Skills. Gefühle gerne, aber bitte im Hochformat.“","Hat die Trennung bereits als Reel vorbereitet.","petro","Wie hältst du die Kamera?","Hochkant. Ich kenne deine gute Seite.","Quer. Dann passt die Pizza drauf."],
    ["Hannelore, 76","Die vermögende Witwe","Privatière | Königstein","„Suche einen vitalen jungen Mann für Kreuzfahrten, gemeinsame Spaziergänge und gelegentliche Gartenarbeiten. Finanzielle Unabhängigkeit meinerseits vorhanden.“","Ihre vergangenen drei Ehemänner haben erstaunlich ähnliche Grabsteine.","reise","Hast du einen grünen Daumen?","Ja, und einen gültigen Reisepass.","Meine Kakteen sind aus Plastik."],
    ["Merle, 28","Die Weltverbesserin","Aktivistin | Nachhaltigkeitscoach","„Suche jemanden mit emotionaler Reife und einem möglichst kleinen CO₂-Fußabdruck. Ein gemeinsames Steakessen kommt nicht infrage.“","Fliegt jährlich nach Bali, um sich mit der Natur zu verbinden.","forst","Wie kommst du zum Date?","Zu Fuß mit zwei Mehrwegbechern.","Im Taxi hinter dem Bus."],
    ["Nadine, 32","Die Couchkönigin","Staatlich ungeprüfte Netflix-Expertin","„Ich liebe Reisen. Hauptsächlich zwischen Wohnzimmer und Kühlschrank. Suche jemanden, der beim Lieferdienst die 25 Euro Mindestbestellwert vollmacht.“","Betrachtet den Gang zum Briefkasten als Outdoor-Aktivität.","petro","Uns fehlen noch vier Euro bis zur Lieferung.","Ich bestell Knoblauchbrot dazu.","Dann holen wir es zu Fuß ab."],
    ["Annalena, 29","Die Klimaaktivistin","Nachhaltigkeitsreferentin | Frankfurt-Bockenheim","„Suche einen Mann, der bereit ist, gemeinsam mit mir die Welt zu retten. Kinder möchte ich aus Klimaschutzgründen nicht, über einen Golden Retriever können wir aber reden.“","Ihr Thermomix hat einen höheren Stromverbrauch als deine Wohnung.","forst","Wer darf noch mit auf unseren Spaziergang?","Ein Golden Retriever natürlich.","Mein Rasenroboter."],
    ["Beate, 54","Die Telegram-Generalin","Unabhängige Wahrheitsforscherin","„Ich stelle nur Fragen. Warum sind Flugzeuge am Himmel? Warum muss man seine Steuererklärung machen? Und warum antwortest du seit drei Minuten nicht?“","Hat ihren Rauchmelder vorsichtshalber mit Alufolie umwickelt.","kiosk","Warum hast du drei Minuten gebraucht?","Ich habe den Rauchmelder überprüft.","Das steht in meiner Steuererklärung."],
    ["Charlotte, 35","Die Wirtschaftsliberale","Unternehmensberaterin","„Liebe muss sich für beide Seiten rechnen. Ich glaube an Eigenverantwortung, freien Wettbewerb und Eheverträge.“","Hat ihre letzte Beziehung wegen mangelnder Rendite liquidiert.","reise","Was bringst du in die Beziehung ein?","Wachstum und ein bisschen Risikokapital.","Eine offene Rechnung."],
    ["Ronja, 26","Die Berufsaktivistin","Gesellschaftskritikerin","„Ich bin gegen Kapitalismus, Konsumzwang und Leistungsdruck. Meine Eltern finanzieren derzeit mein siebzehntes Semester.“","Möchte die Klassengesellschaft abschaffen, fährt aber ungern zweite Klasse.","city","Was hältst du von Studiengebühren?","Lass uns dagegen demonstrieren.","Ab Semester 17 doppelt."],
    ["Gisela, 62","Die Lokalpolitikerin","Stadtverordnete","„Ich suche einen zuverlässigen Partner. Unser gemeinsames Abendessen müsste allerdings zunächst im zuständigen Ausschuss beraten werden.“","Beantragt bei Beziehungsproblemen eine Vertagung.","forst","Spontan Zeit für ein Abendessen?","Ich beantrage eine Sondersitzung.","Ich hab schon für gestern reserviert."],
    ["Frederike, 39","Die Berufsempörte","Kommentatorin gesellschaftlicher Missstände","„Ich akzeptiere jede Meinung, solange sie meiner entspricht. Diskussionen werden grundsätzlich öffentlich auf Instagram ausgetragen.“","Kann aus einem falsch belegten Brötchen eine gesellschaftspolitische Grundsatzdebatte machen.","petro","Ananas auf Pizza. Deine Meinung?","Ich hole das Ringlicht für die Diskussion.","Mach einfach Käse drüber."],
    ["Monika, 58","Die Traditionalistin","Hausfrau aus Überzeugung","„Ich wünsche mir einen richtigen Mann, der handwerklich begabt ist, die Familie ernährt und selbstverständlich exakt das macht, was ich ihm sage.“","Ihr verstorbener Dackel ist bis heute der Maßstab für sämtliche Männer.","forst","Kannst du eine Küche aufbauen?","Ja, wenn du mir die Richtung vorgibst.","Ich kann eine Küche bestellen."],
    ["Steffi, 32","Die Gewerkschafterin","Betriebsratsvorsitzende","„Ich fordere mindestens 30 Urlaubstage von der Beziehung, geregelte Kuschelzeiten und einen tariflich vereinbarten Anteil an der Fernbedienung.“","Droht bei Unstimmigkeiten mit Warnstreiks im Schlafzimmer.","raben","Wer bekommt die Fernbedienung?","Geregelter Schichtwechsel.","Die bleibt bei mir."],
    ["Marlene, 42","Die Bürokratin","Sachbearbeiterin im Rathaus","„Ein spontanes Date ist grundsätzlich möglich, sofern der entsprechende Antrag vier Wochen vorher schriftlich eingereicht wurde.“","Benötigt für einen Kuss zwei Unterschriften und eine Meldebescheinigung.","kiosk","Wie viele Kopien vom Antrag hast du?","Drei und das Original in Klarsichtfolie.","Ein Foto mit Blitz."],
    ["Patricia, 37","Die Vollzeitfeministin","Podcasterin","„Ich brauche keinen Mann. Ich hätte aber gerne einen, der mir beim Umzug hilft, die Spülmaschine ausräumt und meinen Podcast finanziert.“","Führt eine Excel-Tabelle über die Redeanteile in eurer Beziehung.","city","Darf ich unser Date aufnehmen?","Klar, wir teilen uns die Sendezeit.","Nur meinen Monolog."],
    ["Dominique, 36","Die Domina mit Dienstplan","Filialleiterin","„Ich übernehme gerne die Führung. Beruflich, privat und bei der Auswahl des Restaurants. Wer freiwillig die Küche putzt, bekommt vielleicht eine Belohnung.“","Das sogenannte Safeword lautet „Betriebsrat“.","eiche","Wer sucht das Restaurant aus?","Du. Ich mache danach die Küche.","Ich hab einen Wochenplan."],
    ["Franzi, 28","Die Fußliebhaberin","Podologin","„Andere Frauen schauen dir zuerst in die Augen. Ich schaue auf deine Füße. Gepflegte Zehen und schöne Socken sind für mich ausgesprochen attraktiv.“","Das erste Date findet grundsätzlich im Schuhgeschäft statt.","kiosk","Was trägst du heute für Socken?","Die neuen mit den kleinen Flamingos.","Zwei linke mit Loch."],
    ["Tessa, 30","Die Latexliebhaberin","Versicherungskauffrau","„Tagsüber Hausratversicherung, abends schwarzes Latex. Ich suche jemanden, der Geheimnisse bewahren kann und keine Probleme mit hohen Raumtemperaturen hat.“","Benötigt mehr Silikonspray als eine durchschnittliche Autowerkstatt.","eiche","Kannst du ein Geheimnis für dich behalten?","Mein Tresor hat sogar Klimaanlage.","Ich frage kurz im Gruppenchat."],
    ["Mandy, 34","Die Swingerclub-Stammkundin","Eventmanagerin","„Ich bin offen, experimentierfreudig und liebe es, neue Leute kennenzulernen. Mein Freundeskreis ist sehr, sehr eng miteinander verbunden.“","Die Gästeliste ihres Geburtstags ist erklärungsbedürftig.","raben","Wie viele Leute passen an deinen Tisch?","Ich kann noch zwei Tische dazustellen.","Der Tisch hat nur einen Stuhl."],
    ["Pia, 27","Die Rollenspielexpertin","Erzieherin","„Ich mag Rollenspiele. Heute bist du Feuerwehrmann, morgen Millionär. Übermorgen spielst du einen verantwortungsbewussten Erwachsenen, der endlich den Müll rausbringt.“","Besitzt mehr Kostüme als der örtliche Karnevalsverein.","city","Welche Rolle übernimmst du heute?","Den Erwachsenen mit dem Müllbeutel.","Den schlafenden Hausmeister."],
    ["Nicole, 41","Die Unersättliche","Außendienstmitarbeiterin","„Du solltest ausdauernd, flexibel und körperlich belastbar sein. Ein aktueller Gesundheitscheck wäre von Vorteil.“","Ihre Vorstellungen von einem romantischen Wochenende enthalten kaum Schlaf.","forst","Bist du fit fürs Wochenende?","Ich habe ausgeschlafen und Snacks dabei.","Ab acht bin ich offline."],
    ["Saskia, 31","Die Voyeuristin","Fotografin","„Ich beobachte gerne Menschen. Natürlich nur, wenn alle Beteiligten damit einverstanden sind. Ein bisschen Exhibitionismus beim Partner wäre durchaus willkommen.“","Ihr Lieblingsmöbelstück ist der große Spiegel gegenüber dem Bett.","reise","Darf ich dich fotografieren?","Ja, wenn wir das Bild zusammen aussuchen.","Lieber nur meinen Ausweis."],
    ["Bianca, 38","Die Kuschelterroristin","Floristin","„Körperliche Nähe ist mir extrem wichtig. Idealerweise verbringen wir jede freie Minute miteinander. Auch wenn du schläfst, arbeitest oder gerade auf Toilette bist.“","Ihr Konzept von persönlichem Freiraum beträgt ungefähr sieben Zentimeter.","petro","Wie viel Platz brauchst du auf dem Sofa?","Sieben Zentimeter reichen.","Ein Sofa pro Person."],
    ["Jennifer, 29","Die Uniformliebhaberin","Verwaltungsangestellte","„Männer in Uniform machen mich schwach. Feuerwehr, Polizei, Rettungsdienst – notfalls geht auch ein DHL-Paketzusteller.“","Bestellt auffällig viele Pakete, obwohl sie angeblich nichts braucht.","kiosk","Was machst du beruflich?","Ich liefere Pakete. Auch samstags.","Ich arbeite ausschließlich im Homeoffice."],
    ["Romina, 33","Die Beziehungsanarchistin","Kommunikationsdesignerin","„Ich glaube nicht an klassische Beziehungen. Momentan habe ich zwei Partner, einen emotionalen Wegbegleiter und einen Mann fürs gemeinsame Wandern.“","Für ein Date benötigst du Zugriff auf ihren Google-Kalender.","reise","Wie organisierst du deine Woche?","Schick mir eine Kalendereinladung.","Ich arbeite mit Bierdeckeln."],
    ["Silke, 46","Die Pferdefrau","Bürokauffrau und Pferdemama","„Mein Pferd Amadeus ist mein Ein und Alles. Wenn du zwischen Stallarbeit, Tierarztterminen und Reitturnieren noch einen Platz in meinem Leben findest, freue ich mich.“","Das Pferd besitzt eine bessere Krankenversicherung als du.","forst","Wen begrüßt du zuerst im Stall?","Amadeus. Ich hab Möhren dabei.","Den Traktor."],
    ["Daniela, 36","Die Helikoptermutter","Familienmanagerin","„Meine beiden Kinder, Maximilian-Jeremy und Emilia-Sophie, stehen an erster Stelle. Du solltest pädagogisch wertvoll, allergenfrei und spätestens um 20 Uhr leise sein.“","Du musst dich beim Elternabend um eine Beziehung mit ihr bewerben.","petro","Wie laut bist du nach 20 Uhr?","Ich bestelle per Handzeichen.","Ich probe mit der Band."],
    ["Melanie, 30","Die Hobbydetektivin","Sachbearbeiterin","„Ehrlichkeit ist mir wichtig. Ich möchte einfach nur wissen, wo du bist, mit wem du unterwegs bist und warum deine Arbeitskollegin dein Bild gelikt hat.“","Kennt deinen Stammbaum bereits vor dem ersten Date.","kiosk","Wo warst du gestern um 18:07 Uhr?","Ich habe den Kassenbon noch.","Das wüsste ich auch gern."],
    ["Brigitte, 57","Die Kleingarten-Diktatorin","Vorsitzende des Kleingartenvereins","„Suche einen Mann mit geregeltem Einkommen und Erfahrung im Heckenschnitt. Wildwuchs wird weder im Garten noch in der Beziehung toleriert.“","Hat ihren Gartennachbarn wegen vier Zentimetern Überwuchs angezeigt.","forst","Wie genau misst du beim Heckenschnitt?","Millimetergenau mit Wasserwaage.","Vier Zentimeter gehen immer."],
    ["Steffi, 39","Die WhatsApp-Königin","Teilzeitkraft","„Ich kommuniziere gerne und ausführlich. Wenn mir etwas auf dem Herzen liegt, bekommst du eine kleine Sprachnachricht.“","Die kleine Sprachnachricht dauert 47 Minuten.","city","Hast du kurz Zeit für eine Sprachnachricht?","Ich hab die nächste Stunde frei.","Ja, neun Sekunden."],
    ["Claudia, 51","Die Kreuzfahrt-Omi","Frührentnerin","„Mein Traum ist es, die Welt zu entdecken, ohne das deutsche Frühstücksbuffet verlassen zu müssen. Suche einen reisefreudigen Partner mit gültigem Reisepass.“","Bewertet Sehenswürdigkeiten anhand ihrer Entfernung zum nächsten Buffet.","reise","Was ist dir an einem Hafen wichtig?","Kurze Wege zum Frühstücksbuffet.","Möglichst viele Treppen."],
    ["Jaqueline, 26","Die Reality-TV-Expertin","Gelegenheitsmodel","„Ich bin authentisch, loyal und absolut dramafrei. Mein größter Traum ist die Teilnahme an einer Fernsehshow, in der ich öffentlich mit meinem Freund streiten kann.“","Nennt jede Meinungsverschiedenheit eine emotionale Grenzüberschreitung.","eiche","Wie klären wir unseren ersten Streit?","Vor laufender Kamera mit Werbepause.","In Ruhe unter vier Augen."],
    ["Yvonne, 44","Die Schnäppchenjägerin","Einzelhandelskauffrau","„Für gemeinsame Aktivitäten bin ich jederzeit offen, sofern ein Gutschein existiert oder Payback-Punkte gesammelt werden können.“","Hat ihre letzte Hochzeit am Black Friday gebucht.","kiosk","Hast du einen Gutschein fürs Date?","Zwei für eins, sogar am Wochenende.","Ich zahle gern den vollen Preis."],
    ["Inge, 69","Die Facebook-Rebellin","Rentnerin","„Ich bin jung geblieben und möchte das Leben genießen. Jeden Morgen bekommst du von mir ein wunderschönes Guten-Morgen-Bild mit einer glitzernden Rose.“","Kommentiert deine Urlaubsbilder öffentlich mit „Hast du eigentlich wieder zugenommen?“.","forst","Wie begrüßt du mich morgens?","Mit einer glitzernden Rose.","Mit einer Excel-Datei."],
    ["Lisa, 25","Die Katzenmama","Mediengestalterin","„Meine sieben Katzen sind meine Familie. Du musst ihr Vertrauen gewinnen, bevor wir über eine gemeinsame Zukunft sprechen können.“","Du schläfst auf dem Sofa, weil Garfield seinen festen Platz im Bett hat.","petro","Wie viele Plätze reservierst du?","Neun. Garfield sitzt am Kopfende.","Zwei, die Katzen bleiben daheim."],
    ["Victoria, 32","Die Königsteiner Erbin","Vermögensverwaltung innerhalb der Familie","„Ich bin sehr bescheiden aufgewachsen. Unsere Eltern haben uns beispielsweise beigebracht, den Pool im Winter nicht unnötig zu beheizen.“","War noch nie in einem Supermarkt ohne Frischetheke.","reise","Woran erkennst du ein gutes Hotel?","Der Pool ist auch im Winter warm.","Die Dusche kostet nur einen Euro."],
    ["Jacqueline-Sophie, 29","Die Immobilienmaklerin","Luxury Real Estate Agent","„Suche einen Mann in attraktiver Lage mit solider Substanz und Entwicklungspotenzial. Kleine Schönheitsfehler sind bei günstigen Einstiegskonditionen akzeptabel.“","Bezeichnet deine Einzimmerwohnung als Sanierungsfall mit Potenzial.","city","Wie würdest du deine Wohnung beschreiben?","Kompakt, zentral, mit Ausbaupotenzial.","Ein Loch mit WLAN."],
    ["Melissa, 28","Die Dubai-Auswanderin","Mindset-Coach","„Deutschland hält mich klein. Ich möchte finanziell frei werden und Menschen helfen, ihr volles Potenzial zu entfalten. Mein Onlinekurs kostet aktuell nur 1.999 Euro.“","Wohnt noch bei ihren Eltern in Eschborn.","reise","Wo siehst du uns in fünf Jahren?","Finanziell frei über den Dächern Dubais.","Im Kinderzimmer in Eschborn."],
    ["Verena, 38","Die Weinakademikerin","Selbsternannte Sommelière","„Ich liebe gute Gespräche bei einem hochwertigen Glas Wein. Besonders schätze ich intensive mineralische Noten mit einem eleganten Abgang.“","Entsorgt deinen Tetrapak-Apfelwein als Sondermüll.","forst","Was schmeckst du aus dem Glas heraus?","Schiefer, Birne und einen Hauch Taunus.","Karton mit Schraubverschluss."],
    ["Alexandra, 43","Die SUV-Mutti","Lifestyle-Managerin","„Familie, Sicherheit und Umweltbewusstsein liegen mir sehr am Herzen. Deshalb bringe ich meine Kinder jeden Morgen mit meinem 2,8 Tonnen schweren SUV zur 300 Meter entfernten Schule.“","Benötigt drei Parkplätze, um sich wohlzufühlen.","kiosk","Wie kommen wir die 300 Meter zum Kiosk?","Ich halte drei Parkplätze frei.","Wir laufen einfach."],
    ["Petra, 55","Die Esoterik-Hexenmeisterin","Fernheilpraktikerin","„Ich kann deine Aura reinigen, deine frühere Existenz analysieren und anhand deiner Handlinien feststellen, ob du unter Bindungsängsten leidest.“","Ihr WLAN-Passwort lautet „Quantenheilung2026“.","eiche","Welche Farbe hat deine Aura?","Violett mit einem Hauch WLAN.","Werkseinstellung Grau."],
    ["Dörte, 64","Die Kieler Weltenbummlerin","Seit gefühlt 40 Jahren im Ruhestand","„Ich komme aus Kiel und bin dort eine der jüngeren Einwohnerinnen. Ich suche einen dynamischen Mann für Wassergymnastik, Busreisen und das tägliche Beobachten der Müllabfuhr.“","Hält 18:30 Uhr für eine unverantwortlich späte Abendessenszeit.","reise","Wann sollen wir zu Abend essen?","16 Uhr, nach der Wassergymnastik.","Kurz vor Mitternacht."],
    ["Kelly, 34","Die East-London-Hooliganbraut","Pub-Betreiberin","„West Ham ist meine große Liebe. Du kannst gerne die zweite werden. Ich mag britischen Humor, Fußball und romantische Wochenenden bei regnerischen Auswärtsspielen.“","Hat ihrem Ex einen lebenslangen Platzverweis erteilt.","raben","Welche Farben trägst du am Samstag?","Claret und Blue. Und einen Regenschirm.","Mein weißes Tottenham-Trikot."],
    ["Gertrud, 83","Die Erbschaftsspezialistin","Rentnerin und Immobilienbesitzerin","„Ich suche einen jungen, attraktiven und handwerklich begabten Mann. Ich besitze drei Mehrfamilienhäuser, eine Ferienwohnung und einen reparaturbedürftigen Treppenlift.“","Das Testament wird nach jedem Streit neu geschrieben.","forst","Kennst du dich mit Treppenliften aus?","Ja, ich bringe mein Werkzeug mit.","Ich nehme immer die Treppe."],
    ["Angela, 45","Die Bürgermeisterkandidatin","Selbsternannte Retterin Schwalbachs","„Mein Ziel ist es, Schwalbach wieder großartig zu machen. Kostenloser Apfelwein, verpflichtende Darts-Kurse und ein Nachtbürgermeister für jede Kneipe. Als mein Partner würdest du automatisch Teil meines Wahlkampfteams.“","","eiche","Welches Amt möchtest du haben?","Nachtbürgermeister der Eiche.","Beauftragter für frühe Sperrstunden."]
  ].map(([name,title,job,bio,flag,place,question,yes,no],id)=>({
    id,name,title,job,bio,flag,place,question,yes,no,likes:Math.random()<.54,chat:[]
  }));
  const deck=people.slice(),matches=[],passed=[],sent=[];
  let date=null,pin=null,likes=0;
  const root=document.createElement('section');
  root.id='taunusMatch';root.hidden=true;$('phoneScroll').append(root);
  function node(parent,tag,style,text){
    const el=document.createElement(tag);el.className=style;
    if(text)el.textContent=text;
    parent.append(el);return el
  }
  function button(parent,label,fn,style=''){
    const el=node(parent,'button',style,label);el.type='button';el.onclick=fn;return el
  }
  const tab=button($('phoneApps'),'TaunusMatch',()=>{page(root.id);browse()});
  tab.id='matchTab';tab.setAttribute('aria-controls',root.id);
  tab.innerHTML='<b>♥</b>TaunusMatch';$('guideTab').before(tab);
  function portrait(parent,p){
    const art=node(parent,'div','tmArt');
    art.style.backgroundImage='url('+sheets[Math.floor(p.id/10)]+')';
    art.style.backgroundPosition=(p.id%5)*25+'% '+(Math.floor(p.id/5)%2)*100+'%';
    art.setAttribute('role','img');art.setAttribute('aria-label','Porträt von '+p.name);
    return art
  }
  function screen(mode){
    root.replaceChildren();$('phoneScroll').scrollTop=0;
    const nav=node(root,'div','tmNav');
    button(nav,'♥ TaunusMatch',browse,mode==='deck'?'tmHot':'');
    button(nav,'Matches · '+matches.length,inbox,mode==='chat'?'tmHot':'');
    if(date&&mode==='deck')button(root,'♡ '+date.name+' · '+site(date).title,()=>chat(date),'tmLink')
  }
  function details(p){
    node(root,'b','tmTitle',p.title);
    node(root,'div','tmJob',p.job);
    node(root,'p','tmBio',p.bio);
    if(p.flag)node(root,'p','tmFlag','⚑ Red Flag · '+p.flag)
  }
  function browse(){
    screen('deck');
    const p=deck[0];
    if(!p){
      node(root,'h2','','Alle Profile gesehen');
      node(root,'p','tmBio',matches.length+' Matches · '+sent.length+' offene Likes');
      if(passed.length)button(root,'Übersprungene erneut ansehen',()=>{deck.push(...passed.splice(0));browse()},'tmHot');
      button(root,'Zu den Matches',inbox);return
    }
    const card=node(root,'div','tmCard'),art=portrait(card,p);
    const caption=node(card,'div','tmCaption');
    node(caption,'strong','',p.name);node(caption,'small','',deck.length+' übrig');
    const badge=node(card,'span','tmBadge');
    const row=node(root,'div','tmRow');
    button(row,'✕  Weiter',()=>choose(false));button(row,'♥  Like',()=>choose(true),'tmHot');
    details(p);
    let start=null,dx=0;
    function reset(){start=null;dx=0;card.style.transform='';badge.textContent=''}
    card.onpointerdown=e=>{
      if(e.button!==0||start!==null)return;
      start=e.clientX;card.setPointerCapture(e.pointerId)
    };
    card.onpointermove=e=>{
      if(start===null)return;
      dx=e.clientX-start;
      card.style.transform='translateX('+dx+'px) rotate('+dx/20+'deg)';
      badge.textContent=Math.abs(dx)<15?'':dx>0?'LIKE':'WEITER';
      badge.style.color=dx>0?'#84ffd1':'#ffafbc'
    };
    card.onpointercancel=reset;
    card.onpointerup=e=>{
      if(start===null)return;
      const delta=e.clientX-start;reset();if(Math.abs(delta)>50)choose(delta>0)
    };
    function choose(like){
      if(deck[0]!==p)return;
      deck.shift();
      if(!like){passed.push(p);browse();return}
      if(++likes>1&&!p.likes){sent.push(p);browse();node(root,'span','tmNotice','♥ Like gesendet');return}
      matches.unshift(p);p.chat.push(p.question);screen('chat');
      node(root,'h2','tmLove','Ihr habt ein Match!');
      portrait(root,p);node(root,'b','tmTitle',p.name+' mag dich auch.');
      button(root,'Nachricht lesen',()=>chat(p),'tmHot');button(root,'Weiterwischen',browse)
    }
  }
  function inbox(){
    screen('chat');
    if(!matches.length)node(root,'p','tmBio','Wische nach rechts, wenn dir ein Profil gefällt. Bei einem gegenseitigen Like könnt ihr schreiben.');
    for(const p of matches){
      const b=button(root,'',()=>chat(p),'tmPerson');
      portrait(b,p);const label=node(b,'span','',p.name);
      node(label,'small','',date===p?'Verabredet · '+site(p).title:p.result||p.chat.at(-1))
    }
    if(sent.length)node(root,'p','tmJob',sent.length+' Likes ohne Antwort')
  }
  const site=p=>placesArt.entries.get(p.place);
  function unpin(){
    if(pin&&target===pin){target=null;$('target').hidden=true}
    pin=null;date=null
  }
  function chat(p){
    screen('chat');
    const head=node(root,'div','tmPerson');portrait(head,p);node(head,'strong','',p.name);
    p.chat.forEach((v,i)=>node(root,'p',i%2?'tmMe':'tmThem',v));
    if(p.chat.length===1){
      for(const answer of (p.id%2?[p.no,p.yes]:[p.yes,p.no]))button(root,answer,()=>{
        p.good=answer===p.yes;
        p.chat.push(answer,(p.good?'Du verstehst mich! ':'Das diskutieren wir besser persönlich. ')+'Treffen wir uns vor dem Eingang? '+site(p).title+' wäre mein Vorschlag.');
        chat(p)
      })
    }else if(!p.result){
      if(date===p){
        button(root,'Treffpunkt markieren',()=>mark(p),'tmHot');
        if(!restriction())button(root,'Mit Uber hinfahren',()=>ride(p.place));
        button(root,'Treffen absagen',()=>{unpin();chat(p)})
      }else if(date)button(root,'Aktives Date mit '+date.name,()=>chat(date));
      else button(root,'Treffen zusagen',()=>{date=p;mark(p)},'tmHot')
    }else node(root,'p','tmFlag',p.result);
    const more=node(root,'details','');node(more,'summary','','Profil ansehen');node(more,'p','tmBio',p.title+' · '+p.job+' '+p.bio+(p.flag?' ⚑ '+p.flag:''))
  }
  function mark(p){
    close();if(pubRoom.inside)pubRoom.exit();
    setTarget(['♥ '+p.name+' · '+site(p).title,'pub',...site(p).xy]);pin=target;
    say('TAUNUSMATCH','Triff '+p.name.split(',')[0]+' zu Fuß vor dem Eingang. Dort Aktion drücken.')
  }
  function near(){
    if(!date||driving||pubRoom.inside||mission||city.wanted)return false;
    const [x,y]=site(date).xy;return Math.hypot(pos.x-x,pos.y-y)<5.25
  }
  function draw(){
    if(!date||pubRoom.inside)return;
    const [x,y]=site(date).xy;
    c.save();c.font='900 25px system-ui';c.textAlign='center';c.lineWidth=4;c.strokeStyle='#401334';c.fillStyle='#ff659d';
    c.strokeText('♥',sx(x),sy(y)-30);c.fillText('♥',sx(x),sy(y)-30);c.restore()
  }
  function meet(){
    if(!near())return;
    const p=date;openPhone();page(root.id);screen('chat');
    node(root,'h2','',p.name);portrait(root,p);
    node(root,'p','tmThem','„Da bist du ja! Was machen wir jetzt?“');
    for(const line of ['Erst mal reingehen und quatschen.','Eine Runde durch Schwalbach laufen.','Ich wollte nur kurz Hallo sagen.'])button(root,line,()=>{
      const brief=line.startsWith('Ich'),warm=p.good&&!brief;
      p.chat.push(line,brief?'Dann bis demnächst!':warm?'Die Zeit mit dir ging viel zu schnell vorbei. Nächstes Mal suchst du aus!':'Lustig war’s! Den Rest belassen wir lieber bei Freundschaft.');
      p.result=brief?'Kurzes Treffen':warm?'♥ Zweites Date in Aussicht':'Freundschaft';
      unpin();chat(p)
    })
  }
  return {draw,meet,hint:()=>near()?'Date mit '+date.name.split(',')[0]:''}
}



// Private local economy. Online mode shares stickers only.
function createTownApps({page,open,close,restriction}){
  const cycle=180,owned=new Map();
  let elapsed=0,completed=0,earnings=0,receipt='',lastJob='',filter='Alle';
  const sites=new Map(),num=n=>(n>0?'+':'')+n+' €';
  function add(id,name,kind,price,rate,art,quote){
    sites.set(id,{id,name,kind,price,rate,art,quote})
  }
  add('kiosk','Schwalbacher Kiosk','Handel',110,9,'bag','Das Paketlager ist voll. Der Umsatz kommt vom Kaffee beim Suchen.');
  add('petro','Pizza Petro','Gastro',175,13,'pizza','Der Ofen läuft. Für die letzte Meile haben wir dich.');
  add('city','City Kebap Haus','Gastro',245,18,'mehmet','Mehmet fragt schon mal, ob du die Rendite mitnehmen willst.');
  add('forst','Zum Forsthaus','Gastro',310,21,'Diplomatenplatte','Die Diplomatenteller laufen besser als die Friedensgespräche.');
  add('hira','Historisches Rathaus','Gastro',480,31,'Handkäs','Hier geht ein Handkäs schneller durch als jeder Antrag.');
  add('raben','Zum Raben','Kneipe',370,26,'marina','Marina bleibt Chefin. Du darfst den Deckel unterschreiben.');
  add('eiche','Kult Eiche','Kneipe',270,19,'diana','Diana verkauft nur Getränke. Das ist Absicht.');
  add('shell','Shell am Westring','Handel',650,42,'car','Der Gewinn kommt aus dem Shop. Vor allem aus den belegten Brötchen.');
  add('eingang','Naturbad Schwalbach','Freizeit',140,-8,'activities','Minusgeschäft! Das Wasser ist kostenlos. Der Rest leider nicht.');
  add('sport','Sportplatz','Freizeit',220,11,'clubs','Der Kiosk am Spielfeldrand finanziert die Kreide für die Linien.');
  const listings=[
    [197504738,'REWE · Marktplatz',560,37],[252264668,'REWE · Süd',510,34],
    [170269405,'Aldi Süd',510,33],[38228522,'PENNY Schwalbach',390,26],
    [235477127,'Lidl · Süd',460,30],[150906035,'Lidl · Ost',475,31],
    [2928016002,'Mis Supermarkt',255,17],[7327702875,'Netto Marken-Discount',430,29],
    [10902199332,'Jimmy’s Treff',290,22,'Kneipe','pub'],
    [2648195877,'Eiscafe Dolomiti',165,12,'Gastro','food'],
    [253288242,'Limes-Apotheke',380,25,'Handel','town'],
    [252596187,'Taunus Apotheke',405,27,'Handel','town'],
    [8192269604,'Woolworth',520,36,'Handel','bag'],
    [1826656523,'Blumen Buchholz',90,7,'Handel','town'],
    [3288024708,'Arslan Schreibwaren',75,6,'Handel','form'],
    [10819967238,'FRISTO Getränkemarkt',330,23,'Handel','Bier']
  ];
  for(const [id,name,price,rate,kind='Supermarkt',art='bag'] of listings){
    const poi=D.p.find(p=>p[4]===id);if(!poi)continue;
    add(String(id),name,kind,price,rate,art,kind==='Supermarkt'?'Der Pfandautomat hat heute nur zwei Flaschen abgelehnt. Ein Rekord.':
      ({Handel:'Laufkundschaft inklusive. Die Baustelle vor der Tür ist nur vorübergehend. Seit 2008.',Kneipe:'Aus einem schnellen Feierabendbier werden hier regelmäßig drei.',Gastro:'Die Schlange vor dem Laden ist unsere beste Werbung.'})[kind]);
    sites.get(String(id)).xy=[poi[2],poi[3]]
  }
  function point(id){
    const s=sites.get(id);
    // Pitch 13044536, west of the outdoor pool.
    const [x,y]=s.xy||(id==='sport'?[-774.2,37.64]:id==='hira'?hallSite.entry:placesArt.entries.get(id).xy);
    const v=safePoint(x,y);
    return {...v,street:s.name}
  }
  function stopAt(id){
    const q=point(id);
    for(const radius of [1.6,2.8,4,0,6,9]){
      for(let i=0;i<12;i++){
        const x=q.x+radius*Math.cos(i*Math.PI/6),y=q.y+radius*Math.sin(i*Math.PI/6);
        if(!city.walkBlocked(x,y))return {x,y,street:q.street}
      }
    }
    return q
  }
  function balance(){
    $('phoneMoney').textContent=cash+' €';adventure.wallet();
    document.dispatchEvent(new Event('ss-save'))
  }
  function tick(dt){
    if(!owned.size||!active||mapOpen||document.hidden||adventure.panel)return;
    elapsed+=dt;if(elapsed<1)return;
    const seconds=Math.floor(elapsed);elapsed-=seconds;
    let due=0,count=0;
    for(const [id,left] of owned){
      const next=left-seconds;
      if(next<=0){due+=sites.get(id).rate;count++}
      owned.set(id,next<=0?cycle+next:next)
    }
    if(!count)return;
    const delta=Math.max(-cash,due);cash+=delta;earnings+=delta;
    receipt=count+(count===1?' Betrieb · ':' Betriebe · ')+num(delta)+(due<delta?' · Verlust auf Guthaben begrenzt':'');
    balance();if(!mission&&!pubRoom.inside)say('IMMOTAUNUS',receipt)
  }
  function state(){return {owned:[...owned],completed,earnings,lastJob,receipt}}
  function restore(s){
    owned.clear();elapsed=0;
    for(const row of s?.owned||[])if(Array.isArray(row)&&sites.has(row[0])&&row[1]>0&&row[1]<=cycle)owned.set(row[0],Number(row[1]));
    completed=s?.completed||0;earnings=s?.earnings||0;lastJob=s?.lastJob||'';receipt=s?.receipt||''
  }
  function el(root,tag,txt='',cls=''){
    const node=document.createElement(tag);node.className=cls;node.textContent=txt;root.append(node);return node
  }
  function button(root,label,run,cls=''){
    const b=el(root,'button',label,cls);b.type='button';b.onclick=run;b.disabled=!run;return b
  }
  function app(id,name,path,render){
    const root=el($('phoneScroll'),'section','','townApp');root.id=id;root.hidden=true;
    const tab=button($('phoneApps'),name,()=>{page(id);render()});tab.id=id+'Tab';
    const icon=document.createElement('b');
    icon.innerHTML='<svg viewBox="0 0 32 32" width="70%" height="70%" fill="none" stroke="#fff3d4" stroke-width="2.4" stroke-linejoin="round"><path d="'+path+'"/></svg>';
    tab.prepend(icon);return root
  }
  const estate=app('immo','ImmoTaunus','M3 16 16 4 29 16M7 13v15h18V13M13 28V18h6v10',()=>market());
  const jobs=app('schaff','SchaffWas','M3 10h26v17H3zM11 10V5h10v5M3 15l13 5 13-5M16 17v6',()=>jobList());
  function header(root,title,art,caption){
    root.replaceChildren();$('phoneScroll').scrollTop=0;
    const head=el(root,'div','','bizHero'),pic=el(head,'div');
    drawIntroArt(pic,art);
    pic.innerHTML=pic.innerHTML.replaceAll('comic',root.id+'Panel');pic.querySelector('svg').setAttribute('preserveAspectRatio','xMidYMid slice')
    const words=el(head,'div');el(words,'small',root===estate?'IMMO TAUNUS':'SCHAFF WAS');
    el(words,'h2',title);el(words,'strong',caption)
  }
  function bubble(root,who,msg,mine=false){
    const b=el(root,'div','','bizBubble'+(mine?' mine':''));el(b,'strong',who);el(b,'span',msg)
  }
  function market(){
    const total=[...owned.keys()].reduce((v,id)=>v+sites.get(id).rate,0);
    header(estate,'ImmoTaunus','town',owned.size+' im Besitz · '+num(total)+' / 3 Min.');
    el(estate,'p','Abrechnung je Betrieb nach 3 aktiven Spielminuten. Verluste höchstens bis 0 €. Besitz gilt für diesen Spielstand.');
    if(receipt)el(estate,'p','Letzte Buchung · '+receipt,'bizNote');
    const filters=el(estate,'div','','bizFilters');
    for(const type of ['Alle','Besitz','Gastro','Kneipe','Supermarkt','Handel','Freizeit'])
      button(filters,type,()=>{filter=type;market()},filter===type?'accent':'');
    const list=[...sites.values()].filter(s=>filter==='Alle'||filter===s.kind||filter==='Besitz'&&owned.has(s.id)).sort((a,b)=>a.price-b.price);
    if(!list.length)el(estate,'p','Noch keine Betriebe. Schau unter „Alle“ nach deinem ersten Laden.');
    for(const s of list){
      const b=button(estate,'',()=>detail(s),'bizLine');
      el(b,'strong',s.name);el(b,'span',num(s.rate),s.rate<0?'minus':'plus');
      el(b,'small',s.kind+' · '+(owned.has(s.id)?'Deins · noch '+owned.get(s.id)+' s':s.price+' €'))
    }
  }
  function detail(s,confirm=false){
    const mine=owned.has(s.id),price=mine?Math.floor(s.price*.7):s.price;
    header(estate,s.name,s.art,num(s.rate)+' alle 3 Min.');
    bubble(estate,'Maklerbüro Taunus',s.quote);
    const verb=mine?'Verkaufen':'Kaufen',can=mine||cash>=price;
    el(estate,'p',(mine?'Rückkauf zu 70 %':'Kaufpreis')+' · '+price+' €'+(can?' · Danach '+(cash+(mine?price:-price))+' €':' · Dir fehlen '+(price-cash)+' €'));
    if(confirm)bubble(estate,'Vertrag',mine?'Du gibst den Betrieb und seine künftigen Einnahmen ab.':s.rate<0?'Du verpflichtest dich, das Defizit zu tragen. Wirklich kaufen?':'Der Betrieb gehört nach Zahlung dir. Unterschreiben?');
    button(estate,confirm?'Vertrag unterschreiben · '+price+' €':verb+' · '+price+' €',!can?null:()=>{
      if(!confirm)return detail(s,true);
      if(owned.has(s.id)!==mine||!mine&&cash<price)return market();
      if(mine)owned.delete(s.id);else owned.set(s.id,cycle);
      cash+=mine?price:-price;receipt=s.name+' · '+num(mine?price:-price);balance();
      header(estate,mine?'Verkauft!':'Schlüsselübergabe',s.art,s.name);
      bubble(estate,'ImmoTaunus',mine?'Der Erlös ist auf deinem Konto.':s.rate<0?'Glückwunsch. Du bist jetzt der kommunale Haushalt.':'Der Laden gehört dir. Erste Abrechnung in drei Spielminuten.');
      button(estate,'Zum Markt',market,'accent')
    },'accent');
    if(!confirm&&!pubRoom.inside)button(estate,'Auf der Karte markieren',()=>{
      const q=point(s.id);close();setTarget([s.name,'shop',q.x,q.y]);showMap(true)
    });
    button(estate,confirm?'Abbrechen':'Zurück',()=>confirm?detail(s):market())
  }
  // Title, pickup, delivery, sender, recipient, comic, request, reply.
  const offers=[
    ['Die digitale Akte','3288024708','hira','Frau Heft','Herr Schmitt','form','Bring die ausgedruckte Digitalstrategie ins historische Rathaus. Bitte nicht knicken, der QR-Code ist auf Seite 83.','Super. Jetzt scanne ich das Ganze wieder ein.'],
    ['Auswärtsbier','raben','eiche','Marina','Diana','Bier','Diana braucht den Leergutschlüssel. Hängt am Flaschenöffner. Der hängt an der Kiste. Nimm die Kiste mit.','Den Schlüssel hab ich. Jetzt fehlt nur noch das Leergut.'],
    ['Die Mietpreisbremse','kiosk','city','Buggy','Mehmet','bag','Bei mir liegt ein Paket für Mehmet. Aufschrift „Mietpreisbremse“. Ist erstaunlich leicht.','Nur die Bedienungsanleitung? Die Bremse kommt bestimmt nach.'],
    ['Haushaltsloch','hira','eingang','Frau Kasse','Bademeister Uwe','activities','Bring das Flickzeug zum Naturbad. Im Haushalt ist schon wieder ein Loch.','Hervorragend. Fürs Becken nehmen wir dann den Nachtragshaushalt.'],
    ['Schiri in Not','sport','kiosk','Trainer Rudi','Bagira','clubs','Bring die defekte Pfeife zur Retoure. Sie funktioniert nur bei Fouls vom Gegner.','Laut Hersteller ist das die Heimspiel-Edition.'],
    ['Kalte Koalition','2648195877','10902199332','Gina','Jimmy','food','Drei Kugeln Eis zu Jimmy. Jede Sorte will ganz oben sitzen.','Eine stabile Mehrheit aus Vanille und Schoko. Zitrone ist ausgetreten.'],
    ['Wende beim Verkehr','shell','petro','Manni','Petro','car','Die neue Radwegplanung muss zu Petro. Er hat als Einziger einen Tisch für den ganzen Plan.','Die Strecke endet mitten in meiner Küche. Immerhin gibt es hier Parkplätze.'],
    ['Sondersitzung','petro','forst','Petro','Frau Vorsitz','pizza','Die Pizza zur Sitzung der AG „Kürzere Sitzungen“ muss los. Die sitzen schon seit gestern.','Perfekt. Über die Verteilung stimmen wir nach der Mittagspause ab.'],
    ['Einmal danke sagen','1826656523','raben','Lilli','Marina','marina','Bring Marina diesen Strauß vom Stammtisch. Bitte sag ihr, wir kommen heute wirklich nur auf eins.','Die meinen ein Fass, oder?'],
    ['Transparenzoffensive','8192269604','197504738','Toni','Frau Klar','bag','Bring die Milchglasfolie zur Bürgersprechstunde am REWE.','Endlich kann der Ausschuss für Transparenz ungestört arbeiten.']
  ].filter(j=>sites.has(j[1])&&sites.has(j[2]));
  const distance=(a,b)=>Math.hypot(a.x-b.x,a.y-b.y);
  function offer(row){
    const [title,from,to,sender,recipient,art,request,reply]=row;
    const a=stopAt(from),b=stopAt(to),meters=Math.round(distance(a,b));
    return {title,a,b,sender,recipient,art,request,reply,meters,pay:15+Math.round(meters/24)}
  }
  function jobList(){
    if(mission?.type==='schaff')return chat(mission.job);
    header(jobs,'SchaffWas','taxi',completed+' erledigt');
    if(lastJob)el(jobs,'p','Zuletzt · '+lastJob,'bizNote');
    const blocked=restriction()||(pubRoom.inside?'Geh zum Annehmen nach draußen.':'');
    el(jobs,'p',blocked||'Zu Fuß oder mit Auto. An der Markierung anhalten und Aktion drücken. Manche Empfänger handeln nach.');
    const sorted=offers.map(offer).sort((a,b)=>distance(pos,a.a)-distance(pos,b.a));
    for(const j of sorted){
      const b=button(jobs,'',()=>chat(j),'bizLine');
      el(b,'strong',j.title);el(b,'span',j.pay+' €','plus');
      el(b,'small',j.a.street+' → '+j.b.street);
      el(b,'small',Math.round(distance(j.a,pos))+' m zur Abholung · '+j.meters+' m Lieferung')
    }
  }
  function chat(j){
    const current=mission?.job===j;
    header(jobs,j.title,j.art,j.pay+' € · '+j.meters+' m');
    bubble(jobs,j.sender,j.request);
    el(jobs,'p',j.a.street+' → '+j.b.street,'bizNote');
    if(!current){
      const blocked=restriction()||(pubRoom.inside?'Bitte draußen annehmen.':'');
      if(blocked)el(jobs,'p',blocked);
      button(jobs,'Mach ich für '+j.pay+' €',blocked?null:()=>{
        if(restriction()||pubRoom.inside)return;
        j.bargain=Math.random()<.45;
        mission={...j.a,type:'schaff',pickup:true,job:j};
        city.updatePanel();chat(j)
      },'accent');
      button(jobs,'Andere Jobs',jobList);return
    }
    bubble(jobs,'Du','Mach ich für '+j.pay+' €.',true);
    bubble(jobs,j.sender,'Abgemacht! Ich warte bei „'+j.a.street+'“.');
    if(!mission.pickup){
      bubble(jobs,'Du','Hab es abgeholt. Bin unterwegs!',true);
      bubble(jobs,j.recipient,'Du findest mich bei „'+j.b.street+'“.')
    }
    if(j.arrived&&distance(pos,j.b)<=5&&(!driving||Math.abs(carSpeed)<=1.4)){
      bubble(jobs,j.recipient,j.reply);
      if(j.bargain){
        const low=Math.floor(j.pay*.75),mid=Math.round((j.pay+low)/2);
        bubble(jobs,j.recipient,'Die Buchhaltung hat spontan den Rotstift entdeckt. Gehen auch '+low+' €?');
        button(jobs,'Na gut. '+low+' €',()=>pay(j,low,'Danke! Du rettest den Quartalsbericht.'));
        button(jobs,'Treffen wir uns bei '+mid+' €?',()=>pay(j,mid,'Ein Kompromiss. Dafür gründen wir sonst drei Arbeitsgruppen.'),'accent');
        button(jobs,'Abgemacht waren '+j.pay+' €!',()=>pay(j,j.pay,'Stimmt. Dann streiche ich die Kekse aus dem Budget.'))
      }else button(jobs,'Übergeben · '+j.pay+' € kassieren',()=>pay(j,j.pay,'Hier ist dein Geld. Danke!'),'accent');
      $('phoneScroll').scrollTop=$('phoneScroll').scrollHeight
    }else{
      button(jobs,mission.pickup?'Zur Abholung':'Zum Empfänger',close,'accent');
      button(jobs,'Auftrag abbrechen',()=>{
        bubble(jobs,'SchaffWas','Wirklich ohne Lohn abbrechen?');
        button(jobs,'Ja, abbrechen',()=>{if(mission?.job===j)adventure.endTaxi();jobList()});
        button(jobs,'Weiterarbeiten',()=>chat(j));
        $('phoneScroll').scrollTop=$('phoneScroll').scrollHeight
      })
    }
  }
  function pay(j,sum,reply){
    if(mission?.job!==j||!j.arrived||distance(pos,j.b)>5)return;
    cash+=sum;completed++;lastJob=j.title+' · +'+sum+' €';
    adventure.endTaxi();balance();
    header(jobs,'Erledigt!',j.art,'+'+sum+' €');
    bubble(jobs,j.recipient,reply);button(jobs,'Weitere Jobs',jobList,'accent');button(jobs,'Zurück ins Spiel',close)
  }
  function progress(){
    const j=mission.job;
    if(distance(pos,mission)>5){say('SCHAFFWAS',mission.street+' · '+Math.round(distance(pos,mission))+' m');return}
    if(driving&&Math.abs(carSpeed)>1.4){say('SCHAFFWAS','Bitte erst anhalten.');return}
    if(mission.pickup){
      mission={...j.b,job:j,type:'schaff',pickup:false};
      say(j.sender,'Danke! Jetzt zu '+j.recipient+' · '+j.b.street)
    }else{
      j.arrived=true;open();page(jobs.id);chat(j)
    }
  }
  function draw(){
    const {job:j,pickup}=mission;
    for(const [q,who,id,next] of [[j.a,j.sender,12,pickup],[j.b,j.recipient,25,!pickup]]){
      if(!pickup&&q===j.a)continue;
      const x=sx(q.x),y=sy(q.y);
      if(x<-45||x>W+45||y<-45||y>H+70)continue;
      const unit=Math.max(15,zoom*1.52);
      c.save();drawCitizen(c,x,y,unit,Math.atan2(pos.x-q.x,q.y-pos.y),0,id,next?'#ff785f':'#7a69d6');
      c.font='bold 12px system-ui';c.textAlign='center';c.textBaseline='middle';
      const w=c.measureText(who).width+16,top=y-unit*.87-21;
      c.fillStyle='#24152f';c.fillRect(x-w/2,top,w,19);
      c.fillStyle=next?'#ffcb71':'#dbcdff';c.fillText(who,x,top+9);
      c.restore()
    }
  }
  return {state,restore,tick,progress,draw}
}


// The last field indexes the original 5 × 4 sheet, independent of collection order.
function createAlbum(page){
  const plaza=marketSquare.xy;
  const cards=[
    ['Peter Nikolaus Specht','1860–1958','Bürgermeister von 1913 bis 1930. Schwalbach verlieh ihm 1951 die Ehrenbürgerwürde.','Im Flur des historischen Rathauses',['hira',292,215],0],
    ['J. Elmer Spyglass','1877–1957','Der US-amerikanische Sänger arbeitete am amerikanischen Generalkonsulat in Frankfurt.','Vor der Musikschule',plaza(134,-12),1],
    ['Jakob Adam','1884–1955','Der Gemeindevertreter wurde 1956 posthum zum Ehrenbürger ernannt.','Am Bürgerhaus zur Platzseite',plaza(79,35),2],
    ['Georg Leber','1920–2012','Der Bundesminister eröffnete 1970 die Limesbahn.','Am oberen Zugang zur S-Bahn',plaza(26,5),3],
    ['Johann Birkelbach','1880–1964','Betriebsrat und Politiker. Die Nationalsozialisten verfolgten ihn wegen seines politischen Engagements.','Westlich der Stadtbücherei',plaza(58,1),4],
    ['Else Wolz','1908–1983','Die Schauspielerin wurde in Schwalbach geboren und stand auf der Bühne und vor der Kamera.','An der Ostseite des Bürgerhauses',plaza(116,28),5],
    ['Joki Freund','1926–2012','Der Saxophonist lebte in Schwalbach und prägte den deutschen Modern Jazz.','In der Kult Eiche beim Dartautomaten',['eiche',423,302],6],
    ['Hans Weilbächer','1933–2022','Der Eintracht-Spieler und deutsche Nationalspieler wohnte viele Jahre in Schwalbach.','Auf dem Sportplatz westlich des Naturbads',[-808,-17],7],
    ['Holger Trimhold','geb. 1953','Der frühere Bundesligaspieler trainierte von 1991 bis 1994 den FC Schwalbach.','Bei der Trainerbank am Spielfeldrand',[-824,17],11],
    ['Norbert Nachtweih','geb. 1957','Nach Stationen bei Eintracht Frankfurt und Bayern München spielte er auch beim FC Schwalbach.','Am Vereinsheim auf der Naturbadseite',[-729,-25],12],
    ['Nico Frommer','geb. 1978','Während seiner Zeit bei Eintracht Frankfurt wohnte der Profifußballer in Schwalbach.','An der Sportplatz-Zufahrt',[-716,5],18],
    ['Thomas Mann','geb. 1946','Der Schwalbacher CDU-Politiker vertrat Deutschland viele Jahre im Europäischen Parlament.','Seitlich am neuen Rathaus',plaza(55,20),9],
    ['Thomas Royen','geb. 1947','Der Mathematiker und Statistiker wurde mit dem Beweis der Gaußschen Korrelationsungleichung international bekannt.','Nahe der Sporthalle der Albert-Einstein-Schule',[-200,600],10],
    ['Claudia Ludwig','geb. 1960','Fernsehmoderatorin, Tierschützerin und Kommunalpolitikerin in Schwalbach.','Im Grünen nördlich vom Naturbad',[-618,-19],13],
    ['Joachim Helfer','geb. 1964','Der Schriftsteller wuchs in Schwalbach auf. Sein erster Roman heißt „Du Idiot“.','Auf der Platzseite der Bücherei',plaza(78,5),14],
    ['Nele Neuhaus','geb. 1967','Die Autorin lässt in ihren Taunuskrimis auch Orte aus der Region lebendig werden.','In einer Gasse nahe der Alten Schule',[288,683],15],
    ['Nancy Faeser','geb. 1970','Die in Schwalbach aufgewachsene Politikerin war von 2021 bis 2025 Bundesinnenministerin.','Am Rathauseingang beim runden Platz',plaza(97,41),16],
    ['Sabrina Setlur','geb. 1974','Die deutsche Rapperin ist in Schwalbach aufgewachsen.','Beim Graffiti am südlichen Bahnzugang',plaza(39,36),17],
    ['Hermann und Erwin Moos','Hermann 1925–2004 · Erwin 1931–2002','Die Brüder gehörten zu den Gründern des Radrennens „Rund um den Henninger-Turm“.','Am Fahrradständer auf dem Marktplatz',plaza(8,3),19],
    ['Manfred Seel','1946–2014','Stadtarchiv · Nach seinem Tod ermittelten Behörden wegen des Verdachts mehrerer Tötungsdelikte. Ein Strafprozess gegen ihn fand nicht statt.','Beim Archiv auf der Rückseite des Rathauskomplexes',plaza(87,84),8]
  ];
  const art='album-40c936ca436a.png',awards={5:25,10:50,15:75,20:150};
  const found=new Set(),paid=new Set(),spots=[];
  const root=document.createElement('section'),tab=document.createElement('button'),toast=document.createElement('aside');
  root.id='albumPage';root.hidden=true;$('phoneScroll').append(root);
  tab.id='albumTab';tab.innerHTML='<b>✒</b>Autogramme';$('phoneApps').append(tab);
  toast.id='albumFound';toast.hidden=true;toast.setAttribute('role','status');document.body.append(toast);
  const el=(parent,type,txt,cls='')=>{const e=document.createElement(type);e.className=cls;e.textContent=txt;parent.append(e);return e};
  function restore(state){
    found.clear();paid.clear();
    for(const i of state?.found||[])if(Number.isInteger(i)&&cards[i])found.add(i);
    for(const n of [5,10,15,20])if(found.size>=n||state?.paid?.includes(n))paid.add(n);
    if(!spots.length)for(const card of cards){
      const [x,y,z]=card[4];
      if(z!==undefined){spots.push({room:x,x:y,y:z});continue}
      let p=safePoint(x,y);
      for(let j=1;j<=24&&spots.some(q=>!q.room&&Math.hypot(p.x-q.x,p.y-q.y)<7);j++)
        p=safePoint(x+Math.cos(j*2.4)*(7+j/2),y+Math.sin(j*2.4)*(7+j/2));
      spots.push(p)
    }
  }
  // Crop at the original panel edges. Replace its caption with accessible live text.
  function card(parent,i){
    const [name,,,,k]=cards[i],col=k%5,row=Math.floor(k/5);
    const x=[8,316,619,926,1230][col],y=[85,317,548,779][row],w=[297,293,296,293,298][col],h=[190,189,188,206][row];
    const box=el(parent,'div','','autoCard'),pic=el(box,'div','','autoArt');
    if(!document.getElementById('albumSprite')){
      const css=document.createElement('style');css.id='albumSprite';css.textContent='.autoArt{background-image:url("'+art+'")}';document.head.append(css)
    }
    pic.style.backgroundSize=153600/w+'% '+102400/h+'%';
    pic.style.backgroundPosition=x*100/(1536-w)+'% '+y*100/(1024-h)+'%';
    el(box,'strong',name);return box
  }
  function detail(i){
    if(!found.has(i))return;
    const top=$('phoneScroll').scrollTop;
    root.replaceChildren();
    el(root,'button','‹ Zum Album','albumBack').onclick=()=>{list();$('phoneScroll').scrollTop=top};
    el(root,'h3',i===19?'Stadtarchiv · Kriminalfall':'Schwalbach Stories · Nr. '+(i+1));
    card(root,i);el(root,'h3',cards[i][1]);el(root,'p',cards[i][2]);el(root,'small','Fundort · '+cards[i][3]);
    $('phoneScroll').scrollTop=0
  }
  function list(){
    root.replaceChildren();el(root,'h2','Autogramm-Album · '+found.size+'/20');
    const bar=el(root,'progress','');bar.max=20;bar.value=found.size;
    el(root,'p',found.size===20?'Schwalbacher Stadtkenner':'Goldene Karten zu Fuß mit E oder Aktion einsammeln.');
    const milestones=el(root,'div','','autoMilestones');
    for(const [n,v] of Object.entries(awards))el(milestones,'small',(paid.has(+n)?'✓ ':'')+n+' · '+v+' €',paid.has(+n)?'paid':'');
    const grid=el(root,'div','','autoGrid');
    cards.forEach((v,i)=>{
      const b=el(grid,'button','');b.disabled=!found.has(i);
      if(b.disabled){el(b,'div','?','silhouette');el(b,'small',v[3])}
      else{card(b,i);b.onclick=()=>detail(i)}
    })
  }
  tab.onclick=()=>{page(root.id);list()};
  function locationNow(){return pubRoom.inside?pubRoom.albumPoint:pos}
  function near(){
    if(driving||mission||city.wanted||city.armed)return -1;
    const p=locationNow();if(!p)return -1;
    return spots.findIndex((q,i)=>!found.has(i)&&p.room===q.room&&Math.hypot(p.x-q.x,p.y-q.y)<(q.room?38:3.3))
  }
  let timer;
  function collect(){
    const i=near();if(i<0)return false;
    found.add(i);const n=found.size,reward=paid.has(n)?0:awards[n]||0;
    if(reward){cash+=reward;paid.add(n)}
    document.dispatchEvent(new Event('ss-save'));
    toast.replaceChildren();el(toast,'small',(i===19?'Archivfund':'Karte gefunden')+' · '+n+'/20'+(reward?' · +'+reward+' €':''));
    card(toast,i);if(n===20)el(toast,'strong','Schwalbacher Stadtkenner');
    toast.hidden=false;clearTimeout(timer);timer=setTimeout(()=>toast.hidden=true,3200);
    return true
  }
  function draw(room){
    const t=performance.now()/415;
    for(let i=0;i<spots.length;i++){
      const q=spots[i];if(found.has(i)||q.room!==room)continue;
      const x=room?q.x:sx(q.x),y=room?q.y:sy(q.y);
      if(!room&&(x< -48||x>W+48||y< -48||y>H+48))continue;
      c.save();c.translate(x,y);const s=room?1:Math.min(1.7,Math.max(.66,zoom/17));c.scale(s,s);
      c.translate(0,-7+2*Math.sin(t+i));c.rotate(-.16);
      c.shadowColor='#ffba30';c.shadowBlur=10+6*Math.cos(t+i);
      c.fillStyle='#ffcb48';c.fillRect(-8,-11,16,22);c.shadowBlur=0;
      c.strokeStyle='#592747';c.lineWidth=1.6;c.strokeRect(-8,-11,16,22);
      c.fillStyle='#60224e';c.fillRect(-6,-9,12,14);
      c.fillStyle='#fff9b0';c.font='bold 12px system-ui';c.textAlign='center';c.fillText('★',0,2);
      c.fillStyle='white';c.globalAlpha=.6+.4*Math.sin(3*t+i);c.fillRect(6,-15,2,10);c.fillRect(2,-11,10,2);c.restore()
    }
  }
  return {draw,near,collect,restore,state:()=>({found:[...found],paid:[...paid]})}
}


// In-game phone. All rides use local destinations. No network, fare or account.
const gamePhone=(()=>{
  const dialog=$('gamePhone'),show=$('openPhone'),rideTab=$('rideTab'),helpTab=$('guideTab');
  const destinations=[
    ['raben','Zum Raben','Vor der Eingangstür','M4 20h15M10 20l2-4m3 4-1-4M2 5l5 1Q11 0 15 7l6 10-9-1Q6 15 6 8ZM10 7h.1M11 10l5 4'],
    ['shell','Shell Select','Westring · Tankstellenshop','M3 21h13M5 21V3h9v18M6 6h7v5H6ZM14 13h2q2 0 2 2v3q3 2 3-2V8l-4-4M18 5v4h3'],
    ['kiosk','Schwalbacher Kiosk','Getränke und Zigaretten','M3 10v11h18V10M2 10l2-7h16l2 7q-2.5 4-5 0-2.5 4-5 0-2.5 4-5 0-2.5 4-5 0M7 10l1-7m4 7V3m5 7-1-7M6 21v-6h5v6m4-6h3'],
    ['city','Döner','City Kebap Haus','M12 2v3m0 14v3M5 5h14l-3 14H8ZM6 9h12M7 13h10M8 16h8'],
    ['reise','Selected Travel','Winkekatze Dirk und Flamingo-Reisen','M2 9h7V5a3 3 0 0 1 6 0v4h7v11H2ZM6 9v11m12-11v11'],
    ['petro','Pizza Petro','Essen und Lieferaufträge','M3 4Q13 1 21 9L6 22ZM4 8Q13 5 18 12M9 12a1 1 0 1 0 2 0a1 1 0 1 0-2 0M8 16h.1M15 11h.1'],
    ['forst','Zum Forsthaus','Restaurant','M9 2l-5 8h3l-5 7h14l-5-7h3ZM9 17v5m8-18 5 8h-3l4 6h-6m1 0v4']
  ];
  const chapters=[
    ['Start und Spielziel',
      'Wähle deinen Verein und einen Startort. Erkunde Schwalbach, erledige Aufträge oder überklebe alle '+$('spotCount').textContent+' Aufkleber. Du bestimmst die Reihenfolge.',
      'Tippe unten auf „Handy“ oder drücke am PC P. Währenddessen pausiert das Spiel. Schließe es mit dem ×, mit P oder Esc.'],
    ['Zu Fuß und am Handy',
      'Ziehe das runde Steuerfeld zum Laufen. Am Rand sprintest du. Am PC nutzt du WASD oder die Pfeiltasten und hältst zum Sprinten die Umschalttaste.',
      'Geh dicht an einen Eingang, eine Person oder einen Automaten. Tippe auf „Aktion“ oder drücke E. Der Hinweis im Bild zeigt dir, was „Aktion“ gerade macht.'],
    ['Uber und Stadtkarte',
      'In Uber bringt dich ein Tipp kostenlos vor den gewählten Laden. Du kommst zu Fuß an. Dein Auto steht in der Nähe. Aktive Aufträge und Fahndungen sperren die Schnellreise.',
      'Öffne „Karte“ mit M oder tippe auf die Minikarte. Ziehe zum Verschieben und zoome mit zwei Fingern, dem Mausrad oder + und −. „Ich“, „Ziel“ und „Alle“ ändern den Ausschnitt.',
      'Suche einen Ort oder eine Straße oder tippe direkt auf die Karte. Türkis zeigt die Luftlinie zu deinem Ziel. Erst „Zum Ziel reisen“ versetzt dich dorthin. „Ziel löschen“ entfernt die Markierung.'],
    ['ImmoTaunus und SchaffWas',
      'ImmoTaunus zeigt Preise und Ertrag pro drei aktiven Spielminuten. Der Besitz wird lokal gespeichert. Das Naturbad verursacht laufende Kosten.',
      'SchaffWas zeigt Nebenjobs nach Entfernung. Im Chat annehmen, bei der ersten Person abholen und zur zweiten bringen. Zu Fuß oder im stehenden Auto Aktion drücken. Über den Preis verhandelst du im Chat.'],
    ['Vereine und Aufkleber',
      'Wähle West Ham United, Eintracht Frankfurt, Kickers Offenbach, Holstein Kiel, Borussia Dortmund, den Hamburger SV, FC Bayern München, BSC Schwalbach oder FC Schwalbach.',
      'Tippe auf deinen Vereinszähler. Die Karte zeigt die 351 Stellen draußen, die Liste zuerst die offenen in deiner Nähe. Neun weitere findest du im Raben an den Wänden von Schankraum, Flur und Dartstube. Erneuere auch den Aufkleber deines eigenen Vereins.',
      'Geh zu Fuß dicht an den Aufkleber an der Fassade oder am Straßenrand. „Aktion“ oder E ersetzt ihn kostenlos durch deine Farben. Ein Haken markiert fertige Stellen. Beende vorher laufende Aufträge und Fahndungen.'],
    ['Auto fahren',
      'Stell dich neben einen Wagen. „Einsteigen“ oder F steigt ein, „Aussteigen“ oder F wieder aus. Jedes Modell hat sein eigenes Tempolimit und fährt ohne Gangwechsel.',
      'Halte beim Fahren den linken oder rechten Pfeil zum Lenken. Mit dem anderen Daumen gibst du Gas oder bremst. Halte „Rückwärts“ zum Abbremsen und Zurücksetzen. Am PC lenkst du mit A und D, fährst mit W vorwärts und mit S rückwärts. Die Leertaste bremst.',
      'Am Brater findest du einen orangefarbenen Mustang und ein Taxi.'],
    ['Geld und Aufträge',
      'In der App „Aufträge“ wählst du eine Aufgabe im Raben. Das Ziel erscheint auf der Karte. Der erste Schluck Apfelwein bei Marina, dein erster Dartwurf oder eine Drehung am Automaten zählt für den jeweils aktiven Auftrag.',
      'Du beginnst mit 50 € Spielgeld. Gelbe Markierungen führen zum aktuellen Auftrag. Halte am Ziel an und nutze „Aktion“ oder E.',
      'Taxi fahren — Steig in ein Taxi und nimm den Auftrag an. Hole den Fahrgast an der ersten Markierung ab und bringe ihn im Taxi zur nächsten.',
      'Pizza liefern — Wähle zu Fuß bei Pizza Petro „Pizza ausliefern“. Bring die Bestellung zu Fuß oder mit dem Auto ans Ziel. Die Bezahlung hängt vom Weg ab.',
      'Formular 27B — Am PC startet E abseits anderer Aktionen einen Botengang für 25 €. Auf dem Handy startet „Aktion“ diesen Auftrag nicht. In der Tasche kannst du einen Auftrag ohne Lohn abbrechen.'],
    ['Tasche, Hunger und Durst',
      '„Tasche“ oder I zeigt deine Vorräte. Wähle einen Artikel zum Essen oder Trinken. Volle Balken bedeuten satt und versorgt. Hunger und Durst sinken langsam, in etwa 60 und 45 Spielminuten. Leere Balken halten dich nicht auf.',
      'Im Supermarkt und am Kiosk kaufst du Vorräte und Zigaretten. Mit „Rauchen“ oder C verbrauchst du eine Zigarette. Der Nikotinbalken sinkt in etwa 20 Minuten. Alle drei Anzeigen haben keine Strafen.'],
    ['Essen und Einkaufen',
      'Bei Petro kommt Essen in die Tasche. Bei Mehmet wählst du zwischen Mitnehmen und Hier essen. Mit Tablett am markierten Stuhl Aktion zum Hinsetzen drücken, dann für jeden Artikel erneut Aktion. Bei Mehmet gibt es Döner, Dönerbox, Cheeseburger und Dönerpizza sowie Ayran und Wasser. Der Ausgang ist rechts, der Wintergarten unten. Bei Petro bekommst du Pizza Salami, Pizza Schinken oder Nudeln.',
      'Im Forsthaus gibt es Diplomatenplatte, Schnitzel und Ćevapčići. Hira im Historischen Rathaus serviert Handkäs und Frankfurter Schnitzel. Hier isst und trinkst du direkt vor Ort. In der Kult Eiche serviert Diana nur Getränke. Der Ausgang ist oben im Vorraum. Unten findest du Eichen-Trio und E-Dart. Drei ♣ bringen beim Eichen-Trio den Jackpot.'],
    ['Zum Raben und Peter',
      'Geh vor der Tür auf „Aktion“ oder drücke E. „Plan“ oder M zeigt beide Räume. Durch den Flur rechts unten kommst du in die Dartstube. „Raus“ oder Esc führt wieder vor die Tür.',
      'Marina steht am U-Tresen. Bestelle auch an der zweiten Theke. Den ersten Schluck trinkst du sofort, für den Rest nimm „Trinken“ oder G. Kümmel und Linie sind kleine Shots.',
      'Mit „Aktion“ am Handy oder H am PC stellst du dein Glas am Tisch oder Tresen ab. Dort kannst du es wieder nehmen. Beim Verlassen bleibt es zurück.',
      'Peter sitzt neben dem Ausgang am runden Tisch. Er verkauft Honig und erzählt dir bei jedem Gespräch eine andere erfundene Fluchtgeschichte.'],
    ['Spielautomaten und E-Dart',
      'Beim Raben-Trio wählst du 1, 2, 5 oder 10 € Spielgeld und drückst „Drehen“ oder die Leertaste. Ein Paar zahlt den doppelten Einsatz aus, ein Dreier den achtfachen und 777 den vierzehnfachen. Meist gibt es keinen Treffer. Schließen macht eine Drehung nicht rückgängig.',
      'Spiele 501 gegen Enrico. Ihr werft abwechselnd bis zu drei Pfeile. Ziele mit dem Finger, der Maus oder den Pfeiltasten. Loslassen oder die Leertaste wirft.',
      'Das äußere schmale Feld zählt doppelt, das innere dreifach. Das Zentrum zählt 50, der Ring darum 25. Gewinne mit einem Doppel oder Bullseye genau auf null. Bei Überwurf, Rest eins oder null ohne Doppel gilt wieder der Stand vor deinen drei Würfen.'],
    ['Waffen und Polizei',
      'Zu Fuß wechselst du über die Waffenanzeige oder Q zwischen Pistole, Ebbelwoi Kanone und Marlboro Blaster. Am PC wählen 1 bis 3 direkt aus, 0 steckt die Waffe weg. Tippe oder klicke in die Spielwelt zum Zielen und Feuern. Alle Waffen folgen auch mit Leertaste dem Fadenkreuz. Fünf Projektiltreffer zerstören ein Auto.',
      'Wer Personen trifft, Sachen beschädigt oder vor der Polizei ein Auto stiehlt, kann eine Fahndung auslösen. Bleib fünf Sekunden außerhalb aller blauen 45-Meter-Kreise, um zu entkommen.',
      'Wenn die Polizei dich festsetzt, endet dein Auftrag. Du verlierst bis zu 25 € und kommst an der Wache in Eschborn mit deinem Startwagen frei.'],
    ['Einstellungen und Speichern',
      'Über ☰ änderst du auf dem Handy die Seite und Größe der Steuerung, den Kamerazoom und die Straßennamen. „Menschen“ und „Verkehr“ schalten Fußgänger und fahrende Autos samt Polizei getrennt. Parkende Autos haben einen eigenen Schalter.',
      'Am PC zoomst du mit dem Mausrad oder + und −. N zeigt Straßennamen, O die Kartendaten für die Entwicklung.',
      'Dieser Browser merkt sich bei verfügbarem Speicher deine Vereinsaufkleber pro Team und die Handy-Einstellungen für diese Website. Geld, Auto, Inventar und laufende Aufträge gelten nur für die aktuelle Sitzung.']
  ];
  chapters.push(['TaunusMatch','Wische nach rechts für ein Like oder nach links zum Überspringen. Bei einem Match kannst du antworten und ein Treffen vereinbaren. Geh zu Fuß zum Herz vor dem Eingang und drücke Aktion. Alle Kontakte sind fiktiv und bleiben in dieser Spielrunde.']);
  function restriction(){
    if(city.wanted||city.detained)return 'Während der Fahndung sind keine Fahrten möglich.';
    if(mission)return 'Beende deinen Auftrag oder brich ihn in der Tasche ab, um wieder zu fahren.';
    return ''
  }
  function close(){
    dialog.close();keys.clear();city.unhold();document.activeElement?.blur()
  }
  function ride(id){
    if(!dialog.open||restriction()||adventure.panel||mapOpen)return;
    const site=placesArt.entries.get(id);
    if(!site)return;
    close();
    if(pubRoom.inside)pubRoom.exit();
    if(!city.allowed)return;
    $('comic').hidden=true;city.disarm();
    placesArt.visit(id);guideJob()
  }
  for(const [id,title,hint,path] of destinations){
    const button=document.createElement('button');
    button.type='button';button.dataset.ride=id;button.onclick=()=>ride(id);
    button.innerHTML='<svg aria-hidden="true" viewBox="0 0 24 24"><path d="'+path+'"/></svg>'+
      '<span><b>'+title+'</b><small>'+hint+'</small></span><strong>0 €</strong>';
    $('rides').append(button)
  }
  for(const [name,...lines] of chapters){
    const part=document.createElement('details'),head=document.createElement('summary');
    part.setAttribute('name','phone-help');head.textContent=name;part.append(head);
    for(const line of lines){
      const p=document.createElement('p');p.textContent=line;part.append(p)
    }
    part.ontoggle=()=>{
      if(part.open)head.scrollIntoView({block:'nearest'})
    };
    $('phoneGuide').append(part)
  }
  const jobs=[
    ['apple','Trinke bei Marina einen Äppler','Bestell bei Marina am U-Tresen einen Apfelwein.'],
    ['dart','Spiele Dart gegen Enrico','Geh rechts durch den Flur und wirf einen Pfeil gegen Enrico.'],
    ['slots','Spiele Raben-Trio','Dreh am Spielautomaten links vom Eingang einmal die Walzen.']
  ];
  let task=null,taskPin=null,finished='';
  const done=new Set();
  function guideJob(){
    if(!task)return;
    const [x,y]=placesArt.entries.get('raben').xy;
    setTarget(['Zum Raben · '+task[1],'pub',x,y]);
    taskPin=target;
    if(pubRoom.inside&&!pubRoom.eiche)say('AUFTRAG',task[2])
  }
  function finishJob(id){
    if(task?.[0]!==id)return;
    done.add(id);finished=task[1];task=null;
    if(target===taskPin){target=null;$('target').hidden=true}
    taskPin=null;
    notifyJob()
  }
  function notifyJob(){
    if(finished&&!adventure.panel){say('AUFTRAG ERLEDIGT',finished);finished=''}
  }
  function renderJobs(){
    const count=done.size+' / '+jobs.length+' erledigt';
    $('jobSummary').textContent=task?'Aktiv · '+task[1]:'Zum Raben · '+count;
    $('jobCount').textContent='Zum Raben · '+count+' in dieser Runde';
    $('jobCards').replaceChildren();
    for(const job of jobs){
      const [id,title,hint]=job,b=document.createElement('button');
      b.disabled=done.has(id);b.classList.toggle('current',job===task);
      b.innerHTML='<strong>'+title+'</strong><span>'+hint+'</span><small>'+
        (b.disabled?'✓ Erledigt':task===job?'Aktiv · Ziel erneut setzen':task?'Auftrag wechseln ›':'Ziel setzen ›')+'</small>';
      b.onclick=()=>{task=job;close();guideJob()};
      $('jobCards').append(b)
    }
  }
  const dating=createTaunusMatch({page,close,ride,restriction,openPhone:open});
  const business=createTownApps({page,open,close,restriction});
  const updateStickerTab=stickers.network.phone(page);
  const album=createAlbum(page);
  const newsTab=document.createElement('button'),news=document.createElement('section');
  newsTab.id='newsTab';newsTab.innerHTML='<b>NEU</b>Änderungen';$('phoneApps').append(newsTab);
  news.id='newsPage';news.hidden=true;$('phoneScroll').append(news);
  newsTab.onclick=()=>{page('newsPage');controls.renderNews(news,true)};
  function page(id){
    $('phoneApps').hidden=!!id;
    $('phoneBack').hidden=!id;
    $('phoneScroll').hidden=!id;
    for(const name of ['ridePage','phoneGuide','jobPage','taunusMatch','stickerBoard','immo','schaff','newsPage','albumPage'])$(name).hidden=name!==id;
    $('phoneScroll').scrollTop=0;
    if(dialog.open)(id?$('phoneBack'):rideTab).focus({preventScroll:true})
  }
  function open(){
    if(!active||mapOpen||adventure.panel||controls.paused||dialog.open)return;
    city.unhold();keys.clear();$('toolMenu').setAttribute('aria-expanded','false');
    $('phoneMoney').textContent=cash+' €';
    const reason=restriction();
    for(const b of $('rides').children)b.disabled=!!reason;
    $('rideNote').textContent=reason||(pubRoom.inside?'Bei der Fahrt verlässt du das Gebäude. Dein Glas bleibt hier.':'Wähle ein Ziel. Du kommst zu Fuß am Eingang an.');
    $('rideNote').classList.toggle('locked',!!reason);
    updateStickerTab();renderJobs();page();dialog.showModal();rideTab.focus({preventScroll:true})
  }
  show.onclick=open;
  rideTab.onclick=()=>page('ridePage');helpTab.onclick=()=>page('phoneGuide');
  $('jobTab').onclick=()=>page('jobPage');$('phoneBack').onclick=()=>page();
  $('phoneClose').onclick=close;
  dialog.oncancel=e=>{e.preventDefault();if($('phoneApps').hidden)page();else close()};
  dialog.addEventListener('keydown',e=>{
    if(e.key.toLowerCase()==='p'&&!e.ctrlKey&&!e.metaKey&&!e.altKey){
      e.preventDefault();e.stopPropagation();if(!e.repeat)close()
    }
  });
  return {open,close,album,dating,business,finishJob,notifyJob,insideHint(){if(task)say('AUFTRAG',task[2])},get visible(){return dialog.open}}
})();


// Original comic panels. All geometry is in a 640-unit square. The background
// bleeds beyond the panel so the foreground stays whole in both orientations.
function drawIntroArt(host,scene,using=false){
  const ink='#1c1029',paper='#fff2c2',gold='#ffbb43',red='#f4434e',blue='#6be4ed',
    purple='#633664',navy='#242042',rust='#a73544',lime='#84db9e',white='#fffcde';
  const fill=(color,w)=>' fill="'+color+'" stroke="'+(w?ink:'none')+'" stroke-width="'+w+'"';
  const P=(d,f=ink,w=0)=>'<path d="'+d+'"'+fill(f,w)+'/>';
  const L=(d,f=ink,w=6)=>'<path d="'+d+'" fill="none" stroke="'+f+'" stroke-width="'+w+'"/>';
  const R=(x,y,w,h,r,f,s=0)=>'<rect x="'+x+'" y="'+y+'" width="'+w+'" height="'+h+'" rx="'+r+'"'+fill(f,s)+'/>';
  const E=(x,y,a,b,f,s=0)=>'<ellipse cx="'+x+'" cy="'+y+'" rx="'+a+'" ry="'+b+'"'+fill(f,s)+'/>';
  const C=(x,y,r,f,s=0)=>E(x,y,r,r,f,s);
  const G=(transform,body,more='')=>'<g transform="'+transform+'" '+more+'>'+body+'</g>';
  const at=(x,y,size,rot,body)=>G('translate('+x+' '+y+') rotate('+rot+') scale('+size+')',body);
  const turn=(a,body)=>G('rotate('+a+' 320 320)',body);
  const N=(n,fn)=>Array.from({length:n},(_,i)=>fn(i)).join('');
  const T=(word,x,y,size,color=paper,width=0,stroke=0)=>'<text x="'+x+'" y="'+y+'" font-size="'+size+'" text-anchor="middle" paint-order="stroke fill"'+
    (width?' textLength="'+width+'" lengthAdjust="spacingAndGlyphs"':'')+fill(color,stroke)+'>'+word+'</text>';
  const star=(x,y,r,c=paper)=>at(x,y,r/50,10,P('M0 -63L9 -10 52 0 10 9 0 59 -8 10 -50 0 -9 -8Z',c));
  const shine=(x,y,r)=>G('',star(x,y,r,white)+star(x+32,y-34,r*.34,gold),'class="spark"');
  const dots='url(#comicDots)',metal='url(#comicMetal)',amber='url(#comicGold)',glass='url(#comicGlass)';
  const grad=(id,colors)=>'<linearGradient id="'+id+'" x2="0" y2="1">'+colors.map((c,i)=>'<stop offset="'+i/(colors.length-1)+'" stop-color="'+c+'"/>').join('')+'</linearGradient>';
  const cool=['board','settings','cops','map','weapons','phone'].includes(scene);
  const defs='<defs>'+grad('comicSky',cool?['#160c36','#3c287a','#287ba0','#f97e70','#391134']:['#201449','#59468e','#ad75c4','#ff9aa1','#ffca87'])+
    grad('comicSkin',['#ffe1b4','#ed9d79','#b45573'])+
    grad('comicHair',['#673d77','#281633','#151129'])+
    grad('comicJacket',['#a88af3','#6535a8','#241438'])+
    grad('comicGold',['#fff5b4','#ffc94d','#f3782c','#a32f39'])+
    grad('comicMetal',['#fffdec','#9ea6c1','#fff7cc','#7080a2'])+
    grad('comicGlass',['#5dd4e0','#586293','#291634'])+
    '<pattern id="comicDots" width="10" height="10" patternUnits="userSpaceOnUse" patternTransform="rotate(22)"><circle cx="4" cy="4" r="1.7" fill="#341752" fill-opacity=".23"/></pattern></defs>';
  function skyline(){
    return N(27,i=>{
      const x=-690+i*83,y=375-(i*83%157);
      return R(x,y,86,620,0,navy)+R(x+9,y-14,38,19,0,navy)+
        (i%4?'':L('M'+(x+36)+' '+y+'v-65',ink,4)+C(x+36,y-65,4,red))+
        N(12,j=>R(x+9+j%3*23,y+14+Math.floor(j/3)*26,12,15,0,(j*7+i)%5<2?'#ff9b56':'#502d58'))
    })
  }
  const sky=R(-1600,-1600,3800,3800,0,cool?'#160c36':'#301037')+
    R(-1600,-220,3800,900,0,'url(#comicSky)')+R(-1600,-1300,3800,1460,0,dots)+
    C(416,217,160,cool?'#78d2ee':'#ffaf93')+C(416,217,141,cool?'#cbf3ec':'#ffe2ae')+
    P('M-300 161L385 135 261 153 353 157ZM484 232L686 198 661 216 884 197 583 237ZM-66 283L384 237 217 263 249 267Z',cool?'#514379':'#e89cc3')+
    skyline()+P('M-1600 323L140 457 436 410 1730 301V2100H-1600Z',ink)+
    P('M-810 718L331 418 184 474ZM1470 655L390 447 629 475ZM-64 461L306 434 46 473Z',cool?'#4b69a7':'#884eae')+
    N(25,i=>G('rotate('+(i*14.4)+' 320 320)',P('M313 -530L'+(312+i%3*7)+' '+(-30+i%5*43)+'L344 -530Z',paper),'opacity=".32"'));
  function pin(x,y,r){
    return at(x,y,r/54,0,P('M0 0C-8 -19 -54 -60 -54 -88A54 54 0 0 1 54 -88C54 -60 8 -19 0 0Z',red,9)+C(0,-88,23,paper,7)+L('M-41 -96Q-36 -122 -13 -126',paper,6))
  }
  function roadMap(){
    return R(0,0,350,410,3,'#ecbc81')+
      P('M7 6H185L141 87 78 71 52 127 3 98ZM277 226L349 231V378L238 326Z','#72bb82')+
      L('M3 141L146 189 297 0M6 352L241 78 348 120M180 411L169 286 348 228M55 0L114 177 210 216 320 405',paper,21)+
      L('M40 339L150 206 205 218 278 125',navy,14)+L('M40 339L150 206 205 218 278 125',blue,6)+C(40,339,13,blue,6)+pin(278,125,36)
  }
  function town(){
    const homes=N(3,i=>at(28+i*178,267-i*32,1,0,
      R(0,0,180,254,1,i===1?'#ffe3ae':'#dc8056',8)+
      P('M-15 6L90 -122 194 6Z',i===1?paper:'#f4ab69',9)+
      L('M-17 8L90 -123 199 8',ink,18)+L('M-19 0L89 -130 201 -4',red,6)+
      L('M9 10V244M172 8V240M12 105H170M89 -106V102M37 -48H143M14 102L86 9M96 10L169 104',navy,10)+
      R(69,-49,42,45,2,glass,6)+R(37,131,45,58,1,amber,7)+R(103,127,45,114,2,rust,7)+
      L('M59 137V185M39 154H80',ink,4)+C(115,183,5,gold)));
    return turn(-5,homes+P('M8 494L614 439 614 531 0 566Z',ink))+
      at(112,422,.92,-5,R(78,70,21,145,3,metal,6)+R(361,70,21,145,3,metal,6)+
        R(0,0,457,140,14,gold,9)+R(10,10,437,120,7,'none',5)+T('Schwalbach',228,78,67,ink,388)+T('am Taunus',228,115,31,ink,196))+
      shine(525,401,36)
  }
  function wheel(x,y){
    return at(x,y,1,0,E(0,0,50,73,ink,8)+E(-4,0,37,57,metal,6)+E(-4,0,25,45,navy)+
      G('translate(-4 0) scale(.6 1)',N(5,i=>G('rotate('+i*72+')',P('M-6 0L-11 -46 7 -39 7 0Z',metal))))+E(-4,0,12,17,ink,3))
  }
  function auto(kind){
    const police=kind==='cops',taxi=kind==='taxi',body=police?'#ece7d8':taxi?'#ffda82':'#ff7829',shade=police?'#295799':taxi?'#d59040':'#ba2c31';
    let top='';
    if(taxi)top=at(255,87,1,0,P('M0 0L10 -57H130L140 0Z',gold,9)+T('TAXI',70,-13,38,ink,100));
    if(police)top=R(240,41,194,41,12,navy,8)+R(247,45,73,30,7,'#3365fa')+R(350,45,75,30,7,blue)+
      G('',P('M292 50L120 -70 286 -37 331 55ZM368 58L500 -95 570 -38 403 62Z','#608ffa'),'class="spark" opacity=".8"')+shine(376,51,60);
    return turn(-8,at(14,101,1,0,
      E(308,379,300,49,ink)+wheel(134,333)+wheel(404,344)+wheel(551,306)+
      P('M10 236L156 165 226 91Q240 74 280 72L422 72Q456 75 476 104L553 190 596 211 604 296 588 312Q584 240 544 241Q497 247 495 331L460 354Q452 256 406 261Q345 263 340 380L46 380 12 350Z',body,11)+
      P('M13 262L328 275 590 212 596 243 463 311Q444 246 398 256L332 302 12 309Z',shade)+
      P('M172 167L243 99 414 98 363 191Z',glass,8)+
      P('M437 102L403 192 526 186 471 113Z',glass,7)+
      P('M199 162L254 112 310 109 255 148ZM324 157L357 114 390 111 359 145ZM448 123L424 180 458 171 478 138Z','#a0e3de')+
      L('M161 175L367 198 324 257 30 242M488 184L467 114M477 195L491 257',ink,6)+
      P('M15 256L325 273 317 332 23 319Z',navy,7)+P('M102 261L254 269 238 321 111 314Z')+
      L('M116 281L233 285M117 296L230 301','#747389',5)+
      P('M22 265L90 270 100 302 30 296ZM260 277L313 281 304 309 251 304Z',white,5)+
      P('M22 334L328 351 315 370 47 365Z',metal,5)+R(122,328,94,34,4,paper,4)+T('MTK',169,354,24,ink,68)+
      L('M136 190L86 215 210 220M389 204L476 199',paper,5)+
      (taxi?N(7,i=>R(388+i*22,211-i*3+(i%2)*16,22,17,0,ink)):police?T('POLIZEI',433,238,24,paper,113,3):P('M161 180L205 185 144 233 83 230ZM228 188L262 191 232 237 171 234Z',ink))+
      top+shine(280,291,39)+shine(56,277,25)))
  }
  function dartboard(){
    const labels=[20,1,18,4,13,6,10,15,2,17,3,19,7,16,8,11,14,9,12,5];
    const sector=(r,fill)=>P('M320 320l-'+(r*.1564)+' -'+(r*.9877)+'a'+r+' '+r+' 0 0 1 '+(r*.3128)+' 0Z',fill,1.3);
    return C(320,320,261,navy,12)+C(320,320,244,ink,6)+
      N(20,i=>turn(i*18,sector(213,i%2?lime:red)+sector(194,i%2?paper:navy)+sector(133,i%2?lime:red)+sector(115,i%2?paper:navy)+T(labels[i],320,102,25)))+
      C(320,320,31,lime,4)+C(320,320,14,red,4)+
      at(317,321,1,-34,L('M0 0L175 0',ink,10)+R(55,-11,102,22,6,metal,4)+N(7,i=>R(64+i*11,-10,5,21,0,ink))+
        R(155,-7,123,14,3,red,5)+P('M222 0L265 -43H318L295 0 318 43H265Z',red,7)+P('M222 0H295L320 12 269 15Z',gold,4))+shine(529,164,37)
  }
  function slots(){
    return turn(-5,R(82,104,475,447,45,ink,12)+R(73,88,473,445,39,red,11)+R(93,107,433,409,33,rust,5)+
      R(113,131,393,104,26,navy,8)+T('RABEN',310,209,75,gold,300,5)+
      N(10,i=>C(130+i*40,109,9,i%2?gold:white,3))+N(9,i=>C(150+i*40,505,9,i%2?white:gold,3))+
      R(92,248,435,170,15,ink,6)+N(3,i=>R(101+i*142,257,131,153,9,paper,4)+R(104+i*142,258,125,23,3,dots)+
        T('7',166+i*142,387,145,red,92,11)+L('M'+(129+i*142)+' 296h68',white,6))+
      R(133,437,164,42,19,amber,6)+R(341,444,126,21,9,ink)+L('M548 350L577 349 587 211',ink,27)+L('M548 350L577 349 587 211',metal,14)+
      C(588,194,35,red,8)+C(579,183,11,paper)+shine(486,277,49)+shine(113,172,26))
  }
  function pizza(){
    return turn(7,P('M96 279L54 61 466 45 541 245 575 450 78 513Z','#bc6240',11)+
      P('M119 254L81 84 445 70 511 235Z',paper,7)+T('PIZZA',284,170,92,red,291,8)+T('PETRO',301,226,60,ink,220)+
      P('M69 471L574 433 579 494 77 545Z','#ffb96a',9)+P('M69 471L127 261 520 227 574 433Z','#efa060',8)+
      N(11,i=>R(89+i*43,486-i*3.1,21,26,1,i%2?paper:red))+
      at(327,360,1,-4,G('scale(1 .56)',C(0,0,214,amber,9)+C(0,0,188,rust,6)+C(0,0,172,'#ffc946',4)+
        N(15,i=>{const a=i*2.39,x=Math.cos(a)*(i<5?69:136),y=Math.sin(a)*(i<5?69:136);return C(x,y,27,red,4)+C(x-6,y-9,6,'#ffb654')+C(x+13,y+11,4,rust)})+
        N(8,i=>G('rotate('+45*i+')',L('M0 0V-204',rust,5)))))+
      P('M312 345L436 166Q514 164 591 248L466 296 460 365Q446 388 439 317L395 329 382 391 371 324Z',gold,7)+
      P('M424 165Q502 149 595 238L579 255Q480 181 418 190Z',amber,7)+C(485,223,23,red,4)+C(415,262,20,red,4)+shine(546,150,32))
  }
  const clubs=[['WHU','#812445','#8ce2f7'],['SGE','#1e1627',red],['OFC',red,paper],['KSV','#2554ab',red],['BVB','#ffd331',ink],['HSV','#2151a0',white]];
  function patch(i){
    const [code,a,b]=clubs[i];
    return R(-99,-63,198,126,11,paper,8)+R(-90,-54,180,108,5,a)+
      R(-88,-49,177,13,0,b)+R(-88,36,177,13,0,b)+T(code,0,22,62,i===4?ink:white,147,2)+P('M64 -63H99V-28Z',metal,5)
  }
  function stickers(){
    return turn(-9,R(250,37,93,559,6,metal,10)+R(275,28,21,553,4,'#fff6ca')+
      R(60,58,495,111,8,navy,9)+R(71,69,473,89,6,'none',3)+T('Alt-Schwalbach',307,135,53,paper,435)+
      at(267,224,.81,-7,patch(2))+at(326,312,.93,6,patch(3))+at(277,434,.9,-7,patch(4))+
      at(420,452,1.43,18,P('M-100 -59H95V53L43 58Q67 96 -20 98L-100 55Z',ink,5)+patch(0))+
      shine(525,413,37))
  }
  function scarf(){
    return N(6,i=>{
      const [code,a,b]=clubs[i];
      return at(95+(i%2)*158,88+i*76,1,i%2?7:-8,
        N(12,j=>L('M-19 '+(j*6)+'h361',j%2?b:paper,4))+
        R(0,0,323,68,4,a,7)+N(3,j=>R(7+j*19,3,10,62,0,b)+R(267+j*19,3,10,62,0,b))+
        T(code,162,57,59,i===4?ink:white,157,2))
    })+shine(466,194,47)
  }
  function form(){
    return turn(9,R(135,63,378,508,9,rust,9)+R(126,53,373,501,8,paper,8)+
      R(219,26,185,59,13,metal,7)+C(311,45,12,navy)+T('FORMULAR',310,148,49,ink,294)+
      T('27B',308,261,122,red,263,7)+N(5,i=>R(163,297+i*47,28,28,1,'none',4)+R(216,304+i*47,230-(i%3)*51,11,0,purple))+
      L('M159 303l19 18 42 -52M159 353l19 18 42 -52',red,8)+
      at(403,456,1,-25,R(-143,-42,286,84,8,paper,7)+T('ABGELEHNT',0,22,54,red,261))+
      at(507,269,1,12,R(-40,-101,80,105,19,navy,6)+E(0,-95,53,35,red,8)+R(-92,-13,184,39,8,amber,7)+R(-90,26,180,21,3,ink)))
  }
  function map(){
    return turn(-12,at(109,50,1.35,0,R(-8,-8,366,426,12,paper,10)+roadMap()+
      P('M96 0H122V410H96ZM230 0H251V410H230Z',dots)+R(0,0,350,410,3,'none',5)))+
      at(469,459,1,20,C(0,0,95,metal,8)+C(0,0,79,navy,6)+P('M0 -71L31 2 0 0 -31 2Z',red,4)+P('M0 71L31 2 0 0 -31 2Z',white,4)+C(0,0,10,gold,4))+shine(475,183,34)
  }
  function phone(){
    return turn(10,R(151,33,345,570,43,metal,8)+R(139,28,345,567,42,navy,8)+
      at(161,110,.86,0,roadMap())+R(264,43,88,12,6,ink)+T('Uber',312,98,41,paper,104)+
      R(160,481,303,79,17,lime,5)+T('0 €',314,542,61,ink,115)+R(266,568,84,9,4,paper))+
      at(454,180,1,0,pin(0,46,74))+shine(455,75,33)
  }
  function bottle(x,y,rot){
    return at(x,y,1,rot,P('M-42 0V-180Q-38 -207 -22 -215L-19 -319H19L21 -216Q42 -199 42 -178V0Z','#36514a',8)+
      L('M-9 -297V-219L-27 -171V-32',lime,7)+R(-26,-335,52,21,5,gold,5)+
      R(-42,-157,84,108,5,paper,4)+C(0,-106,33,gold,5)+P('M-20 -83L0 -124 20 -83Z',rust))
  }
  function cider(x,y,scale){
    return at(x,y,scale,0,P('M-62 0L-83 -249Q0 -226 83 -249L62 0Z',glass,9)+
      P('M-55 -17L-71 -217H71L56 -17Z',amber,4)+
      N(4,i=>L('M-62 '+(-75-i*39)+'l61 52 63 -52M-62 '+(-25-i*39)+'l61 -54 63 54','#ffe996',4))+
      E(0,-249,82,16,metal,7)+E(0,-219,72,13,gold,4)+
      L('M-56 -191L-43 -38M49 -195L46 -153',white,7))
  }
  function bag(){
    return turn(-11,bottle(208,424,-11)+bottle(348,387,1)+
      at(456,177,1,14,R(-62,-54,124,224,6,paper,7)+R(-62,-32,124,78,2,red,5)+T('MTK',0,20,48,white,96))+
      P('M115 237L392 214 529 252 489 554 182 574Z',amber,9)+
      P('M392 214L529 252 489 554 384 526Z','#bc5b3e',6)+
      P('M115 237L392 214 384 526 182 574Z','#efa957',8)+
      P('M117 240L197 307 395 214 388 235 198 344Z',dots)+
      L('M218 276Q178 54 310 102Q383 123 342 278',ink,18)+L('M218 276Q178 54 310 102Q383 123 342 278',paper,9)+
      C(271,408,75,red,7)+P('M263 348H298L277 392H321L251 467 262 421H222Z',paper,4)+shine(136,244,34))
  }
  function food(){
    return cider(495,382,1.3)+turn(-12,
      E(277,489,243,62,navy,8)+E(277,469,248,67,metal,7)+
      P('M68 361Q84 282 278 304L472 341V409Q436 497 167 466Q80 455 68 361Z',amber,9)+
      P('M65 382Q38 350 82 336L399 300Q448 299 478 342Q497 382 444 389L130 419Z','#753639',8)+
      N(10,i=>E(93+i*39,371-i*4,11,7,'#cd6944'))+
      P('M42 295L478 270 331 388 223 335 128 394Z',gold,7)+
      P('M49 281Q29 250 87 252Q115 210 187 237Q218 205 287 220Q380 180 417 222Q486 207 481 263Q503 310 435 277Q423 332 372 284Q284 342 237 290Q169 362 121 302Q39 347 49 281Z',lime,8)+
      N(3,i=>E(128+134*i,269-i*18,78,30,red,7))+
      P('M52 247Q42 105 212 80Q391 41 456 205Q434 260 231 262Q71 277 52 247Z',amber,9)+
      P('M76 206Q121 81 304 104Q155 117 76 206Z',paper)+
      N(20,i=>at(125+(i*79)%257,136+(i*41)%88,1,i*58,E(0,0,10,4,paper,1))))+shine(523,98,36)
  }
  function smoke(){
    return turn(-9,E(317,461,260,93,ink)+P('M57 415L583 398 550 490Q338 597 85 488Z',glass,10)+
      E(320,408,266,99,metal,9)+E(320,401,205,69,navy,9)+
      N(22,i=>E(190+i*37%230,365+i*17%64,8,4,'#a899aa'))+
      at(102,289,1,18,R(0,0,352,43,9,paper,7)+R(0,0,108,43,6,'#cf773d',6)+R(314,2,35,39,4,'#686270')+R(308,1,9,40,2,red)+N(5,i=>C(25+i*14,15+i%2*13,3,gold)))+
      P('M415 382C472 318 337 286 416 216S581 174 513 71C617 148 544 199 471 229S472 324 415 382Z','#c4bed5')+
      P('M412 334C345 279 321 186 412 172Q515 151 443 76Q555 148 423 191C348 212 387 288 412 334Z','#f0dbc6'))
  }
  function pub(){
    const wood=N(11,i=>R(51+i*50,361,47,208,2,i%2?'#8f4340':'#6e3235',4));
    return turn(-5,R(51,327,540,236,4,ink,8)+wood+R(21,339,590,48,6,amber,9)+R(63,57,514,143,10,gold,11)+R(76,70,488,115,8,paper,4)+
      T('ZUM RABEN',257,148,65,ink,332)+
      P('M456 107L473 96Q497 71 519 105L552 165 513 152 479 146 474 115Z')+
      C(487,99,5,paper)+L('M486 163L495 142M512 166L505 143',ink,5)+
      at(121,320,.47,-7,bottle(0,0,0))+at(499,321,.5,0,bottle(0,0,0))+
      cider(357,483,1.12)+
      at(183,490,.9,0,P('M-43 -175Q-119 -183 -106 -94T-58 -37',metal,10)+
        P('M-64 -209Q0 -184 64 -209L58 -163Q140 -26 76 -6Q0 21 -76 -6Q-133 -33 -59 -163Z',paper,9)+
        E(0,-209,65,15,glass,6)+L('M-55 -166Q0 -148 55 -166M-75 -29Q0 -9 75 -29','#31559c',11)+
        N(6,i=>G('translate(0 -93) rotate('+i*60+')',E(0,-32,11,29,'#31559c')))+C(0,-93,13,gold,4))+
      shine(413,213,36))
  }
  function honey(){
    return turn(7,E(317,546,238,53,ink)+R(139,155,337,394,77,amber,10)+
      P('M173 243H444V475Q435 529 395 523H208Q161 527 168 464Z',amber,4)+
      R(157,111,303,83,20,red,9)+N(22,i=>R(170+i*13,124,6,53,2,i%3?rust:gold))+
      L('M189 212Q152 223 162 288M162 455Q163 503 189 510',white,10)+
      P('M146 291Q298 335 469 291V434Q288 480 146 434Z',paper,7)+
      T('PETERS',306,363,43,rust,190)+T('HONIG',306,427,69,ink,272)+
      at(438,229,1,29,R(-12,-261,24,235,11,'#c57342',6)+R(-55,-114,110,109,46,'#9b4e39',8)+
        N(5,i=>R(-61,-114+i*23,122,16,7,gold,5))+
        P('M-57 -21Q0 7 59 -21Q63 3 35 4L33 41Q20 78 14 38L9 16Q-23 32 -57 -21Z',amber,5))+
      shine(163,251,40))
  }
  function activities(){
    const gamepad=P('M141 153Q194 134 268 165H373Q450 128 500 164Q581 223 593 467Q556 565 474 489L397 405H235L145 500Q48 552 42 443Q57 222 141 153Z',navy,14)+
      P('M146 153Q223 134 267 165H375Q463 115 520 185Q606 267 515 379Q440 411 390 381H233Q100 421 74 298Q64 205 146 153Z',metal,9)+
      C(185,268,88,glass,6)+P('M165 202H205V247H249V288H205V333H165V288H120V247H165Z',navy,7)+
      N(4,i=>G('rotate('+i*90+' 447 265)',C(447,212,25,[gold,red,blue,lime][i],7)+C(439,204,6,white)))+
      R(282,239,64,28,12,ink)+P('M306 242L333 251 306 264Z',gold)+N(5,i=>C(280+i*17,344,5,ink));
    return turn(-11,gamepad+shine(502,157,49)+shine(130,347,22))
  }
  function weapons(){
    return turn(-11,C(320,312,235,navy,12)+C(320,312,209,red,6)+C(320,312,160,paper,8)+
      C(320,312,112,red,6)+C(320,312,54,ink,6)+C(320,312,21,gold,6)+
      N(4,i=>G('rotate('+i*90+' 320 312)',P('M303 32H337L329 175 320 213 310 175Z',metal,7)))+
      N(3,i=>at(184+i*136,499,1,0,R(-58,-48,116,100,14,i===1?gold:ink,8)+T(''+(i+1),0,29,81,i===1?ink:paper)))+shine(493,195,34))
  }
  function settings(){
    const person=C(165,176,35,paper,7)+P('M97 288Q100 215 160 215T233 288Z',red,7);
    const car=P('M83 433L97 385H205L229 433V487H83Z',gold,7)+P('M104 429L116 395H191L204 429Z',glass,5)+
      R(92,484,30,16,5,ink)+R(191,484,31,16,5,ink)+C(109,460,13,white,5)+C(202,460,13,white,5);
    return turn(-8,N(2,i=>R(45,99+221*i,550,207,37,navy,9)+R(276,148+221*i,278,114,57,i?rust:lime,8)+
      C(i?338:493,205+221*i,45,paper,8)+T(i?'AUS':'AN',i?463:367,42,i?paper:ink,100))+person+car+shine(523,170,28))
  }
  function feedback(){
    return turn(-6,P('M59 258L303 68Q323 54 343 71L582 250V547H59Z',gold,10)+
      R(109,76,418,416,15,paper,10)+R(152,115,91,19,2,red)+
      N(4,i=>R(151,168+i*44,318-(i%3)*36,12,4,navy))+
      P('M56 263L313 405 587 254V543H56Z',amber,10)+
      P('M56 540L279 373Q320 341 361 372L584 539Z',gold,8)+
      P('M57 539L273 382 199 452 514 536Z',dots)+
      at(456,177,1,14,P('M-122 -64Q-122 -114 -54 -114H69Q132 -111 132 -43V18Q135 78 71 78H31L-45 140 -32 78H-58Q-122 78 -122 13Z',red,9)+
        N(3,i=>C(-58+i*62,-15,17,white,4)))+shine(138,389,37))
  }
  function hostess(){
    const oak=scene==='diana',hair='url(#comicHair)',skin='url(#comicSkin)',rim='#ffb495';
    const eye=at(0,0,1,-5,P('M-42 0Q-7 -26 39 0Q-1 23 -42 0Z','#fff0e7',4)+
      C(1,-2,13,oak?'#653944':'#43848a',3)+C(2,-2,8,ink)+C(6,-6,3,white)+
      P('M-51 -12Q-28 -5 -17 -14Q9 -23 41 1Q3 -15 -36 5Z'));
    return P('M121 526Q92 408 146 258Q135 90 286 66Q447 23 489 188Q550 347 520 545Z',hair,9)+
      P('M24 664Q31 524 156 492L267 452L387 453L521 497Q627 520 641 660Z',oak?'url(#comicJacket)':'#b83262',10)+
      P('M261 385L256 456L202 490L325 625L441 492L390 454L387 354Z',skin,6)+
      P('M259 402L387 357L387 426L306 511L255 456Z','#8d395b')+
      P('M180 240Q182 95 332 107Q479 116 462 270L442 347Q423 400 347 440Q321 451 284 427L219 370Z',skin,7)+
      P('M421 206L461 236L445 332L396 392L404 330L431 301Z','#b55d76')+
      P('M197 267L223 296L244 365L279 420L216 368Z','#ffcb94')+
      P('M141 347Q91 138 245 74Q438 -3 489 194L475 306Q430 197 370 135Q298 222 201 231L176 339Z',hair,7)+
      L('M143 283Q102 51 324 61M400 76Q479 106 492 234',rim,8)+
      L('M161 232Q213 96 352 92M196 201Q277 180 323 128M440 123L478 209',oak?'#87538b':'#cc694e',8)+
      L('M222 240Q248 221 289 237M356 235Q401 211 424 234',ink,12)+
      at(260,265,1,1,eye)+at(389,257,1,-3,eye)+
      P('M324 262L301 324L334 331L346 322L320 318Z','#ae5064')+
      L('M315 307L322 279','#ffe0ac',5)+
      P('M274 358L312 349L326 353L341 346L377 350Q324 408 274 358Z','#a12154',4)+
      P('M287 358L366 352Q335 369 287 358Z',white)+L('M309 374L337 371','#ff9690',4)+
      E(199,349,17,39,'none',7).replace('stroke="'+ink+'"','stroke="'+gold+'"')+
      E(459,341,16,38,'none',7).replace('stroke="'+ink+'"','stroke="'+gold+'"')+
      P('M167 486L246 445L325 625L189 556L214 531ZM395 445L489 490L439 521L458 548L325 625Z',oak?'#c589fa':'#ff757e',6)+
      L('M43 618Q59 523 164 496M498 496Q594 514 616 603','#ffc0af',9)+
      L('M259 477Q330 555 388 467',gold,5)+C(324,514,10,gold,3)+shine(191,379,24)
  }
  function postcard(){
    const id=Number(scene.slice(4));
    const road=P('M274 315H350L755 664H-95Z',navy,9)+P('M307 339H318L338 640H282Z',paper);
    const sea=P('M0 347H640V640H0Z','#287799')+N(23,i=>R(i*83%615,350+i*47%290,57,6,3,i%3?blue:paper));
    const blocks=N(4,i=>at(i*173-18,124+i%2*47,1,0,R(0,0,168,380,0,i%2?'#bc7f85':'#e6bca2',9)+
      N(24,j=>R(14+j%4*38,24+Math.floor(j/4)*51,23,29,1,j%5?navy:gold,3))));
    const stack=(x,y)=>at(x,y,1,0,P('M-42 0L-26 -271H26L42 0Z',rust,8)+R(-30,-214,60,37,0,paper,5)+
      N(6,j=>C(j*24,-290-j*18,24+j*4,'#75547c')));
    const wheel=(x,y)=>C(x,y,38,ink,6)+C(x,y,20,metal,5);
    const signs=[
      ()=>R(64,124,512,363,23,gold,16)+R(86,146,468,319,11,paper,6)+T('BIELEFELD',320,243,76,ink,403)+T('?',320,433,215,rust)+L('M50 520L579 93',red,27),
      ()=>road+turn(-8,P('M54 465L90 352L168 322L233 232H435L522 333L580 367L599 474Z','#a33d84',13)+P('M202 321L253 249H420L484 321Z',glass,10)+R(72,367,490,62,18,red,8)+R(226,361,144,75,12,ink,6)+N(4,i=>C(118+(i%2)*59+Math.floor(i/2)*336,395,24,paper,6))+wheel(146,480)+wheel(501,480)+T('OF',304,489,48,white)),
      ()=>sea+turn(-9,R(-50,122,760,26,4,metal,8)+L('M190 144V229M437 144V229',ink,24)+R(59,201,530,215,42,'#39adce',12)+N(5,i=>R(85+i*98,228,83,99,9,glass,8))+R(63,353,519,18,1,paper)+T('SCHWEBEBAHN',320,404,35,ink,287)),
      ()=>P('M83 572L298 87H339L567 572M319 110V555','none',18)+L('M319 122L150 428M319 122L487 428',metal,10)+
        N(7,i=>P('M'+(150+i*46)+' 561l-16 -143 45 68 19 -88 14 163Z',i%2?red:gold,6))+E(320,421,230,60,metal,11)+N(5,i=>E(170+i*76,413+i%2*25,48,24,rust,6)),
      ()=>N(8,i=>R(35+i*78,220+i*57%150,63,352,2,glass,7))+P('M211 594L257 219L294 201L319 24L344 160L386 213L432 594Z',amber,12)+N(9,i=>R(280-i*4,247+i*35,78+i*9,8,2,paper))+shine(356,124,57),
      ()=>sea+L('M319 383L524 69M307 372L125 109M285 331L217 58',paper,18)+P('M102 261H538L480 577H166Z',red,14)+E(320,259,218,49,amber,11)+T('MALLE',320,451,94,paper,324,9)+C(476,258,81,gold,9)+C(476,258,56,'#ff9947',6),
      ()=>blocks+R(0,0,640,640,1,'#312c62a6')+N(35,i=>L('M'+(i*87%640)+' '+(i*41%640)+'l-20 60','#a4ccf2',5))+L('M325 176V482Q325 583 235 533',ink,21)+P('M53 324Q161 15 469 147Q550 180 600 324Q527 270 418 331Q323 270 231 331Q135 270 53 324Z',red,13),
      ()=>blocks+road+turn(5,R(131,348,378,170,7,rust,13)+T('1974',320,475,135,paper,324)),
      ()=>P('M0 365L120 194L182 235L228 191L311 335L473 197L640 319V640H0Z','#af4050',9)+road+R(435,65,87,410,43,paper,10)+C(479,476,89,red,12)+R(460,99,38,389,18,red)+T('52°',182,191,126,paper,244,10),
      ()=>stack(138,422)+stack(265,458)+R(57,326,538,251,8,'#458298',12)+R(96,360,450,150,6,navy,9)+N(10,i=>R(65+i*51,302,51,70,8,i%2?paper:red,4))+T('BÜDCHEN',320,464,67,gold,401),
      ()=>R(0,0,640,640,0,'#651d4699')+turn(-12,N(9,i=>R(41+i*62,241,61,163,1,i%2?'#862246':blue,5))+R(57,283,514,81,4,ink)+T('EAST LONDON',321,345,60,paper,465))+N(8,i=>C(47+i*79,110+i*87%107,18+i*2,'#b4effc55',4)),
      ()=>sea+P('M40 316H600L507 430H165Z',paper,10)+P('M298 301V49L100 301Z',white,9)+P('M322 301V95L510 301Z',red,9)+
        L('M217 560L320 346H475L533 560M306 377L256 284H208M468 365L433 272H386',ink,20)+R(267,379,230,100,14,amber,9)+wheel(217,559)+wheel(533,559)
    ];
    return signs[id]()+shine(94,206,32)
  }
  function luckyCat(){
    return E(312,569,250,51,rust,12)+E(314,421,171,157,amber,13)+
      P('M129 242L148 45L284 127L392 126L506 45L534 253Z',gold,14)+
      P('M162 169L169 87L236 149ZM405 147L490 88L498 179Z','#f46770',6)+
      E(327,239,210,151,amber,14)+E(327,287,125,81,paper,6)+
      L('M205 234Q237 178 269 234M381 234Q413 178 445 234',ink,15)+
      P('M304 261H349L326 286Z',red,6)+L('M326 285Q301 326 269 298M326 285Q351 326 383 298',ink,9)+
      L('M160 261L221 272M149 302L220 291M427 272L490 255M427 293L504 306',ink,8)+
      R(174,363,308,46,22,red,9)+T('DIRK',327,399,39,paper,119)+
      C(328,487,75,metal,12)+C(328,487,57,navy,7)+N(5,i=>R(291,452+i*16,74,7,3,ink))+
      G('translate(117 431)',R(-45,-179,94,219,47,gold,11)+E(3,-169,62,74,paper,10)+
        E(5,-156,32,28,'#ee7a79')+N(3,i=>C(-24+i*28,-193,10,'#ee7a79'))+
        '<animateTransform attributeName="transform" type="rotate" values="-12;15;-12" dur="1.1s" repeatCount="indefinite" additive="sum"/>')+
      L('M500 401Q547 444 504 492M548 376Q607 440 551 519',paper,13)+shine(491,140,38)
  }
  function flamingo(){
    return L('M283 419L265 586H343M321 418L412 499L328 554',ink,16)+
      P('M70 282Q152 450 316 435Q452 426 411 332Q363 236 440 171L466 139Q342 118 323 230L329 307Q229 238 70 282Z','#ff719d',12)+
      P('M115 315Q268 410 315 346Q250 291 115 315Z','#be326e',6)+
      E(453,139,70,55,'#ff96ad',9)+P('M502 129Q605 146 546 250L476 172Z',gold,9)+P('M562 182L546 250L511 211Z')+C(457,126,12,ink)+
      R(328,463,234,134,18,amber,10)+T('DIRK',445,553,68,ink,158)+shine(195,279,43)
  }


  function mehmet(){
    const skin='url(#comicSkin)',shadow='#ae4c63';
    return R(0,0,640,640,0,dots)+
      turn(-5,R(24,18,592,95,6,'#653892',10)+T('CITY KEBAP HAUS',320,84,54,paper,520,3))+
      P('M16 656L54 511Q76 455 217 418L394 406Q558 422 593 521L640 660Z',paper,13)+
      P('M144 649L174 455L216 435L227 524L401 524L416 426L461 450L490 650Z','url(#comicJacket)',12)+
      P('M245 349L231 439Q300 540 391 435L376 329Z',shadow,10)+
      E(174,293,33,49,skin,10)+E(448,290,29,44,skin,10)+
      P('M172 222Q174 124 326 130Q473 143 441 308L418 386L363 442L277 450L213 401L185 320Z',skin,12)+
      P('M386 183L421 217L407 326L377 401L307 440L362 436L414 384L439 306L446 203Z',shadow)+
      P('M169 288Q135 132 239 123Q403 75 454 198L439 283L411 238L394 192Q308 250 208 214L194 285Z')+
      P('M151 191Q147 96 298 97Q432 75 464 179L456 209Q270 161 151 209Z','#a15bc7',11)+
      P('M175 178Q300 137 446 180L487 207Q432 224 376 208Q254 187 175 206Z','#522667',9)+
      T('CITY',303,151,46,paper,125,4)+
      L('M217 255Q243 236 284 254M341 251Q382 232 407 251',ink,15)+
      E(256,279,29,14,white,5)+E(370,276,29,14,white,5)+
      C(261,278,12,ink)+C(367,275,12,ink)+C(264,274,4,white)+C(370,271,4,white)+
      L('M310 269L294 321L321 326',shadow,8)+
      P('M235 369Q268 320 315 340Q366 318 399 363L350 354L315 361L278 355Z')+
      P('M266 368Q326 385 370 364Q320 432 266 368Z',white,7)+
      T('MEHMET',314,592,46,paper,238,6)+
      at(511,535,.65,12,P('M-80 104L-79 -29L-36 -53L-12 -148Q29 -183 37 -123L24 -56L90 -54Q118 -48 102 0L71 88L18 112Z',skin,14)+
        L('M45 -9L99 -6M42 33L87 38M36 70L70 75',shadow,8))+shine(104,353,32)
  }
  function dish(){
    const plate=E(320,388,288,177,ink,8)+E(320,365,286,178,metal,9)+E(320,353,252,151,paper,7);
    const fries=N(15,i=>at(123+i*24,248+(i*29)%80,1,(i*37)%120-60,R(-13,-106,26,145,5,gold,5)+L('M-6 -94V13',paper,4)));
    const onion=(x,y)=>E(x,y,31,16,'none',9)+E(x,y,31,16,'none',5).replace('stroke="'+ink+'"','stroke="#ffd8ee"');
    const meat=N(16,i=>at(137+i*24,279+(i*53)%118,1,i*47,P('M-35 -19L47 -8 19 24 -41 11Z',i%2?'#a34431':'#d87645',5)+L('M-21 -6L11 3','#722936',6)));
    const tomato=(x,y)=>E(x,y,47,30,red,6)+E(x,y,26,15,'#ff8864')+N(3,i=>C(x-14+i*14,y+i%2*6,4,paper));
    const greens=N(10,i=>C(109+i*45,286+26*Math.sin(i*3),42,i%2?lime:'#5eb863',5));
    const lemon=at(428,332,.9,-18,P('M-82 0A82 82 0 0 0 82 0Z',gold,7)+N(5,i=>G('rotate('+i*36+')',L('M0 0H69',white,5))));
    const cutlet=P('M99 361Q84 307 155 291Q171 217 239 242Q318 192 357 258Q452 262 469 336Q512 431 395 438Q324 495 230 449Q111 474 99 361Z',amber,9)+
      N(50,i=>C(157+(i*71)%253,295+(i*47)%120,i%4+2,i%3?rust:paper));
    const grill=N(5,i=>at(143+i*70,381-i*8,1,24,R(-31,-102,62,204,27,'#9b4332',7)+
      N(5,j=>L('M-21 '+(-69+j*32)+'l38 8','#542031',8))+L('M-17 -74V61','#e6894f',5)));
    let meal;
    if(scene==='Döner'||scene==='Dönerbox'){
      const box=scene==='Dönerbox';
      meal=(box?fries:P('M61 337Q33 40 347 103Q565 108 572 343Z',amber,10))+
        greens+tomato(195,258)+tomato(405,270)+meat+onion(303,285)+onion(383,322)+
        (box?P('M87 336L547 336 495 559H145Z',red,9)+P('M87 336L170 410 221 336M547 336L477 410 428 336',paper,6)+T('BOX',319,504,102,paper,239,7):
        P('M51 324Q300 453 577 325Q557 548 294 537Q98 521 51 324Z',amber,10)+
        N(26,i=>at(143+i*13,408+(i*31)%67,1,i*71,E(0,0,10,4,paper))));
    }else if(scene.includes('izza')){
      meal=E(320,347,282,209,amber,11)+E(320,337,252,180,red,6)+E(320,335,237,165,gold,5)+
        N(8,i=>G('translate(320 335) scale(1 .7) rotate('+i*45+')',L('M0 0V-233',rust,5)))+
        (scene==='Dönerpizza'?meat+onion(200,254)+onion(339,416)+onion(418,281):
        N(15,i=>at(320+Math.cos(i*2.39)*(i<5?79:185),335+Math.sin(i*2.39)*(i<5?54:126),1,i*22,
          scene==='Pizza Salami'?E(0,0,35,29,red,5)+C(-12,-7,5,paper)+C(8,10,5,paper):
          P('M-38 -19L27 -29 37 15 -14 29 -41 10Z','#ff98a0',5)+L('M-32 -11L21 -21',paper,5))));
    }else if(scene==='Nudeln'){
      meal=plate+N(33,i=>at(177+(i*71)%280,292+(i*47)%108,1,i*29,
        L('M-69 0Q-39 -50 0 0T69 0',rust,25)+L('M-69 0Q-39 -50 0 0T69 0',gold,15)))+
        tomato(300,259)+P('M324 254Q368 147 429 185Q418 243 324 254Z',lime,6);
    }else if(scene==='Handkäs'){
      meal=plate+N(3,i=>at(175+i*145,329+i%2*60,1,-9,R(-83,-26,166,93,37,amber,7)+E(0,-24,83,49,'#ffdf84',6)+onion(-18,-31)+onion(21,-5)))+
        N(26,i=>R(101+i*16,277+(i*29)%131,13,11,2,white,2));
    }else if(scene==='Ćevapčići')meal=plate+fries+grill+onion(379,395)+onion(418,428)+tomato(138,420);
    else if(scene==='Diplomatenplatte')meal=plate+fries+at(150,65,.82,0,cutlet)+at(29,93,.83,4,grill)+tomato(447,405)+onion(363,378);
    else meal=plate+fries+cutlet+(scene==='Frankfurter Schnitzel'?E(338,384,145,58,'#71a055',5)+N(24,i=>C(231+i*9,360+i*19%46,5,lime)):lemon);
    return turn(-7,meal)+shine(488,205,42)+shine(130,469,29)
  }
  function drinkArt(){
    if(scene==='Apfelwein'&&pubRoom.eiche){
      return turn(-5,R(46,59,548,410,12,'#f1dbb9',10)+
        R(94,76,452,113,6,'#943c21',8)+T('KULT EICHE',320,151,64,paper,384)+
        N(3,i=>R(59+174*i,206,172,226,24,'#ea8233',8))+
        R(34,377,570,173,9,'#43241c',10)+R(204,380,232,166,1,paper)+
        L('M217 382V544M423 382V544',rust,5)+E(320,493,152,29,ink)+
        cider(320,492,1.23)+shine(401,234,41))
    }
    if(scene==='Apfelwein')return pub();
    if(scene==='Bier')return turn(-7,
      L('M430 245Q615 170 539 403Q515 464 434 449',ink,52)+
      L('M430 245Q615 170 539 403Q515 464 434 449',metal,33)+
      R(113,169,330,388,38,metal,12)+R(135,194,286,322,24,amber,7)+
      N(4,i=>R(151+67*i,266,47,218,20,'#ffc549',4))+
      N(21,i=>C(158+(i*67)%241,255+(i*31)%217,4+i%5,paper))+
      R(99,132,355,98,36,white,8)+N(6,i=>C(135+56*i,152-42*Math.sin(i*.62),55,white))+
      R(140,184,39,125,19,white)+shine(415,194,49));
    const [label,color,liquid,cap]=({
      Ayran:['AYRAN','#4389cb','#fffbed',blue],
      Wasser:['WASSER','#60bde0','#b6f5ff',blue],
      Vodka:['VODKA','#b4cfe4','#e0f6ff','#4a57b9'],
      Jägermeister:['JÄGERMEISTER','#235348','#a74221','#fb7c24'],
      Kümmel:['KÜMMEL','#90bea1','#fff1ac',lime],
      Linie:['LINIE','#a1462b','#ffa739',red]
    })[scene];
    const shot=scene==='Linie'||scene==='Kümmel';
    return turn(-7,P('M138 520V236Q138 186 215 147L220 66H327L334 147Q403 175 403 236V520Q403 556 362 556H175Q138 556 138 520Z',color,12)+
      R(208,33,131,66,12,cap,9)+N(9,i=>R(220+i*13,44,5,39,2,ink))+
      L('M242 118L237 159Q164 200 164 242V478',paper,9)+
      R(139,248,263,211,8,paper,8)+R(144,259,253,34,2,cap)+
      T(label,270,365,54,ink,232)+L('M171 396H368',cap,9)+
      at(464,569,shot ? .88 : 1,0,
       P('M-65 0L-91 -'+(shot?161:297)+'H91L65 0Z',metal,9)+
       R(-63,shot?-130:-257,126,shot?104:231,7,liquid,4)+
       E(0,shot?-132:-258,65,11,white,4)+
       L('M-45 -107V-49',white,8)+
       (shot?T('2 cl',0,-55,31,ink,66):N(7,i=>C(-30+i*11,-55-(i*41)%174,7,white))))+
      shine(383,207,48))
  }
  const drawings={
    Ayran:drinkArt,Apfelwein:drinkArt,Bier:drinkArt,Wasser:drinkArt,Vodka:drinkArt,Jägermeister:drinkArt,Kümmel:drinkArt,Linie:drinkArt,
    Zigaretten:smoke,Cheeseburger:food,Honig:honey,
    luckyCat,flamingo,marina:hostess,diana:hostess,mehmet,town,activities,taxi:()=>auto('taxi'),pizza,stickers,board:dartboard,slots,form,
    clubs:scarf,car:()=>auto('car'),map,phone,bag,food,smoke,pub,honey,weapons,
    cops:()=>auto('cops'),settings,feedback
  };
  if(/^trip[0-9]+$/.test(scene))drawings[scene]=postcard;
  function consumeFrame(){
    const smoking=scene==='Zigaretten';
    const face=P('M52 631Q60 442 203 424L354 427Q486 449 496 640Z',navy,10)+
      P('M122 197Q110 47 295 82Q420 85 410 257L449 312 413 327Q428 475 309 475L202 428 161 324Z','#ed925e',12)+
      P('M134 201L211 199 194 333 236 411 350 470 289 472 165 398Z','#ae4943')+
      P('M89 220Q67 44 246 34Q387 11 414 130L573 190 400 187 228 162 185 249Z',navy,11)+
      L('M119 182Q266 113 440 171',gold,9)+T('S',300,121,73,gold)+
      R(198,213,101,68,18,ink,8)+R(316,218,101,64,16,ink,8)+L('M173 224L398 245',ink,12)+
      L('M233 262L264 229M349 265L378 231',blue,10)+
      P('M202 335L265 404 317 419 407 405Q383 504 267 462L205 417Z',ink)+
      G('',E(389,364,34,25,ink)+P('M361 352H413L408 364H371Z',white),'class="chew"')+
      L('M106 496L192 604M137 476L220 589',gold,10);
    const bite=smoking?R(395,348,140,21,5,paper,5)+R(522,348,12,21,3,red)+L('M530 336Q496 298 545 255T533 173',white,9):
      at(361,251,.34,0,(drawings[scene]||dish)());
    return face+G('',bite+P('M626 608L522 427Q537 358 480 365L454 380Q438 400 476 404L458 440 522 620Z','#ef9c64',9),'class="bite"')
  }
  host.innerHTML='<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 640 640" stroke-linejoin="round" stroke-linecap="round" font-family="Impact,Arial Black,system-ui,sans-serif" font-weight="1000">'+
    defs+sky+'<g class="subject">'+(using?consumeFrame():(drawings[scene]||dish)())+'</g></svg>'
}


function createMainMenu(guideSteps,releases,patchButton){
  const patchNotes=Object.values(releases).flat();
  const page=$('start').querySelector('.menuPage'),net=stickers.network,teams=stickers.teams;
  const home=document.createElement('section'),top=document.createElement('header');
  top.id='storyTop';home.id='storyHome';
  top.innerHTML='<button id="storyBack">‹ Hauptmenü</button><button id="storyBadge"><span></span><b></b></button>';
  home.innerHTML='<div id="storyActions"><small>TAUNUS · HESSEN</small><h2>Schwalbach<br><i>Stories</i></h2><nav></nav></div><div id="storyPanel" hidden></div>';
  page.prepend(top,home);
  const panel=$('storyPanel'),actions=$('storyActions'),badge=$('storyBadge'),back=$('storyBack');
  const storage='schwalbach.saves.1',lastKey='schwalbach.last.1';
  const read=k=>{try{return JSON.parse(localStorage.getItem(k))}catch{return null}};
  const write=(k,v)=>{try{localStorage.setItem(k,JSON.stringify(v));return true}catch{return false}};
  let selected=null,loading=null,lastSave=0,failed=false,accountLogin=false;
  const key=p=>p.player_id?'online-'+p.player_id:'local-'+p.club;
  const identity=()=>selected||read(lastKey);
  function paint(){
    const p=identity(),t=teams[p?.club];
    badge.firstChild.textContent=t?t[0]:'★';
    badge.lastChild.textContent=t?(p.nickname||'Lokal')+' · '+t[0]:'Gast · Anmelden';
    badge.style.setProperty('--color',t?.[2]||'#ef688a');
    badge.style.setProperty('--stripe',t?.[3]||'#ffc17b');
    badge.style.setProperty('--ink',t?.[4]||'#221527')
  }
  function button(parent,title,fn){
    const b=document.createElement('button');b.textContent=title;b.onclick=fn;parent.append(b);return b
  }
  function line(tag,txt,parent=panel){
    const el=document.createElement(tag);el.textContent=txt;parent.append(el);return el
  }
  function view(name,title){
    if(panel.contains($('profileBackup')))$('changeClub').after($('profileBackup'));
    page.dataset.scene=name;home.hidden=name==='play';actions.hidden=name!=='home';panel.hidden=name!=='panel';
    back.hidden=name==='home';panel.replaceChildren();
    if(title)line('h2',title);
    page.scrollTop=page.parentElement.scrollTop=0;paint()
  }
  function main(){
    loading=null;accountLogin=false;
    $('changeClub').after($('profileBackup'));
    view('home')
  }
  function begin(auto=false){
    $('changeClub').after($('profileBackup'));
    view('play');
    if(net.profile){stickers.choose(net.profile.club);return}
    stickers.reset();net.promptMode(auto)
  }
  function account(){
    loading=null;accountLogin=false;
    view('panel','Mein Account');
    const p=identity(),t=teams[p?.club];
    line('h3',t?(p.nickname||'Lokal')+' · '+t[1]:'Gast');
    if(net.profile){
      line('p','Online verbunden · '+stickers.count+' von 360 Klebestellen gehören dir.');
      panel.append($('profileBackup'));
      button(panel,'Spiel starten',()=>begin());
      button(panel,'Lokal spielen',()=>{stickers.reset();selected=null;view('play')})
    }else{
      line('p','Dein Online-Profil bleibt in diesem Browser angemeldet. Melde dich auf anderen Geräten mit Name und Spielpasswort an. Die alte Anmeldung verliert dabei den Zugriff. Dein Spielername ist öffentlich.');
      button(panel,'Online-Profil öffnen',()=>{accountLogin=true;net.promptMode(true)});
      line('p','Lokal spielst du ohne Anmeldung. Jeder Verein hat seinen eigenen Fortschritt.')
    }
  }
  function wiki(){
    view('panel','Schwalbach Stories Wiki');
    const search=line('input','');search.type='search';search.placeholder='Suchen … z. B. Dart, Auto, Karte';search.setAttribute('aria-label','Wiki durchsuchen');
    const chapters=[
      ['Spielstart und Speicherstände',
        ['Spiel starten','Beginne mit frischem Geld und Vorräten. Aufkleber bleiben erhalten. Der nächste automatische Speicherstand ersetzt den bisherigen dieses Profils.'],
        ['Spiel laden','Position, Bargeld, Tasche und Bedürfnisse werden auf diesem Gerät alle 15 Sekunden und beim Verlassen gespeichert. Du lädst zu Fuß im Freien. Laufende Aufträge, Fahrzeuge und Dialoge werden nicht gespeichert.']],
      ['Online und Konto',
        ['Lokal','Deine Aufkleber sind nur in diesem Browser sichtbar.'],
        ['Online','Alle teilen sich 360 Klebestellen. Überklebe andere Spieler und verfolge Ranglisten und Verlauf im Handy. Andere Spielfiguren siehst du nicht live.'],
        ['Mein Account','Lege dein Spielpasswort fest. Bei einem Browserwechsel reichen dann Name und Passwort. Sichere dir für den Notfall einen Einmalcode. Bei der Wiederherstellung ziehen dein Online-Profil und deine Aufkleber um. Lokale Spielstände bleiben auf dem alten Gerät.']],
      ...guideSteps(),['Orte und Besonderheiten',...patchNotes.filter(([k])=>!['Hauptmenü','Fehler behoben','Lokal oder online'].includes(k))]
    ];
    const sections=chapters.map(([title,...rows])=>{
      const d=line('details','');line('summary',title,d);
      for(const [k,v] of rows){line('b',k,d);line('p',v,d)}return d
    });
    const empty=line('p','Kein passender Eintrag.');empty.hidden=true;
    search.oninput=()=>{
      const q=search.value.trim().toLowerCase();
      for(const d of sections){d.hidden=!d.textContent.toLowerCase().includes(q);d.open=!!q&&!d.hidden}
      empty.hidden=sections.some(d=>!d.hidden)
    }
  }
  function saves(){
    view('panel','Spiel laden');
    const list=Object.values(read(storage)||{}).filter(s=>s&&teams[s.club]&&Number.isFinite(s.x)&&Number.isFinite(s.y)).sort((a,b)=>b.time-a.time);
    line('p',list.length?'Auf diesem Gerät · zuletzt gespeichert':'Noch kein Spielstand. Starte ein Spiel, um automatisch zu speichern.');
    for(const s of list)button(panel,(s.nickname||'Lokal')+' · '+teams[s.club][0]+' · '+s.cash+' €\n'+new Date(s.time).toLocaleString('de-DE'),()=>{
      loading=s;accountLogin=false;
      if(s.player_id)begin(true);
      else{stickers.reset();stickers.choose(s.club)}
    })
  }
  function save(){
    if(!active||!selected||!Number.isFinite(pos.x)||!Number.isFinite(pos.y))return;
    const all=read(storage)||{},p=selected;
    all[key(p)]={...p,x:pos.x,y:pos.y,cash,time:Date.now(),album:gamePhone.album.state(),business:gamePhone.business.state(),bag:adventure.savedBag(),levels:[0,1,2].map(needs.level)};
    if(!write(storage,all)&&!failed){failed=true;say('Spielstand','Der Browser konnte den Spielstand nicht speichern.')}
  }
  document.addEventListener('ss-save',save);
  document.addEventListener('visibilitychange',()=>{if(document.hidden)save()});
  window.addEventListener('pagehide',save);
  stickers.onChoose=i=>{
    selected={club:i,nickname:net.profile?.nickname||'',player_id:net.profile?.player_id||null};
    write(lastKey,selected);paint();
    if(accountLogin){account();return true}
    gamePhone.album.restore((loading||read(storage)?.[key(selected)])?.album);
    view('play');
    if(quickStart)controls.skipGuide();
    if(!loading){
      if(!quickStart)return false;
      placesArt.visit('kiosk');return true
    }
    const s=loading;loading=null;
    if(key(s)!==key(selected)){
      view('panel','Anderes Profil');line('p','Dieser Spielstand gehört zu einem anderen Profil.');return true
    }
    active=true;$('start').hidden=true;target=null;$('target').hidden=true;zoom=framedZoom(19);
    {
      teleport(s.x,s.y);cash=s.cash;gamePhone.business.restore(s.business);adventure.restoreBag(s.bag);needs.restore(s.levels);
      say('Spiel geladen',teams[i][1]+' · '+cash+' €')
    }
    return true
  };
  $('stickerLogin').addEventListener('close',()=>{
    if(!net.profile){loading=null;accountLogin=false;selected=null;stickers.reset();view('play')}
  });
  function renderNews(root,inGame=false){
    root.replaceChildren();
    const latest=read(lastKey);
    const club=net.profile?.club??(teams[latest?.club]?latest.club:teams.findIndex(t=>t[0]==='BSC'));
    if(inGame)line('h2','Was ist neu?',root);
    line('p',inGame?'Klappe eine Änderung auf und spring direkt dorthin.':
      'Direktstart · '+(net.profile?.nickname||'Lokal')+' · '+teams[club][1]+'. Ein vorhandener Spielstand dieses Profils wird geladen.',root);
    function jump(id){
      if(!inGame){
        if(id==='account')return account();
        if(id==='wiki')return wiki();
        if(id==='load')return saves();
        if(id==='settings')return $('setupStart').click();
        const p=net.profile||{club};
        loading=read(storage)?.[key(p)]||null;accountLogin=false;
        quickStart=true;
        try{stickers.choose(club)}finally{quickStart=false}
        if(!active)return
      }
      const tabs={album:'albumTab',news:'newsTab',immo:'immoTab',work:'schaffTab',dating:'matchTab',wiki:'guideTab',account:net.profile?'stickerTab':'guideTab'};
      if(tabs[id]){
        if(!inGame)gamePhone.open();
        $(tabs[id]).click();return
      }
      if(inGame)gamePhone.close();
      if(id==='settings'){ $('setupStart').click();return }
      if(pubRoom.inside)pubRoom.exit();
      const sq=marketSquare.xy;
      const outside={plaza:sq(0,0),shops:sq(-74,-2),jimmy:sq(106,-17),tunnel:sq(175,8),library:sq(71,4),music:sq(128,-14),town:sq(95,31),archive:sq(85,85),pitch:[-798,-18],school:[-195,600],green:[-619,-19],station:sq(21,8)};
      if(outside[id]){teleport(...outside[id]);zoom=framedZoom(id==='plaza'?6:12);return}
      if(['petro','forst','bad'].includes(id))return placesArt.visit(id);
      if(id==='street')return placesArt.visit('shell');
      const site=id==='cup'||id==='pub'?'raben':id==='kebap'?'city':id;
      if(site==='hira')$('hallStart').click();else placesArt.visit(site);
      pubRoom.enter(id);
      if(id==='cup')adventure.enrico()
    }
    const admin=line('details','',root);admin.className='newsCard';
    line('summary','Admin · Gebäudeübersicht',admin);
    line('p','Gemeinsam nach deinen Vorlagen · begehbare Innenräume',admin);
    const blockedTrip=inGame&&(mission||city.wanted||city.detained);
    function group(entries){
      const grid=line('div','',admin);grid.className='buildingList';
      for(const [id,title] of entries)button(grid,title,()=>jump(id)).disabled=!!blockedTrip
    }
    group([['pub','Zum Raben'],['eiche','Kult Eiche'],['kebap','City Kebap Haus'],['reise','Selected Travel'],['shell','Shell Select'],['kiosk','Kiosk'],['hira','Hira']]);
    line('p','Nach deinen Plänen · Außenansichten mit generierten Details',admin);
    group([['plaza','Marktplatz'],['shops','Ladenstraße'],['jimmy','Jimmy’s Treff'],['tunnel','Avrilléstraße']]);
    line('p','Bestehende Kartenmodelle und automatisch platzierte Außenfunde · vorläufig ohne eigenen Innenraum',admin);
    group([['library','Bücherei'],['music','Musikschule'],['town','Rat- & Bürgerhaus'],['archive','Archivbereich'],['pitch','Sportplatz'],['school','Schule'],['green','Grünfläche'],['station','Bahnhof']]);
    line('p','Weitere Außenmodelle mit Kauf- oder Bestellfunktion',admin);
    group([['petro','Pizza Petro'],['forst','Forsthaus'],['bad','Naturbad']]);
    if(blockedTrip)line('p','Reisen sind während Auftrag oder Fahndung gesperrt.',admin);
    const links={
      'Autogramm-Album':['album','Album ansehen'],Marktplatz:['plaza','Zum Marktplatz'],Direktstart:['news','Änderungen im Handy'],
      'Dartturnier':['cup','Zu Enrico'],ImmoTaunus:['immo','ImmoTaunus öffnen'],SchaffWas:['work','SchaffWas öffnen'],
      'Intro und Stadtklang':['settings','Toneinstellungen'],Spielpasswort:['account','Mein Account'],
      'Schwalbacher Kiosk':['kiosk','Zu Buggy und Bagira'],'Historisches Rathaus':['hira','Ins Hira'],
      Hauptmenü:['load','Spielstände anzeigen'],'Lokal oder online':['account','Mein Account'],
      Kneipenmusik:['pub','Zum Raben'],TaunusMatch:['dating','TaunusMatch öffnen'],
      'Selected Travel':['reise','Ins Reisebüro'],'Shell am Westring':['shell','Zur Shell'],
      'City Kebap Haus':['kebap','Zu Mehmet'],'Kult Eiche':['eiche','Zu Diana'],
      Fahrzeugschäden:['street','Zum Shell-Vorplatz'],Gebäudeschäden:['street','Zum Shell-Vorplatz'],'Fehler behoben':['reise','Zur Winkekatze']
    };
    for(const [date,entries] of Object.entries(releases)){
      line('h3',date,root).className='newsDate';
      for(const [title,description] of entries){
        const d=line('details','',root);d.className='newsCard';
        line('summary',title,d);line('p',description,d);
        let [id,label]=links[title]||['wiki','Wiki öffnen'];
        if(inGame&&['account','load'].includes(id)){
          id=id==='account'&&net.profile?'account':'wiki';label=id==='account'?'Aufkleberprofil öffnen':'Handy-Hilfe öffnen'
        }
        const travel=['plaza','cup','pub','hira','kiosk','reise','shell','kebap','eiche'].includes(id);
        const locked=inGame&&travel&&(mission||city.wanted||city.detained);
        if(inGame&&id==='news')continue;
        const b=button(d,locked?'Reise während Auftrag oder Fahndung gesperrt':label+'  ›',()=>jump(id));b.disabled=!!locked;
        d.ontoggle=()=>{if(d.open){
          for(const other of root.querySelectorAll('details[open]'))if(other!==d)other.open=false;
          d.scrollIntoView({block:'nearest'})
        }}
      }
    }
  }
  let quickStart=false;
  patchButton.onclick=()=>{view('panel','Was ist neu?');const list=line('div','');renderNews(list)};
  const nav=actions.querySelector('nav');
  button(nav,'Spiel starten',()=>begin(!!identity()?.player_id));
  button(nav,'Spiel laden',saves);
  button(nav,'Schwalbach Stories Wiki',wiki);
  button(nav,'Mein Account',account);
  actions.append(patchButton);back.onclick=main;badge.onclick=account;
  main();
  return {main,renderNews,tick(){if(active&&performance.now()-lastSave>15000){lastSave=performance.now();save()}}}
}


// Original title theme and outdoor ambience. Nothing to download.
const townSound=(()=>{
  let ctx,master,music,street,engine,passing,pan,road,noise,next=0,step=0,last=-1,chirp=0,bell=0,enabled=true;
  const intro=$('splash'),toggle=document.createElement('button'),pref=document.createElement('button');
  try{enabled=localStorage.getItem('schwalbach.audio')!=='off'}catch{}
  toggle.id='introAudio';toggle.type=pref.type='button';
  intro.append(toggle);$('quickKeys').before(pref);
  function labels(){
    toggle.textContent=enabled&&ctx?.state==='running'?'♫ Ton aus':'♫ Intro mit Ton';
    pref.textContent=enabled?'Intro & Stadtgeräusche · An':'Intro & Stadtgeräusche · Aus'
  }
  function gain(out,v=0){const g=ctx.createGain();g.gain.value=v;g.connect(out);return g}
  function osc(out,type,hz,at){
    const o=ctx.createOscillator();o.type=type;o.frequency.value=hz;o.connect(out);o.start(at);return o
  }
  function noiseBand(out,freq){
    const s=ctx.createBufferSource(),f=ctx.createBiquadFilter();s.buffer=noise;s.loop=true;f.type='bandpass';f.frequency.value=freq;f.Q.value=.75;
    s.connect(f);f.connect(out);s.start();return f
  }
  function start(){
    if(!enabled||document.hidden)return;
    try{
      if(!ctx){
        const Audio=window.AudioContext||window.webkitAudioContext;if(!Audio)return;
        ctx=new Audio();master=gain(ctx.destination,.58);music=gain(master);street=gain(master);
        noise=ctx.createBuffer(1,ctx.sampleRate*3,ctx.sampleRate);
        const d=noise.getChannelData(0);for(let i=0;i<d.length;i++)d[i]=Math.random()*2-1;
        noiseBand(gain(street,.08),450);
        pan=ctx.createStereoPanner?ctx.createStereoPanner():ctx.createGain();pan.connect(street);
        road=gain(pan);noiseBand(road,1200);
        engine=voice(street);passing=voice(pan);
        ctx.onstatechange=labels;next=ctx.currentTime+.05
      }
      if(ctx.state!=='running')ctx.resume().catch(()=>{});
      master.gain.setTargetAtTime(.58,ctx.currentTime,.04)
    }catch{enabled=false}
    labels()
  }
  function voice(out){
    const level=gain(out);
    return {level,low:osc(level,'triangle',54),high:osc(gain(level,.28),'sine',109)}
  }
  function motor(v,hz,vol,t){
    v.low.frequency.setTargetAtTime(hz,t,.1);v.high.frequency.setTargetAtTime(hz*2.013,t,.1);
    v.level.gain.setTargetAtTime(vol,t,.11)
  }
  function tone(out,at,hz,end,len,vol,type='sine',attack=.012){
    const g=gain(out),o=osc(g,type,hz,at);
    o.frequency.setValueAtTime(hz,at);o.frequency.exponentialRampToValueAtTime(end,at+len*.72);
    g.gain.setValueAtTime(0,at);g.gain.linearRampToValueAtTime(vol,at+attack);
    g.gain.exponentialRampToValueAtTime(.0001,at+len);o.stop(at+len+.01)
  }
  function hat(at,level,duration){
    const s=ctx.createBufferSource(),g=gain(music),f=ctx.createBiquadFilter();
    s.buffer=noise;f.type='highpass';f.frequency.value=duration>.12?1550:5700;
    s.connect(f);f.connect(g);g.gain.setValueAtTime(level,at);g.gain.exponentialRampToValueAtTime(.0001,at+duration);
    s.start(at);s.stop(at+duration)
  }
  const key=n=>440*2**((n-69)/12);
  function play(at,i){
    const k=i%16,bar=Math.floor(i/16)%8,root=[45,41,48,43,45,41,38,40][bar];
    const third=[3,4,4,4,3,4,3,4][bar];
    if(k===0)for(const n of [12,12+third,19,26]){
      const f=key(root+n);
      tone(music,at,f,f*1.004,3.8,.047,'triangle',.24);
      tone(music,at,f*.995,f,3.5,.034,'sine',.28)
    }
    if([0,3,6,8,11,14].includes(k)){
      const f=key(root-12+(k===11?7:0));tone(music,at,f*1.04,f,.55,.18,'triangle')
    }
    if(k%4===0)tone(music,at,136,36,.28,.29,'sine',.003);
    if(k%8===4){hat(at,.115,.21);tone(music,at,210,134,.16,.07)}
    if(k%2===0)hat(at,k%4?.043:.014,.085);
    const lead=[[7,12,14,15,12],[16,14,12,11,7],[12,16,19,14,12],[11,7,9,7,2],
      [19,15,14,12,7],[7,9,12,16,14],[15,12,10,7,5],[8,12,16,11,8]][bar][[0,3,6,10,12].indexOf(k)];
    if(lead!==undefined){
      const f=key(root+12+lead);
      tone(music,at,f*.98,f,.85,.089,'triangle',.024);tone(music,at+.41,f,f,.72,.027)
    }
  }
  function tick(){
    if(!ctx||ctx.state!=='running'||!enabled)return;
    const t=ctx.currentTime;
    if(t-last<.065)return;last=t;
    const outside=active&&!pubRoom.inside&&!mapOpen;
    music.gain.setTargetAtTime(active?0:intro.hidden ? .36 : .85,t,.28);
    street.gain.setTargetAtTime(outside?1:0,t,.17);
    if(!active){
      if(next<t)next=t+.015;
      while(next<t+.22){play(next,step++);next+=60/108/4}
    }
    if(!outside)return;
    const speed=Math.abs(carSpeed);
    motor(engine,47+Math.min(speed,35)*3.1,driving ? .12+Math.min(.08,speed*.004):0,t);
    let near=null,dist=39;
    for(const a of city.actors){
      if(a.walk||a.speed<.5)continue;
      const r=Math.hypot(a.x-pos.x,a.y-pos.y);
      if(r<dist){dist=r;near=a}
    }
    const v=near?Math.min(1,near.speed/10):0,level=(1-dist/39)**2;
    if(pan.pan)pan.pan.setTargetAtTime(near?Math.tanh((near.x-pos.x)/10):0,t,.14);
    motor(passing,54+v*60,level*.135,t);
    road.gain.setTargetAtTime(level*v*.28+(driving?Math.min(.16,speed*.006):0),t,.13);
    if(t>chirp){
      chirp=t+4+Math.random()*10;
      const f=2100+Math.random()*1100;
      for(let j=0;j<3;j++)tone(street,t+j*.16,f*(j===1?1.18:1),f*.76,.14,.026)
    }
    if(t>bell){
      bell=t+42+Math.random()*45;
      if(t>8)for(const gap of [0,1.35])for(const f of [440,668,899])tone(street,t+gap,f,f,3.5,.018)
    }
  }
  function switchSound(e){
    e.stopPropagation();
    enabled=e.currentTarget===toggle&&ctx?.state!=='running'?true:!enabled;
    try{localStorage.setItem('schwalbach.audio',enabled?'on':'off')}catch{}
    if(enabled)start();else if(ctx){master.gain.setTargetAtTime(0,ctx.currentTime,.025);ctx.suspend().catch(()=>{})}
    labels()
  }
  toggle.onclick=pref.onclick=switchSound;
  function unlock(e){if(enabled&&e.target!==toggle&&e.target!==pref&&ctx?.state!=='running')start()}
  document.addEventListener('pointerdown',unlock,true);document.addEventListener('keydown',unlock,true);
  document.addEventListener('visibilitychange',()=>{if(document.hidden)ctx?.suspend().catch(()=>{});else if(ctx)start()});
  labels();if(navigator.userActivation?.hasBeenActive)start();return {tick}
})();


// The supplied cover is embedded in the HTML, so the opening also works offline.
const controls=(()=>{
  const splash=$('splash'),cover=$('coverArt'),menu=$('phoneSettings'),deck=$('touchDeck');
  const poster=cover.cloneNode(false);poster.removeAttribute('id');poster.alt='';$('menuCover').append(poster);
  let introTimer,animation=0;
  // Reveal the comic panels individually, then light up the skyline and title.
  function animateCover(){
    if(matchMedia('(prefers-reduced-motion: reduce)').matches)return;
    const overlay=document.createElement('canvas'),g=overlay.getContext('2d');
    overlay.width=1024;overlay.height=1536;overlay.id='coverMotion';splash.append(overlay);
    const panels=[
      [0,[0,0,607,0,561,280,0,280]], [.12,[607,0,1024,0,1024,280,561,280]],
      [.28,[0,280,668,280,657,432,0,432]], [.38,[668,280,1024,280,1024,432,657,432]],
      [.5,[0,432,1024,432,1024,641,0,641]],
      [.65,[0,780,1024,780,1024,980,0,980]],
      [.78,[0,980,628,980,560,1324,0,1324]], [.89,[628,980,1024,980,1024,1324,560,1324]],
      [1,[0,1324,1024,1324,1024,1536,0,1536]],
      [1.12,[0,641,170,641,196,620,863,620,886,641,1024,641,1024,780,854,780,845,790,215,790,191,780,0,780]]
    ];
    const start=performance.now();
    function frame(t){
      const seconds=(t-start)/1000;
      g.clearRect(0,0,1024,1536);g.fillStyle='#160c21';
      for(const [delay,coords] of panels){
        const q=Math.min(1,Math.max(0,(seconds-delay)/.45));
        if(q>=1)continue;
        g.save();g.beginPath();for(let i=0;i<coords.length;i+=2)g.lineTo(coords[i],coords[i+1]);
        g.closePath();g.clip();g.globalAlpha=1-q*q;g.fillRect(0,0,1024,1536);
        if(q>0){g.globalAlpha=Math.sin(q*Math.PI)*.52;g.fillStyle='#ffc970';g.fillRect(0,0,1024,1536)}
        g.restore()
      }
      g.globalCompositeOperation='lighter';
      function light(x,y,r,color){
        const halo=g.createRadialGradient(x,y,0,x,y,r);halo.addColorStop(0,color);halo.addColorStop(1,'transparent');
        g.fillStyle=halo;g.fillRect(x-r,y-r,2*r,2*r)
      }
      if(seconds>1.6){
        const k=.48+.42*Math.sin(seconds*15);
        g.globalAlpha=k;light(587,1448,34,'#0860ff');light(610,1448,32,'#2677ff');
        g.globalAlpha=1-k;light(600,1452,36,'#ff3344');
        g.globalAlpha=.72;light((seconds-1.6)*1250-80,678,106,'#ffbd79')
      }
      g.globalAlpha=1;g.globalCompositeOperation='source-over';
      if(!splash.hidden)animation=requestAnimationFrame(frame)
    }
    frame(start)
  }
  function scenes(){
    const buildings=(HP.buildings.length+osmBlocks.length).toLocaleString('de-DE');
    const topics=[
      [buildings,'Gebäude',HP.stats.models.toLocaleString('de-DE')+' davon als 3D-Modelle.','town'],
      ['Pizza','liefern','Bring die Bestellung von Pizza Petro ans Ziel.','pizza'],
      ['Revier','markieren','Überklebe alle '+$('spotCount').textContent+' Vereinsaufkleber.','stickers'],
      ['Dart','501','Schlag Enrico mit einem Doppel.','board'],
      ['Raben','Trio','Drei Siebenen knacken den Jackpot.','slots'],
      ['Dein','Wagen','Jedes Modell hat sein eigenes Tempo.','car'],
      ['Deine','Stadtkarte','Zoome hinein und markiere dein Ziel.','map'],
      ['Zum','Raben','Bestell bei Marina am Tresen.','pub'],
      ['Tasche','& Essen','Pack Proviant ein und iss unterwegs.','bag']
    ];
    return topics
  }
  function showTitles(){
    const frame=$('introFrame'),topics=scenes();
    const [count,label,models]=topics.shift();
    const elapsed=splash.dataset.started?performance.now()-Number(splash.dataset.started):0;
    const opening=Math.max(100,3000-elapsed),spread=7800;
    splash.style.setProperty('--intro-time',(opening+2*spread)+'ms');
    function next(page){
      if(splash.hidden)return;
      cancelAnimationFrame(animation);$('coverMotion')?.remove();
      frame.hidden=false;
      frame.replaceChildren();
      if(page===2){
        frame.innerHTML=`<span class="creditsPop"><svg xmlns="http://www.w3.org/2000/svg" viewBox="-26 -34 395 394" role="img" aria-label="Loki mit schief gelegtem Kopf">
 <style>@media(prefers-reduced-motion:no-preference){.lokiTilt{transform-origin:176px 216px;animation:lokiLook 1.15s ease-out both}.lokiEyes{transform-origin:178px 190px;animation:lokiBlink .18s 2s both}}@keyframes lokiLook{0%,32%{transform:rotate(-3deg)}78%{transform:rotate(-24deg)}100%{transform:rotate(-20deg)}}@keyframes lokiBlink{0%,100%{transform:scaleY(1)}50%{transform:scaleY(.06)}}</style>
 <defs>
 <linearGradient id="lokiFur" x2=".28" y2="1"><stop stop-color="#aa7976"/><stop offset=".44" stop-color="#61454e"/><stop offset="1" stop-color="#392435"/></linearGradient>
 <linearGradient id="lokiEar" x2=".3" y2="1"><stop stop-color="#542a3c"/><stop offset=".67" stop-color="#bc6b6a"/><stop offset="1" stop-color="#57233d"/></linearGradient>
 <pattern id="lokiDots" width="7" height="7" patternUnits="userSpaceOnUse" patternTransform="rotate(25)"><circle r="2" cx="3" cy="3" fill="#a22153"/></pattern>
 </defs>
 <g stroke="#1b1024" stroke-linejoin="round" stroke-linecap="round" stroke-width="7">
 <circle cx="181" cy="194" r="152" fill="#ffb540" stroke="#fff1bc"/>
 <circle cx="181" cy="194" r="141" fill="#f35a52"/>
 <path d="M37 200L167 222 55 274 177 233 114 325 234 304 316 262 214 222 324 158 215 189 252 79 175 178 79 103 134 194Z" stroke="none" fill="url(#lokiDots)"/>
 <path d="M93 318Q94 225 188 214Q279 202 301 289Q224 376 93 318Z" fill="url(#lokiFur)"/>
 <path d="M158 273L184 285 213 268 205 302 226 331 199 323 184 341 167 313 151 319 163 298Z" fill="#fff1d2" stroke="none"/>
 <g class="lokiTilt" transform="rotate(-20 176 216)">
 <path d="M84 178C35 157 19 75 40 34Q57 3 90 33Q133 73 128 135M226 130C227 84 247 22 279 17C315 11 321 95 306 128Q296 162 277 174" fill="url(#lokiFur)"/>
 <path d="M81 146Q38 65 60 43Q84 39 113 128L90 109 96 142ZM247 129Q260 32 284 40Q308 62 282 145L275 116 260 145Z" fill="url(#lokiEar)" stroke-width="4"/>
 <path d="M70 153Q92 108 144 108Q181 98 213 108Q268 105 289 160Q311 219 271 266Q253 300 183 306Q109 306 79 259Q47 218 70 153Z" fill="url(#lokiFur)"/>
 <path d="M77 164Q106 113 152 119L135 130 181 116 162 130Q105 126 77 164M216 117Q268 120 284 175L260 147 268 165Z" fill="#e1a18a" stroke="none"/>
 <path d="M85 187Q104 135 145 161L169 189 190 185Q224 133 263 170Q295 215 237 244L126 247Q75 236 85 187Z" fill="#321e30" stroke="none"/>
 <path d="M90 166Q114 142 139 157M214 157Q246 139 266 168M146 145L161 158M207 145L193 158" fill="none" stroke-width="4"/>
 <g class="lokiEyes">
 <g transform="translate(118 191)"><circle r="25" fill="#976451"/><circle r="19" cx="-2" cy="-2" fill="#131221" stroke-width="2"/><path d="M-19 4Q-9 24 11 13Q-9 31 -19 4" fill="#6ba6c5" stroke="none"/><circle cx="-9" cy="-10" r="7" fill="#fff9db" stroke="none"/><circle cx="9" cy="3" r="3" fill="white" stroke="none"/></g><g transform="translate(237 191)"><circle r="25" fill="#976451"/><circle r="19" cx="-2" cy="-2" fill="#131221" stroke-width="2"/><path d="M-19 4Q-9 24 11 13Q-9 31 -19 4" fill="#6ba6c5" stroke="none"/><circle cx="-9" cy="-10" r="7" fill="#fff9db" stroke="none"/><circle cx="9" cy="3" r="3" fill="white" stroke="none"/></g>
 </g>
 <path d="M133 268Q177 249 228 269Q220 308 182 302Q143 301 133 268Z" fill="#a17676" stroke-width="5"/>
 <path d="M179 196C126 189 88 246 119 277Q136 293 178 264Q226 292 243 271C272 232 224 189 179 196Z" fill="url(#lokiFur)" stroke-width="6"/>
 <path d="M144 209Q176 190 211 207Q217 231 179 242Q147 230 144 209Z" fill="#241b29" stroke-width="5"/>
 <path d="M151 211Q173 198 198 209L174 210 163 217Z" fill="#91727b" stroke="none"/>
 <path d="M178 239V264M156 218L164 224M199 218L191 224" fill="none" stroke-width="5"/>
 <path d="M154 283Q179 271 203 284" stroke="#ffdab6" stroke-width="4" fill="none"/>
 <path d="M134 241h1m8 10h1m-15 3h1" stroke-width="4"/><path d="M220 241h1m8 10h1m-15 3h1" stroke-width="4"/>
 </g>
 <path d="M72 294Q89 275 118 292Q148 326 113 335L77 328Q56 323 72 294ZM250 301Q258 275 288 277Q311 281 313 307Q306 330 267 333Q240 331 250 301Z" fill="url(#lokiFur)" stroke-width="6"/>
 <path d="M87 310L84 326M106 313L105 331M272 311L274 329M291 304L295 321" stroke-width="4"/>
 <path d="M31 69L42 87 64 84 49 103 59 123 37 114 20 130 22 107 3 95 27 91Z" fill="#ffef9c" stroke-width="4"/>
 </g></svg><span class="lokiCredit"><small>Schwalbach Stories</small><strong>Erste Rohversion</strong><em>Designed by André</em><span>Idee &amp; Konzeption by <b>Loki Productions</b></span><b>Gerne Feedback ;)</b></span></span>`;
        splash.classList.add('finalCard');
        frame.removeAttribute('aria-hidden');
        const launch=document.createElement('button');
        launch.id='launchStories';launch.textContent='Schwalbach Stories Starten';
        frame.append(launch);launch.focus({preventScroll:true});return
      }
      const grid=document.createElement('span');
      grid.className='introGrid';
      grid.innerHTML='<span class="spreadTitle"><b>'+count+' '+label+'</b><small>'+models+'</small></span>';
      for(const [i,[first,last,note,panel]] of topics.splice(0,4).entries()){
        const tile=document.createElement('span');
        tile.className='introTile';tile.style.setProperty('--i',i);
        const art=document.createElement('span');
        drawIntroArt(art,panel);
        // Keep the four local SVG gradient and pattern references independent.
        art.innerHTML=art.innerHTML.replaceAll('comic','tile'+i+'comic');
        tile.append(art);
        const caption=document.createElement('span');
        caption.innerHTML='<b>'+first+' '+last+'</b><small>'+note+'</small>';
        tile.append(caption);grid.append(tile)
      }
      if(page)grid.firstChild.innerHTML='<b>Schwalbach Stories</b><small>Deine Stadt · Dein Spiel</small>';
      frame.append(grid);
      introTimer=setTimeout(()=>next(page+1),spread)
    }
    introTimer=setTimeout(()=>next(0),opening)
  }
  function skip(){
    clearTimeout(introTimer);cancelAnimationFrame(animation);$('coverMotion')?.remove();splash.hidden=true;$('introFrame').replaceChildren();
    document.removeEventListener('keydown',introKey,true);
    $('start').inert=false;
    requestAnimationFrame(()=>{if(!active&&!tutorial.open)mainMenu.main()});
  }
  function introKey(e){
    if(e.target.id==='introAudio'&&e.key!=='Escape')return;
    if(['Enter','Escape',' '].includes(e.key)){
      e.preventDefault();e.stopPropagation();skip()
    }
  }
  function ready(){
    if(splash.hidden)return;
    if(!cover.naturalWidth){skip();return}
    showTitles();splash.classList.add('showing');if(!splash.dataset.started)animateCover()
  }
  $('start').inert=true;
  splash.onclick=e=>{if(!splash.classList.contains('finalCard')||e.target.id==='launchStories')skip()};document.addEventListener('keydown',introKey,true);

  const stick=$('stick'),thumb=stick.firstElementChild,side=$('padSide'),size=$('padSize');
  const storage='schwalbach.touch.1',layerInputs=[...menu.querySelectorAll('[data-layer]')];
  const pedals=new Map(),mobile=matchMedia('(any-pointer:coarse), (max-width:900px)');
  let pad=null,mode='',lastMode='',onPhone=false,prefs={};
  try{prefs=JSON.parse(localStorage.getItem(storage))||{}}catch{}
  function applyPad(){
    deck.classList.toggle('mirrored',side.value==='right');
    deck.dataset.size=size.value
  }
  function save(){
    prefs.side=side.value;prefs.size=size.value;applyPad();
    try{localStorage.setItem(storage,JSON.stringify(prefs))}catch{}
  }
  // Suppress browser double-tap zoom while preserving the map's custom gestures.
  document.addEventListener('dblclick',e=>{if(onPhone)e.preventDefault()},{capture:true});
  function configure(){
    onPhone=mobile.matches||navigator.maxTouchPoints>0;
    document.body.classList.toggle('phoneUI',onPhone);
    // Keep a single phone button and the same focus/shortcut handling on both layouts.
    if(onPhone)$(driving?'drivePad':'thumbKeys').append($('openPhone'));
    else $('fanProgress').before($('openPhone'));
    clear();lastMode=''
  }
  let introduced=false,pageIndex=0,steps=[];
  const zoomKeys=document.createElement('div'),tutorial=document.createElement('dialog');
  zoomKeys.id='zoomKeys';zoomKeys.append($('plus'),$('minus'));
  $('mini').parentElement.append(zoomKeys);
  tutorial.id='quickGuide';tutorial.setAttribute('aria-labelledby','guideHeading');
  tutorial.innerHTML='<header><span id="guideStep"></span><button id="guideClose">Schließen ×</button></header>'+
    '<main aria-live="polite"><h2 id="guideHeading"></h2><dl></dl></main>'+
    '<footer><button id="guidePrev">‹ Zurück</button><button id="guideNext">Weiter ›</button></footer>';
  document.body.append(tutorial);
  function guideSteps(){
    const key=(mobile,desktop)=>onPhone?mobile:desktop;
    return [
      ['Zu Fuß',
        [key('Steuerkreis','WASD · Pfeile'),'Bewege deine Figur in die gewünschte Richtung.'],
        [key('Äußerer Rand','Shift'),key('Zieh den Kreis ganz nach außen, um zu sprinten.','Halte die Taste beim Laufen zum Sprinten.')],
        [key('Aktion','E · Aktion'),'Rede, bestelle oder klebe einen Aufkleber. Der Hinweis im Bild zeigt, was gerade geht.'],
        [key('Einsteigen','F · Auto'),'Stell dich neben einen Wagen und steig ein.']],
      ['Beim Fahren',
        [key('← und →','A und D'),'Lenke nach links oder rechts.'],
        [key('Gas','W'),'Halte die Taste zum Beschleunigen.'],
        [key('Bremse','Leertaste'),'Bremse bis zum Stillstand.'],
        [key('Rückwärts','S'),'Gedrückt halten, erst abbremsen, dann zurücksetzen.'],
        [key('Aussteigen','F'),'Halte an und verlasse den Wagen.']],
      ['Kamera und Karte',
        ['＋ und −','Neben der Minikarte stellst du die Kamera näher oder weiter weg.'],
        [key('Karte · Minikarte','M · Stadtkarte'),'Öffne die große Karte. Ziehe zum Verschieben.'],
        [key('Zwei Finger · ＋ / −','Mausrad · ＋ / −'),'Vergrößere oder verkleinere den Kartenausschnitt.'],
        ['Suche · Filter','Suche nach Namen oder wähle eine Kategorie.'],
        ['Ich · Ziel · Alle','Zeige deine Position, dein Ziel oder die ganze Stadt.']],
      ['Ziele setzen',
        [key('Antippen','Anklicken'),'Wähle einen Punkt auf der Karte oder einen Listeneintrag als Ziel.'],
        ['Ziel löschen','Entferne die Markierung.'],
        ['Zum Ziel reisen','Springe direkt zum markierten Ort. Bei Fahndungen und laufenden Lieferungen ist das gesperrt.'],
        ['OSM-Import','Lade optional zusätzliche Orte aus einer lokalen Kartendatei.'],
        [key('Schließen','M · Esc'),'Zurück ins Spiel.']],
      ['Dein Spielhandy',
        [key('Handy','P · Handy'),'Öffne deine Apps und pausiere das Spiel.'],
        ['Uber','Wähle eines von fünf kostenlosen Reisezielen.'],
        ['Aufträge','Wähle eine Aufgabe im Raben. Das Ziel erscheint auf der Karte.'],
        ['Erklärungen','Lies die Spielregeln oder öffne diese Einführung erneut.'],
        ['Alle Apps · ×','Zurück zur App-Auswahl oder Handy schließen.']],
      ['Einkaufen und Vorräte',
        ['Kaufen','Wähle einen Artikel und bestätige den Preis. „Abbrechen“ kostet nichts.'],
        [key('Tasche','I · Tasche'),'Wähle Essen oder ein Getränk zum Verbrauchen.'],
        ['Balken','Zeigen Hunger, Durst und Nikotin. Tippe darauf für die Tasche.'],
        [key('Rauchen','C · Rauchen'),'Verbrauche eine Zigarette aus der Tasche.'],
        ['Weiter','Schließe das Comicbild sofort.']],
      ['Verein und Jobs',
        ['Vereinszähler','Zeige die Aufkleber auf der Karte. Neun weitere sind im Raben.'],
        [key('Aktion','E'),'Zu Fuß am Aufkleber überkleben oder im Taxi eine Fahrt annehmen.'],
        ['Pizza ausliefern','Starte bei Pizza Petro eine Lieferung. Nutze am Ziel wieder die Aktionstaste.'],
        ['Auftrag abbrechen','Beende einen laufenden Fahr- oder Lieferauftrag in der Tasche ohne Lohn.'],
        ...(!onPhone?[['Formular 27B','E startet abseits anderer Aktionen den Botengang.']]:[])],
      ['Kneipen und City Kebap Haus',
        [key('Aktion','E'),'Bestelle bei Marina, Diana oder Mehmet, rede im Raben mit Peter oder starte ein Minispiel.'],
        [key('Trinken','G'),'Nimm einen Schluck aus deinem Glas.'],
        [key('Aktion am Tisch','H'),'Stell das Glas ab oder nimm es wieder auf.'],
        [key('Plan','M'),'Wechsle zwischen Raumübersicht und Nahansicht.'],
        [key('Raus','Esc'),'Verlasse das Gebäude. Dein Glas bleibt hier.']],
      ['Minispiele',
        ['Einsatz','Wähle am Automaten 1, 2, 5 oder 10 € Spielgeld.'],
        ['Drehen','Starte die Walzen mit dem gewählten Einsatz.'],
        ['Zielen','Bewege das Fadenkreuz auf der Dartscheibe.'],
        ['Werfen','Lass los oder nutze die Wurftaste. Spiele 501 mit Doppel-Aus gegen Enrico oder den Automaten.'],
        ['Schließen','Beende das Minispiel.']],
      ['Waffen und Polizei',
        [key('Waffenanzeige','Q'),'Wechsle zwischen den drei Waffen und unbewaffnet.'],
        ...(!onPhone?[['1 · 2 · 3 · 0','Pistole, Ebbelwoi Kanone oder Marlboro Blaster wählen. 0 steckt die Waffe weg.']]:[]),
        [key('Spielfeld antippen','Klick · Leertaste'),key('Mit gezogener Waffe aufs Ziel tippen, um zu feuern.','Klicke zum Zielen und Feuern. Die Leertaste feuert in Blickrichtung.')],
        ['Fahndung','Bleib fünf Sekunden außerhalb aller blauen Suchkreise. Nach einer Festnahme geht es an der Wache weiter.']],
      ['Stadtleben',
        [key('☰ · Einstellungen','Menü'),'Öffne die zusätzlichen Bedienelemente.'],
        [key('Menschen','Fußgänger'),'Schalte Passanten ein oder aus.'],
        ['Verkehr','Schalte fahrende Autos und Polizeistreifen ein oder aus.'],
        ['Parkplätze','Blende parkende Fahrzeuge ein oder aus.'],
        ...(!onPhone?[['Stadtleben','Schalte alle drei Gruppen gemeinsam um.']]:[])],
      ['Deine Einstellungen',
        ...(onPhone?[['Steuerfeld · Größe','Tausche die Seiten der Steuerung und passe die Tastengröße an.'],['Kamerazoom','Stelle den Abstand zur Spielfigur ein.']]:[]),
        [key('Straßennamen','N'),'Schalte die Beschriftung der Straßen um.'],
        [key('Geodaten','O'),'Zeige technische Kartendaten an.'],
        ['Schnellreise','Wähle Marktplatz, Raben, Rathaus oder einen weiteren Ort.'],
        ['Vollbild','Blende die Browserleisten aus, wenn dein Browser es erlaubt.'+(onPhone?' Mit „Fertig“ schließt du die Einstellungen.':'')]]
    ]
  }
  const releases={
    '21.12.2026':[
    ['Autogramm-Album','20 Karten, 21 Menschen. Such die goldenen Karten und sammle sie zu Fuß mit E oder Aktion ein. Bei 5, 10, 15 und 20 Karten gibt es einmalig 25, 50, 75 und 150 €. Das volle Album bringt den Titel Schwalbacher Stadtkenner. Der Stand bleibt auf diesem Gerät.'],
    ['Marktplatz','Entdecke Pasta La Vista, Limes-Apotheke, Post, Eisdiele und Bäckerei. Am unteren Platz warten Bücherei, Jimmy’s Treff und die Musikschule. An der Avrilléstraße kannst du durch den Tunnel fahren.'],
    ['Dartturnier','Sprich im Raben mit Enrico. Acht Leute, 10 € Einsatz pro Kopf, 80 € für den Sieger. Pro Runde spielst du ein Leg 501 mit Double Out. Bei Enrico kannst du bis zum Neuladen weiterspielen. Zum Turnier gibt es Rockmusik und sechs neue Gäste.'],
    ['Direktstart','Klappe im Hauptmenü oder im Spielhandy unter „Änderungen“ einen Eintrag auf. Die Schaltfläche führt dich direkt zum Ort, zur App oder zur passenden Menüseite.'],
    ['ImmoTaunus','Kaufe Betriebe im Handy. Alle drei aktiven Spielminuten gibt es Geld. Das Naturbad kostet Geld. Verkaufen bringt 70 % zurück. Nutze „Spiel laden“, um deinen Besitz zu behalten.'],
    ['SchaffWas','Nimm im Chat einen Nebenjob an. Hol die Sendung ab und bring sie zu Fuß oder mit dem Auto zur zweiten Person. Halte an und drücke Aktion. Manchmal wird am Ziel gefeilscht.'],
    ['Intro und Stadtklang','Mit „Intro mit Ton“ startest du die Titelmusik. Draußen hörst du Motoren, vorbeifahrende Autos, Vögel und Glocken. In den Einstellungen kannst du den Ton für Intro und Stadt umschalten.'],
    ['Spielpasswort','Lege unter „Mein Account“ ein eigenes Passwort fest. Auf einem neuen Gerät reichen dann Name und Spielpasswort. Ein Einmalcode setzt dein Passwort zurück.'],
    ['Schwalbacher Kiosk','Kaufe links bei Buggy und Bagira ein. Die DPD-Pakete liegen rechts neben dem Ausgang.'],
    ['Historisches Rathaus','Geh vom Flur nach rechts. Setz dich unten an einen der drei Tische. Die Bedienung nimmt deine Bestellung auf. Iss und trink mit Aktion oder bestelle direkt am Tresen.'],
    ['Hauptmenü','Starte ein Spiel, lade einen lokalen Spielstand oder suche im Wiki. Über die Vereinsfarben oben rechts öffnest du dein Profil.'],
    ['Lokal oder online','Deine Anmeldung bleibt im Browser. Nutze auf einem anderen Gerät deinen Namen und dein Spielpasswort oder deinen privaten Einmalcode. Die Ranglisten und den Verlauf findest du online im Spielhandy.'],
    ],
    '20.12.2026':[
    ['Kneipenmusik','Im Raben und in der Eiche läuft irische Pubmusik. Hin und wieder rufen Gäste nach Marina oder Diana.'],
    ['TaunusMatch','Entdecke 50 Profile im Spielhandy. Wische nach rechts, chatte mit deinen Matches und verabrede dich in Schwalbach.'],
    ['Selected Travel','Winkekatze Dirk zeigt dir den Weg zu zwölf Reiseprospekten. Buche am Terminal und sammle Flamingo-Stempel.'],
    ['Shell am Westring','Fahr zwischen den Zapfsäulen durch und kaufe im Shop zum Kioskpreis ein.'],
    ['City Kebap Haus','Bestelle bei Mehmet zum Mitnehmen oder iss mit deinem Tablett im Wintergarten.'],
    ['Kult Eiche','Bestelle bei Diana, spiele Eichen-Trio oder tritt beim E-Dart gegen den Automaten an.'],
    ['Fahrzeugschäden','Alle drei Waffen zählen. Nach drei Treffern raucht ein Auto, nach fünf explodiert es.'],
    ['Gebäudeschäden','Nach 10 Treffern splittern Fenster, ab 25 brennt es und bei 50 folgt die Explosion.'],
    ['Fehler behoben','Spielfigur und Sprechblase bei Selected Travel werden wieder gemeinsam gezeichnet.']
    ]
  };
  const patchButton=document.createElement('button');
  patchButton.id='patchNotes';patchButton.textContent='Was ist neu? · '+Object.keys(releases)[0];
  const mainMenu=createMainMenu(guideSteps,releases,patchButton);
  function showStep(index){
    pageIndex=Math.min(steps.length-1,Math.max(0,index));
    const [title,...rows]=steps[pageIndex];
    $('guideStep').textContent='STEUERUNG  ·  '+(pageIndex+1)+' / '+steps.length;
    $('guideHeading').textContent=title;
    tutorial.querySelector('dl').innerHTML=rows.map(([button,action])=>'<dt>'+button+'</dt><dd>'+action+'</dd>').join('');
    tutorial.querySelector('main').scrollTop=0;
    $('guidePrev').disabled=!pageIndex;
    $('guideNext').textContent=pageIndex===steps.length-1?'Fertig':'Weiter ›'
  }
  function openGuide(){
    keys.clear();city.unhold();steps=guideSteps();showStep(0);
    tutorial.showModal();$('guideNext').focus({preventScroll:true})
  }
  $('guideClose').onclick=()=>tutorial.close();
  $('guidePrev').onclick=()=>showStep(pageIndex-1);
  $('guideNext').onclick=()=>pageIndex===steps.length-1?tutorial.close():showStep(pageIndex+1);
  tutorial.onclose=()=>keys.clear();
  tutorial.onkeydown=e=>{
    e.stopPropagation();
    if(e.key==='ArrowLeft'||e.key==='ArrowRight'){
      e.preventDefault();showStep(pageIndex+(e.key==='ArrowRight'?1:-1))
    }
  };
  const replay=document.createElement('button');
  replay.id='guideReplay';replay.textContent='Steuerung durchblättern';replay.onclick=openGuide;
  $('phoneGuide').querySelector('h2').after(replay);
  function init(){
    for(const [id,factor] of [['plus',1.2],['minus',1/1.2]]){
      $(id).onclick=()=>{
        changeZoom(factor);
        if(onPhone){prefs.zoom=zoom/(W<H ? .90 : 1);save()}
        $(id).blur()
      }
    }
    configure();
    window.ssBootDone?.();
    if(splash.dataset.skip)skip();
    else if(cover.complete)ready();
    else{cover.onload=ready;cover.onerror=skip}
    if(!onPhone)return;
    if(prefs.side==='right')side.value='right';
    size.value=['small','medium','large'].includes(prefs.size)?prefs.size:'medium';
    applyPad();
    if(Number.isFinite(prefs.zoom))zoom=framedZoom(prefs.zoom);
    if(typeof prefs.names==='boolean')showNames=prefs.names;
    for(const input of layerInputs){
      const id=input.dataset.layer;
      if(typeof prefs[id]==='boolean'&&prefs[id]!==($(id).getAttribute('aria-pressed')==='true'))$(id).click()
    }
  }
  side.onchange=size.onchange=save;
  $('phoneZoom').oninput=e=>{zoom=Number(e.target.value);prefs.zoom=zoom/(W<H ? .90 : 1);save()};
  $('phoneNames').onchange=e=>{showNames=e.target.checked;prefs.names=showNames;save()};
  for(const input of layerInputs)input.onchange=()=>{
    const id=input.dataset.layer;$(id).click();prefs[id]=input.checked;save()
  };
  function layerLabels(){
    $('directCars').textContent=city.traffic?'Verkehr aus':'Verkehr an';
    $('directPeople').textContent=city.people?'Menschen aus':'Menschen an'
  }
  for(const [id,layer] of [['directCars','trafficBtn'],['directPeople','walkBtn']]){
    $(id).onclick=()=>{$(layer).click();prefs[layer]=$(layer).getAttribute('aria-pressed')==='true';save();layerLabels()}
  }
  function settings(){
    clear();keys.clear();city.unhold();
    $('quickKeys').hidden=!active;
    for(const child of $('quickKeys').children)child.hidden=pubRoom.inside&&child.id!=='touchBag';
    $('phoneZoom').parentElement.hidden=$('phoneNames').parentElement.hidden=$('phoneLayers').hidden=pubRoom.inside;
    $('phoneZoom').value=zoom;$('phoneNames').checked=showNames;
    for(const input of layerInputs)input.checked=$(input.dataset.layer).getAttribute('aria-pressed')==='true';
    for(const id of ['touchPlaces','touchPub','touchHall','touchHome'])$(id).disabled=!city.allowed;
    $('touchPlaces').replaceChildren(...Array.from($('visitPlaces').options,o=>new Option(o.text,o.value)));
    menu.showModal();menu.scrollTop=0
  }
  $('setupStart').onclick=$('touchMenu').onclick=settings;
  $('resume').onclick=()=>menu.close();
  menu.onclose=()=>{keys.clear();document.activeElement?.blur()};
  for(const [id,source] of [['touchBag','bagBtn'],['touchHome','reset'],
    ['touchPub','visitPub'],['touchHall','visitHall'],['touchDebug','debugBtn']]){
    $(id).onclick=()=>{menu.close();$(source).click()}
  }
  $('touchPlaces').onchange=e=>{menu.close();placesArt.visit(e.target.value)};
  $('touchCar').onclick=()=>pubRoom.inside?pubRoom.exit():toggleCar();
  $('touchMap').onclick=()=>pubRoom.inside?pubRoom.overview():showMap(true);
  $('touchAct').onclick=()=>adventure.action();

  // The thumbstick is for walking only. Direction buttons and pedals accept simultaneous touches.
  function resetStick(){
    if(pad!==null){
      for(const k of ['arrowup','arrowdown','arrowleft','arrowright','shift'])keys.delete(k);
      pad=null;thumb.style.transform=''
    }
  }
  function clear(){
    resetStick();
    for(const b of pedals.values()){keys.delete(b.dataset.pedal);b.classList.remove('pressed')}
    pedals.clear()
  }
  function steer(e){
    if(e.pointerId!==pad)return;
    const b=stick.getBoundingClientRect(),r=b.width*.5;
    const x=(e.clientX-b.left-r)/r,y=(e.clientY-b.top-r)/r;
    const d=Math.hypot(x,y),k=r*.57/Math.max(1,d),threshold=Math.max(.16,d*.38);
    thumb.style.transform='translate('+x*k+'px,'+y*k+'px)';
    for(const [key,value] of [['arrowup',-y],['arrowdown',y],['arrowleft',-x],['arrowright',x]]){
      if(value>threshold)keys.add(key);else keys.delete(key)
    }
    if(d>.82)keys.add('shift');else keys.delete('shift')
  }
  stick.onpointerdown=e=>{
    if(driving||pad!==null)return;
    e.preventDefault();pad=e.pointerId;stick.setPointerCapture(pad);steer(e)
  };
  stick.onpointermove=steer;
  stick.onpointerup=stick.onpointercancel=stick.onlostpointercapture=e=>{if(e.pointerId===pad)resetStick()};
  for(const b of deck.querySelectorAll('[data-pedal]')){
    b.onpointerdown=e=>{
      if(!driving||b.classList.contains('pressed'))return;
      e.preventDefault();b.setPointerCapture(e.pointerId);pedals.set(e.pointerId,b);
      keys.add(b.dataset.pedal);b.classList.add('pressed')
    };
    b.onpointerup=b.onpointercancel=b.onlostpointercapture=e=>{
      if(!pedals.delete(e.pointerId))return;
      keys.delete(b.dataset.pedal);b.classList.remove('pressed')
    }
  }
  addEventListener('blur',clear);document.addEventListener('visibilitychange',clear);
  mobile.addEventListener('change',configure);
  const root=document.documentElement;
  const fullButtons=document.querySelectorAll('[data-full]');
  const fullscreen=()=>document.fullscreenElement||document.webkitFullscreenElement||document.mozFullScreenElement||document.msFullscreenElement;
  let manual=false;
  function fullLabels(){
    for(const button of fullButtons){
      button.textContent=fullscreen()?'Vollbild beenden':'Vollbild';
      button.setAttribute('aria-pressed',String(!!fullscreen()))
    }
  }
  function fullHelp(){
    const help=$('fullHelp');
    help.querySelector('p').textContent=onPhone?
      'Öffne den Link direkt im Browser. Falls der Browser es anbietet, kannst du das Spiel über „Zum Startbildschirm hinzufügen“ als Web-App öffnen.':
      'Versuche die Vollbildfunktion im Menü deines Browsers oder die Taste F11.';
    if(!help.open)help.showModal()
  }
  async function changeFull(auto=false){
    if(!auto)manual=true;
    const exit=!!fullscreen();
    if(auto&&(manual||exit))return;
    const method=exit?(document.exitFullscreen||document.webkitExitFullscreen||document.mozCancelFullScreen||document.msExitFullscreen):
      (root.requestFullscreen||root.webkitRequestFullscreen||root.mozRequestFullScreen||root.msRequestFullscreen);
    try{
      if(!method)throw Error();
      await method.call(exit?document:root);
      fullLabels()
    }catch{if(!auto)fullHelp()}
  }
  for(const name of ['fullscreenchange','webkitfullscreenchange','mozfullscreenchange','MSFullscreenChange'])
    document.addEventListener(name,fullLabels);
  for(const button of fullButtons)button.onclick=()=>changeFull();
  $('startSpots').addEventListener('click',e=>{
    if(onPhone&&e.isTrusted&&e.target.closest('button'))changeFull(true)
  },true);
  fullLabels();

  // Measure only when a message or the touch layout changes.
  let lastNotice='';
  function placeNotice(){
    const el=$('comic');
    if(!onPhone||deck.hidden||el.hidden){lastNotice='';return}
    const key=[mode,innerWidth,innerHeight,deck.className,deck.dataset.size,$('actHint').hidden,el.textContent].join('|');
    if(key===lastNotice)return;
    lastNotice=key;
    const boxes=[mode==='car'?$('drivePad'):stick,$('thumbKeys')].map(b=>b.getBoundingClientRect()).sort((a,b)=>a.left-b.left);
    const [left,right]=boxes,gap=right.left-left.right-20;
    const hint=$('actHint').getBoundingClientRect();
    const between=innerWidth>innerHeight&&gap>=165;
    const edge=between?Math.min(left.bottom,right.bottom):Math.min(left.top,right.top);
    el.style.setProperty('--notice-x',(between?(left.right+right.left)/2:innerWidth/2)+'px');
    el.style.setProperty('--notice-w',Math.min(425,between?gap:innerWidth-28)+'px');
    el.style.setProperty('--notice-bottom',(innerHeight-Math.min(edge,hint.height?hint.top:innerHeight)+7)+'px')
  }
  function sync(){
    mainMenu.tick();townSound.tick();
    if(active&&!introduced){
      introduced=true;
      if(onPhone&&Number.isFinite(prefs.zoom))zoom=framedZoom(prefs.zoom);
      requestAnimationFrame(openGuide)
    }
    mode=!onPhone||!active||mapOpen||adventure.panel||gamePhone.visible||menu.open||!splash.hidden?'off':
      pubRoom.inside?'pub':driving?'car':'walk';
    if($('handSmoke').disabled!==needs.smoking)$('handSmoke').disabled=needs.smoking;
    if(mode===lastMode){placeNotice();return}
    lastNotice='';
    $('layerShortcuts').classList.toggle('visible',mode==='car'||mode==='walk');
    layerLabels();
    clear();lastMode=mode;deck.hidden=mode==='off';deck.dataset.mode=mode;
    const tools=mode==='car'?$('drivePad'):$('thumbKeys');
    if($('handBag').parentElement!==tools){
      tools.append($('touchMap'),$('handBag'),$('handSmoke'));
      if(onPhone)tools.append($('openPhone'))
    }
    $('touchCar').textContent=mode==='pub'?'Raus':driving?'Aussteigen':'Einsteigen';
    $('touchMap').textContent=mode==='pub'?'Plan':'Karte';placeNotice()
  }
  return {sync,init,skipGuide(){introduced=true},renderNews:mainMenu.renderNews,get paused(){return tutorial.open||gamePhone.visible||menu.open||!splash.hidden}}
})();


const sceneSize=320, sceneTiles=new Map();
let sceneScale=0,sceneAge=0;
function paintTile(x,y,scale,limit){
  const n=sceneSize;
  let tile;
  if(sceneTiles.size>=limit){
    let oldest=Infinity,oldKey;
    for(const [key,item] of sceneTiles)if(item.age<oldest){
      oldest=item.age;oldKey=key;tile=item;
    }
    sceneTiles.delete(oldKey);
  }else{
    const canvas=document.createElement('canvas');
    canvas.width=canvas.height=n;
    tile={canvas,ctx:canvas.getContext('2d',{alpha:false})};
  }
  const ctx=tile.ctx,l=x*n/scale,t=y*n/scale,w=n/scale;
  ctx.setTransform(scale,0,0,scale,-x*n,-y*n);
  // Include overhanging roofs, shadows and road edges. Preserve painter order across seams.
  const v=visible(l-10,t-10,l+w+10,t+w+10);
  for(const k in v)v[k]=[...v[k]].sort((a,b)=>a.order-b.order);
  world(ctx,v,true,[l,t,l+w,t+w]);
  marketSquare.paint(ctx,l,t,l+w,t+w,true);
  tile.age=sceneAge;
  sceneTiles.set(x+','+y,tile);
  return tile;
}
function drawScene(){
  const n=sceneSize,scale=zoom*dpr;
  if(sceneScale!==scale){sceneTiles.clear();sceneScale=scale}
  const left=Math.round(cam.x*scale-game.width/2),top=Math.round(cam.y*scale-game.height/2);
  const right=left+game.width,bottom=top+game.height;
  const x1=Math.floor(left/n),x2=Math.floor((right-1)/n);
  const y1=Math.floor(top/n),y2=Math.floor((bottom-1)/n);
  const limit=(Math.ceil(game.width/n)+3)*(Math.ceil(game.height/n)+3);
  const dx=(pos.x-cam.x)*scale,dy=(pos.y-cam.y)*scale;
  let missing=false,next=null,priority=Infinity;
  sceneAge++;
  c.save();c.resetTransform();
  for(let y=y1-1;y<=y2+1;y++)for(let x=x1-1;x<=x2+1;x++){
    let tile=sceneTiles.get(x+','+y);
    if(x>=x1&&x<=x2&&y>=y1&&y<=y2){
      if(!tile){tile=paintTile(x,y,scale,limit);missing=true}
      tile.age=sceneAge;
      c.drawImage(tile.canvas,x*n-left,y*n-top);
    }else if(!tile){
      const gapX=Math.max(left-(x+1)*n,x*n-right,0);
      const gapY=Math.max(top-(y+1)*n,y*n-bottom,0);
      const aheadX=(x<x1?-dx:x>x2?dx:0),aheadY=(y<y1?-dy:y>y2?dy:0);
      const distance=Math.max(gapX-aheadX*2,gapY-aheadY*2);
      if(distance<priority&&distance<n*.65){priority=distance;next=[x,y]}
    }else tile.age=sceneAge;
  }
  c.restore();
  // Prepare at most one extra tile per frame, prioritising the direction of travel.
  if(next&&!missing&&!mapOpen)paintTile(next[0],next[1],scale,limit);
}
// Garten Nelly-Sachs-Weg 2b, rund vier Meter hinter der Rückwand.
const chairSmoke=[[[-1.42,0],[1.23,0]],[[-1.28,0],[1.1,1.98]],[[1.23,0],[-1.08,1.98]],[[1.2,0],[1.87,-2.16]]];
function drawGardenFire(){
  const X=sx(194.27),Y=sy(61.6),z=zoom;
  if(X<-7*z||X>W+6*z||Y<-2*z||Y>H+17*z)return;
  const t=performance.now()/1000,tau=2*Math.PI;
  c.save();c.translate(X,Y);c.scale(z,z);c.lineCap='round';
  function oval(x,y,w,h,color){
    c.fillStyle=color;c.beginPath();c.ellipse(x,y,w,h,0,0,tau);c.fill()
  }
  function line(x,y,u,v,w,color){
    c.strokeStyle=color;c.lineWidth=w;c.beginPath();c.moveTo(x,y);c.lineTo(u,v);c.stroke()
  }
  const light=c.createRadialGradient(0,0,0,0,0,1.9+.12*Math.sin(9*t));
  light.addColorStop(0,'#ffb435d9');light.addColorStop(1,'#ff5e1400');
  oval(0,0,2.1,2.1,light);oval(.12,.25,.81,.41,'#20122199');
  for(const sign of [-1,1])line(sign*.3,0,sign*.46,.46,.12,'#201821');
  oval(0,0,.49,.33,'#261e22');oval(0,-.36,.63,.39,'#171520');
  oval(0,-.35,.54,.31,'#df4421');
  for(let i=0;i<5;i++){
    const x=(i-2)*.19,h=.53+.38*Math.sin(i*3+t*9)+.25*Math.cos(x*5);
    c.fillStyle='#ff7522';c.beginPath();c.moveTo(x-.2,-.26);
    c.quadraticCurveTo(x-.3,-.67,x+.17*Math.sin(i+t*6),-.55-h);
    c.quadraticCurveTo(x+.34,-.58,x+.18,-.26);c.fill();
    oval(x,-.45,.105,.17+h*.22,'#fff291');
    line(x*1.41,-.09,x*.99,.2,.08,'#35222a')
  }
  for(let i=0;i<13;i++){
    const p=(t*.63+i/13)%1;
    c.globalAlpha=.46*(1-p);
    oval(.55*p+.15*Math.sin(t*3+i),-.94-p*3.1,.12+.4*p,.18+.48*p,'#ded4c8')
  }
  // Sich überlappende Rauchzeichen steigen auf und zerfasern.
  for(let k=0;k<2;k++){
    const p=(t/9+k*.5+.32)%1;
    const alpha=Math.min(1,p*6,(1-p)*4),scatter=Math.max(0,p-.68)*5;
    c.save();c.translate(.48+p*1.8+.28*Math.sin(t),-3.1-p*9.5);
    const scale=.54+.76*Math.min(1,p*3);c.scale(scale,scale);
    for(const [a,b] of chairSmoke)for(let i=0;i<=15;i++){
      const q=i/15,f=q*5+a[0]*2+t*1.7;
      const x=a[0]+(b[0]-a[0])*q+(.058+scatter)*Math.sin(f);
      const y=a[1]+(b[1]-a[1])*q+(.055+scatter)*Math.cos(f*1.6);
      const r=.18+.045*Math.sin(f*3)+scatter*.28;
      c.globalAlpha=alpha*.26;oval(x+.05,y+.09,r*1.48,r*1.62,'#312c3b');
      c.globalAlpha=alpha*.66;oval(x,y,r,r*1.14,'#ebe6df')
    }
    c.restore()
  }
  c.restore()
}
function draw(){
 c.setTransform(dpr,0,0,dpr,0,0);let v=(showNames||debugRoads)&&visible(cam.x-W/zoom/2-20,cam.y-H/zoom/2-20,cam.x+W/zoom/2+20,cam.y+H/zoom/2+20);
 drawScene();drawAtmosphere();drawGardenFire();stickers.draw();city.draw();if(debugRoads)roadAndBuildingDebug(v);
 if(showNames)labels(v);for(const p of D.p){let x=sx(p[2]),y=sy(p[3]);if(showNames&&x>0&&x<W&&y>0&&y<H&&Math.hypot(p[2]-pos.x,p[3]-pos.y)<60)marker(c,x,y,p,7,true)}
 if(target){let x=sx(target.x),y=sy(target.y);c.save();c.strokeStyle='#75eed9';c.lineWidth=2;c.setLineDash([6,8]);c.beginPath();c.moveTo(sx(pos.x),sy(pos.y));c.lineTo(x,y);c.stroke();c.setLineDash([]);c.beginPath();c.arc(x,y,16,0,Math.PI*2);c.stroke();c.restore()}
 gamePhone.album.draw();
 drawCar();
 if(!driving)drawCitizen(c,sx(pos.x),sy(pos.y),Math.max(12,zoom*1.52),angle,moving?walk:0,8,'#e49838',false,true);
 if(!driving)needs.smokeArt(sx(pos.x),sy(pos.y),Math.max(12,zoom*1.52),angle);
 drawMission();drawMini();stickers.mini();city.mini();adventure.draw()
}
function drawMini(){let n=192,m=0.25,range=n/m;mc.fillStyle='#2e352f';mc.fillRect(0,0,n,n);let left=(pos.x-range/2-xmin)*as,top=(pos.y-range/2-ymin)*as;mc.drawImage(atlas,left,top,range*as,range*as,0,0,n,n);for(let p of D.p){let x=(p[2]-pos.x)*m+n/2,y=(p[3]-pos.y)*m+n/2;if(x>=0&&x<=n&&y>=0&&y<=n){mc.fillStyle=cat[p[1]][1];mc.fillRect(x-2,y-2,4,4)}}if(car&&!driving){let x=(car.x-pos.x)*m+96,y=(car.y-pos.y)*m+96;if(x>=0&&x<=192&&y>=0&&y<=192){mc.fillStyle='#3d89b6';mc.fillRect(x-3,y-3,6,6)}}
  if(target){
    const dx=(target.x-pos.x)*m,dy=(target.y-pos.y)*m;
    const k=88/Math.max(88,Math.abs(dx),Math.abs(dy));
    mc.save();mc.translate(96,96);mc.rotate(Math.atan2(dy,dx));
    const length=Math.hypot(dx,dy)*k;
    mc.beginPath();mc.moveTo(0,0);mc.lineTo(length,0);
    mc.strokeStyle='#75eed9';mc.lineWidth=2;mc.setLineDash([5,3]);mc.stroke();mc.setLineDash([]);
    mc.translate(length,0);mc.beginPath();
    if(k<1){mc.moveTo(6,0);mc.lineTo(-5,-6);mc.lineTo(-5,6);mc.closePath()}
    else mc.arc(0,0,5,0,Math.PI*2);
    mc.fillStyle='#75eed9';mc.fill();mc.strokeStyle='#142125';mc.stroke();mc.restore()
  }
  mc.beginPath();mc.arc(96,96,4,0,Math.PI*2);mc.fillStyle='#e4d7b6';mc.fill();mc.strokeStyle='#101719';mc.lineWidth=2;mc.stroke()}
function teleport(x,y){if(!city.allowed)return;
  const model=car?.model||'vw',color=car?.color;
  city.restart();setDriving(false);pos=safePoint(x,y);cam={...pos};
  const parking=placesArt.parkingAt(x,y);
  if(parking)car={...parking};
  else if(x===hallSite.entry[0]&&y===hallSite.entry[1])car={...hallSite.parking};
  else spawnCar();
  Object.assign(car,{model,color});
  // A fast-travel destination can coincide with the new parking position.
  if(city.walkBlocked(pos.x,pos.y)){
    outside:for(let r=.4;r<=6;r+=.4)for(let k=0;k<16;k++){
      const x=pos.x+r*Math.cos(k*Math.PI/8),y=pos.y+r*Math.sin(k*Math.PI/8);
      if(!city.walkBlocked(x,y)){pos={x,y};cam={...pos};break outside}
    }
  }
  nearest();updateTarget()}
function frame(t){let dt=Math.min(.05,(t-last)/1000||0);last=t;debugFrames++;if(t-debugStamp>=500){debugFps=Math.round(debugFrames*1000/(t-debugStamp));debugFrames=0;debugStamp=t}moving=false;
 controls.sync();needs.tick(dt);
 if(controls.paused){requestAnimationFrame(frame);return}
 gamePhone.business.tick(dt);
 if(pubRoom.inside){
   if(!adventure.panel)pubRoom.move(dt);
   c.setTransform(dpr,0,0,dpr,0,0);pubRoom.draw();adventure.hint();
   requestAnimationFrame(frame);return
 }
 if(active&&!mapOpen&&!adventure.panel){if(city.detained){keys.clear()}else if(driving){moveCar(dt)}else{let dx=(keys.has('d')||keys.has('arrowright')?1:0)-(keys.has('a')||keys.has('arrowleft')?1:0),dy=(keys.has('s')||keys.has('arrowdown')?1:0)-(keys.has('w')||keys.has('arrowup')?1:0);if(dx||dy){let l=Math.hypot(dx,dy),v=keys.has('shift')?10:4.8;dx=dx/l*v*dt;dy=dy/l*v*dt;angle=Math.atan2(dx,-dy);if(!city.walkBlocked(pos.x+dx,pos.y)){pos.x+=dx;moving=true}if(!city.walkBlocked(pos.x,pos.y+dy)){pos.y+=dy;moving=true}walk+=dt*14}}city.tick(dt);cam.x+=(pos.x-cam.x)*Math.min(1,dt*12);cam.y+=(pos.y-cam.y)*Math.min(1,dt*12);if(t-nearTimer>220){nearest();updateTarget();nearTimer=t}}draw();requestAnimationFrame(frame)}
function changeZoom(f){zoom=Math.max(3,Math.min(19,zoom*f))}
game.addEventListener('wheel',e=>{e.preventDefault();if(adventure.locked)return;changeZoom(e.deltaY<0?1.18:1/1.18)},{passive:false});
game.addEventListener('pointermove',e=>{
  const b=game.getBoundingClientRect();
  pointerOffset={x:e.clientX-b.left-b.width/2,y:e.clientY-b.top-b.height/2};
});
addEventListener('keydown',e=>{
  if(adventure.panel||controls.paused)return;
  const k=e.key.toLowerCase();
  if(k==='escape'&&mapOpen){showMap(false);return}
  if(['INPUT','SELECT'].includes(document.activeElement.tagName))return;
  if(mapOpen){cityMap.key(e,k);return}
  if(['w','a','s','d','arrowup','arrowdown','arrowleft','arrowright',' '].includes(k))e.preventDefault();
  if(!e.repeat&&active&&!mapOpen){
    if(k==='p'&&!e.ctrlKey&&!e.metaKey&&!e.altKey){e.preventDefault();gamePhone.open();return}
    if(k==='i'){adventure.bag();return}
    if(k==='e'){adventure.action();return}
    if(k==='c'){adventure.smoke();return}
    if(pubRoom.inside&&k==='escape'){pubRoom.exit();return}
  }
  if(pubRoom.inside){keys.add(k);return}
  if(!e.repeat&&active){
    if(city.input(k))return;
    if(k==='f'){toggleCar();return}
    if(k==='n'){showNames=!showNames;return}
    if(k==='o'){toggleDebug();return}
    if(k==='m'){showMap(!mapOpen);return}
    if(k==='+'||k==='=')changeZoom(1.2);if(k==='-')changeZoom(1/1.2)
  }
  keys.add(k)
});
addEventListener('keyup',e=>keys.delete(e.key.toLowerCase()));addEventListener('blur',()=>keys.clear());document.addEventListener('visibilitychange',()=>keys.clear());

$('missionBtn').onclick=adventure.action;$('carBtn').onclick=toggleCar;$('namesBtn').onclick=()=>{showNames=!showNames};$('debugBtn').onclick=toggleDebug;
$('kioskStart').onclick=()=>placesArt.visit('kiosk');
$('eicheStart').onclick=()=>placesArt.visit('eiche');
$('toolMenu').onclick=function(){this.setAttribute('aria-expanded',this.getAttribute('aria-expanded')!=='true');this.blur()};
$('hallStart').onclick=$('visitHall').onclick=()=>{
  if(mapOpen||!city.allowed)return;
  active=true;$('start').hidden=true;target=null;$('target').hidden=true;
  zoom=framedZoom(19);teleport(...hallSite.entry);
};
$('pubStart').onclick=$('visitPub').onclick=()=>placesArt.visit('raben');
$('mapBtn').onclick=()=>showMap(true);mini.onclick=()=>showMap(true);$('closeMap').onclick=()=>showMap(false);$('plus').onclick=()=>changeZoom(1.2);$('minus').onclick=()=>changeZoom(1/1.2);$('reset').onclick=()=>{target=null;$('target').hidden=true;teleport(...D.spawn)};$('search').oninput=renderList;$('filter').onchange=renderList;$('travel').onclick=()=>{if(target&&city.allowed){teleport(target.x,target.y);showMap(false)}};
game.addEventListener('click',e=>{if(!active||mapOpen||city.armed||adventure.locked)return;let p=D.p.find(p=>Math.hypot(sx(p[2])-e.clientX,sy(p[3])-e.clientY)<16);if(p)setTarget(p)});
$('import').onclick=()=>$('file').click();$('file').onchange=async()=>{try{let j=JSON.parse(await $('file').files[0].text());if(!Array.isArray(j.elements))throw Error('Keine Overpass-Rohdaten');let [lo,la,xs,ys]=D.origin,count=0;for(let e of j.elements){let t=e.tags||{},n=t.name||t.brand;if(!n)continue;let k=t.shop?'shop':['restaurant','fast_food','cafe','bar','pub','biergarten','ice_cream','food_court'].includes(t.amenity)?'food':t.tourism==='hotel'?'hotel':t.railway==='station'||t.railway==='halt'?'station':t.leisure?'leisure':t.amenity?'public':null;if(!k)continue;let p=e.type==='node'?e:e.center;if(!p&&e.geometry?.length)p={lat:e.geometry.reduce((s,p)=>s+p.lat,0)/e.geometry.length,lon:e.geometry.reduce((s,p)=>s+p.lon,0)/e.geometry.length};if(!p||!Number.isFinite(p.lat)||!Number.isFinite(p.lon))continue;let x=(p.lon-lo)*xs,y=(la-p.lat)*ys;if(x<xmin||x>xmax||y<ymin||y>ymax||D.p.some(a=>a[0].toLowerCase()===n.toLowerCase()&&Math.hypot(a[2]-x,a[3]-y)<80))continue;D.p.push([n,k,x,y,e.id]);count++}$('poiCount').textContent=D.p.length;renderList();alert(count+' zusätzliche Orte importiert (für diese Spielsitzung).')}catch(e){alert('Import fehlgeschlagen: '+e.message)}finally{$('file').value=''}};spawnCar();car.model='vw';pos=safePoint(car.x+Math.cos(car.a)*2.2,car.y+Math.sin(car.a)*2.2);cam={...pos};nearest();controls.init();requestAnimationFrame(frame);
// END SPIEL
