// Node.js 22+. Read only immutable public sources. Print the selected candidate on stdout.
import { createHash } from 'node:crypto'
import { inflateRawSync } from 'node:zlib'
import assert from 'node:assert/strict'
function specialize(source,refs,part){
let bounds=[0,4992,10048,15104,20131],lo=bounds[part-1],hi=bounds[part],r=refs.slice(lo,hi),range=(a,b)=>Array.from({length:b-a},(_,i)=>a+i),unique=a=>[...new Set(a)].sort((a,b)=>a-b)
let old=unique(r.filter(x=>!(x%2)&&x>=4).map(x=>(x-4)>>7)),cat=unique(r.filter(x=>x%2).map(x=>x>>7)),tar=range(Math.max(0,(lo-2)>>6),Math.ceil((hi-2)/64)),id=range(lo>>6,Math.ceil(hi/64))
let pages={oldNorm:old,tarNorm:tar,catPg:cat,idPg:id},tables={oldPair:old,tarPair:tar,tarRows:tar,catRows:cat}
let s=source.replace(/ ∈ \[([\d, ]+)\]/g,(_,p)=>' ∈ ['+({284:old,315:tar,56:cat})[p.split(',').length].join(', ')+']')
s=s.replace(/  rcases hp with [^\n]+\n(?:  · subst p; [^\n]+\n)+/g,m=>{
let lines=m.trimEnd().split('\n').slice(1),p=({284:old,315:tar,56:cat})[lines.length],ls=lines.filter(l=>p.includes(+l.match(/(?:PairP|Norm|Pg)(\d+)/)[1]));if(ls.length!=p.length)throw Error('selector');return '  rcases hp with '+p.map(()=>'h').join(' | ')+'\n'+ls.join('\n')+'\n'})
s=s.replace(/set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\ntheorem (oldNorm|tarNorm|catPg|idPg)(\d+) [^\n]*\n  rw [^\n]*\n  [^\n]*\n/g,(m,n,i)=>pages[n].includes(+i)?m:'')
let ds=unique([...s.matchAll(/choose_spec dP(\d+)/g)].map(m=>+m[1]));tables.dictPages=ds
let req={tarPairP:tar,tarRowsP:tar,catRowsP:cat,dP:ds,oldPairP:unique([...old,...ds.filter(i=>i<283)])}
function selector(ps,name,def){let i=ps.length>>1;return ps.length==1?'(if p='+ps[0]+' then (Classical.choose '+name+ps[0]+') else '+def+')':'(if p<'+ps[i]+' then '+selector(ps.slice(0,i),name,def)+' else '+selector(ps.slice(i),name,def)+')'}
s=s.replace(/^theorem (oldPairP|tarPairP|tarRowsP|catRowsP|dP)(\d+) .*$/gm,(m,n,i)=>req[n].includes(+i)?m:'').replace(/^theorem (oldPair|tarPair|tarRows|catRows|dictPages) .*$/gm,(m,n)=>m.split('fun p=>')[0]+'fun p=>'+selector(tables[n],n=='dictPages'?'dP':n+'P',n=='dictPages'?'(fun _=>0)':n.endsWith('Pair')?'(0,0)':'0')+') := ⟨_,rfl⟩')
function route(a,b,d){if(a+1==b)return d+'have h := idPg'+a+' ⟨i-'+64*a+',by omega⟩\n'+d+'rw [show '+64*a+'+(i-'+64*a+')=i by omega] at h\n'+d+'exact h\n';let k=(a+b)>>1;return d+'by_cases h : i<'+64*k+'\n'+d+'· '+route(a,k,d+'  ').trimStart()+d+'· '+route(k,b,d+'  ').trimStart()}
s=s.replace(/(theorem idEq .+ := by\n)[\s\S]*?end C6MapV4/,(_,line)=>line+route(id[0],id.at(-1)+1,'  ')+'end C6MapV4').replaceAll('(hi : i<20131)','(hl : '+lo+'≤i) (hi : i<'+hi+')').replace('intro f ho hc i hi','intro f ho hc i hl hi').replace('idEq i hi','idEq i hl hi').replace('tarAt i hi','tarAt i hl hi').replace(/^(import OMAReductions\..+)$/m,'$1_H3_R1').replace('.H3 := by\n  intro f ho hc i hl hi','_H3_R1.H'+part+' := by\n  intro f ho hc i hl hi').replace(/\n{3,}/g,'\n\n')
for(let [n,p] of Object.entries(pages)){let seen=[...s.matchAll(new RegExp('theorem '+n+'(\\d+) ','g'))].map(x=>+x[1]);if(String(seen)!=String(p))throw Error(n+seen.length)}
for(let [,k] of s.matchAll(/Classical\.choose(?:_spec)? (\w+\d+)\b/g))if(k!='C6MapV4'&&!s.includes('theorem '+k+' '))throw Error(k)
return s
}
const base='https://raw.githubusercontent.com/patriciomvera/snake_box/'
const hash=b=>createHash('sha256').update(b).digest('hex')
async function get(path,pin){
  const r=await fetch(base+path)
  assert(r.ok,path)
  const b=Buffer.from(await r.arrayBuffer())
  assert.equal(hash(b),pin)
  return b
}
const manifest={"zipSha256":"c5e86989072d7741686cf5e1506ccff9a32ec140c06ce2b6abbe4ed501289a93","bytes":344608,"parts":[{"path":"parts/p000.b64","textsha":"452413885748d93ecbfa140525f332148b5a11e9d6eba2eb193faa8e8e18e422","decodedsha":"6c03daf6ef11e3b2ff8b9111821b684f15c9135d5cb2aa143444607eba42730e","decodedbytes":225000},{"path":"parts/p001.b64","textsha":"d8d6bd53ed0af087646794b2dc92823c87e0f4a35a7db3246614ad23f100a7cf","decodedsha":"4f10c0af773c0724b5100feedffddf0ba8532b664476bfa26cb1522ed8ffa33f","decodedbytes":119608}],"memberPath":"proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R4.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.lean","memberSha256":"19253cf624042b2e77a4d3680e857b3ab91eb23dd1076940f5d7c37000faace5","memberBytes":1687814}
const pieces=await Promise.all(manifest.parts.map(async p=>{
  const data=await get('a73da87589bfdb59e2a81cb69623f67f75b72eb3/checkpoints/q7-derived/c6-independent-donor-roots/R7-p056-whole-H3-v6c-source-only/'+p.path,p.textsha)
  const part=Buffer.from(data.toString('ascii'),'base64')
  assert.equal(hash(part),p.decodedsha)
  return part
}))
const z=Buffer.concat(pieces)
assert.equal(hash(z),manifest.zipSha256)
assert.equal(z.readUInt16LE(8),8)
const src=inflateRawSync(z.subarray(30+z.readUInt16LE(26)+z.readUInt16LE(28)))
assert.equal(hash(src),manifest.memberSha256)
const parent=await get('c129948cb9a185db59ad3511b3366e55e0356da9/checkpoints/q7-derived/c6-r7-independent-shared-ingress/R7-shared-balanced-p056-063-source-only/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R4.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean','882968a59251bc8aa56d7d42f352195fa72aaa36dc377adaf40d913f28545b00')
const pages=parent.toString().split('theorem c6FinalRef')[1].split('\n')[1].match(/0x[a-f0-9]+/g).map(BigInt)
assert.equal(pages.length,315)
const refs=Array.from({length:20131},(_,i)=>Number((pages[i>>6]>>BigInt((i%64)*16))&65535n))
const part=Number(process.argv[2]||1)
assert([1,2,3,4].includes(part))
const result=specialize(src.toString(),refs,part)
assert(Buffer.byteLength(result)<=1850*1024)
if(part===1)assert.equal(hash(result),'1e28171b213db0113571132aa6eff2fc0988399133b4a116dd7073860bfc5a13')
process.stdout.write(result)
