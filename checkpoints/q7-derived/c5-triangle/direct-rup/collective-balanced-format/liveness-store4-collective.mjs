#!/usr/bin/env node
// Deterministic Store4 liveness normalization of an existing exact binary-resolution DAG.
// No solver, search, network, or checker invocation. Input roots must have their own
// Lean validity proofs, and the resulting source still needs the unchanged checker.
import fs from 'node:fs';
import crypto from 'node:crypto';
const [input, output, chunkArg='1024', maskArg=''] = process.argv.slice(2);
if (!input || !output) throw Error('usage: node liveness-store4.mjs DAG.json OUT.json [chunkSize] [nvars]');
const d=JSON.parse(fs.readFileSync(input,'utf8')), chunkSize=Number(chunkArg);
const N=d.nodes.length, R=d.roots, final=N-1, outputs=d.outputs??[d.final];
if(!Array.isArray(outputs)||outputs.length<1||new Set(outputs).size!=outputs.length||outputs.some(i=>!Number.isSafeInteger(i)||i<0||i>=N))throw Error("invalid collective output IDs");
if (!Number.isSafeInteger(R)||R<1||R>=N||final!==N-1||!Number.isSafeInteger(chunkSize)||chunkSize<1) throw Error('invalid DAG bounds');
const maskOf=n=>BigInt(n.mask), bits=x=>x===0n?0:x.toString(2).length;
let maxBit=0;
for(const n of d.nodes){if(maskOf(n)<0n)throw Error('negative clause');maxBit=Math.max(maxBit,bits(maskOf(n)))}
const minVars=Math.ceil(maxBit/2),nvars=maskArg?Number(maskArg):minVars;
if(!Number.isSafeInteger(nvars)||nvars<minVars)throw Error('mask too small for actual input');
if(nvars>4096)throw Error('sparse encoding requires <=4096 variables');
const evenMask=(4n**BigInt(nvars)-1n)/3n;
function resolve(x,y){
 let m=x&(y>>1n)&evenMask;
 if(m){if(m&(m-1n))throw Error('non-unique positive orientation pivot');let p=m^(m&(m-1n));return (x^p)|(y^(p*2n))}
 m=(x>>1n)&y&evenMask;
 if(m){if(m&(m-1n))throw Error('non-unique reverse orientation pivot');let p=m^(m&(m-1n));return (y^p)|(x^(p*2n))}
 throw Error('no complementary pivot');
}
const last=Array(N).fill(-1),need=new Set;const stack=outputs.slice();
while(stack.length){let i=stack.pop();if(need.has(i))continue;need.add(i);if(i>=R){let z=d.nodes[i];stack.push(z.i,z.j)}}
if(need.size!==N)throw Error('prune unreachable nodes and renumber before emission');
for(let i=R;i<N;i++){
 let z=d.nodes[i];
 if(!Number.isSafeInteger(z.i)||!Number.isSafeInteger(z.j)||z.i<0||z.j<0||z.i>=i||z.j>=i||!Number.isSafeInteger(z.k)||z.k<0)throw Error('bad original edge '+i);
 let a=maskOf(d.nodes[z.i]),b=maskOf(d.nodes[z.j]),p=1n<<BigInt(2*z.k);
 if(((a^p)|(b^(2n*p)))!==maskOf(z) || resolve(a,b)!==maskOf(z) || resolve(b,a)!==maskOf(z))throw Error('pivot/result mismatch '+i);
 last[z.i]=Math.max(last[z.i],i);last[z.j]=Math.max(last[z.j],i);
}
for(let i of outputs)last[i]=N;let slots=new Map,free=[],max=R,acc=-1,tok=[],chunks=[],writes=new Map,stores=0,loads=0;
for(let i=0;i<R;i++)slots.set(i,i);
for(let i=R;i<N;i++){
 let z=d.nodes[i],a=z.i,b=z.j;
 if(acc===b)[a,b]=[b,a];
 if(acc!==a){if(!slots.has(a))throw Error('lost left slot');tok.push(slots.get(a)*4+1);loads++}
 if(!slots.has(b))throw Error('lost right slot');tok.push(slots.get(b)*4+2);
 for(let j of new Set([a,b]))if(last[j]===i&&slots.has(j)){let k=slots.get(j);slots.delete(j);free.push(k);writes.delete(k)}
 acc=i;let end=(i-R+1)%chunkSize===0||i===final,next=d.nodes[i+1];
 if(!next||last[i]!==i+1||!(next.i===i||next.j===i)||end){
  let k=free.length?free.pop():max++;slots.set(i,k);tok.push(k*4+3);writes.set(k,i);stores++;
 }
 if(end){
  chunks.push({tok,matches:[...writes].filter(([k,j])=>slots.get(j)===k).map(([k,j])=>[k,d.nodes[j].mask]),finalAcc:i,finalSlot:slots.get(i)});
  tok=[];writes=new Map;acc=-1;
 }
}
if(max>8192)throw Error('15-bit token capacity exceeded; use genuine smaller chunks or another checked representation');
let depth=0;while(4**depth<max)depth++;
let s=Array(4**depth).fill(maskOf(d.nodes[0]));for(let i=0;i<R;i++)s[i]=maskOf(d.nodes[i]);
let verified=0,ops=0;
for(let c of chunks){
 let t=s.slice(),a=s[0];
 for(let x of c.tok){let tag=x&3,k=x>>>2;if(tag===1)a=t[k];else if(tag===2){a=resolve(a,t[k]);ops++}else if(tag===3)t[k]=a}
 for(let [k,m] of c.matches){if(t[k]!==BigInt(m))throw Error('carry mismatch');s[k]=t[k];verified++}
}
const outputSlots=outputs.map(i=>{if(!slots.has(i)||s[slots.get(i)]!==maskOf(d.nodes[i]))throw Error('collective target mismatch '+i);return {id:i,slot:slots.get(i),mask:d.nodes[i].mask}});const target=s[chunks.at(-1).finalSlot];if(target!==maskOf(d.nodes[final]))throw Error('target mismatch');
function sparse(mask){let m=BigInt(mask),r=[],i=0;while(m){if(m&1n)r.push(i);m>>=1n;i++}if(r.length>64||r.includes(0)||r.some(x=>x>8191))throw Error('sparse literal capacity exceeded');return r.reduceRight((v,x)=>v*8192n+BigInt(x),0n).toString()}
function prog(t){
 let a=t.map(BigInt);while(a.length%16)a.push(0n);
 let p=[];for(let i=0;i<a.length;i+=16){let w=[];for(let j=0;j<16;j+=4){let x=0n;for(let k=0;k<4;k++)x|=a[i+j+k]<<BigInt(15*k);w.push(x.toString())}p.push('(.w4 '+w.join(' ')+')')}
 function join(z){if(z.length===1)return z[0];let n=Math.floor(z.length/2);return '(.seq '+join(z.slice(0,n))+' '+join(z.slice(n))+')'}
 return join(p)
}
const blocks=chunks.map((c,i)=>({
  program:prog(c.tok),carry:c.matches.map(([k,m])=>[k,sparse(m)]),
  // Existing ReplayFast definitions + caller's exact s0/Good4 proof required.
  // Use fits4/runProg and splice4 as in accepted 422314, with this depth/nvars.
  source:`def p${i} : ReplayFast.Prog := ${prog(c.tok)}
def a${i} : List (Nat × Nat) := [${c.matches.map(([k,m])=>`(${k},${sparse(m)})`).join(',')}]
def s${i+1} := ReplayFast.carry4 ${depth} s${i} a${i}
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok${i} : ReplayFast.fits4 (ReplayFast.runProg ${depth} (ReplayFast.evenMask ${nvars}) (s${i},ReplayFast.get4 s${i} 0) p${i}).1 a${i} = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step${i} {f : Nat → Bool} (h : ReplayFast.Good4 f s${i}) : ReplayFast.Good4 f s${i+1} := ReplayFast.splice4 h ok${i}
`
}));
const out={status:'static exact replay equivalence only; actual Lean kernel check required',input_sha256:crypto.createHash('sha256').update(fs.readFileSync(input)).digest('hex'),roots:R,ops,stores,loads,max_slots:max,depth,nvars,verified_carries:verified,final_slot:chunks.at(-1).finalSlot,final_mask:target.toString(),outputSlots,blocks};
fs.writeFileSync(output,JSON.stringify(out,null,2)+'\n',{flag:'wx'});
console.log(JSON.stringify({...out,blocks:blocks.length}));
