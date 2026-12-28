function emitResidual(source,graph,sharedMasks,bankPlan,otherSource,ns){
 const {cuts,roots:bankRoots}=bankPlan,cutIndex=new Map(cuts.map((x,i)=>[x.mask,i]));
 let roots=[],rootMap=new Map(),steps=[],stepMap=new Map();
 function post(n){let mask=n.mask.toString(16),isCut=n.safe&&sharedMasks.has(mask);if(isCut||!n.parents){let key=mask;if(!rootMap.has(key)){rootMap.set(key,roots.length);roots.push({mask:n.mask,proof:isCut?"(cIdx hBank ⟨"+cutIndex.get(mask)+", by decide⟩)":n.expr,cut:isCut,cutIndex:isCut?cutIndex.get(mask):null})}return "a"+rootMap.get(key)}if(stepMap.has(n.id))return "d"+stepMap.get(n.id);let x=post(n.parents[0]),y=post(n.parents[1]),i=steps.length;stepMap.set(n.id,i);steps.push({id:"d"+i,x,y,mask:n.mask});return "d"+i}
 let final=post(graph.finalNode);if(final!=="d"+(steps.length-1)||steps.at(-1).mask!==0n)throw Error("final");
 let refs={};for(let r of steps)for(let x of [r.x,r.y])refs[x]=(refs[x]||0)+1;
 let slots=new Map,base=Array(4096).fill(roots[0]),state=Array(4096).fill(roots[0].mask),free=[],next=roots.length;for(let i=0;i<roots.length;i++){slots.set("a"+i,i);base[i]=roots[i];state[i]=roots[i].mask}
 if(roots.length>=4096)throw Error("root slots");let maxSlot=roots.length-1,tokens=[],chunks=[],mask=(4n**217n-1n)/3n,acc=0n,accId=null,omittedLoads=0,omittedStores=0;
 function res(x,y){let m=(x&(y>>1n))&mask;if(m){let p=m^(m&(m-1n));return (x^p)|(y^(p*2n))}m=((x>>1n)&y)&mask;if(m){let p=m^(m&(m-1n));return (y^p)|(x^(p*2n))}return x|y}
 function release(id){if(--refs[id]===0&&slots.has(id)){free.push(slots.get(id));slots.delete(id)}}
 function cutChunk(isFinal){let d=[];if(!isFinal){for(let [id,j] of slots)if(state[j]!==base[j].mask)d.push([j,state[j]]);d.sort((a,b)=>a[0]-b[0])}chunks.push({tokens,delta:d,final:isFinal});tokens=[];if(!isFinal){let t=base.map(x=>x.mask);for(let [j,v] of d)t[j]=v;state=t;accId=null}}
 for(let i=0;i<steps.length;i++){let r=steps[i],a=slots.get(r.x),b=slots.get(r.y);if(b===undefined)throw Error("dead rhs");if(accId!==r.x){if(a===undefined)throw Error("dead lhs");tokens.push((a<<2)|1);acc=state[a]}else omittedLoads++;
 tokens.push((b<<2)|2);acc=res(acc,state[b]);if(acc!==r.mask)throw Error("mask mismatch "+i);release(r.x);release(r.y);accId=r.id;
 if(i<steps.length-1){let accOnly=(i+1)%3000!==0&&refs[r.id]===1&&steps[i+1].x===r.id;if(accOnly)omittedStores++;else{let j;if(free.length){free.sort((a,b)=>b-a);j=free.pop()}else j=next++;if(j>=4096)throw Error("slot cap");maxSlot=Math.max(maxSlot,j);slots.set(r.id,j);state[j]=acc;tokens.push((j<<2)|3)}}
 if(i===steps.length-1)cutChunk(true);else if((i+1)%3000===0)cutChunk(false)}
 function pack(m){let v=0n,j=0n;for(let i=0n;i<435n;i++)if((m>>i)&1n){if(j>=64n)throw Error("over64 literal bits");v|=i<<(13n*j);j++}if(j===1n&&v===0n)throw Error("zero literal");let out=0n,w=v;for(let a=0;a<64&&w;a++,w>>=13n)out|=1n<<(w&8191n);if(out!==m)throw Error("pack");return "0x"+v.toString(16)}
 function makeTree(depth,off,stride){let b=base[off],same=true;for(let i=off;i<4096;i+=stride)if(base[i].mask!==b.mask){same=false;break}if(same)return {value:"(lf "+pack(b.mask)+")",proof:b.proof};if(depth===6)throw Error("leaf");let c=Array.from({length:4},(_,i)=>makeTree(depth+1,off+i*stride,stride*4));return {value:"(node "+c.map(x=>x.value).join(" ")+")",proof:"⟨"+c.map(x=>x.proof).join(",")+"⟩"}}
 let rootTree=makeTree(0,0,1);function program(toks){let w=[];for(let i=0;i<toks.length;i+=4){let n=0n;for(let j=0;j<4;j++)n|=BigInt(toks[i+j]||0)<<(15n*BigInt(j));w.push("0x"+n.toString(16))}let leaves=[];for(let i=0;i<w.length;i+=4)leaves.push("(w "+Array.from({length:4},(_,j)=>w[i+j]||"0x0").join(" ")+")");function bal(a){if(a.length===1)return a[0];let n=Math.floor(a.length/2);return "(q "+bal(a.slice(0,n))+" "+bal(a.slice(n))+")"}return bal(leaves)}
 let defs="set_option maxRecDepth 65536 in\nprivate def sCollective : Store4 := "+rootTree.value+"\n";for(let [i,c] of chunks.entries()){let from=i===0?"sCollective":"bankC"+(i-1);defs+="set_option maxRecDepth 65536 in\nprivate def progC"+i+" : Prog := "+program(c.tokens)+"\n";if(!c.final){defs+="private def deltaC"+i+" : List (Nat × Nat) := ["+c.delta.map(([j,m])=>"("+j+","+pack(m)+")").join(",")+"]\nset_option maxRecDepth 65536 in\nset_option maxHeartbeats 400000000 in\nprivate theorem readyC"+i+" : fits4 (runProg 6 (evenMask 217) ("+from+",get4 "+from+" 0) progC"+i+").1 deltaC"+i+" = true := by rfl\nprivate def bankC"+i+" : Store4 := carry4 6 sCollective deltaC"+i+"\n"}else defs+="set_option maxRecDepth 65536 in\nset_option maxHeartbeats 400000000 in\nprivate theorem readyC"+i+" : (runProg 6 (evenMask 217) ("+from+",get4 "+from+" 0) progC"+i+").2 = 0 := by rfl\n\n"}
 // Re-use original physical witness, root lemma statements and exact unit proofs. Add only missing A root proofs.
 let zlines=s=>new Map([...s.matchAll(/^  have Z(\d+) := (.*)$/gm)].map(m=>[m[1],m[0]])),ulines=s=>new Map([...s.matchAll(/^  have u(\d+) := (.*)$/gm)].map(m=>[m[1],m[0]])),zA=zlines(otherSource),zOwn=zlines(source),uA=ulines(otherSource),needZ=new Set,needU=new Set;
 function need(expr){for(let m of expr.matchAll(/\bZ(\d+)\b/g))needZ.add(m[1]);for(let m of expr.matchAll(/\bu(\d+)\b/g))if(!needU.has(m[1])){needU.add(m[1]);let l=uA.get(m[1]);if(!l)throw Error("missing A unit");need(l.slice(l.indexOf(":=")+2))}}
 for(let r of bankRoots)need(r.expr);let extraZ=[];for(let j of needZ){let l=zA.get(j);if(!l)throw Error("missing Z"+j);if(zOwn.has(j)){if(zOwn.get(j)!==l)throw Error("Z conflict")}else extraZ.push(l)}extraZ.sort((a,b)=>+a.match(/Z(\d+)/)[1]-+b.match(/Z(\d+)/)[1]);
 let ownNeedZ=new Set,ownNeedU=new Set,renameU=new Set,ownU=ulines(source);
 function ownNeed(expr){for(let m of expr.matchAll(/\bZ(\d+)\b/g))ownNeedZ.add(m[1]);for(let m of expr.matchAll(/\bu(\d+)\b/g))if(!ownNeedU.has(m[1])){ownNeedU.add(m[1]);let l=ownU.get(m[1]);if(!l)throw Error("missing own u");ownNeed(l.slice(l.indexOf(":=")+2))}}
 for(let r of roots.filter(x=>!x.cut))ownNeed(r.proof);
 // Reuse exactly identical common u proofs; use renamed cu only for differing definitions.
 for(let [i,l] of uA)if(needU.has(i)){let refs=[...l.slice(l.indexOf(":=")+2).matchAll(/\bu(\d+)\b/g)].map(x=>x[1]);if(ownU.get(i)!==l||refs.some(x=>renameU.has(x)))renameU.add(i);else ownNeed("u"+i)}
 for(let j of needZ)if(zOwn.has(j))ownNeedZ.add(j);
 let bodyStart=source.indexOf("theorem OMA.solution"),goodPos=source.indexOf("  have good :",bodyStart),body=source.slice(bodyStart,goodPos);
 let lastZ=[...body.matchAll(/^  have Z\d+ := .*\n/gm)].at(-1);body=body.slice(0,lastZ.index+lastZ[0].length)+extraZ.join("\n")+(extraZ.length?"\n":"")+body.slice(lastZ.index+lastZ[0].length);
 body=body.replace(/^  have Z(\d+) := .*\n/gm,(line,i)=>ownNeedZ.has(i)||needZ.has(i)?line:"").replace(/^  have u(\d+) := .*\n/gm,(line,i)=>ownNeedU.has(i)?line:"");
 let rename=expr=>expr.replace(/\bu(\d+)\b/g,(m,i)=>renameU.has(i)?"cu"+i:m),cu=[...uA].filter(([i,l])=>needU.has(i)&&renameU.has(i)).map(([i,l])=>rename(l));if(cu.some(l=>/cu115\b/.test(l)))throw Error("branch-dependent common root");body+=cu.join("\n")+(cu.length?"\n":"");
let gs=[];
 for(let i=0;i<bankRoots.length;i+=24){let ps=bankRoots.slice(i,i+24).map(r=>rename(r.expr)),expr=ps.reduceRight((z,v)=>"cCons "+v+" ("+z+")","cNil f");let name="rootGroup"+gs.length;gs.push(name);body+="  have "+name+" := "+expr+"\n"}
 function join(a){if(a.length===1)return a[0];let n=Math.floor(a.length/2);return "(cAppend "+join(a.slice(0,n))+" "+join(a.slice(n))+")"}
 body+="  have hBank := cBank f "+join(gs)+"\n";
 
 body+="  have good : Claims4 f sCollective := "+rootTree.proof+"\n  have baseGood := init4 good\n";
 for(let [i,c] of chunks.entries()){let prev=i===0?"baseGood":"checkedC"+(i-1);if(!c.final)body+="  have checkedC"+i+" : Good4 f bankC"+i+" := spliceBase (depth:=6) (n:=217) (p:=progC"+i+") (a:=deltaC"+i+") baseGood "+prev+" readyC"+i+"\n";else body+="  exact refute (finish_target 6 217 "+prev+" progC"+i+" readyC"+i+")\n"}
 let start=source.indexOf("set_option maxRecDepth 65536 in\nprivate def s2451806"),end=source.indexOf("theorem endpointIff",start);if(start<0||end<0)throw Error("source bounds");let out=source.slice(0,start)+defs+source.slice(end,bodyStart)+body;out=out.replace("theorem OMA.solution", "open "+ns+" in\ntheorem OMA.solution");return {source:out,roots:roots.length,cutRoots:roots.filter(x=>x.cut).length,steps:steps.length,maxSlot,chunks:chunks.map(c=>({tokens:c.tokens.length,delta:c.delta.length})),extraZ:extraZ.length,commonUnits:cu.length,omittedLoads,omittedStores,rootProofsRetained:ownNeedZ.size+extraZ.length}
}

