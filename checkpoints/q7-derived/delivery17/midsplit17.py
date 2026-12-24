from pathlib import Path as P
src=P(__file__).with_name('structural17.py').read_text()
exec(src[:src.index('for idx,ds in enumerate')])
parts=[blocks[2][:2],blocks[2][2:4],blocks[2][4:]]
p=n+'_H4_R1'
j='namespace '+p+'\n'+''.join(f'def H{i} : Prop :=\n'+pre+cond(ds)+' →\n'+iso+'\n' for i,ds in enumerate(parts,1))
j+='theorem main : H1 → H2 → H3 → '+n+'''.H4 := by
  intro l m r z inj adj fr
  obtain ⟨d,h,w⟩ := fr
  change d ∈ ('''+str(parts[0])+''' : List Nat) ++ '''+str(parts[1])+''' ++ '''+str(parts[2])+''' at h
  rw [List.mem_append,List.mem_append] at h
  rcases h with (h|h)|h
  · exact l z inj adj ⟨d,h,w⟩
  · exact m z inj adj ⟨d,h,w⟩
  · exact r z inj adj ⟨d,h,w⟩
end '''+p+'\n'
write('Narrow',head(n)+j)
write('Rejoin','import SubTest\n'+j+'#print axioms '+p+'.main\n')
n=p
exec(src[src.index('for idx,ds in enumerate'):].replace('enumerate(blocks,2)','enumerate(parts,1)').replace("f'Axis{idx}'","f'Part{idx}'").replace("f'Profile{idx}'","f'Geo{idx}'"))
