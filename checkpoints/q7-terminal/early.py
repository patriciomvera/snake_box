import sys
s=sys.stdin.read()
p=s.index('def eM (c : Config)',s.index('def enoughFast'))
a=s.index('if extraBudget c r av && enoughFast c r av then',p)
s=s[:a]+'if jointBudget c edges (s.selected ||| s.free) && extraBudget c r av && enoughFast c r av then'+s[s.index(' (companions',a):]
s=s.replace('    have goodInterior := enoughFast_sound o fit','''    have goodInterior := enoughFast_sound o fit
    have ob := fit o.root (by simp)
    have oalt := induced_alternates o.induced ob.1 (fun v h => (fit v (by simp [h])).1)
    have oalt' : Alternates (!color o.root) ((o.root::o.suffix).map color) := by
      change (color o.root = !(!color o.root)) ∧ _
      exact ⟨by simp,oalt⟩
    have joint := prefix_pool_sound trace prefixBits fit sub len nd alt oalt\' ''').replace("nd alt oalt' \n","nd alt oalt'\n")
s=s.replace('eM,budget,goodInterior','eM,joint,budget,goodInterior')
s=s.replace('  else front\nopen C3Rank12','  else []\nopen C3Rank12')
s=s.replace('      split\n      · exact List.mem_append_left _ h\n      · exact h','''      split
      · exact List.mem_append_left _ h
      · rename_i hj
        simp [eM,hj] at h''')
print(s,end='')
