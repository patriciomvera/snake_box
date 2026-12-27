import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib
namespace LeafLink
set_option maxHeartbeats 4000000 in
theorem budget (adjacent : Nat → Nat → Bool) (odd : Nat → Bool)
    (pool : Nat → Nat → Nat → Bool)
    (ident : ∀ i j u, pool i j u = (adjacent 0 u || adjacent 12 u || adjacent 48 u || u == i || u == j)) (w : List Nat) (x y : Nat)
    (bal : ((List.range 64).filter fun u => !w.contains u).countP (fun u => odd u == true) = 9)
    (a : w.countP (adjacent 0) ≤ 2) (b : w.countP (adjacent 12) ≤ 2)
    (c : w.countP (adjacent 48) ≤ 2) (hx : x ∉ w) (hy : y ∉ w) :
    ((List.range 64).filter odd).countP (pool x y) ≤ 15 := by
  have cover (l : List Nat) :
      l.countP (pool x y) ≤ (l.filter fun u => !w.contains u).length +
      (l.filter w.contains).countP (adjacent 0) + (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) := by
    induction l with
    | nil => simp
    | cons u l ih =>
      have step : (if pool x y u then 1 else 0) ≤ (if w.contains u then
          (if adjacent 0 u then 1 else 0)+(if adjacent 12 u then 1 else 0)+(if adjacent 48 u then 1 else 0) else 1) := by
        split
        · rename_i ok
          split
          · rename_i mem
            have m := List.contains_iff_mem.mp mem
            simp [ident,show u ≠ x by intro e; exact hx (e ▸ m),show u ≠ y by intro e; exact hy (e ▸ m)] at ok
            split <;> split <;> split <;> simp_all
          · omega
        · omega
      cases e : w.contains u <;> simp only [List.filter_cons,List.countP_cons,List.length_cons,e,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true] at * <;> omega
  let l := (List.range 64).filter odd
  have sub (p : Nat → Bool) : (l.filter w.contains).countP p ≤ w.countP p := by
    have nd : l.Nodup := List.nodup_range.sublist List.filter_sublist
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
    intro u hu
    obtain ⟨mem,ok⟩ := List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp (List.mem_filter.mp mem).2,ok⟩
  have bound : (l.filter fun u => !w.contains u).length = 9 := by
    simpa [l,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
  exact Nat.le_trans (cover l) (by have := sub (adjacent 0); have x1 := sub (adjacent 12); have x2 := sub (adjacent 48); omega)

set_option maxHeartbeats 4000000 in
theorem tight (adjacent : Nat → Nat → Bool) (odd : Nat → Bool)
    (pool : Nat → Nat → Nat → Bool)
    (ident : ∀ i j u, pool i j u = (adjacent 0 u || adjacent 12 u || adjacent 48 u || u == i || u == j)) (w : List Nat) (x y : Nat)
    (bal : ((List.range 64).filter fun u => !w.contains u).countP (fun u => odd u == true) = 9)
    (a : w.countP (adjacent 0) ≤ 1) (b : w.countP (adjacent 12) ≤ 2)
    (c : w.countP (adjacent 48) ≤ 2) (hx : x ∉ w) (hy : y ∉ w) :
    ((List.range 64).filter odd).countP (pool x y) ≤ 14 := by
  have cover (l : List Nat) :
      l.countP (pool x y) ≤ (l.filter fun u => !w.contains u).length +
      (l.filter w.contains).countP (adjacent 0) + (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) := by
    induction l with
    | nil => simp
    | cons u l ih =>
      have step : (if pool x y u then 1 else 0) ≤ (if w.contains u then
          (if adjacent 0 u then 1 else 0)+(if adjacent 12 u then 1 else 0)+(if adjacent 48 u then 1 else 0) else 1) := by
        split
        · rename_i ok
          split
          · rename_i mem
            have m := List.contains_iff_mem.mp mem
            simp [ident,show u ≠ x by intro e; exact hx (e ▸ m),show u ≠ y by intro e; exact hy (e ▸ m)] at ok
            split <;> split <;> split <;> simp_all
          · omega
        · omega
      cases e : w.contains u <;> simp only [List.filter_cons,List.countP_cons,List.length_cons,e,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true] at * <;> omega
  let l := (List.range 64).filter odd
  have sub (p : Nat → Bool) : (l.filter w.contains).countP p ≤ w.countP p := by
    have nd : l.Nodup := List.nodup_range.sublist List.filter_sublist
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
    intro u hu
    obtain ⟨mem,ok⟩ := List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp (List.mem_filter.mp mem).2,ok⟩
  have bound : (l.filter fun u => !w.contains u).length = 9 := by
    simpa [l,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
  exact Nat.le_trans (cover l) (by have := sub (adjacent 0); have x1 := sub (adjacent 12); have x2 := sub (adjacent 48); omega)

set_option maxHeartbeats 4000000 in
theorem strictBound (adjacent : Nat → Nat → Bool) (odd : Nat → Bool)
    (pool : Nat → Nat → Nat → Bool)
    (ident : ∀ i j u, pool i j u = (adjacent 0 u || adjacent 12 u || adjacent 48 u || u == i || u == j)) (w : List Nat) (x y : Nat)
    (bal : ((List.range 64).filter fun u => !w.contains u).countP (fun u => odd u == true) = 9)
    (a : w.countP (adjacent 0) ≤ 0) (b : w.countP (adjacent 12) ≤ 2)
    (c : w.countP (adjacent 48) ≤ 2) (hx : x ∉ w) (hy : y ∉ w) :
    ((List.range 64).filter odd).countP (pool x y) ≤ 13 := by
  have cover (l : List Nat) :
      l.countP (pool x y) ≤ (l.filter fun u => !w.contains u).length +
      (l.filter w.contains).countP (adjacent 0) + (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) := by
    induction l with
    | nil => simp
    | cons u l ih =>
      have step : (if pool x y u then 1 else 0) ≤ (if w.contains u then
          (if adjacent 0 u then 1 else 0)+(if adjacent 12 u then 1 else 0)+(if adjacent 48 u then 1 else 0) else 1) := by
        split
        · rename_i ok
          split
          · rename_i mem
            have m := List.contains_iff_mem.mp mem
            simp [ident,show u ≠ x by intro e; exact hx (e ▸ m),show u ≠ y by intro e; exact hy (e ▸ m)] at ok
            split <;> split <;> split <;> simp_all
          · omega
        · omega
      cases e : w.contains u <;> simp only [List.filter_cons,List.countP_cons,List.length_cons,e,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true] at * <;> omega
  let l := (List.range 64).filter odd
  have sub (p : Nat → Bool) : (l.filter w.contains).countP p ≤ w.countP p := by
    have nd : l.Nodup := List.nodup_range.sublist List.filter_sublist
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
    intro u hu
    obtain ⟨mem,ok⟩ := List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp (List.mem_filter.mp mem).2,ok⟩
  have bound : (l.filter fun u => !w.contains u).length = 9 := by
    simpa [l,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
  exact Nat.le_trans (cover l) (by have := sub (adjacent 0); have x1 := sub (adjacent 12); have x2 := sub (adjacent 48); omega)


end LeafLink
open LeafLink
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z w d h
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
  have edge := h.2.1
  have sub : ([0,12,48,7] : List Nat) ⊆ d := h.2.2.2.2.2.2.2.2.2.2.2
  have basePin (x : Nat) (m : x ∈ [0,12,48,7]) (lt : x < 64) : f (x+1) := by
    obtain ⟨i,j,_,a,b,c⟩ := (h.2.2.2.2.2.2.2.2.1 x).mp (sub m)
    simp only [f,if_pos (show x+1 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · exact ⟨i,by omega,by rw [if_pos e];omega⟩
    have e' : (z j).1=(z 0).1 := by
      revert c e
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    exact ⟨j,by omega,by rw [if_pos e'];omega⟩
  have alt (x : Nat) (m : x ∈ [0,12,48,7]) (lt : x < 64) : f (x+65) := by
    obtain ⟨i,j,_,a,b,c⟩ := (h.2.2.2.2.2.2.2.2.1 x).mp (sub m)
    simp only [f,if_pos (show x+65 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · have ne : (z j).1 ≠ (z 0).1 := fun eq => c (e.trans eq.symm)
      exact ⟨j,by omega,by rw [if_neg ne];omega⟩
    exact ⟨i,by omega,by rw [if_neg e];omega⟩
  have upper (x a b c : Nat) (ok : x ≤ 128 ∧ a ≤ 128 ∧ b ≤ 128 ∧ c ≤ 128 ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      (∀ y ∈ [a,b,c], ((x-1)/64≠(y-1)/64 ∧ (x-1)%64=(y-1)%64) ∨ (x-1)/64=(y-1)/64 ∧ [1,2,4,8,16,32].contains (((x-1)%64) ^^^ ((y-1)%64)) = true))
      (hx : f x) (ha : f a) (hb : f b) (hc : f c) : False := by
    obtain ⟨bx,ba,bb,bc,ab,ac,bd,pa,pb,pc,near⟩ := ok
    simp only [f, if_pos bx, if_pos ba, if_pos bb, if_pos bc] at hx ha hb hc
    obtain ⟨i,xi,si⟩ := hx
    have next (y : Nat) (hy : y ∈ [a,b,c]) (j : Fin 52) (yj : (z j).2.val=(y-1)%64)
        (sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=(y-1)/64) :
        i.val+1=j.val ∨ j.val+1=i.val := by
      apply (edge i j).mp
      rcases near y hy with ⟨ne,eq⟩|⟨e,r⟩
      · right; refine ⟨?_,Fin.ext (xi.trans (eq.trans yj.symm))⟩
        intro t; rw [t] at si; exact ne (si.symm.trans sj)
      left
      refine ⟨?_,by rw [xi,yj]; exact r⟩
      have eq := si.trans (e.trans sj.symm)
      revert eq
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    obtain ⟨u,au,su⟩ := ha
    obtain ⟨v,bv,sv⟩ := hb
    obtain ⟨t,ct,st⟩ := hc
    have u1 := next a (by simp) u au su
    have v1 := next b (by simp) v bv sv
    have t1 := next c (by simp) t ct st
    have uv : u ≠ v := by intro e; subst v; omega
    have ut : u ≠ t := by intro e; subst t; omega
    have vt : v ≠ t := by intro e; subst t; omega
    omega
  have absent (x : Nat) (b : x < 64) (a : ¬ f (x+1)) (c : ¬ f (x+65)) : x ∉ w := by
    intro mem
    obtain ⟨i,t⟩ := (h.2.2.2.2.2.2.2.1 x).mp mem
    have eq : (x+65-1)%64=x := by omega
    simp only [f,if_pos (show x+1 ≤ 128 by omega),if_pos (show x+65 ≤ 128 by omega)] at a c
    by_cases r : (z i).1=(z 0).1
    · exact a ⟨i,by omega,by rw [if_pos r];omega⟩
    exact c ⟨i,by omega,by rw [if_neg r];omega⟩
  have deg := h.2.2.2.2.2.2.2.2.2.1
  let adjacent (x y : Nat) := [1,2,4,8,16,32].contains (x ^^^ y)
  let odd (x : Nat) := (List.range 6).countP x.testBit % 2 == 1
  let pool (x y : Nat) (u : Nat) := adjacent 0 u || adjacent 12 u || adjacent 48 u || u == x || u == y
  have pay := budget adjacent odd pool (fun _ _ _ => rfl) w
  have pair (x y : Nat) (ok : x < 64 ∧ y < 64 ∧ ((List.range 64).filter odd).countP (pool x y) = 16)
      (a : ¬f (x+1)) (b : ¬f (y+1)) (c : ¬f (x+65)) (e : ¬f (y+65)) : False := by
    have q := pay x y (h.2.2.2.2.2.2.2.2.2.2.1 true) (deg 0 (sub (by simp))) (deg 12 (sub (by simp)))
      (deg 48 (sub (by simp))) (absent x ok.1 a c) (absent y ok.2.1 b e)
    rw [ok.2.2] at q
    omega

  have clash (x y : Nat) (ok : adjacent 0 x = true ∧
      ((List.range 64).filter odd).countP (fun u => (adjacent 0 u && u != x) || adjacent 12 u || adjacent 48 u || u == y || u == y) = 15)
      (mx : x ∈ w) (my : y ∉ w) : False := by
    let trim := fun v u => adjacent v u && (v != 0 || u != x)
    have cut (l : List Nat) : l.countP (trim 0) + (if x ∈ l then 1 else 0) ≤ l.countP (adjacent 0) := by
      induction l with
      | nil => simp
      | cons u l ih =>
        by_cases e : u = x
        · subst u
          simp [List.countP_cons,trim,ok.1] at *
          omega
        have ne := Ne.symm e
        simp [List.countP_cons,trim,e,ne] at *
        omega
    have bound : w.countP (trim 0) ≤ 1 := by
      have t := cut w
      rw [if_pos mx] at t
      have d0 : w.countP (adjacent 0) ≤ 2 := deg 0 (sub (by simp))
      omega
    have q := tight trim odd (fun a b u => trim 0 u || trim 12 u || trim 48 u || u == a || u == b)
      (fun _ _ _ => rfl) w y y (h.2.2.2.2.2.2.2.2.2.2.1 true) bound
      (by simpa [trim,adjacent] using deg 12 (sub (by simp)))
      (by simpa [trim,adjacent] using deg 48 (sub (by simp))) my my
    have e := ok.2
    simp only [trim,ne_eq,beq_self_eq_true,bne_iff_ne] at q
    simp [trim] at q
    simp at e
    omega
  let track : List Nat := [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31,32,35,37,38,41,42,44,47,49,50,52,55,56,59,61,62]
  let c := fun i j : Nat => j ≤ (track.take i).countP (fun x => !w.contains x)
  have stay (i j : Nat) (b : i < track.length) (t : c i j) : c (i+1) j := by
    unfold c at *
    rw [List.take_succ_eq_append_getElem b, List.countP_append]
    omega
  have twice (x : Nat) (ok : adjacent 0 x = true ∧ x ≠ 32 ∧
      ((List.range 64).filter odd).countP (fun u => (adjacent 0 u && (u != x && u != 32)) || adjacent 12 u || adjacent 48 u || u == 64 || u == 64) = 14)
      (mx : x ∈ w) (my : 32 ∈ w) : False := by
    let trim := fun v u => adjacent v u && (v != 0 || (u != x && u != 32))
    have cut (l : List Nat) : l.countP (trim 0) + (if x ∈ l then 1 else 0) + (if 32 ∈ l then 1 else 0) ≤ l.countP (adjacent 0) := by
      induction l with
      | nil => simp
      | cons u l ih =>
        have ne := ok.2.1
        have nx := ne.symm
        by_cases e : u = x
        · subst u; simp [List.countP_cons,trim,ok.1,ne,nx] at *; omega
        by_cases b : u = 32
        · subst u; simp [List.countP_cons,trim,show adjacent 0 32 = true by decide,ne,nx] at *; omega
        simp [List.countP_cons,trim,e,b,Ne.symm e,Ne.symm b] at *
        omega
    have bound : w.countP (trim 0) ≤ 0 := by
      have t := cut w
      rw [if_pos mx, if_pos my] at t
      have d0 : w.countP (adjacent 0) ≤ 2 := deg 0 (sub (by simp))
      omega
    have no : 64 ∉ w := by
      intro m
      obtain ⟨j,e⟩ := (h.2.2.2.2.2.2.2.1 64).mp m
      omega
    have q := strictBound trim odd (fun a b u => trim 0 u || trim 12 u || trim 48 u || u == a || u == b)
      (fun _ _ _ => rfl) w 64 64 (h.2.2.2.2.2.2.2.2.2.2.1 true) bound
      (by simpa [trim,adjacent] using deg 12 (sub (by simp)))
      (by simpa [trim,adjacent] using deg 48 (sub (by simp))) no no
    have e := ok.2.2
    simp [trim] at q
    simp at e
    omega
  have ends : odd (z 0).2.val ≠ odd (z 51).2.val := by
    have flip : ∀ a b : Fin 64, adjacent a.val b.val = true → odd a.val ≠ odd b.val := by decide +kernel
    let col := fun i => ((z i).1 != odd (z i).2.val)
    have step (i j : Fin 52) (s : i.val+1=j.val) : col j = !(col i) := by
      rcases (edge i j).mpr (.inl s) with ⟨side,ad⟩|⟨side,same⟩
      · have v := flip _ _ ad
        unfold col
        rw [side]
        revert v
        cases (z j).1 <;> cases odd (z i).2.val <;> cases odd (z j).2.val <;> decide
      unfold col
      rw [same]
      revert side
      cases (z i).1 <;> cases (z j).1 <;> cases odd (z j).2.val <;> decide
    have run (n : Nat) (b : n < 52) : col ⟨n,b⟩ = (if n%2=0 then col 0 else !(col 0)) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [step ⟨n,by omega⟩ ⟨n+1,b⟩ rfl, ih]
        split <;> split <;> first | rfl | omega | simp
    have eq : col 51 = !(col 0) := run 51 (by decide)
    intro same
    unfold col at eq
    rw [h.2.2.1,same] at eq
    revert eq
    cases (z 51).1 <;> cases odd (z 51).2.val <;> decide
  have exclude (x y : Nat) (ok : x < 64 ∧ y < 64 ∧ x ≠ y ∧ odd x = odd y)
      (a : f (x+129)) (b : f (y+129)) : False := by
    simp only [f,if_neg (show ¬ x+129 ≤ 128 by omega),if_neg (show ¬ y+129 ≤ 128 by omega),
      if_pos (show x+129 ≤ 192 by omega),if_pos (show y+129 ≤ 192 by omega),Nat.add_sub_cancel] at a b
    obtain ⟨_,_,ne,same⟩ := ok
    rcases a with a|a <;> rcases b with b|b
    · exact ne (a.trans b.symm)
    · exact ends (a ▸ b ▸ same)
    · exact ends (b ▸ a ▸ same.symm)
    · exact ne (a.trans b.symm)
  have p212 : (f 4 → f 12 → f 20 → False) := fun t4 t12 t20 => upper 4 8 12 20 (by decide) t4 (basePin 7 (by simp) (by decide)) t12 t20
  have p344 : (f 6 → f 70 → False) := by
    intro h1 h3
    have h0 : f 8 := basePin 7 (by simp) (by decide)
    have h2 : f 72 := alt 7 (by simp) (by decide)
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=5 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=5 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩ := h3
    have t01 := (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23 := (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02 := (edge i0 i2).mp (by
      right; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e0.trans e2.symm))
    have t13 := (edge i1 i3).mp (by
      right; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e1.trans e3.symm))
    have d1 : i0 ≠ i3 := by intro eq; subst i3; omega
    have d2 : i1 ≠ i2 := by intro eq; subst i2; omega
    omega
  have p365 : (f 7 → f 23 → f 39 → False) := fun t7 t23 t39 => upper 7 8 23 39 (by decide) t7 (basePin 7 (by simp) (by decide)) t23 t39
  have p419 : (f 7 → f 16 → False) := fun t7 t16 => upper 8 7 16 72 (by decide) (basePin 7 (by simp) (by decide)) t7 t16 (alt 7 (by simp) (by decide))
  have p449 : (¬f 4 → ¬f 6 → ¬f 7 → ¬f 16 → ¬f 24 → ¬f 40 → ¬f 136 → False) := by
    intro n4 n6 n7 n16 n24 n40 n136
    have n8 := basePin 7 (by simp) (by decide)
    have r := n8
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n136 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n136 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (7 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (7 ^^^ q.val) = true →
            q.val=3 ∨ q.val=5 ∨ q.val=6 ∨ q.val=15 ∨ q.val=23 ∨ q.val=39 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n6 ⟨j,t,sj⟩).elim
        · exact (n7 ⟨j,t,sj⟩).elim
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p542 : (f 10 → f 12 → f 26 → f 42 → False) := fun t10 t12 t26 t42 => upper 10 12 26 42 (by decide) t10 t12 t26 t42
  have p588 : (f 11 → f 12 → f 27 → f 43 → False) := fun t11 t12 t27 t43 => upper 11 12 27 43 (by decide) t11 t12 t27 t43
  have p589 : (f 11 → f 12 → f 27 → f 75 → False) := fun t11 t12 t27 t75 => upper 11 12 27 75 (by decide) t11 t12 t27 t75
  have p668 : (¬f 4 → ¬f 10 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False) := by
    intro n4 n10 n12 n16 n28 n44 n76 n140
    have r := n12
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n140 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n140 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (10 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (11 ^^^ q.val) = true →
            q.val=3 ∨ q.val=9 ∨ q.val=15 ∨ q.val=27 ∨ q.val=43 ∨ q.val=10 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n10 ⟨j,t,sj⟩).elim
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n76 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p670 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False) := by
    intro n4 n10 n11 n12 n28 n44 n76 n140
    have r := n12
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n140 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n140 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (15 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (11 ^^^ q.val) = true →
            q.val=3 ∨ q.val=9 ∨ q.val=10 ∨ q.val=27 ∨ q.val=43 ∨ q.val=15 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n10 ⟨j,t,sj⟩).elim
        · exact (n11 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n76 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p684 : (f 136 → f 140 → False) := exclude 7 11 (by decide +kernel)
  have p879 : (f 12 → f 16 → f 48 → False) := fun t12 t16 t48 => upper 16 8 12 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t48
  have p985 : (f 18 → f 20 → f 22 → f 26 → False) := fun t18 t20 t22 t26 => upper 18 20 22 26 (by decide) t18 t20 t22 t26
  have p991 : (f 18 → f 20 → f 26 → f 82 → False) := fun t18 t20 t26 t82 => upper 18 20 26 82 (by decide) t18 t20 t26 t82
  have p1035 : (f 19 → f 20 → f 23 → f 27 → False) := fun t19 t20 t23 t27 => upper 19 20 23 27 (by decide) t19 t20 t23 t27
  have p1094 : (f 18 → f 19 → f 20 → f 52 → False) := fun t18 t19 t20 t52 => upper 20 18 19 52 (by decide) t20 t18 t19 t52
  have p1126 : (¬f 4 → ¬f 18 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False) := by
    intro n4 n18 n20 n24 n28 n52 n84 n148
    have r := n20
    change ∃ i, (z i).2.val=19 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n148 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n148 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (18 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (19 ^^^ q.val) = true →
            q.val=3 ∨ q.val=17 ∨ q.val=23 ∨ q.val=27 ∨ q.val=51 ∨ q.val=18 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n18 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n84 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p1127 : (¬f 4 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False) := by
    intro n4 n19 n20 n24 n28 n52 n84 n148
    have r := n20
    change ∃ i, (z i).2.val=19 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n148 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n148 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (17 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (19 ^^^ q.val) = true →
            q.val=3 ∨ q.val=18 ∨ q.val=23 ∨ q.val=27 ∨ q.val=51 ∨ q.val=17 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n19 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n84 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p1144 : (f 140 → f 148 → False) := exclude 11 19 (by decide +kernel)
  have p1304 : (¬f 7 → ¬f 19 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → ¬f 151 → False) := by
    intro n7 n19 n23 n24 n31 n55 n87 n151
    have r := n23
    change ∃ i, (z i).2.val=22 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n151 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n151 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (20 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (22 ^^^ q.val) = true →
            q.val=6 ∨ q.val=18 ∨ q.val=23 ∨ q.val=30 ∨ q.val=54 ∨ q.val=20 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n7 ⟨j,t,sj⟩).elim
        · exact (n19 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n31 ⟨j,t,sj⟩).elim
        · exact (n55 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n87 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p1321 : (f 140 → f 151 → False) := exclude 11 22 (by decide +kernel)
  have p1325 : (f 148 → f 151 → False) := exclude 19 22 (by decide +kernel)
  have p1336 : (f 23 → f 24 → f 32 → False) := fun t23 t24 t32 => upper 24 8 23 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t32
  have p1355 : (f 20 → f 24 → f 56 → False) := fun t20 t24 t56 => upper 24 8 20 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t56
  have p1482 : (¬f 10 → ¬f 18 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False) := by
    intro n10 n18 n26 n28 n30 n58 n90 n154
    have r := n26
    change ∃ i, (z i).2.val=25 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n154 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n154 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (24 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (25 ^^^ q.val) = true →
            q.val=9 ∨ q.val=17 ∨ q.val=27 ∨ q.val=29 ∨ q.val=57 ∨ q.val=24 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n10 ⟨j,t,sj⟩).elim
        · exact (n18 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n30 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n90 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p1485 : (¬f 10 → ¬f 25 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False) := by
    intro n10 n25 n26 n28 n30 n58 n90 n154
    have r := n26
    change ∃ i, (z i).2.val=25 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n154 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n154 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (17 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (25 ^^^ q.val) = true →
            q.val=9 ∨ q.val=24 ∨ q.val=27 ∨ q.val=29 ∨ q.val=57 ∨ q.val=17 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n10 ⟨j,t,sj⟩).elim
        · exact (n25 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n30 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n90 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p1500 : (f 140 → f 154 → False) := exclude 11 25 (by decide +kernel)
  have p1543 : (¬f 11 → ¬f 19 → f 27 → ¬f 28 → ¬f 31 → ¬f 59 → ¬f 91 → ¬f 155 → False) := by
    intro n11 n19 n27 n28 n31 n59 n91 n155
    have r := n27
    change ∃ i, (z i).2.val=26 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n155 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n155 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (24 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (26 ^^^ q.val) = true →
            q.val=10 ∨ q.val=18 ∨ q.val=27 ∨ q.val=30 ∨ q.val=58 ∨ q.val=24 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n11 ⟨j,t,sj⟩).elim
        · exact (n19 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n31 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n91 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p1564 : (f 148 → f 155 → False) := exclude 19 26 (by decide +kernel)
  have p1752 : (f 23 → f 27 → f 31 → f 32 → False) := fun t23 t27 t31 t32 => upper 31 23 27 32 (by decide) t31 t23 t27 t32
  have p1773 : (f 23 → f 27 → f 31 → f 63 → False) := fun t23 t27 t31 t63 => upper 31 23 27 63 (by decide) t31 t23 t27 t63
  have p1780 : (f 23 → f 31 → f 63 → f 95 → False) := fun t23 t31 t63 t95 => upper 31 23 63 95 (by decide) t31 t23 t63 t95
  have p1821 : (f 31 → f 32 → f 64 → f 96 → False) := fun t31 t32 t64 t96 => upper 32 31 64 96 (by decide) t32 t31 t64 t96
  have p1847 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 96 → ¬f 160 → False) := by
    intro n16 n24 n28 n30 n31 n32 n96 n160
    have r := n32
    change ∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n160 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n160 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (63 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (31 ^^^ q.val) = true →
            q.val=15 ∨ q.val=23 ∨ q.val=27 ∨ q.val=29 ∨ q.val=30 ∨ q.val=63 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n30 ⟨j,t,sj⟩).elim
        · exact (n31 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n96 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p1855 : (f 140 → f 160 → False) := exclude 11 31 (by decide +kernel)
  have p1953 : (f 34 → f 36 → f 38 → f 42 → False) := fun t34 t36 t38 t42 => upper 34 36 38 42 (by decide) t34 t36 t38 t42
  have p2110 : (¬f 4 → ¬f 34 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False) := by
    intro n4 n34 n36 n40 n44 n52 n100 n164
    have r := n36
    change ∃ i, (z i).2.val=35 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n164 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n164 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (34 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (35 ^^^ q.val) = true →
            q.val=3 ∨ q.val=33 ∨ q.val=39 ∨ q.val=43 ∨ q.val=51 ∨ q.val=34 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n34 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n100 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p2111 : (¬f 4 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False) := by
    intro n4 n35 n36 n40 n44 n52 n100 n164
    have r := n36
    change ∃ i, (z i).2.val=35 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n164 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n164 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (33 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (35 ^^^ q.val) = true →
            q.val=3 ∨ q.val=34 ∨ q.val=39 ∨ q.val=43 ∨ q.val=51 ∨ q.val=33 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n35 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n100 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p2128 : (f 140 → f 164 → False) := exclude 11 35 (by decide +kernel)
  have p2312 : (¬f 7 → ¬f 35 → f 39 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 103 → ¬f 167 → False) := by
    intro n7 n35 n39 n40 n47 n55 n103 n167
    have r := n39
    change ∃ i, (z i).2.val=38 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n167 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n167 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (36 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (38 ^^^ q.val) = true →
            q.val=6 ∨ q.val=34 ∨ q.val=39 ∨ q.val=46 ∨ q.val=54 ∨ q.val=36 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n7 ⟨j,t,sj⟩).elim
        · exact (n35 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n55 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n103 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p2314 : (¬f 7 → ¬f 35 → ¬f 37 → f 39 → ¬f 40 → ¬f 55 → ¬f 103 → ¬f 167 → False) := by
    intro n7 n35 n37 n39 n40 n55 n103 n167
    have r := n39
    change ∃ i, (z i).2.val=38 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n167 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n167 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (46 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (38 ^^^ q.val) = true →
            q.val=6 ∨ q.val=34 ∨ q.val=36 ∨ q.val=39 ∨ q.val=54 ∨ q.val=46 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n7 ⟨j,t,sj⟩).elim
        · exact (n35 ⟨j,t,sj⟩).elim
        · exact (n37 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n55 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n103 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p2329 : (f 140 → f 167 → False) := exclude 11 38 (by decide +kernel)
  have p2360 : (f 36 → f 38 → f 40 → False) := fun t36 t38 t40 => upper 40 8 36 38 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t38
  have p2365 : (f 38 → f 40 → f 56 → False) := fun t38 t40 t56 => upper 40 8 38 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t38 t56
  have p2619 : (f 12 → f 42 → f 43 → f 44 → False) := fun t12 t42 t43 t44 => upper 44 12 42 43 (by decide) t44 t12 t42 t43
  have p2620 : (f 42 → f 43 → f 44 → f 108 → False) := fun t42 t43 t44 t108 => upper 44 42 43 108 (by decide) t44 t42 t43 t108
  have p2633 : (f 12 → f 42 → f 44 → f 48 → False) := fun t12 t42 t44 t48 => upper 44 12 42 48 (by decide) t44 t12 t42 t48
  have p2636 : (f 12 → f 36 → f 42 → f 44 → False) := fun t12 t36 t42 t44 => upper 44 12 36 42 (by decide) t44 t12 t36 t42
  have p2637 : (f 36 → f 42 → f 44 → f 108 → False) := fun t36 t42 t44 t108 => upper 44 36 42 108 (by decide) t44 t36 t42 t108
  have p2777 : (f 38 → f 42 → f 46 → f 62 → False) := fun t38 t42 t46 t62 => upper 46 38 42 62 (by decide) t46 t38 t42 t62
  have p2781 : (f 42 → f 46 → f 62 → f 110 → False) := fun t42 t46 t62 t110 => upper 46 42 62 110 (by decide) t46 t42 t62 t110
  have p2994 : (¬f 17 → ¬f 33 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → ¬f 177 → False) := by
    intro n17 n33 n50 n51 n53 n57 n177
    have n49 := basePin 48 (by simp) (by decide)
    have r := n49
    change ∃ i, (z i).2.val=48 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n177 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n177 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (48 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (48 ^^^ q.val) = true →
            q.val=16 ∨ q.val=32 ∨ q.val=49 ∨ q.val=50 ∨ q.val=52 ∨ q.val=56 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n17 ⟨j,t,sj⟩).elim
        · exact (n33 ⟨j,t,sj⟩).elim
        · exact (n50 ⟨j,t,sj⟩).elim
        · exact (n51 ⟨j,t,sj⟩).elim
        · exact (n53 ⟨j,t,sj⟩).elim
        · exact (n57 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p3032 : (f 18 → f 50 → f 52 → False) := fun t18 t50 t52 => upper 50 18 49 52 (by decide) t50 t18 (basePin 48 (by simp) (by decide)) t52
  have p3104 : (f 19 → f 51 → f 52 → False) := fun t19 t51 t52 => upper 51 19 49 52 (by decide) t51 t19 (basePin 48 (by simp) (by decide)) t52
  have p3202 : (f 20 → f 36 → f 52 → f 56 → False) := fun t20 t36 t52 t56 => upper 52 20 36 56 (by decide) t52 t20 t36 t56
  have p3203 : (f 36 → f 52 → f 56 → f 116 → False) := fun t36 t52 t56 t116 => upper 52 36 56 116 (by decide) t52 t36 t56 t116
  have p3213 : (¬f 20 → ¬f 50 → ¬f 51 → f 52 → ¬f 56 → ¬f 60 → ¬f 116 → ¬f 180 → False) := by
    intro n20 n50 n51 n52 n56 n60 n116 n180
    have r := n52
    change ∃ i, (z i).2.val=51 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n180 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n180 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (35 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (51 ^^^ q.val) = true →
            q.val=19 ∨ q.val=49 ∨ q.val=50 ∨ q.val=55 ∨ q.val=59 ∨ q.val=35 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n20 ⟨j,t,sj⟩).elim
        · exact (n50 ⟨j,t,sj⟩).elim
        · exact (n51 ⟨j,t,sj⟩).elim
        · exact (n56 ⟨j,t,sj⟩).elim
        · exact (n60 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n116 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p3243 : (f 177 → f 180 → False) := exclude 48 51 (by decide +kernel)
  have p3269 : (f 37 → f 53 → f 61 → False) := fun t37 t53 t61 => upper 53 37 49 61 (by decide) t53 t37 (basePin 48 (by simp) (by decide)) t61
  have p3340 : (f 22 → f 38 → f 54 → f 56 → False) := fun t22 t38 t54 t56 => upper 54 22 38 56 (by decide) t54 t22 t38 t56
  have p3341 : (f 38 → f 54 → f 56 → f 118 → False) := fun t38 t54 t56 t118 => upper 54 38 56 118 (by decide) t54 t38 t56 t118
  have p3342 : (f 22 → f 54 → f 56 → f 118 → False) := fun t22 t54 t56 t118 => upper 54 22 56 118 (by decide) t54 t22 t56 t118
  have p3350 : (f 38 → f 54 → f 62 → f 118 → False) := fun t38 t54 t62 t118 => upper 54 38 62 118 (by decide) t54 t38 t62 t118
  have p3431 : (f 55 → f 56 → f 63 → f 64 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=54 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=55 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=62 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=63 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h3
    obtain ⟨i3,e3,s3⟩ := h3
    have t01 := (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23 := (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02 := (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13 := (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3 := by intro eq; subst i3; omega
    have d2 : i1 ≠ i2 := by intro eq; subst i2; omega
    omega
  have p3499 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 120 → ¬f 184 → False) := by
    intro n24 n40 n52 n54 n55 n56 n120 n184
    have r := n56
    change ∃ i, (z i).2.val=55 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n184 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n184 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (63 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (55 ^^^ q.val) = true →
            q.val=23 ∨ q.val=39 ∨ q.val=51 ∨ q.val=53 ∨ q.val=54 ∨ q.val=63 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        · exact (n54 ⟨j,t,sj⟩).elim
        · exact (n55 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n120 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p3509 : (f 140 → f 184 → False) := exclude 11 55 (by decide +kernel)
  have p3513 : (f 148 → f 184 → False) := exclude 19 55 (by decide +kernel)
  have p3521 : (f 164 → f 184 → False) := exclude 35 55 (by decide +kernel)
  have p3557 : (f 25 → f 57 → f 61 → False) := fun t25 t57 t61 => upper 57 25 49 61 (by decide) t57 t25 (basePin 48 (by simp) (by decide)) t61
  have p3708 : (f 27 → f 43 → f 59 → f 63 → False) := fun t27 t43 t59 t63 => upper 59 27 43 63 (by decide) t59 t27 t43 t63
  have p3936 : (¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False) := by
    intro n30 n46 n54 n58 n62 n64 n126 n190
    have r := n62
    change ∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n190 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n190 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (60 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (61 ^^^ q.val) = true →
            q.val=29 ∨ q.val=45 ∨ q.val=53 ∨ q.val=57 ∨ q.val=63 ∨ q.val=60 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n30 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n54 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n126 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p3937 : (¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → ¬f 61 → f 62 → ¬f 126 → ¬f 190 → False) := by
    intro n30 n46 n54 n58 n61 n62 n126 n190
    have r := n62
    change ∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n190 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n190 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (63 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (61 ^^^ q.val) = true →
            q.val=29 ∨ q.val=45 ∨ q.val=53 ∨ q.val=57 ∨ q.val=60 ∨ q.val=63 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n30 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n54 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        · exact (n61 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n126 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p3949 : (f 140 → f 190 → False) := exclude 11 61 (by decide +kernel)
  have p4135 : (f 66 → f 97 → False) := fun t66 t97 => upper 65 1 66 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t66 t97
  have p4145 : (f 67 → f 97 → False) := fun t67 t97 => upper 65 1 67 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t97
  have p4401 : (f 70 → f 78 → f 86 → False) := fun t70 t78 t86 => upper 70 72 78 86 (by decide) t70 (alt 7 (by simp) (by decide)) t78 t86
  have p4404 : (f 70 → f 86 → f 102 → False) := fun t70 t86 t102 => upper 70 72 86 102 (by decide) t70 (alt 7 (by simp) (by decide)) t86 t102
  have p4496 : (f 68 → f 70 → False) := fun t68 t70 => upper 72 8 68 70 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t70
  have p4502 : (f 70 → f 104 → False) := fun t70 t104 => upper 72 8 70 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t104
  have p4508 : (f 68 → f 104 → False) := fun t68 t104 => upper 72 8 68 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t104
  have p4663 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 76 → ¬f 79 → ¬f 91 → False) := by
    intro n11 n67 n73 n75 n76 n79 n91
    have r := n75
    change ∃ i, (z i).2.val=10 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (42 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (10 ^^^ q.val) = true →
            q.val=2 ∨ q.val=8 ∨ q.val=11 ∨ q.val=14 ∨ q.val=26 ∨ q.val=42 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n67 ⟨j,t,sj⟩).elim
        · exact (n73 ⟨j,t,sj⟩).elim
        · exact (n76 ⟨j,t,sj⟩).elim
        · exact (n79 ⟨j,t,sj⟩).elim
        · exact (n91 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n11 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p4757 : (¬f 69 → ¬f 73 → ¬f 78 → ¬f 79 → ¬f 93 → ¬f 109 → False) := by
    intro n69 n73 n78 n79 n93 n109
    have n77 := alt 12 (by simp) (by decide)
    have r := n77
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (12 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (12 ^^^ q.val) = true →
            q.val=4 ∨ q.val=8 ∨ q.val=13 ∨ q.val=14 ∨ q.val=28 ∨ q.val=44 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n69 ⟨j,t,sj⟩).elim
        · exact (n73 ⟨j,t,sj⟩).elim
        · exact (n78 ⟨j,t,sj⟩).elim
        · exact (n79 ⟨j,t,sj⟩).elim
        · exact (n93 ⟨j,t,sj⟩).elim
        · exact (n109 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p4825 : (f 75 → f 79 → f 95 → False) := fun t75 t79 t95 => upper 79 75 77 95 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t95
  have p4828 : (f 71 → f 79 → f 95 → False) := fun t71 t79 t95 => upper 79 71 77 95 (by decide) t79 t71 (alt 12 (by simp) (by decide)) t95
  have p4831 : (f 79 → f 95 → f 111 → False) := fun t79 t95 t111 => upper 79 77 95 111 (by decide) t79 (alt 12 (by simp) (by decide)) t95 t111
  have p4885 : (f 80 → f 96 → f 112 → False) := fun t80 t96 t112 => upper 80 72 96 112 (by decide) t80 (alt 7 (by simp) (by decide)) t96 t112
  have p4986 : (¬f 18 → ¬f 66 → ¬f 81 → f 82 → ¬f 84 → ¬f 90 → ¬f 114 → False) := by
    intro n18 n66 n81 n82 n84 n90 n114
    have r := n82
    change ∃ i, (z i).2.val=17 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (21 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (17 ^^^ q.val) = true →
            q.val=1 ∨ q.val=16 ∨ q.val=19 ∨ q.val=25 ∨ q.val=49 ∨ q.val=21 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n66 ⟨j,t,sj⟩).elim
        · exact (n81 ⟨j,t,sj⟩).elim
        · exact (n84 ⟨j,t,sj⟩).elim
        · exact (n90 ⟨j,t,sj⟩).elim
        · exact (n114 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n18 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5091 : (f 85 → f 86 → f 87 → f 93 → False) := fun t85 t86 t87 t93 => upper 85 86 87 93 (by decide) t85 t86 t87 t93
  have p5173 : (¬f 22 → ¬f 70 → ¬f 82 → f 86 → ¬f 88 → ¬f 94 → ¬f 118 → False) := by
    intro n22 n70 n82 n86 n88 n94 n118
    have r := n86
    change ∃ i, (z i).2.val=21 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (20 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (21 ^^^ q.val) = true →
            q.val=5 ∨ q.val=17 ∨ q.val=23 ∨ q.val=29 ∨ q.val=53 ∨ q.val=20 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n70 ⟨j,t,sj⟩).elim
        · exact (n82 ⟨j,t,sj⟩).elim
        · exact (n88 ⟨j,t,sj⟩).elim
        · exact (n94 ⟨j,t,sj⟩).elim
        · exact (n118 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n22 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5177 : (¬f 22 → ¬f 82 → ¬f 85 → f 86 → ¬f 88 → ¬f 94 → ¬f 118 → False) := by
    intro n22 n82 n85 n86 n88 n94 n118
    have r := n86
    change ∃ i, (z i).2.val=21 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (5 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (21 ^^^ q.val) = true →
            q.val=17 ∨ q.val=20 ∨ q.val=23 ∨ q.val=29 ∨ q.val=53 ∨ q.val=5 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n82 ⟨j,t,sj⟩).elim
        · exact (n85 ⟨j,t,sj⟩).elim
        · exact (n88 ⟨j,t,sj⟩).elim
        · exact (n94 ⟨j,t,sj⟩).elim
        · exact (n118 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n22 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5259 : (f 88 → f 96 → f 120 → False) := fun t88 t96 t120 => upper 88 72 96 120 (by decide) t88 (alt 7 (by simp) (by decide)) t96 t120
  have p5416 : (f 91 → f 92 → f 96 → f 124 → False) := fun t91 t92 t96 t124 => upper 92 91 96 124 (by decide) t92 t91 t96 t124
  have p5426 : (f 90 → f 92 → f 96 → f 124 → False) := fun t90 t92 t96 t124 => upper 92 90 96 124 (by decide) t92 t90 t96 t124
  have p5435 : (f 84 → f 92 → f 96 → f 124 → False) := fun t84 t92 t96 t124 => upper 92 84 96 124 (by decide) t92 t84 t96 t124
  have p5437 : (f 76 → f 92 → f 96 → f 124 → False) := fun t76 t92 t96 t124 => upper 92 76 96 124 (by decide) t92 t76 t96 t124
  have p5439 : (f 28 → f 92 → f 96 → f 124 → False) := fun t28 t92 t96 t124 => upper 92 28 96 124 (by decide) t92 t28 t96 t124
  have p5500 : (f 93 → f 94 → f 96 → f 126 → False) := fun t93 t94 t96 t126 => upper 94 93 96 126 (by decide) t94 t93 t96 t126
  have p5517 : (f 86 → f 94 → f 96 → f 126 → False) := fun t86 t94 t96 t126 => upper 94 86 96 126 (by decide) t94 t86 t96 t126
  have p5519 : (f 78 → f 94 → f 96 → f 126 → False) := fun t78 t94 t96 t126 => upper 94 78 96 126 (by decide) t94 t78 t96 t126
  have p5541 : (f 87 → f 93 → f 95 → f 96 → False) := fun t87 t93 t95 t96 => upper 95 87 93 96 (by decide) t95 t87 t93 t96
  have p5549 : (f 79 → f 87 → f 95 → f 96 → False) := fun t79 t87 t95 t96 => upper 95 79 87 96 (by decide) t95 t79 t87 t96
  have p5551 : (f 31 → f 87 → f 95 → f 96 → False) := fun t31 t87 t95 t96 => upper 95 31 87 96 (by decide) t95 t31 t87 t96
  have p5620 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False) := by
    intro n32 n80 n88 n94 n95 n96 n128
    have r := n96
    change ∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (27 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (31 ^^^ q.val) = true →
            q.val=15 ∨ q.val=23 ∨ q.val=29 ∨ q.val=30 ∨ q.val=63 ∨ q.val=27 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n80 ⟨j,t,sj⟩).elim
        · exact (n88 ⟨j,t,sj⟩).elim
        · exact (n94 ⟨j,t,sj⟩).elim
        · exact (n95 ⟨j,t,sj⟩).elim
        · exact (n128 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n32 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5637 : (f 97 → f 98 → False) := fun t97 t98 => upper 97 65 98 113 (by decide) t97 (alt 0 (by simp) (by decide)) t98 (alt 48 (by simp) (by decide))
  have p5647 : (f 97 → f 99 → False) := fun t97 t99 => upper 97 65 99 113 (by decide) t97 (alt 0 (by simp) (by decide)) t99 (alt 48 (by simp) (by decide))
  have p5653 : (f 97 → f 101 → False) := fun t97 t101 => upper 97 65 101 113 (by decide) t97 (alt 0 (by simp) (by decide)) t101 (alt 48 (by simp) (by decide))
  have p5656 : (f 97 → f 105 → False) := fun t97 t105 => upper 97 65 105 113 (by decide) t97 (alt 0 (by simp) (by decide)) t105 (alt 48 (by simp) (by decide))
  have p5659 : (f 33 → f 97 → False) := fun t33 t97 => upper 97 33 65 113 (by decide) t97 t33 (alt 0 (by simp) (by decide)) (alt 48 (by simp) (by decide))
  have p5810 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 108 → ¬f 116 → False) := by
    intro n36 n68 n98 n99 n100 n108 n116
    have r := n100
    change ∃ i, (z i).2.val=35 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (39 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (35 ^^^ q.val) = true →
            q.val=3 ∨ q.val=33 ∨ q.val=34 ∨ q.val=43 ∨ q.val=51 ∨ q.val=39 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n68 ⟨j,t,sj⟩).elim
        · exact (n98 ⟨j,t,sj⟩).elim
        · exact (n99 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        · exact (n116 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n36 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5813 : (¬f 36 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False) := by
    intro n36 n98 n99 n100 n104 n108 n116
    have r := n100
    change ∃ i, (z i).2.val=35 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (3 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (35 ^^^ q.val) = true →
            q.val=33 ∨ q.val=34 ∨ q.val=39 ∨ q.val=43 ∨ q.val=51 ∨ q.val=3 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n98 ⟨j,t,sj⟩).elim
        · exact (n99 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        · exact (n116 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n36 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5814 : (¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False) := by
    intro n68 n98 n99 n100 n104 n108 n116
    have r := n100
    change ∃ i, (z i).2.val=35 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (35 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (35 ^^^ q.val) = true →
            q.val=3 ∨ q.val=33 ∨ q.val=34 ∨ q.val=39 ∨ q.val=43 ∨ q.val=51 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n68 ⟨j,t,sj⟩).elim
        · exact (n98 ⟨j,t,sj⟩).elim
        · exact (n99 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        · exact (n116 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5901 : (¬f 38 → ¬f 70 → ¬f 98 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False) := by
    intro n38 n70 n98 n102 n104 n110 n118
    have r := n102
    change ∃ i, (z i).2.val=37 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (36 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (37 ^^^ q.val) = true →
            q.val=5 ∨ q.val=33 ∨ q.val=39 ∨ q.val=45 ∨ q.val=53 ∨ q.val=36 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n70 ⟨j,t,sj⟩).elim
        · exact (n98 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
        · exact (n110 ⟨j,t,sj⟩).elim
        · exact (n118 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n38 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5902 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 110 → ¬f 118 → False) := by
    intro n38 n70 n98 n101 n102 n110 n118
    have r := n102
    change ∃ i, (z i).2.val=37 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (39 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (37 ^^^ q.val) = true →
            q.val=5 ∨ q.val=33 ∨ q.val=36 ∨ q.val=45 ∨ q.val=53 ∨ q.val=39 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n70 ⟨j,t,sj⟩).elim
        · exact (n98 ⟨j,t,sj⟩).elim
        · exact (n101 ⟨j,t,sj⟩).elim
        · exact (n110 ⟨j,t,sj⟩).elim
        · exact (n118 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n38 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5905 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → False) := by
    intro n38 n70 n98 n101 n102 n104 n110
    have r := n102
    change ∃ i, (z i).2.val=37 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (53 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (37 ^^^ q.val) = true →
            q.val=5 ∨ q.val=33 ∨ q.val=36 ∨ q.val=39 ∨ q.val=45 ∨ q.val=53 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n70 ⟨j,t,sj⟩).elim
        · exact (n98 ⟨j,t,sj⟩).elim
        · exact (n101 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
        · exact (n110 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n38 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5906 : (¬f 38 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False) := by
    intro n38 n98 n101 n102 n104 n110 n118
    have r := n102
    change ∃ i, (z i).2.val=37 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (5 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (37 ^^^ q.val) = true →
            q.val=33 ∨ q.val=36 ∨ q.val=39 ∨ q.val=45 ∨ q.val=53 ∨ q.val=5 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n98 ⟨j,t,sj⟩).elim
        · exact (n101 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
        · exact (n110 ⟨j,t,sj⟩).elim
        · exact (n118 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n38 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5950 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → False) := by
    intro n39 n71 n99 n101 n103 n104 n111
    have r := n103
    change ∃ i, (z i).2.val=38 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (54 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (38 ^^^ q.val) = true →
            q.val=6 ∨ q.val=34 ∨ q.val=36 ∨ q.val=39 ∨ q.val=46 ∨ q.val=54 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n71 ⟨j,t,sj⟩).elim
        · exact (n99 ⟨j,t,sj⟩).elim
        · exact (n101 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
        · exact (n111 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n39 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5976 : (f 102 → f 104 → f 112 → False) := fun t102 t104 t112 => upper 104 72 102 112 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t112
  have p5982 : (f 100 → f 104 → f 112 → False) := fun t100 t104 t112 => upper 104 72 100 112 (by decide) t104 (alt 7 (by simp) (by decide)) t100 t112
  have p5987 : (f 104 → f 112 → f 120 → False) := fun t104 t112 t120 => upper 104 72 112 120 (by decide) t104 (alt 7 (by simp) (by decide)) t112 t120
  have p6087 : (¬f 42 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → ¬f 122 → False) := by
    intro n42 n98 n105 n106 n108 n110 n122
    have r := n106
    change ∃ i, (z i).2.val=41 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (9 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (41 ^^^ q.val) = true →
            q.val=33 ∨ q.val=40 ∨ q.val=43 ∨ q.val=45 ∨ q.val=57 ∨ q.val=9 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n98 ⟨j,t,sj⟩).elim
        · exact (n105 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        · exact (n110 ⟨j,t,sj⟩).elim
        · exact (n122 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n42 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6090 : (f 106 → f 108 → f 122 → f 124 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=41 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=43 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=57 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩ := h3
    have t01 := (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23 := (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02 := (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13 := (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3 := by intro eq; subst i3; omega
    have d2 : i1 ≠ i2 := by intro eq; subst i2; omega
    omega
  have p6127 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 111 → ¬f 123 → False) := by
    intro n43 n75 n99 n105 n107 n111 n123
    have r := n107
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (43 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (42 ^^^ q.val) = true →
            q.val=10 ∨ q.val=34 ∨ q.val=40 ∨ q.val=46 ∨ q.val=58 ∨ q.val=43 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n75 ⟨j,t,sj⟩).elim
        · exact (n99 ⟨j,t,sj⟩).elim
        · exact (n105 ⟨j,t,sj⟩).elim
        · exact (n111 ⟨j,t,sj⟩).elim
        · exact (n123 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n43 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6129 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 123 → False) := by
    intro n43 n75 n99 n105 n107 n108 n123
    have r := n107
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (46 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (42 ^^^ q.val) = true →
            q.val=10 ∨ q.val=34 ∨ q.val=40 ∨ q.val=43 ∨ q.val=58 ∨ q.val=46 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n75 ⟨j,t,sj⟩).elim
        · exact (n99 ⟨j,t,sj⟩).elim
        · exact (n105 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        · exact (n123 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n43 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6134 : (f 107 → f 108 → f 111 → f 112 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=43 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=46 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩ := h3
    have t01 := (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23 := (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02 := (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13 := (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3 := by intro eq; subst i3; omega
    have d2 : i1 ≠ i2 := by intro eq; subst i2; omega
    omega
  have p6143 : (f 107 → f 108 → f 112 → f 124 → False) := fun t107 t108 t112 t124 => upper 108 107 112 124 (by decide) t108 t107 t112 t124
  have p6150 : (f 44 → f 107 → f 108 → f 124 → False) := fun t44 t107 t108 t124 => upper 108 44 107 124 (by decide) t108 t44 t107 t124
  have p6153 : (f 106 → f 108 → f 112 → f 124 → False) := fun t106 t108 t112 t124 => upper 108 106 112 124 (by decide) t108 t106 t112 t124
  have p6162 : (f 100 → f 108 → f 112 → f 124 → False) := fun t100 t108 t112 t124 => upper 108 100 112 124 (by decide) t108 t100 t112 t124
  have p6169 : (f 44 → f 100 → f 108 → f 124 → False) := fun t44 t100 t108 t124 => upper 108 44 100 124 (by decide) t108 t44 t100 t124
  have p6227 : (f 109 → f 110 → f 112 → f 126 → False) := fun t109 t110 t112 t126 => upper 110 109 112 126 (by decide) t110 t109 t112 t126
  have p6241 : (f 106 → f 110 → f 112 → f 126 → False) := fun t106 t110 t112 t126 => upper 110 106 112 126 (by decide) t110 t106 t112 t126
  have p6244 : (f 102 → f 110 → f 112 → f 126 → False) := fun t102 t110 t112 t126 => upper 110 102 112 126 (by decide) t110 t102 t112 t126
  have p6247 : (f 78 → f 110 → f 112 → f 126 → False) := fun t78 t110 t112 t126 => upper 110 78 112 126 (by decide) t110 t78 t112 t126
  have p6268 : (f 107 → f 109 → f 111 → f 112 → False) := fun t107 t109 t111 t112 => upper 111 107 109 112 (by decide) t111 t107 t109 t112
  have p6275 : (f 79 → f 107 → f 111 → f 112 → False) := fun t79 t107 t111 t112 => upper 111 79 107 112 (by decide) t111 t79 t107 t112
  have p6281 : (f 47 → f 111 → f 112 → f 127 → False) := fun t47 t111 t112 t127 => upper 111 47 112 127 (by decide) t111 t47 t112 t127
  have p6346 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → f 112 → ¬f 128 → False) := by
    intro n48 n80 n104 n108 n110 n112 n128
    have r := n112
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (46 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (47 ^^^ q.val) = true →
            q.val=15 ∨ q.val=39 ∨ q.val=43 ∨ q.val=45 ∨ q.val=63 ∨ q.val=46 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n80 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        · exact (n110 ⟨j,t,sj⟩).elim
        · exact (n128 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n48 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6347 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 111 → f 112 → ¬f 128 → False) := by
    intro n48 n80 n104 n108 n111 n112 n128
    have r := n112
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (45 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (47 ^^^ q.val) = true →
            q.val=15 ∨ q.val=39 ∨ q.val=43 ∨ q.val=46 ∨ q.val=63 ∨ q.val=45 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n80 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        · exact (n111 ⟨j,t,sj⟩).elim
        · exact (n128 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n48 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6349 : (¬f 48 → ¬f 80 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False) := by
    intro n48 n80 n108 n110 n111 n112 n128
    have r := n112
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (39 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (47 ^^^ q.val) = true →
            q.val=15 ∨ q.val=43 ∨ q.val=45 ∨ q.val=46 ∨ q.val=63 ∨ q.val=39 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n80 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        · exact (n110 ⟨j,t,sj⟩).elim
        · exact (n111 ⟨j,t,sj⟩).elim
        · exact (n128 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n48 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6351 : (¬f 48 → ¬f 104 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False) := by
    intro n48 n104 n108 n110 n111 n112 n128
    have r := n112
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (15 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (47 ^^^ q.val) = true →
            q.val=39 ∨ q.val=43 ∨ q.val=45 ∨ q.val=46 ∨ q.val=63 ∨ q.val=15 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n104 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        · exact (n110 ⟨j,t,sj⟩).elim
        · exact (n111 ⟨j,t,sj⟩).elim
        · exact (n128 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n48 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6366 : (f 97 → f 114 → False) := fun t97 t114 => upper 113 49 97 114 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t114
  have p6516 : (f 100 → f 116 → f 120 → f 124 → False) := fun t100 t116 t120 t124 => upper 116 100 120 124 (by decide) t116 t100 t120 t124
  have p6523 : (f 52 → f 100 → f 116 → f 124 → False) := fun t52 t100 t116 t124 => upper 116 52 100 124 (by decide) t116 t52 t100 t124
  have p6529 : (¬f 52 → ¬f 84 → ¬f 100 → ¬f 114 → ¬f 115 → f 116 → ¬f 120 → False) := by
    intro n52 n84 n100 n114 n115 n116 n120
    have r := n116
    change ∃ i, (z i).2.val=51 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (59 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (51 ^^^ q.val) = true →
            q.val=19 ∨ q.val=35 ∨ q.val=49 ∨ q.val=50 ∨ q.val=55 ∨ q.val=59 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n84 ⟨j,t,sj⟩).elim
        · exact (n100 ⟨j,t,sj⟩).elim
        · exact (n114 ⟨j,t,sj⟩).elim
        · exact (n115 ⟨j,t,sj⟩).elim
        · exact (n120 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n52 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6598 : (f 102 → f 118 → f 120 → f 126 → False) := fun t102 t118 t120 t126 => upper 118 102 120 126 (by decide) t118 t102 t120 t126
  have p6599 : (f 86 → f 118 → f 120 → f 126 → False) := fun t86 t118 t120 t126 => upper 118 86 120 126 (by decide) t118 t86 t120 t126
  have p6602 : (f 54 → f 102 → f 118 → f 120 → False) := fun t54 t102 t118 t120 => upper 118 54 102 120 (by decide) t118 t54 t102 t120
  have p6610 : (f 86 → f 102 → f 118 → f 126 → False) := fun t86 t102 t118 t126 => upper 118 86 102 126 (by decide) t118 t86 t102 t126
  have p6611 : (f 54 → f 102 → f 118 → f 126 → False) := fun t54 t102 t118 t126 => upper 118 54 102 126 (by decide) t118 t54 t102 t126
  have p6612 : (f 54 → f 86 → f 118 → f 126 → False) := fun t54 t86 t118 t126 => upper 118 54 86 126 (by decide) t118 t54 t86 t126
  have p6631 : (f 103 → f 119 → f 120 → f 127 → False) := fun t103 t119 t120 t127 => upper 119 103 120 127 (by decide) t119 t103 t120 t127
  have p6633 : (f 55 → f 119 → f 120 → f 127 → False) := fun t55 t119 t120 t127 => upper 119 55 120 127 (by decide) t119 t55 t120 t127
  have p6700 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 118 → f 120 → ¬f 128 → False) := by
    intro n56 n88 n104 n116 n118 n120 n128
    have r := n120
    change ∃ i, (z i).2.val=55 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (54 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (55 ^^^ q.val) = true →
            q.val=23 ∨ q.val=39 ∨ q.val=51 ∨ q.val=53 ∨ q.val=63 ∨ q.val=54 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n88 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
        · exact (n116 ⟨j,t,sj⟩).elim
        · exact (n118 ⟨j,t,sj⟩).elim
        · exact (n128 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n56 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6768 : (f 106 → f 122 → f 124 → f 126 → False) := fun t106 t122 t124 t126 => upper 122 106 124 126 (by decide) t122 t106 t124 t126
  have p6788 : (¬f 58 → ¬f 90 → ¬f 106 → ¬f 114 → ¬f 121 → f 122 → ¬f 126 → False) := by
    intro n58 n90 n106 n114 n121 n122 n126
    have r := n122
    change ∃ i, (z i).2.val=57 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (59 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (57 ^^^ q.val) = true →
            q.val=25 ∨ q.val=41 ∨ q.val=49 ∨ q.val=56 ∨ q.val=61 ∨ q.val=59 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n90 ⟨j,t,sj⟩).elim
        · exact (n106 ⟨j,t,sj⟩).elim
        · exact (n114 ⟨j,t,sj⟩).elim
        · exact (n121 ⟨j,t,sj⟩).elim
        · exact (n126 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n58 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6802 : (f 91 → f 123 → f 124 → f 127 → False) := fun t91 t123 t124 t127 => upper 123 91 124 127 (by decide) t123 t91 t124 t127
  have p6848 : (f 92 → f 116 → f 123 → f 124 → False) := fun t92 t116 t123 t124 => upper 124 92 116 123 (by decide) t124 t92 t116 t123
  have p6869 : (f 92 → f 108 → f 116 → f 124 → False) := fun t92 t108 t116 t124 => upper 124 92 108 116 (by decide) t124 t92 t108 t116
  have p6874 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 123 → f 124 → ¬f 128 → False) := by
    intro n60 n92 n108 n116 n123 n124 n128
    have r := n124
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (57 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (59 ^^^ q.val) = true →
            q.val=27 ∨ q.val=43 ∨ q.val=51 ∨ q.val=58 ∨ q.val=63 ∨ q.val=57 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n92 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        · exact (n116 ⟨j,t,sj⟩).elim
        · exact (n123 ⟨j,t,sj⟩).elim
        · exact (n128 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n60 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6877 : (¬f 60 → ¬f 92 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False) := by
    intro n60 n92 n116 n122 n123 n124 n128
    have r := n124
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (43 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (59 ^^^ q.val) = true →
            q.val=27 ∨ q.val=51 ∨ q.val=57 ∨ q.val=58 ∨ q.val=63 ∨ q.val=43 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n92 ⟨j,t,sj⟩).elim
        · exact (n116 ⟨j,t,sj⟩).elim
        · exact (n122 ⟨j,t,sj⟩).elim
        · exact (n123 ⟨j,t,sj⟩).elim
        · exact (n128 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n60 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p7022 : (f 120 → f 124 → f 126 → f 128 → False) := fun t120 t124 t126 t128 => upper 128 120 124 126 (by decide) t128 t120 t124 t126
  have p17076 : (f 69 → f 97 → False) := by
    intro hit hit2
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩ := hit
    obtain ⟨m,em,_⟩ := hit2
    exact twice 4 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17141 : (f 73 → f 97 → False) := by
    intro hit hit2
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩ := hit
    obtain ⟨m,em,_⟩ := hit2
    exact twice 8 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17171 : (¬f 12 → ¬f 76 → f 97 → False) := by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 11 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 11 (by decide) lo hi)
  have p17195 : (f 17 → f 97 → False) := by
    intro hit hit2
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩ := hit
    obtain ⟨m,em,_⟩ := hit2
    exact twice 16 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17197 : (f 81 → f 97 → False) := by
    intro hit hit2
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩ := hit
    obtain ⟨m,em,_⟩ := hit2
    exact twice 16 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17224 : (¬f 20 → ¬f 84 → f 97 → False) := by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 19 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 19 (by decide) lo hi)
  have p17240 : (¬f 22 → ¬f 86 → f 97 → False) := by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 21 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 21 (by decide) lo hi)
  have p17242 : (¬f 22 → ¬f 38 → ¬f 86 → ¬f 102 → False) := pair 21 37 (by decide +kernel)
  have p17255 : (¬f 23 → ¬f 87 → f 97 → False) := by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 22 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 22 (by decide) lo hi)
  have p17269 : (¬f 26 → ¬f 90 → f 97 → False) := by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have p17282 : (¬f 27 → ¬f 91 → f 97 → False) := by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 26 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 26 (by decide) lo hi)
  have p17294 : (¬f 32 → ¬f 96 → f 97 → False) := by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 31 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 31 (by decide) lo hi)
  have p17306 : (¬f 36 → f 97 → ¬f 100 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 35 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 35 (by decide) lo hi)
  have p17308 : (¬f 38 → f 97 → ¬f 102 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 37 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 37 (by decide) lo hi)
  have p17310 : (¬f 39 → f 97 → ¬f 103 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 38 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 38 (by decide) lo hi)
  have p17312 : (¬f 42 → f 97 → ¬f 106 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have p17314 : (¬f 43 → f 97 → ¬f 107 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 42 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 42 (by decide) lo hi)
  have p17328 : (¬f 36 → ¬f 43 → ¬f 100 → ¬f 107 → False) := pair 35 42 (by decide +kernel)
  have p602659 : (¬f 4 → ¬f 10 → f 12 → ¬f 16 → f 26 → ¬f 28 → ¬f 30 → f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → ¬f 44 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 76 → ¬f 87 → ¬f 88 → ¬f 90 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 114 → ¬f 116 → f 119 → f 120 → ¬f 121 → f 124 → ¬f 126 → f 127 → ¬f 128 → f 140 → False) := by
    intro h4 h10 h12 h16 h26 h28 h30 h32 h35 h36 h39 h40 h44 h48 h56 h58 h60 h62 h76 h87 h88 h90 h92 h97 h104 h112 h114 h116 h119 h120 h121 h124 h126 h127 h128 h140
    have h136 : ¬f 136 := fun tmp => p684 tmp h140
    have h151 : ¬f 151 := fun tmp => p1321 h140 tmp
    have h154 : ¬f 154 := fun tmp => p1500 h140 tmp
    have h160 : ¬f 160 := fun tmp => p1855 h140 tmp
    have h164 : ¬f 164 := fun tmp => p2128 h140 tmp
    have h167 : ¬f 167 := fun tmp => p2329 h140 tmp
    have h190 : ¬f 190 := fun tmp => p3949 h140 tmp
    have h98 : ¬f 98 := fun tmp => p5637 h97 tmp
    have h101 : ¬f 101 := fun tmp => p5653 h97 tmp
    have h33 : ¬f 33 := fun tmp => p5659 tmp h97
    have h103 : ¬f 103 := fun tmp => p6631 tmp h119 h120 h127
    have h55 : ¬f 55 := fun tmp => p6633 tmp h119 h120 h127
    have h118 : f 118 := Classical.byContradiction (fun tmp => p6700 h56 h88 h104 h116 tmp h120 h128)
    have h17 : ¬f 17 := fun tmp => p17195 tmp h97
    have h23 : f 23 := Classical.byContradiction (fun tmp => p17255 tmp h87 h97)
    have h7 : ¬f 7 := fun tmp => p365 tmp h23 h39
    have h24 : ¬f 24 := fun tmp => p1336 h23 tmp h32
    have h18 : f 18 := Classical.byContradiction (fun tmp => p1482 h10 tmp h26 h28 h30 h58 h90 h154)
    have h25 : f 25 := Classical.byContradiction (fun tmp => p1485 h10 tmp h26 h28 h30 h58 h90 h154)
    have h47 : f 47 := Classical.byContradiction (fun tmp => p2312 h7 h35 h39 h40 tmp h55 h103 h167)
    have h37 : f 37 := Classical.byContradiction (fun tmp => p2314 h7 h35 tmp h39 h40 h55 h103 h167)
    have h111 : ¬f 111 := fun tmp => p6281 h47 tmp h112 h127
    have h6 : f 6 := Classical.byContradiction (fun tmp => p449 h4 tmp h7 h16 h24 h40 h136)
    have h70 : ¬f 70 := fun tmp => p344 h6 tmp
    have q1094 : f 19 → f 20 → f 52 → False := fun u19 u20 u52 => p1094 h18 u19 u20 u52
    have q1304 : ¬f 19 → ¬f 31 → False := fun u19 u31 => p1304 h7 u19 h23 h24 u31 h55 h87 h151
    have q1752 : f 27 → f 31 → False := fun u27 u31 => p1752 h23 u27 u31 h32
    have q1821 : f 31 → f 64 → f 96 → False := fun u31 u64 u96 => p1821 u31 h32 u64 u96
    have q1847 : ¬f 31 → ¬f 96 → False := fun u31 u96 => p1847 h16 h24 h28 h30 u31 h32 u96 h160
    have q2111 : ¬f 52 → ¬f 100 → False := fun u52 u100 => p2111 h4 h35 h36 h40 h44 u52 u100 h164
    have q2777 : f 38 → f 42 → f 46 → False := fun u38 u42 u46 => p2777 u38 u42 u46 h62
    have q2781 : f 42 → f 46 → f 110 → False := fun u42 u46 u110 => p2781 u42 u46 h62 u110
    have q2994 : ¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → ¬f 177 → False := fun u50 u51 u53 u57 u177 => p2994 h17 h33 u50 u51 u53 u57 u177
    have q3032 : f 50 → f 52 → False := fun u50 u52 => p3032 h18 u50 u52
    have q3104 : f 19 → f 51 → f 52 → False := fun u19 u51 u52 => p3104 u19 u51 u52
    have q3213 : ¬f 20 → ¬f 50 → ¬f 51 → f 52 → ¬f 180 → False := fun u20 u50 u51 u52 u180 => p3213 u20 u50 u51 u52 h56 h60 h116 u180
    have q3243 : f 177 → f 180 → False := fun u177 u180 => p3243 u177 u180
    have q3269 : f 53 → f 61 → False := fun u53 u61 => p3269 h37 u53 u61
    have q3350 : f 38 → f 54 → False := fun u38 u54 => p3350 u38 u54 h62 h118
    have q3557 : f 57 → f 61 → False := fun u57 u61 => p3557 h25 u57 u61
    have q3936 : ¬f 46 → ¬f 54 → ¬f 64 → False := fun u46 u54 u64 => p3936 h30 u46 u54 h58 h62 u64 h126 h190
    have q3937 : ¬f 46 → ¬f 54 → ¬f 61 → False := fun u46 u54 u61 => p3937 h30 u46 u54 h58 u61 h62 h126 h190
    have q4885 : f 80 → f 96 → False := fun u80 u96 => p4885 u80 u96 h112
    have q5905 : ¬f 38 → f 102 → ¬f 110 → False := fun u38 u102 u110 => p5905 u38 h70 h98 h101 u102 h104 u110
    have q6090 : f 106 → f 108 → f 122 → False := fun u106 u108 u122 => p6090 u106 u108 u122 h124
    have q6153 : f 106 → f 108 → False := fun u106 u108 => p6153 u106 u108 h112 h124
    have q6162 : f 100 → f 108 → False := fun u100 u108 => p6162 u100 u108 h112 h124
    have q6347 : ¬f 80 → ¬f 108 → False := fun u80 u108 => p6347 h48 u80 h104 u108 h111 h112 h128
    have q6602 : f 54 → f 102 → False := fun u54 u102 => p6602 u54 u102 h118 h120
    have q6788 : ¬f 106 → f 122 → False := fun u106 u122 => p6788 h58 h90 u106 h114 h121 u122 h126
    have q6802 : f 91 → f 123 → False := fun u91 u123 => p6802 u91 u123 h124 h127
    have q6874 : ¬f 108 → ¬f 123 → False := fun u108 u123 => p6874 h60 h92 u108 h116 u123 h124 h128
    have q6877 : ¬f 122 → ¬f 123 → False := fun u122 u123 => p6877 h60 h92 h116 u122 u123 h124 h128
    have q17282 : ¬f 27 → ¬f 91 → False := fun u27 u91 => p17282 u27 u91 h97
    have q17308 : ¬f 38 → ¬f 102 → False := fun u38 u102 => p17308 u38 h97 u102
    have q17312 : ¬f 42 → ¬f 106 → False := fun u42 u106 => p17312 u42 h97 u106
    have q113294 : f 96 → ¬f 108 → False := fun u96 u108 => q6347 (fun tmp => q4885 tmp u96) u108
    have q117182 : ¬f 38 → ¬f 110 → False := fun u38 u110 => q17308 u38 (fun tmp => q5905 u38 tmp u110)
    have q118207 : f 54 → ¬f 102 → False := fun u54 u102 => q17308 (fun tmp => q3350 tmp u54) u102
    have q118208 : f 54 → False := fun u54 => q118207 u54 (fun tmp => q6602 u54 tmp)
    have q127282 : f 96 → ¬f 108 → False := fun u96 u108 => q6347 (fun tmp => q4885 tmp u96) u108
    have q127284 : f 96 → f 106 → False := fun u96 u106 => q127282 u96 (fun tmp => q6153 u106 tmp)
    have q127291 : ¬f 42 → f 96 → False := fun u42 u96 => q17312 u42 (fun tmp => q127284 u96 tmp)
    have q127478 : f 27 → ¬f 96 → False := fun u27 u96 => q1847 (fun tmp => q1752 u27 tmp) u96
    have q127653 : f 27 → ¬f 42 → False := fun u27 u42 => q127478 u27 (fun tmp => q127291 u42 tmp)
    have q158124 : f 91 → ¬f 122 → False := fun u91 u122 => q6877 u122 (fun tmp => q6802 u91 tmp)
    have q186326 : f 91 → ¬f 108 → False := fun u91 u108 => q6874 u108 (fun tmp => q6802 u91 tmp)
    have q186327 : ¬f 27 → ¬f 108 → False := fun u27 u108 => q17282 u27 (fun tmp => q186326 tmp u108)
    have q186328 : ¬f 42 → ¬f 108 → False := fun u42 u108 => q186327 (fun tmp => q127653 tmp u42) u108
    have q186341 : ¬f 42 → f 106 → False := fun u42 u106 => q186328 u42 (fun tmp => q6153 u106 tmp)
    have q186342 : ¬f 42 → False := fun u42 => q17312 u42 (fun tmp => q186341 u42 tmp)
    have q186653 : f 91 → f 106 → f 108 → False := fun u91 u106 u108 => q158124 u91 (fun tmp => q6090 u106 u108 tmp)
    have q186654 : f 91 → f 106 → ¬f 123 → False := fun u91 u106 u123 => q6874 (fun tmp => q186653 u91 u106 tmp) u123
    have q186655 : f 91 → f 106 → False := fun u91 u106 => q186654 u91 u106 (fun tmp => q6802 u91 tmp)
    have q191198 : ¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → f 180 → False := fun u50 u51 u53 u57 u180 => q2994 u50 u51 u53 u57 (fun tmp => q3243 tmp u180)
    have q354298 : f 27 → ¬f 96 → False := fun u27 u96 => q1847 (fun tmp => q1752 u27 tmp) u96
    have q564813 : ¬f 20 → ¬f 50 → ¬f 51 → f 52 → ¬f 53 → ¬f 57 → False := fun u20 u50 u51 u52 u53 u57 => q3213 u20 u50 u51 u52 (fun tmp => q191198 u50 u51 u53 u57 tmp)
    have q578768 : ¬f 52 → f 108 → False := fun u52 u108 => q2111 u52 (fun tmp => q6162 tmp u108)
    have q585401 : ¬f 38 → f 42 → f 46 → False := fun u38 u42 u46 => q117182 u38 (fun tmp => q2781 u42 u46 tmp)
    have q585402 : f 42 → f 46 → False := fun u42 u46 => q585401 (fun tmp => q2777 tmp u42 u46) u42 u46
    have q585403 : f 46 → False := fun u46 => q186342 (fun tmp => q585402 tmp u46)
    have q588290 : ¬f 54 → ¬f 64 → False := fun u54 u64 => q3936 (fun tmp => q585403 tmp) u54 u64
    have q588296 : ¬f 64 → False := fun u64 => q588290 (fun tmp => q118208 tmp) u64
    have q597971 : f 91 → ¬f 106 → False := fun u91 u106 => q158124 u91 (fun tmp => q6788 u106 tmp)
    have q597972 : f 91 → False := fun u91 => q597971 u91 (fun tmp => q186655 u91 tmp)
    have q602622 : ¬f 20 → ¬f 51 → f 52 → ¬f 53 → ¬f 57 → False := fun u20 u51 u52 u53 u57 => q564813 u20 (fun tmp => q3032 tmp u52) u51 u52 u53 u57
    have q602623 : f 19 → ¬f 51 → f 52 → ¬f 53 → ¬f 57 → False := fun u19 u51 u52 u53 u57 => q602622 (fun tmp => q1094 u19 tmp u52) u51 u52 u53 u57
    have q602624 : f 19 → f 52 → ¬f 53 → ¬f 57 → False := fun u19 u52 u53 u57 => q602623 u19 (fun tmp => q3104 u19 tmp u52) u52 u53 u57
    have q602625 : f 19 → ¬f 53 → ¬f 57 → f 108 → False := fun u19 u53 u57 u108 => q578768 (fun tmp => q602624 u19 tmp u53 u57) u108
    have q602626 : ¬f 31 → ¬f 53 → ¬f 57 → f 108 → False := fun u31 u53 u57 u108 => q1304 (fun tmp => q602625 tmp u53 u57 u108) u31
    have q602627 : ¬f 31 → ¬f 53 → ¬f 57 → f 96 → False := fun u31 u53 u57 u96 => q113294 u96 (fun tmp => q602626 u31 u53 u57 tmp)
    have q602628 : ¬f 53 → ¬f 57 → f 64 → f 96 → False := fun u53 u57 u64 u96 => q602627 (fun tmp => q1821 tmp u64 u96) u53 u57 u96
    have q602629 : ¬f 53 → ¬f 57 → f 96 → False := fun u53 u57 u96 => q588296 (fun tmp => q602628 u53 u57 tmp u96)
    have q602634 : ¬f 27 → False := fun u27 => q17282 u27 (fun tmp => q597972 tmp)
    have q602635 : ¬f 96 → False := fun u96 => q602634 (fun tmp => q354298 tmp u96)
    have q602636 : ¬f 53 → ¬f 57 → False := fun u53 u57 => q602635 (fun tmp => q602629 u53 u57 tmp)
    have q602637 : ¬f 57 → f 61 → False := fun u57 u61 => q602636 (fun tmp => q3269 tmp u61) u57
    have q602638 : f 61 → False := fun u61 => q602637 (fun tmp => q3557 tmp u61) u61
    have q602639 : ¬f 46 → ¬f 54 → False := fun u46 u54 => q3937 u46 u54 (fun tmp => q602638 tmp)
    have q602640 : ¬f 54 → False := fun u54 => q602639 (fun tmp => q585403 tmp) u54
    have q602647 : False := q602640 (fun tmp => q118208 tmp)
    exact q602647
  have p601410 : (¬f 4 → f 12 → f 20 → f 26 → f 27 → ¬f 28 → ¬f 32 → ¬f 48 → f 56 → f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 84 → ¬f 88 → ¬f 91 → f 92 → f 96 → f 97 → f 112 → ¬f 114 → ¬f 115 → ¬f 120 → f 124 → f 126 → ¬f 127 → ¬f 128 → False) := by
    intro h4 h12 h20 h26 h27 h28 h32 h48 h56 h63 h64 h76 h80 h84 h88 h91 h92 h96 h97 h112 h114 h115 h120 h124 h126 h127 h128
    have h24 : ¬f 24 := fun tmp => p1355 h20 tmp h56
    have h55 : ¬f 55 := fun tmp => p3431 tmp h56 h63 h64
    have h66 : ¬f 66 := fun tmp => p4135 tmp h97
    have h67 : ¬f 67 := fun tmp => p4145 tmp h97
    have h90 : ¬f 90 := fun tmp => p5426 tmp h92 h96 h124
    have h98 : ¬f 98 := fun tmp => p5637 h97 tmp
    have h99 : ¬f 99 := fun tmp => p5647 h97 tmp
    have h101 : ¬f 101 := fun tmp => p5653 h97 tmp
    have h105 : ¬f 105 := fun tmp => p5656 h97 tmp
    have h69 : ¬f 69 := fun tmp => p17076 tmp h97
    have h73 : ¬f 73 := fun tmp => p17141 tmp h97
    have h81 : ¬f 81 := fun tmp => p17197 tmp h97
    have q365 : f 7 → f 23 → f 39 → False := fun u7 u23 u39 => p365 u7 u23 u39
    have q419 : f 7 → f 16 → False := fun u7 u16 => p419 u7 u16
    have q542 : f 10 → f 42 → False := fun u10 u42 => p542 u10 h12 h26 u42
    have q588 : f 11 → f 43 → False := fun u11 u43 => p588 u11 h12 h27 u43
    have q589 : f 11 → f 75 → False := fun u11 u75 => p589 u11 h12 h27 u75
    have q668 : ¬f 10 → ¬f 16 → ¬f 44 → ¬f 140 → False := fun u10 u16 u44 u140 => p668 h4 u10 h12 u16 h28 u44 h76 u140
    have q670 : ¬f 10 → ¬f 11 → ¬f 44 → ¬f 140 → False := fun u10 u11 u44 u140 => p670 h4 u10 u11 h12 h28 u44 h76 u140
    have q985 : f 18 → f 22 → False := fun u18 u22 => p985 u18 h20 u22 h26
    have q991 : f 18 → f 82 → False := fun u18 u82 => p991 u18 h20 h26 u82
    have q1035 : f 19 → f 23 → False := fun u19 u23 => p1035 u19 h20 u23 h27
    have q1126 : ¬f 18 → ¬f 52 → ¬f 148 → False := fun u18 u52 u148 => p1126 h4 u18 h20 h24 h28 u52 h84 u148
    have q1127 : ¬f 19 → ¬f 52 → ¬f 148 → False := fun u19 u52 u148 => p1127 h4 u19 h20 h24 h28 u52 h84 u148
    have q1144 : f 140 → f 148 → False := fun u140 u148 => p1144 u140 u148
    have q1304 : ¬f 7 → ¬f 19 → f 23 → ¬f 31 → ¬f 87 → ¬f 151 → False := fun u7 u19 u23 u31 u87 u151 => p1304 u7 u19 u23 h24 u31 h55 u87 u151
    have q1321 : f 140 → f 151 → False := fun u140 u151 => p1321 u140 u151
    have q1325 : f 148 → f 151 → False := fun u148 u151 => p1325 u148 u151
    have q1543 : ¬f 11 → ¬f 19 → ¬f 31 → ¬f 59 → ¬f 155 → False := fun u11 u19 u31 u59 u155 => p1543 u11 u19 h27 h28 u31 u59 h91 u155
    have q1564 : f 148 → f 155 → False := fun u148 u155 => p1564 u148 u155
    have q1773 : f 23 → f 31 → False := fun u23 u31 => p1773 u23 h27 u31 h63
    have q1780 : f 23 → f 31 → f 95 → False := fun u23 u31 u95 => p1780 u23 u31 h63 u95
    have q1953 : f 34 → f 36 → f 38 → f 42 → False := fun u34 u36 u38 u42 => p1953 u34 u36 u38 u42
    have q2110 : ¬f 34 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False := fun u34 u36 u40 u44 u52 u100 u164 => p2110 h4 u34 u36 u40 u44 u52 u100 u164
    have q2128 : f 140 → f 164 → False := fun u140 u164 => p2128 u140 u164
    have q2360 : f 36 → f 38 → f 40 → False := fun u36 u38 u40 => p2360 u36 u38 u40
    have q2365 : f 38 → f 40 → False := fun u38 u40 => p2365 u38 u40 h56
    have q2619 : f 42 → f 43 → f 44 → False := fun u42 u43 u44 => p2619 h12 u42 u43 u44
    have q2636 : f 36 → f 42 → f 44 → False := fun u36 u42 u44 => p2636 h12 u36 u42 u44
    have q3202 : f 36 → f 52 → False := fun u36 u52 => p3202 h20 u36 u52 h56
    have q3203 : f 36 → f 52 → f 116 → False := fun u36 u52 u116 => p3203 u36 u52 h56 u116
    have q3340 : f 22 → f 38 → f 54 → False := fun u22 u38 u54 => p3340 u22 u38 u54 h56
    have q3341 : f 38 → f 54 → f 118 → False := fun u38 u54 u118 => p3341 u38 u54 h56 u118
    have q3342 : f 22 → f 54 → f 118 → False := fun u22 u54 u118 => p3342 u22 u54 h56 u118
    have q3499 : ¬f 40 → ¬f 52 → ¬f 54 → ¬f 184 → False := fun u40 u52 u54 u184 => p3499 h24 u40 u52 u54 h55 h56 h120 u184
    have q3509 : f 140 → f 184 → False := fun u140 u184 => p3509 u140 u184
    have q3513 : f 148 → f 184 → False := fun u148 u184 => p3513 u148 u184
    have q3521 : f 164 → f 184 → False := fun u164 u184 => p3521 u164 u184
    have q3708 : f 43 → f 59 → False := fun u43 u59 => p3708 h27 u43 u59 h63
    have q4401 : f 70 → f 78 → f 86 → False := fun u70 u78 u86 => p4401 u70 u78 u86
    have q4404 : f 70 → f 86 → f 102 → False := fun u70 u86 u102 => p4404 u70 u86 u102
    have q4502 : f 70 → f 104 → False := fun u70 u104 => p4502 u70 u104
    have q4508 : f 68 → f 104 → False := fun u68 u104 => p4508 u68 u104
    have q4663 : ¬f 11 → f 75 → ¬f 79 → False := fun u11 u75 u79 => p4663 u11 h67 h73 u75 h76 u79 h91
    have q4757 : ¬f 78 → ¬f 79 → ¬f 93 → ¬f 109 → False := fun u78 u79 u93 u109 => p4757 h69 h73 u78 u79 u93 u109
    have q4825 : f 75 → f 79 → f 95 → False := fun u75 u79 u95 => p4825 u75 u79 u95
    have q4828 : f 71 → f 79 → f 95 → False := fun u71 u79 u95 => p4828 u71 u79 u95
    have q4831 : f 79 → f 95 → f 111 → False := fun u79 u95 u111 => p4831 u79 u95 u111
    have q4986 : ¬f 18 → f 82 → False := fun u18 u82 => p4986 u18 h66 h81 u82 h84 h90 h114
    have q5091 : f 85 → f 86 → f 87 → f 93 → False := fun u85 u86 u87 u93 => p5091 u85 u86 u87 u93
    have q5173 : ¬f 22 → ¬f 70 → ¬f 82 → f 86 → ¬f 94 → ¬f 118 → False := fun u22 u70 u82 u86 u94 u118 => p5173 u22 u70 u82 u86 h88 u94 u118
    have q5177 : ¬f 22 → ¬f 82 → ¬f 85 → f 86 → ¬f 94 → ¬f 118 → False := fun u22 u82 u85 u86 u94 u118 => p5177 u22 u82 u85 u86 h88 u94 u118
    have q5500 : f 93 → f 94 → False := fun u93 u94 => p5500 u93 u94 h96 h126
    have q5517 : f 86 → f 94 → False := fun u86 u94 => p5517 u86 u94 h96 h126
    have q5519 : f 78 → f 94 → False := fun u78 u94 => p5519 u78 u94 h96 h126
    have q5541 : f 87 → f 93 → f 95 → False := fun u87 u93 u95 => p5541 u87 u93 u95 h96
    have q5549 : f 79 → f 87 → f 95 → False := fun u79 u87 u95 => p5549 u79 u87 u95 h96
    have q5551 : f 31 → f 87 → f 95 → False := fun u31 u87 u95 => p5551 u31 u87 u95 h96
    have q5620 : ¬f 94 → ¬f 95 → False := fun u94 u95 => p5620 h32 h80 h88 u94 u95 h96 h128
    have q5810 : ¬f 36 → ¬f 68 → f 100 → ¬f 108 → ¬f 116 → False := fun u36 u68 u100 u108 u116 => p5810 u36 u68 h98 h99 u100 u108 u116
    have q5813 : ¬f 36 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False := fun u36 u100 u104 u108 u116 => p5813 u36 h98 h99 u100 u104 u108 u116
    have q5901 : ¬f 38 → ¬f 70 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False := fun u38 u70 u102 u104 u110 u118 => p5901 u38 u70 h98 u102 u104 u110 u118
    have q5902 : ¬f 38 → ¬f 70 → f 102 → ¬f 110 → ¬f 118 → False := fun u38 u70 u102 u110 u118 => p5902 u38 u70 h98 h101 u102 u110 u118
    have q5906 : ¬f 38 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False := fun u38 u102 u104 u110 u118 => p5906 u38 h98 h101 u102 u104 u110 u118
    have q5950 : ¬f 39 → ¬f 71 → f 103 → ¬f 104 → ¬f 111 → False := fun u39 u71 u103 u104 u111 => p5950 u39 u71 h99 h101 u103 u104 u111
    have q5976 : f 102 → f 104 → False := fun u102 u104 => p5976 u102 u104 h112
    have q5982 : f 100 → f 104 → False := fun u100 u104 => p5982 u100 u104 h112
    have q6087 : ¬f 42 → f 106 → ¬f 108 → ¬f 110 → ¬f 122 → False := fun u42 u106 u108 u110 u122 => p6087 u42 h98 h105 u106 u108 u110 u122
    have q6127 : ¬f 43 → ¬f 75 → f 107 → ¬f 111 → ¬f 123 → False := fun u43 u75 u107 u111 u123 => p6127 u43 u75 h99 h105 u107 u111 u123
    have q6129 : ¬f 43 → ¬f 75 → f 107 → ¬f 108 → ¬f 123 → False := fun u43 u75 u107 u108 u123 => p6129 u43 u75 h99 h105 u107 u108 u123
    have q6134 : f 107 → f 108 → f 111 → False := fun u107 u108 u111 => p6134 u107 u108 u111 h112
    have q6143 : f 107 → f 108 → False := fun u107 u108 => p6143 u107 u108 h112 h124
    have q6153 : f 106 → f 108 → False := fun u106 u108 => p6153 u106 u108 h112 h124
    have q6162 : f 100 → f 108 → False := fun u100 u108 => p6162 u100 u108 h112 h124
    have q6227 : f 109 → f 110 → False := fun u109 u110 => p6227 u109 u110 h112 h126
    have q6241 : f 106 → f 110 → False := fun u106 u110 => p6241 u106 u110 h112 h126
    have q6244 : f 102 → f 110 → False := fun u102 u110 => p6244 u102 u110 h112 h126
    have q6247 : f 78 → f 110 → False := fun u78 u110 => p6247 u78 u110 h112 h126
    have q6268 : f 107 → f 109 → f 111 → False := fun u107 u109 u111 => p6268 u107 u109 u111 h112
    have q6275 : f 79 → f 107 → f 111 → False := fun u79 u107 u111 => p6275 u79 u107 u111 h112
    have q6346 : ¬f 104 → ¬f 108 → ¬f 110 → False := fun u104 u108 u110 => p6346 h48 h80 u104 u108 u110 h112 h128
    have q6347 : ¬f 104 → ¬f 108 → ¬f 111 → False := fun u104 u108 u111 => p6347 h48 h80 u104 u108 u111 h112 h128
    have q6349 : ¬f 108 → ¬f 110 → ¬f 111 → False := fun u108 u110 u111 => p6349 h48 h80 u108 u110 u111 h112 h128
    have q6523 : f 52 → f 100 → f 116 → False := fun u52 u100 u116 => p6523 u52 u100 u116 h124
    have q6529 : ¬f 52 → ¬f 100 → f 116 → False := fun u52 u100 u116 => p6529 u52 h84 u100 h114 h115 u116 h120
    have q6610 : f 86 → f 102 → f 118 → False := fun u86 u102 u118 => p6610 u86 u102 u118 h126
    have q6611 : f 54 → f 102 → f 118 → False := fun u54 u102 u118 => p6611 u54 u102 u118 h126
    have q6612 : f 54 → f 86 → f 118 → False := fun u54 u86 u118 => p6612 u54 u86 u118 h126
    have q6768 : f 106 → f 122 → False := fun u106 u122 => p6768 u106 u122 h124 h126
    have q6848 : f 116 → f 123 → False := fun u116 u123 => p6848 h92 u116 u123 h124
    have q6869 : f 108 → f 116 → False := fun u108 u116 => p6869 h92 u108 u116 h124
    have q17240 : ¬f 22 → ¬f 86 → False := fun u22 u86 => p17240 u22 u86 h97
    have q17242 : ¬f 22 → ¬f 38 → ¬f 86 → ¬f 102 → False := fun u22 u38 u86 u102 => p17242 u22 u38 u86 u102
    have q17255 : ¬f 23 → ¬f 87 → False := fun u23 u87 => p17255 u23 u87 h97
    have q17306 : ¬f 36 → ¬f 100 → False := fun u36 u100 => p17306 u36 h97 u100
    have q17308 : ¬f 38 → ¬f 102 → False := fun u38 u102 => p17308 u38 h97 u102
    have q17310 : ¬f 39 → ¬f 103 → False := fun u39 u103 => p17310 u39 h97 u103
    have q17312 : ¬f 42 → ¬f 106 → False := fun u42 u106 => p17312 u42 h97 u106
    have q17314 : ¬f 43 → ¬f 107 → False := fun u43 u107 => p17314 u43 h97 u107
    have q57419 : f 23 → ¬f 52 → ¬f 148 → False := fun u23 u52 u148 => q1127 (fun tmp => q1035 tmp u23) u52 u148
    have q60604 : ¬f 78 → ¬f 79 → ¬f 93 → f 107 → f 111 → False := fun u78 u79 u93 u107 u111 => q4757 u78 u79 u93 (fun tmp => q6268 u107 tmp u111)
    have q71789 : ¬f 38 → ¬f 70 → f 86 → f 102 → ¬f 104 → ¬f 110 → False := fun u38 u70 u86 u102 u104 u110 => q5901 u38 u70 u102 u104 u110 (fun tmp => q6610 u86 u102 tmp)
    have q71901 : ¬f 38 → f 86 → f 102 → ¬f 104 → ¬f 110 → False := fun u38 u86 u102 u104 u110 => q71789 u38 (fun tmp => q4404 tmp u86 u102) u86 u102 u104 u110
    have q94845 : ¬f 22 → f 54 → ¬f 86 → ¬f 102 → f 118 → False := fun u22 u54 u86 u102 u118 => q17242 u22 (fun tmp => q3341 tmp u54 u118) u86 u102
    have q94846 : f 54 → ¬f 86 → ¬f 102 → f 118 → False := fun u54 u86 u102 u118 => q94845 (fun tmp => q3342 tmp u54 u118) u54 u86 u102 u118
    have q94880 : f 54 → ¬f 102 → f 118 → False := fun u54 u102 u118 => q94846 u54 (fun tmp => q6612 u54 tmp u118) u102 u118
    have q94881 : f 54 → f 118 → False := fun u54 u118 => q94880 u54 (fun tmp => q6611 u54 tmp u118) u118
    have q96949 : ¬f 7 → ¬f 19 → f 23 → ¬f 31 → ¬f 87 → f 148 → False := fun u7 u19 u23 u31 u87 u148 => q1304 u7 u19 u23 u31 u87 (fun tmp => q1325 u148 tmp)
    have q100686 : f 36 → f 38 → ¬f 40 → f 42 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False := fun u36 u38 u40 u42 u44 u52 u100 u164 => q2110 (fun tmp => q1953 tmp u36 u38 u42) u36 u40 u44 u52 u100 u164
    have q105258 : ¬f 19 → f 23 → ¬f 31 → f 39 → ¬f 87 → ¬f 151 → False := fun u19 u23 u31 u39 u87 u151 => q1304 (fun tmp => q365 tmp u23 u39) u19 u23 u31 u87 u151
    have q112740 : f 36 → f 38 → f 42 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False := fun u36 u38 u42 u44 u52 u100 u164 => q100686 u36 u38 (fun tmp => q2360 u36 u38 tmp) u42 u44 u52 u100 u164
    have q113199 : f 75 → ¬f 79 → False := fun u75 u79 => q4663 (fun tmp => q589 tmp u75) u75 u79
    have q115883 : ¬f 78 → f 87 → ¬f 93 → f 95 → ¬f 109 → False := fun u78 u87 u93 u95 u109 => q4757 u78 (fun tmp => q5549 tmp u87 u95) u93 u109
    have q115884 : ¬f 78 → f 87 → f 95 → ¬f 109 → False := fun u78 u87 u95 u109 => q115883 u78 u87 (fun tmp => q5541 u87 tmp u95) u95 u109
    have q117222 : ¬f 36 → f 68 → f 100 → ¬f 108 → ¬f 116 → False := fun u36 u68 u100 u108 u116 => q5813 u36 u100 (fun tmp => q4508 u68 tmp) u108 u116
    have q117223 : ¬f 36 → f 100 → ¬f 108 → ¬f 116 → False := fun u36 u100 u108 u116 => q5810 u36 (fun tmp => q117222 u36 tmp u100 u108 u116) u100 u108 u116
    have q117767 : ¬f 39 → ¬f 71 → ¬f 104 → ¬f 111 → False := fun u39 u71 u104 u111 => q17310 u39 (fun tmp => q5950 u39 u71 tmp u104 u111)
    have q118900 : ¬f 36 → ¬f 108 → ¬f 116 → False := fun u36 u108 u116 => q17306 u36 (fun tmp => q117223 u36 tmp u108 u116)
    have q122250 : f 75 → f 95 → False := fun u75 u95 => q113199 u75 (fun tmp => q4825 u75 tmp u95)
    have q125993 : ¬f 42 → f 106 → ¬f 108 → ¬f 110 → False := fun u42 u106 u108 u110 => q6087 u42 u106 u108 u110 (fun tmp => q6768 u106 tmp)
    have q126005 : ¬f 42 → f 106 → ¬f 110 → False := fun u42 u106 u110 => q125993 u42 u106 (fun tmp => q6153 u106 tmp) u110
    have q126007 : ¬f 42 → ¬f 110 → False := fun u42 u110 => q17312 u42 (fun tmp => q126005 u42 tmp u110)
    have q127178 : ¬f 11 → f 23 → ¬f 31 → ¬f 59 → ¬f 155 → False := fun u11 u23 u31 u59 u155 => q1543 u11 (fun tmp => q1035 tmp u23) u31 u59 u155
    have q127734 : ¬f 78 → ¬f 79 → f 85 → f 86 → f 87 → ¬f 109 → False := fun u78 u79 u85 u86 u87 u109 => q4757 u78 u79 (fun tmp => q5091 u85 u86 u87 tmp) u109
    have q127862 : ¬f 42 → f 106 → False := fun u42 u106 => q126007 u42 (fun tmp => q6241 u106 tmp)
    have q127863 : ¬f 42 → False := fun u42 => q17312 u42 (fun tmp => q127862 u42 tmp)
    have q134191 : ¬f 23 → ¬f 78 → f 95 → ¬f 109 → False := fun u23 u78 u95 u109 => q17255 u23 (fun tmp => q115884 u78 tmp u95 u109)
    have q134983 : ¬f 38 → f 70 → f 102 → ¬f 110 → ¬f 118 → False := fun u38 u70 u102 u110 u118 => q5906 u38 u102 (fun tmp => q4502 u70 tmp) u110 u118
    have q134984 : ¬f 38 → f 102 → ¬f 110 → ¬f 118 → False := fun u38 u102 u110 u118 => q5902 u38 (fun tmp => q134983 u38 tmp u102 u110 u118) u102 u110 u118
    have q135013 : ¬f 38 → ¬f 110 → ¬f 118 → False := fun u38 u110 u118 => q17308 u38 (fun tmp => q134984 u38 tmp u110 u118)
    have q140456 : ¬f 7 → ¬f 19 → f 23 → ¬f 31 → ¬f 52 → ¬f 87 → False := fun u7 u19 u23 u31 u52 u87 => q57419 u23 u52 (fun tmp => q96949 u7 u19 u23 u31 u87 tmp)
    have q140457 : ¬f 7 → f 23 → ¬f 31 → ¬f 52 → ¬f 87 → False := fun u7 u23 u31 u52 u87 => q140456 u7 (fun tmp => q1035 tmp u23) u23 u31 u52 u87
    have q141533 : ¬f 39 → f 79 → f 95 → ¬f 104 → ¬f 111 → False := fun u39 u79 u95 u104 u111 => q117767 u39 (fun tmp => q4828 tmp u79 u95) u104 u111
    have q145239 : f 22 → ¬f 52 → ¬f 148 → False := fun u22 u52 u148 => q1126 (fun tmp => q985 tmp u22) u52 u148
    have q161140 : f 82 → False := fun u82 => q4986 (fun tmp => q991 tmp u82) u82
    have q188070 : ¬f 36 → f 52 → f 116 → False := fun u36 u52 u116 => q17306 u36 (fun tmp => q6523 u52 tmp u116)
    have q188071 : f 52 → f 116 → False := fun u52 u116 => q188070 (fun tmp => q3203 tmp u52 u116) u52 u116
    have q188347 : ¬f 36 → f 100 → ¬f 116 → False := fun u36 u100 u116 => q118900 u36 (fun tmp => q6162 u100 tmp) u116
    have q188348 : ¬f 36 → ¬f 116 → False := fun u36 u116 => q17306 u36 (fun tmp => q188347 u36 tmp u116)
    have q191425 : ¬f 38 → f 102 → ¬f 118 → False := fun u38 u102 u118 => q135013 u38 (fun tmp => q6244 u102 tmp) u118
    have q191426 : ¬f 38 → ¬f 118 → False := fun u38 u118 => q17308 u38 (fun tmp => q191425 u38 tmp u118)
    have q195266 : f 38 → f 42 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False := fun u38 u42 u44 u52 u100 u164 => q17306 (fun tmp => q112740 tmp u38 u42 u44 u52 u100 u164) u100
    have q196288 : ¬f 38 → f 54 → False := fun u38 u54 => q191426 u38 (fun tmp => q94881 u54 tmp)
    have q208221 : ¬f 11 → f 23 → ¬f 59 → ¬f 155 → False := fun u11 u23 u59 u155 => q127178 u11 u23 (fun tmp => q1773 u23 tmp) u59 u155
    have q213937 : ¬f 79 → ¬f 93 → f 94 → f 107 → f 111 → False := fun u79 u93 u94 u107 u111 => q60604 (fun tmp => q5519 tmp u94) u79 u93 u107 u111
    have q213938 : ¬f 79 → f 94 → f 107 → f 111 → False := fun u79 u94 u107 u111 => q213937 u79 (fun tmp => q5500 tmp u94) u94 u107 u111
    have q213939 : ¬f 79 → f 94 → ¬f 104 → f 107 → ¬f 108 → False := fun u79 u94 u104 u107 u108 => q6347 u104 u108 (fun tmp => q213938 u79 u94 u107 tmp)
    have q213940 : ¬f 79 → ¬f 95 → ¬f 104 → f 107 → ¬f 108 → False := fun u79 u95 u104 u107 u108 => q5620 (fun tmp => q213939 u79 tmp u104 u107 u108) u95
    have q214837 : f 79 → ¬f 104 → f 107 → ¬f 108 → False := fun u79 u104 u107 u108 => q6347 u104 u108 (fun tmp => q6275 u79 u107 tmp)
    have q214838 : ¬f 95 → ¬f 104 → f 107 → ¬f 108 → False := fun u95 u104 u107 u108 => q213940 (fun tmp => q214837 tmp u104 u107 u108) u95 u104 u107 u108
    have q219846 : ¬f 78 → f 87 → ¬f 104 → f 107 → ¬f 108 → ¬f 109 → False := fun u78 u87 u104 u107 u108 u109 => q214838 (fun tmp => q115884 u78 u87 tmp u109) u104 u107 u108
    have q223948 : f 23 → ¬f 31 → f 39 → ¬f 87 → ¬f 151 → False := fun u23 u31 u39 u87 u151 => q105258 (fun tmp => q1035 tmp u23) u23 u31 u39 u87 u151
    have q228936 : ¬f 10 → f 43 → ¬f 44 → ¬f 140 → False := fun u10 u43 u44 u140 => q670 u10 (fun tmp => q588 tmp u43) u44 u140
    have q228973 : ¬f 10 → f 42 → f 43 → ¬f 140 → False := fun u10 u42 u43 u140 => q228936 u10 u43 (fun tmp => q2619 u42 u43 tmp) u140
    have q228974 : f 42 → f 43 → ¬f 140 → False := fun u42 u43 u140 => q228973 (fun tmp => q542 tmp u42) u42 u43 u140
    have q253031 : f 102 → ¬f 104 → ¬f 108 → False := fun u102 u104 u108 => q6346 u104 u108 (fun tmp => q6244 u102 tmp)
    have q254139 : ¬f 108 → f 109 → ¬f 111 → False := fun u108 u109 u111 => q6349 u108 (fun tmp => q6227 u109 tmp) u111
    have q254140 : f 107 → ¬f 108 → f 109 → False := fun u107 u108 u109 => q254139 u108 u109 (fun tmp => q6268 u107 u109 tmp)
    have q256153 : ¬f 7 → f 23 → ¬f 52 → ¬f 87 → False := fun u7 u23 u52 u87 => q140457 u7 u23 (fun tmp => q1773 u23 tmp) u52 u87
    have q256521 : ¬f 11 → f 23 → ¬f 59 → f 148 → False := fun u11 u23 u59 u148 => q208221 u11 u23 u59 (fun tmp => q1564 u148 tmp)
    have q256522 : ¬f 11 → f 23 → ¬f 52 → ¬f 59 → False := fun u11 u23 u52 u59 => q57419 u23 u52 (fun tmp => q256521 u11 u23 u59 tmp)
    have q262883 : f 70 → ¬f 79 → f 85 → f 86 → f 87 → ¬f 109 → False := fun u70 u79 u85 u86 u87 u109 => q127734 (fun tmp => q4401 u70 tmp u86) u79 u85 u86 u87 u109
    have q274012 : ¬f 40 → ¬f 52 → ¬f 54 → f 148 → False := fun u40 u52 u54 u148 => q3499 u40 u52 u54 (fun tmp => q3513 u148 tmp)
    have q274013 : f 22 → ¬f 40 → ¬f 52 → ¬f 54 → False := fun u22 u40 u52 u54 => q145239 u22 u52 (fun tmp => q274012 u40 u52 u54 tmp)
    have q286120 : f 87 → ¬f 104 → f 107 → ¬f 108 → ¬f 109 → f 110 → False := fun u87 u104 u107 u108 u109 u110 => q219846 (fun tmp => q6247 tmp u110) u87 u104 u107 u108 u109
    have q286160 : f 87 → ¬f 104 → f 107 → ¬f 108 → ¬f 109 → False := fun u87 u104 u107 u108 u109 => q6346 u104 u108 (fun tmp => q286120 u87 u104 u107 u108 u109 tmp)
    have q286162 : f 87 → ¬f 104 → f 107 → ¬f 108 → False := fun u87 u104 u107 u108 => q286160 u87 u104 u107 u108 (fun tmp => q254140 u107 u108 tmp)
    have q298899 : f 42 → f 43 → f 148 → False := fun u42 u43 u148 => q228974 u42 u43 (fun tmp => q1144 tmp u148)
    have q304157 : ¬f 38 → f 86 → f 102 → ¬f 104 → False := fun u38 u86 u102 u104 => q71901 u38 u86 u102 u104 (fun tmp => q6244 u102 tmp)
    have q304158 : ¬f 38 → f 86 → f 102 → False := fun u38 u86 u102 => q304157 u38 u86 u102 (fun tmp => q5976 u102 tmp)
    have q382090 : ¬f 31 → f 39 → ¬f 87 → ¬f 151 → False := fun u31 u39 u87 u151 => q17255 (fun tmp => q223948 tmp u31 u39 u87 u151) u87
    have q511633 : f 52 → ¬f 116 → False := fun u52 u116 => q188348 (fun tmp => q3202 tmp u52) u116
    have q511634 : f 52 → False := fun u52 => q511633 u52 (fun tmp => q188071 u52 tmp)
    have q512220 : f 22 → f 54 → False := fun u22 u54 => q196288 (fun tmp => q3340 u22 tmp u54) u54
    have q515273 : ¬f 40 → ¬f 52 → ¬f 54 → f 164 → False := fun u40 u52 u54 u164 => q3499 u40 u52 u54 (fun tmp => q3521 u164 tmp)
    have q520125 : f 102 → ¬f 108 → False := fun u102 u108 => q253031 u102 (fun tmp => q5976 u102 tmp) u108
    have q527707 : ¬f 23 → f 31 → f 95 → False := fun u23 u31 u95 => q17255 u23 (fun tmp => q5551 u31 tmp u95)
    have q527708 : f 31 → f 95 → False := fun u31 u95 => q527707 (fun tmp => q1780 tmp u31 u95) u31 u95
    have q541968 : ¬f 39 → f 79 → f 95 → ¬f 104 → False := fun u39 u79 u95 u104 => q141533 u39 u79 u95 u104 (fun tmp => q4831 u79 u95 tmp)
    have q548806 : ¬f 22 → ¬f 79 → ¬f 82 → f 85 → f 86 → f 87 → ¬f 94 → ¬f 109 → ¬f 118 → False := fun u22 u79 u82 u85 u86 u87 u94 u109 u118 => q5173 u22 (fun tmp => q262883 tmp u79 u85 u86 u87 u109) u82 u86 u94 u118
    have q548807 : ¬f 22 → ¬f 79 → ¬f 82 → f 86 → f 87 → ¬f 94 → ¬f 109 → ¬f 118 → False := fun u22 u79 u82 u86 u87 u94 u109 u118 => q5177 u22 u82 (fun tmp => q548806 u22 u79 u82 tmp u86 u87 u94 u109 u118) u86 u94 u118
    have q548810 : ¬f 22 → ¬f 79 → ¬f 82 → f 87 → ¬f 94 → ¬f 109 → ¬f 118 → False := fun u22 u79 u82 u87 u94 u109 u118 => q17240 u22 (fun tmp => q548807 u22 u79 u82 tmp u87 u94 u109 u118)
    have q549394 : ¬f 22 → ¬f 79 → f 87 → ¬f 94 → ¬f 109 → ¬f 118 → False := fun u22 u79 u87 u94 u109 u118 => q548810 u22 u79 (fun tmp => q161140 tmp) u87 u94 u109 u118
    have q564601 : ¬f 43 → ¬f 75 → f 107 → f 111 → ¬f 123 → False := fun u43 u75 u107 u111 u123 => q6129 u43 u75 u107 (fun tmp => q6134 u107 tmp u111) u123
    have q564602 : ¬f 43 → ¬f 75 → f 107 → ¬f 123 → False := fun u43 u75 u107 u123 => q6127 u43 u75 u107 (fun tmp => q564601 u43 u75 u107 tmp u123) u123
    have q568795 : f 100 → ¬f 104 → ¬f 110 → False := fun u100 u104 u110 => q6346 u104 (fun tmp => q6162 u100 tmp) u110
    have q572260 : f 38 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False := fun u38 u44 u52 u100 u164 => q127863 (fun tmp => q195266 u38 tmp u44 u52 u100 u164)
    have q573218 : ¬f 43 → ¬f 75 → ¬f 123 → False := fun u43 u75 u123 => q17314 u43 (fun tmp => q564602 u43 u75 tmp u123)
    have q583715 : ¬f 7 → ¬f 52 → ¬f 87 → False := fun u7 u52 u87 => q17255 (fun tmp => q256153 u7 tmp u52 u87) u87
    have q583716 : ¬f 7 → ¬f 52 → ¬f 104 → f 107 → ¬f 108 → False := fun u7 u52 u104 u107 u108 => q583715 u7 u52 (fun tmp => q286162 tmp u104 u107 u108)
    have q583717 : ¬f 7 → ¬f 52 → ¬f 104 → f 107 → False := fun u7 u52 u104 u107 => q583716 u7 u52 u104 u107 (fun tmp => q6143 u107 tmp)
    have q583718 : f 16 → ¬f 52 → ¬f 104 → f 107 → False := fun u16 u52 u104 u107 => q583717 (fun tmp => q419 tmp u16) u52 u104 u107
    have q583719 : f 16 → ¬f 43 → ¬f 52 → ¬f 104 → False := fun u16 u43 u52 u104 => q17314 u43 (fun tmp => q583718 u16 u52 u104 tmp)
    have q583720 : ¬f 10 → ¬f 43 → ¬f 44 → ¬f 52 → ¬f 104 → ¬f 140 → False := fun u10 u43 u44 u52 u104 u140 => q668 u10 (fun tmp => q583719 tmp u43 u52 u104) u44 u140
    have q583721 : ¬f 10 → f 42 → ¬f 44 → ¬f 52 → ¬f 104 → ¬f 140 → False := fun u10 u42 u44 u52 u104 u140 => q583720 u10 (fun tmp => q228974 u42 tmp u140) u44 u52 u104 u140
    have q601244 : f 42 → ¬f 107 → f 148 → False := fun u42 u107 u148 => q17314 (fun tmp => q298899 u42 tmp u148) u107
    have q601245 : f 22 → f 42 → ¬f 52 → ¬f 107 → False := fun u22 u42 u52 u107 => q145239 u22 u52 (fun tmp => q601244 u42 u107 tmp)
    have q601246 : f 22 → f 42 → ¬f 52 → f 108 → False := fun u22 u42 u52 u108 => q601245 u22 u42 u52 (fun tmp => q6143 tmp u108)
    have q601247 : f 42 → ¬f 52 → ¬f 86 → f 108 → False := fun u42 u52 u86 u108 => q17240 (fun tmp => q601246 tmp u42 u52 u108) u86
    have q601248 : f 42 → ¬f 52 → ¬f 86 → f 102 → False := fun u42 u52 u86 u102 => q520125 u102 (fun tmp => q601247 u42 u52 u86 tmp)
    have q601249 : ¬f 38 → f 42 → ¬f 52 → f 102 → False := fun u38 u42 u52 u102 => q601248 u42 u52 (fun tmp => q304158 u38 tmp u102) u102
    have q601250 : ¬f 38 → f 42 → ¬f 52 → False := fun u38 u42 u52 => q17308 u38 (fun tmp => q601249 u38 u42 u52 tmp)
    have q601252 : ¬f 38 → ¬f 52 → False := fun u38 u52 => q127863 (fun tmp => q601250 u38 tmp u52)
    have q601258 : f 22 → ¬f 40 → ¬f 52 → False := fun u22 u40 u52 => q274013 u22 u40 u52 (fun tmp => q512220 u22 tmp)
    have q601261 : f 22 → ¬f 40 → False := fun u22 u40 => q601258 u22 u40 (fun tmp => q511634 tmp)
    have q601274 : f 42 → ¬f 44 → ¬f 52 → ¬f 104 → ¬f 140 → False := fun u42 u44 u52 u104 u140 => q583721 (fun tmp => q542 tmp u42) u42 u44 u52 u104 u140
    have q601277 : ¬f 44 → ¬f 52 → ¬f 104 → ¬f 140 → False := fun u44 u52 u104 u140 => q127863 (fun tmp => q601274 tmp u44 u52 u104 u140)
    have q601285 : ¬f 44 → ¬f 104 → ¬f 140 → False := fun u44 u104 u140 => q601277 u44 (fun tmp => q511634 tmp) u104 u140
    have q601294 : ¬f 22 → ¬f 79 → f 87 → ¬f 94 → f 110 → ¬f 118 → False := fun u22 u79 u87 u94 u110 u118 => q549394 u22 u79 u87 u94 (fun tmp => q6227 tmp u110) u118
    have q601295 : ¬f 22 → f 54 → ¬f 79 → f 87 → ¬f 94 → f 110 → False := fun u22 u54 u79 u87 u94 u110 => q601294 u22 u79 u87 u94 u110 (fun tmp => q94881 u54 tmp)
    have q601296 : ¬f 22 → f 54 → ¬f 79 → f 87 → ¬f 94 → f 100 → ¬f 104 → False := fun u22 u54 u79 u87 u94 u100 u104 => q568795 u100 u104 (fun tmp => q601295 u22 u54 u79 u87 u94 tmp)
    have q601297 : ¬f 22 → ¬f 23 → f 54 → ¬f 79 → ¬f 94 → f 100 → ¬f 104 → False := fun u22 u23 u54 u79 u94 u100 u104 => q17255 u23 (fun tmp => q601296 u22 u54 u79 tmp u94 u100 u104)
    have q601298 : ¬f 22 → ¬f 23 → ¬f 40 → ¬f 52 → ¬f 79 → ¬f 94 → f 100 → ¬f 104 → ¬f 184 → False := fun u22 u23 u40 u52 u79 u94 u100 u104 u184 => q3499 u40 u52 (fun tmp => q601297 u22 u23 tmp u79 u94 u100 u104) u184
    have q601299 : ¬f 22 → ¬f 23 → f 38 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 79 → ¬f 94 → ¬f 104 → ¬f 164 → ¬f 184 → False := fun u22 u23 u38 u40 u44 u52 u79 u94 u104 u164 u184 => q572260 u38 u44 u52 (fun tmp => q601298 u22 u23 u40 u52 u79 u94 tmp u104 u184) u164
    have q601300 : ¬f 22 → f 38 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 79 → ¬f 94 → ¬f 104 → ¬f 148 → ¬f 164 → ¬f 184 → False := fun u22 u38 u40 u44 u52 u79 u94 u104 u148 u164 u184 => q601299 u22 (fun tmp => q57419 tmp u52 u148) u38 u40 u44 u52 u79 u94 u104 u164 u184
    have q601302 : ¬f 22 → f 38 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 79 → ¬f 94 → ¬f 104 → f 140 → ¬f 148 → ¬f 164 → False := fun u22 u38 u40 u44 u52 u79 u94 u104 u140 u148 u164 => q601300 u22 u38 u40 u44 u52 u79 u94 u104 u148 u164 (fun tmp => q3509 u140 tmp)
    have q601303 : ¬f 22 → f 38 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 79 → ¬f 94 → ¬f 104 → f 140 → ¬f 148 → False := fun u22 u38 u40 u44 u52 u79 u94 u104 u140 u148 => q601302 u22 u38 u40 u44 u52 u79 u94 u104 u140 u148 (fun tmp => q2128 u140 tmp)
    have q601304 : ¬f 22 → f 38 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 79 → ¬f 94 → ¬f 104 → f 140 → False := fun u22 u38 u40 u44 u52 u79 u94 u104 u140 => q601303 u22 u38 u40 u44 u52 u79 u94 u104 u140 (fun tmp => q1144 u140 tmp)
    have q601305 : ¬f 22 → f 38 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 79 → ¬f 94 → ¬f 104 → False := fun u22 u38 u40 u44 u52 u79 u94 u104 => q601285 u44 u104 (fun tmp => q601304 u22 u38 u40 u44 u52 u79 u94 u104 tmp)
    have q601310 : ¬f 22 → f 38 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 79 → f 86 → ¬f 104 → False := fun u22 u38 u40 u44 u52 u79 u86 u104 => q601305 u22 u38 u40 u44 u52 u79 (fun tmp => q5517 u86 tmp) u104
    have q601311 : ¬f 22 → f 38 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 79 → ¬f 104 → False := fun u22 u38 u40 u44 u52 u79 u104 => q17240 u22 (fun tmp => q601310 u22 u38 u40 u44 u52 u79 tmp u104)
    have q601312 : f 38 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 79 → ¬f 104 → False := fun u38 u40 u44 u52 u79 u104 => q601311 (fun tmp => q601261 tmp u40) u38 u40 u44 u52 u79 u104
    have q601313 : f 38 → ¬f 44 → ¬f 52 → ¬f 79 → ¬f 104 → False := fun u38 u44 u52 u79 u104 => q601312 u38 (fun tmp => q2365 u38 tmp) u44 u52 u79 u104
    have q601314 : ¬f 44 → ¬f 52 → ¬f 79 → ¬f 104 → False := fun u44 u52 u79 u104 => q601252 (fun tmp => q601313 tmp u44 u52 u79 u104) u52
    have q601315 : ¬f 44 → ¬f 79 → ¬f 104 → False := fun u44 u79 u104 => q601314 u44 (fun tmp => q511634 tmp) u79 u104
    have q601330 : f 36 → f 42 → ¬f 79 → ¬f 104 → False := fun u36 u42 u79 u104 => q601315 (fun tmp => q2636 u36 u42 tmp) u79 u104
    have q601331 : f 42 → ¬f 79 → ¬f 104 → ¬f 116 → False := fun u42 u79 u104 u116 => q188348 (fun tmp => q601330 tmp u42 u79 u104) u116
    have q601334 : ¬f 79 → ¬f 104 → ¬f 116 → False := fun u79 u104 u116 => q127863 (fun tmp => q601331 tmp u79 u104 u116)
    have q601337 : ¬f 40 → ¬f 52 → f 118 → f 164 → False := fun u40 u52 u118 u164 => q515273 u40 u52 (fun tmp => q94881 tmp u118) u164
    have q601338 : f 38 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → f 118 → False := fun u38 u40 u44 u52 u100 u118 => q572260 u38 u44 u52 u100 (fun tmp => q601337 u40 u52 u118 tmp)
    have q601339 : ¬f 22 → f 38 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 70 → ¬f 82 → f 86 → ¬f 94 → ¬f 100 → False := fun u22 u38 u40 u44 u52 u70 u82 u86 u94 u100 => q5173 u22 u70 u82 u86 u94 (fun tmp => q601338 u38 u40 u44 u52 u100 tmp)
    have q601340 : ¬f 22 → f 38 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 70 → ¬f 82 → f 86 → ¬f 94 → f 104 → False := fun u22 u38 u40 u44 u52 u70 u82 u86 u94 u104 => q601339 u22 u38 u40 u44 u52 u70 u82 u86 u94 (fun tmp => q5982 tmp u104)
    have q601341 : ¬f 22 → f 38 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 82 → f 86 → ¬f 94 → f 104 → False := fun u22 u38 u40 u44 u52 u82 u86 u94 u104 => q601340 u22 u38 u40 u44 u52 (fun tmp => q4502 tmp u104) u82 u86 u94 u104
    have q601345 : ¬f 22 → f 38 → ¬f 44 → ¬f 52 → ¬f 82 → f 86 → ¬f 94 → f 104 → False := fun u22 u38 u44 u52 u82 u86 u94 u104 => q601341 u22 u38 (fun tmp => q2365 u38 tmp) u44 u52 u82 u86 u94 u104
    have q601347 : ¬f 22 → f 38 → ¬f 44 → ¬f 52 → ¬f 82 → ¬f 94 → f 104 → False := fun u22 u38 u44 u52 u82 u94 u104 => q17240 u22 (fun tmp => q601345 u22 u38 u44 u52 u82 tmp u94 u104)
    have q601348 : ¬f 31 → f 79 → ¬f 87 → f 95 → ¬f 104 → ¬f 151 → False := fun u31 u79 u87 u95 u104 u151 => q541968 (fun tmp => q382090 u31 tmp u87 u151) u79 u95 u104
    have q601349 : ¬f 31 → f 79 → f 95 → ¬f 104 → ¬f 151 → False := fun u31 u79 u95 u104 u151 => q601348 u31 u79 (fun tmp => q5549 u79 tmp u95) u95 u104 u151
    have q601350 : ¬f 31 → f 79 → f 95 → ¬f 104 → f 140 → False := fun u31 u79 u95 u104 u140 => q601349 u31 u79 u95 u104 (fun tmp => q1321 u140 tmp)
    have q601351 : ¬f 31 → f 95 → ¬f 104 → ¬f 116 → f 140 → False := fun u31 u95 u104 u116 u140 => q601334 (fun tmp => q601350 u31 tmp u95 u104 u140) u104 u116
    have q601352 : ¬f 31 → ¬f 44 → f 95 → ¬f 104 → ¬f 116 → False := fun u31 u44 u95 u104 u116 => q601285 u44 u104 (fun tmp => q601351 u31 u95 u104 u116 tmp)
    have q601353 : ¬f 22 → ¬f 31 → f 38 → ¬f 44 → ¬f 52 → ¬f 82 → ¬f 94 → f 95 → ¬f 116 → False := fun u22 u31 u38 u44 u52 u82 u94 u95 u116 => q601352 u31 u44 u95 (fun tmp => q601347 u22 u38 u44 u52 u82 u94 tmp) u116
    have q601354 : ¬f 22 → ¬f 31 → f 36 → f 38 → f 42 → ¬f 52 → ¬f 82 → ¬f 94 → f 95 → ¬f 116 → False := fun u22 u31 u36 u38 u42 u52 u82 u94 u95 u116 => q601353 u22 u31 u38 (fun tmp => q2636 u36 u42 tmp) u52 u82 u94 u95 u116
    have q601355 : ¬f 22 → ¬f 31 → f 38 → f 42 → ¬f 52 → ¬f 82 → ¬f 94 → f 95 → ¬f 116 → False := fun u22 u31 u38 u42 u52 u82 u94 u95 u116 => q188348 (fun tmp => q601354 u22 u31 tmp u38 u42 u52 u82 u94 u95 u116) u116
    have q601358 : ¬f 22 → ¬f 31 → f 38 → ¬f 52 → ¬f 82 → ¬f 94 → f 95 → ¬f 116 → False := fun u22 u31 u38 u52 u82 u94 u95 u116 => q127863 (fun tmp => q601355 u22 u31 u38 tmp u52 u82 u94 u95 u116)
    have q601361 : ¬f 22 → ¬f 31 → f 38 → ¬f 52 → ¬f 94 → f 95 → ¬f 116 → False := fun u22 u31 u38 u52 u94 u95 u116 => q601358 u22 u31 u38 u52 (fun tmp => q161140 tmp) u94 u95 u116
    have q601363 : ¬f 22 → f 38 → ¬f 52 → ¬f 94 → f 95 → ¬f 116 → False := fun u22 u38 u52 u94 u95 u116 => q601361 u22 (fun tmp => q527708 tmp u95) u38 u52 u94 u95 u116
    have q601364 : ¬f 22 → f 38 → ¬f 52 → ¬f 94 → ¬f 116 → False := fun u22 u38 u52 u94 u116 => q5620 u94 (fun tmp => q601363 u22 u38 u52 u94 tmp u116)
    have q601365 : ¬f 22 → f 38 → ¬f 52 → f 86 → ¬f 116 → False := fun u22 u38 u52 u86 u116 => q601364 u22 u38 u52 (fun tmp => q5517 u86 tmp) u116
    have q601366 : ¬f 22 → f 38 → ¬f 52 → ¬f 116 → False := fun u22 u38 u52 u116 => q17240 u22 (fun tmp => q601365 u22 u38 u52 tmp u116)
    have q601367 : f 38 → ¬f 40 → ¬f 52 → ¬f 116 → False := fun u38 u40 u52 u116 => q601366 (fun tmp => q601261 tmp u40) u38 u52 u116
    have q601368 : f 38 → ¬f 52 → ¬f 116 → False := fun u38 u52 u116 => q601367 u38 (fun tmp => q2365 u38 tmp) u52 u116
    have q601369 : ¬f 52 → ¬f 116 → False := fun u52 u116 => q601252 (fun tmp => q601368 tmp u52 u116) u52
    have q601370 : ¬f 116 → False := fun u116 => q601369 (fun tmp => q511634 tmp) u116
    have q601390 : ¬f 23 → f 95 → ¬f 109 → f 110 → False := fun u23 u95 u109 u110 => q134191 u23 (fun tmp => q6247 tmp u110) u95 u109
    have q601391 : ¬f 23 → f 95 → f 110 → False := fun u23 u95 u110 => q601390 u23 u95 (fun tmp => q6227 tmp u110) u110
    have q601392 : ¬f 11 → ¬f 52 → ¬f 59 → f 95 → f 110 → False := fun u11 u52 u59 u95 u110 => q601391 (fun tmp => q256522 u11 tmp u52 u59) u95 u110
    have q601393 : ¬f 11 → ¬f 52 → ¬f 59 → f 95 → ¬f 104 → ¬f 108 → False := fun u11 u52 u59 u95 u104 u108 => q6346 u104 u108 (fun tmp => q601392 u11 u52 u59 u95 tmp)
    have q601394 : ¬f 11 → f 43 → ¬f 52 → f 95 → ¬f 104 → ¬f 108 → False := fun u11 u43 u52 u95 u104 u108 => q601393 u11 u52 (fun tmp => q3708 u43 tmp) u95 u104 u108
    have q601395 : f 43 → ¬f 52 → f 95 → ¬f 104 → ¬f 108 → False := fun u43 u52 u95 u104 u108 => q601394 (fun tmp => q588 tmp u43) u43 u52 u95 u104 u108
    have q601396 : f 43 → ¬f 52 → f 95 → f 100 → ¬f 108 → False := fun u43 u52 u95 u100 u108 => q601395 u43 u52 u95 (fun tmp => q5982 u100 tmp) u108
    have q601397 : ¬f 52 → ¬f 75 → f 95 → f 100 → ¬f 108 → ¬f 123 → False := fun u52 u75 u95 u100 u108 u123 => q573218 (fun tmp => q601396 tmp u52 u95 u100 u108) u75 u123
    have q601398 : ¬f 52 → ¬f 75 → f 95 → ¬f 108 → f 116 → ¬f 123 → False := fun u52 u75 u95 u108 u116 u123 => q6529 u52 (fun tmp => q601397 u52 u75 u95 tmp u108 u123) u116
    have q601399 : ¬f 52 → ¬f 75 → f 95 → f 116 → ¬f 123 → False := fun u52 u75 u95 u116 u123 => q601398 u52 u75 u95 (fun tmp => q6869 tmp u116) u116 u123
    have q601400 : ¬f 52 → ¬f 75 → f 95 → f 116 → False := fun u52 u75 u95 u116 => q601399 u52 u75 u95 u116 (fun tmp => q6848 u116 tmp)
    have q601401 : ¬f 52 → ¬f 75 → f 95 → False := fun u52 u75 u95 => q601370 (fun tmp => q601400 u52 u75 u95 tmp)
    have q601402 : ¬f 52 → f 95 → False := fun u52 u95 => q601401 u52 (fun tmp => q122250 tmp u95) u95
    have q601403 : ¬f 52 → ¬f 94 → False := fun u52 u94 => q5620 u94 (fun tmp => q601402 u52 tmp)
    have q601404 : ¬f 52 → f 86 → False := fun u52 u86 => q601403 u52 (fun tmp => q5517 u86 tmp)
    have q601405 : ¬f 22 → ¬f 52 → False := fun u22 u52 => q17240 u22 (fun tmp => q601404 u52 tmp)
    have q601406 : ¬f 40 → ¬f 52 → False := fun u40 u52 => q601405 (fun tmp => q601261 tmp u40) u52
    have q601407 : f 38 → ¬f 52 → False := fun u38 u52 => q601406 (fun tmp => q2365 u38 tmp) u52
    have q601408 : ¬f 52 → False := fun u52 => q601252 (fun tmp => q601407 tmp u52) u52
    have q601409 : False := q601408 (fun tmp => q511634 tmp)
    exact q601409
  have p583766 : (¬f 24 → ¬f 32 → ¬f 52 → ¬f 55 → f 63 → f 92 → f 97 → f 112 → f 120 → f 124 → f 126 → False) := by
    intro h24 h32 h52 h55 h63 h92 h97 h112 h120 h124 h126
    have h66 : ¬f 66 := fun tmp => p4135 tmp h97
    have h98 : ¬f 98 := fun tmp => p5637 h97 tmp
    have h99 : ¬f 99 := fun tmp => p5647 h97 tmp
    have h101 : ¬f 101 := fun tmp => p5653 h97 tmp
    have h105 : ¬f 105 := fun tmp => p5656 h97 tmp
    have h104 : ¬f 104 := fun tmp => p5987 tmp h112 h120
    have h114 : ¬f 114 := fun tmp => p6366 h97 tmp
    have h128 : ¬f 128 := fun tmp => p7022 h120 h124 h126 tmp
    have h69 : ¬f 69 := fun tmp => p17076 tmp h97
    have h73 : ¬f 73 := fun tmp => p17141 tmp h97
    have h81 : ¬f 81 := fun tmp => p17197 tmp h97
    have h96 : f 96 := Classical.byContradiction (fun tmp => p17294 h32 tmp h97)
    have h80 : ¬f 80 := fun tmp => p4885 tmp h96 h112
    have h88 : ¬f 88 := fun tmp => p5259 tmp h96 h120
    have h91 : ¬f 91 := fun tmp => p5416 tmp h92 h96 h124
    have h90 : ¬f 90 := fun tmp => p5426 tmp h92 h96 h124
    have h84 : ¬f 84 := fun tmp => p5435 tmp h92 h96 h124
    have h76 : ¬f 76 := fun tmp => p5437 tmp h92 h96 h124
    have h28 : ¬f 28 := fun tmp => p5439 tmp h92 h96 h124
    have h12 : f 12 := Classical.byContradiction (fun tmp => p17171 tmp h76 h97)
    have h20 : f 20 := Classical.byContradiction (fun tmp => p17224 tmp h84 h97)
    have h26 : f 26 := Classical.byContradiction (fun tmp => p17269 tmp h90 h97)
    have h27 : f 27 := Classical.byContradiction (fun tmp => p17282 tmp h91 h97)
    have h4 : ¬f 4 := fun tmp => p212 tmp h12 h20
    have q419 : f 7 → f 16 → False := fun u7 u16 => p419 u7 u16
    have q542 : f 10 → f 42 → False := fun u10 u42 => p542 u10 h12 h26 u42
    have q588 : f 11 → f 43 → False := fun u11 u43 => p588 u11 h12 h27 u43
    have q668 : ¬f 10 → ¬f 16 → ¬f 44 → ¬f 140 → False := fun u10 u16 u44 u140 => p668 h4 u10 h12 u16 h28 u44 h76 u140
    have q670 : ¬f 10 → ¬f 11 → ¬f 44 → ¬f 140 → False := fun u10 u11 u44 u140 => p670 h4 u10 u11 h12 h28 u44 h76 u140
    have q879 : f 16 → f 48 → False := fun u16 u48 => p879 h12 u16 u48
    have q985 : f 18 → f 22 → False := fun u18 u22 => p985 u18 h20 u22 h26
    have q991 : f 18 → f 82 → False := fun u18 u82 => p991 u18 h20 h26 u82
    have q1035 : f 19 → f 23 → False := fun u19 u23 => p1035 u19 h20 u23 h27
    have q1126 : ¬f 18 → ¬f 148 → False := fun u18 u148 => p1126 h4 u18 h20 h24 h28 h52 h84 u148
    have q1127 : ¬f 19 → ¬f 148 → False := fun u19 u148 => p1127 h4 u19 h20 h24 h28 h52 h84 u148
    have q1144 : f 140 → f 148 → False := fun u140 u148 => p1144 u140 u148
    have q1304 : ¬f 7 → ¬f 19 → f 23 → ¬f 31 → ¬f 87 → ¬f 151 → False := fun u7 u19 u23 u31 u87 u151 => p1304 u7 u19 u23 h24 u31 h55 u87 u151
    have q1325 : f 148 → f 151 → False := fun u148 u151 => p1325 u148 u151
    have q1773 : f 23 → f 31 → False := fun u23 u31 => p1773 u23 h27 u31 h63
    have q1953 : f 34 → f 36 → f 38 → f 42 → False := fun u34 u36 u38 u42 => p1953 u34 u36 u38 u42
    have q2110 : ¬f 34 → f 36 → ¬f 40 → ¬f 44 → ¬f 100 → ¬f 164 → False := fun u34 u36 u40 u44 u100 u164 => p2110 h4 u34 u36 u40 u44 h52 u100 u164
    have q2128 : f 140 → f 164 → False := fun u140 u164 => p2128 u140 u164
    have q2360 : f 36 → f 38 → f 40 → False := fun u36 u38 u40 => p2360 u36 u38 u40
    have q2619 : f 42 → f 43 → f 44 → False := fun u42 u43 u44 => p2619 h12 u42 u43 u44
    have q2620 : f 42 → f 43 → f 44 → f 108 → False := fun u42 u43 u44 u108 => p2620 u42 u43 u44 u108
    have q2633 : f 42 → f 44 → f 48 → False := fun u42 u44 u48 => p2633 h12 u42 u44 u48
    have q2636 : f 36 → f 42 → f 44 → False := fun u36 u42 u44 => p2636 h12 u36 u42 u44
    have q2637 : f 36 → f 42 → f 44 → f 108 → False := fun u36 u42 u44 u108 => p2637 u36 u42 u44 u108
    have q4496 : f 68 → f 70 → False := fun u68 u70 => p4496 u68 u70
    have q4757 : ¬f 78 → ¬f 79 → ¬f 93 → ¬f 109 → False := fun u78 u79 u93 u109 => p4757 h69 h73 u78 u79 u93 u109
    have q4986 : ¬f 18 → f 82 → False := fun u18 u82 => p4986 u18 h66 h81 u82 h84 h90 h114
    have q5173 : ¬f 22 → ¬f 70 → ¬f 82 → f 86 → ¬f 94 → ¬f 118 → False := fun u22 u70 u82 u86 u94 u118 => p5173 u22 u70 u82 u86 h88 u94 u118
    have q5500 : f 93 → f 94 → False := fun u93 u94 => p5500 u93 u94 h96 h126
    have q5517 : f 86 → f 94 → False := fun u86 u94 => p5517 u86 u94 h96 h126
    have q5519 : f 78 → f 94 → False := fun u78 u94 => p5519 u78 u94 h96 h126
    have q5541 : f 87 → f 93 → f 95 → False := fun u87 u93 u95 => p5541 u87 u93 u95 h96
    have q5549 : f 79 → f 87 → f 95 → False := fun u79 u87 u95 => p5549 u79 u87 u95 h96
    have q5620 : ¬f 94 → ¬f 95 → False := fun u94 u95 => p5620 h32 h80 h88 u94 u95 h96 h128
    have q5813 : ¬f 36 → f 100 → ¬f 108 → ¬f 116 → False := fun u36 u100 u108 u116 => p5813 u36 h98 h99 u100 h104 u108 u116
    have q5814 : ¬f 68 → f 100 → ¬f 108 → ¬f 116 → False := fun u68 u100 u108 u116 => p5814 u68 h98 h99 u100 h104 u108 u116
    have q5906 : ¬f 38 → f 102 → ¬f 110 → ¬f 118 → False := fun u38 u102 u110 u118 => p5906 u38 h98 h101 u102 h104 u110 u118
    have q6087 : ¬f 42 → f 106 → ¬f 108 → ¬f 110 → ¬f 122 → False := fun u42 u106 u108 u110 u122 => p6087 u42 h98 h105 u106 u108 u110 u122
    have q6143 : f 107 → f 108 → False := fun u107 u108 => p6143 u107 u108 h112 h124
    have q6150 : f 44 → f 107 → f 108 → False := fun u44 u107 u108 => p6150 u44 u107 u108 h124
    have q6153 : f 106 → f 108 → False := fun u106 u108 => p6153 u106 u108 h112 h124
    have q6162 : f 100 → f 108 → False := fun u100 u108 => p6162 u100 u108 h112 h124
    have q6169 : f 44 → f 100 → f 108 → False := fun u44 u100 u108 => p6169 u44 u100 u108 h124
    have q6227 : f 109 → f 110 → False := fun u109 u110 => p6227 u109 u110 h112 h126
    have q6241 : f 106 → f 110 → False := fun u106 u110 => p6241 u106 u110 h112 h126
    have q6244 : f 102 → f 110 → False := fun u102 u110 => p6244 u102 u110 h112 h126
    have q6247 : f 78 → f 110 → False := fun u78 u110 => p6247 u78 u110 h112 h126
    have q6268 : f 107 → f 109 → f 111 → False := fun u107 u109 u111 => p6268 u107 u109 u111 h112
    have q6275 : f 79 → f 107 → f 111 → False := fun u79 u107 u111 => p6275 u79 u107 u111 h112
    have q6346 : ¬f 48 → ¬f 108 → ¬f 110 → False := fun u48 u108 u110 => p6346 u48 h80 h104 u108 u110 h112 h128
    have q6347 : ¬f 48 → ¬f 108 → ¬f 111 → False := fun u48 u108 u111 => p6347 u48 h80 h104 u108 u111 h112 h128
    have q6351 : ¬f 48 → ¬f 108 → ¬f 110 → ¬f 111 → False := fun u48 u108 u110 u111 => p6351 u48 h104 u108 u110 u111 h112 h128
    have q6516 : f 100 → f 116 → False := fun u100 u116 => p6516 u100 u116 h120 h124
    have q6598 : f 102 → f 118 → False := fun u102 u118 => p6598 u102 u118 h120 h126
    have q6599 : f 86 → f 118 → False := fun u86 u118 => p6599 u86 u118 h120 h126
    have q6768 : f 106 → f 122 → False := fun u106 u122 => p6768 u106 u122 h124 h126
    have q17240 : ¬f 22 → ¬f 86 → False := fun u22 u86 => p17240 u22 u86 h97
    have q17255 : ¬f 23 → ¬f 87 → False := fun u23 u87 => p17255 u23 u87 h97
    have q17306 : ¬f 36 → ¬f 100 → False := fun u36 u100 => p17306 u36 h97 u100
    have q17308 : ¬f 38 → ¬f 102 → False := fun u38 u102 => p17308 u38 h97 u102
    have q17312 : ¬f 42 → ¬f 106 → False := fun u42 u106 => p17312 u42 h97 u106
    have q17314 : ¬f 43 → ¬f 107 → False := fun u43 u107 => p17314 u43 h97 u107
    have q17328 : ¬f 36 → ¬f 43 → ¬f 100 → ¬f 107 → False := fun u36 u43 u100 u107 => p17328 u36 u43 u100 u107
    have q57419 : f 23 → ¬f 148 → False := fun u23 u148 => q1127 (fun tmp => q1035 tmp u23) u148
    have q60604 : ¬f 78 → ¬f 79 → ¬f 93 → f 107 → f 111 → False := fun u78 u79 u93 u107 u111 => q4757 u78 u79 u93 (fun tmp => q6268 u107 tmp u111)
    have q96949 : ¬f 7 → ¬f 19 → f 23 → ¬f 31 → ¬f 87 → f 148 → False := fun u7 u19 u23 u31 u87 u148 => q1304 u7 u19 u23 u31 u87 (fun tmp => q1325 u148 tmp)
    have q100686 : f 36 → f 38 → ¬f 40 → f 42 → ¬f 44 → ¬f 100 → ¬f 164 → False := fun u36 u38 u40 u42 u44 u100 u164 => q2110 (fun tmp => q1953 tmp u36 u38 u42) u36 u40 u44 u100 u164
    have q112234 : ¬f 16 → f 42 → ¬f 44 → ¬f 140 → False := fun u16 u42 u44 u140 => q668 (fun tmp => q542 tmp u42) u16 u44 u140
    have q112235 : ¬f 16 → f 42 → f 48 → ¬f 140 → False := fun u16 u42 u48 u140 => q112234 u16 u42 (fun tmp => q2633 u42 tmp u48) u140
    have q112236 : f 42 → f 48 → ¬f 140 → False := fun u42 u48 u140 => q112235 (fun tmp => q879 tmp u48) u42 u48 u140
    have q112740 : f 36 → f 38 → f 42 → ¬f 44 → ¬f 100 → ¬f 164 → False := fun u36 u38 u42 u44 u100 u164 => q100686 u36 u38 (fun tmp => q2360 u36 u38 tmp) u42 u44 u100 u164
    have q115883 : ¬f 78 → f 87 → ¬f 93 → f 95 → ¬f 109 → False := fun u78 u87 u93 u95 u109 => q4757 u78 (fun tmp => q5549 tmp u87 u95) u93 u109
    have q115884 : ¬f 78 → f 87 → f 95 → ¬f 109 → False := fun u78 u87 u95 u109 => q115883 u78 u87 (fun tmp => q5541 u87 tmp u95) u95 u109
    have q118900 : ¬f 36 → ¬f 108 → ¬f 116 → False := fun u36 u108 u116 => q17306 u36 (fun tmp => q5813 u36 tmp u108 u116)
    have q125993 : ¬f 42 → f 106 → ¬f 108 → ¬f 110 → False := fun u42 u106 u108 u110 => q6087 u42 u106 u108 u110 (fun tmp => q6768 u106 tmp)
    have q126005 : ¬f 42 → f 106 → ¬f 110 → False := fun u42 u106 u110 => q125993 u42 u106 (fun tmp => q6153 u106 tmp) u110
    have q126007 : ¬f 42 → ¬f 110 → False := fun u42 u110 => q17312 u42 (fun tmp => q126005 u42 tmp u110)
    have q127862 : ¬f 42 → f 106 → False := fun u42 u106 => q126007 u42 (fun tmp => q6241 u106 tmp)
    have q127863 : ¬f 42 → False := fun u42 => q17312 u42 (fun tmp => q127862 u42 tmp)
    have q135013 : ¬f 38 → ¬f 110 → ¬f 118 → False := fun u38 u110 u118 => q17308 u38 (fun tmp => q5906 u38 tmp u110 u118)
    have q140456 : ¬f 7 → ¬f 19 → f 23 → ¬f 31 → ¬f 87 → False := fun u7 u19 u23 u31 u87 => q57419 u23 (fun tmp => q96949 u7 u19 u23 u31 u87 tmp)
    have q140457 : ¬f 7 → f 23 → ¬f 31 → ¬f 87 → False := fun u7 u23 u31 u87 => q140456 u7 (fun tmp => q1035 tmp u23) u23 u31 u87
    have q145239 : f 22 → ¬f 148 → False := fun u22 u148 => q1126 (fun tmp => q985 tmp u22) u148
    have q155335 : ¬f 36 → f 100 → ¬f 108 → False := fun u36 u100 u108 => q118900 u36 u108 (fun tmp => q6516 u100 tmp)
    have q155336 : ¬f 36 → ¬f 108 → False := fun u36 u108 => q17306 u36 (fun tmp => q155335 u36 tmp u108)
    have q161140 : f 82 → False := fun u82 => q4986 (fun tmp => q991 tmp u82) u82
    have q187512 : ¬f 22 → ¬f 70 → ¬f 82 → f 86 → ¬f 94 → False := fun u22 u70 u82 u86 u94 => q5173 u22 u70 u82 u86 u94 (fun tmp => q6599 u86 tmp)
    have q191425 : ¬f 38 → f 102 → ¬f 118 → False := fun u38 u102 u118 => q135013 u38 (fun tmp => q6244 u102 tmp) u118
    have q191426 : ¬f 38 → ¬f 118 → False := fun u38 u118 => q17308 u38 (fun tmp => q191425 u38 tmp u118)
    have q195266 : f 38 → f 42 → ¬f 44 → ¬f 100 → ¬f 164 → False := fun u38 u42 u44 u100 u164 => q17306 (fun tmp => q112740 tmp u38 u42 u44 u100 u164) u100
    have q213937 : ¬f 79 → ¬f 93 → f 94 → f 107 → f 111 → False := fun u79 u93 u94 u107 u111 => q60604 (fun tmp => q5519 tmp u94) u79 u93 u107 u111
    have q213938 : ¬f 79 → f 94 → f 107 → f 111 → False := fun u79 u94 u107 u111 => q213937 u79 (fun tmp => q5500 tmp u94) u94 u107 u111
    have q213939 : ¬f 48 → ¬f 79 → f 94 → f 107 → ¬f 108 → False := fun u48 u79 u94 u107 u108 => q6347 u48 u108 (fun tmp => q213938 u79 u94 u107 tmp)
    have q213940 : ¬f 48 → ¬f 79 → ¬f 95 → f 107 → ¬f 108 → False := fun u48 u79 u95 u107 u108 => q5620 (fun tmp => q213939 u48 u79 tmp u107 u108) u95
    have q214837 : ¬f 48 → f 79 → f 107 → ¬f 108 → False := fun u48 u79 u107 u108 => q6347 u48 u108 (fun tmp => q6275 u79 u107 tmp)
    have q214838 : ¬f 48 → ¬f 95 → f 107 → ¬f 108 → False := fun u48 u95 u107 u108 => q213940 u48 (fun tmp => q214837 u48 tmp u107 u108) u95 u107 u108
    have q219846 : ¬f 48 → ¬f 78 → f 87 → f 107 → ¬f 108 → ¬f 109 → False := fun u48 u78 u87 u107 u108 u109 => q214838 u48 (fun tmp => q115884 u78 u87 tmp u109) u107 u108
    have q228936 : ¬f 10 → f 43 → ¬f 44 → ¬f 140 → False := fun u10 u43 u44 u140 => q670 u10 (fun tmp => q588 tmp u43) u44 u140
    have q228973 : ¬f 10 → f 42 → f 43 → ¬f 140 → False := fun u10 u42 u43 u140 => q228936 u10 u43 (fun tmp => q2619 u42 u43 tmp) u140
    have q228974 : f 42 → f 43 → ¬f 140 → False := fun u42 u43 u140 => q228973 (fun tmp => q542 tmp u42) u42 u43 u140
    have q254139 : ¬f 48 → ¬f 108 → f 109 → ¬f 111 → False := fun u48 u108 u109 u111 => q6351 u48 u108 (fun tmp => q6227 u109 tmp) u111
    have q254140 : ¬f 48 → f 107 → ¬f 108 → f 109 → False := fun u48 u107 u108 u109 => q254139 u48 u108 u109 (fun tmp => q6268 u107 u109 tmp)
    have q256153 : ¬f 7 → f 23 → ¬f 87 → False := fun u7 u23 u87 => q140457 u7 u23 (fun tmp => q1773 u23 tmp) u87
    have q286120 : ¬f 48 → f 87 → f 107 → ¬f 108 → ¬f 109 → f 110 → False := fun u48 u87 u107 u108 u109 u110 => q219846 u48 (fun tmp => q6247 tmp u110) u87 u107 u108 u109
    have q286160 : ¬f 48 → f 87 → f 107 → ¬f 108 → ¬f 109 → False := fun u48 u87 u107 u108 u109 => q6346 u48 u108 (fun tmp => q286120 u48 u87 u107 u108 u109 tmp)
    have q286162 : ¬f 48 → f 87 → f 107 → ¬f 108 → False := fun u48 u87 u107 u108 => q286160 u48 u87 u107 u108 (fun tmp => q254140 u48 u107 u108 tmp)
    have q347073 : ¬f 22 → ¬f 70 → ¬f 82 → f 86 → False := fun u22 u70 u82 u86 => q187512 u22 u70 u82 u86 (fun tmp => q5517 u86 tmp)
    have q508761 : ¬f 36 → ¬f 43 → f 44 → ¬f 100 → f 108 → False := fun u36 u43 u44 u100 u108 => q17328 u36 u43 u100 (fun tmp => q6150 u44 tmp u108)
    have q508762 : ¬f 36 → ¬f 43 → f 44 → f 108 → False := fun u36 u43 u44 u108 => q508761 u36 u43 u44 (fun tmp => q6169 u44 tmp u108) u108
    have q508763 : f 42 → ¬f 43 → f 44 → f 108 → False := fun u42 u43 u44 u108 => q508762 (fun tmp => q2637 tmp u42 u44 u108) u43 u44 u108
    have q508764 : f 42 → f 44 → f 108 → False := fun u42 u44 u108 => q508763 u42 (fun tmp => q2620 u42 tmp u44 u108) u44 u108
    have q516115 : ¬f 38 → f 102 → False := fun u38 u102 => q191426 u38 (fun tmp => q6598 u102 tmp)
    have q516612 : ¬f 38 → False := fun u38 => q17308 u38 (fun tmp => q516115 u38 tmp)
    have q571107 : f 48 → ¬f 140 → False := fun u48 u140 => q127863 (fun tmp => q112236 tmp u48 u140)
    have q571770 : f 42 → f 44 → ¬f 108 → False := fun u42 u44 u108 => q155336 (fun tmp => q2636 tmp u42 u44) u108
    have q571771 : f 42 → f 44 → False := fun u42 u44 => q571770 u42 u44 (fun tmp => q508764 u42 u44 tmp)
    have q571772 : f 44 → False := fun u44 => q127863 (fun tmp => q571771 tmp u44)
    have q572260 : f 38 → ¬f 44 → ¬f 100 → ¬f 164 → False := fun u38 u44 u100 u164 => q127863 (fun tmp => q195266 u38 tmp u44 u100 u164)
    have q583715 : ¬f 7 → ¬f 87 → False := fun u7 u87 => q17255 (fun tmp => q256153 u7 tmp u87) u87
    have q583716 : ¬f 7 → ¬f 48 → f 107 → ¬f 108 → False := fun u7 u48 u107 u108 => q583715 u7 (fun tmp => q286162 u48 tmp u107 u108)
    have q583717 : ¬f 7 → ¬f 48 → f 107 → False := fun u7 u48 u107 => q583716 u7 u48 u107 (fun tmp => q6143 u107 tmp)
    have q583718 : f 16 → ¬f 48 → f 107 → False := fun u16 u48 u107 => q583717 (fun tmp => q419 tmp u16) u48 u107
    have q583719 : f 16 → ¬f 43 → ¬f 48 → False := fun u16 u43 u48 => q17314 u43 (fun tmp => q583718 u16 u48 tmp)
    have q583720 : ¬f 10 → ¬f 43 → ¬f 44 → ¬f 48 → ¬f 140 → False := fun u10 u43 u44 u48 u140 => q668 u10 (fun tmp => q583719 tmp u43 u48) u44 u140
    have q583721 : ¬f 10 → f 42 → ¬f 44 → ¬f 48 → ¬f 140 → False := fun u10 u42 u44 u48 u140 => q583720 u10 (fun tmp => q228974 u42 tmp u140) u44 u48 u140
    have q583722 : ¬f 10 → f 42 → ¬f 44 → ¬f 140 → False := fun u10 u42 u44 u140 => q583721 u10 u42 u44 (fun tmp => q571107 tmp u140) u140
    have q583732 : f 42 → ¬f 44 → ¬f 140 → False := fun u42 u44 u140 => q583722 (fun tmp => q542 tmp u42) u42 u44 u140
    have q583735 : ¬f 44 → ¬f 140 → False := fun u44 u140 => q127863 (fun tmp => q583732 tmp u44 u140)
    have q583738 : ¬f 140 → False := fun u140 => q583735 (fun tmp => q571772 tmp) u140
    have q583742 : f 70 → f 100 → ¬f 108 → ¬f 116 → False := fun u70 u100 u108 u116 => q5814 (fun tmp => q4496 tmp u70) u100 u108 u116
    have q583743 : f 70 → f 100 → ¬f 108 → False := fun u70 u100 u108 => q583742 u70 u100 u108 (fun tmp => q6516 u100 tmp)
    have q583744 : f 70 → f 100 → False := fun u70 u100 => q583743 u70 u100 (fun tmp => q6162 u100 tmp)
    have q583745 : ¬f 22 → ¬f 82 → f 86 → f 100 → False := fun u22 u82 u86 u100 => q347073 u22 (fun tmp => q583744 tmp u100) u82 u86
    have q583746 : ¬f 22 → ¬f 82 → f 100 → False := fun u22 u82 u100 => q17240 u22 (fun tmp => q583745 u22 u82 tmp u100)
    have q583747 : ¬f 22 → f 38 → ¬f 44 → ¬f 82 → ¬f 164 → False := fun u22 u38 u44 u82 u164 => q572260 u38 u44 (fun tmp => q583746 u22 u82 tmp) u164
    have q583748 : f 38 → ¬f 44 → ¬f 82 → ¬f 148 → ¬f 164 → False := fun u38 u44 u82 u148 u164 => q583747 (fun tmp => q145239 tmp u148) u38 u44 u82 u164
    have q583749 : f 38 → ¬f 44 → ¬f 82 → f 140 → ¬f 148 → False := fun u38 u44 u82 u140 u148 => q583748 u38 u44 u82 u148 (fun tmp => q2128 u140 tmp)
    have q583750 : f 38 → ¬f 44 → ¬f 82 → f 140 → False := fun u38 u44 u82 u140 => q583749 u38 u44 u82 u140 (fun tmp => q1144 u140 tmp)
    have q583751 : f 38 → ¬f 44 → ¬f 82 → False := fun u38 u44 u82 => q583738 (fun tmp => q583750 u38 u44 u82 tmp)
    have q583753 : ¬f 44 → ¬f 82 → False := fun u44 u82 => q516612 (fun tmp => q583751 tmp u44 u82)
    have q583755 : ¬f 82 → False := fun u82 => q583753 (fun tmp => q571772 tmp) u82
    have q583762 : False := q583755 (fun tmp => q161140 tmp)
    exact q583762
  dsimp only
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl
  · exact p602659
  · exact p601410
  · exact p583766
