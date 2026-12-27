import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have p365 : (f 7 → f 23 → f 39 → False) := fun t7 t23 t39 => upper 7 8 23 39 (by decide) t7 (basePin 7 (by simp) (by decide)) t23 t39
  have p398 : (f 7 → f 71 → False) := by
    intro h1 h3
    have h0 : f 8 := basePin 7 (by simp) (by decide)
    have h2 : f 72 := alt 7 (by simp) (by decide)
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=6 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=6 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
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
  have p435 : (f 4 → f 16 → False) := fun t4 t16 => upper 8 4 16 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t16 (alt 7 (by simp) (by decide))
  have p542 : (f 10 → f 12 → f 26 → f 42 → False) := fun t10 t12 t26 t42 => upper 10 12 26 42 (by decide) t10 t12 t26 t42
  have p588 : (f 11 → f 12 → f 27 → f 43 → False) := fun t11 t12 t27 t43 => upper 11 12 27 43 (by decide) t11 t12 t27 t43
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
  have p669 : (¬f 4 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False) := by
    intro n4 n11 n12 n16 n28 n44 n76 n140
    have r := n12
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n140 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n140 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (9 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (11 ^^^ q.val) = true →
            q.val=3 ∨ q.val=10 ∨ q.val=15 ∨ q.val=27 ∨ q.val=43 ∨ q.val=9 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n11 ⟨j,t,sj⟩).elim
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
  have p671 : (¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False) := by
    intro n10 n11 n12 n16 n28 n44 n76 n140
    have r := n12
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n140 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n140 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (3 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (11 ^^^ q.val) = true →
            q.val=9 ∨ q.val=10 ∨ q.val=15 ∨ q.val=27 ∨ q.val=43 ∨ q.val=3 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n10 ⟨j,t,sj⟩).elim
        · exact (n11 ⟨j,t,sj⟩).elim
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n76 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p878 : (f 12 → f 16 → f 32 → False) := fun t12 t16 t32 => upper 16 8 12 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t32
  have p1035 : (f 19 → f 20 → f 23 → f 27 → False) := fun t19 t20 t23 t27 => upper 19 20 23 27 (by decide) t19 t20 t23 t27
  have p1057 : (f 19 → f 23 → f 27 → f 83 → False) := fun t19 t23 t27 t83 => upper 19 23 27 83 (by decide) t19 t23 t27 t83
  have p1245 : (¬f 6 → ¬f 18 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False) := by
    intro n6 n18 n22 n24 n30 n54 n86 n150
    have r := n22
    change ∃ i, (z i).2.val=21 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n150 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n150 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (20 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (21 ^^^ q.val) = true →
            q.val=5 ∨ q.val=17 ∨ q.val=23 ∨ q.val=29 ∨ q.val=53 ∨ q.val=20 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n6 ⟨j,t,sj⟩).elim
        · exact (n18 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n30 ⟨j,t,sj⟩).elim
        · exact (n54 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n86 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p1263 : (f 140 → f 150 → False) := exclude 11 21 (by decide +kernel)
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
  have p1333 : (f 20 → f 23 → f 24 → False) := fun t20 t23 t24 => upper 24 8 20 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t23
  have p1570 : (f 12 → f 26 → f 27 → f 28 → False) := fun t12 t26 t27 t28 => upper 28 12 26 27 (by decide) t28 t12 t26 t27
  have p1574 : (f 12 → f 27 → f 28 → f 32 → False) := fun t12 t27 t28 t32 => upper 28 12 27 32 (by decide) t28 t12 t27 t32
  have p1855 : (f 140 → f 160 → False) := exclude 11 31 (by decide +kernel)
  have p1953 : (f 34 → f 36 → f 38 → f 42 → False) := fun t34 t36 t38 t42 => upper 34 36 38 42 (by decide) t34 t36 t38 t42
  have p2114 : (¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 100 → ¬f 164 → False) := by
    intro n4 n34 n35 n36 n40 n44 n100 n164
    have r := n36
    change ∃ i, (z i).2.val=35 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n164 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n164 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (51 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (35 ^^^ q.val) = true →
            q.val=3 ∨ q.val=33 ∨ q.val=34 ∨ q.val=39 ∨ q.val=43 ∨ q.val=51 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n34 ⟨j,t,sj⟩).elim
        · exact (n35 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n100 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p2128 : (f 140 → f 164 → False) := exclude 11 35 (by decide +kernel)
  have p2619 : (f 12 → f 42 → f 43 → f 44 → False) := fun t12 t42 t43 t44 => upper 44 12 42 43 (by decide) t44 t12 t42 t43
  have p3401 : (f 23 → f 39 → f 55 → f 56 → False) := fun t23 t39 t55 t56 => upper 55 23 39 56 (by decide) t55 t23 t39 t56
  have p4135 : (f 66 → f 97 → False) := fun t66 t97 => upper 65 1 66 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t66 t97
  have p4145 : (f 67 → f 97 → False) := fun t67 t97 => upper 65 1 67 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t97
  have p4162 : (¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 81 → ¬f 97 → False) := by
    intro n66 n67 n69 n73 n81 n97
    have n65 := alt 0 (by simp) (by decide)
    have r := n65
    change ∃ i, (z i).2.val=0 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (0 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (0 ^^^ q.val) = true →
            q.val=1 ∨ q.val=2 ∨ q.val=4 ∨ q.val=8 ∨ q.val=16 ∨ q.val=32 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n66 ⟨j,t,sj⟩).elim
        · exact (n67 ⟨j,t,sj⟩).elim
        · exact (n69 ⟨j,t,sj⟩).elim
        · exact (n73 ⟨j,t,sj⟩).elim
        · exact (n81 ⟨j,t,sj⟩).elim
        · exact (n97 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p4310 : (f 68 → f 84 → f 100 → False) := fun t68 t84 t100 => upper 68 72 84 100 (by decide) t68 (alt 7 (by simp) (by decide)) t84 t100
  have p4402 : (f 70 → f 78 → f 102 → False) := fun t70 t78 t102 => upper 70 72 78 102 (by decide) t70 (alt 7 (by simp) (by decide)) t78 t102
  have p4404 : (f 70 → f 86 → f 102 → False) := fun t70 t86 t102 => upper 70 72 86 102 (by decide) t70 (alt 7 (by simp) (by decide)) t86 t102
  have p4508 : (f 68 → f 104 → False) := fun t68 t104 => upper 72 8 68 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t104
  have p4776 : (f 78 → f 94 → f 110 → False) := fun t78 t94 t110 => upper 78 77 94 110 (by decide) t78 (alt 12 (by simp) (by decide)) t94 t110
  have p4828 : (f 71 → f 79 → f 95 → False) := fun t71 t79 t95 => upper 79 71 77 95 (by decide) t79 t71 (alt 12 (by simp) (by decide)) t95
  have p4831 : (f 79 → f 95 → f 111 → False) := fun t79 t95 t111 => upper 79 77 95 111 (by decide) t79 (alt 12 (by simp) (by decide)) t95 t111
  have p4885 : (f 80 → f 96 → f 112 → False) := fun t80 t96 t112 => upper 80 72 96 112 (by decide) t80 (alt 7 (by simp) (by decide)) t96 t112
  have p5032 : (¬f 19 → ¬f 67 → ¬f 81 → f 83 → ¬f 87 → ¬f 91 → ¬f 115 → False) := by
    intro n19 n67 n81 n83 n87 n91 n115
    have r := n83
    change ∃ i, (z i).2.val=18 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (19 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (18 ^^^ q.val) = true →
            q.val=2 ∨ q.val=16 ∨ q.val=22 ∨ q.val=26 ∨ q.val=50 ∨ q.val=19 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n67 ⟨j,t,sj⟩).elim
        · exact (n81 ⟨j,t,sj⟩).elim
        · exact (n87 ⟨j,t,sj⟩).elim
        · exact (n91 ⟨j,t,sj⟩).elim
        · exact (n115 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n19 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5081 : (¬f 20 → ¬f 68 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False) := by
    intro n20 n68 n83 n84 n88 n92 n116
    have r := n84
    change ∃ i, (z i).2.val=19 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (17 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (19 ^^^ q.val) = true →
            q.val=3 ∨ q.val=18 ∨ q.val=23 ∨ q.val=27 ∨ q.val=51 ∨ q.val=17 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n68 ⟨j,t,sj⟩).elim
        · exact (n83 ⟨j,t,sj⟩).elim
        · exact (n88 ⟨j,t,sj⟩).elim
        · exact (n92 ⟨j,t,sj⟩).elim
        · exact (n116 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n20 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5237 : (f 87 → f 88 → f 96 → False) := fun t87 t88 t96 => upper 88 72 87 96 (by decide) t88 (alt 7 (by simp) (by decide)) t87 t96
  have p5247 : (f 86 → f 88 → f 96 → False) := fun t86 t88 t96 => upper 88 72 86 96 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t96
  have p5256 : (f 84 → f 88 → f 120 → False) := fun t84 t88 t120 => upper 88 72 84 120 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t120
  have p5454 : (f 93 → f 94 → f 95 → False) := fun t93 t94 t95 => upper 93 77 94 95 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t95
  have p5533 : (¬f 30 → ¬f 78 → ¬f 86 → ¬f 90 → ¬f 93 → f 94 → ¬f 126 → False) := by
    intro n30 n78 n86 n90 n93 n94 n126
    have r := n94
    change ∃ i, (z i).2.val=29 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (31 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (29 ^^^ q.val) = true →
            q.val=13 ∨ q.val=21 ∨ q.val=25 ∨ q.val=28 ∨ q.val=61 ∨ q.val=31 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n78 ⟨j,t,sj⟩).elim
        · exact (n86 ⟨j,t,sj⟩).elim
        · exact (n90 ⟨j,t,sj⟩).elim
        · exact (n93 ⟨j,t,sj⟩).elim
        · exact (n126 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n30 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5547 : (f 91 → f 95 → f 96 → f 127 → False) := fun t91 t95 t96 t127 => upper 95 91 96 127 (by decide) t95 t91 t96 t127
  have p5550 : (f 87 → f 95 → f 96 → f 127 → False) := fun t87 t95 t96 t127 => upper 95 87 96 127 (by decide) t95 t87 t96 t127
  have p5554 : (f 31 → f 95 → f 96 → f 127 → False) := fun t31 t95 t96 t127 => upper 95 31 96 127 (by decide) t95 t31 t96 t127
  have p5618 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → f 96 → ¬f 128 → False) := by
    intro n32 n80 n88 n92 n94 n96 n128
    have r := n96
    change ∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (30 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (31 ^^^ q.val) = true →
            q.val=15 ∨ q.val=23 ∨ q.val=27 ∨ q.val=29 ∨ q.val=63 ∨ q.val=30 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n80 ⟨j,t,sj⟩).elim
        · exact (n88 ⟨j,t,sj⟩).elim
        · exact (n92 ⟨j,t,sj⟩).elim
        · exact (n94 ⟨j,t,sj⟩).elim
        · exact (n128 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n32 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5619 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 95 → f 96 → ¬f 128 → False) := by
    intro n32 n80 n88 n92 n95 n96 n128
    have r := n96
    change ∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (29 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (31 ^^^ q.val) = true →
            q.val=15 ∨ q.val=23 ∨ q.val=27 ∨ q.val=30 ∨ q.val=63 ∨ q.val=29 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n80 ⟨j,t,sj⟩).elim
        · exact (n88 ⟨j,t,sj⟩).elim
        · exact (n92 ⟨j,t,sj⟩).elim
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
  have p5904 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 118 → False) := by
    intro n38 n70 n98 n101 n102 n104 n118
    have r := n102
    change ∃ i, (z i).2.val=37 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (45 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (37 ^^^ q.val) = true →
            q.val=5 ∨ q.val=33 ∨ q.val=36 ∨ q.val=39 ∨ q.val=53 ∨ q.val=45 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n70 ⟨j,t,sj⟩).elim
        · exact (n98 ⟨j,t,sj⟩).elim
        · exact (n101 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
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
  have p5949 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 119 → False) := by
    intro n39 n71 n99 n101 n103 n104 n119
    have r := n103
    change ∃ i, (z i).2.val=38 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (46 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (38 ^^^ q.val) = true →
            q.val=6 ∨ q.val=34 ∨ q.val=36 ∨ q.val=39 ∨ q.val=54 ∨ q.val=46 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n71 ⟨j,t,sj⟩).elim
        · exact (n99 ⟨j,t,sj⟩).elim
        · exact (n101 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
        · exact (n119 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n39 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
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
  have p5968 : (f 103 → f 104 → f 120 → False) := fun t103 t104 t120 => upper 104 72 103 120 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t120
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
  have p6376 : (f 97 → f 115 → False) := fun t97 t115 => upper 113 49 97 115 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t115
  have p6519 : (f 84 → f 100 → f 116 → f 120 → False) := fun t84 t100 t116 t120 => upper 116 84 100 120 (by decide) t116 t84 t100 t120
  have p6601 : (f 86 → f 102 → f 118 → f 120 → False) := fun t86 t102 t118 t120 => upper 118 86 102 120 (by decide) t118 t86 t102 t120
  have p6631 : (f 103 → f 119 → f 120 → f 127 → False) := fun t103 t119 t120 t127 => upper 119 103 120 127 (by decide) t119 t103 t120 t127
  have p6633 : (f 55 → f 119 → f 120 → f 127 → False) := fun t55 t119 t120 t127 => upper 119 55 120 127 (by decide) t119 t55 t120 t127
  have p6701 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 119 → f 120 → ¬f 128 → False) := by
    intro n56 n88 n104 n116 n119 n120 n128
    have r := n120
    change ∃ i, (z i).2.val=55 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (53 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (55 ^^^ q.val) = true →
            q.val=23 ∨ q.val=39 ∨ q.val=51 ∨ q.val=54 ∨ q.val=63 ∨ q.val=53 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n88 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
        · exact (n116 ⟨j,t,sj⟩).elim
        · exact (n119 ⟨j,t,sj⟩).elim
        · exact (n128 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n56 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p7014 : (f 96 → f 124 → f 127 → f 128 → False) := fun t96 t124 t127 t128 => upper 128 96 124 127 (by decide) t128 t96 t124 t127
  have p7016 : (f 112 → f 120 → f 127 → f 128 → False) := fun t112 t120 t127 t128 => upper 128 112 120 127 (by decide) t128 t112 t120 t127
  have p7035 : (f 96 → f 112 → f 124 → f 128 → False) := fun t96 t112 t124 t128 => upper 128 96 112 124 (by decide) t128 t96 t112 t124
  have p17066 : (¬f 23 → f 69 → ¬f 87 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 4 22 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 22 (by decide) lo hi)
  have p17131 : (¬f 23 → f 73 → ¬f 87 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 8 22 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 22 (by decide) lo hi)
  have p17187 : (¬f 23 → f 81 → ¬f 87 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 16 22 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 22 (by decide) lo hi)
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
  have p17255 : (¬f 23 → ¬f 87 → f 97 → False) := by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 22 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 22 (by decide) lo hi)
  have p17282 : (¬f 27 → ¬f 91 → f 97 → False) := by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 26 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 26 (by decide) lo hi)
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
  have p54551 : (¬f 38 → f 86 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 118 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5904 u0 (fun tmp => p4404 tmp u1 u4) u2 u3 u4 u5 u6
  have p66070 : (¬f 20 → ¬f 68 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → f 100 → f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5081 u0 u1 u2 u3 u4 u5 (fun tmp => p6519 u3 u6 tmp u7)
  have p66071 : (¬f 20 → ¬f 68 → ¬f 83 → f 84 → ¬f 92 → f 100 → f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p66070 u0 u1 u2 u3 (fun tmp => p5256 u3 tmp u6) u4 u5 u6
  have p67351 : (¬f 32 → ¬f 80 → ¬f 88 → f 91 → ¬f 92 → f 96 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5619 u0 u1 u2 u4 (fun tmp => p5547 u3 tmp u5 u6) u5 u7
  have p69697 : (¬f 23 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 81 → ¬f 87 → ¬f 97 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p4162 u1 u2 u3 (fun tmp => p17131 u0 tmp u5) u4 u6
  have p69698 : (¬f 23 → ¬f 66 → ¬f 67 → ¬f 81 → ¬f 87 → ¬f 97 → False) := fun u0 u1 u2 u3 u4 u5 => p69697 u0 u1 u2 (fun tmp => p17066 u0 tmp u4) u3 u4 u5
  have p69699 : (¬f 23 → ¬f 66 → ¬f 67 → ¬f 81 → ¬f 87 → False) := fun u0 u1 u2 u3 u4 => p69698 u0 u1 u2 u3 u4 (fun tmp => p17255 u0 u4 tmp)
  have p94923 : (¬f 23 → ¬f 66 → ¬f 67 → ¬f 87 → False) := fun u0 u1 u2 u3 => p69699 u0 u1 u2 (fun tmp => p17187 u0 tmp u3) u3
  have p95429 : (¬f 6 → ¬f 18 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p1245 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p1263 u7 tmp)
  have p95430 : (¬f 4 → ¬f 6 → ¬f 10 → f 12 → ¬f 16 → ¬f 18 → f 22 → ¬f 24 → ¬f 28 → ¬f 30 → ¬f 44 → ¬f 54 → ¬f 76 → ¬f 86 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p668 u0 u2 u3 u4 u8 u10 u12 (fun tmp => p95429 u1 u5 u6 u7 u9 u11 u13 tmp)
  have p98651 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → f 93 → f 95 → f 96 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5618 u0 u1 u2 u3 (fun tmp => p5454 u4 tmp u5) u6 u7
  have p98652 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → f 93 → f 96 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5619 u0 u1 u2 u3 (fun tmp => p98651 u0 u1 u2 u3 u4 tmp u5 u6) u5 u6
  have p105258 : (¬f 19 → f 23 → ¬f 24 → ¬f 31 → f 39 → ¬f 55 → ¬f 87 → ¬f 151 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p1304 (fun tmp => p365 tmp u1 u4) u0 u1 u2 u3 u5 u6 u7
  have p112413 : (¬f 56 → ¬f 88 → ¬f 104 → f 112 → ¬f 116 → ¬f 119 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6701 u0 u1 u2 u4 u5 u6 (fun tmp => p7016 u3 u6 u7 tmp)
  have p117222 : (¬f 36 → f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 108 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5813 u0 u2 u3 u4 (fun tmp => p4508 u1 tmp) u5 u6
  have p117223 : (¬f 36 → ¬f 98 → ¬f 99 → f 100 → ¬f 108 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 => p5810 u0 (fun tmp => p117222 u0 tmp u1 u2 u3 u4 u5) u1 u2 u3 u4 u5
  have p117767 : (¬f 39 → ¬f 71 → f 97 → ¬f 99 → ¬f 101 → ¬f 104 → ¬f 111 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p17310 u0 u2 (fun tmp => p5950 u0 u1 u3 u4 tmp u5 u6)
  have p123086 : (f 23 → f 27 → ¬f 67 → ¬f 81 → f 83 → ¬f 87 → ¬f 91 → ¬f 115 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5032 (fun tmp => p1057 tmp u0 u1 u4) u2 u3 u4 u5 u6 u7
  have p123139 : (f 23 → f 27 → ¬f 67 → f 83 → ¬f 87 → ¬f 91 → f 97 → ¬f 115 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p123086 u0 u1 u2 (fun tmp => p17197 tmp u6) u3 u4 u5 u7
  have p123140 : (f 23 → f 27 → ¬f 67 → f 83 → ¬f 87 → ¬f 91 → f 97 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p123139 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p6376 u6 tmp)
  have p123141 : (f 23 → f 27 → f 83 → ¬f 87 → ¬f 91 → f 97 → False) := fun u0 u1 u2 u3 u4 u5 => p123140 u0 u1 (fun tmp => p4145 tmp u5) u2 u3 u4 u5
  have p123142 : (f 27 → f 83 → ¬f 87 → ¬f 91 → f 97 → False) := fun u0 u1 u2 u3 u4 => p17255 (fun tmp => p123141 tmp u0 u1 u2 u3 u4) u2 u4
  have p125334 : (¬f 39 → ¬f 71 → f 97 → ¬f 101 → ¬f 104 → ¬f 111 → False) := fun u0 u1 u2 u3 u4 u5 => p117767 u0 u1 u2 (fun tmp => p5647 u2 tmp) u3 u4 u5
  have p125335 : (¬f 39 → ¬f 71 → f 97 → ¬f 104 → ¬f 111 → False) := fun u0 u1 u2 u3 u4 => p125334 u0 u1 u2 (fun tmp => p5653 u2 tmp) u3 u4
  have p133193 : (¬f 22 → f 88 → f 96 → f 97 → False) := fun u0 u1 u2 u3 => p17240 u0 (fun tmp => p5247 tmp u1 u2) u3
  have p133194 : (¬f 22 → ¬f 32 → ¬f 80 → ¬f 92 → ¬f 94 → f 96 → f 97 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5618 u1 u2 (fun tmp => p133193 u0 tmp u5 u6) u3 u4 u5 u7
  have p141533 : (¬f 39 → f 79 → f 95 → f 97 → ¬f 104 → ¬f 111 → False) := fun u0 u1 u2 u3 u4 u5 => p125335 u0 (fun tmp => p4828 tmp u1 u2) u3 u4 u5
  have p148462 : (¬f 32 → ¬f 80 → ¬f 88 → f 91 → ¬f 92 → f 96 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p67351 u0 u1 u2 u3 u4 u5 u7 (fun tmp => p7014 u5 u6 u7 tmp)
  have p166723 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5949 u0 u1 u2 u3 u4 u5 (fun tmp => p6631 u4 tmp u6 u7)
  have p172047 : (¬f 20 → ¬f 83 → f 84 → ¬f 92 → f 100 → f 120 → False) := fun u0 u1 u2 u3 u4 u5 => p66071 u0 (fun tmp => p4310 tmp u2 u4) u1 u2 u3 u4 u5
  have p189636 : (f 83 → ¬f 87 → ¬f 91 → f 97 → False) := fun u0 u1 u2 u3 => p17282 (fun tmp => p123142 tmp u0 u1 u2 u3) u2 u3
  have p189637 : (f 83 → ¬f 91 → f 95 → f 96 → f 97 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p189636 u0 (fun tmp => p5550 tmp u2 u3 u5) u1 u4
  have p189638 : (f 83 → f 95 → f 96 → f 97 → f 127 → False) := fun u0 u1 u2 u3 u4 => p189637 u0 (fun tmp => p5547 tmp u1 u2 u4) u1 u2 u3 u4
  have p191332 : (¬f 4 → ¬f 11 → f 12 → ¬f 16 → f 27 → f 32 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p669 u0 u1 u2 u3 (fun tmp => p1574 u2 u4 tmp u5) u6 u7 u8
  have p191333 : (¬f 4 → f 12 → ¬f 16 → f 27 → f 32 → f 43 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p191332 u0 (fun tmp => p588 tmp u1 u3 u5) u1 u2 u3 u4 u6 u7 u8
  have p191334 : (¬f 4 → f 12 → f 27 → f 32 → f 43 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p191333 u0 u1 (fun tmp => p878 u1 tmp u3) u2 u3 u4 u5 u6 u7
  have p210765 : (f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p671 u1 u2 u3 (fun tmp => p435 u0 tmp) u4 u5 u6 u7
  have p210766 : (¬f 10 → ¬f 11 → f 12 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p670 (fun tmp => p210765 tmp u0 u1 u2 u3 u4 u5 u6) u0 u1 u2 u3 u4 u5 u6
  have p223948 : (f 20 → f 23 → ¬f 24 → f 27 → ¬f 31 → f 39 → ¬f 55 → ¬f 87 → ¬f 151 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p105258 (fun tmp => p1035 tmp u0 u1 u3) u1 u2 u4 u5 u6 u7 u8
  have p228936 : (¬f 10 → f 12 → f 27 → ¬f 28 → f 43 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p210766 u0 (fun tmp => p588 tmp u1 u2 u4) u1 u3 u5 u6 u7
  have p228937 : (¬f 10 → f 12 → f 26 → f 27 → f 43 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p228936 u0 u1 u3 (fun tmp => p1570 u1 u2 u3 tmp) u4 u5 u6 u7
  have p228973 : (¬f 10 → f 12 → f 26 → f 27 → f 42 → f 43 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p228937 u0 u1 u2 u3 u5 (fun tmp => p2619 u1 u4 u5 tmp) u6 u7
  have p228974 : (f 12 → f 26 → f 27 → f 42 → f 43 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p228973 (fun tmp => p542 tmp u0 u1 u3) u0 u1 u2 u3 u4 u5 u6
  have p316186 : (f 23 → f 39 → f 55 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 119 → f 120 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6701 (fun tmp => p3401 u0 u1 u2 tmp) u3 u4 u5 u6 u7 u8
  have p316800 : (f 23 → f 39 → f 55 → ¬f 88 → ¬f 104 → ¬f 116 → f 120 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p316186 u0 u1 u2 u3 u4 u5 (fun tmp => p6633 u2 tmp u6 u7) u6 u8
  have p382090 : (f 20 → ¬f 24 → f 27 → ¬f 31 → f 39 → ¬f 55 → ¬f 66 → ¬f 67 → ¬f 87 → ¬f 151 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p94923 (fun tmp => p223948 u0 tmp u1 u2 u3 u4 u5 u8 u9) u6 u7 u8
  have p499807 : (¬f 48 → ¬f 80 → f 96 → ¬f 104 → ¬f 108 → ¬f 111 → f 112 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6347 u0 u1 u3 u4 u5 u6 (fun tmp => p7035 u2 u6 u7 tmp)
  have p499808 : (¬f 48 → f 96 → ¬f 104 → ¬f 108 → ¬f 111 → f 112 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p499807 u0 (fun tmp => p4885 tmp u1 u5) u1 u2 u3 u4 u5 u6
  have p515257 : (¬f 32 → ¬f 80 → f 87 → ¬f 88 → ¬f 92 → f 96 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5619 u0 u1 u3 u4 (fun tmp => p5550 u2 tmp u5 u6) u5 u7
  have p515258 : (¬f 32 → ¬f 80 → f 87 → ¬f 92 → f 96 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p515257 u0 u1 u2 (fun tmp => p5237 u2 tmp u4) u3 u4 u5 u6
  have p523147 : (¬f 38 → f 86 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p54551 u0 u1 u2 u3 u4 u5 (fun tmp => p6601 u1 u4 tmp u6)
  have p523148 : (¬f 38 → f 86 → f 97 → ¬f 101 → f 102 → ¬f 104 → f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p523147 u0 u1 (fun tmp => p5637 u2 tmp) u3 u4 u5 u6
  have p523149 : (¬f 38 → f 86 → f 97 → f 102 → ¬f 104 → f 120 → False) := fun u0 u1 u2 u3 u4 u5 => p523148 u0 u1 u2 (fun tmp => p5653 u2 tmp) u3 u4 u5
  have p523150 : (¬f 38 → f 86 → f 97 → ¬f 104 → f 120 → False) := fun u0 u1 u2 u3 u4 => p17308 u0 u2 (fun tmp => p523149 u0 u1 u2 tmp u3 u4)
  have p540223 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p166723 u0 u1 u2 u3 u4 (fun tmp => p5968 u4 tmp u5) u5 u6
  have p540224 : (f 7 → ¬f 39 → ¬f 99 → ¬f 101 → f 103 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p540223 u1 (fun tmp => p398 u0 tmp) u2 u3 u4 u5 u6
  have p540225 : (f 7 → ¬f 39 → f 97 → ¬f 99 → ¬f 101 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p17310 u1 u2 (fun tmp => p540224 u0 u1 u3 u4 tmp u5 u6)
  have p540226 : (¬f 19 → f 23 → ¬f 24 → ¬f 31 → ¬f 39 → ¬f 55 → ¬f 87 → f 97 → ¬f 99 → ¬f 101 → f 120 → f 127 → ¬f 151 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p1304 (fun tmp => p540225 tmp u4 u7 u8 u9 u10 u11) u0 u1 u2 u3 u5 u6 u12
  have p540227 : (¬f 19 → f 20 → f 23 → ¬f 24 → f 27 → ¬f 31 → ¬f 55 → ¬f 66 → ¬f 67 → ¬f 87 → f 97 → ¬f 99 → ¬f 101 → f 120 → f 127 → ¬f 151 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p540226 u0 u2 u3 u5 (fun tmp => p382090 u1 u3 u4 u5 tmp u6 u7 u8 u9 u15) u6 u9 u10 u11 u12 u13 u14 u15
  have p540228 : (¬f 19 → f 20 → f 23 → ¬f 24 → f 27 → ¬f 31 → ¬f 55 → ¬f 66 → ¬f 67 → ¬f 87 → f 97 → ¬f 101 → f 120 → f 127 → ¬f 151 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p540227 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun tmp => p5647 u10 tmp) u11 u12 u13 u14
  have p540229 : (¬f 19 → f 20 → f 23 → ¬f 24 → f 27 → ¬f 31 → ¬f 55 → ¬f 66 → ¬f 67 → ¬f 87 → f 97 → f 120 → f 127 → ¬f 151 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p540228 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun tmp => p5653 u10 tmp) u11 u12 u13
  have p540230 : (¬f 19 → f 20 → f 23 → ¬f 24 → f 27 → ¬f 31 → ¬f 55 → ¬f 67 → ¬f 87 → f 97 → f 120 → f 127 → ¬f 151 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p540229 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p4135 tmp u9) u7 u8 u9 u10 u11 u12
  have p540231 : (¬f 19 → f 20 → f 23 → ¬f 24 → f 27 → ¬f 31 → ¬f 55 → ¬f 87 → f 97 → f 120 → f 127 → ¬f 151 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p540230 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p4145 tmp u8) u7 u8 u9 u10 u11
  have p540232 : (¬f 19 → f 20 → f 23 → f 27 → ¬f 31 → ¬f 55 → ¬f 87 → f 97 → f 120 → f 127 → ¬f 151 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p540231 u0 u1 u2 (fun tmp => p1333 u1 u2 tmp) u3 u4 u5 u6 u7 u8 u9 u10
  have p540233 : (f 20 → f 23 → f 27 → ¬f 31 → ¬f 55 → ¬f 87 → f 97 → f 120 → f 127 → ¬f 151 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p540232 (fun tmp => p1035 tmp u0 u1 u2) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have p540234 : (f 20 → f 27 → ¬f 31 → ¬f 55 → ¬f 87 → f 97 → f 120 → f 127 → ¬f 151 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p17255 (fun tmp => p540233 u0 tmp u1 u2 u3 u4 u5 u6 u7 u8) u4 u5
  have p541968 : (¬f 39 → f 79 → f 95 → f 97 → ¬f 104 → False) := fun u0 u1 u2 u3 u4 => p141533 u0 u1 u2 u3 u4 (fun tmp => p4831 u1 u2 tmp)
  have p571572 : (¬f 38 → f 78 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5905 u0 (fun tmp => p4402 tmp u1 u4) u2 u3 u4 u5 u6
  have p571573 : (¬f 38 → f 78 → f 94 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p571572 u0 u1 u3 u4 u5 u6 (fun tmp => p4776 u1 u2 tmp)
  have p571574 : (¬f 30 → ¬f 38 → ¬f 86 → ¬f 90 → ¬f 93 → f 94 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p5533 u0 (fun tmp => p571573 u1 tmp u5 u6 u7 u8 u9) u2 u3 u4 u5 u10
  have p571575 : (¬f 30 → ¬f 38 → ¬f 90 → ¬f 93 → f 94 → f 97 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p571574 u0 u1 (fun tmp => p523150 u1 tmp u5 u9 u10) u2 u3 u4 u6 u7 u8 u9 u11
  have p571576 : (¬f 30 → ¬f 38 → ¬f 90 → ¬f 93 → f 94 → f 97 → ¬f 98 → ¬f 101 → ¬f 104 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p17308 u1 u5 (fun tmp => p571575 u0 u1 u2 u3 u4 u5 u6 u7 tmp u8 u9 u10)
  have p571577 : (¬f 30 → ¬f 38 → ¬f 90 → ¬f 93 → f 94 → f 97 → ¬f 101 → ¬f 104 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p571576 u0 u1 u2 u3 u4 u5 (fun tmp => p5637 u5 tmp) u6 u7 u8 u9
  have p571578 : (¬f 30 → ¬f 38 → ¬f 90 → ¬f 93 → f 94 → f 97 → ¬f 104 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p571577 u0 u1 u2 u3 u4 u5 (fun tmp => p5653 u5 tmp) u6 u7 u8
  have p602560 : (¬f 4 → f 12 → f 27 → f 32 → f 43 → ¬f 44 → ¬f 76 → f 160 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p191334 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p1855 tmp u7)
  have p602582 : (¬f 20 → ¬f 83 → ¬f 92 → f 97 → f 100 → f 120 → False) := fun u0 u1 u2 u3 u4 u5 => p17224 u0 (fun tmp => p172047 u0 u1 tmp u2 u4 u5) u3
  have p602583 : (¬f 4 → ¬f 20 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 83 → ¬f 92 → f 97 → f 120 → ¬f 164 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2114 u0 u2 u3 u4 u5 u6 (fun tmp => p602582 u1 u7 u8 u9 tmp u10) u11
  have p602584 : (¬f 4 → f 27 → ¬f 31 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 55 → ¬f 83 → ¬f 87 → ¬f 92 → f 97 → f 120 → f 127 → ¬f 151 → ¬f 164 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p602583 u0 (fun tmp => p540234 tmp u1 u2 u8 u10 u12 u13 u14 u15) u3 u4 u5 u6 u7 u9 u11 u12 u13 u16
  have p602585 : (¬f 4 → f 27 → ¬f 31 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 55 → ¬f 83 → ¬f 87 → ¬f 92 → f 97 → f 120 → f 127 → f 140 → ¬f 151 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p602584 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u16 (fun tmp => p2128 u15 tmp)
  have p602586 : (¬f 4 → f 27 → ¬f 31 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 55 → ¬f 83 → ¬f 87 → ¬f 92 → f 97 → f 120 → f 127 → f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p602585 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 (fun tmp => p1321 u15 tmp)
  have p602587 : (¬f 4 → f 23 → f 27 → ¬f 31 → ¬f 34 → ¬f 35 → f 36 → f 39 → ¬f 40 → ¬f 44 → ¬f 83 → ¬f 87 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → ¬f 116 → f 120 → f 127 → ¬f 128 → f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p602586 u0 u2 u3 u4 u5 u6 u8 u9 (fun tmp => p316800 u1 u7 tmp u12 u15 u16 u17 u18 u19) u10 u11 u13 u14 u17 u18 u20
  have p602588 : (¬f 4 → f 12 → f 23 → f 26 → f 27 → ¬f 31 → ¬f 34 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 83 → ¬f 87 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → ¬f 116 → f 120 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 => p228974 u1 u3 u4 u11 u12 u14 (fun tmp => p602587 u0 u2 u4 u5 u6 u7 u8 u9 u10 u13 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 tmp)
  have p602589 : (¬f 4 → f 12 → f 23 → f 26 → f 27 → ¬f 31 → ¬f 35 → f 36 → f 38 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 83 → ¬f 87 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → ¬f 116 → f 120 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 => p602588 u0 u1 u2 u3 u4 u5 (fun tmp => p1953 tmp u7 u8 u11) u6 u7 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24
  have p602590 : (¬f 4 → f 12 → f 26 → f 27 → ¬f 31 → ¬f 35 → f 36 → f 38 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 83 → ¬f 87 → ¬f 88 → ¬f 92 → f 97 → ¬f 104 → ¬f 116 → f 120 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 => p17255 (fun tmp => p602589 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23) u15 u18
  have p602591 : (¬f 4 → f 12 → f 26 → ¬f 31 → ¬f 35 → f 36 → f 38 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 83 → ¬f 87 → ¬f 88 → ¬f 91 → ¬f 92 → f 97 → ¬f 104 → ¬f 116 → f 120 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 => p17282 (fun tmp => p602590 u0 u1 u2 tmp u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u17 u18 u19 u20 u21 u22 u23) u16 u18
  have p602592 : (¬f 4 → f 12 → f 26 → ¬f 30 → ¬f 31 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 83 → ¬f 87 → ¬f 88 → ¬f 90 → ¬f 91 → ¬f 92 → ¬f 93 → f 94 → f 97 → ¬f 104 → ¬f 116 → f 120 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 => p571578 u3 (fun tmp => p602591 u0 u1 u2 u4 u5 u6 tmp u7 u8 u9 u10 u11 u12 u13 u14 u15 u17 u18 u21 u22 u23 u24 u26 u27) u16 u19 u20 u21 u22 u24 u25
  have p602593 : (¬f 4 → f 12 → f 26 → ¬f 30 → ¬f 31 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 87 → ¬f 88 → ¬f 90 → ¬f 91 → ¬f 92 → ¬f 93 → f 94 → f 95 → f 96 → f 97 → ¬f 104 → ¬f 116 → f 120 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 => p602592 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 (fun tmp => p189638 tmp u20 u21 u22 u27) u13 u14 u15 u16 u17 u18 u19 u22 u23 u24 u25 u26 u27 u28
  have p602594 : (¬f 4 → f 12 → f 26 → ¬f 30 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 87 → ¬f 88 → ¬f 90 → ¬f 91 → ¬f 92 → ¬f 93 → f 94 → f 95 → f 96 → f 97 → ¬f 104 → ¬f 116 → f 120 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 => p602593 u0 u1 u2 u3 (fun tmp => p5554 tmp u19 u20 u26) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27
  have p602595 : (¬f 4 → f 12 → f 26 → ¬f 30 → ¬f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 90 → ¬f 91 → ¬f 92 → ¬f 93 → f 94 → f 95 → f 96 → f 97 → ¬f 104 → ¬f 116 → f 120 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 => p602594 u0 u1 u2 u3 u5 u6 u7 u8 u9 u10 u11 u12 (fun tmp => p515258 u4 u13 tmp u17 u21 u27 u28) u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28
  have p602596 : (¬f 4 → f 12 → f 26 → ¬f 30 → ¬f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 90 → ¬f 92 → ¬f 93 → f 94 → f 95 → f 96 → f 97 → ¬f 104 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 => p602595 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 (fun tmp => p148462 u4 u13 u14 tmp u16 u20 u25 u27) u16 u17 u18 u19 u20 u21 u22 u23 u24 u26 u27 u28
  have p602597 : (¬f 4 → f 12 → f 26 → ¬f 30 → ¬f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 90 → ¬f 92 → f 94 → f 95 → f 96 → f 97 → ¬f 104 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 => p602596 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 (fun tmp => p98652 u4 u13 u14 u16 tmp u19 u27) u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27
  have p602598 : (¬f 4 → f 12 → f 26 → ¬f 30 → ¬f 32 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 90 → ¬f 92 → f 94 → f 96 → f 97 → ¬f 104 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 => p5619 u4 u13 u14 u16 (fun tmp => p602597 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 tmp u18 u19 u20 u21 u22 u23 u24 u25 u26) u18 u26
  dsimp only
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p602598
  · exact p95430
  · exact p112413
  · exact p133194
  · exact p602560
  · exact p499808
  · exact p117223
  · exact p541968
