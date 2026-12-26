import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have p432 : (f 6 → f 40 → False) := fun t6 t40 => upper 8 6 40 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t40 (alt 7 (by simp) (by decide))
  have p438 : (f 4 → f 40 → False) := fun t4 t40 => upper 8 4 40 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t40 (alt 7 (by simp) (by decide))
  have p441 : (f 16 → f 40 → False) := fun t16 t40 => upper 8 16 40 72 (by decide) (basePin 7 (by simp) (by decide)) t16 t40 (alt 7 (by simp) (by decide))
  have p442 : (f 24 → f 40 → False) := fun t24 t40 => upper 8 24 40 72 (by decide) (basePin 7 (by simp) (by decide)) t24 t40 (alt 7 (by simp) (by decide))
  have p455 : (f 40 → f 104 → False) := by
    intro h1 h3
    have h0 : f 8 := basePin 7 (by simp) (by decide)
    have h2 : f 72 := alt 7 (by simp) (by decide)
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=39 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=39 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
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
  have p985 : (f 18 → f 20 → f 22 → f 26 → False) := fun t18 t20 t22 t26 => upper 18 20 22 26 (by decide) t18 t20 t22 t26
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
  have p1500 : (f 140 → f 154 → False) := exclude 11 25 (by decide +kernel)
  have p1505 : (f 150 → f 154 → False) := exclude 21 25 (by decide +kernel)
  have p1570 : (f 12 → f 26 → f 27 → f 28 → False) := fun t12 t26 t27 t28 => upper 28 12 26 27 (by decide) t28 t12 t26 t27
  have p1590 : (f 12 → f 26 → f 28 → f 60 → False) := fun t12 t26 t28 t60 => upper 28 12 26 60 (by decide) t28 t12 t26 t60
  have p1596 : (f 12 → f 28 → f 32 → f 60 → False) := fun t12 t28 t32 t60 => upper 28 12 32 60 (by decide) t28 t12 t32 t60
  have p2346 : (f 38 → f 39 → f 40 → False) := fun t38 t39 t40 => upper 40 8 38 39 (by decide) t40 (basePin 7 (by simp) (by decide)) t38 t39
  have p2355 : (f 39 → f 40 → f 56 → False) := fun t39 t40 t56 => upper 40 8 39 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t39 t56
  have p2360 : (f 36 → f 38 → f 40 → False) := fun t36 t38 t40 => upper 40 8 36 38 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t38
  have p2371 : (f 36 → f 40 → f 56 → False) := fun t36 t40 t56 => upper 40 8 36 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t56
  have p2619 : (f 12 → f 42 → f 43 → f 44 → False) := fun t12 t42 t43 t44 => upper 44 12 42 43 (by decide) t44 t12 t42 t43
  have p2638 : (f 12 → f 42 → f 44 → f 60 → False) := fun t12 t42 t44 t60 => upper 44 12 42 60 (by decide) t44 t12 t42 t60
  have p2919 : (f 40 → f 48 → f 64 → f 112 → False) := fun t40 t48 t64 t112 => upper 48 40 64 112 (by decide) t48 t40 t64 t112
  have p3201 : (f 52 → f 56 → f 60 → f 116 → False) := fun t52 t56 t60 t116 => upper 52 56 60 116 (by decide) t52 t56 t60 t116
  have p3203 : (f 36 → f 52 → f 56 → f 116 → False) := fun t36 t52 t56 t116 => upper 52 36 56 116 (by decide) t52 t36 t56 t116
  have p3206 : (f 36 → f 52 → f 60 → f 116 → False) := fun t36 t52 t60 t116 => upper 52 36 60 116 (by decide) t52 t36 t60 t116
  have p3207 : (f 20 → f 52 → f 60 → f 116 → False) := fun t20 t52 t60 t116 => upper 52 20 60 116 (by decide) t52 t20 t60 t116
  have p3208 : (f 20 → f 36 → f 52 → f 116 → False) := fun t20 t36 t52 t116 => upper 52 20 36 116 (by decide) t52 t20 t36 t116
  have p3216 : (f 52 → f 56 → f 60 → f 64 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=51 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=55 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h2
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
  have p3422 : (f 23 → f 55 → f 63 → f 119 → False) := fun t23 t55 t63 t119 => upper 55 23 63 119 (by decide) t55 t23 t63 t119
  have p3629 : (f 26 → f 42 → f 58 → f 60 → False) := fun t26 t42 t58 t60 => upper 58 26 42 60 (by decide) t58 t26 t42 t60
  have p3722 : (f 59 → f 60 → f 63 → f 64 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=58 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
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
  have p3769 : (f 52 → f 58 → f 60 → f 64 → False) := fun t52 t58 t60 t64 => upper 60 52 58 64 (by decide) t60 t52 t58 t64
  have p3791 : (¬f 28 → ¬f 44 → ¬f 52 → ¬f 58 → ¬f 59 → f 60 → ¬f 124 → ¬f 188 → False) := by
    intro n28 n44 n52 n58 n59 n60 n124 n188
    have r := n60
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n188 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n188 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (63 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (59 ^^^ q.val) = true →
            q.val=27 ∨ q.val=43 ∨ q.val=51 ∨ q.val=57 ∨ q.val=58 ∨ q.val=63 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n124 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p3802 : (f 140 → f 188 → False) := exclude 11 59 (by decide +kernel)
  have p4053 : (f 56 → f 60 → f 63 → f 64 → False) := fun t56 t60 t63 t64 => upper 64 56 60 63 (by decide) t64 t56 t60 t63
  have p4055 : (f 32 → f 60 → f 63 → f 64 → False) := fun t32 t60 t63 t64 => upper 64 32 60 63 (by decide) t64 t32 t60 t63
  have p4058 : (f 32 → f 56 → f 63 → f 64 → False) := fun t32 t56 t63 t64 => upper 64 32 56 63 (by decide) t64 t32 t56 t63
  have p4308 : (f 68 → f 76 → f 100 → False) := fun t68 t76 t100 => upper 68 72 76 100 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t100
  have p4310 : (f 68 → f 84 → f 100 → False) := fun t68 t84 t100 => upper 68 72 84 100 (by decide) t68 (alt 7 (by simp) (by decide)) t84 t100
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
  have p4828 : (f 71 → f 79 → f 95 → False) := fun t71 t79 t95 => upper 79 71 77 95 (by decide) t79 t71 (alt 12 (by simp) (by decide)) t95
  have p4831 : (f 79 → f 95 → f 111 → False) := fun t79 t95 t111 => upper 79 77 95 111 (by decide) t79 (alt 12 (by simp) (by decide)) t95 t111
  have p5454 : (f 93 → f 94 → f 95 → False) := fun t93 t94 t95 => upper 93 77 94 95 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t95
  have p5514 : (f 90 → f 94 → f 96 → f 126 → False) := fun t90 t94 t96 t126 => upper 94 90 96 126 (by decide) t94 t90 t96 t126
  have p5517 : (f 86 → f 94 → f 96 → f 126 → False) := fun t86 t94 t96 t126 => upper 94 86 96 126 (by decide) t94 t86 t96 t126
  have p5519 : (f 78 → f 94 → f 96 → f 126 → False) := fun t78 t94 t96 t126 => upper 94 78 96 126 (by decide) t94 t78 t96 t126
  have p5521 : (f 30 → f 94 → f 96 → f 126 → False) := fun t30 t94 t96 t126 => upper 94 30 96 126 (by decide) t94 t30 t96 t126
  have p5545 : (f 87 → f 91 → f 95 → f 96 → False) := fun t87 t91 t95 t96 => upper 95 87 91 96 (by decide) t95 t87 t91 t96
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
  have p5656 : (f 97 → f 105 → False) := fun t97 t105 => upper 97 65 105 113 (by decide) t97 (alt 0 (by simp) (by decide)) t105 (alt 48 (by simp) (by decide))
  have p5811 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 116 → False) := by
    intro n36 n68 n98 n99 n100 n104 n116
    have r := n100
    change ∃ i, (z i).2.val=35 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (43 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (35 ^^^ q.val) = true →
            q.val=3 ∨ q.val=33 ∨ q.val=34 ∨ q.val=39 ∨ q.val=51 ∨ q.val=43 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n68 ⟨j,t,sj⟩).elim
        · exact (n98 ⟨j,t,sj⟩).elim
        · exact (n99 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
        · exact (n116 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n36 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5812 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → False) := by
    intro n36 n68 n98 n99 n100 n104 n108
    have r := n100
    change ∃ i, (z i).2.val=35 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (51 : Fin 64)) := by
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
  have p5951 : (¬f 39 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False) := by
    intro n39 n99 n101 n103 n104 n111 n119
    have r := n103
    change ∃ i, (z i).2.val=38 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (6 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (38 ^^^ q.val) = true →
            q.val=34 ∨ q.val=36 ∨ q.val=39 ∨ q.val=46 ∨ q.val=54 ∨ q.val=6 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n99 ⟨j,t,sj⟩).elim
        · exact (n101 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
        · exact (n111 ⟨j,t,sj⟩).elim
        · exact (n119 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n39 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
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
  have p6152 : (f 100 → f 106 → f 108 → f 112 → False) := fun t100 t106 t108 t112 => upper 108 100 106 112 (by decide) t108 t100 t106 t112
  have p6162 : (f 100 → f 108 → f 112 → f 124 → False) := fun t100 t108 t112 t124 => upper 108 100 112 124 (by decide) t108 t100 t112 t124
  have p6163 : (f 76 → f 100 → f 108 → f 112 → False) := fun t76 t100 t108 t112 => upper 108 76 100 112 (by decide) t108 t76 t100 t112
  have p6165 : (f 76 → f 108 → f 112 → f 124 → False) := fun t76 t108 t112 t124 => upper 108 76 112 124 (by decide) t108 t76 t112 t124
  have p6227 : (f 109 → f 110 → f 112 → f 126 → False) := fun t109 t110 t112 t126 => upper 110 109 112 126 (by decide) t110 t109 t112 t126
  have p6241 : (f 106 → f 110 → f 112 → f 126 → False) := fun t106 t110 t112 t126 => upper 110 106 112 126 (by decide) t110 t106 t112 t126
  have p6244 : (f 102 → f 110 → f 112 → f 126 → False) := fun t102 t110 t112 t126 => upper 110 102 112 126 (by decide) t110 t102 t112 t126
  have p6247 : (f 78 → f 110 → f 112 → f 126 → False) := fun t78 t110 t112 t126 => upper 110 78 112 126 (by decide) t110 t78 t112 t126
  have p6269 : (f 103 → f 109 → f 111 → f 112 → False) := fun t103 t109 t111 t112 => upper 111 103 109 112 (by decide) t111 t103 t109 t112
  have p6277 : (f 103 → f 111 → f 112 → f 127 → False) := fun t103 t111 t112 t127 => upper 111 103 112 127 (by decide) t111 t103 t112 t127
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
  have p6348 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False) := by
    intro n48 n80 n104 n110 n111 n112 n128
    have r := n112
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (43 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (47 ^^^ q.val) = true →
            q.val=15 ∨ q.val=39 ∨ q.val=45 ∨ q.val=46 ∨ q.val=63 ∨ q.val=43 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n80 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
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
  have p6376 : (f 97 → f 115 → False) := fun t97 t115 => upper 113 49 97 115 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t115
  have p6382 : (f 97 → f 117 → False) := fun t97 t117 => upper 113 49 97 117 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t117
  have p6385 : (f 97 → f 121 → False) := fun t97 t121 => upper 113 49 97 121 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t121
  have p6516 : (f 100 → f 116 → f 120 → f 124 → False) := fun t100 t116 t120 t124 => upper 116 100 120 124 (by decide) t116 t100 t120 t124
  have p6518 : (f 52 → f 116 → f 120 → f 124 → False) := fun t52 t116 t120 t124 => upper 116 52 120 124 (by decide) t116 t52 t120 t124
  have p6519 : (f 84 → f 100 → f 116 → f 120 → False) := fun t84 t100 t116 t120 => upper 116 84 100 120 (by decide) t116 t84 t100 t120
  have p6520 : (f 52 → f 100 → f 116 → f 120 → False) := fun t52 t100 t116 t120 => upper 116 52 100 120 (by decide) t116 t52 t100 t120
  have p6521 : (f 52 → f 84 → f 116 → f 120 → False) := fun t52 t84 t116 t120 => upper 116 52 84 120 (by decide) t116 t52 t84 t120
  have p6523 : (f 52 → f 100 → f 116 → f 124 → False) := fun t52 t100 t116 t124 => upper 116 52 100 124 (by decide) t116 t52 t100 t124
  have p6598 : (f 102 → f 118 → f 120 → f 126 → False) := fun t102 t118 t120 t126 => upper 118 102 120 126 (by decide) t118 t102 t120 t126
  have p6599 : (f 86 → f 118 → f 120 → f 126 → False) := fun t86 t118 t120 t126 => upper 118 86 120 126 (by decide) t118 t86 t120 t126
  have p6600 : (f 54 → f 118 → f 120 → f 126 → False) := fun t54 t118 t120 t126 => upper 118 54 120 126 (by decide) t118 t54 t120 t126
  have p6631 : (f 103 → f 119 → f 120 → f 127 → False) := fun t103 t119 t120 t127 => upper 119 103 120 127 (by decide) t119 t103 t120 t127
  have p6636 : (f 55 → f 87 → f 119 → f 120 → False) := fun t55 t87 t119 t120 => upper 119 55 87 120 (by decide) t119 t55 t87 t120
  have p6657 : (¬f 55 → ¬f 87 → ¬f 103 → ¬f 115 → ¬f 117 → f 119 → ¬f 127 → False) := by
    intro n55 n87 n103 n115 n117 n119 n127
    have r := n119
    change ∃ i, (z i).2.val=54 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (55 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (54 ^^^ q.val) = true →
            q.val=22 ∨ q.val=38 ∨ q.val=50 ∨ q.val=52 ∨ q.val=62 ∨ q.val=55 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n87 ⟨j,t,sj⟩).elim
        · exact (n103 ⟨j,t,sj⟩).elim
        · exact (n115 ⟨j,t,sj⟩).elim
        · exact (n117 ⟨j,t,sj⟩).elim
        · exact (n127 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n55 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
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
  have p6834 : (¬f 59 → ¬f 91 → ¬f 115 → ¬f 121 → f 123 → ¬f 124 → ¬f 127 → False) := by
    intro n59 n91 n115 n121 n123 n124 n127
    have r := n123
    change ∃ i, (z i).2.val=58 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (42 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (58 ^^^ q.val) = true →
            q.val=26 ∨ q.val=50 ∨ q.val=56 ∨ q.val=59 ∨ q.val=62 ∨ q.val=42 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n91 ⟨j,t,sj⟩).elim
        · exact (n115 ⟨j,t,sj⟩).elim
        · exact (n121 ⟨j,t,sj⟩).elim
        · exact (n124 ⟨j,t,sj⟩).elim
        · exact (n127 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n59 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6954 : (f 94 → f 110 → f 118 → f 126 → False) := fun t94 t110 t118 t126 => upper 126 94 110 118 (by decide) t126 t94 t110 t118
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
  have p17224 : (¬f 20 → ¬f 84 → f 97 → False) := by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 19 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 19 (by decide) lo hi)
  have p17225 : (¬f 20 → ¬f 36 → ¬f 84 → ¬f 100 → False) := pair 19 35 (by decide +kernel)
  have p17232 : (¬f 20 → ¬f 60 → ¬f 84 → ¬f 124 → False) := pair 19 59 (by decide +kernel)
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
  have p17318 : (¬f 56 → f 97 → ¬f 120 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 55 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 55 (by decide) lo hi)
  have p17320 : (¬f 60 → f 97 → ¬f 124 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 59 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 59 (by decide) lo hi)
  have p17331 : (¬f 36 → ¬f 60 → ¬f 100 → ¬f 124 → False) := pair 35 59 (by decide +kernel)
  have p601076 : (f 40 → f 63 → f 64 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 126 → ¬f 128 → False) := by
    intro h40 h63 h64 h80 h88 h92 h96 h97 h112 h126 h128
    have h6 : ¬f 6 := fun tmp => p432 tmp h40
    have h4 : ¬f 4 := fun tmp => p438 tmp h40
    have h16 : ¬f 16 := fun tmp => p441 tmp h40
    have h24 : ¬f 24 := fun tmp => p442 tmp h40
    have h104 : ¬f 104 := fun tmp => p455 h40 tmp
    have h48 : ¬f 48 := fun tmp => p2919 h40 tmp h64 h112
    have h98 : ¬f 98 := fun tmp => p5637 h97 tmp
    have h99 : ¬f 99 := fun tmp => p5647 h97 tmp
    have h101 : ¬f 101 := fun tmp => p5653 h97 tmp
    have h105 : ¬f 105 := fun tmp => p5656 h97 tmp
    have h115 : ¬f 115 := fun tmp => p6376 h97 tmp
    have h117 : ¬f 117 := fun tmp => p6382 h97 tmp
    have h121 : ¬f 121 := fun tmp => p6385 h97 tmp
    have h69 : ¬f 69 := fun tmp => p17076 tmp h97
    have h73 : ¬f 73 := fun tmp => p17141 tmp h97
    have q542 : f 10 → f 12 → f 26 → f 42 → False := fun u10 u12 u26 u42 => p542 u10 u12 u26 u42
    have q588 : f 11 → f 12 → f 27 → f 43 → False := fun u11 u12 u27 u43 => p588 u11 u12 u27 u43
    have q589 : f 11 → f 12 → f 27 → f 75 → False := fun u11 u12 u27 u75 => p589 u11 u12 u27 u75
    have q668 : ¬f 10 → f 12 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False := fun u10 u12 u28 u44 u76 u140 => p668 h4 u10 u12 h16 u28 u44 u76 u140
    have q670 : ¬f 10 → ¬f 11 → f 12 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False := fun u10 u11 u12 u28 u44 u76 u140 => p670 h4 u10 u11 u12 u28 u44 u76 u140
    have q985 : f 18 → f 20 → f 22 → f 26 → False := fun u18 u20 u22 u26 => p985 u18 u20 u22 u26
    have q1245 : ¬f 18 → f 22 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False := fun u18 u22 u30 u54 u86 u150 => p1245 h6 u18 u22 h24 u30 u54 u86 u150
    have q1482 : ¬f 10 → ¬f 18 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False := fun u10 u18 u26 u28 u30 u58 u90 u154 => p1482 u10 u18 u26 u28 u30 u58 u90 u154
    have q1500 : f 140 → f 154 → False := fun u140 u154 => p1500 u140 u154
    have q1505 : f 150 → f 154 → False := fun u150 u154 => p1505 u150 u154
    have q1570 : f 12 → f 26 → f 27 → f 28 → False := fun u12 u26 u27 u28 => p1570 u12 u26 u27 u28
    have q1590 : f 12 → f 26 → f 28 → f 60 → False := fun u12 u26 u28 u60 => p1590 u12 u26 u28 u60
    have q1596 : f 12 → f 28 → f 32 → f 60 → False := fun u12 u28 u32 u60 => p1596 u12 u28 u32 u60
    have q2346 : f 38 → f 39 → False := fun u38 u39 => p2346 u38 u39 h40
    have q2355 : f 39 → f 56 → False := fun u39 u56 => p2355 u39 h40 u56
    have q2360 : f 36 → f 38 → False := fun u36 u38 => p2360 u36 u38 h40
    have q2371 : f 36 → f 56 → False := fun u36 u56 => p2371 u36 h40 u56
    have q2619 : f 12 → f 42 → f 43 → f 44 → False := fun u12 u42 u43 u44 => p2619 u12 u42 u43 u44
    have q2638 : f 12 → f 42 → f 44 → f 60 → False := fun u12 u42 u44 u60 => p2638 u12 u42 u44 u60
    have q3201 : f 52 → f 56 → f 60 → f 116 → False := fun u52 u56 u60 u116 => p3201 u52 u56 u60 u116
    have q3203 : f 36 → f 52 → f 56 → f 116 → False := fun u36 u52 u56 u116 => p3203 u36 u52 u56 u116
    have q3206 : f 36 → f 52 → f 60 → f 116 → False := fun u36 u52 u60 u116 => p3206 u36 u52 u60 u116
    have q3207 : f 20 → f 52 → f 60 → f 116 → False := fun u20 u52 u60 u116 => p3207 u20 u52 u60 u116
    have q3208 : f 20 → f 36 → f 52 → f 116 → False := fun u20 u36 u52 u116 => p3208 u20 u36 u52 u116
    have q3216 : f 52 → f 56 → f 60 → False := fun u52 u56 u60 => p3216 u52 u56 u60 h64
    have q3422 : f 23 → f 55 → f 119 → False := fun u23 u55 u119 => p3422 u23 u55 h63 u119
    have q3629 : f 26 → f 42 → f 58 → f 60 → False := fun u26 u42 u58 u60 => p3629 u26 u42 u58 u60
    have q3722 : f 59 → f 60 → False := fun u59 u60 => p3722 u59 u60 h63 h64
    have q3769 : f 52 → f 58 → f 60 → False := fun u52 u58 u60 => p3769 u52 u58 u60 h64
    have q3791 : ¬f 28 → ¬f 44 → ¬f 52 → ¬f 58 → ¬f 59 → f 60 → ¬f 124 → ¬f 188 → False := fun u28 u44 u52 u58 u59 u60 u124 u188 => p3791 u28 u44 u52 u58 u59 u60 u124 u188
    have q3802 : f 140 → f 188 → False := fun u140 u188 => p3802 u140 u188
    have q4053 : f 56 → f 60 → False := fun u56 u60 => p4053 u56 u60 h63 h64
    have q4055 : f 32 → f 60 → False := fun u32 u60 => p4055 u32 u60 h63 h64
    have q4058 : f 32 → f 56 → False := fun u32 u56 => p4058 u32 u56 h63 h64
    have q4308 : f 68 → f 76 → f 100 → False := fun u68 u76 u100 => p4308 u68 u76 u100
    have q4310 : f 68 → f 84 → f 100 → False := fun u68 u84 u100 => p4310 u68 u84 u100
    have q4757 : ¬f 78 → ¬f 79 → ¬f 93 → ¬f 109 → False := fun u78 u79 u93 u109 => p4757 h69 h73 u78 u79 u93 u109
    have q4828 : f 71 → f 79 → f 95 → False := fun u71 u79 u95 => p4828 u71 u79 u95
    have q4831 : f 79 → f 95 → f 111 → False := fun u79 u95 u111 => p4831 u79 u95 u111
    have q5454 : f 93 → f 94 → f 95 → False := fun u93 u94 u95 => p5454 u93 u94 u95
    have q5514 : f 90 → f 94 → False := fun u90 u94 => p5514 u90 u94 h96 h126
    have q5517 : f 86 → f 94 → False := fun u86 u94 => p5517 u86 u94 h96 h126
    have q5519 : f 78 → f 94 → False := fun u78 u94 => p5519 u78 u94 h96 h126
    have q5521 : f 30 → f 94 → False := fun u30 u94 => p5521 u30 u94 h96 h126
    have q5545 : f 87 → f 91 → f 95 → False := fun u87 u91 u95 => p5545 u87 u91 u95 h96
    have q5618 : ¬f 32 → ¬f 94 → False := fun u32 u94 => p5618 u32 h80 h88 h92 u94 h96 h128
    have q5619 : ¬f 32 → ¬f 95 → False := fun u32 u95 => p5619 u32 h80 h88 h92 u95 h96 h128
    have q5811 : ¬f 36 → ¬f 68 → f 100 → ¬f 116 → False := fun u36 u68 u100 u116 => p5811 u36 u68 h98 h99 u100 h104 u116
    have q5812 : ¬f 36 → ¬f 68 → f 100 → ¬f 108 → False := fun u36 u68 u100 u108 => p5812 u36 u68 h98 h99 u100 h104 u108
    have q5813 : ¬f 36 → f 100 → ¬f 108 → ¬f 116 → False := fun u36 u100 u108 u116 => p5813 u36 h98 h99 u100 h104 u108 u116
    have q5906 : ¬f 38 → f 102 → ¬f 110 → ¬f 118 → False := fun u38 u102 u110 u118 => p5906 u38 h98 h101 u102 h104 u110 u118
    have q5950 : ¬f 39 → ¬f 71 → f 103 → ¬f 111 → False := fun u39 u71 u103 u111 => p5950 u39 u71 h99 h101 u103 h104 u111
    have q5951 : ¬f 39 → f 103 → ¬f 111 → ¬f 119 → False := fun u39 u103 u111 u119 => p5951 u39 h99 h101 u103 h104 u111 u119
    have q6127 : ¬f 43 → ¬f 75 → f 107 → ¬f 111 → ¬f 123 → False := fun u43 u75 u107 u111 u123 => p6127 u43 u75 h99 h105 u107 u111 u123
    have q6129 : ¬f 43 → ¬f 75 → f 107 → ¬f 108 → ¬f 123 → False := fun u43 u75 u107 u108 u123 => p6129 u43 u75 h99 h105 u107 u108 u123
    have q6134 : f 107 → f 108 → f 111 → False := fun u107 u108 u111 => p6134 u107 u108 u111 h112
    have q6152 : f 100 → f 106 → f 108 → False := fun u100 u106 u108 => p6152 u100 u106 u108 h112
    have q6162 : f 100 → f 108 → f 124 → False := fun u100 u108 u124 => p6162 u100 u108 h112 u124
    have q6163 : f 76 → f 100 → f 108 → False := fun u76 u100 u108 => p6163 u76 u100 u108 h112
    have q6165 : f 76 → f 108 → f 124 → False := fun u76 u108 u124 => p6165 u76 u108 h112 u124
    have q6227 : f 109 → f 110 → False := fun u109 u110 => p6227 u109 u110 h112 h126
    have q6241 : f 106 → f 110 → False := fun u106 u110 => p6241 u106 u110 h112 h126
    have q6244 : f 102 → f 110 → False := fun u102 u110 => p6244 u102 u110 h112 h126
    have q6247 : f 78 → f 110 → False := fun u78 u110 => p6247 u78 u110 h112 h126
    have q6269 : f 103 → f 109 → f 111 → False := fun u103 u109 u111 => p6269 u103 u109 u111 h112
    have q6277 : f 103 → f 111 → f 127 → False := fun u103 u111 u127 => p6277 u103 u111 h112 u127
    have q6346 : ¬f 108 → ¬f 110 → False := fun u108 u110 => p6346 h48 h80 h104 u108 u110 h112 h128
    have q6348 : ¬f 110 → ¬f 111 → False := fun u110 u111 => p6348 h48 h80 h104 u110 u111 h112 h128
    have q6516 : f 100 → f 116 → f 120 → f 124 → False := fun u100 u116 u120 u124 => p6516 u100 u116 u120 u124
    have q6518 : f 52 → f 116 → f 120 → f 124 → False := fun u52 u116 u120 u124 => p6518 u52 u116 u120 u124
    have q6519 : f 84 → f 100 → f 116 → f 120 → False := fun u84 u100 u116 u120 => p6519 u84 u100 u116 u120
    have q6520 : f 52 → f 100 → f 116 → f 120 → False := fun u52 u100 u116 u120 => p6520 u52 u100 u116 u120
    have q6521 : f 52 → f 84 → f 116 → f 120 → False := fun u52 u84 u116 u120 => p6521 u52 u84 u116 u120
    have q6523 : f 52 → f 100 → f 116 → f 124 → False := fun u52 u100 u116 u124 => p6523 u52 u100 u116 u124
    have q6598 : f 102 → f 118 → f 120 → False := fun u102 u118 u120 => p6598 u102 u118 u120 h126
    have q6599 : f 86 → f 118 → f 120 → False := fun u86 u118 u120 => p6599 u86 u118 u120 h126
    have q6600 : f 54 → f 118 → f 120 → False := fun u54 u118 u120 => p6600 u54 u118 u120 h126
    have q6631 : f 103 → f 119 → f 120 → f 127 → False := fun u103 u119 u120 u127 => p6631 u103 u119 u120 u127
    have q6636 : f 55 → f 87 → f 119 → f 120 → False := fun u55 u87 u119 u120 => p6636 u55 u87 u119 u120
    have q6657 : ¬f 55 → ¬f 87 → ¬f 103 → f 119 → ¬f 127 → False := fun u55 u87 u103 u119 u127 => p6657 u55 u87 u103 h115 h117 u119 u127
    have q6700 : ¬f 56 → ¬f 116 → ¬f 118 → f 120 → False := fun u56 u116 u118 u120 => p6700 u56 h88 h104 u116 u118 u120 h128
    have q6701 : ¬f 56 → ¬f 116 → ¬f 119 → f 120 → False := fun u56 u116 u119 u120 => p6701 u56 h88 h104 u116 u119 u120 h128
    have q6834 : ¬f 59 → ¬f 91 → f 123 → ¬f 124 → ¬f 127 → False := fun u59 u91 u123 u124 u127 => p6834 u59 u91 h115 h121 u123 u124 u127
    have q6954 : f 94 → f 110 → f 118 → False := fun u94 u110 u118 => p6954 u94 u110 u118 h126
    have q17171 : ¬f 12 → ¬f 76 → False := fun u12 u76 => p17171 u12 u76 h97
    have q17224 : ¬f 20 → ¬f 84 → False := fun u20 u84 => p17224 u20 u84 h97
    have q17225 : ¬f 20 → ¬f 36 → ¬f 84 → ¬f 100 → False := fun u20 u36 u84 u100 => p17225 u20 u36 u84 u100
    have q17232 : ¬f 20 → ¬f 60 → ¬f 84 → ¬f 124 → False := fun u20 u60 u84 u124 => p17232 u20 u60 u84 u124
    have q17240 : ¬f 22 → ¬f 86 → False := fun u22 u86 => p17240 u22 u86 h97
    have q17255 : ¬f 23 → ¬f 87 → False := fun u23 u87 => p17255 u23 u87 h97
    have q17269 : ¬f 26 → ¬f 90 → False := fun u26 u90 => p17269 u26 u90 h97
    have q17282 : ¬f 27 → ¬f 91 → False := fun u27 u91 => p17282 u27 u91 h97
    have q17306 : ¬f 36 → ¬f 100 → False := fun u36 u100 => p17306 u36 h97 u100
    have q17308 : ¬f 38 → ¬f 102 → False := fun u38 u102 => p17308 u38 h97 u102
    have q17310 : ¬f 39 → ¬f 103 → False := fun u39 u103 => p17310 u39 h97 u103
    have q17312 : ¬f 42 → ¬f 106 → False := fun u42 u106 => p17312 u42 h97 u106
    have q17314 : ¬f 43 → ¬f 107 → False := fun u43 u107 => p17314 u43 h97 u107
    have q17318 : ¬f 56 → ¬f 120 → False := fun u56 u120 => p17318 u56 h97 u120
    have q17320 : ¬f 60 → ¬f 124 → False := fun u60 u124 => p17320 u60 h97 u124
    have q17331 : ¬f 36 → ¬f 60 → ¬f 100 → ¬f 124 → False := fun u36 u60 u100 u124 => p17331 u36 u60 u100 u124
    have q54594 : ¬f 36 → f 76 → f 100 → ¬f 108 → False := fun u36 u76 u100 u108 => q5812 u36 (fun tmp => q4308 tmp u76 u100) u100 u108
    have q57287 : f 106 → ¬f 108 → False := fun u106 u108 => q6346 u108 (fun tmp => q6241 u106 tmp)
    have q72426 : ¬f 56 → f 86 → ¬f 116 → f 120 → False := fun u56 u86 u116 u120 => q6700 u56 u116 (fun tmp => q6599 u86 tmp u120) u120
    have q75819 : ¬f 32 → f 90 → False := fun u32 u90 => q5618 u32 (fun tmp => q5514 u90 tmp)
    have q95026 : ¬f 10 → ¬f 18 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → f 140 → False := fun u10 u18 u26 u28 u30 u58 u90 u140 => q1482 u10 u18 u26 u28 u30 u58 u90 (fun tmp => q1500 u140 tmp)
    have q95366 : ¬f 10 → f 12 → ¬f 18 → f 26 → ¬f 28 → ¬f 30 → ¬f 44 → ¬f 58 → ¬f 76 → ¬f 90 → False := fun u10 u12 u18 u26 u28 u30 u44 u58 u76 u90 => q668 u10 u12 u28 u44 u76 (fun tmp => q95026 u10 u18 u26 u28 u30 u58 u90 tmp)
    have q95553 : f 94 → ¬f 111 → f 118 → False := fun u94 u111 u118 => q6348 (fun tmp => q6954 u94 tmp u118) u111
    have q98651 : ¬f 32 → f 93 → f 95 → False := fun u32 u93 u95 => q5618 u32 (fun tmp => q5454 u93 tmp u95)
    have q98652 : ¬f 32 → f 93 → False := fun u32 u93 => q5619 u32 (fun tmp => q98651 u32 u93 tmp)
    have q112257 : f 20 → f 52 → ¬f 60 → ¬f 100 → f 116 → ¬f 124 → False := fun u20 u52 u60 u100 u116 u124 => q17331 (fun tmp => q3208 u20 tmp u52 u116) u60 u100 u124
    have q112258 : f 20 → f 52 → ¬f 100 → f 116 → ¬f 124 → False := fun u20 u52 u100 u116 u124 => q112257 u20 u52 (fun tmp => q3207 u20 u52 tmp u116) u100 u116 u124
    have q112259 : ¬f 20 → f 36 → f 52 → ¬f 84 → f 116 → ¬f 124 → False := fun u20 u36 u52 u84 u116 u124 => q17232 u20 (fun tmp => q3206 u36 u52 tmp u116) u84 u124
    have q112260 : ¬f 20 → f 52 → ¬f 84 → ¬f 100 → f 116 → ¬f 124 → False := fun u20 u52 u84 u100 u116 u124 => q17225 u20 (fun tmp => q112259 u20 tmp u52 u84 u116 u124) u84 u100
    have q112261 : f 52 → ¬f 84 → ¬f 100 → f 116 → ¬f 124 → False := fun u52 u84 u100 u116 u124 => q112260 (fun tmp => q112258 tmp u52 u100 u116 u124) u52 u84 u100 u116 u124
    have q117002 : ¬f 78 → ¬f 93 → f 95 → ¬f 109 → f 111 → False := fun u78 u93 u95 u109 u111 => q4757 u78 (fun tmp => q4831 tmp u95 u111) u93 u109
    have q117767 : ¬f 39 → ¬f 71 → ¬f 111 → False := fun u39 u71 u111 => q17310 u39 (fun tmp => q5950 u39 u71 tmp u111)
    have q118900 : ¬f 36 → ¬f 108 → ¬f 116 → False := fun u36 u108 u116 => q17306 u36 (fun tmp => q5813 u36 tmp u108 u116)
    have q119736 : f 52 → ¬f 100 → f 116 → f 120 → ¬f 124 → False := fun u52 u100 u116 u120 u124 => q112261 u52 (fun tmp => q6521 u52 tmp u116 u120) u100 u116 u124
    have q119737 : f 52 → f 116 → f 120 → ¬f 124 → False := fun u52 u116 u120 u124 => q119736 u52 (fun tmp => q6520 u52 tmp u116 u120) u116 u120 u124
    have q119899 : f 52 → ¬f 56 → f 116 → ¬f 124 → False := fun u52 u56 u116 u124 => q17318 u56 (fun tmp => q119737 u52 u116 tmp u124)
    have q119900 : f 52 → f 60 → f 116 → ¬f 124 → False := fun u52 u60 u116 u124 => q119899 u52 (fun tmp => q3201 u52 tmp u60 u116) u116 u124
    have q119901 : f 52 → f 116 → ¬f 124 → False := fun u52 u116 u124 => q17320 (fun tmp => q119900 u52 tmp u116 u124) u124
    have q120608 : ¬f 39 → f 103 → ¬f 111 → f 120 → f 127 → False := fun u39 u103 u111 u120 u127 => q5951 u39 u103 u111 (fun tmp => q6631 u103 tmp u120 u127)
    have q121741 : ¬f 38 → f 102 → ¬f 110 → f 120 → False := fun u38 u102 u110 u120 => q5906 u38 u102 u110 (fun tmp => q6598 u102 tmp u120)
    have q123622 : ¬f 36 → ¬f 68 → f 84 → f 100 → f 120 → False := fun u36 u68 u84 u100 u120 => q5811 u36 u68 u100 (fun tmp => q6519 u84 u100 tmp u120)
    have q123625 : ¬f 36 → ¬f 68 → f 84 → f 120 → False := fun u36 u68 u84 u120 => q17306 u36 (fun tmp => q123622 u36 u68 u84 tmp u120)
    have q123888 : f 100 → f 106 → False := fun u100 u106 => q57287 u106 (fun tmp => q6152 u100 u106 tmp)
    have q123890 : ¬f 36 → f 106 → False := fun u36 u106 => q17306 u36 (fun tmp => q123888 tmp u106)
    have q123893 : ¬f 36 → ¬f 42 → False := fun u36 u42 => q17312 u42 (fun tmp => q123890 u36 tmp)
    have q124557 : ¬f 38 → ¬f 110 → f 120 → False := fun u38 u110 u120 => q17308 u38 (fun tmp => q121741 u38 tmp u110 u120)
    have q124558 : f 36 → ¬f 110 → f 120 → False := fun u36 u110 u120 => q124557 (fun tmp => q2360 u36 tmp) u110 u120
    have q125185 : ¬f 42 → f 110 → False := fun u42 u110 => q17312 u42 (fun tmp => q6241 tmp u110)
    have q125321 : ¬f 42 → ¬f 110 → f 120 → False := fun u42 u110 u120 => q123893 (fun tmp => q124558 tmp u110 u120) u42
    have q125330 : ¬f 42 → f 120 → False := fun u42 u120 => q125321 u42 (fun tmp => q125185 u42 tmp) u120
    have q125879 : f 36 → ¬f 120 → False := fun u36 u120 => q17318 (fun tmp => q2371 u36 tmp) u120
    have q125880 : f 36 → ¬f 42 → False := fun u36 u42 => q125879 u36 (fun tmp => q125330 u42 tmp)
    have q125890 : ¬f 42 → False := fun u42 => q123893 (fun tmp => q125880 tmp u42) u42
    have q131687 : ¬f 36 → f 76 → ¬f 108 → False := fun u36 u76 u108 => q17306 u36 (fun tmp => q54594 u36 u76 tmp u108)
    have q131688 : f 56 → f 76 → ¬f 108 → False := fun u56 u76 u108 => q131687 (fun tmp => q2371 tmp u56) u76 u108
    have q135013 : ¬f 38 → ¬f 110 → ¬f 118 → False := fun u38 u110 u118 => q17308 u38 (fun tmp => q5906 u38 tmp u110 u118)
    have q142162 : f 55 → ¬f 87 → f 119 → False := fun u55 u87 u119 => q17255 (fun tmp => q3422 tmp u55 u119) u87
    have q142163 : f 55 → f 119 → f 120 → False := fun u55 u119 u120 => q142162 u55 (fun tmp => q6636 u55 tmp u119 u120) u119
    have q144289 : ¬f 32 → f 90 → False := fun u32 u90 => q5618 u32 (fun tmp => q5514 u90 tmp)
    have q144290 : ¬f 26 → ¬f 32 → False := fun u26 u32 => q17269 u26 (fun tmp => q144289 u32 tmp)
    have q158035 : ¬f 36 → f 84 → f 100 → f 120 → False := fun u36 u84 u100 u120 => q123625 u36 (fun tmp => q4310 tmp u84 u100) u84 u120
    have q171642 : ¬f 36 → f 84 → f 120 → False := fun u36 u84 u120 => q17306 u36 (fun tmp => q158035 u36 u84 tmp u120)
    have q183669 : ¬f 39 → f 103 → f 120 → f 127 → False := fun u39 u103 u120 u127 => q120608 u39 u103 (fun tmp => q6277 u103 tmp u127) u120 u127
    have q183670 : ¬f 39 → f 120 → f 127 → False := fun u39 u120 u127 => q17310 u39 (fun tmp => q183669 u39 tmp u120 u127)
    have q188070 : ¬f 36 → f 52 → f 116 → f 124 → False := fun u36 u52 u116 u124 => q17306 u36 (fun tmp => q6523 u52 tmp u116 u124)
    have q188071 : f 52 → f 56 → f 116 → f 124 → False := fun u52 u56 u116 u124 => q188070 (fun tmp => q3203 tmp u52 u56 u116) u52 u116 u124
    have q188347 : ¬f 36 → f 100 → ¬f 116 → f 124 → False := fun u36 u100 u116 u124 => q118900 u36 (fun tmp => q6162 u100 tmp u124) u116
    have q188348 : ¬f 36 → ¬f 116 → f 124 → False := fun u36 u116 u124 => q17306 u36 (fun tmp => q188347 u36 tmp u116 u124)
    have q191208 : f 52 → f 116 → f 120 → False := fun u52 u116 u120 => q119737 u52 u116 u120 (fun tmp => q6518 u52 u116 u120 tmp)
    have q191223 : f 52 → f 56 → f 116 → False := fun u52 u56 u116 => q119901 u52 u116 (fun tmp => q188071 u52 u56 u116 tmp)
    have q191425 : ¬f 38 → f 102 → ¬f 118 → False := fun u38 u102 u118 => q135013 u38 (fun tmp => q6244 u102 tmp) u118
    have q191426 : ¬f 38 → ¬f 118 → False := fun u38 u118 => q17308 u38 (fun tmp => q191425 u38 tmp u118)
    have q195005 : ¬f 79 → ¬f 93 → ¬f 109 → f 110 → False := fun u79 u93 u109 u110 => q4757 (fun tmp => q6247 tmp u110) u79 u93 u109
    have q195006 : ¬f 79 → ¬f 93 → f 110 → False := fun u79 u93 u110 => q195005 u79 u93 (fun tmp => q6227 tmp u110) u110
    have q195266 : f 38 → ¬f 100 → False := fun u38 u100 => q17306 (fun tmp => q2360 tmp u38) u100
    have q217744 : ¬f 32 → f 86 → False := fun u32 u86 => q5618 u32 (fun tmp => q5517 u86 tmp)
    have q221815 : ¬f 32 → ¬f 78 → f 95 → ¬f 109 → f 111 → False := fun u32 u78 u95 u109 u111 => q117002 u78 (fun tmp => q98652 u32 tmp) u95 u109 u111
    have q221816 : ¬f 32 → ¬f 78 → ¬f 109 → f 111 → False := fun u32 u78 u109 u111 => q5619 u32 (fun tmp => q221815 u32 u78 tmp u109 u111)
    have q228798 : ¬f 11 → f 12 → f 26 → ¬f 28 → f 42 → ¬f 44 → ¬f 76 → ¬f 140 → False := fun u11 u12 u26 u28 u42 u44 u76 u140 => q670 (fun tmp => q542 tmp u12 u26 u42) u11 u12 u28 u44 u76 u140
    have q228936 : ¬f 10 → f 12 → f 27 → ¬f 28 → f 43 → ¬f 44 → ¬f 76 → ¬f 140 → False := fun u10 u12 u27 u28 u43 u44 u76 u140 => q670 u10 (fun tmp => q588 tmp u12 u27 u43) u12 u28 u44 u76 u140
    have q228937 : ¬f 10 → f 12 → f 26 → f 27 → f 43 → ¬f 44 → ¬f 76 → ¬f 140 → False := fun u10 u12 u26 u27 u43 u44 u76 u140 => q228936 u10 u12 u27 (fun tmp => q1570 u12 u26 u27 tmp) u43 u44 u76 u140
    have q228973 : ¬f 10 → f 12 → f 26 → f 27 → f 42 → f 43 → ¬f 76 → ¬f 140 → False := fun u10 u12 u26 u27 u42 u43 u76 u140 => q228937 u10 u12 u26 u27 u43 (fun tmp => q2619 u12 u42 u43 tmp) u76 u140
    have q228974 : f 12 → f 26 → f 27 → f 42 → f 43 → ¬f 76 → ¬f 140 → False := fun u12 u26 u27 u42 u43 u76 u140 => q228973 (fun tmp => q542 tmp u12 u26 u42) u12 u26 u27 u42 u43 u76 u140
    have q229211 : f 26 → ¬f 28 → f 42 → ¬f 44 → ¬f 52 → ¬f 59 → f 60 → ¬f 124 → ¬f 188 → False := fun u26 u28 u42 u44 u52 u59 u60 u124 u188 => q3791 u28 u44 u52 (fun tmp => q3629 u26 u42 tmp u60) u59 u60 u124 u188
    have q229232 : f 12 → f 26 → ¬f 28 → f 42 → ¬f 52 → ¬f 59 → f 60 → ¬f 124 → ¬f 188 → False := fun u12 u26 u28 u42 u52 u59 u60 u124 u188 => q229211 u26 u28 u42 (fun tmp => q2638 u12 u42 tmp u60) u52 u59 u60 u124 u188
    have q240199 : f 12 → f 26 → f 42 → ¬f 52 → ¬f 59 → f 60 → ¬f 124 → ¬f 188 → False := fun u12 u26 u42 u52 u59 u60 u124 u188 => q229232 u12 u26 (fun tmp => q1590 u12 u26 tmp u60) u42 u52 u59 u60 u124 u188
    have q249357 : f 12 → ¬f 18 → f 26 → ¬f 28 → ¬f 30 → f 42 → ¬f 58 → ¬f 90 → ¬f 154 → False := fun u12 u18 u26 u28 u30 u42 u58 u90 u154 => q1482 (fun tmp => q542 tmp u12 u26 u42) u18 u26 u28 u30 u58 u90 u154
    have q249358 : f 12 → ¬f 18 → f 26 → ¬f 30 → f 42 → ¬f 58 → f 60 → ¬f 90 → ¬f 154 → False := fun u12 u18 u26 u30 u42 u58 u60 u90 u154 => q249357 u12 u18 u26 (fun tmp => q1590 u12 u26 tmp u60) u30 u42 u58 u90 u154
    have q280758 : ¬f 32 → f 87 → f 91 → False := fun u32 u87 u91 => q5619 u32 (fun tmp => q5545 u87 u91 tmp)
    have q304214 : ¬f 32 → ¬f 78 → f 103 → f 111 → False := fun u32 u78 u103 u111 => q221816 u32 u78 (fun tmp => q6269 u103 tmp u111) u111
    have q304215 : ¬f 32 → f 94 → f 103 → f 111 → False := fun u32 u94 u103 u111 => q304214 u32 (fun tmp => q5519 tmp u94) u103 u111
    have q304216 : ¬f 32 → f 103 → f 111 → False := fun u32 u103 u111 => q5618 u32 (fun tmp => q304215 u32 tmp u103 u111)
    have q323793 : ¬f 11 → f 12 → f 26 → f 42 → ¬f 44 → f 60 → ¬f 76 → ¬f 140 → False := fun u11 u12 u26 u42 u44 u60 u76 u140 => q228798 u11 u12 u26 (fun tmp => q1590 u12 u26 tmp u60) u42 u44 u76 u140
    have q385593 : ¬f 10 → f 12 → f 20 → f 22 → f 26 → ¬f 28 → ¬f 30 → ¬f 44 → ¬f 58 → ¬f 76 → ¬f 90 → False := fun u10 u12 u20 u22 u26 u28 u30 u44 u58 u76 u90 => q95366 u10 u12 (fun tmp => q985 tmp u20 u22 u26) u26 u28 u30 u44 u58 u76 u90
    have q509695 : ¬f 26 → ¬f 32 → False := fun u26 u32 => q17269 u26 (fun tmp => q75819 u32 tmp)
    have q509697 : f 12 → ¬f 32 → f 42 → ¬f 52 → ¬f 59 → f 60 → ¬f 124 → ¬f 188 → False := fun u12 u32 u42 u52 u59 u60 u124 u188 => q509695 (fun tmp => q240199 u12 tmp u42 u52 u59 u60 u124 u188) u32
    have q509700 : f 12 → ¬f 32 → ¬f 52 → ¬f 59 → f 60 → ¬f 124 → ¬f 188 → False := fun u12 u32 u52 u59 u60 u124 u188 => q125890 (fun tmp => q509697 u12 u32 tmp u52 u59 u60 u124 u188)
    have q514875 : f 52 → f 116 → ¬f 120 → False := fun u52 u116 u120 => q17318 (fun tmp => q191223 u52 tmp u116) u120
    have q514876 : f 52 → f 116 → False := fun u52 u116 => q514875 u52 u116 (fun tmp => q191208 u52 u116 tmp)
    have q516115 : ¬f 38 → f 102 → f 120 → False := fun u38 u102 u120 => q191426 u38 (fun tmp => q6598 u102 tmp u120)
    have q516612 : ¬f 38 → f 120 → False := fun u38 u120 => q17308 u38 (fun tmp => q516115 u38 tmp u120)
    have q518231 : f 12 → f 28 → ¬f 32 → f 60 → False := fun u12 u28 u32 u60 => q144290 (fun tmp => q1590 u12 tmp u28 u60) u32
    have q518232 : f 12 → f 28 → f 60 → False := fun u12 u28 u60 => q518231 u12 u28 (fun tmp => q1596 u12 u28 tmp u60) u60
    have q527046 : f 60 → ¬f 120 → False := fun u60 u120 => q17318 (fun tmp => q4053 tmp u60) u120
    have q527395 : ¬f 60 → f 76 → f 108 → False := fun u60 u76 u108 => q17320 u60 (fun tmp => q6165 u76 u108 tmp)
    have q527396 : f 76 → f 108 → ¬f 120 → False := fun u76 u108 u120 => q527395 (fun tmp => q527046 tmp u120) u76 u108
    have q531207 : f 71 → ¬f 93 → f 95 → f 110 → False := fun u71 u93 u95 u110 => q195006 (fun tmp => q4828 u71 tmp u95) u93 u110
    have q531208 : f 71 → ¬f 93 → f 95 → ¬f 111 → False := fun u71 u93 u95 u111 => q6348 (fun tmp => q531207 u71 u93 u95 tmp) u111
    have q531209 : ¬f 39 → ¬f 93 → f 95 → ¬f 111 → False := fun u39 u93 u95 u111 => q117767 u39 (fun tmp => q531208 tmp u93 u95 u111) u111
    have q531210 : ¬f 32 → ¬f 39 → ¬f 93 → f 95 → f 103 → False := fun u32 u39 u93 u95 u103 => q531209 u39 u93 u95 (fun tmp => q304216 u32 u103 tmp)
    have q531211 : ¬f 32 → ¬f 39 → ¬f 93 → f 95 → False := fun u32 u39 u93 u95 => q17310 u39 (fun tmp => q531210 u32 u39 u93 u95 tmp)
    have q531214 : ¬f 32 → ¬f 39 → f 95 → False := fun u32 u39 u95 => q531211 u32 u39 (fun tmp => q98652 u32 tmp) u95
    have q531283 : f 36 → f 120 → False := fun u36 u120 => q516612 (fun tmp => q2360 u36 tmp) u120
    have q531293 : f 36 → f 76 → f 108 → False := fun u36 u76 u108 => q527396 u76 u108 (fun tmp => q531283 u36 tmp)
    have q531294 : f 76 → ¬f 100 → f 108 → False := fun u76 u100 u108 => q17306 (fun tmp => q531293 tmp u76 u108) u100
    have q531295 : f 76 → f 108 → False := fun u76 u108 => q531294 u76 (fun tmp => q6163 u76 tmp u108) u108
    have q536669 : f 36 → f 120 → False := fun u36 u120 => q516612 (fun tmp => q2360 u36 tmp) u120
    have q536681 : f 76 → ¬f 108 → f 120 → False := fun u76 u108 u120 => q131687 (fun tmp => q536669 tmp u120) u76 u108
    have q536682 : ¬f 56 → f 76 → ¬f 108 → False := fun u56 u76 u108 => q17318 u56 (fun tmp => q536681 u76 u108 tmp)
    have q536690 : ¬f 56 → f 76 → False := fun u56 u76 => q536682 u56 u76 (fun tmp => q531295 u76 tmp)
    have q540145 : f 76 → ¬f 108 → False := fun u76 u108 => q536690 (fun tmp => q131688 tmp u76 u108) u76
    have q540151 : f 76 → False := fun u76 => q540145 u76 (fun tmp => q531295 u76 tmp)
    have q562829 : ¬f 32 → f 90 → False := fun u32 u90 => q5618 u32 (fun tmp => q5514 u90 tmp)
    have q564601 : ¬f 43 → ¬f 75 → f 107 → f 111 → ¬f 123 → False := fun u43 u75 u107 u111 u123 => q6129 u43 u75 u107 (fun tmp => q6134 u107 tmp u111) u123
    have q564602 : ¬f 43 → ¬f 75 → f 107 → ¬f 123 → False := fun u43 u75 u107 u123 => q6127 u43 u75 u107 (fun tmp => q564601 u43 u75 u107 tmp u123) u123
    have q567188 : ¬f 18 → f 22 → ¬f 30 → ¬f 54 → ¬f 86 → f 154 → False := fun u18 u22 u30 u54 u86 u154 => q1245 u18 u22 u30 u54 u86 (fun tmp => q1505 tmp u154)
    have q567189 : f 12 → ¬f 18 → f 22 → f 26 → ¬f 30 → f 42 → ¬f 54 → ¬f 58 → f 60 → ¬f 86 → ¬f 90 → False := fun u12 u18 u22 u26 u30 u42 u54 u58 u60 u86 u90 => q249358 u12 u18 u26 u30 u42 u58 u60 u90 (fun tmp => q567188 u18 u22 u30 u54 u86 tmp)
    have q567190 : f 12 → f 20 → f 22 → f 26 → ¬f 30 → f 42 → ¬f 54 → ¬f 58 → f 60 → ¬f 86 → ¬f 90 → False := fun u12 u20 u22 u26 u30 u42 u54 u58 u60 u86 u90 => q567189 u12 (fun tmp => q985 tmp u20 u22 u26) u22 u26 u30 u42 u54 u58 u60 u86 u90
    have q568084 : f 28 → f 60 → ¬f 76 → False := fun u28 u60 u76 => q17171 (fun tmp => q518232 tmp u28 u60) u76
    have q568085 : f 28 → f 60 → False := fun u28 u60 => q568084 u28 u60 (fun tmp => q540151 tmp)
    have q573218 : ¬f 43 → ¬f 75 → ¬f 123 → False := fun u43 u75 u123 => q17314 u43 (fun tmp => q564602 u43 u75 tmp u123)
    have q578078 : ¬f 36 → f 100 → f 120 → f 124 → False := fun u36 u100 u120 u124 => q188348 u36 (fun tmp => q6516 u100 tmp u120 u124) u124
    have q580943 : ¬f 32 → ¬f 55 → ¬f 87 → f 111 → f 119 → ¬f 127 → False := fun u32 u55 u87 u111 u119 u127 => q6657 u55 u87 (fun tmp => q304216 u32 tmp u111) u119 u127
    have q594859 : ¬f 32 → ¬f 55 → f 91 → f 111 → f 119 → ¬f 127 → False := fun u32 u55 u91 u111 u119 u127 => q580943 u32 u55 (fun tmp => q280758 u32 tmp u91) u111 u119 u127
    have q594905 : f 38 → f 84 → f 120 → False := fun u38 u84 u120 => q171642 (fun tmp => q2360 tmp u38) u84 u120
    have q594906 : f 84 → f 120 → False := fun u84 u120 => q516612 (fun tmp => q594905 tmp u84 u120) u120
    have q594909 : ¬f 56 → f 84 → False := fun u56 u84 => q17318 u56 (fun tmp => q594906 u84 tmp)
    have q594910 : f 52 → f 60 → f 84 → False := fun u52 u60 u84 => q594909 (fun tmp => q3216 u52 tmp u60) u84
    have q594911 : f 52 → f 84 → ¬f 124 → False := fun u52 u84 u124 => q17320 (fun tmp => q594910 u52 tmp u84) u124
    have q594914 : ¬f 32 → ¬f 55 → f 91 → f 94 → f 118 → f 119 → ¬f 127 → False := fun u32 u55 u91 u94 u118 u119 u127 => q95553 u94 (fun tmp => q594859 u32 u55 u91 tmp u119 u127) u118
    have q594915 : ¬f 32 → ¬f 55 → f 91 → f 118 → f 119 → ¬f 127 → False := fun u32 u55 u91 u118 u119 u127 => q5618 u32 (fun tmp => q594914 u32 u55 u91 tmp u118 u119 u127)
    have q594918 : f 11 → f 12 → f 27 → ¬f 43 → ¬f 123 → False := fun u11 u12 u27 u43 u123 => q573218 u43 (fun tmp => q589 u11 u12 u27 tmp) u123
    have q594950 : f 12 → f 20 → f 22 → ¬f 30 → f 42 → ¬f 54 → ¬f 58 → f 60 → ¬f 86 → ¬f 90 → False := fun u12 u20 u22 u30 u42 u54 u58 u60 u86 u90 => q17269 (fun tmp => q567190 u12 u20 u22 tmp u30 u42 u54 u58 u60 u86 u90) u90
    have q594951 : f 12 → f 20 → f 22 → ¬f 30 → f 42 → ¬f 54 → ¬f 58 → f 60 → ¬f 86 → f 94 → False := fun u12 u20 u22 u30 u42 u54 u58 u60 u86 u94 => q594950 u12 u20 u22 u30 u42 u54 u58 u60 u86 (fun tmp => q5514 tmp u94)
    have q594952 : f 12 → f 20 → f 22 → f 42 → ¬f 54 → ¬f 58 → f 60 → ¬f 86 → f 94 → False := fun u12 u20 u22 u42 u54 u58 u60 u86 u94 => q594951 u12 u20 u22 (fun tmp => q5521 tmp u94) u42 u54 u58 u60 u86 u94
    have q594953 : f 12 → f 20 → f 22 → ¬f 54 → ¬f 58 → f 60 → ¬f 86 → f 94 → False := fun u12 u20 u22 u54 u58 u60 u86 u94 => q125890 (fun tmp => q594952 u12 u20 u22 tmp u54 u58 u60 u86 u94)
    have q594954 : f 20 → f 22 → ¬f 54 → ¬f 58 → f 60 → ¬f 76 → ¬f 86 → f 94 → False := fun u20 u22 u54 u58 u60 u76 u86 u94 => q17171 (fun tmp => q594953 tmp u20 u22 u54 u58 u60 u86 u94) u76
    have q594955 : f 20 → f 22 → ¬f 54 → ¬f 58 → f 60 → ¬f 86 → f 94 → False := fun u20 u22 u54 u58 u60 u86 u94 => q594954 u20 u22 u54 u58 u60 (fun tmp => q540151 tmp) u86 u94
    have q594957 : f 20 → ¬f 54 → ¬f 58 → f 60 → ¬f 86 → f 94 → False := fun u20 u54 u58 u60 u86 u94 => q17240 (fun tmp => q594955 u20 tmp u54 u58 u60 u86 u94) u86
    have q595114 : f 20 → ¬f 32 → ¬f 54 → ¬f 58 → f 60 → ¬f 86 → False := fun u20 u32 u54 u58 u60 u86 => q5618 u32 (fun tmp => q594957 u20 u54 u58 u60 u86 tmp)
    have q595125 : ¬f 32 → ¬f 54 → ¬f 58 → f 60 → ¬f 84 → ¬f 86 → False := fun u32 u54 u58 u60 u84 u86 => q17224 (fun tmp => q595114 tmp u32 u54 u58 u60 u86) u84
    have q595126 : ¬f 32 → f 52 → ¬f 54 → ¬f 58 → f 60 → ¬f 86 → ¬f 124 → False := fun u32 u52 u54 u58 u60 u86 u124 => q595125 u32 u54 u58 u60 (fun tmp => q594911 u52 tmp u124) u86
    have q595136 : ¬f 32 → f 52 → ¬f 54 → f 60 → ¬f 86 → ¬f 124 → False := fun u32 u52 u54 u60 u86 u124 => q595126 u32 u52 u54 (fun tmp => q3769 u52 tmp u60) u60 u86 u124
    have q595144 : ¬f 32 → f 52 → f 60 → ¬f 86 → f 118 → f 120 → ¬f 124 → False := fun u32 u52 u60 u86 u118 u120 u124 => q595136 u32 u52 (fun tmp => q6600 tmp u118 u120) u60 u86 u124
    have q595145 : ¬f 32 → f 52 → ¬f 56 → f 60 → ¬f 86 → ¬f 116 → f 120 → ¬f 124 → False := fun u32 u52 u56 u60 u86 u116 u120 u124 => q6700 u56 u116 (fun tmp => q595144 u32 u52 u60 u86 tmp u120 u124) u120
    have q595150 : ¬f 32 → f 52 → ¬f 56 → f 60 → ¬f 116 → f 120 → ¬f 124 → False := fun u32 u52 u56 u60 u116 u120 u124 => q595145 u32 u52 u56 u60 (fun tmp => q72426 u56 tmp u116 u120) u116 u120 u124
    have q595152 : ¬f 32 → f 52 → ¬f 56 → f 60 → f 120 → ¬f 124 → False := fun u32 u52 u56 u60 u120 u124 => q595150 u32 u52 u56 u60 (fun tmp => q514876 u52 tmp) u120 u124
    have q595156 : ¬f 32 → f 52 → ¬f 56 → f 60 → ¬f 124 → False := fun u32 u52 u56 u60 u124 => q17318 u56 (fun tmp => q595152 u32 u52 u56 u60 tmp u124)
    have q595157 : ¬f 32 → f 52 → f 60 → ¬f 124 → False := fun u32 u52 u60 u124 => q595156 u32 u52 (fun tmp => q3216 u52 tmp u60) u60 u124
    have q595158 : ¬f 32 → f 52 → ¬f 124 → False := fun u32 u52 u124 => q17320 (fun tmp => q595157 u32 u52 tmp u124) u124
    have q595345 : f 52 → f 60 → ¬f 124 → False := fun u52 u60 u124 => q595158 (fun tmp => q4055 tmp u60) u52 u124
    have q595361 : f 52 → ¬f 124 → False := fun u52 u124 => q17320 (fun tmp => q595345 u52 tmp u124) u124
    have q595365 : f 11 → f 12 → f 26 → f 27 → f 42 → ¬f 76 → ¬f 123 → ¬f 140 → False := fun u11 u12 u26 u27 u42 u76 u123 u140 => q594918 u11 u12 u27 (fun tmp => q228974 u12 u26 u27 u42 tmp u76 u140) u123
    have q595366 : f 12 → f 26 → f 27 → f 42 → ¬f 44 → f 60 → ¬f 76 → ¬f 123 → ¬f 140 → False := fun u12 u26 u27 u42 u44 u60 u76 u123 u140 => q323793 (fun tmp => q595365 tmp u12 u26 u27 u42 u76 u123 u140) u12 u26 u42 u44 u60 u76 u140
    have q595367 : f 12 → f 26 → f 27 → f 42 → ¬f 44 → ¬f 59 → f 60 → ¬f 76 → ¬f 91 → ¬f 124 → ¬f 127 → ¬f 140 → False := fun u12 u26 u27 u42 u44 u59 u60 u76 u91 u124 u127 u140 => q595366 u12 u26 u27 u42 u44 u60 u76 (fun tmp => q6834 u59 u91 tmp u124 u127) u140
    have q595368 : f 12 → f 26 → f 42 → ¬f 44 → ¬f 59 → f 60 → ¬f 76 → ¬f 91 → ¬f 124 → ¬f 127 → ¬f 140 → False := fun u12 u26 u42 u44 u59 u60 u76 u91 u124 u127 u140 => q17282 (fun tmp => q595367 u12 u26 tmp u42 u44 u59 u60 u76 u91 u124 u127 u140) u91
    have q595369 : f 12 → f 26 → f 42 → ¬f 44 → ¬f 59 → f 60 → ¬f 76 → ¬f 91 → ¬f 124 → ¬f 127 → f 188 → False := fun u12 u26 u42 u44 u59 u60 u76 u91 u124 u127 u188 => q595368 u12 u26 u42 u44 u59 u60 u76 u91 u124 u127 (fun tmp => q3802 tmp u188)
    have q595370 : f 12 → f 42 → ¬f 44 → ¬f 59 → f 60 → ¬f 76 → ¬f 90 → ¬f 91 → ¬f 124 → ¬f 127 → f 188 → False := fun u12 u42 u44 u59 u60 u76 u90 u91 u124 u127 u188 => q17269 (fun tmp => q595369 u12 tmp u42 u44 u59 u60 u76 u91 u124 u127 u188) u90
    have q595371 : f 12 → ¬f 32 → f 42 → ¬f 44 → ¬f 55 → ¬f 59 → f 60 → ¬f 76 → ¬f 90 → f 118 → f 119 → ¬f 124 → ¬f 127 → f 188 → False := fun u12 u32 u42 u44 u55 u59 u60 u76 u90 u118 u119 u124 u127 u188 => q595370 u12 u42 u44 u59 u60 u76 u90 (fun tmp => q594915 u32 u55 tmp u118 u119 u127) u124 u127 u188
    have q595372 : f 12 → ¬f 32 → f 42 → ¬f 44 → ¬f 52 → ¬f 55 → ¬f 59 → f 60 → ¬f 76 → ¬f 90 → f 118 → f 119 → ¬f 124 → ¬f 127 → False := fun u12 u32 u42 u44 u52 u55 u59 u60 u76 u90 u118 u119 u124 u127 => q509700 u12 u32 u52 u59 u60 u124 (fun tmp => q595371 u12 u32 u42 u44 u55 u59 u60 u76 u90 u118 u119 u124 u127 tmp)
    have q595373 : f 12 → ¬f 32 → f 42 → ¬f 44 → ¬f 52 → ¬f 55 → ¬f 59 → f 60 → ¬f 76 → f 118 → f 119 → ¬f 124 → ¬f 127 → False := fun u12 u32 u42 u44 u52 u55 u59 u60 u76 u118 u119 u124 u127 => q595372 u12 u32 u42 u44 u52 u55 u59 u60 u76 (fun tmp => q562829 u32 tmp) u118 u119 u124 u127
    have q595376 : f 12 → ¬f 32 → f 42 → ¬f 52 → ¬f 55 → ¬f 59 → f 60 → ¬f 76 → f 118 → f 119 → ¬f 124 → ¬f 127 → False := fun u12 u32 u42 u52 u55 u59 u60 u76 u118 u119 u124 u127 => q595373 u12 u32 u42 (fun tmp => q2638 u12 u42 tmp u60) u52 u55 u59 u60 u76 u118 u119 u124 u127
    have q595377 : ¬f 32 → f 42 → ¬f 52 → ¬f 55 → ¬f 59 → f 60 → ¬f 76 → f 118 → f 119 → ¬f 124 → ¬f 127 → False := fun u32 u42 u52 u55 u59 u60 u76 u118 u119 u124 u127 => q17171 (fun tmp => q595376 tmp u32 u42 u52 u55 u59 u60 u76 u118 u119 u124 u127) u76
    have q595378 : ¬f 32 → f 42 → ¬f 52 → ¬f 55 → ¬f 59 → f 60 → f 118 → f 119 → ¬f 124 → ¬f 127 → False := fun u32 u42 u52 u55 u59 u60 u118 u119 u124 u127 => q595377 u32 u42 u52 u55 u59 u60 (fun tmp => q540151 tmp) u118 u119 u124 u127
    have q595379 : ¬f 32 → ¬f 52 → ¬f 55 → ¬f 59 → f 60 → f 118 → f 119 → ¬f 124 → ¬f 127 → False := fun u32 u52 u55 u59 u60 u118 u119 u124 u127 => q125890 (fun tmp => q595378 u32 tmp u52 u55 u59 u60 u118 u119 u124 u127)
    have q595380 : ¬f 32 → ¬f 55 → ¬f 59 → f 60 → f 118 → f 119 → ¬f 124 → ¬f 127 → False := fun u32 u55 u59 u60 u118 u119 u124 u127 => q595379 u32 (fun tmp => q595361 tmp u124) u55 u59 u60 u118 u119 u124 u127
    have q595382 : ¬f 32 → ¬f 55 → f 60 → f 118 → f 119 → ¬f 124 → ¬f 127 → False := fun u32 u55 u60 u118 u119 u124 u127 => q595380 u32 u55 (fun tmp => q3722 tmp u60) u60 u118 u119 u124 u127
    have q595386 : ¬f 32 → ¬f 55 → ¬f 56 → f 60 → ¬f 116 → f 119 → f 120 → ¬f 124 → ¬f 127 → False := fun u32 u55 u56 u60 u116 u119 u120 u124 u127 => q6700 u56 u116 (fun tmp => q595382 u32 u55 u60 tmp u119 u124 u127) u120
    have q595389 : ¬f 32 → ¬f 56 → f 60 → ¬f 116 → f 119 → f 120 → ¬f 124 → ¬f 127 → False := fun u32 u56 u60 u116 u119 u120 u124 u127 => q595386 u32 (fun tmp => q142163 tmp u119 u120) u56 u60 u116 u119 u120 u124 u127
    have q595390 : ¬f 32 → ¬f 56 → f 60 → ¬f 116 → f 120 → ¬f 124 → ¬f 127 → False := fun u32 u56 u60 u116 u120 u124 u127 => q6701 u56 u116 (fun tmp => q595389 u32 u56 u60 u116 tmp u120 u124 u127) u120
    have q595393 : ¬f 56 → f 60 → ¬f 116 → f 120 → ¬f 124 → ¬f 127 → False := fun u56 u60 u116 u120 u124 u127 => q595390 (fun tmp => q4055 tmp u60) u56 u60 u116 u120 u124 u127
    have q595396 : f 60 → ¬f 116 → f 120 → ¬f 124 → ¬f 127 → False := fun u60 u116 u120 u124 u127 => q595393 (fun tmp => q4053 tmp u60) u60 u116 u120 u124 u127
    have q595397 : ¬f 116 → f 120 → ¬f 124 → ¬f 127 → False := fun u116 u120 u124 u127 => q17320 (fun tmp => q595396 tmp u116 u120 u124 u127) u124
    have q595599 : f 38 → f 84 → f 116 → f 120 → False := fun u38 u84 u116 u120 => q195266 u38 (fun tmp => q6519 u84 tmp u116 u120)
    have q595608 : f 84 → f 116 → f 120 → False := fun u84 u116 u120 => q516612 (fun tmp => q595599 tmp u84 u116 u120) u120
    have q595620 : f 84 → f 120 → ¬f 124 → ¬f 127 → False := fun u84 u120 u124 u127 => q595397 (fun tmp => q595608 u84 tmp u120) u120 u124 u127
    have q595621 : ¬f 10 → f 12 → f 20 → f 22 → f 26 → ¬f 28 → ¬f 30 → f 42 → ¬f 44 → f 60 → ¬f 76 → ¬f 90 → False := fun u10 u12 u20 u22 u26 u28 u30 u42 u44 u60 u76 u90 => q385593 u10 u12 u20 u22 u26 u28 u30 u44 (fun tmp => q3629 u26 u42 tmp u60) u76 u90
    have q595622 : f 12 → f 20 → f 22 → f 26 → ¬f 28 → ¬f 30 → f 42 → ¬f 44 → f 60 → ¬f 76 → ¬f 90 → False := fun u12 u20 u22 u26 u28 u30 u42 u44 u60 u76 u90 => q595621 (fun tmp => q542 tmp u12 u26 u42) u12 u20 u22 u26 u28 u30 u42 u44 u60 u76 u90
    have q595623 : f 12 → f 20 → f 22 → ¬f 28 → ¬f 30 → f 42 → ¬f 44 → f 60 → ¬f 76 → ¬f 90 → False := fun u12 u20 u22 u28 u30 u42 u44 u60 u76 u90 => q17269 (fun tmp => q595622 u12 u20 u22 tmp u28 u30 u42 u44 u60 u76 u90) u90
    have q595624 : f 12 → f 20 → f 22 → ¬f 28 → ¬f 30 → f 42 → ¬f 44 → f 60 → ¬f 76 → f 94 → False := fun u12 u20 u22 u28 u30 u42 u44 u60 u76 u94 => q595623 u12 u20 u22 u28 u30 u42 u44 u60 u76 (fun tmp => q5514 tmp u94)
    have q595625 : f 12 → f 20 → f 22 → ¬f 28 → f 42 → ¬f 44 → f 60 → ¬f 76 → f 94 → False := fun u12 u20 u22 u28 u42 u44 u60 u76 u94 => q595624 u12 u20 u22 u28 (fun tmp => q5521 tmp u94) u42 u44 u60 u76 u94
    have q595626 : f 12 → f 20 → ¬f 28 → f 42 → ¬f 44 → f 60 → ¬f 76 → ¬f 86 → f 94 → False := fun u12 u20 u28 u42 u44 u60 u76 u86 u94 => q17240 (fun tmp => q595625 u12 u20 tmp u28 u42 u44 u60 u76 u94) u86
    have q595627 : f 12 → f 20 → ¬f 28 → ¬f 32 → f 42 → ¬f 44 → f 60 → ¬f 76 → ¬f 86 → False := fun u12 u20 u28 u32 u42 u44 u60 u76 u86 => q5618 u32 (fun tmp => q595626 u12 u20 u28 u42 u44 u60 u76 u86 tmp)
    have q595628 : f 12 → f 20 → ¬f 28 → ¬f 32 → f 42 → ¬f 44 → f 60 → ¬f 76 → False := fun u12 u20 u28 u32 u42 u44 u60 u76 => q595627 u12 u20 u28 u32 u42 u44 u60 u76 (fun tmp => q217744 u32 tmp)
    have q595629 : f 12 → f 20 → ¬f 28 → ¬f 32 → f 42 → f 60 → ¬f 76 → False := fun u12 u20 u28 u32 u42 u60 u76 => q595628 u12 u20 u28 u32 u42 (fun tmp => q2638 u12 u42 tmp u60) u60 u76
    have q595630 : f 20 → ¬f 28 → ¬f 32 → f 42 → f 60 → ¬f 76 → False := fun u20 u28 u32 u42 u60 u76 => q17171 (fun tmp => q595629 tmp u20 u28 u32 u42 u60 u76) u76
    have q595631 : f 20 → ¬f 28 → ¬f 32 → f 42 → f 60 → False := fun u20 u28 u32 u42 u60 => q595630 u20 u28 u32 u42 u60 (fun tmp => q540151 tmp)
    have q595632 : f 20 → ¬f 28 → ¬f 32 → f 60 → False := fun u20 u28 u32 u60 => q125890 (fun tmp => q595631 u20 u28 u32 tmp u60)
    have q595674 : ¬f 28 → ¬f 32 → f 60 → ¬f 84 → False := fun u28 u32 u60 u84 => q17224 (fun tmp => q595632 tmp u28 u32 u60) u84
    have q595675 : ¬f 28 → ¬f 32 → f 60 → f 120 → ¬f 124 → ¬f 127 → False := fun u28 u32 u60 u120 u124 u127 => q595674 u28 u32 u60 (fun tmp => q595620 tmp u120 u124 u127)
    have q595676 : ¬f 32 → f 60 → f 120 → ¬f 124 → ¬f 127 → False := fun u32 u60 u120 u124 u127 => q595675 (fun tmp => q568085 tmp u60) u32 u60 u120 u124 u127
    have q595684 : f 60 → f 120 → ¬f 124 → ¬f 127 → False := fun u60 u120 u124 u127 => q595676 (fun tmp => q4055 tmp u60) u60 u120 u124 u127
    have q595692 : f 120 → ¬f 124 → ¬f 127 → False := fun u120 u124 u127 => q17320 (fun tmp => q595684 tmp u120 u124 u127) u124
    have q597370 : f 38 → f 120 → f 127 → False := fun u38 u120 u127 => q183670 (fun tmp => q2346 u38 tmp) u120 u127
    have q597372 : f 120 → f 127 → False := fun u120 u127 => q516612 (fun tmp => q597370 tmp u120 u127) u120
    have q597381 : f 120 → ¬f 124 → False := fun u120 u124 => q595692 u120 u124 (fun tmp => q597372 u120 tmp)
    have q597549 : f 60 → ¬f 120 → False := fun u60 u120 => q17318 (fun tmp => q4053 tmp u60) u120
    have q597550 : f 60 → ¬f 124 → False := fun u60 u124 => q597549 u60 (fun tmp => q597381 tmp u124)
    have q597552 : ¬f 124 → False := fun u124 => q17320 (fun tmp => q597550 tmp u124) u124
    have q600511 : ¬f 36 → f 120 → f 124 → False := fun u36 u120 u124 => q17306 u36 (fun tmp => q578078 u36 tmp u120 u124)
    have q600512 : f 38 → f 120 → f 124 → False := fun u38 u120 u124 => q600511 (fun tmp => q2360 tmp u38) u120 u124
    have q601067 : f 120 → f 124 → False := fun u120 u124 => q516612 (fun tmp => q600512 tmp u120 u124) u120
    have q601068 : f 120 → False := fun u120 => q597552 (fun tmp => q601067 u120 tmp)
    have q601070 : ¬f 32 → ¬f 39 → False := fun u32 u39 => q5619 u32 (fun tmp => q531214 u32 u39 tmp)
    have q601071 : ¬f 32 → f 56 → False := fun u32 u56 => q601070 u32 (fun tmp => q2355 tmp u56)
    have q601072 : f 56 → False := fun u56 => q601071 (fun tmp => q4058 tmp u56) u56
    have q601073 : ¬f 120 → False := fun u120 => q17318 (fun tmp => q601072 tmp) u120
    have q601074 : False := q601073 (fun tmp => q601068 tmp)
    exact q601074
  dsimp only
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact p601076
