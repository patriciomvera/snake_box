import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have p737 : (f 45 → f 109 → False) := by
    intro h1 h3
    have h0 : f 13 := basePin 12 (by simp) (by decide)
    have h2 : f 77 := alt 12 (by simp) (by decide)
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=44 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=44 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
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
  have p1570 : (f 12 → f 26 → f 27 → f 28 → False) := fun t12 t26 t27 t28 => upper 28 12 26 27 (by decide) t28 t12 t26 t27
  have p1587 : (f 12 → f 20 → f 26 → f 28 → False) := fun t12 t20 t26 t28 => upper 28 12 20 26 (by decide) t28 t12 t20 t26
  have p1730 : (f 30 → f 32 → f 62 → f 64 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=29 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h2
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
  have p1843 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False) := by
    intro n16 n24 n28 n31 n32 n64 n96 n160
    have r := n32
    change ∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n160 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n160 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (29 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (31 ^^^ q.val) = true →
            q.val=15 ∨ q.val=23 ∨ q.val=27 ∨ q.val=30 ∨ q.val=63 ∨ q.val=29 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n31 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n96 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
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
  have p2128 : (f 140 → f 164 → False) := exclude 11 35 (by decide +kernel)
  have p2619 : (f 12 → f 42 → f 43 → f 44 → False) := fun t12 t42 t43 t44 => upper 44 12 42 43 (by decide) t44 t12 t42 t43
  have p2844 : (f 39 → f 43 → f 47 → f 63 → False) := fun t39 t43 t47 t63 => upper 47 39 43 63 (by decide) t47 t39 t43 t63
  have p2848 : (f 43 → f 47 → f 63 → f 111 → False) := fun t43 t47 t63 t111 => upper 47 43 63 111 (by decide) t47 t43 t63 t111
  have p3200 : (f 20 → f 52 → f 56 → f 60 → False) := fun t20 t52 t56 t60 => upper 52 20 56 60 (by decide) t52 t20 t56 t60
  have p3201 : (f 52 → f 56 → f 60 → f 116 → False) := fun t52 t56 t60 t116 => upper 52 56 60 116 (by decide) t52 t56 t60 t116
  have p3202 : (f 20 → f 36 → f 52 → f 56 → False) := fun t20 t36 t52 t56 => upper 52 20 36 56 (by decide) t52 t20 t36 t56
  have p3203 : (f 36 → f 52 → f 56 → f 116 → False) := fun t36 t52 t56 t116 => upper 52 36 56 116 (by decide) t52 t36 t56 t116
  have p3206 : (f 36 → f 52 → f 60 → f 116 → False) := fun t36 t52 t60 t116 => upper 52 36 60 116 (by decide) t52 t36 t60 t116
  have p3207 : (f 20 → f 52 → f 60 → f 116 → False) := fun t20 t52 t60 t116 => upper 52 20 60 116 (by decide) t52 t20 t60 t116
  have p3208 : (f 20 → f 36 → f 52 → f 116 → False) := fun t20 t36 t52 t116 => upper 52 20 36 116 (by decide) t52 t20 t36 t116
  have p4440 : (f 71 → f 79 → f 103 → False) := fun t71 t79 t103 => upper 71 72 79 103 (by decide) t71 (alt 7 (by simp) (by decide)) t79 t103
  have p4482 : (f 70 → f 71 → False) := fun t70 t71 => upper 72 8 70 71 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t71
  have p4486 : (f 68 → f 71 → False) := fun t68 t71 => upper 72 8 68 71 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t71
  have p4489 : (f 71 → f 80 → False) := fun t71 t80 => upper 72 8 71 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t80
  have p4508 : (f 68 → f 104 → False) := fun t68 t104 => upper 72 8 68 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t104
  have p4519 : (¬f 68 → ¬f 70 → ¬f 71 → ¬f 80 → ¬f 88 → ¬f 104 → False) := by
    intro n68 n70 n71 n80 n88 n104
    have n72 := alt 7 (by simp) (by decide)
    have r := n72
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (7 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (7 ^^^ q.val) = true →
            q.val=3 ∨ q.val=5 ∨ q.val=6 ∨ q.val=15 ∨ q.val=23 ∨ q.val=39 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n68 ⟨j,t,sj⟩).elim
        · exact (n70 ⟨j,t,sj⟩).elim
        · exact (n71 ⟨j,t,sj⟩).elim
        · exact (n80 ⟨j,t,sj⟩).elim
        · exact (n88 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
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
  have p4864 : (f 79 → f 80 → f 112 → False) := fun t79 t80 t112 => upper 80 72 79 112 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t112
  have p4885 : (f 80 → f 96 → f 112 → False) := fun t80 t96 t112 => upper 80 72 96 112 (by decide) t80 (alt 7 (by simp) (by decide)) t96 t112
  have p5416 : (f 91 → f 92 → f 96 → f 124 → False) := fun t91 t92 t96 t124 => upper 92 91 96 124 (by decide) t92 t91 t96 t124
  have p5500 : (f 93 → f 94 → f 96 → f 126 → False) := fun t93 t94 t96 t126 => upper 94 93 96 126 (by decide) t94 t93 t96 t126
  have p5517 : (f 86 → f 94 → f 96 → f 126 → False) := fun t86 t94 t96 t126 => upper 94 86 96 126 (by decide) t94 t86 t96 t126
  have p5519 : (f 78 → f 94 → f 96 → f 126 → False) := fun t78 t94 t96 t126 => upper 94 78 96 126 (by decide) t94 t78 t96 t126
  have p5539 : (f 94 → f 96 → f 126 → f 128 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=29 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=63 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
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
  have p5543 : (f 93 → f 95 → f 96 → f 127 → False) := fun t93 t95 t96 t127 => upper 95 93 96 127 (by decide) t95 t93 t96 t127
  have p5547 : (f 91 → f 95 → f 96 → f 127 → False) := fun t91 t95 t96 t127 => upper 95 91 96 127 (by decide) t95 t91 t96 t127
  have p5552 : (f 79 → f 95 → f 96 → f 127 → False) := fun t79 t95 t96 t127 => upper 95 79 96 127 (by decide) t95 t79 t96 t127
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
  have p5623 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → ¬f 95 → f 96 → False) := by
    intro n32 n80 n88 n92 n94 n95 n96
    have r := n96
    change ∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (63 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (31 ^^^ q.val) = true →
            q.val=15 ∨ q.val=23 ∨ q.val=27 ∨ q.val=29 ∨ q.val=30 ∨ q.val=63 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n80 ⟨j,t,sj⟩).elim
        · exact (n88 ⟨j,t,sj⟩).elim
        · exact (n92 ⟨j,t,sj⟩).elim
        · exact (n94 ⟨j,t,sj⟩).elim
        · exact (n95 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n32 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5624 : (¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False) := by
    intro n80 n88 n92 n94 n95 n96 n128
    have r := n96
    change ∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (31 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (31 ^^^ q.val) = true →
            q.val=15 ∨ q.val=23 ∨ q.val=27 ∨ q.val=29 ∨ q.val=30 ∨ q.val=63 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n80 ⟨j,t,sj⟩).elim
        · exact (n88 ⟨j,t,sj⟩).elim
        · exact (n92 ⟨j,t,sj⟩).elim
        · exact (n94 ⟨j,t,sj⟩).elim
        · exact (n95 ⟨j,t,sj⟩).elim
        · exact (n128 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5637 : (f 97 → f 98 → False) := fun t97 t98 => upper 97 65 98 113 (by decide) t97 (alt 0 (by simp) (by decide)) t98 (alt 48 (by simp) (by decide))
  have p5647 : (f 97 → f 99 → False) := fun t97 t99 => upper 97 65 99 113 (by decide) t97 (alt 0 (by simp) (by decide)) t99 (alt 48 (by simp) (by decide))
  have p5653 : (f 97 → f 101 → False) := fun t97 t101 => upper 97 65 101 113 (by decide) t97 (alt 0 (by simp) (by decide)) t101 (alt 48 (by simp) (by decide))
  have p5656 : (f 97 → f 105 → False) := fun t97 t105 => upper 97 65 105 113 (by decide) t97 (alt 0 (by simp) (by decide)) t105 (alt 48 (by simp) (by decide))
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
  have p5966 : (f 103 → f 104 → f 112 → False) := fun t103 t104 t112 => upper 104 72 103 112 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t112
  have p5987 : (f 104 → f 112 → f 120 → False) := fun t104 t112 t120 => upper 104 72 112 120 (by decide) t104 (alt 7 (by simp) (by decide)) t112 t120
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
  have p6162 : (f 100 → f 108 → f 112 → f 124 → False) := fun t100 t108 t112 t124 => upper 108 100 112 124 (by decide) t108 t100 t112 t124
  have p6220 : (¬f 45 → ¬f 101 → ¬f 105 → f 109 → ¬f 110 → ¬f 111 → ¬f 125 → False) := by
    intro n45 n101 n105 n109 n110 n111 n125
    have r := n109
    change ∃ i, (z i).2.val=44 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (12 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (44 ^^^ q.val) = true →
            q.val=36 ∨ q.val=40 ∨ q.val=45 ∨ q.val=46 ∨ q.val=60 ∨ q.val=12 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n101 ⟨j,t,sj⟩).elim
        · exact (n105 ⟨j,t,sj⟩).elim
        · exact (n110 ⟨j,t,sj⟩).elim
        · exact (n111 ⟨j,t,sj⟩).elim
        · exact (n125 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n45 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6227 : (f 109 → f 110 → f 112 → f 126 → False) := fun t109 t110 t112 t126 => upper 110 109 112 126 (by decide) t110 t109 t112 t126
  have p6247 : (f 78 → f 110 → f 112 → f 126 → False) := fun t78 t110 t112 t126 => upper 110 78 112 126 (by decide) t110 t78 t112 t126
  have p6270 : (f 109 → f 111 → f 112 → f 127 → False) := fun t109 t111 t112 t127 => upper 111 109 112 127 (by decide) t111 t109 t112 t127
  have p6280 : (f 79 → f 111 → f 112 → f 127 → False) := fun t79 t111 t112 t127 => upper 111 79 112 127 (by decide) t111 t79 t112 t127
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
  have p6520 : (f 52 → f 100 → f 116 → f 120 → False) := fun t52 t100 t116 t120 => upper 116 52 100 120 (by decide) t116 t52 t100 t120
  have p6521 : (f 52 → f 84 → f 116 → f 120 → False) := fun t52 t84 t116 t120 => upper 116 52 84 120 (by decide) t116 t52 t84 t120
  have p6523 : (f 52 → f 100 → f 116 → f 124 → False) := fun t52 t100 t116 t124 => upper 116 52 100 124 (by decide) t116 t52 t100 t124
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
  have p6882 : (f 109 → f 125 → f 126 → f 127 → False) := fun t109 t125 t126 t127 => upper 125 109 126 127 (by decide) t125 t109 t126 t127
  have p6883 : (f 93 → f 125 → f 126 → f 127 → False) := fun t93 t125 t126 t127 => upper 125 93 126 127 (by decide) t125 t93 t126 t127
  have p7014 : (f 96 → f 124 → f 127 → f 128 → False) := fun t96 t124 t127 t128 => upper 128 96 124 127 (by decide) t128 t96 t124 t127
  have p7026 : (f 112 → f 120 → f 126 → f 128 → False) := fun t112 t120 t126 t128 => upper 128 112 120 126 (by decide) t128 t112 t120 t126
  have p7029 : (f 96 → f 112 → f 126 → f 128 → False) := fun t96 t112 t126 t128 => upper 128 96 112 126 (by decide) t128 t96 t112 t126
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
  have p17225 : (¬f 20 → ¬f 36 → ¬f 84 → ¬f 100 → False) := pair 19 35 (by decide +kernel)
  have p17232 : (¬f 20 → ¬f 60 → ¬f 84 → ¬f 124 → False) := pair 19 59 (by decide +kernel)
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
  have p17310 : (¬f 39 → f 97 → ¬f 103 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 38 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 38 (by decide) lo hi)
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
  have p67351 : (¬f 32 → ¬f 80 → ¬f 88 → f 91 → ¬f 92 → f 96 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5619 u0 u1 u2 u4 (fun tmp => p5547 u3 tmp u5 u6) u5 u7
  have p68501 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → f 96 → f 112 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5618 u0 u1 u2 u3 u4 u5 (fun tmp => p7029 u5 u6 u7 tmp)
  have p68502 : (¬f 32 → ¬f 88 → ¬f 92 → ¬f 94 → f 96 → f 112 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p68501 u0 (fun tmp => p4885 tmp u4 u5) u1 u2 u3 u4 u5 u6
  have p80320 : (¬f 69 → ¬f 73 → ¬f 78 → ¬f 93 → f 95 → f 96 → ¬f 109 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p4757 u0 u1 u2 (fun tmp => p5552 tmp u4 u5 u7) u3 u6
  have p80321 : (¬f 69 → ¬f 73 → ¬f 78 → f 95 → f 96 → ¬f 109 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p80320 u0 u1 u2 (fun tmp => p5543 tmp u3 u4 u6) u3 u4 u5 u6
  have p97579 : (¬f 101 → ¬f 105 → f 109 → ¬f 110 → ¬f 111 → ¬f 125 → False) := fun u0 u1 u2 u3 u4 u5 => p6220 (fun tmp => p737 tmp u2) u0 u1 u2 u3 u4 u5
  have p99551 : (¬f 69 → ¬f 73 → ¬f 78 → ¬f 79 → ¬f 109 → f 125 → f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p4757 u0 u1 u2 u3 (fun tmp => p6883 tmp u5 u6 u7) u4
  have p102254 : (¬f 69 → ¬f 73 → ¬f 79 → ¬f 93 → f 94 → f 96 → ¬f 109 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p4757 u0 u1 (fun tmp => p5519 tmp u4 u5 u7) u2 u3 u6
  have p102255 : (¬f 69 → ¬f 73 → ¬f 79 → f 94 → f 96 → ¬f 109 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p102254 u0 u1 u2 (fun tmp => p5500 tmp u3 u4 u6) u3 u4 u5 u6
  have p112234 : (¬f 4 → f 12 → ¬f 16 → f 26 → ¬f 28 → f 42 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p668 u0 (fun tmp => p542 tmp u1 u3 u5) u1 u2 u4 u6 u7 u8
  have p112257 : (f 20 → f 52 → ¬f 60 → ¬f 100 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p17331 (fun tmp => p3208 u0 tmp u1 u4) u2 u3 u5
  have p112258 : (f 20 → f 52 → ¬f 100 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p112257 u0 u1 (fun tmp => p3207 u0 u1 tmp u3) u2 u3 u4
  have p112259 : (¬f 20 → f 36 → f 52 → ¬f 84 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p17232 u0 (fun tmp => p3206 u1 u2 tmp u4) u3 u5
  have p112260 : (¬f 20 → f 52 → ¬f 84 → ¬f 100 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p17225 u0 (fun tmp => p112259 u0 tmp u1 u2 u4 u5) u2 u3
  have p112261 : (f 52 → ¬f 84 → ¬f 100 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p112260 (fun tmp => p112258 tmp u0 u2 u3 u4) u0 u1 u2 u3 u4
  have p112362 : (¬f 80 → f 86 → ¬f 88 → ¬f 92 → ¬f 95 → f 96 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5624 u0 u2 u3 (fun tmp => p5517 u1 tmp u5 u6) u4 u5 u7
  have p117222 : (¬f 36 → f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 108 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5813 u0 u2 u3 u4 (fun tmp => p4508 u1 tmp) u5 u6
  have p117223 : (¬f 36 → ¬f 98 → ¬f 99 → f 100 → ¬f 108 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 => p5810 u0 (fun tmp => p117222 u0 tmp u1 u2 u3 u4 u5) u1 u2 u3 u4 u5
  have p117767 : (¬f 39 → ¬f 71 → f 97 → ¬f 99 → ¬f 101 → ¬f 104 → ¬f 111 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p17310 u0 u2 (fun tmp => p5950 u0 u1 u3 u4 tmp u5 u6)
  have p118900 : (¬f 36 → f 97 → ¬f 98 → ¬f 99 → ¬f 108 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 => p17306 u0 u1 (fun tmp => p117223 u0 u2 u3 tmp u4 u5)
  have p118901 : (¬f 36 → f 97 → ¬f 99 → ¬f 108 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 => p118900 u0 u1 (fun tmp => p5637 u1 tmp) u2 u3 u4
  have p118902 : (¬f 36 → f 97 → ¬f 108 → ¬f 116 → False) := fun u0 u1 u2 u3 => p118901 u0 u1 (fun tmp => p5647 u1 tmp) u2 u3
  have p119736 : (f 52 → ¬f 100 → f 116 → f 120 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p112261 u0 (fun tmp => p6521 u0 tmp u2 u3) u1 u2 u4
  have p119737 : (f 52 → f 116 → f 120 → ¬f 124 → False) := fun u0 u1 u2 u3 => p119736 u0 (fun tmp => p6520 u0 tmp u1 u2) u1 u2 u3
  have p119899 : (f 52 → ¬f 56 → f 97 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p17318 u1 u2 (fun tmp => p119737 u0 u3 tmp u4)
  have p119900 : (f 52 → f 60 → f 97 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p119899 u0 (fun tmp => p3201 u0 tmp u1 u3) u2 u3 u4
  have p119901 : (f 52 → f 97 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 => p17320 (fun tmp => p119900 u0 tmp u1 u2 u3) u1 u3
  have p123325 : (¬f 73 → ¬f 79 → f 94 → f 96 → f 97 → ¬f 109 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p102255 (fun tmp => p17076 tmp u4) u0 u1 u2 u3 u5 u6
  have p123326 : (¬f 79 → f 94 → f 96 → f 97 → ¬f 109 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p123325 (fun tmp => p17141 tmp u3) u0 u1 u2 u3 u4 u5
  have p125334 : (¬f 39 → ¬f 71 → f 97 → ¬f 101 → ¬f 104 → ¬f 111 → False) := fun u0 u1 u2 u3 u4 u5 => p117767 u0 u1 u2 (fun tmp => p5647 u2 tmp) u3 u4 u5
  have p125335 : (¬f 39 → ¬f 71 → f 97 → ¬f 104 → ¬f 111 → False) := fun u0 u1 u2 u3 u4 => p125334 u0 u1 u2 (fun tmp => p5653 u2 tmp) u3 u4
  have p127316 : (¬f 16 → ¬f 24 → ¬f 28 → f 30 → ¬f 31 → f 32 → f 62 → ¬f 96 → ¬f 160 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p1843 u0 u1 u2 u4 u5 (fun tmp => p1730 u3 u5 u6 tmp) u7 u8
  have p127317 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 31 → f 32 → f 62 → ¬f 96 → ¬f 160 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p1847 u0 u1 u2 (fun tmp => p127316 u0 u1 u2 tmp u3 u4 u5 u6 u7) u3 u4 u6 u7
  have p132068 : (¬f 32 → ¬f 79 → ¬f 80 → ¬f 88 → ¬f 95 → f 96 → f 97 → ¬f 109 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5620 u0 u2 u3 (fun tmp => p123326 u1 tmp u5 u6 u7 u8) u4 u5 u9
  have p132069 : (¬f 32 → ¬f 69 → ¬f 73 → ¬f 78 → ¬f 79 → ¬f 80 → ¬f 88 → f 96 → f 97 → ¬f 109 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p132068 u0 u4 u5 u6 (fun tmp => p80321 u1 u2 u3 tmp u7 u9 u11) u7 u8 u9 u10 u12
  have p132070 : (¬f 32 → ¬f 69 → ¬f 73 → ¬f 78 → ¬f 80 → ¬f 88 → f 96 → f 97 → ¬f 109 → f 111 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p132069 u0 u1 u2 u3 (fun tmp => p6280 tmp u9 u10 u12) u4 u5 u6 u7 u8 u11 u12 u13
  have p132071 : (¬f 32 → ¬f 69 → ¬f 73 → ¬f 78 → ¬f 80 → ¬f 88 → f 96 → f 97 → f 111 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p132070 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p6270 tmp u8 u9 u11) u8 u9 u10 u11 u12
  have p145207 : (¬f 32 → ¬f 73 → ¬f 78 → ¬f 80 → ¬f 88 → f 96 → f 97 → f 111 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p132071 u0 (fun tmp => p17076 tmp u6) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have p145208 : (¬f 32 → ¬f 78 → ¬f 80 → ¬f 88 → f 96 → f 97 → f 111 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p145207 u0 (fun tmp => p17141 tmp u5) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have p145209 : (¬f 32 → ¬f 78 → ¬f 80 → ¬f 88 → f 97 → f 111 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p17294 u0 (fun tmp => p145208 u0 u1 u2 u3 tmp u4 u5 u6 u7 u8 u9) u4
  have p148462 : (¬f 32 → ¬f 80 → ¬f 88 → f 91 → ¬f 92 → f 96 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p67351 u0 u1 u2 u3 u4 u5 u7 (fun tmp => p7014 u5 u6 u7 tmp)
  have p188070 : (¬f 36 → f 52 → f 97 → f 116 → f 124 → False) := fun u0 u1 u2 u3 u4 => p17306 u0 u2 (fun tmp => p6523 u1 tmp u3 u4)
  have p188071 : (f 52 → f 56 → f 97 → f 116 → f 124 → False) := fun u0 u1 u2 u3 u4 => p188070 (fun tmp => p3203 tmp u0 u1 u3) u0 u2 u3 u4
  have p188347 : (¬f 36 → f 97 → f 100 → f 112 → ¬f 116 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p118902 u0 u1 (fun tmp => p6162 u2 tmp u3 u5) u4
  have p188348 : (¬f 36 → f 97 → f 112 → ¬f 116 → f 124 → False) := fun u0 u1 u2 u3 u4 => p17306 u0 u1 (fun tmp => p188347 u0 u1 tmp u2 u3 u4)
  have p191223 : (f 52 → f 56 → f 97 → f 116 → False) := fun u0 u1 u2 u3 => p119901 u0 u2 u3 (fun tmp => p188071 u0 u1 u2 u3 tmp)
  have p191543 : (¬f 69 → ¬f 73 → f 95 → f 96 → ¬f 109 → f 110 → f 112 → f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p80321 u0 u1 (fun tmp => p6247 tmp u5 u6 u7) u2 u3 u4 u8
  have p191544 : (¬f 69 → ¬f 73 → f 95 → f 96 → f 110 → f 112 → f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p191543 u0 u1 u2 u3 (fun tmp => p6227 tmp u4 u5 u6) u4 u5 u6 u7
  have p191545 : (¬f 73 → f 95 → f 96 → f 97 → f 110 → f 112 → f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p191544 (fun tmp => p17076 tmp u3) u0 u1 u2 u4 u5 u6 u7
  have p191546 : (f 95 → f 96 → f 97 → f 110 → f 112 → f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p191545 (fun tmp => p17141 tmp u2) u0 u1 u2 u3 u4 u5 u6
  have p195005 : (¬f 69 → ¬f 73 → ¬f 79 → ¬f 93 → ¬f 109 → f 110 → f 112 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p4757 u0 u1 (fun tmp => p6247 tmp u5 u6 u7) u2 u3 u4
  have p195006 : (¬f 69 → ¬f 73 → ¬f 79 → ¬f 93 → f 110 → f 112 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p195005 u0 u1 u2 u3 (fun tmp => p6227 tmp u4 u5 u6) u4 u5 u6
  have p207453 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 95 → f 96 → f 126 → f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5623 u0 u1 u2 u3 (fun tmp => p5539 tmp u5 u6 u7) u4 u5
  have p207454 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 95 → f 96 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5619 u0 u1 u2 u3 u4 u5 (fun tmp => p207453 u0 u1 u2 u3 u4 u5 u6 tmp)
  have p210765 : (f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p671 u1 u2 u3 (fun tmp => p435 u0 tmp) u4 u5 u6 u7
  have p210766 : (¬f 10 → ¬f 11 → f 12 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p670 (fun tmp => p210765 tmp u0 u1 u2 u3 u4 u5 u6) u0 u1 u2 u3 u4 u5 u6
  have p228936 : (¬f 10 → f 12 → f 27 → ¬f 28 → f 43 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p210766 u0 (fun tmp => p588 tmp u1 u2 u4) u1 u3 u5 u6 u7
  have p228937 : (¬f 10 → f 12 → f 26 → f 27 → f 43 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p228936 u0 u1 u3 (fun tmp => p1570 u1 u2 u3 tmp) u4 u5 u6 u7
  have p228973 : (¬f 10 → f 12 → f 26 → f 27 → f 42 → f 43 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p228937 u0 u1 u2 u3 u5 (fun tmp => p2619 u1 u4 u5 tmp) u6 u7
  have p228974 : (f 12 → f 26 → f 27 → f 42 → f 43 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p228973 (fun tmp => p542 tmp u0 u1 u3) u0 u1 u2 u3 u4 u5 u6
  have p240683 : (¬f 10 → ¬f 11 → f 12 → f 20 → f 26 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p210766 u0 u1 u2 (fun tmp => p1587 u2 u3 u4 tmp) u5 u6 u7
  have p240684 : (¬f 11 → f 12 → f 20 → f 26 → f 42 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p240683 (fun tmp => p542 tmp u1 u3 u4) u0 u1 u2 u3 u5 u6 u7
  have p304007 : (¬f 68 → ¬f 70 → ¬f 71 → f 79 → ¬f 88 → ¬f 104 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p4519 u0 u1 u2 (fun tmp => p4864 u3 tmp u6) u4 u5
  have p304008 : (¬f 68 → ¬f 70 → f 79 → ¬f 88 → f 103 → ¬f 104 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p304007 u0 u1 (fun tmp => p4440 tmp u2 u4) u2 u3 u5 u6
  have p304009 : (¬f 68 → ¬f 70 → f 79 → ¬f 88 → f 103 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 => p304008 u0 u1 u2 u3 u4 (fun tmp => p5966 u4 tmp u5) u5
  have p354233 : (¬f 69 → ¬f 73 → ¬f 78 → ¬f 79 → f 125 → f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p99551 u0 u1 u2 u3 (fun tmp => p6882 tmp u4 u5 u6) u4 u5 u6
  have p506108 : (¬f 56 → ¬f 88 → ¬f 104 → f 112 → ¬f 116 → ¬f 118 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6700 u0 u1 u2 u4 u5 u6 (fun tmp => p7026 u3 u6 u7 tmp)
  have p506109 : (¬f 56 → ¬f 88 → f 112 → ¬f 116 → ¬f 118 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p506108 u0 u1 (fun tmp => p5987 tmp u2 u5) u2 u3 u4 u5 u6
  have p511577 : (¬f 32 → ¬f 78 → ¬f 80 → ¬f 88 → f 97 → ¬f 101 → ¬f 105 → f 109 → ¬f 110 → f 112 → ¬f 125 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p97579 u5 u6 u7 u8 (fun tmp => p145209 u0 u1 u2 u3 u4 tmp u9 u11 u12 u13) u10
  have p511578 : (¬f 32 → ¬f 69 → ¬f 73 → ¬f 78 → ¬f 79 → ¬f 80 → ¬f 88 → f 97 → ¬f 101 → ¬f 105 → f 109 → ¬f 110 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p511577 u0 u3 u5 u6 u7 u8 u9 u10 u11 u12 (fun tmp => p354233 u1 u2 u3 u4 tmp u13 u14) u13 u14 u15
  have p511579 : (¬f 32 → ¬f 69 → ¬f 73 → ¬f 79 → ¬f 80 → ¬f 88 → f 94 → f 96 → f 97 → ¬f 101 → ¬f 105 → f 109 → ¬f 110 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p511578 u0 u1 u2 (fun tmp => p5519 tmp u6 u7 u14) u3 u4 u5 u8 u9 u10 u11 u12 u13 u14 u15 u16
  have p511580 : (¬f 32 → ¬f 69 → ¬f 73 → ¬f 79 → ¬f 80 → ¬f 88 → f 94 → f 96 → f 97 → ¬f 101 → ¬f 105 → ¬f 110 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p102255 u1 u2 u3 u6 u7 (fun tmp => p511579 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 tmp u11 u12 u13 u14 u15) u13
  have p511631 : (¬f 36 → ¬f 60 → f 97 → f 112 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 => p17320 u1 u2 (fun tmp => p188348 u0 u2 u3 u4 tmp)
  have p511632 : (f 20 → ¬f 36 → f 52 → f 56 → f 97 → f 112 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p511631 u1 (fun tmp => p3200 u0 u2 u3 tmp) u4 u5 u6
  have p511633 : (f 20 → f 52 → f 56 → f 97 → f 112 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 => p511632 u0 (fun tmp => p3202 u0 tmp u1 u2) u1 u2 u3 u4 u5
  have p511634 : (f 20 → f 52 → f 56 → f 97 → f 112 → False) := fun u0 u1 u2 u3 u4 => p511633 u0 u1 u2 u3 u4 (fun tmp => p191223 u1 u2 u3 tmp)
  have p531659 : (¬f 32 → ¬f 69 → ¬f 73 → ¬f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 101 → ¬f 105 → ¬f 110 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p68502 u0 u5 u6 (fun tmp => p511580 u0 u1 u2 u3 u4 u5 tmp u7 u8 u9 u10 u11 u12 u13 u14 u15) u7 u12 u13
  have p531660 : (¬f 32 → ¬f 69 → ¬f 73 → ¬f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 101 → ¬f 110 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p531659 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun tmp => p5656 u8 tmp) u10 u11 u12 u13 u14
  have p531661 : (¬f 32 → ¬f 69 → ¬f 73 → ¬f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 110 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p531660 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun tmp => p5653 u8 tmp) u9 u10 u11 u12 u13
  have p531662 : (¬f 32 → ¬f 73 → ¬f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 110 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p531661 u0 (fun tmp => p17076 tmp u7) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have p531663 : (¬f 32 → ¬f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 110 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p531662 u0 (fun tmp => p17141 tmp u6) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have p531664 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → f 95 → f 96 → f 97 → ¬f 110 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p531663 u0 (fun tmp => p5552 tmp u4 u5 u10) u1 u2 u3 u5 u6 u7 u8 u9 u10 u11
  have p531665 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → f 95 → f 96 → f 97 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p531664 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p191546 u4 u5 u6 tmp u7 u8 u9) u7 u8 u9 u10
  have p564601 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → f 111 → f 112 → ¬f 123 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6129 u0 u1 u2 u3 u4 (fun tmp => p6134 u4 tmp u5 u6) u7
  have p564602 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → f 112 → ¬f 123 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6127 u0 u1 u2 u3 u4 (fun tmp => p564601 u0 u1 u2 u3 u4 tmp u5 u6) u6
  have p567332 : (f 43 → f 47 → f 63 → ¬f 71 → f 97 → ¬f 104 → ¬f 111 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p125335 (fun tmp => p2844 tmp u0 u1 u2) u3 u4 u5 u6
  have p567333 : (f 43 → f 47 → f 63 → ¬f 71 → f 97 → ¬f 104 → False) := fun u0 u1 u2 u3 u4 u5 => p567332 u0 u1 u2 u3 u4 u5 (fun tmp => p2848 u0 u1 u2 tmp)
  have p568633 : (¬f 48 → f 71 → ¬f 104 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6348 u0 (fun tmp => p4489 u1 tmp) u2 u3 u4 u5 u6
  have p568634 : (f 43 → f 47 → ¬f 48 → f 63 → f 71 → ¬f 104 → ¬f 110 → f 112 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p568633 u2 u4 u5 u6 (fun tmp => p2848 u0 u1 u3 tmp) u7 u8
  have p568635 : (f 43 → f 47 → ¬f 48 → f 63 → f 97 → ¬f 104 → ¬f 110 → f 112 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p567333 u0 u1 u3 (fun tmp => p568634 u0 u1 u2 u3 tmp u5 u6 u7 u8) u4 u5
  have p573216 : (¬f 43 → ¬f 75 → f 97 → ¬f 105 → f 107 → f 112 → ¬f 123 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p564602 u0 u1 (fun tmp => p5647 u2 tmp) u3 u4 u5 u6
  have p573217 : (¬f 43 → ¬f 75 → f 97 → f 107 → f 112 → ¬f 123 → False) := fun u0 u1 u2 u3 u4 u5 => p573216 u0 u1 u2 (fun tmp => p5656 u2 tmp) u3 u4 u5
  have p573218 : (¬f 43 → ¬f 75 → f 97 → f 112 → ¬f 123 → False) := fun u0 u1 u2 u3 u4 => p17314 u0 u2 (fun tmp => p573217 u0 u1 u2 tmp u3 u4)
  have p581904 : (¬f 39 → ¬f 68 → ¬f 70 → f 79 → ¬f 88 → f 97 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p17310 u0 u5 (fun tmp => p304009 u1 u2 u3 u4 tmp u6)
  have p581905 : (¬f 39 → ¬f 68 → ¬f 69 → ¬f 70 → ¬f 73 → ¬f 88 → ¬f 93 → f 97 → f 110 → f 112 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p195006 u2 u4 (fun tmp => p581904 u0 u1 u3 tmp u5 u7 u9) u6 u8 u9 u10
  have p581906 : (¬f 39 → ¬f 68 → ¬f 69 → f 71 → ¬f 73 → ¬f 88 → ¬f 93 → f 97 → f 110 → f 112 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p581905 u0 u1 u2 (fun tmp => p4482 tmp u3) u4 u5 u6 u7 u8 u9 u10
  have p581907 : (¬f 39 → ¬f 69 → f 71 → ¬f 73 → ¬f 88 → ¬f 93 → f 97 → f 110 → f 112 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p581906 u0 (fun tmp => p4486 tmp u2) u1 u2 u3 u4 u5 u6 u7 u8 u9
  have p581908 : (f 43 → f 47 → f 63 → ¬f 69 → f 71 → ¬f 73 → ¬f 88 → ¬f 93 → f 97 → f 110 → f 112 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p581907 (fun tmp => p2844 tmp u0 u1 u2) u3 u4 u5 u6 u7 u8 u9 u10 u11
  have p581909 : (f 43 → f 47 → ¬f 48 → f 63 → ¬f 69 → f 71 → ¬f 73 → ¬f 88 → ¬f 93 → f 97 → ¬f 104 → f 112 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p568635 u0 u1 u2 u3 u9 u10 (fun tmp => p581908 u0 u1 u3 u4 u5 u6 u7 u8 u9 tmp u11 u12) u11 u13
  have p581910 : (f 43 → f 47 → ¬f 48 → f 63 → ¬f 69 → ¬f 73 → ¬f 88 → ¬f 93 → f 97 → ¬f 104 → f 112 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p567333 u0 u1 u3 (fun tmp => p581909 u0 u1 u2 u3 u4 tmp u5 u6 u7 u8 u9 u10 u11 u12) u8 u9
  have p581911 : (f 43 → f 47 → ¬f 48 → f 63 → ¬f 73 → ¬f 88 → ¬f 93 → f 97 → ¬f 104 → f 112 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p581910 u0 u1 u2 u3 (fun tmp => p17076 tmp u7) u4 u5 u6 u7 u8 u9 u10 u11
  have p581912 : (f 43 → f 47 → ¬f 48 → f 63 → ¬f 88 → ¬f 93 → f 97 → ¬f 104 → f 112 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p581911 u0 u1 u2 u3 (fun tmp => p17141 tmp u6) u4 u5 u6 u7 u8 u9 u10
  have p590908 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p207454 u0 u1 u2 u3 (fun tmp => p531665 u0 u1 u2 u3 tmp u4 u5 u6 u7 u8 u9) u4 u7
  have p590909 : (¬f 32 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p590908 u0 (fun tmp => p4885 tmp u3 u5) u1 u2 u3 u4 u5 u6 u7 u8
  have p590910 : (¬f 32 → ¬f 88 → ¬f 92 → f 97 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p17294 u0 (fun tmp => p590909 u0 u1 u2 tmp u3 u4 u5 u6 u7) u3
  have p597750 : (¬f 32 → ¬f 80 → ¬f 88 → f 91 → f 96 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p148462 u0 u1 u2 u3 (fun tmp => p5416 u3 tmp u4 u5) u4 u5 u6
  have p601201 : (¬f 11 → f 12 → f 20 → f 26 → f 42 → ¬f 44 → ¬f 76 → f 164 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p240684 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p2128 tmp u7)
  dsimp only
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p581912
  · exact p112234
  · exact p112362
  · exact p127317
  · exact p590910
  · exact p601201
  · exact p228974
  · exact p506109
  · exact p597750
  · exact p511634
  · exact p573218
