import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have p321 : (f 6 → f 22 → f 38 → False) := fun t6 t22 t38 => upper 6 8 22 38 (by decide) t6 (basePin 7 (by simp) (by decide)) t22 t38
  have p365 : (f 7 → f 23 → f 39 → False) := fun t7 t23 t39 => upper 7 8 23 39 (by decide) t7 (basePin 7 (by simp) (by decide)) t23 t39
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
  have p452 : (f 16 → f 80 → False) := by
    intro h1 h3
    have h0 : f 8 := basePin 7 (by simp) (by decide)
    have h2 : f 72 := alt 7 (by simp) (by decide)
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=15 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=15 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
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
  have p454 : (f 24 → f 88 → False) := by
    intro h1 h3
    have h0 : f 8 := basePin 7 (by simp) (by decide)
    have h2 : f 72 := alt 7 (by simp) (by decide)
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=23 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=23 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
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
  have p543 : (f 10 → f 12 → f 26 → f 74 → False) := fun t10 t12 t26 t74 => upper 10 12 26 74 (by decide) t10 t12 t26 t74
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
  have p674 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 140 → False) := by
    intro n4 n10 n11 n12 n16 n28 n44 n140
    have r := n12
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n140 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n140 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (11 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (11 ^^^ q.val) = true →
            q.val=3 ∨ q.val=9 ∨ q.val=10 ∨ q.val=15 ∨ q.val=27 ∨ q.val=43 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n10 ⟨j,t,sj⟩).elim
        · exact (n11 ⟨j,t,sj⟩).elim
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p858 : (f 12 → f 15 → f 16 → False) := fun t12 t15 t16 => upper 16 8 12 15 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t15
  have p878 : (f 12 → f 16 → f 32 → False) := fun t12 t16 t32 => upper 16 8 12 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t32
  have p879 : (f 12 → f 16 → f 48 → False) := fun t12 t16 t48 => upper 16 8 12 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t48
  have p985 : (f 18 → f 20 → f 22 → f 26 → False) := fun t18 t20 t22 t26 => upper 18 20 22 26 (by decide) t18 t20 t22 t26
  have p1035 : (f 19 → f 20 → f 23 → f 27 → False) := fun t19 t20 t23 t27 => upper 19 20 23 27 (by decide) t19 t20 t23 t27
  have p1041 : (f 19 → f 20 → f 27 → f 83 → False) := fun t19 t20 t27 t83 => upper 19 20 27 83 (by decide) t19 t20 t27 t83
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
  have p1333 : (f 20 → f 23 → f 24 → False) := fun t20 t23 t24 => upper 24 8 20 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t23
  have p1336 : (f 23 → f 24 → f 32 → False) := fun t23 t24 t32 => upper 24 8 23 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t32
  have p1343 : (f 20 → f 22 → f 24 → False) := fun t20 t22 t24 => upper 24 8 20 22 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t22
  have p1352 : (f 20 → f 24 → f 32 → False) := fun t20 t24 t32 => upper 24 8 20 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t32
  have p1355 : (f 20 → f 24 → f 56 → False) := fun t20 t24 t56 => upper 24 8 20 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t56
  have p1358 : (f 24 → f 32 → f 56 → False) := fun t24 t32 t56 => upper 24 8 32 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t32 t56
  have p1705 : (f 26 → f 30 → f 32 → f 62 → False) := fun t26 t30 t32 t62 => upper 30 26 32 62 (by decide) t30 t26 t32 t62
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
  have p1752 : (f 23 → f 27 → f 31 → f 32 → False) := fun t23 t27 t31 t32 => upper 31 23 27 32 (by decide) t31 t23 t27 t32
  have p1755 : (f 27 → f 31 → f 32 → f 95 → False) := fun t27 t31 t32 t95 => upper 31 27 32 95 (by decide) t31 t27 t32 t95
  have p1842 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False) := by
    intro n16 n24 n28 n30 n32 n64 n96 n160
    have r := n32
    change ∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n160 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n160 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (30 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (31 ^^^ q.val) = true →
            q.val=15 ∨ q.val=23 ∨ q.val=27 ∨ q.val=29 ∨ q.val=63 ∨ q.val=30 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n30 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n96 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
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
  have p2126 : (f 136 → f 164 → False) := exclude 7 35 (by decide +kernel)
  have p2128 : (f 140 → f 164 → False) := exclude 11 35 (by decide +kernel)
  have p2132 : (f 148 → f 164 → False) := exclude 19 35 (by decide +kernel)
  have p2138 : (f 160 → f 164 → False) := exclude 31 35 (by decide +kernel)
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
  have p2341 : (f 164 → f 167 → False) := exclude 35 38 (by decide +kernel)
  have p2770 : (f 42 → f 46 → f 48 → f 110 → False) := fun t42 t46 t48 t110 => upper 46 42 48 110 (by decide) t46 t42 t48 t110
  have p2773 : (f 38 → f 46 → f 48 → f 110 → False) := fun t38 t46 t48 t110 => upper 46 38 48 110 (by decide) t46 t38 t48 t110
  have p2775 : (f 46 → f 48 → f 62 → f 110 → False) := fun t46 t48 t62 t110 => upper 46 48 62 110 (by decide) t46 t48 t62 t110
  have p2824 : (f 39 → f 43 → f 47 → f 48 → False) := fun t39 t43 t47 t48 => upper 47 39 43 48 (by decide) t47 t39 t43 t48
  have p2827 : (f 43 → f 47 → f 48 → f 111 → False) := fun t43 t47 t48 t111 => upper 47 43 48 111 (by decide) t47 t43 t48 t111
  have p2922 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False) := by
    intro n16 n40 n44 n46 n48 n64 n112 n176
    have r := n48
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n176 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n176 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (46 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (47 ^^^ q.val) = true →
            q.val=15 ∨ q.val=39 ∨ q.val=43 ∨ q.val=45 ∨ q.val=63 ∨ q.val=46 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n112 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p2926 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 112 → ¬f 176 → False) := by
    intro n16 n40 n44 n46 n47 n48 n112 n176
    have r := n48
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n176 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n176 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (63 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (47 ^^^ q.val) = true →
            q.val=15 ∨ q.val=39 ∨ q.val=43 ∨ q.val=45 ∨ q.val=46 ∨ q.val=63 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n112 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p2947 : (f 164 → f 176 → False) := exclude 35 47 (by decide +kernel)
  have p3337 : (f 38 → f 54 → f 56 → f 62 → False) := fun t38 t54 t56 t62 => upper 54 38 56 62 (by decide) t54 t38 t56 t62
  have p3338 : (f 22 → f 54 → f 56 → f 62 → False) := fun t22 t54 t56 t62 => upper 54 22 56 62 (by decide) t54 t22 t56 t62
  have p3339 : (f 54 → f 56 → f 62 → f 118 → False) := fun t54 t56 t62 t118 => upper 54 56 62 118 (by decide) t54 t56 t62 t118
  have p3340 : (f 22 → f 38 → f 54 → f 56 → False) := fun t22 t38 t54 t56 => upper 54 22 38 56 (by decide) t54 t22 t38 t56
  have p3341 : (f 38 → f 54 → f 56 → f 118 → False) := fun t38 t54 t56 t118 => upper 54 38 56 118 (by decide) t54 t38 t56 t118
  have p3342 : (f 22 → f 54 → f 56 → f 118 → False) := fun t22 t54 t56 t118 => upper 54 22 56 118 (by decide) t54 t22 t56 t118
  have p3350 : (f 38 → f 54 → f 62 → f 118 → False) := fun t38 t54 t62 t118 => upper 54 38 62 118 (by decide) t54 t38 t62 t118
  have p3352 : (f 22 → f 38 → f 54 → f 118 → False) := fun t22 t38 t54 t118 => upper 54 22 38 118 (by decide) t54 t22 t38 t118
  have p3402 : (f 39 → f 55 → f 56 → f 119 → False) := fun t39 t55 t56 t119 => upper 55 39 56 119 (by decide) t55 t39 t56 t119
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
  have p3496 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False) := by
    intro n24 n40 n52 n54 n56 n64 n120 n184
    have r := n56
    change ∃ i, (z i).2.val=55 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n184 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n184 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (54 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (55 ^^^ q.val) = true →
            q.val=23 ∨ q.val=39 ∨ q.val=51 ∨ q.val=53 ∨ q.val=63 ∨ q.val=54 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        · exact (n54 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n120 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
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
  have p3521 : (f 164 → f 184 → False) := exclude 35 55 (by decide +kernel)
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
  have p3961 : (f 164 → f 190 → False) := exclude 35 61 (by decide +kernel)
  have p4051 : (f 32 → f 62 → f 63 → f 64 → False) := fun t32 t62 t63 t64 => upper 64 32 62 63 (by decide) t64 t32 t62 t63
  have p4065 : (f 32 → f 60 → f 62 → f 64 → False) := fun t32 t60 t62 t64 => upper 64 32 60 62 (by decide) t64 t32 t60 t62
  have p4068 : (f 32 → f 56 → f 62 → f 64 → False) := fun t32 t56 t62 t64 => upper 64 32 56 62 (by decide) t64 t32 t56 t62
  have p4070 : (f 32 → f 48 → f 62 → f 64 → False) := fun t32 t48 t62 t64 => upper 64 32 48 62 (by decide) t64 t32 t48 t62
  have p4076 : (f 32 → f 48 → f 60 → f 64 → False) := fun t32 t48 t60 t64 => upper 64 32 48 60 (by decide) t64 t32 t48 t60
  have p4079 : (f 32 → f 48 → f 56 → f 64 → False) := fun t32 t48 t56 t64 => upper 64 32 48 56 (by decide) t64 t32 t48 t56
  have p4135 : (f 66 → f 97 → False) := fun t66 t97 => upper 65 1 66 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t66 t97
  have p4145 : (f 67 → f 97 → False) := fun t67 t97 => upper 65 1 67 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t97
  have p4404 : (f 70 → f 86 → f 102 → False) := fun t70 t86 t102 => upper 70 72 86 102 (by decide) t70 (alt 7 (by simp) (by decide)) t86 t102
  have p4492 : (f 71 → f 104 → False) := fun t71 t104 => upper 72 8 71 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t104
  have p4502 : (f 70 → f 104 → False) := fun t70 t104 => upper 72 8 70 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t104
  have p4511 : (f 80 → f 104 → False) := fun t80 t104 => upper 72 8 80 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t80 t104
  have p4512 : (f 88 → f 104 → False) := fun t88 t104 => upper 72 8 88 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t88 t104
  have p4609 : (f 10 → f 74 → f 90 → f 106 → False) := fun t10 t74 t90 t106 => upper 74 10 90 106 (by decide) t74 t10 t90 t106
  have p4615 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 76 → ¬f 78 → ¬f 90 → False) := by
    intro n10 n66 n73 n74 n76 n78 n90
    have r := n74
    change ∃ i, (z i).2.val=9 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (41 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (9 ^^^ q.val) = true →
            q.val=1 ∨ q.val=8 ∨ q.val=11 ∨ q.val=13 ∨ q.val=25 ∨ q.val=41 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n66 ⟨j,t,sj⟩).elim
        · exact (n73 ⟨j,t,sj⟩).elim
        · exact (n76 ⟨j,t,sj⟩).elim
        · exact (n78 ⟨j,t,sj⟩).elim
        · exact (n90 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n10 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p4622 : (f 74 → f 90 → f 106 → f 122 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=9 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=25 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=41 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=57 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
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
  have p4660 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 76 → ¬f 91 → ¬f 107 → False) := by
    intro n11 n67 n73 n75 n76 n91 n107
    have r := n75
    change ∃ i, (z i).2.val=10 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (14 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (10 ^^^ q.val) = true →
            q.val=2 ∨ q.val=8 ∨ q.val=11 ∨ q.val=26 ∨ q.val=42 ∨ q.val=14 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n67 ⟨j,t,sj⟩).elim
        · exact (n73 ⟨j,t,sj⟩).elim
        · exact (n76 ⟨j,t,sj⟩).elim
        · exact (n91 ⟨j,t,sj⟩).elim
        · exact (n107 ⟨j,t,sj⟩).elim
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
  have p4764 : (f 74 → f 78 → f 80 → False) := fun t74 t78 t80 => upper 78 74 77 80 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t80
  have p4771 : (f 74 → f 78 → f 110 → False) := fun t74 t78 t110 => upper 78 74 77 110 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t110
  have p4845 : (¬f 15 → ¬f 71 → ¬f 75 → f 79 → ¬f 80 → ¬f 95 → ¬f 111 → False) := by
    intro n15 n71 n75 n79 n80 n95 n111
    have r := n79
    change ∃ i, (z i).2.val=14 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (12 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (14 ^^^ q.val) = true →
            q.val=6 ∨ q.val=10 ∨ q.val=15 ∨ q.val=30 ∨ q.val=46 ∨ q.val=12 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n71 ⟨j,t,sj⟩).elim
        · exact (n75 ⟨j,t,sj⟩).elim
        · exact (n80 ⟨j,t,sj⟩).elim
        · exact (n95 ⟨j,t,sj⟩).elim
        · exact (n111 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n15 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p4864 : (f 79 → f 80 → f 112 → False) := fun t79 t80 t112 => upper 80 72 79 112 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t112
  have p4874 : (f 78 → f 80 → f 112 → False) := fun t78 t80 t112 => upper 80 72 78 112 (by decide) t80 (alt 7 (by simp) (by decide)) t78 t112
  have p4885 : (f 80 → f 96 → f 112 → False) := fun t80 t96 t112 => upper 80 72 96 112 (by decide) t80 (alt 7 (by simp) (by decide)) t96 t112
  have p5091 : (f 85 → f 86 → f 87 → f 93 → False) := fun t85 t86 t87 t93 => upper 85 86 87 93 (by decide) t85 t86 t87 t93
  have p5222 : (¬f 23 → ¬f 83 → ¬f 85 → f 87 → ¬f 88 → ¬f 95 → ¬f 119 → False) := by
    intro n23 n83 n85 n87 n88 n95 n119
    have r := n87
    change ∃ i, (z i).2.val=22 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (6 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (22 ^^^ q.val) = true →
            q.val=18 ∨ q.val=20 ∨ q.val=23 ∨ q.val=30 ∨ q.val=54 ∨ q.val=6 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n83 ⟨j,t,sj⟩).elim
        · exact (n85 ⟨j,t,sj⟩).elim
        · exact (n88 ⟨j,t,sj⟩).elim
        · exact (n95 ⟨j,t,sj⟩).elim
        · exact (n119 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n23 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5237 : (f 87 → f 88 → f 96 → False) := fun t87 t88 t96 => upper 88 72 87 96 (by decide) t88 (alt 7 (by simp) (by decide)) t87 t96
  have p5240 : (f 87 → f 88 → f 120 → False) := fun t87 t88 t120 => upper 88 72 87 120 (by decide) t88 (alt 7 (by simp) (by decide)) t87 t120
  have p5250 : (f 86 → f 88 → f 120 → False) := fun t86 t88 t120 => upper 88 72 86 120 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t120
  have p5361 : (f 90 → f 92 → f 94 → f 96 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=25 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=27 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=29 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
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
  have p5412 : (f 90 → f 91 → f 92 → f 124 → False) := fun t90 t91 t92 t124 => upper 92 90 91 124 (by decide) t92 t90 t91 t124
  have p5416 : (f 91 → f 92 → f 96 → f 124 → False) := fun t91 t92 t96 t124 => upper 92 91 96 124 (by decide) t92 t91 t96 t124
  have p5419 : (f 84 → f 91 → f 92 → f 124 → False) := fun t84 t91 t92 t124 => upper 92 84 91 124 (by decide) t92 t84 t91 t124
  have p5426 : (f 90 → f 92 → f 96 → f 124 → False) := fun t90 t92 t96 t124 => upper 92 90 96 124 (by decide) t92 t90 t96 t124
  have p5435 : (f 84 → f 92 → f 96 → f 124 → False) := fun t84 t92 t96 t124 => upper 92 84 96 124 (by decide) t92 t84 t96 t124
  have p5498 : (f 86 → f 93 → f 94 → f 96 → False) := fun t86 t93 t94 t96 => upper 94 86 93 96 (by decide) t94 t86 t93 t96
  have p5523 : (f 86 → f 90 → f 94 → f 126 → False) := fun t86 t90 t94 t126 => upper 94 86 90 126 (by decide) t94 t86 t90 t126
  have p5528 : (f 78 → f 86 → f 94 → f 126 → False) := fun t78 t86 t94 t126 => upper 94 78 86 126 (by decide) t94 t78 t86 t126
  have p5541 : (f 87 → f 93 → f 95 → f 96 → False) := fun t87 t93 t95 t96 => upper 95 87 93 96 (by decide) t95 t87 t93 t96
  have p5543 : (f 93 → f 95 → f 96 → f 127 → False) := fun t93 t95 t96 t127 => upper 95 93 96 127 (by decide) t95 t93 t96 t127
  have p5552 : (f 79 → f 95 → f 96 → f 127 → False) := fun t79 t95 t96 t127 => upper 95 79 96 127 (by decide) t95 t79 t96 t127
  have p5557 : (f 91 → f 93 → f 95 → f 127 → False) := fun t91 t93 t95 t127 => upper 95 91 93 127 (by decide) t95 t91 t93 t127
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
  have p5966 : (f 103 → f 104 → f 112 → False) := fun t103 t104 t112 => upper 104 72 103 112 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t112
  have p5968 : (f 103 → f 104 → f 120 → False) := fun t103 t104 t120 => upper 104 72 103 120 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t120
  have p5976 : (f 102 → f 104 → f 112 → False) := fun t102 t104 t112 => upper 104 72 102 112 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t112
  have p5987 : (f 104 → f 112 → f 120 → False) := fun t104 t112 t120 => upper 104 72 112 120 (by decide) t104 (alt 7 (by simp) (by decide)) t112 t120
  have p6083 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 110 → ¬f 122 → False) := by
    intro n42 n74 n98 n105 n106 n110 n122
    have r := n106
    change ∃ i, (z i).2.val=41 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (43 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (41 ^^^ q.val) = true →
            q.val=9 ∨ q.val=33 ∨ q.val=40 ∨ q.val=45 ∨ q.val=57 ∨ q.val=43 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n74 ⟨j,t,sj⟩).elim
        · exact (n98 ⟨j,t,sj⟩).elim
        · exact (n105 ⟨j,t,sj⟩).elim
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
  have p6084 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 122 → False) := by
    intro n42 n74 n98 n105 n106 n108 n122
    have r := n106
    change ∃ i, (z i).2.val=41 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (45 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (41 ^^^ q.val) = true →
            q.val=9 ∨ q.val=33 ∨ q.val=40 ∨ q.val=43 ∨ q.val=57 ∨ q.val=45 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n74 ⟨j,t,sj⟩).elim
        · exact (n98 ⟨j,t,sj⟩).elim
        · exact (n105 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        · exact (n122 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n42 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6086 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → False) := by
    intro n42 n74 n98 n105 n106 n108 n110
    have r := n106
    change ∃ i, (z i).2.val=41 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (57 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (41 ^^^ q.val) = true →
            q.val=9 ∨ q.val=33 ∨ q.val=40 ∨ q.val=43 ∨ q.val=45 ∨ q.val=57 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n74 ⟨j,t,sj⟩).elim
        · exact (n98 ⟨j,t,sj⟩).elim
        · exact (n105 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        · exact (n110 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n42 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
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
  have p6089 : (f 106 → f 108 → f 110 → f 112 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=41 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=43 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=45 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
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
  have p6091 : (f 106 → f 110 → f 122 → f 126 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=41 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=45 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=57 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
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
  have p6133 : (¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → ¬f 123 → False) := by
    intro n75 n99 n105 n107 n108 n111 n123
    have r := n107
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (42 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (42 ^^^ q.val) = true →
            q.val=10 ∨ q.val=34 ∨ q.val=40 ∨ q.val=43 ∨ q.val=46 ∨ q.val=58 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n75 ⟨j,t,sj⟩).elim
        · exact (n99 ⟨j,t,sj⟩).elim
        · exact (n105 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        · exact (n111 ⟨j,t,sj⟩).elim
        · exact (n123 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6137 : (f 106 → f 107 → f 108 → f 112 → False) := fun t106 t107 t108 t112 => upper 108 106 107 112 (by decide) t108 t106 t107 t112
  have p6153 : (f 106 → f 108 → f 112 → f 124 → False) := fun t106 t108 t112 t124 => upper 108 106 112 124 (by decide) t108 t106 t112 t124
  have p6225 : (f 106 → f 109 → f 110 → f 112 → False) := fun t106 t109 t110 t112 => upper 110 106 109 112 (by decide) t110 t106 t109 t112
  have p6240 : (f 102 → f 106 → f 110 → f 112 → False) := fun t102 t106 t110 t112 => upper 110 102 106 112 (by decide) t110 t102 t106 t112
  have p6241 : (f 106 → f 110 → f 112 → f 126 → False) := fun t106 t110 t112 t126 => upper 110 106 112 126 (by decide) t110 t106 t112 t126
  have p6242 : (f 78 → f 106 → f 110 → f 112 → False) := fun t78 t106 t110 t112 => upper 110 78 106 112 (by decide) t110 t78 t106 t112
  have p6243 : (f 46 → f 106 → f 110 → f 112 → False) := fun t46 t106 t110 t112 => upper 110 46 106 112 (by decide) t110 t46 t106 t112
  have p6252 : (f 46 → f 102 → f 106 → f 110 → False) := fun t46 t102 t106 t110 => upper 110 46 102 106 (by decide) t110 t46 t102 t106
  have p6254 : (f 46 → f 106 → f 110 → f 126 → False) := fun t46 t106 t110 t126 => upper 110 46 106 126 (by decide) t110 t46 t106 t126
  have p6257 : (f 46 → f 102 → f 110 → f 126 → False) := fun t46 t102 t110 t126 => upper 110 46 102 126 (by decide) t110 t46 t102 t126
  have p6274 : (f 107 → f 111 → f 112 → f 127 → False) := fun t107 t111 t112 t127 => upper 111 107 112 127 (by decide) t111 t107 t112 t127
  have p6277 : (f 103 → f 111 → f 112 → f 127 → False) := fun t103 t111 t112 t127 => upper 111 103 112 127 (by decide) t111 t103 t112 t127
  have p6280 : (f 79 → f 111 → f 112 → f 127 → False) := fun t79 t111 t112 t127 => upper 111 79 112 127 (by decide) t111 t79 t112 t127
  have p6281 : (f 47 → f 111 → f 112 → f 127 → False) := fun t47 t111 t112 t127 => upper 111 47 112 127 (by decide) t111 t47 t112 t127
  have p6312 : (f 104 → f 110 → f 111 → f 112 → False) := fun t104 t110 t111 t112 => upper 112 104 110 111 (by decide) t112 t104 t110 t111
  have p6314 : (f 80 → f 110 → f 111 → f 112 → False) := fun t80 t110 t111 t112 => upper 112 80 110 111 (by decide) t112 t80 t110 t111
  have p6330 : (f 104 → f 110 → f 112 → f 128 → False) := fun t104 t110 t112 t128 => upper 112 104 110 128 (by decide) t112 t104 t110 t128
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
  have p6382 : (f 97 → f 117 → False) := fun t97 t117 => upper 113 49 97 117 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t117
  have p6517 : (f 84 → f 116 → f 120 → f 124 → False) := fun t84 t116 t120 t124 => upper 116 84 120 124 (by decide) t116 t84 t120 t124
  have p6602 : (f 54 → f 102 → f 118 → f 120 → False) := fun t54 t102 t118 t120 => upper 118 54 102 120 (by decide) t118 t54 t102 t120
  have p6611 : (f 54 → f 102 → f 118 → f 126 → False) := fun t54 t102 t118 t126 => upper 118 54 102 126 (by decide) t118 t54 t102 t126
  have p6612 : (f 54 → f 86 → f 118 → f 126 → False) := fun t54 t86 t118 t126 => upper 118 54 86 126 (by decide) t118 t54 t86 t126
  have p6615 : (¬f 54 → ¬f 86 → ¬f 102 → ¬f 114 → ¬f 117 → f 118 → ¬f 126 → False) := by
    intro n54 n86 n102 n114 n117 n118 n126
    have r := n118
    change ∃ i, (z i).2.val=53 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (55 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (53 ^^^ q.val) = true →
            q.val=21 ∨ q.val=37 ∨ q.val=49 ∨ q.val=52 ∨ q.val=61 ∨ q.val=55 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n86 ⟨j,t,sj⟩).elim
        · exact (n102 ⟨j,t,sj⟩).elim
        · exact (n114 ⟨j,t,sj⟩).elim
        · exact (n117 ⟨j,t,sj⟩).elim
        · exact (n126 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n54 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6631 : (f 103 → f 119 → f 120 → f 127 → False) := fun t103 t119 t120 t127 => upper 119 103 120 127 (by decide) t119 t103 t120 t127
  have p6632 : (f 87 → f 119 → f 120 → f 127 → False) := fun t87 t119 t120 t127 => upper 119 87 120 127 (by decide) t119 t87 t120 t127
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
  have p6702 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 118 → ¬f 119 → f 120 → ¬f 128 → False) := by
    intro n56 n88 n104 n118 n119 n120 n128
    have r := n120
    change ∃ i, (z i).2.val=55 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (51 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (55 ^^^ q.val) = true →
            q.val=23 ∨ q.val=39 ∨ q.val=53 ∨ q.val=54 ∨ q.val=63 ∨ q.val=51 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n88 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
        · exact (n118 ⟨j,t,sj⟩).elim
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
  have p6768 : (f 106 → f 122 → f 124 → f 126 → False) := fun t106 t122 t124 t126 => upper 122 106 124 126 (by decide) t122 t106 t124 t126
  have p6774 : (f 90 → f 106 → f 122 → f 124 → False) := fun t90 t106 t122 t124 => upper 122 90 106 124 (by decide) t122 t90 t106 t124
  have p6775 : (f 58 → f 106 → f 122 → f 124 → False) := fun t58 t106 t122 t124 => upper 122 58 106 124 (by decide) t122 t58 t106 t124
  have p6801 : (f 107 → f 123 → f 124 → f 127 → False) := fun t107 t123 t124 t127 => upper 123 107 124 127 (by decide) t123 t107 t124 t127
  have p6802 : (f 91 → f 123 → f 124 → f 127 → False) := fun t91 t123 t124 t127 => upper 123 91 124 127 (by decide) t123 t91 t124 t127
  have p6841 : (f 92 → f 122 → f 123 → f 124 → False) := fun t92 t122 t123 t124 => upper 124 92 122 123 (by decide) t124 t92 t122 t123
  have p6855 : (f 92 → f 122 → f 124 → f 128 → False) := fun t92 t122 t124 t128 => upper 124 92 122 128 (by decide) t124 t92 t122 t128
  have p6858 : (f 92 → f 116 → f 122 → f 124 → False) := fun t92 t116 t122 t124 => upper 124 92 116 122 (by decide) t124 t92 t116 t122
  have p6866 : (f 92 → f 108 → f 124 → f 128 → False) := fun t92 t108 t124 t128 => upper 124 92 108 128 (by decide) t124 t92 t108 t128
  have p6878 : (¬f 60 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False) := by
    intro n60 n108 n116 n122 n123 n124 n128
    have r := n124
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (27 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (59 ^^^ q.val) = true →
            q.val=43 ∨ q.val=51 ∨ q.val=57 ∨ q.val=58 ∨ q.val=63 ∨ q.val=27 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n108 ⟨j,t,sj⟩).elim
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
  have p6904 : (f 61 → f 93 → f 125 → f 127 → False) := fun t61 t93 t125 t127 => upper 125 61 93 127 (by decide) t125 t61 t93 t127
  have p6958 : (¬f 62 → ¬f 94 → ¬f 110 → ¬f 118 → ¬f 122 → f 126 → ¬f 128 → False) := by
    intro n62 n94 n110 n118 n122 n126 n128
    have r := n126
    change ∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (60 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (61 ^^^ q.val) = true →
            q.val=29 ∨ q.val=45 ∨ q.val=53 ∨ q.val=57 ∨ q.val=63 ∨ q.val=60 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n94 ⟨j,t,sj⟩).elim
        · exact (n110 ⟨j,t,sj⟩).elim
        · exact (n118 ⟨j,t,sj⟩).elim
        · exact (n122 ⟨j,t,sj⟩).elim
        · exact (n128 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n62 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p7001 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 119 → ¬f 123 → f 127 → ¬f 128 → False) := by
    intro n63 n95 n111 n119 n123 n127 n128
    have r := n127
    change ∃ i, (z i).2.val=62 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (60 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (62 ^^^ q.val) = true →
            q.val=30 ∨ q.val=46 ∨ q.val=54 ∨ q.val=58 ∨ q.val=63 ∨ q.val=60 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n95 ⟨j,t,sj⟩).elim
        · exact (n111 ⟨j,t,sj⟩).elim
        · exact (n119 ⟨j,t,sj⟩).elim
        · exact (n123 ⟨j,t,sj⟩).elim
        · exact (n128 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n63 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p7003 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 123 → ¬f 125 → f 127 → ¬f 128 → False) := by
    intro n63 n95 n111 n123 n125 n127 n128
    have r := n127
    change ∃ i, (z i).2.val=62 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (54 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (62 ^^^ q.val) = true →
            q.val=30 ∨ q.val=46 ∨ q.val=58 ∨ q.val=60 ∨ q.val=63 ∨ q.val=54 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n95 ⟨j,t,sj⟩).elim
        · exact (n111 ⟨j,t,sj⟩).elim
        · exact (n123 ⟨j,t,sj⟩).elim
        · exact (n125 ⟨j,t,sj⟩).elim
        · exact (n128 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n63 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p7016 : (f 112 → f 120 → f 127 → f 128 → False) := fun t112 t120 t127 t128 => upper 128 112 120 127 (by decide) t128 t112 t120 t127
  have p7032 : (f 112 → f 120 → f 124 → f 128 → False) := fun t112 t120 t124 t128 => upper 128 112 120 124 (by decide) t128 t112 t120 t124
  have p7034 : (f 64 → f 120 → f 124 → f 128 → False) := fun t64 t120 t124 t128 => upper 128 64 120 124 (by decide) t128 t64 t120 t124
  have p7035 : (f 96 → f 112 → f 124 → f 128 → False) := fun t96 t112 t124 t128 => upper 128 96 112 124 (by decide) t128 t96 t112 t124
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
  have p17247 : (¬f 22 → ¬f 56 → ¬f 86 → ¬f 120 → False) := pair 21 55 (by decide +kernel)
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
  have p17316 : (¬f 48 → f 97 → ¬f 112 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 47 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 47 (by decide) lo hi)
  have p17318 : (¬f 56 → f 97 → ¬f 120 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 55 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 55 (by decide) lo hi)
  have p17322 : (¬f 62 → f 97 → ¬f 126 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 61 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 61 (by decide) lo hi)
  have p17335 : (¬f 38 → ¬f 42 → ¬f 102 → ¬f 106 → False) := pair 37 41 (by decide +kernel)
  have p17338 : (¬f 38 → ¬f 56 → ¬f 102 → ¬f 120 → False) := pair 37 55 (by decide +kernel)
  have p17340 : (¬f 38 → ¬f 62 → ¬f 102 → ¬f 126 → False) := pair 37 61 (by decide +kernel)
  have p602964 : (¬f 4 → f 12 → ¬f 28 → ¬f 35 → f 36 → ¬f 40 → f 43 → ¬f 44 → ¬f 52 → ¬f 76 → f 92 → f 97 → ¬f 100 → f 124 → f 127 → False) := by
    intro h4 h12 h28 h35 h36 h40 h43 h44 h52 h76 h92 h97 h100 h124 h127
    have h164 : f 164 := Classical.byContradiction (fun tmp => p2111 h4 h35 h36 h40 h44 h52 h100 tmp)
    have h136 : ¬f 136 := fun tmp => p2126 tmp h164
    have h140 : ¬f 140 := fun tmp => p2128 tmp h164
    have h148 : ¬f 148 := fun tmp => p2132 tmp h164
    have h160 : ¬f 160 := fun tmp => p2138 tmp h164
    have h167 : ¬f 167 := fun tmp => p2341 h164 tmp
    have h176 : ¬f 176 := fun tmp => p2947 h164 tmp
    have h184 : ¬f 184 := fun tmp => p3521 h164 tmp
    have h190 : ¬f 190 := fun tmp => p3961 h164 tmp
    have h66 : ¬f 66 := fun tmp => p4135 tmp h97
    have h67 : ¬f 67 := fun tmp => p4145 tmp h97
    have h98 : ¬f 98 := fun tmp => p5637 h97 tmp
    have h99 : ¬f 99 := fun tmp => p5647 h97 tmp
    have h101 : ¬f 101 := fun tmp => p5653 h97 tmp
    have h105 : ¬f 105 := fun tmp => p5656 h97 tmp
    have h114 : ¬f 114 := fun tmp => p6366 h97 tmp
    have h117 : ¬f 117 := fun tmp => p6382 h97 tmp
    have h69 : ¬f 69 := fun tmp => p17076 tmp h97
    have h73 : ¬f 73 := fun tmp => p17141 tmp h97
    have q321 : f 6 → f 22 → f 38 → False := fun u6 u22 u38 => p321 u6 u22 u38
    have q365 : f 7 → f 23 → f 39 → False := fun u7 u23 u39 => p365 u7 u23 u39
    have q449 : ¬f 6 → ¬f 7 → ¬f 16 → ¬f 24 → False := fun u6 u7 u16 u24 => p449 h4 u6 u7 u16 u24 h40 h136
    have q452 : f 16 → f 80 → False := fun u16 u80 => p452 u16 u80
    have q454 : f 24 → f 88 → False := fun u24 u88 => p454 u24 u88
    have q542 : f 10 → f 26 → f 42 → False := fun u10 u26 u42 => p542 u10 h12 u26 u42
    have q543 : f 10 → f 26 → f 74 → False := fun u10 u26 u74 => p543 u10 h12 u26 u74
    have q588 : f 11 → f 27 → False := fun u11 u27 => p588 u11 h12 u27 h43
    have q589 : f 11 → f 27 → f 75 → False := fun u11 u27 u75 => p589 u11 h12 u27 u75
    have q668 : ¬f 10 → ¬f 16 → False := fun u10 u16 => p668 h4 u10 h12 u16 h28 h44 h76 h140
    have q669 : ¬f 11 → ¬f 16 → False := fun u11 u16 => p669 h4 u11 h12 u16 h28 h44 h76 h140
    have q670 : ¬f 10 → ¬f 11 → False := fun u10 u11 => p670 h4 u10 u11 h12 h28 h44 h76 h140
    have q674 : ¬f 10 → ¬f 11 → ¬f 16 → False := fun u10 u11 u16 => p674 h4 u10 u11 h12 u16 h28 h44 h140
    have q858 : f 15 → f 16 → False := fun u15 u16 => p858 h12 u15 u16
    have q878 : f 16 → f 32 → False := fun u16 u32 => p878 h12 u16 u32
    have q879 : f 16 → f 48 → False := fun u16 u48 => p879 h12 u16 u48
    have q985 : f 18 → f 20 → f 22 → f 26 → False := fun u18 u20 u22 u26 => p985 u18 u20 u22 u26
    have q1035 : f 19 → f 20 → f 23 → f 27 → False := fun u19 u20 u23 u27 => p1035 u19 u20 u23 u27
    have q1041 : f 19 → f 20 → f 27 → f 83 → False := fun u19 u20 u27 u83 => p1041 u19 u20 u27 u83
    have q1126 : ¬f 18 → f 20 → ¬f 24 → ¬f 84 → False := fun u18 u20 u24 u84 => p1126 h4 u18 u20 u24 h28 h52 u84 h148
    have q1127 : ¬f 19 → f 20 → ¬f 24 → ¬f 84 → False := fun u19 u20 u24 u84 => p1127 h4 u19 u20 u24 h28 h52 u84 h148
    have q1333 : f 20 → f 23 → f 24 → False := fun u20 u23 u24 => p1333 u20 u23 u24
    have q1336 : f 23 → f 24 → f 32 → False := fun u23 u24 u32 => p1336 u23 u24 u32
    have q1343 : f 20 → f 22 → f 24 → False := fun u20 u22 u24 => p1343 u20 u22 u24
    have q1352 : f 20 → f 24 → f 32 → False := fun u20 u24 u32 => p1352 u20 u24 u32
    have q1355 : f 20 → f 24 → f 56 → False := fun u20 u24 u56 => p1355 u20 u24 u56
    have q1358 : f 24 → f 32 → f 56 → False := fun u24 u32 u56 => p1358 u24 u32 u56
    have q1705 : f 26 → f 30 → f 32 → f 62 → False := fun u26 u30 u32 u62 => p1705 u26 u30 u32 u62
    have q1730 : f 30 → f 32 → f 62 → f 64 → False := fun u30 u32 u62 u64 => p1730 u30 u32 u62 u64
    have q1752 : f 23 → f 27 → f 31 → f 32 → False := fun u23 u27 u31 u32 => p1752 u23 u27 u31 u32
    have q1755 : f 27 → f 31 → f 32 → f 95 → False := fun u27 u31 u32 u95 => p1755 u27 u31 u32 u95
    have q1842 : ¬f 16 → ¬f 24 → ¬f 30 → f 32 → ¬f 64 → ¬f 96 → False := fun u16 u24 u30 u32 u64 u96 => p1842 u16 u24 h28 u30 u32 u64 u96 h160
    have q1843 : ¬f 16 → ¬f 24 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → False := fun u16 u24 u31 u32 u64 u96 => p1843 u16 u24 h28 u31 u32 u64 u96 h160
    have q1847 : ¬f 16 → ¬f 24 → ¬f 30 → ¬f 31 → f 32 → ¬f 96 → False := fun u16 u24 u30 u31 u32 u96 => p1847 u16 u24 h28 u30 u31 u32 u96 h160
    have q2312 : ¬f 7 → f 39 → ¬f 47 → ¬f 55 → ¬f 103 → False := fun u7 u39 u47 u55 u103 => p2312 u7 h35 u39 h40 u47 u55 u103 h167
    have q2770 : f 42 → f 46 → f 48 → f 110 → False := fun u42 u46 u48 u110 => p2770 u42 u46 u48 u110
    have q2773 : f 38 → f 46 → f 48 → f 110 → False := fun u38 u46 u48 u110 => p2773 u38 u46 u48 u110
    have q2775 : f 46 → f 48 → f 62 → f 110 → False := fun u46 u48 u62 u110 => p2775 u46 u48 u62 u110
    have q2824 : f 39 → f 47 → f 48 → False := fun u39 u47 u48 => p2824 u39 h43 u47 u48
    have q2827 : f 47 → f 48 → f 111 → False := fun u47 u48 u111 => p2827 h43 u47 u48 u111
    have q2922 : ¬f 16 → ¬f 46 → f 48 → ¬f 64 → ¬f 112 → False := fun u16 u46 u48 u64 u112 => p2922 u16 h40 h44 u46 u48 u64 u112 h176
    have q2926 : ¬f 16 → ¬f 46 → ¬f 47 → f 48 → ¬f 112 → False := fun u16 u46 u47 u48 u112 => p2926 u16 h40 h44 u46 u47 u48 u112 h176
    have q3337 : f 38 → f 54 → f 56 → f 62 → False := fun u38 u54 u56 u62 => p3337 u38 u54 u56 u62
    have q3338 : f 22 → f 54 → f 56 → f 62 → False := fun u22 u54 u56 u62 => p3338 u22 u54 u56 u62
    have q3339 : f 54 → f 56 → f 62 → f 118 → False := fun u54 u56 u62 u118 => p3339 u54 u56 u62 u118
    have q3340 : f 22 → f 38 → f 54 → f 56 → False := fun u22 u38 u54 u56 => p3340 u22 u38 u54 u56
    have q3341 : f 38 → f 54 → f 56 → f 118 → False := fun u38 u54 u56 u118 => p3341 u38 u54 u56 u118
    have q3342 : f 22 → f 54 → f 56 → f 118 → False := fun u22 u54 u56 u118 => p3342 u22 u54 u56 u118
    have q3350 : f 38 → f 54 → f 62 → f 118 → False := fun u38 u54 u62 u118 => p3350 u38 u54 u62 u118
    have q3352 : f 22 → f 38 → f 54 → f 118 → False := fun u22 u38 u54 u118 => p3352 u22 u38 u54 u118
    have q3402 : f 39 → f 55 → f 56 → f 119 → False := fun u39 u55 u56 u119 => p3402 u39 u55 u56 u119
    have q3431 : f 55 → f 56 → f 63 → f 64 → False := fun u55 u56 u63 u64 => p3431 u55 u56 u63 u64
    have q3496 : ¬f 24 → ¬f 54 → f 56 → ¬f 64 → ¬f 120 → False := fun u24 u54 u56 u64 u120 => p3496 u24 h40 h52 u54 u56 u64 u120 h184
    have q3499 : ¬f 24 → ¬f 54 → ¬f 55 → f 56 → ¬f 120 → False := fun u24 u54 u55 u56 u120 => p3499 u24 h40 h52 u54 u55 u56 u120 h184
    have q3937 : ¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → ¬f 61 → f 62 → ¬f 126 → False := fun u30 u46 u54 u58 u61 u62 u126 => p3937 u30 u46 u54 u58 u61 u62 u126 h190
    have q4051 : f 32 → f 62 → f 63 → f 64 → False := fun u32 u62 u63 u64 => p4051 u32 u62 u63 u64
    have q4065 : f 32 → f 60 → f 62 → f 64 → False := fun u32 u60 u62 u64 => p4065 u32 u60 u62 u64
    have q4068 : f 32 → f 56 → f 62 → f 64 → False := fun u32 u56 u62 u64 => p4068 u32 u56 u62 u64
    have q4070 : f 32 → f 48 → f 62 → f 64 → False := fun u32 u48 u62 u64 => p4070 u32 u48 u62 u64
    have q4076 : f 32 → f 48 → f 60 → f 64 → False := fun u32 u48 u60 u64 => p4076 u32 u48 u60 u64
    have q4079 : f 32 → f 48 → f 56 → f 64 → False := fun u32 u48 u56 u64 => p4079 u32 u48 u56 u64
    have q4404 : f 70 → f 86 → f 102 → False := fun u70 u86 u102 => p4404 u70 u86 u102
    have q4492 : f 71 → f 104 → False := fun u71 u104 => p4492 u71 u104
    have q4502 : f 70 → f 104 → False := fun u70 u104 => p4502 u70 u104
    have q4511 : f 80 → f 104 → False := fun u80 u104 => p4511 u80 u104
    have q4512 : f 88 → f 104 → False := fun u88 u104 => p4512 u88 u104
    have q4609 : f 10 → f 74 → f 90 → f 106 → False := fun u10 u74 u90 u106 => p4609 u10 u74 u90 u106
    have q4615 : ¬f 10 → f 74 → ¬f 78 → ¬f 90 → False := fun u10 u74 u78 u90 => p4615 u10 h66 h73 u74 h76 u78 u90
    have q4622 : f 74 → f 90 → f 106 → f 122 → False := fun u74 u90 u106 u122 => p4622 u74 u90 u106 u122
    have q4660 : ¬f 11 → f 75 → ¬f 91 → ¬f 107 → False := fun u11 u75 u91 u107 => p4660 u11 h67 h73 u75 h76 u91 u107
    have q4757 : ¬f 78 → ¬f 79 → ¬f 93 → ¬f 109 → False := fun u78 u79 u93 u109 => p4757 h69 h73 u78 u79 u93 u109
    have q4764 : f 74 → f 78 → f 80 → False := fun u74 u78 u80 => p4764 u74 u78 u80
    have q4771 : f 74 → f 78 → f 110 → False := fun u74 u78 u110 => p4771 u74 u78 u110
    have q4845 : ¬f 15 → ¬f 71 → ¬f 75 → f 79 → ¬f 80 → ¬f 95 → ¬f 111 → False := fun u15 u71 u75 u79 u80 u95 u111 => p4845 u15 u71 u75 u79 u80 u95 u111
    have q4864 : f 79 → f 80 → f 112 → False := fun u79 u80 u112 => p4864 u79 u80 u112
    have q4874 : f 78 → f 80 → f 112 → False := fun u78 u80 u112 => p4874 u78 u80 u112
    have q4885 : f 80 → f 96 → f 112 → False := fun u80 u96 u112 => p4885 u80 u96 u112
    have q5091 : f 85 → f 86 → f 87 → f 93 → False := fun u85 u86 u87 u93 => p5091 u85 u86 u87 u93
    have q5222 : ¬f 23 → ¬f 83 → ¬f 85 → f 87 → ¬f 88 → ¬f 95 → ¬f 119 → False := fun u23 u83 u85 u87 u88 u95 u119 => p5222 u23 u83 u85 u87 u88 u95 u119
    have q5237 : f 87 → f 88 → f 96 → False := fun u87 u88 u96 => p5237 u87 u88 u96
    have q5240 : f 87 → f 88 → f 120 → False := fun u87 u88 u120 => p5240 u87 u88 u120
    have q5250 : f 86 → f 88 → f 120 → False := fun u86 u88 u120 => p5250 u86 u88 u120
    have q5361 : f 90 → f 94 → f 96 → False := fun u90 u94 u96 => p5361 u90 h92 u94 u96
    have q5412 : f 90 → f 91 → False := fun u90 u91 => p5412 u90 u91 h92 h124
    have q5416 : f 91 → f 96 → False := fun u91 u96 => p5416 u91 h92 u96 h124
    have q5419 : f 84 → f 91 → False := fun u84 u91 => p5419 u84 u91 h92 h124
    have q5426 : f 90 → f 96 → False := fun u90 u96 => p5426 u90 h92 u96 h124
    have q5435 : f 84 → f 96 → False := fun u84 u96 => p5435 u84 h92 u96 h124
    have q5498 : f 86 → f 93 → f 94 → f 96 → False := fun u86 u93 u94 u96 => p5498 u86 u93 u94 u96
    have q5523 : f 86 → f 90 → f 94 → f 126 → False := fun u86 u90 u94 u126 => p5523 u86 u90 u94 u126
    have q5528 : f 78 → f 86 → f 94 → f 126 → False := fun u78 u86 u94 u126 => p5528 u78 u86 u94 u126
    have q5541 : f 87 → f 93 → f 95 → f 96 → False := fun u87 u93 u95 u96 => p5541 u87 u93 u95 u96
    have q5543 : f 93 → f 95 → f 96 → False := fun u93 u95 u96 => p5543 u93 u95 u96 h127
    have q5552 : f 79 → f 95 → f 96 → False := fun u79 u95 u96 => p5552 u79 u95 u96 h127
    have q5557 : f 91 → f 93 → f 95 → False := fun u91 u93 u95 => p5557 u91 u93 u95 h127
    have q5620 : ¬f 32 → ¬f 80 → ¬f 88 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False := fun u32 u80 u88 u94 u95 u96 u128 => p5620 u32 u80 u88 u94 u95 u96 u128
    have q5902 : ¬f 38 → ¬f 70 → f 102 → ¬f 110 → ¬f 118 → False := fun u38 u70 u102 u110 u118 => p5902 u38 u70 h98 h101 u102 u110 u118
    have q5905 : ¬f 38 → ¬f 70 → f 102 → ¬f 104 → ¬f 110 → False := fun u38 u70 u102 u104 u110 => p5905 u38 u70 h98 h101 u102 u104 u110
    have q5906 : ¬f 38 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False := fun u38 u102 u104 u110 u118 => p5906 u38 h98 h101 u102 u104 u110 u118
    have q5951 : ¬f 39 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False := fun u39 u103 u104 u111 u119 => p5951 u39 h99 h101 u103 u104 u111 u119
    have q5966 : f 103 → f 104 → f 112 → False := fun u103 u104 u112 => p5966 u103 u104 u112
    have q5968 : f 103 → f 104 → f 120 → False := fun u103 u104 u120 => p5968 u103 u104 u120
    have q5976 : f 102 → f 104 → f 112 → False := fun u102 u104 u112 => p5976 u102 u104 u112
    have q5987 : f 104 → f 112 → f 120 → False := fun u104 u112 u120 => p5987 u104 u112 u120
    have q6083 : ¬f 42 → ¬f 74 → f 106 → ¬f 110 → ¬f 122 → False := fun u42 u74 u106 u110 u122 => p6083 u42 u74 h98 h105 u106 u110 u122
    have q6084 : ¬f 42 → ¬f 74 → f 106 → ¬f 108 → ¬f 122 → False := fun u42 u74 u106 u108 u122 => p6084 u42 u74 h98 h105 u106 u108 u122
    have q6086 : ¬f 42 → ¬f 74 → f 106 → ¬f 108 → ¬f 110 → False := fun u42 u74 u106 u108 u110 => p6086 u42 u74 h98 h105 u106 u108 u110
    have q6087 : ¬f 42 → f 106 → ¬f 108 → ¬f 110 → ¬f 122 → False := fun u42 u106 u108 u110 u122 => p6087 u42 h98 h105 u106 u108 u110 u122
    have q6089 : f 106 → f 108 → f 110 → f 112 → False := fun u106 u108 u110 u112 => p6089 u106 u108 u110 u112
    have q6090 : f 106 → f 108 → f 122 → False := fun u106 u108 u122 => p6090 u106 u108 u122 h124
    have q6091 : f 106 → f 110 → f 122 → f 126 → False := fun u106 u110 u122 u126 => p6091 u106 u110 u122 u126
    have q6133 : ¬f 75 → f 107 → ¬f 108 → ¬f 111 → ¬f 123 → False := fun u75 u107 u108 u111 u123 => p6133 u75 h99 h105 u107 u108 u111 u123
    have q6137 : f 106 → f 107 → f 108 → f 112 → False := fun u106 u107 u108 u112 => p6137 u106 u107 u108 u112
    have q6153 : f 106 → f 108 → f 112 → False := fun u106 u108 u112 => p6153 u106 u108 u112 h124
    have q6225 : f 106 → f 109 → f 110 → f 112 → False := fun u106 u109 u110 u112 => p6225 u106 u109 u110 u112
    have q6240 : f 102 → f 106 → f 110 → f 112 → False := fun u102 u106 u110 u112 => p6240 u102 u106 u110 u112
    have q6241 : f 106 → f 110 → f 112 → f 126 → False := fun u106 u110 u112 u126 => p6241 u106 u110 u112 u126
    have q6242 : f 78 → f 106 → f 110 → f 112 → False := fun u78 u106 u110 u112 => p6242 u78 u106 u110 u112
    have q6243 : f 46 → f 106 → f 110 → f 112 → False := fun u46 u106 u110 u112 => p6243 u46 u106 u110 u112
    have q6252 : f 46 → f 102 → f 106 → f 110 → False := fun u46 u102 u106 u110 => p6252 u46 u102 u106 u110
    have q6254 : f 46 → f 106 → f 110 → f 126 → False := fun u46 u106 u110 u126 => p6254 u46 u106 u110 u126
    have q6257 : f 46 → f 102 → f 110 → f 126 → False := fun u46 u102 u110 u126 => p6257 u46 u102 u110 u126
    have q6274 : f 107 → f 111 → f 112 → False := fun u107 u111 u112 => p6274 u107 u111 u112 h127
    have q6277 : f 103 → f 111 → f 112 → False := fun u103 u111 u112 => p6277 u103 u111 u112 h127
    have q6280 : f 79 → f 111 → f 112 → False := fun u79 u111 u112 => p6280 u79 u111 u112 h127
    have q6281 : f 47 → f 111 → f 112 → False := fun u47 u111 u112 => p6281 u47 u111 u112 h127
    have q6312 : f 104 → f 110 → f 111 → f 112 → False := fun u104 u110 u111 u112 => p6312 u104 u110 u111 u112
    have q6314 : f 80 → f 110 → f 111 → f 112 → False := fun u80 u110 u111 u112 => p6314 u80 u110 u111 u112
    have q6330 : f 104 → f 110 → f 112 → f 128 → False := fun u104 u110 u112 u128 => p6330 u104 u110 u112 u128
    have q6346 : ¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → f 112 → ¬f 128 → False := fun u48 u80 u104 u108 u110 u112 u128 => p6346 u48 u80 u104 u108 u110 u112 u128
    have q6347 : ¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 111 → f 112 → ¬f 128 → False := fun u48 u80 u104 u108 u111 u112 u128 => p6347 u48 u80 u104 u108 u111 u112 u128
    have q6349 : ¬f 48 → ¬f 80 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False := fun u48 u80 u108 u110 u111 u112 u128 => p6349 u48 u80 u108 u110 u111 u112 u128
    have q6351 : ¬f 48 → ¬f 104 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False := fun u48 u104 u108 u110 u111 u112 u128 => p6351 u48 u104 u108 u110 u111 u112 u128
    have q6517 : f 84 → f 116 → f 120 → False := fun u84 u116 u120 => p6517 u84 u116 u120 h124
    have q6602 : f 54 → f 102 → f 118 → f 120 → False := fun u54 u102 u118 u120 => p6602 u54 u102 u118 u120
    have q6611 : f 54 → f 102 → f 118 → f 126 → False := fun u54 u102 u118 u126 => p6611 u54 u102 u118 u126
    have q6612 : f 54 → f 86 → f 118 → f 126 → False := fun u54 u86 u118 u126 => p6612 u54 u86 u118 u126
    have q6615 : ¬f 54 → ¬f 86 → ¬f 102 → f 118 → ¬f 126 → False := fun u54 u86 u102 u118 u126 => p6615 u54 u86 u102 h114 h117 u118 u126
    have q6631 : f 103 → f 119 → f 120 → False := fun u103 u119 u120 => p6631 u103 u119 u120 h127
    have q6632 : f 87 → f 119 → f 120 → False := fun u87 u119 u120 => p6632 u87 u119 u120 h127
    have q6633 : f 55 → f 119 → f 120 → False := fun u55 u119 u120 => p6633 u55 u119 u120 h127
    have q6700 : ¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 118 → f 120 → ¬f 128 → False := fun u56 u88 u104 u116 u118 u120 u128 => p6700 u56 u88 u104 u116 u118 u120 u128
    have q6701 : ¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 119 → f 120 → ¬f 128 → False := fun u56 u88 u104 u116 u119 u120 u128 => p6701 u56 u88 u104 u116 u119 u120 u128
    have q6702 : ¬f 56 → ¬f 88 → ¬f 104 → ¬f 118 → ¬f 119 → f 120 → ¬f 128 → False := fun u56 u88 u104 u118 u119 u120 u128 => p6702 u56 u88 u104 u118 u119 u120 u128
    have q6768 : f 106 → f 122 → f 126 → False := fun u106 u122 u126 => p6768 u106 u122 h124 u126
    have q6774 : f 90 → f 106 → f 122 → False := fun u90 u106 u122 => p6774 u90 u106 u122 h124
    have q6775 : f 58 → f 106 → f 122 → False := fun u58 u106 u122 => p6775 u58 u106 u122 h124
    have q6801 : f 107 → f 123 → False := fun u107 u123 => p6801 u107 u123 h124 h127
    have q6802 : f 91 → f 123 → False := fun u91 u123 => p6802 u91 u123 h124 h127
    have q6841 : f 122 → f 123 → False := fun u122 u123 => p6841 h92 u122 u123 h124
    have q6855 : f 122 → f 128 → False := fun u122 u128 => p6855 h92 u122 h124 u128
    have q6858 : f 116 → f 122 → False := fun u116 u122 => p6858 h92 u116 u122 h124
    have q6866 : f 108 → f 128 → False := fun u108 u128 => p6866 h92 u108 h124 u128
    have q6878 : ¬f 60 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → ¬f 128 → False := fun u60 u108 u116 u122 u123 u128 => p6878 u60 u108 u116 u122 u123 h124 u128
    have q6904 : f 61 → f 93 → f 125 → False := fun u61 u93 u125 => p6904 u61 u93 u125 h127
    have q6958 : ¬f 62 → ¬f 94 → ¬f 110 → ¬f 118 → ¬f 122 → f 126 → ¬f 128 → False := fun u62 u94 u110 u118 u122 u126 u128 => p6958 u62 u94 u110 u118 u122 u126 u128
    have q7001 : ¬f 63 → ¬f 95 → ¬f 111 → ¬f 119 → ¬f 123 → ¬f 128 → False := fun u63 u95 u111 u119 u123 u128 => p7001 u63 u95 u111 u119 u123 h127 u128
    have q7003 : ¬f 63 → ¬f 95 → ¬f 111 → ¬f 123 → ¬f 125 → ¬f 128 → False := fun u63 u95 u111 u123 u125 u128 => p7003 u63 u95 u111 u123 u125 h127 u128
    have q7016 : f 112 → f 120 → f 128 → False := fun u112 u120 u128 => p7016 u112 u120 h127 u128
    have q7032 : f 112 → f 120 → f 128 → False := fun u112 u120 u128 => p7032 u112 u120 h124 u128
    have q7034 : f 64 → f 120 → f 128 → False := fun u64 u120 u128 => p7034 u64 u120 h124 u128
    have q7035 : f 96 → f 112 → f 128 → False := fun u96 u112 u128 => p7035 u96 u112 h124 u128
    have q17224 : ¬f 20 → ¬f 84 → False := fun u20 u84 => p17224 u20 u84 h97
    have q17240 : ¬f 22 → ¬f 86 → False := fun u22 u86 => p17240 u22 u86 h97
    have q17242 : ¬f 22 → ¬f 38 → ¬f 86 → ¬f 102 → False := fun u22 u38 u86 u102 => p17242 u22 u38 u86 u102
    have q17247 : ¬f 22 → ¬f 56 → ¬f 86 → ¬f 120 → False := fun u22 u56 u86 u120 => p17247 u22 u56 u86 u120
    have q17255 : ¬f 23 → ¬f 87 → False := fun u23 u87 => p17255 u23 u87 h97
    have q17269 : ¬f 26 → ¬f 90 → False := fun u26 u90 => p17269 u26 u90 h97
    have q17282 : ¬f 27 → ¬f 91 → False := fun u27 u91 => p17282 u27 u91 h97
    have q17294 : ¬f 32 → ¬f 96 → False := fun u32 u96 => p17294 u32 u96 h97
    have q17308 : ¬f 38 → ¬f 102 → False := fun u38 u102 => p17308 u38 h97 u102
    have q17310 : ¬f 39 → ¬f 103 → False := fun u39 u103 => p17310 u39 h97 u103
    have q17312 : ¬f 42 → ¬f 106 → False := fun u42 u106 => p17312 u42 h97 u106
    have q17316 : ¬f 48 → ¬f 112 → False := fun u48 u112 => p17316 u48 h97 u112
    have q17318 : ¬f 56 → ¬f 120 → False := fun u56 u120 => p17318 u56 h97 u120
    have q17322 : ¬f 62 → ¬f 126 → False := fun u62 u126 => p17322 u62 h97 u126
    have q17335 : ¬f 38 → ¬f 42 → ¬f 102 → ¬f 106 → False := fun u38 u42 u102 u106 => p17335 u38 u42 u102 u106
    have q17338 : ¬f 38 → ¬f 56 → ¬f 102 → ¬f 120 → False := fun u38 u56 u102 u120 => p17338 u38 u56 u102 u120
    have q17340 : ¬f 38 → ¬f 62 → ¬f 102 → ¬f 126 → False := fun u38 u62 u102 u126 => p17340 u38 u62 u102 u126
    have q54953 : ¬f 19 → f 20 → ¬f 24 → f 116 → f 120 → False := fun u19 u20 u24 u116 u120 => q1127 u19 u20 u24 (fun tmp => q6517 tmp u116 u120)
    have q57127 : ¬f 56 → f 84 → ¬f 88 → ¬f 104 → ¬f 119 → f 120 → ¬f 128 → False := fun u56 u84 u88 u104 u119 u120 u128 => q6701 u56 u88 u104 (fun tmp => q6517 u84 tmp u120) u119 u120 u128
    have q57128 : ¬f 56 → f 84 → ¬f 88 → ¬f 104 → f 112 → ¬f 119 → f 120 → False := fun u56 u84 u88 u104 u112 u119 u120 => q57127 u56 u84 u88 u104 u119 u120 (fun tmp => q7032 u112 u120 tmp)
    have q57335 : ¬f 48 → ¬f 80 → ¬f 104 → f 107 → ¬f 108 → f 112 → ¬f 128 → False := fun u48 u80 u104 u107 u108 u112 u128 => q6347 u48 u80 u104 u108 (fun tmp => q6274 u107 tmp u112) u112 u128
    have q57336 : ¬f 48 → ¬f 80 → ¬f 104 → f 107 → ¬f 108 → f 112 → f 120 → False := fun u48 u80 u104 u107 u108 u112 u120 => q57335 u48 u80 u104 u107 u108 u112 (fun tmp => q7016 u112 u120 tmp)
    have q59255 : ¬f 42 → f 74 → f 90 → f 106 → ¬f 108 → ¬f 110 → False := fun u42 u74 u90 u106 u108 u110 => q6087 u42 u106 u108 u110 (fun tmp => q4622 u74 u90 u106 tmp)
    have q59256 : ¬f 42 → f 90 → f 106 → ¬f 108 → ¬f 110 → False := fun u42 u90 u106 u108 u110 => q6086 u42 (fun tmp => q59255 u42 tmp u90 u106 u108 u110) u106 u108 u110
    have q60088 : ¬f 32 → ¬f 80 → f 87 → ¬f 88 → f 93 → ¬f 94 → f 96 → ¬f 128 → False := fun u32 u80 u87 u88 u93 u94 u96 u128 => q5620 u32 u80 u88 u94 (fun tmp => q5541 u87 u93 tmp u96) u96 u128
    have q80320 : ¬f 78 → ¬f 93 → f 95 → f 96 → ¬f 109 → False := fun u78 u93 u95 u96 u109 => q4757 u78 (fun tmp => q5552 tmp u95 u96) u93 u109
    have q80321 : ¬f 78 → f 95 → f 96 → ¬f 109 → False := fun u78 u95 u96 u109 => q80320 u78 (fun tmp => q5543 tmp u95 u96) u95 u96 u109
    have q94843 : f 22 → f 54 → ¬f 56 → ¬f 102 → f 118 → ¬f 120 → False := fun u22 u54 u56 u102 u118 u120 => q17338 (fun tmp => q3352 u22 tmp u54 u118) u56 u102 u120
    have q94844 : f 54 → ¬f 56 → ¬f 86 → ¬f 102 → f 118 → ¬f 120 → False := fun u54 u56 u86 u102 u118 u120 => q17247 (fun tmp => q94843 tmp u54 u56 u102 u118 u120) u56 u86 u120
    have q94845 : ¬f 22 → f 54 → f 56 → ¬f 86 → ¬f 102 → f 118 → False := fun u22 u54 u56 u86 u102 u118 => q17242 u22 (fun tmp => q3341 tmp u54 u56 u118) u86 u102
    have q94846 : f 54 → f 56 → ¬f 86 → ¬f 102 → f 118 → False := fun u54 u56 u86 u102 u118 => q94845 (fun tmp => q3342 tmp u54 u56 u118) u54 u56 u86 u102 u118
    have q94847 : f 54 → ¬f 86 → ¬f 102 → f 118 → ¬f 120 → False := fun u54 u86 u102 u118 u120 => q94844 u54 (fun tmp => q94846 u54 tmp u86 u102 u118) u86 u102 u118 u120
    have q94852 : ¬f 42 → f 46 → f 48 → ¬f 102 → ¬f 106 → f 110 → False := fun u42 u46 u48 u102 u106 u110 => q17335 (fun tmp => q2773 tmp u46 u48 u110) u42 u102 u106
    have q94853 : ¬f 42 → f 46 → f 48 → ¬f 106 → f 110 → f 126 → False := fun u42 u46 u48 u106 u110 u126 => q94852 u42 u46 u48 (fun tmp => q6257 u46 tmp u110 u126) u106 u110
    have q94854 : f 46 → f 48 → ¬f 106 → f 110 → f 126 → False := fun u46 u48 u106 u110 u126 => q94853 (fun tmp => q2770 tmp u46 u48 u110) u46 u48 u106 u110 u126
    have q94880 : f 54 → ¬f 102 → f 118 → ¬f 120 → f 126 → False := fun u54 u102 u118 u120 u126 => q94847 u54 (fun tmp => q6612 u54 tmp u118 u126) u102 u118 u120
    have q94881 : f 54 → f 118 → ¬f 120 → f 126 → False := fun u54 u118 u120 u126 => q94880 u54 (fun tmp => q6611 u54 tmp u118 u126) u118 u120 u126
    have q100855 : f 46 → f 48 → f 110 → f 126 → False := fun u46 u48 u110 u126 => q94854 u46 u48 (fun tmp => q6254 u46 tmp u110 u126) u110 u126
    have q104280 : ¬f 16 → f 27 → False := fun u16 u27 => q669 (fun tmp => q588 tmp u27) u16
    have q112345 : ¬f 48 → ¬f 80 → f 107 → ¬f 108 → f 112 → f 120 → False := fun u48 u80 u107 u108 u112 u120 => q57336 u48 u80 (fun tmp => q5987 tmp u112 u120) u107 u108 u112 u120
    have q112413 : ¬f 56 → ¬f 88 → ¬f 104 → f 112 → ¬f 116 → ¬f 119 → f 120 → False := fun u56 u88 u104 u112 u116 u119 u120 => q6701 u56 u88 u104 u116 u119 u120 (fun tmp => q7016 u112 u120 tmp)
    have q112414 : ¬f 56 → ¬f 88 → f 112 → ¬f 116 → ¬f 119 → f 120 → False := fun u56 u88 u112 u116 u119 u120 => q112413 u56 u88 (fun tmp => q5987 tmp u112 u120) u112 u116 u119 u120
    have q112551 : ¬f 24 → ¬f 54 → f 56 → f 63 → f 64 → ¬f 120 → False := fun u24 u54 u56 u63 u64 u120 => q3499 u24 u54 (fun tmp => q3431 tmp u56 u63 u64) u56 u120
    have q112552 : ¬f 24 → ¬f 54 → f 56 → f 63 → ¬f 120 → False := fun u24 u54 u56 u63 u120 => q3496 u24 u54 u56 (fun tmp => q112551 u24 u54 u56 u63 tmp u120) u120
    have q112621 : f 27 → f 48 → False := fun u27 u48 => q104280 (fun tmp => q879 tmp u48) u27
    have q112861 : ¬f 38 → f 46 → ¬f 62 → f 106 → f 110 → ¬f 126 → False := fun u38 u46 u62 u106 u110 u126 => q17340 u38 u62 (fun tmp => q6252 u46 tmp u106 u110) u126
    have q112862 : ¬f 38 → f 46 → f 48 → ¬f 62 → f 106 → f 110 → False := fun u38 u46 u48 u62 u106 u110 => q112861 u38 u46 u62 u106 u110 (fun tmp => q100855 u46 u48 u110 tmp)
    have q112863 : f 46 → f 48 → ¬f 62 → f 106 → f 110 → False := fun u46 u48 u62 u106 u110 => q112862 (fun tmp => q2773 tmp u46 u48 u110) u46 u48 u62 u106 u110
    have q112864 : f 46 → f 48 → f 106 → f 110 → False := fun u46 u48 u106 u110 => q112863 u46 u48 (fun tmp => q2775 u46 u48 tmp u110) u106 u110
    have q114293 : ¬f 11 → f 32 → False := fun u11 u32 => q669 u11 (fun tmp => q878 tmp u32)
    have q114312 : ¬f 48 → f 104 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False := fun u48 u104 u108 u110 u111 u112 u128 => q6349 u48 (fun tmp => q4511 tmp u104) u108 u110 u111 u112 u128
    have q114313 : ¬f 48 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False := fun u48 u108 u110 u111 u112 u128 => q6351 u48 (fun tmp => q114312 u48 tmp u108 u110 u111 u112 u128) u108 u110 u111 u112 u128
    have q114376 : f 27 → f 32 → f 75 → False := fun u27 u32 u75 => q114293 (fun tmp => q589 tmp u27 u75) u32
    have q114534 : ¬f 75 → f 107 → ¬f 108 → f 112 → ¬f 123 → False := fun u75 u107 u108 u112 u123 => q6133 u75 u107 u108 (fun tmp => q6274 u107 tmp u112) u123
    have q114536 : ¬f 75 → f 107 → ¬f 108 → f 112 → False := fun u75 u107 u108 u112 => q114534 u75 u107 u108 u112 (fun tmp => q6801 u107 tmp)
    have q114545 : f 27 → f 32 → f 107 → ¬f 108 → f 112 → False := fun u27 u32 u107 u108 u112 => q114536 (fun tmp => q114376 u27 u32 tmp) u107 u108 u112
    have q114551 : f 27 → f 32 → f 106 → f 107 → f 112 → False := fun u27 u32 u106 u107 u112 => q114545 u27 u32 u107 (fun tmp => q6137 u106 u107 tmp u112) u112
    have q114552 : f 27 → f 32 → ¬f 48 → f 106 → f 107 → False := fun u27 u32 u48 u106 u107 => q17316 u48 (fun tmp => q114551 u27 u32 u106 u107 tmp)
    have q114553 : f 27 → f 32 → ¬f 42 → ¬f 48 → f 107 → False := fun u27 u32 u42 u48 u107 => q17312 u42 (fun tmp => q114552 u27 u32 u48 tmp u107)
    have q114603 : ¬f 32 → f 84 → False := fun u32 u84 => q17294 u32 (fun tmp => q5435 u84 tmp)
    have q114711 : f 27 → ¬f 42 → ¬f 48 → f 84 → f 107 → False := fun u27 u42 u48 u84 u107 => q114603 (fun tmp => q114553 u27 tmp u42 u48 u107) u84
    have q115034 : f 10 → f 74 → ¬f 90 → False := fun u10 u74 u90 => q17269 (fun tmp => q543 u10 tmp u74) u90
    have q115035 : f 10 → f 74 → f 106 → False := fun u10 u74 u106 => q115034 u10 u74 (fun tmp => q4609 u10 u74 tmp u106)
    have q115347 : f 18 → f 20 → f 22 → ¬f 90 → False := fun u18 u20 u22 u90 => q17269 (fun tmp => q985 u18 u20 u22 tmp) u90
    have q115348 : f 18 → f 20 → ¬f 86 → ¬f 90 → False := fun u18 u20 u86 u90 => q17240 (fun tmp => q115347 u18 u20 tmp u90) u86
    have q115349 : f 18 → f 20 → ¬f 86 → f 94 → f 96 → False := fun u18 u20 u86 u94 u96 => q115348 u18 u20 u86 (fun tmp => q5361 tmp u94 u96)
    have q115350 : f 18 → f 20 → f 93 → f 94 → f 96 → False := fun u18 u20 u93 u94 u96 => q115349 u18 u20 (fun tmp => q5498 tmp u93 u94 u96) u94 u96
    have q115351 : f 18 → f 20 → ¬f 32 → ¬f 80 → ¬f 88 → f 93 → ¬f 95 → f 96 → ¬f 128 → False := fun u18 u20 u32 u80 u88 u93 u95 u96 u128 => q5620 u32 u80 u88 (fun tmp => q115350 u18 u20 u93 tmp u96) u95 u96 u128
    have q115352 : f 18 → f 20 → ¬f 32 → ¬f 80 → f 87 → ¬f 88 → f 93 → f 96 → ¬f 128 → False := fun u18 u20 u32 u80 u87 u88 u93 u96 u128 => q115351 u18 u20 u32 u80 u88 u93 (fun tmp => q5541 u87 u93 tmp u96) u96 u128
    have q115353 : f 18 → f 20 → ¬f 23 → ¬f 32 → ¬f 80 → ¬f 88 → f 93 → f 96 → ¬f 128 → False := fun u18 u20 u23 u32 u80 u88 u93 u96 u128 => q17255 u23 (fun tmp => q115352 u18 u20 u32 u80 tmp u88 u93 u96 u128)
    have q115354 : f 18 → f 19 → f 20 → f 27 → ¬f 32 → ¬f 80 → ¬f 88 → f 93 → f 96 → ¬f 128 → False := fun u18 u19 u20 u27 u32 u80 u88 u93 u96 u128 => q115353 u18 u20 (fun tmp => q1035 u19 u20 tmp u27) u32 u80 u88 u93 u96 u128
    have q115355 : f 18 → f 20 → ¬f 24 → f 27 → ¬f 32 → ¬f 80 → ¬f 84 → ¬f 88 → f 93 → f 96 → ¬f 128 → False := fun u18 u20 u24 u27 u32 u80 u84 u88 u93 u96 u128 => q1127 (fun tmp => q115354 u18 tmp u20 u27 u32 u80 u88 u93 u96 u128) u20 u24 u84
    have q115356 : f 20 → ¬f 24 → f 27 → ¬f 32 → ¬f 80 → ¬f 84 → ¬f 88 → f 93 → f 96 → ¬f 128 → False := fun u20 u24 u27 u32 u80 u84 u88 u93 u96 u128 => q1126 (fun tmp => q115355 tmp u20 u24 u27 u32 u80 u84 u88 u93 u96 u128) u20 u24 u84
    have q115357 : ¬f 24 → f 27 → ¬f 32 → ¬f 80 → ¬f 84 → ¬f 88 → f 93 → f 96 → ¬f 128 → False := fun u24 u27 u32 u80 u84 u88 u93 u96 u128 => q17224 (fun tmp => q115356 tmp u24 u27 u32 u80 u84 u88 u93 u96 u128) u84
    have q115359 : ¬f 24 → f 27 → ¬f 32 → ¬f 80 → ¬f 84 → ¬f 88 → f 93 → ¬f 128 → False := fun u24 u27 u32 u80 u84 u88 u93 u128 => q17294 u32 (fun tmp => q115357 u24 u27 u32 u80 u84 u88 u93 tmp u128)
    have q115360 : ¬f 32 → ¬f 80 → f 86 → f 87 → ¬f 88 → f 93 → f 96 → ¬f 128 → False := fun u32 u80 u86 u87 u88 u93 u96 u128 => q60088 u32 u80 u87 u88 u93 (fun tmp => q5498 u86 u93 tmp u96) u96 u128
    have q115361 : ¬f 23 → ¬f 32 → ¬f 80 → f 86 → ¬f 88 → f 93 → f 96 → ¬f 128 → False := fun u23 u32 u80 u86 u88 u93 u96 u128 => q17255 u23 (fun tmp => q115360 u32 u80 u86 tmp u88 u93 u96 u128)
    have q115362 : ¬f 22 → ¬f 23 → ¬f 32 → ¬f 80 → ¬f 88 → f 93 → f 96 → ¬f 128 → False := fun u22 u23 u32 u80 u88 u93 u96 u128 => q17240 u22 (fun tmp => q115361 u23 u32 u80 tmp u88 u93 u96 u128)
    have q115363 : f 20 → ¬f 22 → f 24 → ¬f 32 → ¬f 80 → ¬f 88 → f 93 → f 96 → ¬f 128 → False := fun u20 u22 u24 u32 u80 u88 u93 u96 u128 => q115362 u22 (fun tmp => q1333 u20 tmp u24) u32 u80 u88 u93 u96 u128
    have q115364 : f 20 → f 24 → ¬f 32 → ¬f 80 → ¬f 88 → f 93 → f 96 → ¬f 128 → False := fun u20 u24 u32 u80 u88 u93 u96 u128 => q115363 u20 (fun tmp => q1343 u20 tmp u24) u24 u32 u80 u88 u93 u96 u128
    have q115365 : f 20 → f 24 → ¬f 32 → ¬f 80 → ¬f 88 → f 93 → ¬f 128 → False := fun u20 u24 u32 u80 u88 u93 u128 => q17294 u32 (fun tmp => q115364 u20 u24 u32 u80 u88 u93 tmp u128)
    have q115764 : f 74 → ¬f 78 → ¬f 90 → f 106 → False := fun u74 u78 u90 u106 => q4615 (fun tmp => q115035 tmp u74 u106) u74 u78 u90
    have q115815 : ¬f 48 → ¬f 80 → f 106 → f 107 → f 112 → f 120 → False := fun u48 u80 u106 u107 u112 u120 => q112345 u48 u80 u107 (fun tmp => q6137 u106 u107 tmp u112) u112 u120
    have q115816 : ¬f 48 → ¬f 80 → f 106 → f 107 → f 120 → False := fun u48 u80 u106 u107 u120 => q17316 u48 (fun tmp => q115815 u48 u80 u106 u107 tmp u120)
    have q115817 : ¬f 42 → ¬f 48 → ¬f 80 → f 107 → f 120 → False := fun u42 u48 u80 u107 u120 => q17312 u42 (fun tmp => q115816 u48 u80 tmp u107 u120)
    have q115829 : f 20 → ¬f 54 → f 56 → f 63 → ¬f 120 → False := fun u20 u54 u56 u63 u120 => q112552 (fun tmp => q1355 u20 tmp u56) u54 u56 u63 u120
    have q115830 : ¬f 24 → f 39 → ¬f 54 → f 56 → f 119 → ¬f 120 → False := fun u24 u39 u54 u56 u119 u120 => q3499 u24 u54 (fun tmp => q3402 u39 tmp u56 u119) u56 u120
    have q115832 : ¬f 24 → ¬f 54 → f 56 → ¬f 103 → f 119 → ¬f 120 → False := fun u24 u54 u56 u103 u119 u120 => q17310 (fun tmp => q115830 u24 tmp u54 u56 u119 u120) u103
    have q115834 : ¬f 24 → ¬f 54 → f 56 → f 104 → f 112 → f 119 → ¬f 120 → False := fun u24 u54 u56 u104 u112 u119 u120 => q115832 u24 u54 u56 (fun tmp => q5966 tmp u104 u112) u119 u120
    have q115835 : ¬f 24 → ¬f 54 → f 56 → ¬f 63 → ¬f 95 → f 104 → ¬f 111 → f 112 → ¬f 120 → ¬f 123 → ¬f 128 → False := fun u24 u54 u56 u63 u95 u104 u111 u112 u120 u123 u128 => q7001 u63 u95 u111 (fun tmp => q115834 u24 u54 u56 u104 u112 tmp u120) u123 u128
    have q115836 : ¬f 24 → ¬f 48 → ¬f 54 → f 56 → ¬f 63 → ¬f 80 → ¬f 95 → ¬f 108 → ¬f 111 → f 112 → ¬f 120 → ¬f 123 → ¬f 128 → False := fun u24 u48 u54 u56 u63 u80 u95 u108 u111 u112 u120 u123 u128 => q6347 u48 u80 (fun tmp => q115835 u24 u54 u56 u63 u95 tmp u111 u112 u120 u123 u128) u108 u111 u112 u128
    have q115837 : ¬f 24 → ¬f 48 → ¬f 54 → f 56 → ¬f 63 → ¬f 78 → ¬f 80 → f 96 → ¬f 108 → ¬f 109 → ¬f 111 → f 112 → ¬f 120 → ¬f 123 → ¬f 128 → False := fun u24 u48 u54 u56 u63 u78 u80 u96 u108 u109 u111 u112 u120 u123 u128 => q115836 u24 u48 u54 u56 u63 u80 (fun tmp => q80321 u78 tmp u96 u109) u108 u111 u112 u120 u123 u128
    have q115838 : ¬f 24 → ¬f 48 → ¬f 54 → f 56 → ¬f 63 → ¬f 78 → ¬f 80 → f 96 → f 107 → ¬f 108 → ¬f 109 → f 112 → ¬f 120 → ¬f 123 → ¬f 128 → False := fun u24 u48 u54 u56 u63 u78 u80 u96 u107 u108 u109 u112 u120 u123 u128 => q115837 u24 u48 u54 u56 u63 u78 u80 u96 u108 u109 (fun tmp => q6274 u107 tmp u112) u112 u120 u123 u128
    have q115840 : f 20 → ¬f 24 → ¬f 48 → ¬f 54 → f 56 → ¬f 78 → ¬f 80 → f 96 → f 107 → ¬f 108 → ¬f 109 → f 112 → ¬f 120 → ¬f 123 → ¬f 128 → False := fun u20 u24 u48 u54 u56 u78 u80 u96 u107 u108 u109 u112 u120 u123 u128 => q115838 u24 u48 u54 u56 (fun tmp => q115829 u20 u54 u56 tmp u120) u78 u80 u96 u107 u108 u109 u112 u120 u123 u128
    have q115844 : f 20 → ¬f 24 → ¬f 48 → ¬f 54 → f 56 → ¬f 78 → ¬f 80 → f 96 → f 107 → ¬f 108 → ¬f 109 → f 112 → ¬f 120 → f 122 → ¬f 128 → False := fun u20 u24 u48 u54 u56 u78 u80 u96 u107 u108 u109 u112 u120 u122 u128 => q115840 u20 u24 u48 u54 u56 u78 u80 u96 u107 u108 u109 u112 u120 (fun tmp => q6841 u122 tmp) u128
    have q115846 : f 20 → ¬f 24 → ¬f 42 → ¬f 48 → ¬f 54 → f 56 → ¬f 74 → ¬f 78 → ¬f 80 → f 96 → f 106 → f 107 → ¬f 108 → ¬f 109 → f 112 → ¬f 120 → ¬f 128 → False := fun u20 u24 u42 u48 u54 u56 u74 u78 u80 u96 u106 u107 u108 u109 u112 u120 u128 => q6084 u42 u74 u106 u108 (fun tmp => q115844 u20 u24 u48 u54 u56 u78 u80 u96 u107 u108 u109 u112 u120 tmp u128)
    have q115847 : f 20 → ¬f 24 → ¬f 42 → ¬f 48 → ¬f 54 → f 56 → ¬f 78 → ¬f 80 → ¬f 90 → f 96 → f 106 → f 107 → ¬f 108 → ¬f 109 → f 112 → ¬f 120 → ¬f 128 → False := fun u20 u24 u42 u48 u54 u56 u78 u80 u90 u96 u106 u107 u108 u109 u112 u120 u128 => q115846 u20 u24 u42 u48 u54 u56 (fun tmp => q115764 tmp u78 u90 u106) u78 u80 u96 u106 u107 u108 u109 u112 u120 u128
    have q115850 : f 20 → ¬f 24 → ¬f 42 → ¬f 48 → ¬f 54 → f 56 → ¬f 78 → ¬f 80 → f 96 → f 106 → f 107 → ¬f 108 → ¬f 109 → f 112 → ¬f 120 → ¬f 128 → False := fun u20 u24 u42 u48 u54 u56 u78 u80 u96 u106 u107 u108 u109 u112 u120 u128 => q115847 u20 u24 u42 u48 u54 u56 u78 u80 (fun tmp => q5426 tmp u96) u96 u106 u107 u108 u109 u112 u120 u128
    have q115856 : f 20 → ¬f 24 → ¬f 42 → ¬f 48 → ¬f 54 → f 56 → ¬f 78 → ¬f 80 → f 96 → f 106 → f 107 → ¬f 109 → f 112 → ¬f 120 → ¬f 128 → False := fun u20 u24 u42 u48 u54 u56 u78 u80 u96 u106 u107 u109 u112 u120 u128 => q115850 u20 u24 u42 u48 u54 u56 u78 u80 u96 u106 u107 (fun tmp => q6137 u106 u107 tmp u112) u109 u112 u120 u128
    have q115858 : f 20 → ¬f 42 → ¬f 48 → ¬f 54 → f 56 → ¬f 78 → ¬f 80 → f 96 → f 106 → f 107 → ¬f 109 → f 112 → ¬f 120 → ¬f 128 → False := fun u20 u42 u48 u54 u56 u78 u80 u96 u106 u107 u109 u112 u120 u128 => q115856 u20 (fun tmp => q1355 u20 tmp u56) u42 u48 u54 u56 u78 u80 u96 u106 u107 u109 u112 u120 u128
    have q115860 : ¬f 42 → ¬f 48 → ¬f 54 → f 56 → ¬f 78 → ¬f 80 → ¬f 84 → f 96 → f 106 → f 107 → ¬f 109 → f 112 → ¬f 120 → ¬f 128 → False := fun u42 u48 u54 u56 u78 u80 u84 u96 u106 u107 u109 u112 u120 u128 => q17224 (fun tmp => q115858 tmp u42 u48 u54 u56 u78 u80 u96 u106 u107 u109 u112 u120 u128) u84
    have q115861 : f 27 → ¬f 42 → ¬f 48 → ¬f 54 → f 56 → ¬f 78 → ¬f 80 → f 96 → f 106 → f 107 → ¬f 109 → f 112 → ¬f 120 → ¬f 128 → False := fun u27 u42 u48 u54 u56 u78 u80 u96 u106 u107 u109 u112 u120 u128 => q115860 u42 u48 u54 u56 u78 u80 (fun tmp => q114711 u27 u42 u48 tmp u107) u96 u106 u107 u109 u112 u120 u128
    have q115863 : f 27 → ¬f 42 → ¬f 48 → ¬f 54 → f 56 → ¬f 78 → ¬f 80 → f 96 → f 106 → f 107 → ¬f 109 → f 112 → ¬f 120 → False := fun u27 u42 u48 u54 u56 u78 u80 u96 u106 u107 u109 u112 u120 => q115861 u27 u42 u48 u54 u56 u78 u80 u96 u106 u107 u109 u112 u120 (fun tmp => q7035 u96 u112 tmp)
    have q115865 : f 27 → ¬f 42 → ¬f 48 → ¬f 54 → f 56 → ¬f 78 → ¬f 80 → f 96 → f 106 → f 107 → f 110 → f 112 → ¬f 120 → False := fun u27 u42 u48 u54 u56 u78 u80 u96 u106 u107 u110 u112 u120 => q115863 u27 u42 u48 u54 u56 u78 u80 u96 u106 u107 (fun tmp => q6225 u106 tmp u110 u112) u112 u120
    have q115866 : f 27 → f 38 → ¬f 42 → ¬f 48 → f 56 → f 62 → ¬f 78 → ¬f 80 → f 96 → f 106 → f 107 → f 110 → f 112 → ¬f 120 → False := fun u27 u38 u42 u48 u56 u62 u78 u80 u96 u106 u107 u110 u112 u120 => q115865 u27 u42 u48 (fun tmp => q3337 u38 tmp u56 u62) u56 u78 u80 u96 u106 u107 u110 u112 u120
    have q115867 : f 27 → ¬f 42 → ¬f 48 → f 56 → f 62 → ¬f 78 → ¬f 80 → f 96 → ¬f 102 → f 106 → f 107 → f 110 → f 112 → ¬f 120 → False := fun u27 u42 u48 u56 u62 u78 u80 u96 u102 u106 u107 u110 u112 u120 => q17308 (fun tmp => q115866 u27 tmp u42 u48 u56 u62 u78 u80 u96 u106 u107 u110 u112 u120) u102
    have q115868 : f 27 → ¬f 42 → ¬f 48 → f 56 → f 62 → ¬f 78 → ¬f 80 → f 96 → f 106 → f 107 → f 110 → f 112 → ¬f 120 → False := fun u27 u42 u48 u56 u62 u78 u80 u96 u106 u107 u110 u112 u120 => q115867 u27 u42 u48 u56 u62 u78 u80 u96 (fun tmp => q6240 tmp u106 u110 u112) u106 u107 u110 u112 u120
    have q115871 : f 27 → ¬f 42 → ¬f 48 → f 62 → ¬f 78 → ¬f 80 → f 96 → f 106 → f 107 → f 110 → f 112 → ¬f 120 → False := fun u27 u42 u48 u62 u78 u80 u96 u106 u107 u110 u112 u120 => q17318 (fun tmp => q115868 u27 u42 u48 tmp u62 u78 u80 u96 u106 u107 u110 u112 u120) u120
    have q115872 : f 27 → ¬f 42 → ¬f 48 → f 62 → ¬f 78 → ¬f 80 → f 96 → f 106 → f 107 → f 110 → f 112 → False := fun u27 u42 u48 u62 u78 u80 u96 u106 u107 u110 u112 => q115871 u27 u42 u48 u62 u78 u80 u96 u106 u107 u110 u112 (fun tmp => q115817 u42 u48 u80 u107 tmp)
    have q115873 : f 27 → ¬f 42 → ¬f 48 → ¬f 78 → ¬f 80 → f 96 → f 106 → f 107 → f 110 → f 112 → ¬f 126 → False := fun u27 u42 u48 u78 u80 u96 u106 u107 u110 u112 u126 => q17322 (fun tmp => q115872 u27 u42 u48 tmp u78 u80 u96 u106 u107 u110 u112) u126
    have q115874 : f 27 → ¬f 42 → ¬f 48 → ¬f 78 → ¬f 80 → f 96 → f 106 → f 107 → f 110 → f 112 → False := fun u27 u42 u48 u78 u80 u96 u106 u107 u110 u112 => q115873 u27 u42 u48 u78 u80 u96 u106 u107 u110 u112 (fun tmp => q6241 u106 u110 u112 tmp)
    have q115875 : f 27 → ¬f 42 → ¬f 48 → ¬f 78 → ¬f 80 → f 96 → f 106 → f 107 → f 110 → False := fun u27 u42 u48 u78 u80 u96 u106 u107 u110 => q17316 u48 (fun tmp => q115874 u27 u42 u48 u78 u80 u96 u106 u107 u110 tmp)
    have q115876 : f 27 → ¬f 42 → ¬f 48 → ¬f 78 → ¬f 80 → f 96 → f 107 → f 110 → False := fun u27 u42 u48 u78 u80 u96 u107 u110 => q17312 u42 (fun tmp => q115875 u27 u42 u48 u78 u80 u96 tmp u107 u110)
    have q115950 : ¬f 42 → ¬f 78 → ¬f 90 → f 106 → ¬f 108 → ¬f 110 → False := fun u42 u78 u90 u106 u108 u110 => q6086 u42 (fun tmp => q115764 tmp u78 u90 u106) u106 u108 u110
    have q115951 : ¬f 42 → ¬f 78 → f 106 → ¬f 108 → ¬f 110 → False := fun u42 u78 u106 u108 u110 => q115950 u42 u78 (fun tmp => q59256 u42 tmp u106 u108 u110) u106 u108 u110
    have q115953 : f 27 → ¬f 42 → ¬f 48 → ¬f 78 → ¬f 80 → f 96 → f 106 → f 107 → ¬f 108 → False := fun u27 u42 u48 u78 u80 u96 u106 u107 u108 => q115951 u42 u78 u106 u108 (fun tmp => q115876 u27 u42 u48 u78 u80 u96 u107 tmp)
    have q115959 : f 27 → ¬f 42 → ¬f 48 → ¬f 78 → ¬f 80 → f 96 → f 106 → f 107 → f 112 → False := fun u27 u42 u48 u78 u80 u96 u106 u107 u112 => q115953 u27 u42 u48 u78 u80 u96 u106 u107 (fun tmp => q6137 u106 u107 tmp u112)
    have q115960 : f 27 → ¬f 42 → ¬f 48 → ¬f 78 → ¬f 80 → f 96 → f 107 → f 112 → False := fun u27 u42 u48 u78 u80 u96 u107 u112 => q17312 u42 (fun tmp => q115959 u27 u42 u48 u78 u80 u96 tmp u107 u112)
    have q115969 : f 27 → ¬f 42 → ¬f 48 → ¬f 78 → ¬f 80 → f 96 → f 107 → False := fun u27 u42 u48 u78 u80 u96 u107 => q17316 u48 (fun tmp => q115960 u27 u42 u48 u78 u80 u96 u107 tmp)
    have q115992 : ¬f 48 → f 107 → ¬f 108 → ¬f 110 → f 112 → ¬f 128 → False := fun u48 u107 u108 u110 u112 u128 => q114313 u48 u108 u110 (fun tmp => q6274 u107 tmp u112) u112 u128
    have q115997 : ¬f 48 → f 78 → f 106 → f 107 → ¬f 108 → f 112 → ¬f 128 → False := fun u48 u78 u106 u107 u108 u112 u128 => q115992 u48 u107 u108 (fun tmp => q6242 u78 u106 tmp u112) u112 u128
    have q115999 : f 27 → ¬f 42 → ¬f 48 → ¬f 80 → f 96 → f 106 → f 107 → ¬f 108 → f 112 → ¬f 128 → False := fun u27 u42 u48 u80 u96 u106 u107 u108 u112 u128 => q115969 u27 u42 u48 (fun tmp => q115997 u48 tmp u106 u107 u108 u112 u128) u80 u96 u107
    have q116000 : f 27 → ¬f 42 → ¬f 48 → ¬f 80 → f 96 → f 106 → f 107 → ¬f 108 → f 112 → False := fun u27 u42 u48 u80 u96 u106 u107 u108 u112 => q115999 u27 u42 u48 u80 u96 u106 u107 u108 u112 (fun tmp => q7035 u96 u112 tmp)
    have q116008 : f 27 → ¬f 42 → ¬f 48 → ¬f 80 → f 96 → f 106 → f 107 → f 112 → False := fun u27 u42 u48 u80 u96 u106 u107 u112 => q116000 u27 u42 u48 u80 u96 u106 u107 (fun tmp => q6137 u106 u107 tmp u112) u112
    have q116009 : f 27 → ¬f 42 → ¬f 48 → ¬f 80 → f 96 → f 106 → f 107 → False := fun u27 u42 u48 u80 u96 u106 u107 => q17316 u48 (fun tmp => q116008 u27 u42 u48 u80 u96 u106 u107 tmp)
    have q116010 : f 27 → ¬f 42 → ¬f 48 → ¬f 80 → f 96 → f 107 → False := fun u27 u42 u48 u80 u96 u107 => q17312 u42 (fun tmp => q116009 u27 u42 u48 u80 u96 tmp u107)
    have q116033 : ¬f 16 → ¬f 24 → ¬f 30 → f 32 → f 56 → f 62 → ¬f 96 → False := fun u16 u24 u30 u32 u56 u62 u96 => q1842 u16 u24 u30 u32 (fun tmp => q4068 u32 u56 u62 tmp) u96
    have q116034 : ¬f 16 → ¬f 24 → f 26 → f 32 → f 56 → f 62 → ¬f 96 → False := fun u16 u24 u26 u32 u56 u62 u96 => q116033 u16 u24 (fun tmp => q1705 u26 tmp u32 u62) u32 u56 u62 u96
    have q116035 : ¬f 16 → ¬f 24 → f 26 → f 32 → f 56 → ¬f 96 → ¬f 126 → False := fun u16 u24 u26 u32 u56 u96 u126 => q17322 (fun tmp => q116034 u16 u24 u26 u32 u56 tmp u96) u126
    have q116037 : ¬f 16 → ¬f 24 → f 32 → f 56 → ¬f 90 → ¬f 96 → ¬f 126 → False := fun u16 u24 u32 u56 u90 u96 u126 => q17269 (fun tmp => q116035 u16 u24 tmp u32 u56 u96 u126) u90
    have q116039 : ¬f 16 → ¬f 24 → f 32 → f 56 → ¬f 90 → ¬f 96 → f 106 → f 122 → False := fun u16 u24 u32 u56 u90 u96 u106 u122 => q116037 u16 u24 u32 u56 u90 u96 (fun tmp => q6768 u106 u122 tmp)
    have q116041 : ¬f 16 → ¬f 24 → f 32 → ¬f 42 → f 56 → ¬f 96 → f 106 → ¬f 108 → ¬f 110 → f 122 → False := fun u16 u24 u32 u42 u56 u96 u106 u108 u110 u122 => q116039 u16 u24 u32 u56 (fun tmp => q59256 u42 tmp u106 u108 u110) u96 u106 u122
    have q116042 : ¬f 16 → ¬f 24 → f 32 → ¬f 42 → f 56 → ¬f 96 → f 106 → ¬f 108 → ¬f 110 → False := fun u16 u24 u32 u42 u56 u96 u106 u108 u110 => q6087 u42 u106 u108 u110 (fun tmp => q116041 u16 u24 u32 u42 u56 u96 u106 u108 u110 tmp)
    have q116049 : ¬f 16 → ¬f 24 → f 32 → ¬f 42 → f 56 → ¬f 96 → ¬f 108 → ¬f 110 → False := fun u16 u24 u32 u42 u56 u96 u108 u110 => q17312 u42 (fun tmp => q116042 u16 u24 u32 u42 u56 u96 tmp u108 u110)
    have q116050 : ¬f 16 → f 20 → f 32 → ¬f 42 → f 56 → ¬f 96 → ¬f 108 → ¬f 110 → False := fun u16 u20 u32 u42 u56 u96 u108 u110 => q116049 u16 (fun tmp => q1355 u20 tmp u56) u32 u42 u56 u96 u108 u110
    have q116051 : ¬f 16 → f 20 → f 32 → ¬f 42 → ¬f 96 → ¬f 108 → ¬f 110 → ¬f 120 → False := fun u16 u20 u32 u42 u96 u108 u110 u120 => q17318 (fun tmp => q116050 u16 u20 u32 u42 tmp u96 u108 u110) u120
    have q116052 : ¬f 16 → f 32 → ¬f 42 → ¬f 84 → ¬f 96 → ¬f 108 → ¬f 110 → ¬f 120 → False := fun u16 u32 u42 u84 u96 u108 u110 u120 => q17224 (fun tmp => q116051 u16 tmp u32 u42 u96 u108 u110 u120) u84
    have q116053 : f 32 → ¬f 42 → ¬f 84 → ¬f 96 → ¬f 108 → ¬f 110 → ¬f 120 → False := fun u32 u42 u84 u96 u108 u110 u120 => q116052 (fun tmp => q878 tmp u32) u32 u42 u84 u96 u108 u110 u120
    have q116054 : ¬f 42 → ¬f 84 → ¬f 96 → ¬f 108 → ¬f 110 → ¬f 120 → False := fun u42 u84 u96 u108 u110 u120 => q17294 (fun tmp => q116053 tmp u42 u84 u96 u108 u110 u120) u96
    have q116077 : ¬f 24 → f 38 → f 56 → f 62 → ¬f 64 → ¬f 120 → False := fun u24 u38 u56 u62 u64 u120 => q3496 u24 (fun tmp => q3337 u38 tmp u56 u62) u56 u64 u120
    have q116078 : ¬f 24 → f 32 → f 38 → f 56 → f 62 → ¬f 120 → False := fun u24 u32 u38 u56 u62 u120 => q116077 u24 u38 u56 u62 (fun tmp => q4068 u32 u56 u62 tmp) u120
    have q116079 : ¬f 24 → f 32 → f 56 → f 62 → ¬f 102 → ¬f 120 → False := fun u24 u32 u56 u62 u102 u120 => q17308 (fun tmp => q116078 u24 u32 tmp u56 u62 u120) u102
    have q116080 : ¬f 24 → f 32 → f 56 → ¬f 102 → ¬f 120 → ¬f 126 → False := fun u24 u32 u56 u102 u120 u126 => q17322 (fun tmp => q116079 u24 u32 u56 tmp u102 u120) u126
    have q116081 : ¬f 24 → f 32 → f 56 → f 106 → f 110 → f 112 → ¬f 120 → ¬f 126 → False := fun u24 u32 u56 u106 u110 u112 u120 u126 => q116080 u24 u32 u56 (fun tmp => q6240 tmp u106 u110 u112) u120 u126
    have q116082 : ¬f 24 → f 32 → f 56 → f 106 → f 110 → f 112 → ¬f 120 → False := fun u24 u32 u56 u106 u110 u112 u120 => q116081 u24 u32 u56 u106 u110 u112 u120 (fun tmp => q6241 u106 u110 u112 tmp)
    have q116083 : ¬f 24 → f 32 → ¬f 42 → f 56 → ¬f 84 → ¬f 96 → f 106 → ¬f 108 → f 112 → ¬f 120 → False := fun u24 u32 u42 u56 u84 u96 u106 u108 u112 u120 => q116054 u42 u84 u96 u108 (fun tmp => q116082 u24 u32 u56 u106 tmp u112 u120) u120
    have q116085 : ¬f 24 → ¬f 42 → f 56 → ¬f 84 → ¬f 96 → f 106 → ¬f 108 → f 112 → ¬f 120 → False := fun u24 u42 u56 u84 u96 u106 u108 u112 u120 => q17294 (fun tmp => q116083 u24 tmp u42 u56 u84 u96 u106 u108 u112 u120) u96
    have q116086 : ¬f 24 → f 27 → ¬f 42 → ¬f 48 → f 56 → ¬f 80 → ¬f 84 → f 106 → f 107 → ¬f 108 → f 112 → ¬f 120 → False := fun u24 u27 u42 u48 u56 u80 u84 u106 u107 u108 u112 u120 => q116085 u24 u42 u56 u84 (fun tmp => q116010 u27 u42 u48 u80 tmp u107) u106 u108 u112 u120
    have q116093 : ¬f 24 → f 27 → ¬f 42 → ¬f 48 → f 56 → ¬f 80 → ¬f 84 → f 106 → f 107 → f 112 → ¬f 120 → False := fun u24 u27 u42 u48 u56 u80 u84 u106 u107 u112 u120 => q116086 u24 u27 u42 u48 u56 u80 u84 u106 u107 (fun tmp => q6137 u106 u107 tmp u112) u112 u120
    have q116094 : ¬f 24 → f 27 → ¬f 42 → ¬f 48 → f 56 → ¬f 80 → ¬f 84 → f 106 → f 107 → ¬f 120 → False := fun u24 u27 u42 u48 u56 u80 u84 u106 u107 u120 => q17316 u48 (fun tmp => q116093 u24 u27 u42 u48 u56 u80 u84 u106 u107 tmp u120)
    have q116095 : ¬f 24 → f 27 → ¬f 42 → ¬f 48 → f 56 → ¬f 80 → ¬f 84 → f 107 → ¬f 120 → False := fun u24 u27 u42 u48 u56 u80 u84 u107 u120 => q17312 u42 (fun tmp => q116094 u24 u27 u42 u48 u56 u80 u84 tmp u107 u120)
    have q116097 : f 20 → f 27 → ¬f 42 → ¬f 48 → f 56 → ¬f 80 → ¬f 84 → f 107 → ¬f 120 → False := fun u20 u27 u42 u48 u56 u80 u84 u107 u120 => q116095 (fun tmp => q1355 u20 tmp u56) u27 u42 u48 u56 u80 u84 u107 u120
    have q116099 : f 20 → f 27 → ¬f 42 → ¬f 48 → ¬f 80 → ¬f 84 → f 107 → ¬f 120 → False := fun u20 u27 u42 u48 u80 u84 u107 u120 => q17318 (fun tmp => q116097 u20 u27 u42 u48 tmp u80 u84 u107 u120) u120
    have q116100 : f 20 → f 27 → ¬f 42 → ¬f 48 → ¬f 80 → ¬f 84 → f 107 → False := fun u20 u27 u42 u48 u80 u84 u107 => q116099 u20 u27 u42 u48 u80 u84 u107 (fun tmp => q115817 u42 u48 u80 u107 tmp)
    have q116101 : f 27 → ¬f 42 → ¬f 48 → ¬f 80 → ¬f 84 → f 107 → False := fun u27 u42 u48 u80 u84 u107 => q17224 (fun tmp => q116100 tmp u27 u42 u48 u80 u84 u107) u84
    have q116102 : f 27 → ¬f 42 → ¬f 48 → ¬f 80 → f 107 → False := fun u27 u42 u48 u80 u107 => q116101 u27 u42 u48 u80 (fun tmp => q114711 u27 u42 u48 tmp u107) u107
    have q116132 : f 54 → f 56 → f 62 → ¬f 102 → False := fun u54 u56 u62 u102 => q17308 (fun tmp => q3337 tmp u54 u56 u62) u102
    have q116133 : f 54 → f 56 → ¬f 102 → ¬f 126 → False := fun u54 u56 u102 u126 => q17322 (fun tmp => q116132 u54 u56 tmp u102) u126
    have q116134 : f 54 → f 56 → f 106 → f 110 → f 112 → ¬f 126 → False := fun u54 u56 u106 u110 u112 u126 => q116133 u54 u56 (fun tmp => q6240 tmp u106 u110 u112) u126
    have q116135 : f 54 → f 56 → f 106 → f 110 → f 112 → False := fun u54 u56 u106 u110 u112 => q116134 u54 u56 u106 u110 u112 (fun tmp => q6241 u106 u110 u112 tmp)
    have q116228 : ¬f 42 → ¬f 78 → ¬f 90 → f 106 → ¬f 108 → ¬f 110 → False := fun u42 u78 u90 u106 u108 u110 => q6086 u42 (fun tmp => q115764 tmp u78 u90 u106) u106 u108 u110
    have q116229 : ¬f 42 → ¬f 78 → f 106 → ¬f 108 → ¬f 110 → False := fun u42 u78 u106 u108 u110 => q116228 u42 u78 (fun tmp => q59256 u42 tmp u106 u108 u110) u106 u108 u110
    have q116232 : ¬f 42 → ¬f 78 → ¬f 108 → ¬f 110 → False := fun u42 u78 u108 u110 => q17312 u42 (fun tmp => q116229 u42 u78 tmp u108 u110)
    have q116269 : ¬f 16 → f 27 → False := fun u16 u27 => q669 (fun tmp => q588 tmp u27) u16
    have q116287 : f 27 → f 80 → False := fun u27 u80 => q116269 (fun tmp => q452 tmp u80) u27
    have q116313 : f 27 → ¬f 42 → ¬f 48 → f 107 → False := fun u27 u42 u48 u107 => q116102 u27 u42 u48 (fun tmp => q116287 u27 tmp) u107
    have q116428 : ¬f 16 → ¬f 24 → f 26 → f 32 → f 62 → ¬f 64 → ¬f 96 → False := fun u16 u24 u26 u32 u62 u64 u96 => q1842 u16 u24 (fun tmp => q1705 u26 tmp u32 u62) u32 u64 u96
    have q116429 : ¬f 16 → ¬f 24 → f 32 → f 62 → ¬f 64 → ¬f 90 → ¬f 96 → False := fun u16 u24 u32 u62 u64 u90 u96 => q17269 (fun tmp => q116428 u16 u24 tmp u32 u62 u64 u96) u90
    have q116431 : ¬f 16 → ¬f 24 → f 32 → f 62 → ¬f 64 → ¬f 96 → f 106 → f 122 → False := fun u16 u24 u32 u62 u64 u96 u106 u122 => q116429 u16 u24 u32 u62 u64 (fun tmp => q6774 tmp u106 u122) u96
    have q116432 : ¬f 16 → ¬f 24 → f 62 → ¬f 64 → ¬f 96 → f 106 → f 122 → False := fun u16 u24 u62 u64 u96 u106 u122 => q17294 (fun tmp => q116431 u16 u24 tmp u62 u64 u96 u106 u122) u96
    have q116433 : ¬f 16 → ¬f 24 → ¬f 64 → ¬f 96 → f 106 → f 122 → ¬f 126 → False := fun u16 u24 u64 u96 u106 u122 u126 => q17322 (fun tmp => q116432 u16 u24 tmp u64 u96 u106 u122) u126
    have q117181 : ¬f 38 → ¬f 70 → f 102 → ¬f 110 → f 112 → False := fun u38 u70 u102 u110 u112 => q5905 u38 u70 u102 (fun tmp => q5976 u102 tmp u112) u110
    have q117182 : ¬f 38 → ¬f 70 → ¬f 110 → f 112 → False := fun u38 u70 u110 u112 => q17308 u38 (fun tmp => q117181 u38 u70 tmp u110 u112)
    have q117215 : ¬f 10 → f 48 → False := fun u10 u48 => q668 u10 (fun tmp => q879 tmp u48)
    have q117369 : f 74 → ¬f 90 → f 106 → f 110 → False := fun u74 u90 u106 u110 => q115764 u74 (fun tmp => q4771 u74 tmp u110) u90 u106
    have q118207 : f 54 → f 62 → ¬f 102 → f 118 → False := fun u54 u62 u102 u118 => q17308 (fun tmp => q3350 tmp u54 u62 u118) u102
    have q118208 : f 54 → f 62 → f 118 → f 120 → False := fun u54 u62 u118 u120 => q118207 u54 u62 (fun tmp => q6602 u54 tmp u118 u120) u118
    have q118897 : f 27 → ¬f 42 → f 107 → False := fun u27 u42 u107 => q116313 u27 u42 (fun tmp => q112621 u27 tmp) u107
    have q120607 : ¬f 39 → f 103 → ¬f 111 → ¬f 119 → f 120 → False := fun u39 u103 u111 u119 u120 => q5951 u39 u103 (fun tmp => q5968 u103 tmp u120) u111 u119
    have q120608 : ¬f 39 → f 103 → ¬f 111 → f 120 → False := fun u39 u103 u111 u120 => q120607 u39 u103 u111 (fun tmp => q6631 u103 tmp u120) u120
    have q120609 : ¬f 39 → ¬f 111 → f 120 → False := fun u39 u111 u120 => q17310 u39 (fun tmp => q120608 u39 tmp u111 u120)
    have q124742 : f 20 → f 27 → ¬f 32 → ¬f 80 → ¬f 84 → ¬f 88 → f 93 → ¬f 128 → False := fun u20 u27 u32 u80 u84 u88 u93 u128 => q115359 (fun tmp => q115365 u20 tmp u32 u80 u88 u93 u128) u27 u32 u80 u84 u88 u93 u128
    have q124743 : f 27 → ¬f 32 → ¬f 80 → ¬f 84 → ¬f 88 → f 93 → ¬f 128 → False := fun u27 u32 u80 u84 u88 u93 u128 => q17224 (fun tmp => q124742 tmp u27 u32 u80 u84 u88 u93 u128) u84
    have q124891 : ¬f 11 → f 80 → False := fun u11 u80 => q669 u11 (fun tmp => q452 tmp u80)
    have q125936 : ¬f 10 → f 27 → False := fun u10 u27 => q670 u10 (fun tmp => q588 tmp u27)
    have q125940 : f 27 → f 74 → f 106 → False := fun u27 u74 u106 => q125936 (fun tmp => q115035 tmp u74 u106) u27
    have q125994 : f 27 → ¬f 42 → f 106 → ¬f 108 → ¬f 110 → False := fun u27 u42 u106 u108 u110 => q6086 u42 (fun tmp => q125940 u27 tmp u106) u106 u108 u110
    have q126005 : f 27 → ¬f 42 → f 106 → ¬f 110 → f 112 → False := fun u27 u42 u106 u110 u112 => q125994 u27 u42 u106 (fun tmp => q6153 u106 tmp u112) u110
    have q126007 : f 27 → ¬f 42 → ¬f 110 → f 112 → False := fun u27 u42 u110 u112 => q17312 u42 (fun tmp => q126005 u27 u42 tmp u110 u112)
    have q126008 : f 27 → ¬f 42 → ¬f 48 → ¬f 110 → False := fun u27 u42 u48 u110 => q17316 u48 (fun tmp => q126007 u27 u42 u110 tmp)
    have q126022 : ¬f 11 → ¬f 16 → f 74 → f 106 → False := fun u11 u16 u74 u106 => q674 (fun tmp => q115035 tmp u74 u106) u11 u16
    have q126023 : ¬f 11 → ¬f 16 → ¬f 42 → f 106 → ¬f 108 → ¬f 122 → False := fun u11 u16 u42 u106 u108 u122 => q6084 u42 (fun tmp => q126022 u11 u16 tmp u106) u106 u108 u122
    have q126024 : ¬f 11 → ¬f 16 → ¬f 24 → ¬f 42 → ¬f 64 → ¬f 96 → f 106 → ¬f 108 → ¬f 126 → False := fun u11 u16 u24 u42 u64 u96 u106 u108 u126 => q126023 u11 u16 u42 u106 u108 (fun tmp => q116433 u16 u24 u64 u96 u106 tmp u126)
    have q126025 : ¬f 11 → ¬f 16 → ¬f 24 → f 32 → ¬f 42 → f 56 → f 62 → ¬f 96 → f 106 → ¬f 108 → ¬f 126 → False := fun u11 u16 u24 u32 u42 u56 u62 u96 u106 u108 u126 => q126024 u11 u16 u24 u42 (fun tmp => q4068 u32 u56 u62 tmp) u96 u106 u108 u126
    have q126026 : ¬f 11 → ¬f 16 → f 32 → ¬f 42 → f 56 → f 62 → ¬f 96 → f 106 → ¬f 108 → ¬f 126 → False := fun u11 u16 u32 u42 u56 u62 u96 u106 u108 u126 => q126025 u11 u16 (fun tmp => q1358 tmp u32 u56) u32 u42 u56 u62 u96 u106 u108 u126
    have q126027 : ¬f 11 → f 32 → ¬f 42 → f 56 → f 62 → ¬f 96 → f 106 → ¬f 108 → ¬f 126 → False := fun u11 u32 u42 u56 u62 u96 u106 u108 u126 => q126026 u11 (fun tmp => q878 tmp u32) u32 u42 u56 u62 u96 u106 u108 u126
    have q126028 : ¬f 11 → ¬f 42 → f 56 → f 62 → ¬f 96 → f 106 → ¬f 108 → ¬f 126 → False := fun u11 u42 u56 u62 u96 u106 u108 u126 => q17294 (fun tmp => q126027 u11 tmp u42 u56 u62 u96 u106 u108 u126) u96
    have q126032 : ¬f 11 → ¬f 42 → f 56 → f 62 → ¬f 96 → ¬f 108 → ¬f 126 → False := fun u11 u42 u56 u62 u96 u108 u126 => q17312 u42 (fun tmp => q126028 u11 u42 u56 u62 u96 tmp u108 u126)
    have q126033 : ¬f 11 → ¬f 42 → f 56 → ¬f 96 → ¬f 108 → ¬f 126 → False := fun u11 u42 u56 u96 u108 u126 => q17322 (fun tmp => q126032 u11 u42 u56 tmp u96 u108 u126) u126
    have q126038 : ¬f 11 → ¬f 42 → ¬f 96 → ¬f 108 → ¬f 120 → ¬f 126 → False := fun u11 u42 u96 u108 u120 u126 => q17318 (fun tmp => q126033 u11 u42 tmp u96 u108 u126) u120
    have q126086 : ¬f 24 → f 32 → ¬f 54 → f 56 → f 62 → ¬f 120 → False := fun u24 u32 u54 u56 u62 u120 => q3496 u24 u54 u56 (fun tmp => q4068 u32 u56 u62 tmp) u120
    have q126087 : f 32 → ¬f 54 → f 56 → f 62 → ¬f 120 → False := fun u32 u54 u56 u62 u120 => q126086 (fun tmp => q1358 tmp u32 u56) u32 u54 u56 u62 u120
    have q126093 : f 32 → ¬f 54 → f 62 → ¬f 120 → False := fun u32 u54 u62 u120 => q17318 (fun tmp => q126087 u32 u54 tmp u62 u120) u120
    have q126104 : f 16 → ¬f 71 → ¬f 75 → f 79 → ¬f 80 → ¬f 95 → ¬f 111 → False := fun u16 u71 u75 u79 u80 u95 u111 => q4845 (fun tmp => q858 tmp u16) u71 u75 u79 u80 u95 u111
    have q126105 : f 16 → ¬f 71 → ¬f 75 → ¬f 78 → ¬f 80 → ¬f 93 → ¬f 95 → ¬f 109 → ¬f 111 → False := fun u16 u71 u75 u78 u80 u93 u95 u109 u111 => q4757 u78 (fun tmp => q126104 u16 u71 u75 tmp u80 u95 u111) u93 u109
    have q126106 : ¬f 11 → ¬f 71 → ¬f 75 → ¬f 78 → ¬f 80 → ¬f 93 → ¬f 95 → ¬f 109 → ¬f 111 → False := fun u11 u71 u75 u78 u80 u93 u95 u109 u111 => q669 u11 (fun tmp => q126105 tmp u71 u75 u78 u80 u93 u95 u109 u111)
    have q126107 : ¬f 11 → ¬f 71 → ¬f 78 → ¬f 80 → ¬f 91 → ¬f 93 → ¬f 95 → ¬f 107 → ¬f 109 → ¬f 111 → False := fun u11 u71 u78 u80 u91 u93 u95 u107 u109 u111 => q126106 u11 u71 (fun tmp => q4660 u11 tmp u91 u107) u78 u80 u93 u95 u109 u111
    have q126108 : ¬f 11 → f 27 → ¬f 32 → ¬f 71 → ¬f 78 → ¬f 80 → ¬f 84 → ¬f 88 → ¬f 91 → ¬f 95 → ¬f 107 → ¬f 109 → ¬f 111 → ¬f 128 → False := fun u11 u27 u32 u71 u78 u80 u84 u88 u91 u95 u107 u109 u111 u128 => q126107 u11 u71 u78 u80 u91 (fun tmp => q124743 u27 u32 u80 u84 u88 tmp u128) u95 u107 u109 u111
    have q126109 : ¬f 11 → f 27 → ¬f 32 → ¬f 71 → ¬f 78 → ¬f 80 → ¬f 84 → ¬f 88 → ¬f 95 → f 96 → ¬f 107 → ¬f 109 → ¬f 111 → ¬f 128 → False := fun u11 u27 u32 u71 u78 u80 u84 u88 u95 u96 u107 u109 u111 u128 => q126108 u11 u27 u32 u71 u78 u80 u84 u88 (fun tmp => q5416 tmp u96) u95 u107 u109 u111 u128
    have q126111 : ¬f 11 → f 27 → ¬f 32 → ¬f 71 → ¬f 78 → ¬f 80 → ¬f 88 → ¬f 95 → f 96 → ¬f 107 → ¬f 109 → ¬f 111 → ¬f 128 → False := fun u11 u27 u32 u71 u78 u80 u88 u95 u96 u107 u109 u111 u128 => q126109 u11 u27 u32 u71 u78 u80 (fun tmp => q5435 tmp u96) u88 u95 u96 u107 u109 u111 u128
    have q126113 : ¬f 11 → f 27 → ¬f 32 → ¬f 71 → ¬f 78 → ¬f 80 → ¬f 88 → f 96 → ¬f 107 → ¬f 109 → ¬f 111 → ¬f 128 → False := fun u11 u27 u32 u71 u78 u80 u88 u96 u107 u109 u111 u128 => q126111 u11 u27 u32 u71 u78 u80 u88 (fun tmp => q80321 u78 tmp u96 u109) u96 u107 u109 u111 u128
    have q126123 : f 27 → ¬f 32 → ¬f 71 → ¬f 78 → ¬f 80 → ¬f 88 → f 96 → ¬f 107 → ¬f 109 → ¬f 111 → ¬f 128 → False := fun u27 u32 u71 u78 u80 u88 u96 u107 u109 u111 u128 => q126113 (fun tmp => q588 tmp u27) u27 u32 u71 u78 u80 u88 u96 u107 u109 u111 u128
    have q126141 : f 27 → ¬f 54 → f 62 → ¬f 71 → ¬f 78 → ¬f 80 → ¬f 88 → f 96 → ¬f 107 → ¬f 109 → ¬f 111 → ¬f 120 → ¬f 128 → False := fun u27 u54 u62 u71 u78 u80 u88 u96 u107 u109 u111 u120 u128 => q126123 u27 (fun tmp => q126093 tmp u54 u62 u120) u71 u78 u80 u88 u96 u107 u109 u111 u128
    have q126142 : ¬f 11 → f 27 → ¬f 42 → ¬f 54 → f 62 → ¬f 71 → ¬f 78 → ¬f 80 → ¬f 88 → ¬f 107 → ¬f 108 → ¬f 109 → ¬f 111 → ¬f 120 → ¬f 126 → ¬f 128 → False := fun u11 u27 u42 u54 u62 u71 u78 u80 u88 u107 u108 u109 u111 u120 u126 u128 => q126038 u11 u42 (fun tmp => q126141 u27 u54 u62 u71 u78 u80 u88 tmp u107 u109 u111 u120 u128) u108 u120 u126
    have q126144 : ¬f 11 → f 27 → ¬f 42 → f 56 → f 62 → ¬f 71 → ¬f 78 → ¬f 80 → ¬f 88 → f 106 → ¬f 107 → ¬f 108 → ¬f 109 → f 110 → ¬f 111 → f 112 → ¬f 120 → ¬f 126 → ¬f 128 → False := fun u11 u27 u42 u56 u62 u71 u78 u80 u88 u106 u107 u108 u109 u110 u111 u112 u120 u126 u128 => q126142 u11 u27 u42 (fun tmp => q116135 tmp u56 u106 u110 u112) u62 u71 u78 u80 u88 u107 u108 u109 u111 u120 u126 u128
    have q126146 : ¬f 11 → f 27 → ¬f 42 → f 62 → ¬f 71 → ¬f 78 → ¬f 80 → ¬f 88 → f 106 → ¬f 107 → ¬f 108 → ¬f 109 → f 110 → ¬f 111 → f 112 → ¬f 120 → ¬f 126 → ¬f 128 → False := fun u11 u27 u42 u62 u71 u78 u80 u88 u106 u107 u108 u109 u110 u111 u112 u120 u126 u128 => q17318 (fun tmp => q126144 u11 u27 u42 tmp u62 u71 u78 u80 u88 u106 u107 u108 u109 u110 u111 u112 u120 u126 u128) u120
    have q126147 : ¬f 11 → f 27 → ¬f 42 → f 62 → ¬f 71 → ¬f 78 → ¬f 80 → ¬f 88 → f 104 → f 106 → ¬f 107 → ¬f 108 → ¬f 109 → f 110 → ¬f 111 → f 112 → ¬f 120 → ¬f 126 → False := fun u11 u27 u42 u62 u71 u78 u80 u88 u104 u106 u107 u108 u109 u110 u111 u112 u120 u126 => q126146 u11 u27 u42 u62 u71 u78 u80 u88 u106 u107 u108 u109 u110 u111 u112 u120 u126 (fun tmp => q6330 u104 u110 u112 tmp)
    have q126149 : ¬f 11 → f 27 → ¬f 42 → f 62 → ¬f 71 → ¬f 78 → ¬f 80 → ¬f 88 → f 104 → f 106 → ¬f 107 → ¬f 108 → ¬f 109 → f 110 → f 112 → ¬f 120 → ¬f 126 → False := fun u11 u27 u42 u62 u71 u78 u80 u88 u104 u106 u107 u108 u109 u110 u112 u120 u126 => q126147 u11 u27 u42 u62 u71 u78 u80 u88 u104 u106 u107 u108 u109 u110 (fun tmp => q6312 u104 u110 tmp u112) u112 u120 u126
    have q126150 : ¬f 11 → f 27 → ¬f 42 → f 62 → ¬f 71 → ¬f 78 → ¬f 80 → ¬f 88 → f 104 → f 106 → ¬f 107 → ¬f 108 → ¬f 109 → f 110 → f 112 → ¬f 126 → False := fun u11 u27 u42 u62 u71 u78 u80 u88 u104 u106 u107 u108 u109 u110 u112 u126 => q126149 u11 u27 u42 u62 u71 u78 u80 u88 u104 u106 u107 u108 u109 u110 u112 (fun tmp => q5987 u104 u112 tmp) u126
    have q126152 : ¬f 11 → f 27 → ¬f 42 → f 62 → ¬f 71 → ¬f 78 → ¬f 80 → f 104 → f 106 → ¬f 107 → ¬f 108 → ¬f 109 → f 110 → f 112 → ¬f 126 → False := fun u11 u27 u42 u62 u71 u78 u80 u104 u106 u107 u108 u109 u110 u112 u126 => q126150 u11 u27 u42 u62 u71 u78 u80 (fun tmp => q4512 tmp u104) u104 u106 u107 u108 u109 u110 u112 u126
    have q126155 : ¬f 11 → f 27 → ¬f 42 → f 62 → ¬f 78 → ¬f 80 → f 104 → f 106 → ¬f 107 → ¬f 108 → ¬f 109 → f 110 → f 112 → ¬f 126 → False := fun u11 u27 u42 u62 u78 u80 u104 u106 u107 u108 u109 u110 u112 u126 => q126152 u11 u27 u42 u62 (fun tmp => q4492 tmp u104) u78 u80 u104 u106 u107 u108 u109 u110 u112 u126
    have q126156 : ¬f 11 → f 27 → ¬f 42 → f 62 → ¬f 78 → f 104 → f 106 → ¬f 107 → ¬f 108 → ¬f 109 → f 110 → f 112 → ¬f 126 → False := fun u11 u27 u42 u62 u78 u104 u106 u107 u108 u109 u110 u112 u126 => q126155 u11 u27 u42 u62 u78 (fun tmp => q4511 tmp u104) u104 u106 u107 u108 u109 u110 u112 u126
    have q126159 : f 27 → ¬f 42 → f 62 → ¬f 78 → f 104 → f 106 → ¬f 107 → ¬f 108 → ¬f 109 → f 110 → f 112 → ¬f 126 → False := fun u27 u42 u62 u78 u104 u106 u107 u108 u109 u110 u112 u126 => q126156 (fun tmp => q588 tmp u27) u27 u42 u62 u78 u104 u106 u107 u108 u109 u110 u112 u126
    have q126163 : f 27 → ¬f 42 → f 62 → ¬f 78 → f 104 → f 106 → ¬f 108 → ¬f 109 → f 110 → f 112 → ¬f 126 → False := fun u27 u42 u62 u78 u104 u106 u108 u109 u110 u112 u126 => q126159 u27 u42 u62 u78 u104 u106 (fun tmp => q118897 u27 u42 tmp) u108 u109 u110 u112 u126
    have q126164 : f 27 → ¬f 42 → f 62 → ¬f 78 → f 104 → f 106 → ¬f 109 → f 110 → f 112 → ¬f 126 → False := fun u27 u42 u62 u78 u104 u106 u109 u110 u112 u126 => q126163 u27 u42 u62 u78 u104 u106 (fun tmp => q6153 u106 tmp u112) u109 u110 u112 u126
    have q126167 : f 27 → ¬f 42 → f 62 → ¬f 78 → f 104 → f 106 → f 110 → f 112 → ¬f 126 → False := fun u27 u42 u62 u78 u104 u106 u110 u112 u126 => q126164 u27 u42 u62 u78 u104 u106 (fun tmp => q6225 u106 tmp u110 u112) u110 u112 u126
    have q126168 : f 27 → ¬f 42 → f 62 → f 104 → f 106 → f 110 → f 112 → ¬f 126 → False := fun u27 u42 u62 u104 u106 u110 u112 u126 => q126167 u27 u42 u62 (fun tmp => q6242 tmp u106 u110 u112) u104 u106 u110 u112 u126
    have q126169 : f 27 → ¬f 42 → f 104 → f 106 → f 110 → f 112 → ¬f 126 → False := fun u27 u42 u104 u106 u110 u112 u126 => q17322 (fun tmp => q126168 u27 u42 tmp u104 u106 u110 u112 u126) u126
    have q126170 : f 27 → ¬f 42 → f 104 → f 106 → f 110 → f 112 → False := fun u27 u42 u104 u106 u110 u112 => q126169 u27 u42 u104 u106 u110 u112 (fun tmp => q6241 u106 u110 u112 tmp)
    have q126174 : f 27 → ¬f 42 → ¬f 48 → f 104 → f 106 → f 112 → False := fun u27 u42 u48 u104 u106 u112 => q126008 u27 u42 u48 (fun tmp => q126170 u27 u42 u104 u106 tmp u112)
    have q126175 : f 27 → ¬f 42 → ¬f 48 → f 104 → f 106 → False := fun u27 u42 u48 u104 u106 => q17316 u48 (fun tmp => q126174 u27 u42 u48 u104 u106 tmp)
    have q126176 : f 27 → ¬f 42 → ¬f 48 → f 104 → False := fun u27 u42 u48 u104 => q17312 u42 (fun tmp => q126175 u27 u42 u48 u104 tmp)
    have q126443 : f 20 → f 23 → ¬f 24 → f 27 → ¬f 84 → False := fun u20 u23 u24 u27 u84 => q1127 (fun tmp => q1035 tmp u20 u23 u27) u20 u24 u84
    have q126445 : f 20 → ¬f 24 → f 27 → ¬f 84 → ¬f 87 → False := fun u20 u24 u27 u84 u87 => q17255 (fun tmp => q126443 u20 tmp u24 u27 u84) u87
    have q126447 : f 20 → ¬f 24 → f 27 → ¬f 84 → f 88 → f 96 → False := fun u20 u24 u27 u84 u88 u96 => q126445 u20 u24 u27 u84 (fun tmp => q5237 tmp u88 u96)
    have q126449 : f 20 → f 27 → ¬f 84 → f 88 → f 96 → False := fun u20 u27 u84 u88 u96 => q126447 u20 (fun tmp => q454 tmp u88) u27 u84 u88 u96
    have q126452 : f 27 → ¬f 84 → f 88 → f 96 → False := fun u27 u84 u88 u96 => q17224 (fun tmp => q126449 tmp u27 u84 u88 u96) u84
    have q126485 : ¬f 78 → ¬f 93 → ¬f 109 → f 111 → f 112 → False := fun u78 u93 u109 u111 u112 => q4757 u78 (fun tmp => q6280 tmp u111 u112) u93 u109
    have q126486 : f 27 → ¬f 32 → ¬f 78 → ¬f 80 → ¬f 84 → ¬f 88 → ¬f 109 → f 111 → f 112 → ¬f 128 → False := fun u27 u32 u78 u80 u84 u88 u109 u111 u112 u128 => q126485 u78 (fun tmp => q124743 u27 u32 u80 u84 u88 tmp u128) u109 u111 u112
    have q126494 : f 27 → ¬f 32 → ¬f 78 → ¬f 80 → ¬f 84 → f 96 → ¬f 109 → f 111 → f 112 → ¬f 128 → False := fun u27 u32 u78 u80 u84 u96 u109 u111 u112 u128 => q126486 u27 u32 u78 u80 u84 (fun tmp => q126452 u27 u84 tmp u96) u109 u111 u112 u128
    have q126503 : f 27 → ¬f 32 → ¬f 78 → ¬f 80 → ¬f 84 → f 96 → f 106 → f 110 → f 111 → f 112 → ¬f 128 → False := fun u27 u32 u78 u80 u84 u96 u106 u110 u111 u112 u128 => q126494 u27 u32 u78 u80 u84 u96 (fun tmp => q6225 u106 tmp u110 u112) u111 u112 u128
    have q126504 : f 27 → ¬f 32 → ¬f 80 → ¬f 84 → f 96 → f 106 → f 110 → f 111 → f 112 → ¬f 128 → False := fun u27 u32 u80 u84 u96 u106 u110 u111 u112 u128 => q126503 u27 u32 (fun tmp => q6242 tmp u106 u110 u112) u80 u84 u96 u106 u110 u111 u112 u128
    have q126512 : f 27 → ¬f 32 → ¬f 84 → f 96 → f 106 → f 110 → f 111 → f 112 → ¬f 128 → False := fun u27 u32 u84 u96 u106 u110 u111 u112 u128 => q126504 u27 u32 (fun tmp => q4885 tmp u96 u112) u84 u96 u106 u110 u111 u112 u128
    have q126513 : f 27 → ¬f 32 → ¬f 84 → f 96 → f 106 → f 110 → f 111 → f 112 → False := fun u27 u32 u84 u96 u106 u110 u111 u112 => q126512 u27 u32 u84 u96 u106 u110 u111 u112 (fun tmp => q7035 u96 u112 tmp)
    have q126516 : f 27 → ¬f 32 → f 96 → f 106 → f 110 → f 111 → f 112 → False := fun u27 u32 u96 u106 u110 u111 u112 => q126513 u27 u32 (fun tmp => q5435 tmp u96) u96 u106 u110 u111 u112
    have q126523 : f 27 → ¬f 32 → ¬f 42 → ¬f 48 → f 96 → f 106 → f 111 → f 112 → False := fun u27 u32 u42 u48 u96 u106 u111 u112 => q126008 u27 u42 u48 (fun tmp => q126516 u27 u32 u96 u106 tmp u111 u112)
    have q126524 : f 27 → ¬f 32 → ¬f 42 → ¬f 48 → ¬f 80 → f 96 → ¬f 104 → f 106 → ¬f 108 → f 112 → ¬f 128 → False := fun u27 u32 u42 u48 u80 u96 u104 u106 u108 u112 u128 => q6347 u48 u80 u104 u108 (fun tmp => q126523 u27 u32 u42 u48 u96 u106 tmp u112) u112 u128
    have q126525 : f 27 → ¬f 32 → ¬f 42 → ¬f 48 → ¬f 80 → f 96 → ¬f 104 → f 106 → ¬f 108 → f 112 → False := fun u27 u32 u42 u48 u80 u96 u104 u106 u108 u112 => q126524 u27 u32 u42 u48 u80 u96 u104 u106 u108 u112 (fun tmp => q7035 u96 u112 tmp)
    have q126526 : f 27 → ¬f 32 → ¬f 42 → ¬f 48 → ¬f 80 → f 96 → f 106 → ¬f 108 → f 112 → False := fun u27 u32 u42 u48 u80 u96 u106 u108 u112 => q126525 u27 u32 u42 u48 u80 u96 (fun tmp => q126176 u27 u42 u48 tmp) u106 u108 u112
    have q126527 : f 27 → ¬f 32 → ¬f 42 → ¬f 48 → ¬f 80 → f 96 → f 106 → f 112 → False := fun u27 u32 u42 u48 u80 u96 u106 u112 => q126526 u27 u32 u42 u48 u80 u96 u106 (fun tmp => q6153 u106 tmp u112) u112
    have q126529 : f 27 → ¬f 32 → ¬f 42 → ¬f 48 → ¬f 80 → f 96 → f 112 → False := fun u27 u32 u42 u48 u80 u96 u112 => q17312 u42 (fun tmp => q126527 u27 u32 u42 u48 u80 u96 tmp u112)
    have q126530 : f 27 → ¬f 32 → ¬f 42 → ¬f 48 → f 96 → f 112 → False := fun u27 u32 u42 u48 u96 u112 => q126529 u27 u32 u42 u48 (fun tmp => q4885 tmp u96 u112) u96 u112
    have q126531 : f 27 → ¬f 32 → ¬f 42 → ¬f 48 → f 96 → False := fun u27 u32 u42 u48 u96 => q17316 u48 (fun tmp => q126530 u27 u32 u42 u48 u96 tmp)
    have q127086 : ¬f 11 → f 32 → False := fun u11 u32 => q669 u11 (fun tmp => q878 tmp u32)
    have q127161 : ¬f 11 → f 27 → ¬f 42 → ¬f 48 → f 96 → False := fun u11 u27 u42 u48 u96 => q126531 u27 (fun tmp => q127086 u11 tmp) u42 u48 u96
    have q127173 : f 27 → ¬f 42 → ¬f 48 → f 96 → False := fun u27 u42 u48 u96 => q127161 (fun tmp => q588 tmp u27) u27 u42 u48 u96
    have q127306 : ¬f 16 → ¬f 24 → f 26 → ¬f 31 → f 32 → f 62 → ¬f 96 → False := fun u16 u24 u26 u31 u32 u62 u96 => q1847 u16 u24 (fun tmp => q1705 u26 tmp u32 u62) u31 u32 u96
    have q127309 : ¬f 16 → ¬f 24 → f 26 → ¬f 31 → f 32 → ¬f 96 → ¬f 126 → False := fun u16 u24 u26 u31 u32 u96 u126 => q17322 (fun tmp => q127306 u16 u24 u26 u31 u32 tmp u96) u126
    have q127310 : ¬f 16 → ¬f 24 → f 26 → ¬f 31 → f 32 → ¬f 96 → f 106 → f 110 → f 112 → False := fun u16 u24 u26 u31 u32 u96 u106 u110 u112 => q127309 u16 u24 u26 u31 u32 u96 (fun tmp => q6241 u106 u110 u112 tmp)
    have q127311 : ¬f 16 → ¬f 24 → f 26 → ¬f 31 → f 32 → ¬f 42 → ¬f 96 → f 110 → f 112 → False := fun u16 u24 u26 u31 u32 u42 u96 u110 u112 => q17312 u42 (fun tmp => q127310 u16 u24 u26 u31 u32 u96 tmp u110 u112)
    have q127312 : ¬f 24 → f 26 → ¬f 31 → f 32 → ¬f 42 → ¬f 96 → f 110 → f 112 → False := fun u24 u26 u31 u32 u42 u96 u110 u112 => q127311 (fun tmp => q878 tmp u32) u24 u26 u31 u32 u42 u96 u110 u112
    have q127313 : ¬f 24 → f 26 → ¬f 31 → ¬f 42 → ¬f 96 → f 110 → f 112 → False := fun u24 u26 u31 u42 u96 u110 u112 => q17294 (fun tmp => q127312 u24 u26 u31 tmp u42 u96 u110 u112) u96
    have q127314 : f 26 → ¬f 31 → ¬f 42 → f 88 → ¬f 96 → f 110 → f 112 → False := fun u26 u31 u42 u88 u96 u110 u112 => q127313 (fun tmp => q454 tmp u88) u26 u31 u42 u96 u110 u112
    have q127316 : ¬f 16 → ¬f 24 → f 30 → ¬f 31 → f 32 → f 62 → ¬f 96 → False := fun u16 u24 u30 u31 u32 u62 u96 => q1843 u16 u24 u31 u32 (fun tmp => q1730 u30 u32 u62 tmp) u96
    have q127317 : ¬f 16 → ¬f 24 → ¬f 31 → f 32 → f 62 → ¬f 96 → False := fun u16 u24 u31 u32 u62 u96 => q1847 u16 u24 (fun tmp => q127316 u16 u24 tmp u31 u32 u62 u96) u31 u32 u96
    have q127320 : ¬f 11 → ¬f 16 → f 74 → f 106 → False := fun u11 u16 u74 u106 => q674 (fun tmp => q115035 tmp u74 u106) u11 u16
    have q127321 : ¬f 11 → ¬f 16 → ¬f 42 → f 106 → ¬f 108 → ¬f 122 → False := fun u11 u16 u42 u106 u108 u122 => q6084 u42 (fun tmp => q127320 u11 u16 tmp u106) u106 u108 u122
    have q127322 : ¬f 11 → ¬f 16 → ¬f 42 → f 90 → f 106 → ¬f 108 → False := fun u11 u16 u42 u90 u106 u108 => q127321 u11 u16 u42 u106 u108 (fun tmp => q6774 u90 u106 tmp)
    have q127323 : ¬f 11 → ¬f 16 → ¬f 26 → ¬f 42 → f 106 → ¬f 108 → False := fun u11 u16 u26 u42 u106 u108 => q17269 u26 (fun tmp => q127322 u11 u16 u42 tmp u106 u108)
    have q127324 : ¬f 11 → ¬f 16 → ¬f 31 → ¬f 42 → f 88 → ¬f 96 → f 106 → ¬f 108 → f 110 → f 112 → False := fun u11 u16 u31 u42 u88 u96 u106 u108 u110 u112 => q127323 u11 u16 (fun tmp => q127314 tmp u31 u42 u88 u96 u110 u112) u42 u106 u108
    have q127327 : ¬f 11 → ¬f 16 → ¬f 31 → ¬f 42 → f 88 → ¬f 96 → f 106 → f 110 → f 112 → False := fun u11 u16 u31 u42 u88 u96 u106 u110 u112 => q127324 u11 u16 u31 u42 u88 u96 u106 (fun tmp => q6153 u106 tmp u112) u110 u112
    have q127330 : ¬f 11 → ¬f 16 → ¬f 31 → ¬f 42 → f 88 → ¬f 96 → f 110 → f 112 → False := fun u11 u16 u31 u42 u88 u96 u110 u112 => q17312 u42 (fun tmp => q127327 u11 u16 u31 u42 u88 u96 tmp u110 u112)
    have q127331 : ¬f 11 → ¬f 31 → f 32 → ¬f 42 → f 88 → ¬f 96 → f 110 → f 112 → False := fun u11 u31 u32 u42 u88 u96 u110 u112 => q127330 u11 (fun tmp => q878 tmp u32) u31 u42 u88 u96 u110 u112
    have q127332 : ¬f 11 → ¬f 31 → ¬f 42 → f 88 → ¬f 96 → f 110 → f 112 → False := fun u11 u31 u42 u88 u96 u110 u112 => q17294 (fun tmp => q127331 u11 u31 tmp u42 u88 u96 u110 u112) u96
    have q127336 : ¬f 24 → f 32 → ¬f 54 → f 56 → f 62 → ¬f 120 → False := fun u24 u32 u54 u56 u62 u120 => q3496 u24 u54 u56 (fun tmp => q4068 u32 u56 u62 tmp) u120
    have q127337 : ¬f 24 → f 32 → f 56 → f 62 → f 106 → f 110 → f 112 → ¬f 120 → False := fun u24 u32 u56 u62 u106 u110 u112 u120 => q127336 u24 u32 (fun tmp => q116135 tmp u56 u106 u110 u112) u56 u62 u120
    have q127338 : ¬f 24 → f 32 → f 62 → f 106 → f 110 → f 112 → ¬f 120 → False := fun u24 u32 u62 u106 u110 u112 u120 => q17318 (fun tmp => q127337 u24 u32 tmp u62 u106 u110 u112 u120) u120
    have q127339 : ¬f 24 → f 32 → f 62 → f 87 → f 88 → f 106 → f 110 → f 112 → False := fun u24 u32 u62 u87 u88 u106 u110 u112 => q127338 u24 u32 u62 u106 u110 u112 (fun tmp => q5240 u87 u88 tmp)
    have q127340 : ¬f 23 → ¬f 24 → f 32 → f 62 → f 88 → f 106 → f 110 → f 112 → False := fun u23 u24 u32 u62 u88 u106 u110 u112 => q17255 u23 (fun tmp => q127339 u24 u32 u62 tmp u88 u106 u110 u112)
    have q127341 : ¬f 24 → f 27 → f 31 → f 32 → f 62 → f 88 → f 106 → f 110 → f 112 → False := fun u24 u27 u31 u32 u62 u88 u106 u110 u112 => q127340 (fun tmp => q1752 tmp u27 u31 u32) u24 u32 u62 u88 u106 u110 u112
    have q127342 : ¬f 11 → ¬f 24 → f 27 → f 32 → ¬f 42 → f 62 → f 88 → ¬f 96 → f 106 → f 110 → f 112 → False := fun u11 u24 u27 u32 u42 u62 u88 u96 u106 u110 u112 => q127332 u11 (fun tmp => q127341 u24 u27 tmp u32 u62 u88 u106 u110 u112) u42 u88 u96 u110 u112
    have q127344 : ¬f 24 → f 27 → f 32 → ¬f 42 → f 62 → f 88 → ¬f 96 → f 106 → f 110 → f 112 → False := fun u24 u27 u32 u42 u62 u88 u96 u106 u110 u112 => q127342 (fun tmp => q588 tmp u27) u24 u27 u32 u42 u62 u88 u96 u106 u110 u112
    have q127350 : ¬f 24 → f 27 → f 32 → ¬f 42 → f 88 → ¬f 96 → f 106 → f 110 → f 112 → ¬f 126 → False := fun u24 u27 u32 u42 u88 u96 u106 u110 u112 u126 => q17322 (fun tmp => q127344 u24 u27 u32 u42 tmp u88 u96 u106 u110 u112) u126
    have q127351 : ¬f 24 → f 27 → f 32 → ¬f 42 → f 88 → ¬f 96 → f 106 → f 110 → f 112 → False := fun u24 u27 u32 u42 u88 u96 u106 u110 u112 => q127350 u24 u27 u32 u42 u88 u96 u106 u110 u112 (fun tmp => q6241 u106 u110 u112 tmp)
    have q127355 : ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → f 88 → ¬f 96 → f 106 → f 112 → False := fun u24 u27 u32 u42 u48 u88 u96 u106 u112 => q126008 u27 u42 u48 (fun tmp => q127351 u24 u27 u32 u42 u88 u96 u106 tmp u112)
    have q127356 : ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → f 88 → ¬f 96 → f 106 → False := fun u24 u27 u32 u42 u48 u88 u96 u106 => q17316 u48 (fun tmp => q127355 u24 u27 u32 u42 u48 u88 u96 u106 tmp)
    have q127357 : ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → f 88 → ¬f 96 → False := fun u24 u27 u32 u42 u48 u88 u96 => q17312 u42 (fun tmp => q127356 u24 u27 u32 u42 u48 u88 u96 tmp)
    have q127361 : ¬f 24 → f 27 → ¬f 42 → ¬f 48 → f 88 → ¬f 96 → False := fun u24 u27 u42 u48 u88 u96 => q17294 (fun tmp => q127357 u24 u27 tmp u42 u48 u88 u96) u96
    have q127362 : ¬f 24 → f 27 → ¬f 42 → ¬f 48 → f 88 → False := fun u24 u27 u42 u48 u88 => q127361 u24 u27 u42 u48 u88 (fun tmp => q127173 u27 u42 u48 tmp)
    have q127363 : f 27 → ¬f 42 → ¬f 48 → f 88 → False := fun u27 u42 u48 u88 => q127362 (fun tmp => q454 tmp u88) u27 u42 u48 u88
    have q127484 : ¬f 11 → ¬f 48 → ¬f 104 → ¬f 108 → ¬f 111 → f 112 → ¬f 128 → False := fun u11 u48 u104 u108 u111 u112 u128 => q6347 u48 (fun tmp => q124891 u11 tmp) u104 u108 u111 u112 u128
    have q127487 : ¬f 11 → ¬f 48 → ¬f 104 → ¬f 108 → ¬f 111 → ¬f 128 → False := fun u11 u48 u104 u108 u111 u128 => q17316 u48 (fun tmp => q127484 u11 u48 u104 u108 u111 tmp u128)
    have q127490 : f 19 → f 20 → ¬f 23 → f 27 → ¬f 85 → f 87 → ¬f 88 → ¬f 95 → ¬f 119 → False := fun u19 u20 u23 u27 u85 u87 u88 u95 u119 => q5222 u23 (fun tmp => q1041 u19 u20 u27 tmp) u85 u87 u88 u95 u119
    have q127491 : f 20 → ¬f 23 → ¬f 24 → f 27 → ¬f 85 → f 87 → ¬f 88 → ¬f 95 → f 116 → ¬f 119 → f 120 → False := fun u20 u23 u24 u27 u85 u87 u88 u95 u116 u119 u120 => q54953 (fun tmp => q127490 tmp u20 u23 u27 u85 u87 u88 u95 u119) u20 u24 u116 u120
    have q127492 : f 20 → ¬f 23 → ¬f 24 → f 27 → f 86 → f 87 → ¬f 88 → f 93 → ¬f 95 → f 116 → ¬f 119 → f 120 → False := fun u20 u23 u24 u27 u86 u87 u88 u93 u95 u116 u119 u120 => q127491 u20 u23 u24 u27 (fun tmp => q5091 tmp u86 u87 u93) u87 u88 u95 u116 u119 u120
    have q127494 : f 20 → ¬f 23 → ¬f 24 → f 27 → ¬f 54 → f 87 → ¬f 88 → f 93 → ¬f 95 → ¬f 102 → f 116 → f 118 → ¬f 119 → f 120 → ¬f 126 → False := fun u20 u23 u24 u27 u54 u87 u88 u93 u95 u102 u116 u118 u119 u120 u126 => q6615 u54 (fun tmp => q127492 u20 u23 u24 u27 tmp u87 u88 u93 u95 u116 u119 u120) u102 u118 u126
    have q127496 : f 20 → ¬f 23 → ¬f 24 → f 27 → f 38 → f 62 → f 87 → ¬f 88 → f 93 → ¬f 95 → ¬f 102 → f 116 → f 118 → ¬f 119 → f 120 → ¬f 126 → False := fun u20 u23 u24 u27 u38 u62 u87 u88 u93 u95 u102 u116 u118 u119 u120 u126 => q127494 u20 u23 u24 u27 (fun tmp => q3350 u38 tmp u62 u118) u87 u88 u93 u95 u102 u116 u118 u119 u120 u126
    have q127500 : f 20 → ¬f 23 → ¬f 24 → f 27 → f 38 → ¬f 56 → f 62 → f 87 → ¬f 88 → f 93 → ¬f 95 → ¬f 102 → ¬f 104 → f 116 → ¬f 119 → f 120 → ¬f 126 → ¬f 128 → False := fun u20 u23 u24 u27 u38 u56 u62 u87 u88 u93 u95 u102 u104 u116 u119 u120 u126 u128 => q6702 u56 u88 u104 (fun tmp => q127496 u20 u23 u24 u27 u38 u62 u87 u88 u93 u95 u102 u116 tmp u119 u120 u126) u119 u120 u128
    have q127501 : f 20 → ¬f 23 → ¬f 24 → f 27 → f 38 → ¬f 56 → f 62 → f 87 → ¬f 88 → f 93 → ¬f 95 → ¬f 102 → ¬f 104 → f 112 → ¬f 119 → f 120 → ¬f 126 → ¬f 128 → False := fun u20 u23 u24 u27 u38 u56 u62 u87 u88 u93 u95 u102 u104 u112 u119 u120 u126 u128 => q112414 u56 u88 u112 (fun tmp => q127500 u20 u23 u24 u27 u38 u56 u62 u87 u88 u93 u95 u102 u104 tmp u119 u120 u126 u128) u119 u120
    have q127502 : f 20 → ¬f 23 → ¬f 24 → f 27 → f 38 → ¬f 56 → f 62 → ¬f 78 → ¬f 79 → f 87 → ¬f 88 → ¬f 95 → ¬f 102 → ¬f 104 → ¬f 109 → f 112 → ¬f 119 → f 120 → ¬f 126 → ¬f 128 → False := fun u20 u23 u24 u27 u38 u56 u62 u78 u79 u87 u88 u95 u102 u104 u109 u112 u119 u120 u126 u128 => q4757 u78 u79 (fun tmp => q127501 u20 u23 u24 u27 u38 u56 u62 u87 u88 tmp u95 u102 u104 u112 u119 u120 u126 u128) u109
    have q127504 : f 20 → ¬f 23 → ¬f 24 → f 27 → f 38 → ¬f 56 → f 62 → ¬f 78 → ¬f 79 → f 87 → ¬f 88 → ¬f 95 → ¬f 102 → ¬f 104 → ¬f 109 → f 112 → f 120 → ¬f 126 → ¬f 128 → False := fun u20 u23 u24 u27 u38 u56 u62 u78 u79 u87 u88 u95 u102 u104 u109 u112 u120 u126 u128 => q127502 u20 u23 u24 u27 u38 u56 u62 u78 u79 u87 u88 u95 u102 u104 u109 u112 (fun tmp => q6632 u87 tmp u120) u120 u126 u128
    have q127505 : f 20 → ¬f 23 → ¬f 24 → f 27 → f 38 → ¬f 56 → f 62 → ¬f 78 → f 87 → ¬f 88 → ¬f 95 → ¬f 102 → ¬f 104 → ¬f 109 → f 111 → f 112 → f 120 → ¬f 126 → ¬f 128 → False := fun u20 u23 u24 u27 u38 u56 u62 u78 u87 u88 u95 u102 u104 u109 u111 u112 u120 u126 u128 => q127504 u20 u23 u24 u27 u38 u56 u62 u78 (fun tmp => q6280 tmp u111 u112) u87 u88 u95 u102 u104 u109 u112 u120 u126 u128
    have q127507 : f 20 → ¬f 23 → ¬f 24 → f 27 → f 38 → ¬f 56 → f 62 → ¬f 78 → ¬f 88 → ¬f 95 → ¬f 102 → ¬f 104 → ¬f 109 → f 111 → f 112 → f 120 → ¬f 126 → ¬f 128 → False := fun u20 u23 u24 u27 u38 u56 u62 u78 u88 u95 u102 u104 u109 u111 u112 u120 u126 u128 => q17255 u23 (fun tmp => q127505 u20 u23 u24 u27 u38 u56 u62 u78 tmp u88 u95 u102 u104 u109 u111 u112 u120 u126 u128)
    have q127509 : f 20 → ¬f 24 → f 27 → f 31 → f 32 → f 38 → ¬f 56 → f 62 → ¬f 78 → ¬f 88 → ¬f 95 → ¬f 102 → ¬f 104 → ¬f 109 → f 111 → f 112 → f 120 → ¬f 126 → ¬f 128 → False := fun u20 u24 u27 u31 u32 u38 u56 u62 u78 u88 u95 u102 u104 u109 u111 u112 u120 u126 u128 => q127507 u20 (fun tmp => q1752 tmp u27 u31 u32) u24 u27 u38 u56 u62 u78 u88 u95 u102 u104 u109 u111 u112 u120 u126 u128
    have q127510 : f 20 → ¬f 24 → f 27 → f 31 → f 32 → f 38 → ¬f 56 → f 62 → ¬f 78 → ¬f 88 → ¬f 102 → ¬f 104 → ¬f 109 → f 111 → f 112 → f 120 → ¬f 126 → ¬f 128 → False := fun u20 u24 u27 u31 u32 u38 u56 u62 u78 u88 u102 u104 u109 u111 u112 u120 u126 u128 => q127509 u20 u24 u27 u31 u32 u38 u56 u62 u78 u88 (fun tmp => q1755 u27 u31 u32 tmp) u102 u104 u109 u111 u112 u120 u126 u128
    have q127516 : f 20 → ¬f 24 → f 27 → f 31 → f 32 → f 38 → ¬f 56 → ¬f 78 → ¬f 88 → ¬f 102 → ¬f 104 → ¬f 109 → f 111 → f 112 → f 120 → ¬f 126 → ¬f 128 → False := fun u20 u24 u27 u31 u32 u38 u56 u78 u88 u102 u104 u109 u111 u112 u120 u126 u128 => q17322 (fun tmp => q127510 u20 u24 u27 u31 u32 u38 u56 tmp u78 u88 u102 u104 u109 u111 u112 u120 u126 u128) u126
    have q127518 : f 20 → ¬f 24 → f 27 → f 31 → f 32 → ¬f 56 → ¬f 78 → ¬f 88 → ¬f 102 → ¬f 104 → ¬f 109 → f 111 → f 112 → f 120 → ¬f 126 → ¬f 128 → False := fun u20 u24 u27 u31 u32 u56 u78 u88 u102 u104 u109 u111 u112 u120 u126 u128 => q17308 (fun tmp => q127516 u20 u24 u27 u31 u32 tmp u56 u78 u88 u102 u104 u109 u111 u112 u120 u126 u128) u102
    have q127521 : f 20 → f 27 → f 31 → f 32 → ¬f 56 → ¬f 78 → ¬f 88 → ¬f 102 → ¬f 104 → ¬f 109 → f 111 → f 112 → f 120 → ¬f 126 → ¬f 128 → False := fun u20 u27 u31 u32 u56 u78 u88 u102 u104 u109 u111 u112 u120 u126 u128 => q127518 u20 (fun tmp => q1352 u20 tmp u32) u27 u31 u32 u56 u78 u88 u102 u104 u109 u111 u112 u120 u126 u128
    have q127522 : f 20 → f 27 → f 31 → f 32 → ¬f 56 → ¬f 78 → ¬f 88 → ¬f 102 → ¬f 104 → ¬f 109 → f 111 → f 112 → f 120 → ¬f 126 → False := fun u20 u27 u31 u32 u56 u78 u88 u102 u104 u109 u111 u112 u120 u126 => q127521 u20 u27 u31 u32 u56 u78 u88 u102 u104 u109 u111 u112 u120 u126 (fun tmp => q7032 u112 u120 tmp)
    have q127566 : ¬f 16 → f 20 → ¬f 24 → f 27 → f 32 → ¬f 56 → f 62 → ¬f 78 → ¬f 88 → ¬f 96 → ¬f 102 → ¬f 104 → ¬f 109 → f 111 → f 112 → f 120 → ¬f 126 → False := fun u16 u20 u24 u27 u32 u56 u62 u78 u88 u96 u102 u104 u109 u111 u112 u120 u126 => q127317 u16 u24 (fun tmp => q127522 u20 u27 tmp u32 u56 u78 u88 u102 u104 u109 u111 u112 u120 u126) u32 u62 u96
    have q127571 : ¬f 16 → f 20 → ¬f 24 → f 27 → f 32 → ¬f 56 → f 62 → ¬f 78 → ¬f 88 → ¬f 96 → ¬f 104 → f 106 → ¬f 109 → f 110 → f 111 → f 112 → f 120 → ¬f 126 → False := fun u16 u20 u24 u27 u32 u56 u62 u78 u88 u96 u104 u106 u109 u110 u111 u112 u120 u126 => q127566 u16 u20 u24 u27 u32 u56 u62 u78 u88 u96 (fun tmp => q6240 tmp u106 u110 u112) u104 u109 u111 u112 u120 u126
    have q127572 : f 20 → ¬f 24 → f 27 → f 32 → ¬f 56 → f 62 → ¬f 78 → ¬f 88 → ¬f 96 → ¬f 104 → f 106 → ¬f 109 → f 110 → f 111 → f 112 → f 120 → ¬f 126 → False := fun u20 u24 u27 u32 u56 u62 u78 u88 u96 u104 u106 u109 u110 u111 u112 u120 u126 => q127571 (fun tmp => q878 tmp u32) u20 u24 u27 u32 u56 u62 u78 u88 u96 u104 u106 u109 u110 u111 u112 u120 u126
    have q127573 : ¬f 11 → f 20 → ¬f 24 → f 27 → f 32 → ¬f 48 → ¬f 56 → f 62 → ¬f 78 → ¬f 88 → ¬f 96 → ¬f 104 → f 106 → ¬f 108 → ¬f 109 → f 110 → f 112 → f 120 → ¬f 126 → ¬f 128 → False := fun u11 u20 u24 u27 u32 u48 u56 u62 u78 u88 u96 u104 u106 u108 u109 u110 u112 u120 u126 u128 => q127487 u11 u48 u104 u108 (fun tmp => q127572 u20 u24 u27 u32 u56 u62 u78 u88 u96 u104 u106 u109 u110 tmp u112 u120 u126) u128
    have q127574 : ¬f 11 → f 20 → ¬f 24 → f 27 → f 32 → ¬f 48 → ¬f 56 → f 62 → ¬f 78 → ¬f 88 → ¬f 96 → ¬f 104 → f 106 → ¬f 108 → ¬f 109 → f 110 → f 112 → f 120 → ¬f 126 → False := fun u11 u20 u24 u27 u32 u48 u56 u62 u78 u88 u96 u104 u106 u108 u109 u110 u112 u120 u126 => q127573 u11 u20 u24 u27 u32 u48 u56 u62 u78 u88 u96 u104 u106 u108 u109 u110 u112 u120 u126 (fun tmp => q7032 u112 u120 tmp)
    have q127575 : ¬f 11 → f 20 → f 27 → f 32 → ¬f 48 → ¬f 56 → f 62 → ¬f 78 → ¬f 88 → ¬f 96 → ¬f 104 → f 106 → ¬f 108 → ¬f 109 → f 110 → f 112 → f 120 → ¬f 126 → False := fun u11 u20 u27 u32 u48 u56 u62 u78 u88 u96 u104 u106 u108 u109 u110 u112 u120 u126 => q127574 u11 u20 (fun tmp => q1352 u20 tmp u32) u27 u32 u48 u56 u62 u78 u88 u96 u104 u106 u108 u109 u110 u112 u120 u126
    have q127576 : ¬f 11 → f 27 → f 32 → ¬f 48 → ¬f 56 → f 62 → ¬f 78 → ¬f 84 → ¬f 88 → ¬f 96 → ¬f 104 → f 106 → ¬f 108 → ¬f 109 → f 110 → f 112 → f 120 → ¬f 126 → False := fun u11 u27 u32 u48 u56 u62 u78 u84 u88 u96 u104 u106 u108 u109 u110 u112 u120 u126 => q17224 (fun tmp => q127575 u11 tmp u27 u32 u48 u56 u62 u78 u88 u96 u104 u106 u108 u109 u110 u112 u120 u126) u84
    have q127577 : ¬f 11 → f 27 → ¬f 48 → ¬f 56 → f 62 → ¬f 78 → ¬f 84 → ¬f 88 → ¬f 96 → ¬f 104 → f 106 → ¬f 108 → ¬f 109 → f 110 → f 112 → f 120 → ¬f 126 → False := fun u11 u27 u48 u56 u62 u78 u84 u88 u96 u104 u106 u108 u109 u110 u112 u120 u126 => q17294 (fun tmp => q127576 u11 u27 tmp u48 u56 u62 u78 u84 u88 u96 u104 u106 u108 u109 u110 u112 u120 u126) u96
    have q127578 : ¬f 11 → f 27 → ¬f 42 → ¬f 48 → ¬f 56 → f 62 → ¬f 78 → ¬f 84 → ¬f 96 → ¬f 104 → f 106 → ¬f 108 → ¬f 109 → f 110 → f 112 → f 120 → ¬f 126 → False := fun u11 u27 u42 u48 u56 u62 u78 u84 u96 u104 u106 u108 u109 u110 u112 u120 u126 => q127577 u11 u27 u48 u56 u62 u78 u84 (fun tmp => q127363 u27 u42 u48 tmp) u96 u104 u106 u108 u109 u110 u112 u120 u126
    have q127579 : ¬f 11 → f 27 → ¬f 42 → ¬f 48 → ¬f 56 → f 62 → ¬f 78 → ¬f 84 → ¬f 104 → f 106 → ¬f 108 → ¬f 109 → f 110 → f 112 → f 120 → ¬f 126 → False := fun u11 u27 u42 u48 u56 u62 u78 u84 u104 u106 u108 u109 u110 u112 u120 u126 => q127578 u11 u27 u42 u48 u56 u62 u78 u84 (fun tmp => q127173 u27 u42 u48 tmp) u104 u106 u108 u109 u110 u112 u120 u126
    have q127580 : ¬f 11 → f 27 → ¬f 42 → ¬f 48 → ¬f 56 → f 62 → ¬f 78 → ¬f 84 → f 106 → ¬f 108 → ¬f 109 → f 110 → f 112 → f 120 → ¬f 126 → False := fun u11 u27 u42 u48 u56 u62 u78 u84 u106 u108 u109 u110 u112 u120 u126 => q127579 u11 u27 u42 u48 u56 u62 u78 u84 (fun tmp => q126176 u27 u42 u48 tmp) u106 u108 u109 u110 u112 u120 u126
    have q127581 : ¬f 11 → f 27 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 78 → ¬f 84 → f 106 → ¬f 108 → ¬f 109 → f 110 → f 112 → f 120 → ¬f 126 → False := fun u11 u27 u42 u48 u56 u78 u84 u106 u108 u109 u110 u112 u120 u126 => q17322 (fun tmp => q127580 u11 u27 u42 u48 u56 tmp u78 u84 u106 u108 u109 u110 u112 u120 u126) u126
    have q127582 : ¬f 11 → f 27 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 78 → ¬f 84 → f 106 → ¬f 108 → ¬f 109 → f 110 → f 112 → f 120 → False := fun u11 u27 u42 u48 u56 u78 u84 u106 u108 u109 u110 u112 u120 => q127581 u11 u27 u42 u48 u56 u78 u84 u106 u108 u109 u110 u112 u120 (fun tmp => q6241 u106 u110 u112 tmp)
    have q127583 : ¬f 11 → f 27 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 84 → f 106 → ¬f 108 → ¬f 109 → f 110 → f 112 → f 120 → False := fun u11 u27 u42 u48 u56 u84 u106 u108 u109 u110 u112 u120 => q127582 u11 u27 u42 u48 u56 (fun tmp => q6242 tmp u106 u110 u112) u84 u106 u108 u109 u110 u112 u120
    have q127584 : ¬f 11 → f 27 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 84 → f 106 → ¬f 108 → f 110 → f 112 → f 120 → False := fun u11 u27 u42 u48 u56 u84 u106 u108 u110 u112 u120 => q127583 u11 u27 u42 u48 u56 u84 u106 u108 (fun tmp => q6225 u106 tmp u110 u112) u110 u112 u120
    have q127585 : ¬f 11 → f 27 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 84 → f 106 → ¬f 108 → f 112 → f 120 → False := fun u11 u27 u42 u48 u56 u84 u106 u108 u112 u120 => q126008 u27 u42 u48 (fun tmp => q127584 u11 u27 u42 u48 u56 u84 u106 u108 tmp u112 u120)
    have q127586 : ¬f 11 → f 27 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 84 → f 106 → f 112 → f 120 → False := fun u11 u27 u42 u48 u56 u84 u106 u112 u120 => q127585 u11 u27 u42 u48 u56 u84 u106 (fun tmp => q6153 u106 tmp u112) u112 u120
    have q127588 : ¬f 11 → f 27 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 84 → f 112 → f 120 → False := fun u11 u27 u42 u48 u56 u84 u112 u120 => q17312 u42 (fun tmp => q127586 u11 u27 u42 u48 u56 u84 tmp u112 u120)
    have q127589 : ¬f 11 → f 27 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 84 → f 120 → False := fun u11 u27 u42 u48 u56 u84 u120 => q17316 u48 (fun tmp => q127588 u11 u27 u42 u48 u56 u84 tmp u120)
    have q127593 : f 27 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 84 → f 120 → False := fun u27 u42 u48 u56 u84 u120 => q127589 (fun tmp => q588 tmp u27) u27 u42 u48 u56 u84 u120
    have q127615 : ¬f 11 → ¬f 16 → f 74 → f 106 → False := fun u11 u16 u74 u106 => q674 (fun tmp => q115035 tmp u74 u106) u11 u16
    have q127616 : ¬f 11 → ¬f 16 → ¬f 42 → f 106 → ¬f 108 → ¬f 122 → False := fun u11 u16 u42 u106 u108 u122 => q6084 u42 (fun tmp => q127615 u11 u16 tmp u106) u106 u108 u122
    have q127617 : ¬f 11 → ¬f 16 → ¬f 24 → ¬f 42 → ¬f 64 → ¬f 96 → f 106 → ¬f 108 → ¬f 126 → False := fun u11 u16 u24 u42 u64 u96 u106 u108 u126 => q127616 u11 u16 u42 u106 u108 (fun tmp => q116433 u16 u24 u64 u96 u106 tmp u126)
    have q127619 : ¬f 11 → ¬f 16 → ¬f 24 → f 32 → ¬f 42 → f 56 → f 62 → ¬f 96 → f 106 → ¬f 108 → ¬f 126 → False := fun u11 u16 u24 u32 u42 u56 u62 u96 u106 u108 u126 => q127617 u11 u16 u24 u42 (fun tmp => q4068 u32 u56 u62 tmp) u96 u106 u108 u126
    have q127621 : ¬f 11 → ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → f 62 → ¬f 84 → ¬f 96 → f 106 → ¬f 108 → f 120 → ¬f 126 → False := fun u11 u16 u24 u27 u32 u42 u48 u62 u84 u96 u106 u108 u120 u126 => q127593 u27 u42 u48 (fun tmp => q127619 u11 u16 u24 u32 u42 tmp u62 u96 u106 u108 u126) u84 u120
    have q127626 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → f 62 → ¬f 84 → ¬f 96 → f 106 → ¬f 108 → f 120 → ¬f 126 → False := fun u16 u24 u27 u32 u42 u48 u62 u84 u96 u106 u108 u120 u126 => q127621 (fun tmp => q588 tmp u27) u16 u24 u27 u32 u42 u48 u62 u84 u96 u106 u108 u120 u126
    have q127631 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → f 62 → ¬f 84 → ¬f 96 → f 106 → f 112 → f 120 → ¬f 126 → False := fun u16 u24 u27 u32 u42 u48 u62 u84 u96 u106 u112 u120 u126 => q127626 u16 u24 u27 u32 u42 u48 u62 u84 u96 u106 (fun tmp => q6153 u106 tmp u112) u120 u126
    have q127636 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → ¬f 84 → ¬f 96 → f 106 → f 112 → f 120 → ¬f 126 → False := fun u16 u24 u27 u32 u42 u48 u84 u96 u106 u112 u120 u126 => q17322 (fun tmp => q127631 u16 u24 u27 u32 u42 u48 tmp u84 u96 u106 u112 u120 u126) u126
    have q127637 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → ¬f 84 → ¬f 96 → f 106 → f 110 → f 112 → f 120 → False := fun u16 u24 u27 u32 u42 u48 u84 u96 u106 u110 u112 u120 => q127636 u16 u24 u27 u32 u42 u48 u84 u96 u106 u112 u120 (fun tmp => q6241 u106 u110 u112 tmp)
    have q127641 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → ¬f 84 → ¬f 96 → f 106 → f 112 → f 120 → False := fun u16 u24 u27 u32 u42 u48 u84 u96 u106 u112 u120 => q126008 u27 u42 u48 (fun tmp => q127637 u16 u24 u27 u32 u42 u48 u84 u96 u106 tmp u112 u120)
    have q127642 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → ¬f 84 → ¬f 96 → f 106 → f 120 → False := fun u16 u24 u27 u32 u42 u48 u84 u96 u106 u120 => q17316 u48 (fun tmp => q127641 u16 u24 u27 u32 u42 u48 u84 u96 u106 tmp u120)
    have q127643 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → ¬f 84 → ¬f 96 → f 120 → False := fun u16 u24 u27 u32 u42 u48 u84 u96 u120 => q17312 u42 (fun tmp => q127642 u16 u24 u27 u32 u42 u48 u84 u96 tmp u120)
    have q127648 : ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → ¬f 84 → ¬f 96 → f 120 → False := fun u24 u27 u32 u42 u48 u84 u96 u120 => q127643 (fun tmp => q878 tmp u32) u24 u27 u32 u42 u48 u84 u96 u120
    have q127650 : f 20 → f 27 → f 32 → ¬f 42 → ¬f 48 → ¬f 84 → ¬f 96 → f 120 → False := fun u20 u27 u32 u42 u48 u84 u96 u120 => q127648 (fun tmp => q1352 u20 tmp u32) u27 u32 u42 u48 u84 u96 u120
    have q127651 : f 27 → f 32 → ¬f 42 → ¬f 48 → ¬f 84 → ¬f 96 → f 120 → False := fun u27 u32 u42 u48 u84 u96 u120 => q17224 (fun tmp => q127650 tmp u27 u32 u42 u48 u84 u96 u120) u84
    have q127652 : f 27 → ¬f 42 → ¬f 48 → ¬f 84 → ¬f 96 → f 120 → False := fun u27 u42 u48 u84 u96 u120 => q17294 (fun tmp => q127651 u27 tmp u42 u48 u84 u96 u120) u96
    have q127653 : f 27 → ¬f 42 → ¬f 48 → ¬f 84 → f 120 → False := fun u27 u42 u48 u84 u120 => q127652 u27 u42 u48 u84 (fun tmp => q127173 u27 u42 u48 tmp) u120
    have q127659 : ¬f 24 → f 32 → ¬f 54 → f 56 → f 62 → ¬f 120 → False := fun u24 u32 u54 u56 u62 u120 => q3496 u24 u54 u56 (fun tmp => q4068 u32 u56 u62 tmp) u120
    have q127660 : ¬f 24 → f 32 → f 56 → f 62 → f 106 → f 110 → f 112 → ¬f 120 → False := fun u24 u32 u56 u62 u106 u110 u112 u120 => q127659 u24 u32 (fun tmp => q116135 tmp u56 u106 u110 u112) u56 u62 u120
    have q127661 : ¬f 24 → f 32 → f 62 → f 106 → f 110 → f 112 → ¬f 120 → False := fun u24 u32 u62 u106 u110 u112 u120 => q17318 (fun tmp => q127660 u24 u32 tmp u62 u106 u110 u112 u120) u120
    have q127662 : ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → f 62 → ¬f 84 → f 106 → f 110 → f 112 → False := fun u24 u27 u32 u42 u48 u62 u84 u106 u110 u112 => q127661 u24 u32 u62 u106 u110 u112 (fun tmp => q127653 u27 u42 u48 u84 tmp)
    have q127663 : f 20 → f 27 → f 32 → ¬f 42 → ¬f 48 → f 62 → ¬f 84 → f 106 → f 110 → f 112 → False := fun u20 u27 u32 u42 u48 u62 u84 u106 u110 u112 => q127662 (fun tmp => q1352 u20 tmp u32) u27 u32 u42 u48 u62 u84 u106 u110 u112
    have q127664 : f 27 → f 32 → ¬f 42 → ¬f 48 → f 62 → ¬f 84 → f 106 → f 110 → f 112 → False := fun u27 u32 u42 u48 u62 u84 u106 u110 u112 => q17224 (fun tmp => q127663 tmp u27 u32 u42 u48 u62 u84 u106 u110 u112) u84
    have q127675 : f 27 → f 32 → ¬f 42 → ¬f 48 → ¬f 84 → f 106 → f 110 → f 112 → ¬f 126 → False := fun u27 u32 u42 u48 u84 u106 u110 u112 u126 => q17322 (fun tmp => q127664 u27 u32 u42 u48 tmp u84 u106 u110 u112) u126
    have q127676 : f 27 → f 32 → ¬f 42 → ¬f 48 → ¬f 84 → f 106 → f 110 → f 112 → False := fun u27 u32 u42 u48 u84 u106 u110 u112 => q127675 u27 u32 u42 u48 u84 u106 u110 u112 (fun tmp => q6241 u106 u110 u112 tmp)
    have q127680 : f 27 → f 32 → ¬f 42 → ¬f 48 → ¬f 84 → f 106 → f 112 → False := fun u27 u32 u42 u48 u84 u106 u112 => q126008 u27 u42 u48 (fun tmp => q127676 u27 u32 u42 u48 u84 u106 tmp u112)
    have q127681 : f 27 → f 32 → ¬f 42 → ¬f 48 → ¬f 84 → f 106 → False := fun u27 u32 u42 u48 u84 u106 => q17316 u48 (fun tmp => q127680 u27 u32 u42 u48 u84 u106 tmp)
    have q127682 : f 27 → f 32 → ¬f 42 → ¬f 48 → ¬f 84 → False := fun u27 u32 u42 u48 u84 => q17312 u42 (fun tmp => q127681 u27 u32 u42 u48 u84 tmp)
    have q127687 : f 27 → ¬f 42 → ¬f 48 → ¬f 84 → ¬f 96 → False := fun u27 u42 u48 u84 u96 => q17294 (fun tmp => q127682 u27 tmp u42 u48 u84) u96
    have q127688 : f 27 → ¬f 42 → ¬f 48 → ¬f 84 → False := fun u27 u42 u48 u84 => q127687 u27 u42 u48 u84 (fun tmp => q127173 u27 u42 u48 tmp)
    have q127703 : ¬f 11 → ¬f 16 → f 74 → f 106 → False := fun u11 u16 u74 u106 => q674 (fun tmp => q115035 tmp u74 u106) u11 u16
    have q127704 : ¬f 11 → ¬f 16 → ¬f 42 → f 106 → ¬f 108 → ¬f 122 → False := fun u11 u16 u42 u106 u108 u122 => q6084 u42 (fun tmp => q127703 u11 u16 tmp u106) u106 u108 u122
    have q127705 : ¬f 11 → ¬f 16 → ¬f 24 → ¬f 42 → ¬f 64 → ¬f 96 → f 106 → ¬f 108 → ¬f 126 → False := fun u11 u16 u24 u42 u64 u96 u106 u108 u126 => q127704 u11 u16 u42 u106 u108 (fun tmp => q116433 u16 u24 u64 u96 u106 tmp u126)
    have q127706 : ¬f 11 → ¬f 16 → ¬f 24 → f 32 → ¬f 42 → f 56 → f 62 → ¬f 96 → f 106 → ¬f 108 → ¬f 126 → False := fun u11 u16 u24 u32 u42 u56 u62 u96 u106 u108 u126 => q127705 u11 u16 u24 u42 (fun tmp => q4068 u32 u56 u62 tmp) u96 u106 u108 u126
    have q127708 : ¬f 11 → ¬f 16 → ¬f 24 → f 32 → ¬f 42 → f 62 → ¬f 96 → f 106 → ¬f 108 → ¬f 120 → ¬f 126 → False := fun u11 u16 u24 u32 u42 u62 u96 u106 u108 u120 u126 => q17318 (fun tmp => q127706 u11 u16 u24 u32 u42 tmp u62 u96 u106 u108 u126) u120
    have q127711 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → f 62 → ¬f 96 → f 106 → ¬f 108 → ¬f 120 → ¬f 126 → False := fun u16 u24 u27 u32 u42 u62 u96 u106 u108 u120 u126 => q127708 (fun tmp => q588 tmp u27) u16 u24 u32 u42 u62 u96 u106 u108 u120 u126
    have q127716 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → f 62 → ¬f 96 → f 106 → f 112 → ¬f 120 → ¬f 126 → False := fun u16 u24 u27 u32 u42 u62 u96 u106 u112 u120 u126 => q127711 u16 u24 u27 u32 u42 u62 u96 u106 (fun tmp => q6153 u106 tmp u112) u120 u126
    have q127719 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 96 → f 106 → f 112 → ¬f 120 → ¬f 126 → False := fun u16 u24 u27 u32 u42 u96 u106 u112 u120 u126 => q17322 (fun tmp => q127716 u16 u24 u27 u32 u42 tmp u96 u106 u112 u120 u126) u126
    have q127720 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 96 → f 106 → f 110 → f 112 → ¬f 120 → False := fun u16 u24 u27 u32 u42 u96 u106 u110 u112 u120 => q127719 u16 u24 u27 u32 u42 u96 u106 u112 u120 (fun tmp => q6241 u106 u110 u112 tmp)
    have q127724 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → ¬f 96 → f 106 → f 112 → ¬f 120 → False := fun u16 u24 u27 u32 u42 u48 u96 u106 u112 u120 => q126008 u27 u42 u48 (fun tmp => q127720 u16 u24 u27 u32 u42 u96 u106 tmp u112 u120)
    have q127725 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → ¬f 96 → f 106 → ¬f 120 → False := fun u16 u24 u27 u32 u42 u48 u96 u106 u120 => q17316 u48 (fun tmp => q127724 u16 u24 u27 u32 u42 u48 u96 u106 tmp u120)
    have q127726 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → ¬f 96 → ¬f 120 → False := fun u16 u24 u27 u32 u42 u48 u96 u120 => q17312 u42 (fun tmp => q127725 u16 u24 u27 u32 u42 u48 u96 tmp u120)
    have q127730 : ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → ¬f 96 → ¬f 120 → False := fun u24 u27 u32 u42 u48 u96 u120 => q127726 (fun tmp => q878 tmp u32) u24 u27 u32 u42 u48 u96 u120
    have q127731 : ¬f 24 → f 27 → ¬f 42 → ¬f 48 → ¬f 96 → ¬f 120 → False := fun u24 u27 u42 u48 u96 u120 => q17294 (fun tmp => q127730 u24 u27 tmp u42 u48 u96 u120) u96
    have q127732 : ¬f 24 → f 27 → ¬f 42 → ¬f 48 → ¬f 120 → False := fun u24 u27 u42 u48 u120 => q127731 u24 u27 u42 u48 (fun tmp => q127173 u27 u42 u48 tmp) u120
    have q127753 : ¬f 11 → ¬f 16 → f 74 → f 106 → False := fun u11 u16 u74 u106 => q674 (fun tmp => q115035 tmp u74 u106) u11 u16
    have q127754 : ¬f 11 → ¬f 16 → ¬f 42 → f 106 → ¬f 108 → ¬f 122 → False := fun u11 u16 u42 u106 u108 u122 => q6084 u42 (fun tmp => q127753 u11 u16 tmp u106) u106 u108 u122
    have q127755 : ¬f 11 → ¬f 16 → ¬f 24 → ¬f 42 → ¬f 64 → ¬f 96 → f 106 → ¬f 108 → ¬f 126 → False := fun u11 u16 u24 u42 u64 u96 u106 u108 u126 => q127754 u11 u16 u42 u106 u108 (fun tmp => q116433 u16 u24 u64 u96 u106 tmp u126)
    have q127756 : ¬f 11 → ¬f 16 → ¬f 24 → f 32 → ¬f 42 → f 56 → f 62 → ¬f 96 → f 106 → ¬f 108 → ¬f 126 → False := fun u11 u16 u24 u32 u42 u56 u62 u96 u106 u108 u126 => q127755 u11 u16 u24 u42 (fun tmp => q4068 u32 u56 u62 tmp) u96 u106 u108 u126
    have q127763 : ¬f 11 → ¬f 24 → f 32 → ¬f 42 → f 56 → f 62 → ¬f 96 → f 106 → ¬f 108 → ¬f 126 → False := fun u11 u24 u32 u42 u56 u62 u96 u106 u108 u126 => q127756 u11 (fun tmp => q878 tmp u32) u24 u32 u42 u56 u62 u96 u106 u108 u126
    have q127764 : ¬f 11 → ¬f 24 → ¬f 42 → f 56 → f 62 → ¬f 96 → f 106 → ¬f 108 → ¬f 126 → False := fun u11 u24 u42 u56 u62 u96 u106 u108 u126 => q17294 (fun tmp => q127763 u11 u24 tmp u42 u56 u62 u96 u106 u108 u126) u96
    have q127770 : ¬f 11 → ¬f 24 → f 27 → ¬f 42 → ¬f 48 → f 56 → f 62 → f 106 → ¬f 108 → ¬f 126 → False := fun u11 u24 u27 u42 u48 u56 u62 u106 u108 u126 => q127764 u11 u24 u42 u56 u62 (fun tmp => q127173 u27 u42 u48 tmp) u106 u108 u126
    have q127772 : ¬f 11 → ¬f 24 → f 27 → ¬f 42 → ¬f 48 → f 56 → f 106 → ¬f 108 → ¬f 126 → False := fun u11 u24 u27 u42 u48 u56 u106 u108 u126 => q17322 (fun tmp => q127770 u11 u24 u27 u42 u48 u56 tmp u106 u108 u126) u126
    have q127773 : ¬f 11 → ¬f 24 → f 27 → ¬f 42 → ¬f 48 → f 56 → f 106 → ¬f 108 → f 110 → f 112 → False := fun u11 u24 u27 u42 u48 u56 u106 u108 u110 u112 => q127772 u11 u24 u27 u42 u48 u56 u106 u108 (fun tmp => q6241 u106 u110 u112 tmp)
    have q127776 : ¬f 11 → ¬f 24 → f 27 → ¬f 42 → ¬f 48 → f 56 → f 106 → ¬f 108 → f 112 → False := fun u11 u24 u27 u42 u48 u56 u106 u108 u112 => q126008 u27 u42 u48 (fun tmp => q127773 u11 u24 u27 u42 u48 u56 u106 u108 tmp u112)
    have q127777 : ¬f 11 → ¬f 24 → f 27 → ¬f 42 → ¬f 48 → f 56 → f 106 → f 112 → False := fun u11 u24 u27 u42 u48 u56 u106 u112 => q127776 u11 u24 u27 u42 u48 u56 u106 (fun tmp => q6153 u106 tmp u112) u112
    have q127779 : ¬f 11 → ¬f 24 → f 27 → ¬f 42 → ¬f 48 → f 56 → f 112 → False := fun u11 u24 u27 u42 u48 u56 u112 => q17312 u42 (fun tmp => q127777 u11 u24 u27 u42 u48 u56 tmp u112)
    have q127780 : ¬f 11 → ¬f 24 → f 27 → ¬f 42 → ¬f 48 → f 56 → False := fun u11 u24 u27 u42 u48 u56 => q17316 u48 (fun tmp => q127779 u11 u24 u27 u42 u48 u56 tmp)
    have q127784 : ¬f 24 → f 27 → ¬f 42 → ¬f 48 → f 56 → False := fun u24 u27 u42 u48 u56 => q127780 (fun tmp => q588 tmp u27) u24 u27 u42 u48 u56
    have q127789 : ¬f 23 → f 119 → f 120 → False := fun u23 u119 u120 => q17255 u23 (fun tmp => q6632 tmp u119 u120)
    have q127791 : f 27 → f 31 → f 32 → f 119 → f 120 → False := fun u27 u31 u32 u119 u120 => q127789 (fun tmp => q1752 tmp u27 u31 u32) u119 u120
    have q127805 : ¬f 16 → ¬f 24 → f 27 → f 32 → f 62 → ¬f 96 → f 119 → f 120 → False := fun u16 u24 u27 u32 u62 u96 u119 u120 => q127317 u16 u24 (fun tmp => q127791 u27 tmp u32 u119 u120) u32 u62 u96
    have q127806 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 56 → f 62 → f 84 → ¬f 88 → ¬f 96 → ¬f 104 → f 112 → f 120 → False := fun u16 u24 u27 u32 u56 u62 u84 u88 u96 u104 u112 u120 => q57128 u56 u84 u88 u104 u112 (fun tmp => q127805 u16 u24 u27 u32 u62 u96 tmp u120) u120
    have q127807 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → f 62 → f 84 → ¬f 88 → ¬f 96 → ¬f 104 → f 112 → f 120 → False := fun u16 u24 u27 u32 u42 u48 u62 u84 u88 u96 u104 u112 u120 => q127806 u16 u24 u27 u32 (fun tmp => q127784 u24 u27 u42 u48 tmp) u62 u84 u88 u96 u104 u112 u120
    have q127812 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → f 62 → f 84 → ¬f 88 → ¬f 96 → ¬f 104 → f 112 → False := fun u16 u24 u27 u32 u42 u48 u62 u84 u88 u96 u104 u112 => q127732 u24 u27 u42 u48 (fun tmp => q127807 u16 u24 u27 u32 u42 u48 u62 u84 u88 u96 u104 u112 tmp)
    have q127826 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → f 84 → ¬f 88 → ¬f 96 → ¬f 104 → f 112 → ¬f 126 → False := fun u16 u24 u27 u32 u42 u48 u84 u88 u96 u104 u112 u126 => q17322 (fun tmp => q127812 u16 u24 u27 u32 u42 u48 tmp u84 u88 u96 u104 u112) u126
    have q127827 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → f 84 → ¬f 88 → ¬f 96 → ¬f 104 → f 106 → f 110 → f 112 → False := fun u16 u24 u27 u32 u42 u48 u84 u88 u96 u104 u106 u110 u112 => q127826 u16 u24 u27 u32 u42 u48 u84 u88 u96 u104 u112 (fun tmp => q6241 u106 u110 u112 tmp)
    have q127828 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → f 84 → ¬f 88 → ¬f 96 → ¬f 104 → f 106 → f 112 → False := fun u16 u24 u27 u32 u42 u48 u84 u88 u96 u104 u106 u112 => q126008 u27 u42 u48 (fun tmp => q127827 u16 u24 u27 u32 u42 u48 u84 u88 u96 u104 u106 tmp u112)
    have q127829 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → f 84 → ¬f 88 → ¬f 96 → ¬f 104 → f 106 → False := fun u16 u24 u27 u32 u42 u48 u84 u88 u96 u104 u106 => q17316 u48 (fun tmp => q127828 u16 u24 u27 u32 u42 u48 u84 u88 u96 u104 u106 tmp)
    have q127830 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → f 84 → ¬f 88 → ¬f 96 → ¬f 104 → False := fun u16 u24 u27 u32 u42 u48 u84 u88 u96 u104 => q17312 u42 (fun tmp => q127829 u16 u24 u27 u32 u42 u48 u84 u88 u96 u104 tmp)
    have q127831 : ¬f 16 → ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → f 84 → ¬f 88 → ¬f 96 → False := fun u16 u24 u27 u32 u42 u48 u84 u88 u96 => q127830 u16 u24 u27 u32 u42 u48 u84 u88 u96 (fun tmp => q126176 u27 u42 u48 tmp)
    have q127832 : ¬f 24 → f 27 → f 32 → ¬f 42 → ¬f 48 → f 84 → ¬f 88 → ¬f 96 → False := fun u24 u27 u32 u42 u48 u84 u88 u96 => q127831 (fun tmp => q878 tmp u32) u24 u27 u32 u42 u48 u84 u88 u96
    have q127833 : ¬f 24 → f 27 → ¬f 42 → ¬f 48 → f 84 → ¬f 88 → ¬f 96 → False := fun u24 u27 u42 u48 u84 u88 u96 => q17294 (fun tmp => q127832 u24 u27 tmp u42 u48 u84 u88 u96) u96
    have q127834 : ¬f 24 → f 27 → ¬f 42 → ¬f 48 → f 84 → ¬f 88 → False := fun u24 u27 u42 u48 u84 u88 => q127833 u24 u27 u42 u48 u84 u88 (fun tmp => q127173 u27 u42 u48 tmp)
    have q127835 : ¬f 24 → f 27 → ¬f 42 → ¬f 48 → f 84 → False := fun u24 u27 u42 u48 u84 => q127834 u24 u27 u42 u48 u84 (fun tmp => q127363 u27 u42 u48 tmp)
    have q127836 : ¬f 24 → f 27 → ¬f 42 → ¬f 48 → False := fun u24 u27 u42 u48 => q127688 u27 u42 u48 (fun tmp => q127835 u24 u27 u42 u48 tmp)
    have q127849 : ¬f 23 → f 119 → f 120 → False := fun u23 u119 u120 => q17255 u23 (fun tmp => q6632 tmp u119 u120)
    have q127850 : ¬f 23 → ¬f 56 → f 84 → ¬f 88 → ¬f 104 → f 112 → f 120 → False := fun u23 u56 u84 u88 u104 u112 u120 => q57128 u56 u84 u88 u104 u112 (fun tmp => q127849 u23 tmp u120) u120
    have q127851 : ¬f 23 → ¬f 56 → f 84 → ¬f 88 → ¬f 104 → f 112 → False := fun u23 u56 u84 u88 u104 u112 => q17318 u56 (fun tmp => q127850 u23 u56 u84 u88 u104 u112 tmp)
    have q127852 : f 24 → f 32 → ¬f 56 → f 84 → ¬f 88 → ¬f 104 → f 112 → False := fun u24 u32 u56 u84 u88 u104 u112 => q127851 (fun tmp => q1336 tmp u24 u32) u56 u84 u88 u104 u112
    have q127853 : f 24 → f 32 → f 84 → ¬f 88 → ¬f 104 → f 112 → False := fun u24 u32 u84 u88 u104 u112 => q127852 u24 u32 (fun tmp => q1358 u24 u32 tmp) u84 u88 u104 u112
    have q127854 : f 27 → f 32 → ¬f 42 → ¬f 48 → f 84 → ¬f 88 → ¬f 104 → f 112 → False := fun u27 u32 u42 u48 u84 u88 u104 u112 => q127836 (fun tmp => q127853 tmp u32 u84 u88 u104 u112) u27 u42 u48
    have q127855 : f 27 → f 32 → ¬f 42 → ¬f 48 → ¬f 88 → ¬f 104 → f 112 → False := fun u27 u32 u42 u48 u88 u104 u112 => q127688 u27 u42 u48 (fun tmp => q127854 u27 u32 u42 u48 tmp u88 u104 u112)
    have q127856 : f 27 → f 32 → ¬f 42 → ¬f 48 → ¬f 104 → f 112 → False := fun u27 u32 u42 u48 u104 u112 => q127855 u27 u32 u42 u48 (fun tmp => q127363 u27 u42 u48 tmp) u104 u112
    have q127857 : f 27 → ¬f 42 → ¬f 48 → ¬f 96 → ¬f 104 → f 112 → False := fun u27 u42 u48 u96 u104 u112 => q17294 (fun tmp => q127856 u27 tmp u42 u48 u104 u112) u96
    have q127858 : f 27 → ¬f 42 → ¬f 48 → ¬f 104 → f 112 → False := fun u27 u42 u48 u104 u112 => q127857 u27 u42 u48 (fun tmp => q127173 u27 u42 u48 tmp) u104 u112
    have q127859 : f 27 → ¬f 42 → ¬f 48 → f 112 → False := fun u27 u42 u48 u112 => q127858 u27 u42 u48 (fun tmp => q126176 u27 u42 u48 tmp) u112
    have q127865 : f 27 → ¬f 42 → ¬f 48 → False := fun u27 u42 u48 => q17316 u48 (fun tmp => q127859 u27 u42 u48 tmp)
    have q128642 : ¬f 39 → f 47 → f 48 → f 120 → False := fun u39 u47 u48 u120 => q120609 u39 (fun tmp => q2827 u47 u48 tmp) u120
    have q128643 : f 47 → f 48 → f 120 → False := fun u47 u48 u120 => q128642 (fun tmp => q2824 tmp u47 u48) u47 u48 u120
    have q128645 : ¬f 16 → ¬f 46 → f 48 → ¬f 112 → f 120 → False := fun u16 u46 u48 u112 u120 => q2926 u16 u46 (fun tmp => q128643 tmp u48 u120) u48 u112
    have q129334 : ¬f 42 → f 106 → ¬f 108 → f 112 → ¬f 122 → f 126 → False := fun u42 u106 u108 u112 u122 u126 => q6087 u42 u106 u108 (fun tmp => q6241 u106 tmp u112 u126) u122
    have q129335 : ¬f 42 → f 106 → ¬f 108 → f 112 → f 126 → False := fun u42 u106 u108 u112 u126 => q129334 u42 u106 u108 u112 (fun tmp => q6768 u106 tmp u126) u126
    have q129338 : ¬f 42 → ¬f 108 → f 112 → f 126 → False := fun u42 u108 u112 u126 => q17312 u42 (fun tmp => q129335 u42 tmp u108 u112 u126)
    have q130348 : ¬f 42 → f 74 → ¬f 90 → f 106 → ¬f 108 → ¬f 122 → False := fun u42 u74 u90 u106 u108 u122 => q6087 u42 u106 u108 (fun tmp => q117369 u74 u90 u106 tmp) u122
    have q130349 : ¬f 42 → ¬f 90 → f 106 → ¬f 108 → ¬f 122 → False := fun u42 u90 u106 u108 u122 => q6084 u42 (fun tmp => q130348 u42 tmp u90 u106 u108 u122) u106 u108 u122
    have q130352 : ¬f 42 → ¬f 90 → ¬f 108 → ¬f 122 → False := fun u42 u90 u108 u122 => q17312 u42 (fun tmp => q130349 u42 u90 tmp u108 u122)
    have q130712 : ¬f 16 → f 27 → False := fun u16 u27 => q669 (fun tmp => q588 tmp u27) u16
    have q130714 : f 27 → f 48 → False := fun u27 u48 => q130712 (fun tmp => q879 tmp u48) u27
    have q130722 : f 27 → ¬f 42 → False := fun u27 u42 => q127865 u27 u42 (fun tmp => q130714 u27 tmp)
    have q133984 : ¬f 38 → f 86 → f 102 → ¬f 110 → f 112 → False := fun u38 u86 u102 u110 u112 => q117182 u38 (fun tmp => q4404 tmp u86 u102) u110 u112
    have q133985 : ¬f 38 → f 86 → ¬f 110 → f 112 → False := fun u38 u86 u110 u112 => q17308 u38 (fun tmp => q133984 u38 u86 tmp u110 u112)
    have q133986 : ¬f 22 → ¬f 38 → ¬f 110 → f 112 → False := fun u22 u38 u110 u112 => q17240 u22 (fun tmp => q133985 u38 tmp u110 u112)
    have q133987 : ¬f 22 → f 54 → f 56 → f 62 → ¬f 110 → f 112 → False := fun u22 u54 u56 u62 u110 u112 => q133986 u22 (fun tmp => q3337 tmp u54 u56 u62) u110 u112
    have q133988 : f 54 → f 56 → f 62 → ¬f 110 → f 112 → False := fun u54 u56 u62 u110 u112 => q133987 (fun tmp => q3338 tmp u54 u56 u62) u54 u56 u62 u110 u112
    have q134983 : ¬f 38 → f 70 → f 102 → ¬f 110 → ¬f 118 → False := fun u38 u70 u102 u110 u118 => q5906 u38 u102 (fun tmp => q4502 u70 tmp) u110 u118
    have q134984 : ¬f 38 → f 102 → ¬f 110 → ¬f 118 → False := fun u38 u102 u110 u118 => q5902 u38 (fun tmp => q134983 u38 tmp u102 u110 u118) u102 u110 u118
    have q135013 : ¬f 38 → ¬f 110 → ¬f 118 → False := fun u38 u110 u118 => q17308 u38 (fun tmp => q134984 u38 tmp u110 u118)
    have q135014 : ¬f 38 → f 54 → f 56 → f 62 → ¬f 110 → False := fun u38 u54 u56 u62 u110 => q135013 u38 u110 (fun tmp => q3339 u54 u56 u62 tmp)
    have q135015 : f 54 → f 56 → f 62 → ¬f 110 → False := fun u54 u56 u62 u110 => q135014 (fun tmp => q3337 tmp u54 u56 u62) u54 u56 u62 u110
    have q140364 : f 54 → f 56 → f 62 → f 106 → f 112 → False := fun u54 u56 u62 u106 u112 => q133988 u54 u56 u62 (fun tmp => q116135 u54 u56 u106 tmp u112) u112
    have q147639 : ¬f 42 → ¬f 48 → ¬f 108 → f 126 → False := fun u42 u48 u108 u126 => q17316 u48 (fun tmp => q129338 u42 u108 tmp u126)
    have q147640 : ¬f 42 → ¬f 48 → ¬f 62 → ¬f 108 → False := fun u42 u48 u62 u108 => q17322 u62 (fun tmp => q147639 u42 u48 u108 tmp)
    have q147641 : f 32 → ¬f 42 → f 56 → ¬f 62 → f 64 → ¬f 108 → False := fun u32 u42 u56 u62 u64 u108 => q147640 u42 (fun tmp => q4079 u32 tmp u56 u64) u62 u108
    have q147642 : f 32 → ¬f 42 → f 56 → f 64 → ¬f 108 → False := fun u32 u42 u56 u64 u108 => q147641 u32 u42 u56 (fun tmp => q4068 u32 u56 tmp u64) u64 u108
    have q150143 : f 32 → ¬f 54 → f 56 → ¬f 64 → ¬f 120 → False := fun u32 u54 u56 u64 u120 => q3496 (fun tmp => q1358 tmp u32 u56) u54 u56 u64 u120
    have q150147 : f 32 → ¬f 54 → ¬f 64 → ¬f 120 → False := fun u32 u54 u64 u120 => q17318 (fun tmp => q150143 u32 u54 tmp u64 u120) u120
    have q150159 : ¬f 32 → f 91 → False := fun u32 u91 => q17294 u32 (fun tmp => q5416 u91 tmp)
    have q150160 : ¬f 54 → ¬f 64 → f 91 → ¬f 120 → False := fun u54 u64 u91 u120 => q150159 (fun tmp => q150147 tmp u54 u64 u120) u91
    have q150161 : f 56 → f 62 → ¬f 64 → f 91 → f 106 → f 112 → ¬f 120 → False := fun u56 u62 u64 u91 u106 u112 u120 => q150160 (fun tmp => q140364 tmp u56 u62 u106 u112) u64 u91 u120
    have q150162 : f 56 → ¬f 64 → f 91 → f 106 → f 112 → ¬f 120 → ¬f 126 → False := fun u56 u64 u91 u106 u112 u120 u126 => q17322 (fun tmp => q150161 u56 tmp u64 u91 u106 u112 u120) u126
    have q150164 : ¬f 42 → f 56 → ¬f 64 → f 91 → f 106 → ¬f 108 → f 112 → ¬f 120 → False := fun u42 u56 u64 u91 u106 u108 u112 u120 => q150162 u56 u64 u91 u106 u112 u120 (fun tmp => q129338 u42 u108 u112 tmp)
    have q150165 : ¬f 27 → ¬f 42 → f 56 → ¬f 64 → f 106 → ¬f 108 → f 112 → ¬f 120 → False := fun u27 u42 u56 u64 u106 u108 u112 u120 => q17282 u27 (fun tmp => q150164 u42 u56 u64 tmp u106 u108 u112 u120)
    have q150166 : ¬f 42 → f 56 → ¬f 64 → f 106 → ¬f 108 → f 112 → ¬f 120 → False := fun u42 u56 u64 u106 u108 u112 u120 => q150165 (fun tmp => q130722 tmp u42) u42 u56 u64 u106 u108 u112 u120
    have q150181 : ¬f 42 → f 56 → ¬f 64 → ¬f 108 → f 112 → ¬f 120 → False := fun u42 u56 u64 u108 u112 u120 => q17312 u42 (fun tmp => q150166 u42 u56 u64 tmp u108 u112 u120)
    have q150185 : ¬f 42 → ¬f 64 → ¬f 108 → f 112 → ¬f 120 → False := fun u42 u64 u108 u112 u120 => q17318 (fun tmp => q150181 u42 tmp u64 u108 u112 u120) u120
    have q150235 : ¬f 46 → f 48 → ¬f 64 → ¬f 112 → False := fun u46 u48 u64 u112 => q2922 (fun tmp => q879 tmp u48) u46 u48 u64 u112
    have q150236 : ¬f 46 → ¬f 64 → ¬f 112 → False := fun u46 u64 u112 => q17316 (fun tmp => q150235 u46 tmp u64 u112) u112
    have q150869 : f 48 → ¬f 64 → f 106 → f 110 → ¬f 112 → False := fun u48 u64 u106 u110 u112 => q150236 (fun tmp => q112864 tmp u48 u106 u110) u64 u112
    have q150875 : ¬f 42 → f 48 → ¬f 64 → f 110 → ¬f 112 → False := fun u42 u48 u64 u110 u112 => q17312 u42 (fun tmp => q150869 u48 u64 tmp u110 u112)
    have q150883 : ¬f 42 → ¬f 64 → f 110 → ¬f 112 → False := fun u42 u64 u110 u112 => q17316 (fun tmp => q150875 u42 tmp u64 u110 u112) u112
    have q150884 : ¬f 42 → ¬f 64 → ¬f 108 → f 110 → ¬f 120 → False := fun u42 u64 u108 u110 u120 => q150883 u42 u64 u110 (fun tmp => q150185 u42 u64 u108 tmp u120)
    have q150926 : f 32 → ¬f 54 → f 56 → ¬f 64 → ¬f 120 → False := fun u32 u54 u56 u64 u120 => q3496 (fun tmp => q1358 tmp u32 u56) u54 u56 u64 u120
    have q150946 : f 32 → f 56 → f 62 → ¬f 64 → ¬f 110 → ¬f 120 → False := fun u32 u56 u62 u64 u110 u120 => q150926 u32 (fun tmp => q135015 tmp u56 u62 u110) u56 u64 u120
    have q150947 : f 32 → f 56 → ¬f 64 → ¬f 110 → ¬f 120 → ¬f 126 → False := fun u32 u56 u64 u110 u120 u126 => q17322 (fun tmp => q150946 u32 u56 tmp u64 u110 u120) u126
    have q150948 : f 32 → f 56 → ¬f 64 → f 106 → ¬f 110 → ¬f 120 → f 122 → False := fun u32 u56 u64 u106 u110 u120 u122 => q150947 u32 u56 u64 u110 u120 (fun tmp => q6768 u106 u122 tmp)
    have q150949 : f 32 → ¬f 42 → f 56 → ¬f 64 → f 106 → ¬f 108 → ¬f 110 → ¬f 120 → False := fun u32 u42 u56 u64 u106 u108 u110 u120 => q6087 u42 u106 u108 u110 (fun tmp => q150948 u32 u56 u64 u106 u110 u120 tmp)
    have q150952 : f 32 → ¬f 42 → f 56 → ¬f 64 → ¬f 108 → ¬f 110 → ¬f 120 → False := fun u32 u42 u56 u64 u108 u110 u120 => q17312 u42 (fun tmp => q150949 u32 u42 u56 u64 tmp u108 u110 u120)
    have q150953 : f 32 → ¬f 42 → f 56 → ¬f 64 → ¬f 108 → ¬f 120 → False := fun u32 u42 u56 u64 u108 u120 => q150952 u32 u42 u56 u64 u108 (fun tmp => q150884 u42 u64 u108 tmp u120) u120
    have q150954 : f 32 → ¬f 42 → ¬f 64 → ¬f 108 → ¬f 120 → False := fun u32 u42 u64 u108 u120 => q17318 (fun tmp => q150953 u32 u42 tmp u64 u108 u120) u120
    have q151053 : ¬f 32 → f 91 → False := fun u32 u91 => q17294 u32 (fun tmp => q5416 u91 tmp)
    have q151054 : ¬f 42 → ¬f 64 → f 91 → ¬f 108 → ¬f 120 → False := fun u42 u64 u91 u108 u120 => q151053 (fun tmp => q150954 tmp u42 u64 u108 u120) u91
    have q151067 : ¬f 27 → ¬f 42 → ¬f 64 → ¬f 108 → ¬f 120 → False := fun u27 u42 u64 u108 u120 => q17282 u27 (fun tmp => q151054 u42 u64 tmp u108 u120)
    have q151068 : ¬f 42 → ¬f 64 → ¬f 108 → ¬f 120 → False := fun u42 u64 u108 u120 => q151067 (fun tmp => q130722 tmp u42) u42 u64 u108 u120
    have q151294 : ¬f 32 → f 91 → False := fun u32 u91 => q17294 u32 (fun tmp => q5416 u91 tmp)
    have q151295 : ¬f 42 → f 56 → f 64 → f 91 → ¬f 108 → False := fun u42 u56 u64 u91 u108 => q151294 (fun tmp => q147642 tmp u42 u56 u64 u108) u91
    have q151297 : ¬f 27 → ¬f 42 → f 56 → f 64 → ¬f 108 → False := fun u27 u42 u56 u64 u108 => q17282 u27 (fun tmp => q151295 u42 u56 u64 tmp u108)
    have q151298 : ¬f 42 → f 56 → f 64 → ¬f 108 → False := fun u42 u56 u64 u108 => q151297 (fun tmp => q130722 tmp u42) u42 u56 u64 u108
    have q151318 : ¬f 42 → f 56 → ¬f 108 → ¬f 120 → False := fun u42 u56 u108 u120 => q151068 u42 (fun tmp => q151298 u42 u56 tmp u108) u108 u120
    have q151329 : ¬f 42 → ¬f 108 → ¬f 120 → False := fun u42 u108 u120 => q17318 (fun tmp => q151318 u42 tmp u108 u120) u120
    have q152014 : ¬f 16 → f 48 → ¬f 64 → f 106 → f 110 → ¬f 112 → False := fun u16 u48 u64 u106 u110 u112 => q2922 u16 (fun tmp => q112864 tmp u48 u106 u110) u48 u64 u112
    have q152024 : f 48 → ¬f 64 → f 106 → f 110 → ¬f 112 → False := fun u48 u64 u106 u110 u112 => q152014 (fun tmp => q879 tmp u48) u48 u64 u106 u110 u112
    have q152025 : ¬f 64 → f 106 → f 110 → ¬f 112 → False := fun u64 u106 u110 u112 => q17316 (fun tmp => q152024 tmp u64 u106 u110 u112) u112
    have q152026 : ¬f 64 → f 106 → f 108 → f 110 → False := fun u64 u106 u108 u110 => q152025 u64 u106 u110 (fun tmp => q6153 u106 u108 tmp)
    have q152032 : ¬f 42 → ¬f 64 → f 108 → f 110 → False := fun u42 u64 u108 u110 => q17312 u42 (fun tmp => q152026 u64 tmp u108 u110)
    have q152033 : ¬f 42 → ¬f 64 → f 110 → ¬f 120 → False := fun u42 u64 u110 u120 => q151329 u42 (fun tmp => q152032 u42 u64 tmp u110) u120
    have q152345 : f 32 → ¬f 54 → f 56 → ¬f 64 → ¬f 120 → False := fun u32 u54 u56 u64 u120 => q3496 (fun tmp => q1358 tmp u32 u56) u54 u56 u64 u120
    have q152346 : f 32 → ¬f 54 → ¬f 64 → ¬f 120 → False := fun u32 u54 u64 u120 => q17318 (fun tmp => q152345 u32 u54 tmp u64 u120) u120
    have q152347 : f 74 → f 86 → ¬f 90 → f 94 → f 106 → f 126 → False := fun u74 u86 u90 u94 u106 u126 => q115764 u74 (fun tmp => q5528 tmp u86 u94 u126) u90 u106
    have q152348 : f 74 → f 86 → f 94 → f 106 → f 126 → False := fun u74 u86 u94 u106 u126 => q152347 u74 u86 (fun tmp => q5523 u86 tmp u94 u126) u94 u106 u126
    have q152364 : ¬f 62 → ¬f 94 → f 108 → ¬f 110 → ¬f 118 → ¬f 122 → f 126 → False := fun u62 u94 u108 u110 u118 u122 u126 => q6958 u62 u94 u110 u118 u122 u126 (fun tmp => q6866 u108 tmp)
    have q152365 : ¬f 62 → f 74 → f 86 → f 106 → f 108 → ¬f 110 → ¬f 118 → ¬f 122 → f 126 → False := fun u62 u74 u86 u106 u108 u110 u118 u122 u126 => q152364 u62 (fun tmp => q152348 u74 u86 tmp u106 u126) u108 u110 u118 u122 u126
    have q152366 : ¬f 22 → ¬f 62 → f 74 → f 106 → f 108 → ¬f 110 → ¬f 118 → ¬f 122 → f 126 → False := fun u22 u62 u74 u106 u108 u110 u118 u122 u126 => q17240 u22 (fun tmp => q152365 u62 u74 tmp u106 u108 u110 u118 u122 u126)
    have q152367 : f 38 → f 54 → f 56 → ¬f 62 → f 74 → f 106 → f 108 → ¬f 110 → ¬f 118 → ¬f 122 → f 126 → False := fun u38 u54 u56 u62 u74 u106 u108 u110 u118 u122 u126 => q152366 (fun tmp => q3340 tmp u38 u54 u56) u62 u74 u106 u108 u110 u118 u122 u126
    have q152368 : f 54 → f 56 → ¬f 62 → f 74 → f 106 → f 108 → ¬f 110 → ¬f 118 → ¬f 122 → f 126 → False := fun u54 u56 u62 u74 u106 u108 u110 u118 u122 u126 => q135013 (fun tmp => q152367 tmp u54 u56 u62 u74 u106 u108 u110 u118 u122 u126) u110 u118
    have q152369 : f 54 → f 56 → ¬f 62 → f 74 → f 106 → f 108 → ¬f 110 → ¬f 120 → ¬f 122 → f 126 → False := fun u54 u56 u62 u74 u106 u108 u110 u120 u122 u126 => q152368 u54 u56 u62 u74 u106 u108 u110 (fun tmp => q94881 u54 tmp u120 u126) u122 u126
    have q152370 : f 54 → f 56 → ¬f 62 → f 74 → f 106 → f 108 → ¬f 110 → ¬f 120 → ¬f 122 → False := fun u54 u56 u62 u74 u106 u108 u110 u120 u122 => q17322 u62 (fun tmp => q152369 u54 u56 u62 u74 u106 u108 u110 u120 u122 tmp)
    have q152371 : f 54 → f 56 → f 74 → f 106 → f 108 → ¬f 110 → ¬f 120 → ¬f 122 → False := fun u54 u56 u74 u106 u108 u110 u120 u122 => q152370 u54 u56 (fun tmp => q135015 u54 u56 tmp u110) u74 u106 u108 u110 u120 u122
    have q152372 : f 32 → f 56 → ¬f 64 → f 74 → f 106 → f 108 → ¬f 110 → ¬f 120 → ¬f 122 → False := fun u32 u56 u64 u74 u106 u108 u110 u120 u122 => q152346 u32 (fun tmp => q152371 tmp u56 u74 u106 u108 u110 u120 u122) u64 u120
    have q152378 : f 32 → ¬f 64 → f 74 → f 106 → f 108 → ¬f 110 → ¬f 120 → ¬f 122 → False := fun u32 u64 u74 u106 u108 u110 u120 u122 => q17318 (fun tmp => q152372 u32 tmp u64 u74 u106 u108 u110 u120 u122) u120
    have q152386 : f 32 → ¬f 42 → ¬f 64 → f 106 → f 108 → ¬f 110 → ¬f 120 → ¬f 122 → False := fun u32 u42 u64 u106 u108 u110 u120 u122 => q6083 u42 (fun tmp => q152378 u32 u64 tmp u106 u108 u110 u120 u122) u106 u110 u122
    have q152387 : f 32 → ¬f 42 → ¬f 64 → f 106 → f 108 → ¬f 120 → ¬f 122 → False := fun u32 u42 u64 u106 u108 u120 u122 => q152386 u32 u42 u64 u106 u108 (fun tmp => q152033 u42 u64 tmp u120) u120 u122
    have q152389 : f 32 → ¬f 42 → ¬f 64 → f 106 → f 108 → ¬f 120 → False := fun u32 u42 u64 u106 u108 u120 => q152387 u32 u42 u64 u106 u108 u120 (fun tmp => q6090 u106 u108 tmp)
    have q152393 : f 32 → ¬f 42 → ¬f 64 → f 106 → ¬f 120 → False := fun u32 u42 u64 u106 u120 => q151329 u42 (fun tmp => q152389 u32 u42 u64 u106 tmp u120) u120
    have q152396 : f 32 → ¬f 42 → ¬f 64 → ¬f 120 → False := fun u32 u42 u64 u120 => q17312 u42 (fun tmp => q152393 u32 u42 u64 tmp u120)
    have q152407 : ¬f 32 → f 91 → False := fun u32 u91 => q17294 u32 (fun tmp => q5416 u91 tmp)
    have q152408 : ¬f 42 → ¬f 64 → f 91 → ¬f 120 → False := fun u42 u64 u91 u120 => q152407 (fun tmp => q152396 tmp u42 u64 u120) u91
    have q152419 : ¬f 27 → ¬f 42 → ¬f 64 → ¬f 120 → False := fun u27 u42 u64 u120 => q17282 u27 (fun tmp => q152408 u42 u64 tmp u120)
    have q152420 : ¬f 42 → ¬f 64 → ¬f 120 → False := fun u42 u64 u120 => q152419 (fun tmp => q130722 tmp u42) u42 u64 u120
    have q154967 : ¬f 32 → f 91 → False := fun u32 u91 => q17294 u32 (fun tmp => q5416 u91 tmp)
    have q154972 : f 48 → f 56 → f 64 → f 91 → False := fun u48 u56 u64 u91 => q154967 (fun tmp => q4079 tmp u48 u56 u64) u91
    have q154980 : ¬f 27 → f 48 → f 56 → f 64 → False := fun u27 u48 u56 u64 => q17282 u27 (fun tmp => q154972 u48 u56 u64 tmp)
    have q154981 : ¬f 42 → f 48 → f 56 → f 64 → False := fun u42 u48 u56 u64 => q154980 (fun tmp => q130722 tmp u42) u48 u56 u64
    have q154982 : ¬f 42 → f 48 → f 64 → ¬f 120 → False := fun u42 u48 u64 u120 => q17318 (fun tmp => q154981 u42 u48 tmp u64) u120
    have q154984 : ¬f 42 → f 48 → ¬f 120 → False := fun u42 u48 u120 => q152420 u42 (fun tmp => q154982 u42 u48 tmp u120) u120
    have q155022 : ¬f 48 → f 106 → f 108 → False := fun u48 u106 u108 => q17316 u48 (fun tmp => q6153 u106 u108 tmp)
    have q155023 : ¬f 42 → f 106 → f 108 → ¬f 120 → False := fun u42 u106 u108 u120 => q155022 (fun tmp => q154984 u42 tmp u120) u106 u108
    have q155030 : ¬f 42 → f 106 → ¬f 120 → False := fun u42 u106 u120 => q151329 u42 (fun tmp => q155023 u42 u106 tmp u120) u120
    have q155032 : ¬f 42 → ¬f 120 → False := fun u42 u120 => q17312 u42 (fun tmp => q155030 u42 tmp u120)
    have q158321 : ¬f 16 → f 74 → f 106 → False := fun u16 u74 u106 => q668 (fun tmp => q115035 tmp u74 u106) u16
    have q158323 : ¬f 16 → ¬f 42 → f 106 → ¬f 110 → ¬f 122 → False := fun u16 u42 u106 u110 u122 => q6083 u42 (fun tmp => q158321 u16 tmp u106) u106 u110 u122
    have q158325 : ¬f 16 → ¬f 42 → f 106 → f 108 → ¬f 110 → False := fun u16 u42 u106 u108 u110 => q158323 u16 u42 u106 u110 (fun tmp => q6090 u106 u108 tmp)
    have q158328 : ¬f 16 → ¬f 42 → f 108 → ¬f 110 → False := fun u16 u42 u108 u110 => q17312 u42 (fun tmp => q158325 u16 u42 tmp u108 u110)
    have q161117 : f 47 → ¬f 48 → f 111 → False := fun u47 u48 u111 => q17316 u48 (fun tmp => q6281 u47 u111 tmp)
    have q166229 : ¬f 16 → ¬f 46 → ¬f 64 → ¬f 112 → False := fun u16 u46 u64 u112 => q17316 (fun tmp => q2922 u16 u46 tmp u64 u112) u112
    have q166231 : ¬f 16 → ¬f 46 → ¬f 64 → f 106 → f 108 → f 110 → False := fun u16 u46 u64 u106 u108 u110 => q166229 u16 u46 u64 (fun tmp => q6089 u106 u108 u110 tmp)
    have q166233 : ¬f 16 → ¬f 42 → ¬f 46 → ¬f 64 → f 108 → f 110 → False := fun u16 u42 u46 u64 u108 u110 => q17312 u42 (fun tmp => q166231 u16 u46 u64 tmp u108 u110)
    have q166241 : f 32 → ¬f 42 → ¬f 46 → ¬f 64 → f 108 → f 110 → False := fun u32 u42 u46 u64 u108 u110 => q166233 (fun tmp => q878 tmp u32) u42 u46 u64 u108 u110
    have q166249 : ¬f 42 → ¬f 46 → ¬f 64 → ¬f 96 → f 108 → f 110 → False := fun u42 u46 u64 u96 u108 u110 => q17294 (fun tmp => q166241 tmp u42 u46 u64 u108 u110) u96
    have q166250 : ¬f 42 → ¬f 46 → ¬f 64 → f 91 → f 108 → f 110 → False := fun u42 u46 u64 u91 u108 u110 => q166249 u42 u46 u64 (fun tmp => q5416 u91 tmp) u108 u110
    have q166252 : ¬f 27 → ¬f 42 → ¬f 46 → ¬f 64 → f 108 → f 110 → False := fun u27 u42 u46 u64 u108 u110 => q17282 u27 (fun tmp => q166250 u42 u46 u64 tmp u108 u110)
    have q166253 : ¬f 42 → ¬f 46 → ¬f 64 → f 108 → f 110 → False := fun u42 u46 u64 u108 u110 => q166252 (fun tmp => q130722 tmp u42) u42 u46 u64 u108 u110
    have q166261 : ¬f 16 → ¬f 24 → f 26 → f 32 → f 62 → ¬f 64 → ¬f 96 → False := fun u16 u24 u26 u32 u62 u64 u96 => q1842 u16 u24 (fun tmp => q1705 u26 tmp u32 u62) u32 u64 u96
    have q166262 : ¬f 16 → ¬f 24 → f 26 → f 32 → ¬f 64 → ¬f 96 → ¬f 126 → False := fun u16 u24 u26 u32 u64 u96 u126 => q17322 (fun tmp => q166261 u16 u24 u26 u32 tmp u64 u96) u126
    have q166265 : ¬f 16 → ¬f 24 → f 26 → f 32 → ¬f 64 → ¬f 96 → f 106 → f 110 → f 122 → False := fun u16 u24 u26 u32 u64 u96 u106 u110 u122 => q166262 u16 u24 u26 u32 u64 u96 (fun tmp => q6091 u106 u110 u122 tmp)
    have q166266 : ¬f 16 → ¬f 24 → f 26 → f 32 → ¬f 42 → ¬f 64 → ¬f 90 → ¬f 96 → f 106 → ¬f 108 → f 110 → False := fun u16 u24 u26 u32 u42 u64 u90 u96 u106 u108 u110 => q130352 u42 u90 u108 (fun tmp => q166265 u16 u24 u26 u32 u64 u96 u106 u110 tmp)
    have q166267 : ¬f 16 → ¬f 24 → f 26 → f 32 → ¬f 42 → ¬f 64 → ¬f 90 → ¬f 96 → ¬f 108 → f 110 → False := fun u16 u24 u26 u32 u42 u64 u90 u96 u108 u110 => q17312 u42 (fun tmp => q166266 u16 u24 u26 u32 u42 u64 u90 u96 tmp u108 u110)
    have q166271 : ¬f 16 → ¬f 24 → f 32 → ¬f 42 → ¬f 64 → ¬f 90 → ¬f 96 → ¬f 108 → f 110 → False := fun u16 u24 u32 u42 u64 u90 u96 u108 u110 => q17269 (fun tmp => q166267 u16 u24 tmp u32 u42 u64 u90 u96 u108 u110) u90
    have q166272 : ¬f 16 → ¬f 24 → f 32 → ¬f 42 → ¬f 64 → f 91 → ¬f 96 → ¬f 108 → f 110 → False := fun u16 u24 u32 u42 u64 u91 u96 u108 u110 => q166271 u16 u24 u32 u42 u64 (fun tmp => q5412 tmp u91) u96 u108 u110
    have q166273 : ¬f 24 → f 32 → ¬f 42 → ¬f 64 → f 91 → ¬f 96 → ¬f 108 → f 110 → False := fun u24 u32 u42 u64 u91 u96 u108 u110 => q166272 (fun tmp => q878 tmp u32) u24 u32 u42 u64 u91 u96 u108 u110
    have q166278 : f 20 → f 32 → ¬f 42 → ¬f 64 → f 91 → ¬f 96 → ¬f 108 → f 110 → False := fun u20 u32 u42 u64 u91 u96 u108 u110 => q166273 (fun tmp => q1352 u20 tmp u32) u32 u42 u64 u91 u96 u108 u110
    have q166279 : f 32 → ¬f 42 → ¬f 64 → ¬f 84 → f 91 → ¬f 96 → ¬f 108 → f 110 → False := fun u32 u42 u64 u84 u91 u96 u108 u110 => q17224 (fun tmp => q166278 tmp u32 u42 u64 u91 u96 u108 u110) u84
    have q166280 : f 32 → ¬f 42 → ¬f 64 → f 91 → ¬f 96 → ¬f 108 → f 110 → False := fun u32 u42 u64 u91 u96 u108 u110 => q166279 u32 u42 u64 (fun tmp => q5419 tmp u91) u91 u96 u108 u110
    have q166281 : ¬f 42 → ¬f 64 → f 91 → ¬f 96 → ¬f 108 → f 110 → False := fun u42 u64 u91 u96 u108 u110 => q17294 (fun tmp => q166280 tmp u42 u64 u91 u96 u108 u110) u96
    have q166282 : ¬f 42 → ¬f 64 → f 91 → ¬f 108 → f 110 → False := fun u42 u64 u91 u108 u110 => q166281 u42 u64 u91 (fun tmp => q5416 u91 tmp) u108 u110
    have q166284 : ¬f 27 → ¬f 42 → ¬f 64 → ¬f 108 → f 110 → False := fun u27 u42 u64 u108 u110 => q17282 u27 (fun tmp => q166282 u42 u64 tmp u108 u110)
    have q166285 : ¬f 42 → ¬f 64 → ¬f 108 → f 110 → False := fun u42 u64 u108 u110 => q166284 (fun tmp => q130722 tmp u42) u42 u64 u108 u110
    have q166310 : ¬f 42 → ¬f 46 → ¬f 64 → f 110 → False := fun u42 u46 u64 u110 => q166285 u42 u64 (fun tmp => q166253 u42 u46 u64 tmp u110) u110
    have q166332 : f 46 → f 106 → f 110 → ¬f 112 → False := fun u46 u106 u110 u112 => q17316 (fun tmp => q112864 u46 tmp u106 u110) u112
    have q166333 : f 46 → f 106 → f 110 → False := fun u46 u106 u110 => q166332 u46 u106 u110 (fun tmp => q6243 u46 u106 u110 tmp)
    have q166344 : ¬f 42 → ¬f 90 → ¬f 122 → f 128 → False := fun u42 u90 u122 u128 => q130352 u42 u90 (fun tmp => q6866 tmp u128) u122
    have q166345 : ¬f 42 → ¬f 90 → f 128 → False := fun u42 u90 u128 => q166344 u42 u90 (fun tmp => q6855 tmp u128) u128
    have q166346 : ¬f 42 → f 91 → f 128 → False := fun u42 u91 u128 => q166345 u42 (fun tmp => q5412 tmp u91) u128
    have q166349 : ¬f 27 → ¬f 42 → f 128 → False := fun u27 u42 u128 => q17282 u27 (fun tmp => q166346 u42 tmp u128)
    have q166350 : ¬f 42 → f 128 → False := fun u42 u128 => q166349 (fun tmp => q130722 tmp u42) u42 u128
    have q166359 : ¬f 42 → ¬f 64 → f 106 → f 110 → False := fun u42 u64 u106 u110 => q166310 u42 (fun tmp => q166333 tmp u106 u110) u64 u110
    have q166360 : ¬f 42 → ¬f 64 → f 110 → False := fun u42 u64 u110 => q17312 u42 (fun tmp => q166359 u42 u64 tmp u110)
    have q167547 : ¬f 16 → ¬f 46 → ¬f 112 → f 120 → False := fun u16 u46 u112 u120 => q17316 (fun tmp => q128645 u16 u46 tmp u112 u120) u112
    have q178166 : ¬f 42 → f 106 → f 112 → f 126 → False := fun u42 u106 u112 u126 => q129338 u42 (fun tmp => q6153 u106 tmp u112) u112 u126
    have q178167 : ¬f 42 → f 112 → f 126 → False := fun u42 u112 u126 => q17312 u42 (fun tmp => q178166 u42 tmp u112 u126)
    have q178983 : ¬f 27 → f 96 → False := fun u27 u96 => q17282 u27 (fun tmp => q5416 tmp u96)
    have q178984 : ¬f 42 → f 96 → False := fun u42 u96 => q178983 (fun tmp => q130722 tmp u42) u96
    have q182305 : ¬f 48 → ¬f 80 → ¬f 104 → f 106 → ¬f 110 → f 112 → ¬f 128 → False := fun u48 u80 u104 u106 u110 u112 u128 => q6346 u48 u80 u104 (fun tmp => q6153 u106 tmp u112) u110 u112 u128
    have q182306 : ¬f 48 → ¬f 80 → f 106 → ¬f 110 → f 112 → f 120 → ¬f 128 → False := fun u48 u80 u106 u110 u112 u120 u128 => q182305 u48 u80 (fun tmp => q5987 tmp u112 u120) u106 u110 u112 u128
    have q182307 : ¬f 48 → ¬f 80 → f 106 → ¬f 110 → f 120 → ¬f 128 → False := fun u48 u80 u106 u110 u120 u128 => q17316 u48 (fun tmp => q182306 u48 u80 u106 u110 tmp u120 u128)
    have q182308 : ¬f 42 → ¬f 48 → ¬f 80 → ¬f 110 → f 120 → ¬f 128 → False := fun u42 u48 u80 u110 u120 u128 => q17312 u42 (fun tmp => q182307 u48 u80 tmp u110 u120 u128)
    have q182309 : ¬f 42 → ¬f 48 → ¬f 80 → ¬f 110 → ¬f 128 → False := fun u42 u48 u80 u110 u128 => q155032 u42 (fun tmp => q182308 u42 u48 u80 u110 tmp u128)
    have q183001 : ¬f 10 → ¬f 42 → ¬f 80 → ¬f 110 → ¬f 128 → False := fun u10 u42 u80 u110 u128 => q182309 u42 (fun tmp => q117215 u10 tmp) u80 u110 u128
    have q183003 : ¬f 10 → ¬f 42 → f 74 → f 78 → ¬f 110 → ¬f 128 → False := fun u10 u42 u74 u78 u110 u128 => q183001 u10 u42 (fun tmp => q4764 u74 u78 tmp) u110 u128
    have q183005 : ¬f 42 → f 74 → f 78 → f 106 → ¬f 110 → ¬f 128 → False := fun u42 u74 u78 u106 u110 u128 => q183003 (fun tmp => q115035 tmp u74 u106) u42 u74 u78 u110 u128
    have q183007 : ¬f 42 → f 74 → f 106 → ¬f 108 → ¬f 110 → ¬f 128 → False := fun u42 u74 u106 u108 u110 u128 => q116232 u42 (fun tmp => q183005 u42 u74 tmp u106 u110 u128) u108 u110
    have q183009 : ¬f 42 → f 106 → ¬f 108 → ¬f 110 → ¬f 128 → False := fun u42 u106 u108 u110 u128 => q6086 u42 (fun tmp => q183007 u42 tmp u106 u108 u110 u128) u106 u108 u110
    have q183013 : ¬f 42 → ¬f 108 → ¬f 110 → ¬f 128 → False := fun u42 u108 u110 u128 => q17312 u42 (fun tmp => q183009 u42 tmp u108 u110 u128)
    have q183016 : ¬f 42 → ¬f 64 → ¬f 108 → ¬f 128 → False := fun u42 u64 u108 u128 => q183013 u42 u108 (fun tmp => q166360 u42 u64 tmp) u128
    have q183077 : ¬f 16 → ¬f 42 → ¬f 64 → ¬f 110 → ¬f 128 → False := fun u16 u42 u64 u110 u128 => q183016 u42 u64 (fun tmp => q158328 u16 u42 tmp u110) u128
    have q183080 : f 32 → ¬f 42 → ¬f 64 → ¬f 110 → ¬f 128 → False := fun u32 u42 u64 u110 u128 => q183077 (fun tmp => q878 tmp u32) u42 u64 u110 u128
    have q183085 : f 32 → ¬f 42 → ¬f 64 → ¬f 128 → False := fun u32 u42 u64 u128 => q183080 u32 u42 u64 (fun tmp => q166360 u42 u64 tmp) u128
    have q183086 : ¬f 42 → ¬f 64 → ¬f 96 → ¬f 128 → False := fun u42 u64 u96 u128 => q17294 (fun tmp => q183085 tmp u42 u64 u128) u96
    have q183087 : ¬f 42 → ¬f 64 → ¬f 128 → False := fun u42 u64 u128 => q183086 u42 u64 (fun tmp => q178984 u42 tmp) u128
    have q183289 : ¬f 42 → ¬f 64 → False := fun u42 u64 => q183087 u42 u64 (fun tmp => q166350 u42 tmp)
    have q183669 : ¬f 39 → f 103 → f 112 → f 120 → False := fun u39 u103 u112 u120 => q120608 u39 u103 (fun tmp => q6277 u103 tmp u112) u120
    have q183670 : ¬f 39 → f 112 → f 120 → False := fun u39 u112 u120 => q17310 u39 (fun tmp => q183669 u39 tmp u112 u120)
    have q186188 : ¬f 42 → ¬f 74 → f 106 → ¬f 108 → f 116 → False := fun u42 u74 u106 u108 u116 => q6084 u42 u74 u106 u108 (fun tmp => q6858 u116 tmp)
    have q186190 : f 10 → ¬f 42 → f 106 → ¬f 108 → f 116 → False := fun u10 u42 u106 u108 u116 => q186188 u42 (fun tmp => q115035 u10 tmp u106) u106 u108 u116
    have q186193 : ¬f 16 → ¬f 42 → f 106 → ¬f 108 → f 116 → False := fun u16 u42 u106 u108 u116 => q668 (fun tmp => q186190 tmp u42 u106 u108 u116) u16
    have q186210 : f 32 → ¬f 42 → f 106 → ¬f 108 → f 116 → False := fun u32 u42 u106 u108 u116 => q186193 (fun tmp => q878 tmp u32) u42 u106 u108 u116
    have q186222 : f 32 → ¬f 42 → f 106 → f 112 → f 116 → False := fun u32 u42 u106 u112 u116 => q186210 u32 u42 u106 (fun tmp => q6153 u106 tmp u112) u116
    have q186223 : f 32 → ¬f 42 → f 112 → f 116 → False := fun u32 u42 u112 u116 => q17312 u42 (fun tmp => q186222 u32 u42 tmp u112 u116)
    have q186237 : ¬f 7 → f 39 → ¬f 48 → ¬f 55 → ¬f 103 → f 111 → False := fun u7 u39 u48 u55 u103 u111 => q2312 u7 u39 (fun tmp => q161117 tmp u48 u111) u55 u103
    have q186239 : ¬f 7 → f 39 → ¬f 48 → ¬f 55 → ¬f 80 → ¬f 103 → ¬f 104 → ¬f 108 → f 112 → ¬f 128 → False := fun u7 u39 u48 u55 u80 u103 u104 u108 u112 u128 => q6347 u48 u80 u104 u108 (fun tmp => q186237 u7 u39 u48 u55 u103 tmp) u112 u128
    have q186249 : ¬f 7 → f 39 → ¬f 48 → ¬f 55 → ¬f 80 → ¬f 103 → ¬f 108 → f 112 → f 120 → ¬f 128 → False := fun u7 u39 u48 u55 u80 u103 u108 u112 u120 u128 => q186239 u7 u39 u48 u55 u80 u103 (fun tmp => q5987 tmp u112 u120) u108 u112 u128
    have q186250 : ¬f 7 → f 39 → ¬f 48 → ¬f 55 → ¬f 80 → ¬f 108 → f 112 → f 119 → f 120 → ¬f 128 → False := fun u7 u39 u48 u55 u80 u108 u112 u119 u120 u128 => q186249 u7 u39 u48 u55 u80 (fun tmp => q6631 tmp u119 u120) u108 u112 u120 u128
    have q186251 : ¬f 7 → f 39 → ¬f 48 → ¬f 80 → ¬f 108 → f 112 → f 119 → f 120 → ¬f 128 → False := fun u7 u39 u48 u80 u108 u112 u119 u120 u128 => q186250 u7 u39 u48 (fun tmp => q6633 tmp u119 u120) u80 u108 u112 u119 u120 u128
    have q186252 : f 23 → f 39 → ¬f 48 → ¬f 80 → ¬f 108 → f 112 → f 119 → f 120 → ¬f 128 → False := fun u23 u39 u48 u80 u108 u112 u119 u120 u128 => q186251 (fun tmp => q365 tmp u23 u39) u39 u48 u80 u108 u112 u119 u120 u128
    have q186253 : f 39 → ¬f 48 → ¬f 80 → ¬f 87 → ¬f 108 → f 112 → f 119 → f 120 → ¬f 128 → False := fun u39 u48 u80 u87 u108 u112 u119 u120 u128 => q17255 (fun tmp => q186252 tmp u39 u48 u80 u108 u112 u119 u120 u128) u87
    have q186254 : f 39 → ¬f 48 → ¬f 80 → ¬f 108 → f 112 → f 119 → f 120 → ¬f 128 → False := fun u39 u48 u80 u108 u112 u119 u120 u128 => q186253 u39 u48 u80 (fun tmp => q6632 tmp u119 u120) u108 u112 u119 u120 u128
    have q186255 : ¬f 48 → ¬f 80 → ¬f 108 → f 112 → f 119 → f 120 → ¬f 128 → False := fun u48 u80 u108 u112 u119 u120 u128 => q183670 (fun tmp => q186254 tmp u48 u80 u108 u112 u119 u120 u128) u112 u120
    have q186256 : ¬f 42 → ¬f 48 → ¬f 80 → ¬f 108 → f 112 → f 119 → ¬f 128 → False := fun u42 u48 u80 u108 u112 u119 u128 => q155032 u42 (fun tmp => q186255 u48 u80 u108 u112 u119 tmp u128)
    have q186262 : ¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → f 62 → f 93 → f 125 → ¬f 126 → False := fun u30 u46 u54 u58 u62 u93 u125 u126 => q3937 u30 u46 u54 u58 (fun tmp => q6904 tmp u93 u125) u62 u126
    have q186264 : ¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → f 62 → ¬f 63 → f 93 → ¬f 95 → ¬f 111 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u30 u46 u54 u58 u62 u63 u93 u95 u111 u123 u126 u128 => q7003 u63 u95 u111 u123 (fun tmp => q186262 u30 u46 u54 u58 u62 u93 tmp u126) u128
    have q186265 : ¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → f 62 → ¬f 63 → f 91 → f 93 → ¬f 111 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u30 u46 u54 u58 u62 u63 u91 u93 u111 u123 u126 u128 => q186264 u30 u46 u54 u58 u62 u63 u93 (fun tmp => q5557 u91 u93 tmp) u111 u123 u126 u128
    have q186266 : ¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → f 62 → ¬f 63 → ¬f 78 → ¬f 79 → f 91 → ¬f 109 → ¬f 111 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u30 u46 u54 u58 u62 u63 u78 u79 u91 u109 u111 u123 u126 u128 => q4757 u78 u79 (fun tmp => q186265 u30 u46 u54 u58 u62 u63 u91 tmp u111 u123 u126 u128) u109
    have q186267 : ¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → f 62 → ¬f 63 → ¬f 78 → ¬f 79 → f 80 → f 91 → ¬f 109 → f 110 → f 112 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u30 u46 u54 u58 u62 u63 u78 u79 u80 u91 u109 u110 u112 u123 u126 u128 => q186266 u30 u46 u54 u58 u62 u63 u78 u79 u91 u109 (fun tmp => q6314 u80 u110 tmp u112) u123 u126 u128
    have q186268 : ¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → f 62 → ¬f 63 → ¬f 78 → f 80 → f 91 → ¬f 109 → f 110 → f 112 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u30 u46 u54 u58 u62 u63 u78 u80 u91 u109 u110 u112 u123 u126 u128 => q186267 u30 u46 u54 u58 u62 u63 u78 (fun tmp => q4864 tmp u80 u112) u80 u91 u109 u110 u112 u123 u126 u128
    have q186270 : ¬f 30 → ¬f 42 → ¬f 46 → ¬f 48 → ¬f 54 → ¬f 58 → f 62 → ¬f 63 → ¬f 78 → f 91 → ¬f 108 → ¬f 109 → f 110 → f 112 → f 119 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u30 u42 u46 u48 u54 u58 u62 u63 u78 u91 u108 u109 u110 u112 u119 u123 u126 u128 => q186256 u42 u48 (fun tmp => q186268 u30 u46 u54 u58 u62 u63 u78 tmp u91 u109 u110 u112 u123 u126 u128) u108 u112 u119 u128
    have q186274 : ¬f 30 → ¬f 42 → ¬f 46 → ¬f 48 → ¬f 58 → f 62 → ¬f 63 → ¬f 78 → f 91 → ¬f 108 → ¬f 109 → f 110 → f 112 → f 118 → f 119 → f 120 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u30 u42 u46 u48 u58 u62 u63 u78 u91 u108 u109 u110 u112 u118 u119 u120 u123 u126 u128 => q186270 u30 u42 u46 u48 (fun tmp => q118208 tmp u62 u118 u120) u58 u62 u63 u78 u91 u108 u109 u110 u112 u119 u123 u126 u128
    have q186276 : ¬f 30 → ¬f 42 → ¬f 46 → ¬f 48 → ¬f 56 → ¬f 58 → f 62 → ¬f 63 → ¬f 78 → ¬f 88 → f 91 → ¬f 104 → ¬f 108 → ¬f 109 → f 110 → f 112 → ¬f 116 → f 119 → f 120 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u30 u42 u46 u48 u56 u58 u62 u63 u78 u88 u91 u104 u108 u109 u110 u112 u116 u119 u120 u123 u126 u128 => q6700 u56 u88 u104 u116 (fun tmp => q186274 u30 u42 u46 u48 u58 u62 u63 u78 u91 u108 u109 u110 u112 tmp u119 u120 u123 u126 u128) u120 u128
    have q186277 : ¬f 30 → ¬f 42 → ¬f 46 → ¬f 48 → ¬f 56 → ¬f 58 → f 62 → ¬f 63 → ¬f 78 → ¬f 88 → f 91 → ¬f 104 → ¬f 108 → ¬f 109 → f 110 → f 112 → ¬f 116 → f 120 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u30 u42 u46 u48 u56 u58 u62 u63 u78 u88 u91 u104 u108 u109 u110 u112 u116 u120 u123 u126 u128 => q6701 u56 u88 u104 u116 (fun tmp => q186276 u30 u42 u46 u48 u56 u58 u62 u63 u78 u88 u91 u104 u108 u109 u110 u112 u116 tmp u120 u123 u126 u128) u120 u128
    have q186282 : ¬f 27 → ¬f 30 → ¬f 42 → ¬f 46 → ¬f 48 → ¬f 56 → ¬f 58 → f 62 → ¬f 63 → ¬f 78 → ¬f 88 → ¬f 104 → ¬f 108 → ¬f 109 → f 110 → f 112 → ¬f 116 → f 120 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u27 u30 u42 u46 u48 u56 u58 u62 u63 u78 u88 u104 u108 u109 u110 u112 u116 u120 u123 u126 u128 => q17282 u27 (fun tmp => q186277 u30 u42 u46 u48 u56 u58 u62 u63 u78 u88 tmp u104 u108 u109 u110 u112 u116 u120 u123 u126 u128)
    have q186283 : ¬f 30 → ¬f 42 → ¬f 46 → ¬f 48 → ¬f 56 → ¬f 58 → f 62 → ¬f 63 → ¬f 78 → ¬f 88 → ¬f 104 → ¬f 108 → ¬f 109 → f 110 → f 112 → ¬f 116 → f 120 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u30 u42 u46 u48 u56 u58 u62 u63 u78 u88 u104 u108 u109 u110 u112 u116 u120 u123 u126 u128 => q186282 (fun tmp => q130722 tmp u42) u30 u42 u46 u48 u56 u58 u62 u63 u78 u88 u104 u108 u109 u110 u112 u116 u120 u123 u126 u128
    have q186287 : ¬f 30 → ¬f 42 → ¬f 46 → ¬f 48 → ¬f 56 → ¬f 58 → f 62 → ¬f 63 → ¬f 78 → ¬f 88 → ¬f 108 → ¬f 109 → f 110 → f 112 → ¬f 116 → f 120 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u30 u42 u46 u48 u56 u58 u62 u63 u78 u88 u108 u109 u110 u112 u116 u120 u123 u126 u128 => q186283 u30 u42 u46 u48 u56 u58 u62 u63 u78 u88 (fun tmp => q5987 tmp u112 u120) u108 u109 u110 u112 u116 u120 u123 u126 u128
    have q186289 : ¬f 30 → ¬f 42 → ¬f 46 → ¬f 48 → ¬f 56 → ¬f 58 → f 62 → ¬f 63 → ¬f 78 → ¬f 88 → ¬f 108 → ¬f 109 → f 110 → f 112 → ¬f 116 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u30 u42 u46 u48 u56 u58 u62 u63 u78 u88 u108 u109 u110 u112 u116 u123 u126 u128 => q155032 u42 (fun tmp => q186287 u30 u42 u46 u48 u56 u58 u62 u63 u78 u88 u108 u109 u110 u112 u116 tmp u123 u126 u128)
    have q186290 : ¬f 30 → ¬f 42 → ¬f 46 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 63 → ¬f 78 → ¬f 88 → ¬f 108 → ¬f 109 → f 110 → f 112 → ¬f 116 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u30 u42 u46 u48 u56 u58 u63 u78 u88 u108 u109 u110 u112 u116 u123 u126 u128 => q17322 (fun tmp => q186289 u30 u42 u46 u48 u56 u58 tmp u63 u78 u88 u108 u109 u110 u112 u116 u123 u126 u128) u126
    have q186291 : ¬f 30 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 63 → ¬f 78 → ¬f 88 → f 106 → ¬f 108 → ¬f 109 → f 110 → f 112 → ¬f 116 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u30 u42 u48 u56 u58 u63 u78 u88 u106 u108 u109 u110 u112 u116 u123 u126 u128 => q186290 u30 u42 (fun tmp => q166333 tmp u106 u110) u48 u56 u58 u63 u78 u88 u108 u109 u110 u112 u116 u123 u126 u128
    have q186292 : ¬f 30 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 63 → ¬f 88 → f 106 → ¬f 108 → ¬f 109 → f 110 → f 112 → ¬f 116 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u30 u42 u48 u56 u58 u63 u88 u106 u108 u109 u110 u112 u116 u123 u126 u128 => q186291 u30 u42 u48 u56 u58 u63 (fun tmp => q6242 tmp u106 u110 u112) u88 u106 u108 u109 u110 u112 u116 u123 u126 u128
    have q186293 : ¬f 30 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 63 → ¬f 88 → f 106 → ¬f 108 → f 110 → f 112 → ¬f 116 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u30 u42 u48 u56 u58 u63 u88 u106 u108 u110 u112 u116 u123 u126 u128 => q186292 u30 u42 u48 u56 u58 u63 u88 u106 u108 (fun tmp => q6225 u106 tmp u110 u112) u110 u112 u116 u123 u126 u128
    have q186296 : ¬f 30 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 63 → ¬f 88 → ¬f 108 → f 110 → f 112 → ¬f 116 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u30 u42 u48 u56 u58 u63 u88 u108 u110 u112 u116 u123 u126 u128 => q17312 u42 (fun tmp => q186293 u30 u42 u48 u56 u58 u63 u88 tmp u108 u110 u112 u116 u123 u126 u128)
    have q186304 : ¬f 7 → ¬f 16 → f 22 → ¬f 24 → f 38 → False := fun u7 u16 u22 u24 u38 => q449 (fun tmp => q321 tmp u22 u38) u7 u16 u24
    have q186305 : ¬f 16 → f 22 → f 23 → ¬f 24 → f 38 → f 39 → False := fun u16 u22 u23 u24 u38 u39 => q186304 (fun tmp => q365 tmp u23 u39) u16 u22 u24 u38
    have q186306 : ¬f 16 → f 23 → ¬f 24 → f 38 → f 39 → ¬f 86 → False := fun u16 u23 u24 u38 u39 u86 => q17240 (fun tmp => q186305 u16 tmp u23 u24 u38 u39) u86
    have q186307 : ¬f 16 → ¬f 24 → f 38 → f 39 → ¬f 86 → ¬f 87 → False := fun u16 u24 u38 u39 u86 u87 => q17255 (fun tmp => q186306 u16 tmp u24 u38 u39 u86) u87
    have q186308 : ¬f 16 → ¬f 24 → f 38 → f 39 → ¬f 87 → f 88 → f 120 → False := fun u16 u24 u38 u39 u87 u88 u120 => q186307 u16 u24 u38 u39 (fun tmp => q5250 tmp u88 u120) u87
    have q186309 : ¬f 16 → ¬f 24 → f 38 → f 39 → f 88 → f 120 → False := fun u16 u24 u38 u39 u88 u120 => q186308 u16 u24 u38 u39 (fun tmp => q5240 tmp u88 u120) u88 u120
    have q186310 : ¬f 16 → ¬f 24 → ¬f 30 → f 38 → f 39 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 63 → ¬f 108 → f 110 → f 112 → ¬f 116 → f 120 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u16 u24 u30 u38 u39 u42 u48 u56 u58 u63 u108 u110 u112 u116 u120 u123 u126 u128 => q186296 u30 u42 u48 u56 u58 u63 (fun tmp => q186309 u16 u24 u38 u39 tmp u120) u108 u110 u112 u116 u123 u126 u128
    have q186311 : ¬f 16 → f 20 → ¬f 30 → f 32 → f 38 → f 39 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 63 → ¬f 108 → f 110 → f 112 → ¬f 116 → f 120 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u16 u20 u30 u32 u38 u39 u42 u48 u56 u58 u63 u108 u110 u112 u116 u120 u123 u126 u128 => q186310 u16 (fun tmp => q1352 u20 tmp u32) u30 u38 u39 u42 u48 u56 u58 u63 u108 u110 u112 u116 u120 u123 u126 u128
    have q186314 : ¬f 16 → ¬f 30 → f 32 → f 38 → f 39 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 63 → ¬f 84 → ¬f 108 → f 110 → f 112 → ¬f 116 → f 120 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u16 u30 u32 u38 u39 u42 u48 u56 u58 u63 u84 u108 u110 u112 u116 u120 u123 u126 u128 => q17224 (fun tmp => q186311 u16 tmp u30 u32 u38 u39 u42 u48 u56 u58 u63 u108 u110 u112 u116 u120 u123 u126 u128) u84
    have q186315 : ¬f 16 → ¬f 30 → f 32 → f 38 → f 39 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 63 → ¬f 84 → f 106 → ¬f 108 → f 110 → f 112 → ¬f 116 → f 120 → f 122 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u16 u30 u32 u38 u39 u42 u48 u56 u63 u84 u106 u108 u110 u112 u116 u120 u122 u123 u126 u128 => q186314 u16 u30 u32 u38 u39 u42 u48 u56 (fun tmp => q6775 tmp u106 u122) u63 u84 u108 u110 u112 u116 u120 u123 u126 u128
    have q186317 : ¬f 16 → ¬f 30 → f 32 → f 38 → f 39 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 63 → f 91 → f 106 → ¬f 108 → f 110 → f 112 → ¬f 116 → f 120 → f 122 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u16 u30 u32 u38 u39 u42 u48 u56 u63 u91 u106 u108 u110 u112 u116 u120 u122 u123 u126 u128 => q186315 u16 u30 u32 u38 u39 u42 u48 u56 u63 (fun tmp => q5419 tmp u91) u106 u108 u110 u112 u116 u120 u122 u123 u126 u128
    have q186318 : ¬f 16 → ¬f 30 → f 32 → f 38 → f 39 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 60 → ¬f 63 → f 91 → f 106 → ¬f 108 → f 110 → f 112 → ¬f 116 → f 120 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u16 u30 u32 u38 u39 u42 u48 u56 u60 u63 u91 u106 u108 u110 u112 u116 u120 u123 u126 u128 => q6878 u60 u108 u116 (fun tmp => q186317 u16 u30 u32 u38 u39 u42 u48 u56 u63 u91 u106 u108 u110 u112 u116 u120 tmp u123 u126 u128) u123 u128
    have q186320 : ¬f 16 → ¬f 30 → f 32 → f 38 → f 39 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 60 → ¬f 63 → f 91 → f 106 → ¬f 108 → f 110 → f 112 → f 120 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u16 u30 u32 u38 u39 u42 u48 u56 u60 u63 u91 u106 u108 u110 u112 u120 u123 u126 u128 => q186318 u16 u30 u32 u38 u39 u42 u48 u56 u60 u63 u91 u106 u108 u110 u112 (fun tmp => q186223 u32 u42 u112 tmp) u120 u123 u126 u128
    have q186322 : ¬f 16 → ¬f 30 → f 32 → f 39 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 60 → ¬f 63 → f 91 → ¬f 102 → f 106 → ¬f 108 → f 110 → f 112 → f 120 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u16 u30 u32 u39 u42 u48 u56 u60 u63 u91 u102 u106 u108 u110 u112 u120 u123 u126 u128 => q17308 (fun tmp => q186320 u16 u30 u32 tmp u39 u42 u48 u56 u60 u63 u91 u106 u108 u110 u112 u120 u123 u126 u128) u102
    have q186323 : ¬f 16 → ¬f 30 → f 32 → f 39 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 60 → ¬f 63 → f 91 → f 106 → ¬f 108 → f 110 → f 112 → f 120 → ¬f 123 → ¬f 126 → ¬f 128 → False := fun u16 u30 u32 u39 u42 u48 u56 u60 u63 u91 u106 u108 u110 u112 u120 u123 u126 u128 => q186322 u16 u30 u32 u39 u42 u48 u56 u60 u63 u91 (fun tmp => q6240 tmp u106 u110 u112) u106 u108 u110 u112 u120 u123 u126 u128
    have q186325 : ¬f 16 → ¬f 30 → f 32 → f 39 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 60 → ¬f 63 → f 64 → f 91 → f 106 → ¬f 108 → f 110 → f 112 → f 120 → ¬f 123 → ¬f 126 → False := fun u16 u30 u32 u39 u42 u48 u56 u60 u63 u64 u91 u106 u108 u110 u112 u120 u123 u126 => q186323 u16 u30 u32 u39 u42 u48 u56 u60 u63 u91 u106 u108 u110 u112 u120 u123 u126 (fun tmp => q7034 u64 u120 tmp)
    have q186326 : ¬f 16 → ¬f 30 → f 32 → f 39 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 60 → ¬f 63 → f 64 → f 91 → f 106 → ¬f 108 → f 110 → f 112 → f 120 → ¬f 126 → False := fun u16 u30 u32 u39 u42 u48 u56 u60 u63 u64 u91 u106 u108 u110 u112 u120 u126 => q186325 u16 u30 u32 u39 u42 u48 u56 u60 u63 u64 u91 u106 u108 u110 u112 u120 (fun tmp => q6802 u91 tmp) u126
    have q186327 : ¬f 16 → ¬f 27 → ¬f 30 → f 32 → f 39 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 60 → ¬f 63 → f 64 → f 106 → ¬f 108 → f 110 → f 112 → f 120 → ¬f 126 → False := fun u16 u27 u30 u32 u39 u42 u48 u56 u60 u63 u64 u106 u108 u110 u112 u120 u126 => q17282 u27 (fun tmp => q186326 u16 u30 u32 u39 u42 u48 u56 u60 u63 u64 tmp u106 u108 u110 u112 u120 u126)
    have q186328 : ¬f 16 → ¬f 30 → f 32 → f 39 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 60 → ¬f 63 → f 64 → f 106 → ¬f 108 → f 110 → f 112 → f 120 → ¬f 126 → False := fun u16 u30 u32 u39 u42 u48 u56 u60 u63 u64 u106 u108 u110 u112 u120 u126 => q186327 u16 (fun tmp => q130722 tmp u42) u30 u32 u39 u42 u48 u56 u60 u63 u64 u106 u108 u110 u112 u120 u126
    have q186329 : ¬f 30 → f 32 → f 39 → ¬f 42 → ¬f 48 → ¬f 56 → ¬f 60 → ¬f 63 → f 64 → f 106 → ¬f 108 → f 110 → f 112 → f 120 → ¬f 126 → False := fun u30 u32 u39 u42 u48 u56 u60 u63 u64 u106 u108 u110 u112 u120 u126 => q186328 (fun tmp => q878 tmp u32) u30 u32 u39 u42 u48 u56 u60 u63 u64 u106 u108 u110 u112 u120 u126
    have q186334 : ¬f 30 → f 32 → f 39 → ¬f 42 → ¬f 48 → ¬f 60 → ¬f 63 → f 64 → f 106 → ¬f 108 → f 110 → f 112 → f 120 → ¬f 126 → False := fun u30 u32 u39 u42 u48 u60 u63 u64 u106 u108 u110 u112 u120 u126 => q186329 u30 u32 u39 u42 u48 (fun tmp => q151298 u42 tmp u64 u108) u60 u63 u64 u106 u108 u110 u112 u120 u126
    have q186337 : ¬f 30 → f 32 → ¬f 42 → ¬f 48 → ¬f 60 → ¬f 63 → f 64 → f 106 → ¬f 108 → f 110 → f 112 → f 120 → ¬f 126 → False := fun u30 u32 u42 u48 u60 u63 u64 u106 u108 u110 u112 u120 u126 => q183670 (fun tmp => q186334 u30 u32 tmp u42 u48 u60 u63 u64 u106 u108 u110 u112 u120 u126) u112 u120
    have q186339 : ¬f 30 → f 32 → ¬f 42 → ¬f 48 → ¬f 60 → ¬f 63 → f 64 → f 106 → ¬f 108 → f 110 → f 112 → ¬f 126 → False := fun u30 u32 u42 u48 u60 u63 u64 u106 u108 u110 u112 u126 => q155032 u42 (fun tmp => q186337 u30 u32 u42 u48 u60 u63 u64 u106 u108 u110 u112 tmp u126)
    have q186341 : ¬f 30 → f 32 → ¬f 42 → ¬f 48 → ¬f 60 → ¬f 63 → f 64 → f 106 → f 110 → f 112 → ¬f 126 → False := fun u30 u32 u42 u48 u60 u63 u64 u106 u110 u112 u126 => q186339 u30 u32 u42 u48 u60 u63 u64 u106 (fun tmp => q6153 u106 tmp u112) u110 u112 u126
    have q186342 : ¬f 30 → f 32 → ¬f 42 → ¬f 48 → ¬f 60 → ¬f 63 → f 64 → f 110 → f 112 → ¬f 126 → False := fun u30 u32 u42 u48 u60 u63 u64 u110 u112 u126 => q17312 u42 (fun tmp => q186341 u30 u32 u42 u48 u60 u63 u64 tmp u110 u112 u126)
    have q186343 : ¬f 30 → f 32 → ¬f 42 → ¬f 60 → f 62 → ¬f 63 → f 64 → f 110 → f 112 → ¬f 126 → False := fun u30 u32 u42 u60 u62 u63 u64 u110 u112 u126 => q186342 u30 u32 u42 (fun tmp => q4070 u32 tmp u62 u64) u60 u63 u64 u110 u112 u126
    have q186344 : ¬f 30 → f 32 → ¬f 42 → ¬f 60 → f 62 → f 64 → f 110 → f 112 → ¬f 126 → False := fun u30 u32 u42 u60 u62 u64 u110 u112 u126 => q186343 u30 u32 u42 u60 u62 (fun tmp => q4051 u32 u62 tmp u64) u64 u110 u112 u126
    have q186345 : f 32 → ¬f 42 → ¬f 60 → f 62 → f 64 → f 110 → f 112 → ¬f 126 → False := fun u32 u42 u60 u62 u64 u110 u112 u126 => q186344 (fun tmp => q1730 tmp u32 u62 u64) u32 u42 u60 u62 u64 u110 u112 u126
    have q186346 : f 32 → ¬f 42 → ¬f 60 → f 64 → f 110 → f 112 → ¬f 126 → False := fun u32 u42 u60 u64 u110 u112 u126 => q17322 (fun tmp => q186345 u32 u42 u60 tmp u64 u110 u112 u126) u126
    have q186347 : f 32 → ¬f 42 → ¬f 60 → f 64 → f 110 → f 112 → False := fun u32 u42 u60 u64 u110 u112 => q186346 u32 u42 u60 u64 u110 u112 (fun tmp => q178167 u42 u112 tmp)
    have q186349 : f 32 → ¬f 42 → ¬f 60 → f 110 → f 112 → False := fun u32 u42 u60 u110 u112 => q183289 u42 (fun tmp => q186347 u32 u42 u60 tmp u110 u112)
    have q186350 : ¬f 42 → f 80 → ¬f 108 → ¬f 110 → f 112 → False := fun u42 u80 u108 u110 u112 => q116232 u42 (fun tmp => q4874 tmp u80 u112) u108 u110
    have q186351 : ¬f 42 → ¬f 48 → ¬f 104 → ¬f 108 → ¬f 110 → f 112 → ¬f 128 → False := fun u42 u48 u104 u108 u110 u112 u128 => q6346 u48 (fun tmp => q186350 u42 tmp u108 u110 u112) u104 u108 u110 u112 u128
    have q186356 : ¬f 42 → ¬f 48 → ¬f 108 → ¬f 110 → f 112 → f 120 → ¬f 128 → False := fun u42 u48 u108 u110 u112 u120 u128 => q186351 u42 u48 (fun tmp => q5987 tmp u112 u120) u108 u110 u112 u128
    have q186357 : ¬f 42 → ¬f 48 → ¬f 108 → ¬f 110 → f 112 → ¬f 128 → False := fun u42 u48 u108 u110 u112 u128 => q155032 u42 (fun tmp => q186356 u42 u48 u108 u110 u112 tmp u128)
    have q186362 : f 32 → ¬f 42 → ¬f 48 → ¬f 60 → ¬f 108 → f 112 → ¬f 128 → False := fun u32 u42 u48 u60 u108 u112 u128 => q186357 u42 u48 u108 (fun tmp => q186349 u32 u42 u60 tmp u112) u112 u128
    have q186363 : f 32 → ¬f 42 → ¬f 60 → f 62 → f 64 → ¬f 108 → f 112 → ¬f 128 → False := fun u32 u42 u60 u62 u64 u108 u112 u128 => q186362 u32 u42 (fun tmp => q4070 u32 tmp u62 u64) u60 u108 u112 u128
    have q186364 : f 32 → ¬f 42 → ¬f 60 → f 64 → ¬f 108 → f 112 → ¬f 126 → ¬f 128 → False := fun u32 u42 u60 u64 u108 u112 u126 u128 => q17322 (fun tmp => q186363 u32 u42 u60 tmp u64 u108 u112 u128) u126
    have q186365 : f 32 → ¬f 42 → ¬f 60 → f 64 → f 106 → f 112 → ¬f 126 → ¬f 128 → False := fun u32 u42 u60 u64 u106 u112 u126 u128 => q186364 u32 u42 u60 u64 (fun tmp => q6153 u106 tmp u112) u112 u126 u128
    have q186366 : f 32 → ¬f 42 → ¬f 60 → f 64 → f 106 → f 112 → ¬f 128 → False := fun u32 u42 u60 u64 u106 u112 u128 => q186365 u32 u42 u60 u64 u106 u112 (fun tmp => q178167 u42 u112 tmp) u128
    have q186367 : f 32 → ¬f 42 → ¬f 60 → f 64 → f 112 → ¬f 128 → False := fun u32 u42 u60 u64 u112 u128 => q17312 u42 (fun tmp => q186366 u32 u42 u60 u64 tmp u112 u128)
    have q186372 : f 32 → ¬f 42 → ¬f 60 → f 64 → f 112 → f 120 → False := fun u32 u42 u60 u64 u112 u120 => q186367 u32 u42 u60 u64 u112 (fun tmp => q7034 u64 u120 tmp)
    have q186373 : f 32 → ¬f 42 → ¬f 60 → f 64 → f 112 → False := fun u32 u42 u60 u64 u112 => q155032 u42 (fun tmp => q186372 u32 u42 u60 u64 u112 tmp)
    have q186374 : f 32 → ¬f 42 → ¬f 60 → f 112 → False := fun u32 u42 u60 u112 => q183289 u42 (fun tmp => q186373 u32 u42 u60 tmp u112)
    have q186484 : ¬f 16 → f 106 → f 110 → ¬f 112 → f 120 → False := fun u16 u106 u110 u112 u120 => q167547 u16 (fun tmp => q166333 tmp u106 u110) u112 u120
    have q186487 : ¬f 16 → ¬f 42 → f 106 → f 110 → ¬f 112 → False := fun u16 u42 u106 u110 u112 => q155032 u42 (fun tmp => q186484 u16 u106 u110 u112 tmp)
    have q186488 : f 32 → ¬f 42 → f 106 → f 110 → ¬f 112 → False := fun u32 u42 u106 u110 u112 => q186487 (fun tmp => q878 tmp u32) u42 u106 u110 u112
    have q186504 : f 32 → ¬f 42 → ¬f 60 → f 106 → f 110 → False := fun u32 u42 u60 u106 u110 => q186488 u32 u42 u106 u110 (fun tmp => q186374 u32 u42 u60 tmp)
    have q186510 : f 32 → ¬f 42 → ¬f 60 → f 110 → False := fun u32 u42 u60 u110 => q17312 u42 (fun tmp => q186504 u32 u42 u60 tmp u110)
    have q186554 : ¬f 16 → f 74 → f 106 → False := fun u16 u74 u106 => q668 (fun tmp => q115035 tmp u74 u106) u16
    have q186555 : ¬f 16 → ¬f 42 → f 106 → ¬f 110 → ¬f 122 → False := fun u16 u42 u106 u110 u122 => q6083 u42 (fun tmp => q186554 u16 tmp u106) u106 u110 u122
    have q186557 : ¬f 16 → f 32 → ¬f 42 → ¬f 60 → f 106 → ¬f 122 → False := fun u16 u32 u42 u60 u106 u122 => q186555 u16 u42 u106 (fun tmp => q186510 u32 u42 u60 tmp) u122
    have q186562 : f 32 → ¬f 42 → ¬f 60 → f 106 → ¬f 122 → False := fun u32 u42 u60 u106 u122 => q186557 (fun tmp => q878 tmp u32) u32 u42 u60 u106 u122
    have q186572 : f 32 → ¬f 42 → ¬f 60 → f 106 → f 126 → False := fun u32 u42 u60 u106 u126 => q186562 u32 u42 u60 u106 (fun tmp => q6768 u106 tmp u126)
    have q186573 : f 32 → ¬f 42 → ¬f 60 → ¬f 62 → f 106 → False := fun u32 u42 u60 u62 u106 => q17322 u62 (fun tmp => q186572 u32 u42 u60 u106 tmp)
    have q186574 : f 32 → ¬f 42 → f 48 → ¬f 60 → f 64 → f 106 → False := fun u32 u42 u48 u60 u64 u106 => q186573 u32 u42 u60 (fun tmp => q4070 u32 u48 tmp u64) u106
    have q186575 : f 32 → ¬f 42 → f 48 → ¬f 60 → f 106 → False := fun u32 u42 u48 u60 u106 => q183289 u42 (fun tmp => q186574 u32 u42 u48 u60 tmp u106)
    have q186580 : f 32 → ¬f 42 → f 48 → ¬f 60 → False := fun u32 u42 u48 u60 => q17312 u42 (fun tmp => q186575 u32 u42 u48 u60 tmp)
    have q186585 : f 32 → ¬f 42 → ¬f 60 → ¬f 112 → False := fun u32 u42 u60 u112 => q17316 (fun tmp => q186580 u32 u42 tmp u60) u112
    have q186586 : f 32 → ¬f 42 → ¬f 60 → False := fun u32 u42 u60 => q186585 u32 u42 u60 (fun tmp => q186374 u32 u42 u60 tmp)
    have q186695 : ¬f 32 → f 91 → False := fun u32 u91 => q17294 u32 (fun tmp => q5416 u91 tmp)
    have q186696 : ¬f 42 → ¬f 60 → f 91 → False := fun u42 u60 u91 => q186695 (fun tmp => q186586 tmp u42 u60) u91
    have q186699 : ¬f 27 → ¬f 42 → ¬f 60 → False := fun u27 u42 u60 => q17282 u27 (fun tmp => q186696 u42 u60 tmp)
    have q186700 : ¬f 42 → ¬f 60 → False := fun u42 u60 => q186699 (fun tmp => q130722 tmp u42) u42 u60
    have q186800 : ¬f 32 → f 91 → False := fun u32 u91 => q17294 u32 (fun tmp => q5416 u91 tmp)
    have q186803 : f 60 → f 62 → f 64 → f 91 → False := fun u60 u62 u64 u91 => q186800 (fun tmp => q4065 tmp u60 u62 u64) u91
    have q186805 : f 60 → f 64 → f 91 → ¬f 126 → False := fun u60 u64 u91 u126 => q17322 (fun tmp => q186803 u60 tmp u64 u91) u126
    have q186807 : ¬f 42 → f 60 → f 64 → f 91 → f 112 → False := fun u42 u60 u64 u91 u112 => q186805 u60 u64 u91 (fun tmp => q178167 u42 u112 tmp)
    have q186809 : ¬f 27 → ¬f 42 → f 60 → f 64 → f 112 → False := fun u27 u42 u60 u64 u112 => q17282 u27 (fun tmp => q186807 u42 u60 u64 tmp u112)
    have q186810 : ¬f 42 → f 60 → f 64 → f 112 → False := fun u42 u60 u64 u112 => q186809 (fun tmp => q130722 tmp u42) u42 u60 u64 u112
    have q186811 : ¬f 42 → f 64 → f 112 → False := fun u42 u64 u112 => q186700 u42 (fun tmp => q186810 u42 tmp u64 u112)
    have q186814 : ¬f 42 → f 112 → False := fun u42 u112 => q183289 u42 (fun tmp => q186811 u42 tmp u112)
    have q186820 : ¬f 32 → f 91 → False := fun u32 u91 => q17294 u32 (fun tmp => q5416 u91 tmp)
    have q186823 : f 48 → f 60 → f 64 → f 91 → False := fun u48 u60 u64 u91 => q186820 (fun tmp => q4076 tmp u48 u60 u64) u91
    have q186825 : f 60 → f 64 → f 91 → ¬f 112 → False := fun u60 u64 u91 u112 => q17316 (fun tmp => q186823 tmp u60 u64 u91) u112
    have q186826 : ¬f 42 → f 60 → f 64 → f 91 → False := fun u42 u60 u64 u91 => q186825 u60 u64 u91 (fun tmp => q186814 u42 tmp)
    have q186830 : ¬f 27 → ¬f 42 → f 60 → f 64 → False := fun u27 u42 u60 u64 => q17282 u27 (fun tmp => q186826 u42 u60 u64 tmp)
    have q186831 : ¬f 42 → f 60 → f 64 → False := fun u42 u60 u64 => q186830 (fun tmp => q130722 tmp u42) u42 u60 u64
    have q186833 : ¬f 42 → f 60 → False := fun u42 u60 => q183289 u42 (fun tmp => q186831 u42 u60 tmp)
    have q186838 : ¬f 42 → False := fun u42 => q186700 u42 (fun tmp => q186833 u42 tmp)
    have q196127 : ¬f 26 → f 91 → False := fun u26 u91 => q17269 u26 (fun tmp => q5412 tmp u91)
    have q196128 : ¬f 26 → ¬f 27 → False := fun u26 u27 => q17282 u27 (fun tmp => q196127 u26 tmp)
    have q196129 : f 10 → ¬f 27 → f 42 → False := fun u10 u27 u42 => q196128 (fun tmp => q542 u10 tmp u42) u27
    have q196130 : f 10 → f 11 → f 42 → False := fun u10 u11 u42 => q196129 u10 (fun tmp => q588 u11 tmp) u42
    have q196131 : f 11 → ¬f 16 → f 42 → False := fun u11 u16 u42 => q668 (fun tmp => q196130 tmp u11 u42) u16
    have q196132 : ¬f 16 → f 42 → False := fun u16 u42 => q669 (fun tmp => q196131 tmp u16 u42) u16
    have q196137 : ¬f 16 → False := fun u16 => q186838 (fun tmp => q196132 u16 tmp)
    have q228936 : ¬f 10 → f 27 → False := fun u10 u27 => q670 u10 (fun tmp => q588 tmp u27)
    have q228974 : f 26 → f 27 → f 42 → False := fun u26 u27 u42 => q228936 (fun tmp => q542 tmp u26 u42) u27
    have q513684 : f 27 → f 42 → ¬f 90 → False := fun u27 u42 u90 => q17269 (fun tmp => q228974 tmp u27 u42) u90
    have q513686 : f 27 → f 42 → f 96 → False := fun u27 u42 u96 => q513684 u27 u42 (fun tmp => q5426 tmp u96)
    have q513693 : f 27 → f 96 → False := fun u27 u96 => q186838 (fun tmp => q513686 u27 tmp u96)
    have q513917 : ¬f 27 → f 96 → False := fun u27 u96 => q17282 u27 (fun tmp => q5416 tmp u96)
    have q513918 : f 96 → False := fun u96 => q513917 (fun tmp => q513693 tmp u96) u96
    have q602960 : ¬f 32 → False := fun u32 => q17294 u32 (fun tmp => q513918 tmp)
    have q602961 : f 16 → False := fun u16 => q602960 (fun tmp => q878 u16 tmp)
    have q602962 : False := q196137 (fun tmp => q602961 tmp)
    exact q602962
  dsimp only
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact p602964
