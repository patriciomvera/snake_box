import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have p50 : (¬f 2 → ¬f 3 → ¬f 5 → ¬f 9 → ¬f 17 → ¬f 33 → ¬f 129 → False) := by
    intro n2 n3 n5 n9 n17 n33 n129
    have n1 := basePin 0 (by simp) (by decide)
    have r := n1
    change ∃ i, (z i).2.val=0 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n129 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n129 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (0 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (0 ^^^ q.val) = true →
            q.val=1 ∨ q.val=2 ∨ q.val=4 ∨ q.val=8 ∨ q.val=16 ∨ q.val=32 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n2 ⟨j,t,sj⟩).elim
        · exact (n3 ⟨j,t,sj⟩).elim
        · exact (n5 ⟨j,t,sj⟩).elim
        · exact (n9 ⟨j,t,sj⟩).elim
        · exact (n17 ⟨j,t,sj⟩).elim
        · exact (n33 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p107 : (f 2 → ¬f 4 → ¬f 6 → ¬f 10 → ¬f 18 → ¬f 34 → ¬f 66 → ¬f 130 → False) := by
    intro n2 n4 n6 n10 n18 n34 n66 n130
    have r := n2
    change ∃ i, (z i).2.val=1 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n130 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n130 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (0 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (1 ^^^ q.val) = true →
            q.val=3 ∨ q.val=5 ∨ q.val=9 ∨ q.val=17 ∨ q.val=33 ∨ q.val=0 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n6 ⟨j,t,sj⟩).elim
        · exact (n10 ⟨j,t,sj⟩).elim
        · exact (n18 ⟨j,t,sj⟩).elim
        · exact (n34 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n66 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p321 : (f 6 → f 22 → f 38 → False) := fun t6 t22 t38 => upper 6 8 22 38 (by decide) t6 (basePin 7 (by simp) (by decide)) t22 t38
  have p542 : (f 10 → f 12 → f 26 → f 42 → False) := fun t10 t12 t26 t42 => upper 10 12 26 42 (by decide) t10 t12 t26 t42
  have p585 : (f 3 → f 11 → f 12 → f 27 → False) := fun t3 t11 t12 t27 => upper 11 3 12 27 (by decide) t11 t3 t12 t27
  have p588 : (f 11 → f 12 → f 27 → f 43 → False) := fun t11 t12 t27 t43 => upper 11 12 27 43 (by decide) t11 t12 t27 t43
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
  have p681 : (f 130 → f 140 → False) := exclude 1 11 (by decide +kernel)
  have p1039 : (f 3 → f 19 → f 20 → f 27 → False) := fun t3 t19 t20 t27 => upper 19 3 20 27 (by decide) t19 t3 t20 t27
  have p1131 : (¬f 4 → ¬f 18 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 84 → ¬f 148 → False) := by
    intro n4 n18 n19 n20 n24 n28 n84 n148
    have r := n20
    change ∃ i, (z i).2.val=19 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n148 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n148 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (51 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (19 ^^^ q.val) = true →
            q.val=3 ∨ q.val=17 ∨ q.val=18 ∨ q.val=23 ∨ q.val=27 ∨ q.val=51 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n18 ⟨j,t,sj⟩).elim
        · exact (n19 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n84 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p1343 : (f 20 → f 22 → f 24 → False) := fun t20 t22 t24 => upper 24 8 20 22 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t22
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
  have p1953 : (f 34 → f 36 → f 38 → f 42 → False) := fun t34 t36 t38 t42 => upper 34 36 38 42 (by decide) t34 t36 t38 t42
  have p2016 : (f 3 → f 35 → f 36 → f 43 → False) := fun t3 t35 t36 t43 => upper 35 3 36 43 (by decide) t35 t3 t36 t43
  have p2583 : (¬f 11 → ¬f 35 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False) := by
    intro n11 n35 n43 n44 n47 n59 n107 n171
    have r := n43
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n171 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n171 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (40 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (42 ^^^ q.val) = true →
            q.val=10 ∨ q.val=34 ∨ q.val=43 ∨ q.val=46 ∨ q.val=58 ∨ q.val=40 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n11 ⟨j,t,sj⟩).elim
        · exact (n35 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n107 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p2600 : (f 140 → f 171 → False) := exclude 11 42 (by decide +kernel)
  have p3708 : (f 27 → f 43 → f 59 → f 63 → False) := fun t27 t43 t59 t63 => upper 59 27 43 63 (by decide) t59 t27 t43 t63
  have p3986 : (f 31 → f 47 → f 63 → f 64 → False) := fun t31 t47 t63 t64 => upper 63 31 47 64 (by decide) t63 t31 t47 t64
  have p4083 : (¬f 32 → ¬f 48 → ¬f 56 → ¬f 60 → ¬f 62 → f 64 → ¬f 128 → ¬f 192 → False) := by
    intro n32 n48 n56 n60 n62 n64 n128 n192
    have r := n64
    change ∃ i, (z i).2.val=63 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n192 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n192 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (62 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (63 ^^^ q.val) = true →
            q.val=31 ∨ q.val=47 ∨ q.val=55 ∨ q.val=59 ∨ q.val=61 ∨ q.val=62 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n32 ⟨j,t,sj⟩).elim
        · exact (n48 ⟨j,t,sj⟩).elim
        · exact (n56 ⟨j,t,sj⟩).elim
        · exact (n60 ⟨j,t,sj⟩).elim
        · exact (n62 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n128 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p4090 : (f 129 → f 192 → False) := exclude 0 63 (by decide +kernel)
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
  have p4885 : (f 80 → f 96 → f 112 → False) := fun t80 t96 t112 => upper 80 72 96 112 (by decide) t80 (alt 7 (by simp) (by decide)) t96 t112
  have p5500 : (f 93 → f 94 → f 96 → f 126 → False) := fun t93 t94 t96 t126 => upper 94 93 96 126 (by decide) t94 t93 t96 t126
  have p5519 : (f 78 → f 94 → f 96 → f 126 → False) := fun t78 t94 t96 t126 => upper 94 78 96 126 (by decide) t94 t78 t96 t126
  have p5541 : (f 87 → f 93 → f 95 → f 96 → False) := fun t87 t93 t95 t96 => upper 95 87 93 96 (by decide) t95 t87 t93 t96
  have p5549 : (f 79 → f 87 → f 95 → f 96 → False) := fun t79 t87 t95 t96 => upper 95 79 87 96 (by decide) t95 t79 t87 t96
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
  have p6143 : (f 107 → f 108 → f 112 → f 124 → False) := fun t107 t108 t112 t124 => upper 108 107 112 124 (by decide) t108 t107 t112 t124
  have p6227 : (f 109 → f 110 → f 112 → f 126 → False) := fun t109 t110 t112 t126 => upper 110 109 112 126 (by decide) t110 t109 t112 t126
  have p6247 : (f 78 → f 110 → f 112 → f 126 → False) := fun t78 t110 t112 t126 => upper 110 78 112 126 (by decide) t110 t78 t112 t126
  have p6268 : (f 107 → f 109 → f 111 → f 112 → False) := fun t107 t109 t111 t112 => upper 111 107 109 112 (by decide) t111 t107 t109 t112
  have p6273 : (f 103 → f 107 → f 111 → f 112 → False) := fun t103 t107 t111 t112 => upper 111 103 107 112 (by decide) t111 t103 t107 t112
  have p6275 : (f 79 → f 107 → f 111 → f 112 → False) := fun t79 t107 t111 t112 => upper 111 79 107 112 (by decide) t111 t79 t107 t112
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
  have p6376 : (f 97 → f 115 → False) := fun t97 t115 => upper 113 49 97 115 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t115
  have p6382 : (f 97 → f 117 → False) := fun t97 t117 => upper 113 49 97 117 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t117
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
  have p17314 : (¬f 43 → f 97 → ¬f 107 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 42 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 42 (by decide) lo hi)
  have p17316 : (¬f 48 → f 97 → ¬f 112 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 47 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 47 (by decide) lo hi)
  have p17320 : (¬f 60 → f 97 → ¬f 124 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 59 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 59 (by decide) lo hi)
  have p17322 : (¬f 62 → f 97 → ¬f 126 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 61 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 61 (by decide) lo hi)
  have p601137 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → ¬f 18 → f 20 → f 22 → f 26 → f 27 → ¬f 28 → ¬f 32 → ¬f 33 → f 36 → f 38 → f 42 → ¬f 44 → ¬f 48 → ¬f 55 → ¬f 56 → ¬f 60 → ¬f 62 → f 63 → f 64 → ¬f 66 → ¬f 76 → ¬f 84 → ¬f 88 → ¬f 91 → f 96 → f 97 → ¬f 104 → f 119 → ¬f 127 → ¬f 128 → False) := by
    intro h4 h5 h9 h12 h17 h18 h20 h22 h26 h27 h28 h32 h33 h36 h38 h42 h44 h48 h55 h56 h60 h62 h63 h64 h66 h76 h84 h88 h91 h96 h97 h104 h119 h127 h128
    have h6 : ¬f 6 := fun tmp => p321 tmp h22 h38
    have h10 : ¬f 10 := fun tmp => p542 tmp h12 h26 h42
    have h24 : ¬f 24 := fun tmp => p1343 h20 h22 tmp
    have h34 : ¬f 34 := fun tmp => p1953 tmp h36 h38 h42
    have h192 : f 192 := Classical.byContradiction (fun tmp => p4083 h32 h48 h56 h60 h62 h64 h128 tmp)
    have h129 : ¬f 129 := fun tmp => p4090 tmp h192
    have h115 : ¬f 115 := fun tmp => p6376 h97 tmp
    have h117 : ¬f 117 := fun tmp => p6382 h97 tmp
    have h69 : ¬f 69 := fun tmp => p17076 tmp h97
    have h73 : ¬f 73 := fun tmp => p17141 tmp h97
    have h112 : f 112 := Classical.byContradiction (fun tmp => p17316 h48 h97 tmp)
    have h124 : f 124 := Classical.byContradiction (fun tmp => p17320 h60 h97 tmp)
    have h126 : f 126 := Classical.byContradiction (fun tmp => p17322 h62 h97 tmp)
    have h80 : ¬f 80 := fun tmp => p4885 tmp h96 h112
    have q50 : ¬f 2 → ¬f 3 → False := fun u2 u3 => p50 u2 u3 h5 h9 h17 h33 h129
    have q107 : f 2 → ¬f 130 → False := fun u2 u130 => p107 u2 h4 h6 h10 h18 h34 h66 u130
    have q585 : f 3 → f 11 → False := fun u3 u11 => p585 u3 u11 h12 h27
    have q588 : f 11 → f 43 → False := fun u11 u43 => p588 u11 h12 h27 u43
    have q670 : ¬f 11 → ¬f 140 → False := fun u11 u140 => p670 h4 h10 u11 h12 h28 h44 h76 u140
    have q681 : f 130 → f 140 → False := fun u130 u140 => p681 u130 u140
    have q1039 : f 3 → f 19 → False := fun u3 u19 => p1039 u3 u19 h20 h27
    have q1131 : ¬f 19 → ¬f 148 → False := fun u19 u148 => p1131 h4 h18 u19 h20 h24 h28 h84 u148
    have q1543 : ¬f 11 → ¬f 19 → ¬f 31 → ¬f 59 → ¬f 155 → False := fun u11 u19 u31 u59 u155 => p1543 u11 u19 h27 h28 u31 u59 h91 u155
    have q1564 : f 148 → f 155 → False := fun u148 u155 => p1564 u148 u155
    have q2016 : f 3 → f 35 → f 43 → False := fun u3 u35 u43 => p2016 u3 u35 h36 u43
    have q2583 : ¬f 11 → ¬f 35 → f 43 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False := fun u11 u35 u43 u47 u59 u107 u171 => p2583 u11 u35 u43 h44 u47 u59 u107 u171
    have q2600 : f 140 → f 171 → False := fun u140 u171 => p2600 u140 u171
    have q3708 : f 43 → f 59 → False := fun u43 u59 => p3708 h27 u43 u59 h63
    have q3986 : f 31 → f 47 → False := fun u31 u47 => p3986 u31 u47 h63 h64
    have q4757 : ¬f 78 → ¬f 79 → ¬f 93 → ¬f 109 → False := fun u78 u79 u93 u109 => p4757 h69 h73 u78 u79 u93 u109
    have q5500 : f 93 → f 94 → False := fun u93 u94 => p5500 u93 u94 h96 h126
    have q5519 : f 78 → f 94 → False := fun u78 u94 => p5519 u78 u94 h96 h126
    have q5541 : f 87 → f 93 → f 95 → False := fun u87 u93 u95 => p5541 u87 u93 u95 h96
    have q5549 : f 79 → f 87 → f 95 → False := fun u79 u87 u95 => p5549 u79 u87 u95 h96
    have q5620 : ¬f 94 → ¬f 95 → False := fun u94 u95 => p5620 h32 h80 h88 u94 u95 h96 h128
    have q6143 : f 107 → f 108 → False := fun u107 u108 => p6143 u107 u108 h112 h124
    have q6227 : f 109 → f 110 → False := fun u109 u110 => p6227 u109 u110 h112 h126
    have q6247 : f 78 → f 110 → False := fun u78 u110 => p6247 u78 u110 h112 h126
    have q6268 : f 107 → f 109 → f 111 → False := fun u107 u109 u111 => p6268 u107 u109 u111 h112
    have q6273 : f 103 → f 107 → f 111 → False := fun u103 u107 u111 => p6273 u103 u107 u111 h112
    have q6275 : f 79 → f 107 → f 111 → False := fun u79 u107 u111 => p6275 u79 u107 u111 h112
    have q6346 : ¬f 108 → ¬f 110 → False := fun u108 u110 => p6346 h48 h80 h104 u108 u110 h112 h128
    have q6347 : ¬f 108 → ¬f 111 → False := fun u108 u111 => p6347 h48 h80 h104 u108 u111 h112 h128
    have q6351 : ¬f 108 → ¬f 110 → ¬f 111 → False := fun u108 u110 u111 => p6351 h48 h104 u108 u110 u111 h112 h128
    have q6657 : ¬f 87 → ¬f 103 → False := fun u87 u103 => p6657 h55 u87 u103 h115 h117 h119 h127
    have q17314 : ¬f 43 → ¬f 107 → False := fun u43 u107 => p17314 u43 h97 u107
    have q60604 : ¬f 78 → ¬f 79 → ¬f 93 → f 107 → f 111 → False := fun u78 u79 u93 u107 u111 => q4757 u78 u79 u93 (fun tmp => q6268 u107 tmp u111)
    have q115883 : ¬f 78 → f 87 → ¬f 93 → f 95 → ¬f 109 → False := fun u78 u87 u93 u95 u109 => q4757 u78 (fun tmp => q5549 tmp u87 u95) u93 u109
    have q115884 : ¬f 78 → f 87 → f 95 → ¬f 109 → False := fun u78 u87 u95 u109 => q115883 u78 u87 (fun tmp => q5541 u87 tmp u95) u95 u109
    have q190914 : f 2 → f 140 → False := fun u2 u140 => q107 u2 (fun tmp => q681 tmp u140)
    have q213937 : ¬f 79 → ¬f 93 → f 94 → f 107 → f 111 → False := fun u79 u93 u94 u107 u111 => q60604 (fun tmp => q5519 tmp u94) u79 u93 u107 u111
    have q213938 : ¬f 79 → f 94 → f 107 → f 111 → False := fun u79 u94 u107 u111 => q213937 u79 (fun tmp => q5500 tmp u94) u94 u107 u111
    have q213939 : ¬f 79 → f 94 → f 107 → ¬f 108 → False := fun u79 u94 u107 u108 => q6347 u108 (fun tmp => q213938 u79 u94 u107 tmp)
    have q213940 : ¬f 79 → ¬f 95 → f 107 → ¬f 108 → False := fun u79 u95 u107 u108 => q5620 (fun tmp => q213939 u79 tmp u107 u108) u95
    have q214837 : f 79 → f 107 → ¬f 108 → False := fun u79 u107 u108 => q6347 u108 (fun tmp => q6275 u79 u107 tmp)
    have q214838 : ¬f 95 → f 107 → ¬f 108 → False := fun u95 u107 u108 => q213940 (fun tmp => q214837 tmp u107 u108) u95 u107 u108
    have q219846 : ¬f 78 → f 87 → f 107 → ¬f 108 → ¬f 109 → False := fun u78 u87 u107 u108 u109 => q214838 (fun tmp => q115884 u78 u87 tmp u109) u107 u108
    have q228936 : f 43 → ¬f 140 → False := fun u43 u140 => q670 (fun tmp => q588 tmp u43) u140
    have q254139 : ¬f 108 → f 109 → ¬f 111 → False := fun u108 u109 u111 => q6351 u108 (fun tmp => q6227 u109 tmp) u111
    have q254140 : f 107 → ¬f 108 → f 109 → False := fun u107 u108 u109 => q254139 u108 u109 (fun tmp => q6268 u107 u109 tmp)
    have q273391 : f 103 → f 107 → ¬f 108 → False := fun u103 u107 u108 => q6347 u108 (fun tmp => q6273 u103 u107 tmp)
    have q286120 : f 87 → f 107 → ¬f 108 → ¬f 109 → f 110 → False := fun u87 u107 u108 u109 u110 => q219846 (fun tmp => q6247 tmp u110) u87 u107 u108 u109
    have q286160 : f 87 → f 107 → ¬f 108 → ¬f 109 → False := fun u87 u107 u108 u109 => q6346 u108 (fun tmp => q286120 u87 u107 u108 u109 tmp)
    have q286162 : f 87 → f 107 → ¬f 108 → False := fun u87 u107 u108 => q286160 u87 u107 u108 (fun tmp => q254140 u107 u108 tmp)
    have q450542 : ¬f 19 → f 155 → False := fun u19 u155 => q1131 u19 (fun tmp => q1564 tmp u155)
    have q450543 : ¬f 11 → ¬f 19 → ¬f 31 → ¬f 59 → False := fun u11 u19 u31 u59 => q1543 u11 u19 u31 u59 (fun tmp => q450542 u19 tmp)
    have q450544 : f 3 → ¬f 11 → ¬f 31 → ¬f 59 → False := fun u3 u11 u31 u59 => q450543 u11 (fun tmp => q1039 u3 tmp) u31 u59
    have q450545 : f 3 → ¬f 31 → ¬f 59 → False := fun u3 u31 u59 => q450544 u3 (fun tmp => q585 u3 tmp) u31 u59
    have q452720 : f 2 → ¬f 11 → False := fun u2 u11 => q670 u11 (fun tmp => q190914 u2 tmp)
    have q601095 : ¬f 2 → ¬f 31 → ¬f 59 → False := fun u2 u31 u59 => q50 u2 (fun tmp => q450545 tmp u31 u59)
    have q601096 : ¬f 11 → ¬f 31 → ¬f 59 → False := fun u11 u31 u59 => q601095 (fun tmp => q452720 tmp u11) u31 u59
    have q601097 : ¬f 11 → ¬f 31 → f 43 → False := fun u11 u31 u43 => q601096 u11 u31 (fun tmp => q3708 u43 tmp)
    have q601098 : ¬f 31 → f 43 → False := fun u31 u43 => q601097 (fun tmp => q588 tmp u43) u31 u43
    have q601113 : ¬f 103 → f 107 → ¬f 108 → False := fun u103 u107 u108 => q6657 (fun tmp => q286162 tmp u107 u108) u103
    have q601114 : f 107 → ¬f 108 → False := fun u107 u108 => q601113 (fun tmp => q273391 tmp u107 u108) u107 u108
    have q601115 : f 107 → False := fun u107 => q601114 u107 (fun tmp => q6143 u107 tmp)
    have q601126 : f 3 → ¬f 11 → f 43 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False := fun u3 u11 u43 u47 u59 u107 u171 => q2583 u11 (fun tmp => q2016 u3 tmp u43) u43 u47 u59 u107 u171
    have q601127 : ¬f 2 → ¬f 11 → f 43 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False := fun u2 u11 u43 u47 u59 u107 u171 => q50 u2 (fun tmp => q601126 tmp u11 u43 u47 u59 u107 u171)
    have q601128 : ¬f 2 → ¬f 11 → f 31 → f 43 → ¬f 59 → ¬f 107 → ¬f 171 → False := fun u2 u11 u31 u43 u59 u107 u171 => q601127 u2 u11 u43 (fun tmp => q3986 u31 tmp) u59 u107 u171
    have q601129 : ¬f 2 → ¬f 11 → f 31 → f 43 → ¬f 59 → ¬f 107 → f 140 → False := fun u2 u11 u31 u43 u59 u107 u140 => q601128 u2 u11 u31 u43 u59 u107 (fun tmp => q2600 u140 tmp)
    have q601130 : ¬f 11 → f 31 → f 43 → ¬f 59 → ¬f 107 → f 140 → False := fun u11 u31 u43 u59 u107 u140 => q601129 (fun tmp => q452720 tmp u11) u11 u31 u43 u59 u107 u140
    have q601131 : ¬f 11 → f 43 → ¬f 59 → ¬f 107 → f 140 → False := fun u11 u43 u59 u107 u140 => q601098 (fun tmp => q601130 u11 tmp u43 u59 u107 u140) u43
    have q601132 : ¬f 11 → f 43 → ¬f 59 → ¬f 107 → False := fun u11 u43 u59 u107 => q228936 u43 (fun tmp => q601131 u11 u43 u59 u107 tmp)
    have q601133 : ¬f 11 → f 43 → ¬f 107 → False := fun u11 u43 u107 => q601132 u11 u43 (fun tmp => q3708 u43 tmp) u107
    have q601134 : f 43 → ¬f 107 → False := fun u43 u107 => q601133 (fun tmp => q588 tmp u43) u43 u107
    have q601135 : ¬f 107 → False := fun u107 => q17314 (fun tmp => q601134 tmp u107) u107
    have q601136 : False := q601135 (fun tmp => q601115 tmp)
    exact q601136
  dsimp only
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact p601137
