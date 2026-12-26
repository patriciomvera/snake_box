import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace BoundRoots7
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

end BoundRoots7
open BoundRoots7
set_option maxHeartbeats 64000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z w d h
  dsimp only
  intro p603671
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
  have advance (i j : Nat) (b : i < track.length) (hx : track[i] ∉ w) (t : c i j) : c (i+1) (j+1) := by
    unfold c at *
    rw [List.take_succ_eq_append_getElem b, List.countP_append]
    have miss : w.contains track[i] = false := by simpa using hx
    simp only [List.countP_cons, miss, Bool.not_false, if_true, List.countP_nil]
    omega
  have p54545 : c 31 10 → False := by
    intro bad
    have large := stay 31 10 (by decide) bad
    have bound : (track.take 32).countP (fun x => !w.contains x) = 9 := by
      have table : track.take 32 = (List.range 64).filter odd := by decide +kernel
      rw [table]
      have bal : ((List.range 64).filter fun x => !w.contains x).countP (fun x => odd x == true) = 9 :=
        h.2.2.2.2.2.2.2.2.2.2.1 true
      simpa [List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
    change 10 ≤ (track.take 32).countP (fun x => !w.contains x) at large
    rw [bound] at large
    omega
  have p187731 : (¬f 42 → ¬f 66 → ¬f 67 → f 97 → False) := fun _ _ _ a => p603671 a
  have p690 : (f 14 → f 15 → False) := fun t14 t15 => upper 13 14 15 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t15 (alt 12 (by simp) (by decide))
  have p699 : (f 14 → f 29 → False) := fun t14 t29 => upper 13 14 29 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t29 (alt 12 (by simp) (by decide))
  have p700 : (f 14 → f 45 → False) := fun t14 t45 => upper 13 14 45 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t45 (alt 12 (by simp) (by decide))
  have p709 : (f 15 → f 29 → False) := fun t15 t29 => upper 13 15 29 77 (by decide) (basePin 12 (by simp) (by decide)) t15 t29 (alt 12 (by simp) (by decide))
  have p710 : (f 15 → f 45 → False) := fun t15 t45 => upper 13 15 45 77 (by decide) (basePin 12 (by simp) (by decide)) t15 t45 (alt 12 (by simp) (by decide))
  have p720 : (f 29 → f 45 → False) := fun t29 t45 => upper 13 29 45 77 (by decide) (basePin 12 (by simp) (by decide)) t29 t45 (alt 12 (by simp) (by decide))
  have p731 : (f 14 → f 78 → False) := by
    intro h1 h3
    have h0 : f 13 := basePin 12 (by simp) (by decide)
    have h2 : f 77 := alt 12 (by simp) (by decide)
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=13 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=13 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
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
  have p734 : (f 15 → f 79 → False) := by
    intro h1 h3
    have h0 : f 13 := basePin 12 (by simp) (by decide)
    have h2 : f 77 := alt 12 (by simp) (by decide)
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=14 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=14 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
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
  have p2957 : (f 50 → f 51 → False) := fun t50 t51 => upper 49 50 51 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t51 (alt 48 (by simp) (by decide))
  have p2961 : (f 50 → f 53 → False) := fun t50 t53 => upper 49 50 53 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t53 (alt 48 (by simp) (by decide))
  have p2964 : (f 50 → f 57 → False) := fun t50 t57 => upper 49 50 57 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t57 (alt 48 (by simp) (by decide))
  have p2966 : (f 33 → f 50 → False) := fun t33 t50 => upper 49 33 50 113 (by decide) (basePin 48 (by simp) (by decide)) t33 t50 (alt 48 (by simp) (by decide))
  have p2971 : (f 51 → f 53 → False) := fun t51 t53 => upper 49 51 53 113 (by decide) (basePin 48 (by simp) (by decide)) t51 t53 (alt 48 (by simp) (by decide))
  have p2974 : (f 51 → f 57 → False) := fun t51 t57 => upper 49 51 57 113 (by decide) (basePin 48 (by simp) (by decide)) t51 t57 (alt 48 (by simp) (by decide))
  have p2976 : (f 33 → f 51 → False) := fun t33 t51 => upper 49 33 51 113 (by decide) (basePin 48 (by simp) (by decide)) t33 t51 (alt 48 (by simp) (by decide))
  have p2980 : (f 53 → f 57 → False) := fun t53 t57 => upper 49 53 57 113 (by decide) (basePin 48 (by simp) (by decide)) t53 t57 (alt 48 (by simp) (by decide))
  have p2982 : (f 33 → f 53 → False) := fun t33 t53 => upper 49 33 53 113 (by decide) (basePin 48 (by simp) (by decide)) t33 t53 (alt 48 (by simp) (by decide))
  have p2985 : (f 33 → f 57 → False) := fun t33 t57 => upper 49 33 57 113 (by decide) (basePin 48 (by simp) (by decide)) t33 t57 (alt 48 (by simp) (by decide))
  have p4135 : (f 66 → f 97 → False) := fun t66 t97 => upper 65 1 66 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t66 t97
  have p4145 : (f 67 → f 97 → False) := fun t67 t97 => upper 65 1 67 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t97
  have p4720 : (f 78 → f 79 → False) := fun t78 t79 => upper 77 13 78 79 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t79
  have p4729 : (f 78 → f 93 → False) := fun t78 t93 => upper 77 13 78 93 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t93
  have p4730 : (f 78 → f 109 → False) := fun t78 t109 => upper 77 13 78 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t109
  have p4739 : (f 79 → f 93 → False) := fun t79 t93 => upper 77 13 79 93 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t79 t93
  have p4740 : (f 79 → f 109 → False) := fun t79 t109 => upper 77 13 79 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t79 t109
  have p4750 : (f 93 → f 109 → False) := fun t93 t109 => upper 77 13 93 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t93 t109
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
  have p6357 : (f 114 → f 115 → False) := fun t114 t115 => upper 113 49 114 115 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t114 t115
  have p6361 : (f 114 → f 117 → False) := fun t114 t117 => upper 113 49 114 117 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t114 t117
  have p6364 : (f 114 → f 121 → False) := fun t114 t121 => upper 113 49 114 121 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t114 t121
  have p6371 : (f 115 → f 117 → False) := fun t115 t117 => upper 113 49 115 117 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t115 t117
  have p6374 : (f 115 → f 121 → False) := fun t115 t121 => upper 113 49 115 121 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t115 t121
  have p6380 : (f 117 → f 121 → False) := fun t117 t121 => upper 113 49 117 121 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t117 t121
  have p17068 : (¬f 26 → f 69 → ¬f 90 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 4 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have p17133 : (¬f 26 → f 73 → ¬f 90 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 8 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have p17188 : (f 17 → ¬f 26 → ¬f 90 → False) := by
    intro hit lo hi
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 16 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have p17204 : (f 17 → ¬f 42 → ¬f 106 → False) := by
    intro hit lo hi
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 16 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have p17205 : (¬f 42 → f 81 → ¬f 106 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 16 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have p17268 : (¬f 26 → f 33 → ¬f 90 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have p17311 : (f 33 → ¬f 42 → ¬f 106 → False) := by
    intro hit lo hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have p18169 : (¬f 14 → ¬f 78 → ¬(13 ∉ w) → False) := fun a b n => n (absent 13 (by decide) a b)
  have p18174 : (c 6 3 → ¬c 7 3 → False) := fun u h => h (stay 6 3 (by decide) u)
  have p18177 : ((13 ∉ w) → c 6 3 → ¬c 7 4 → False) := fun m u h => h (advance 6 3 (by decide) m u)
  have p18190 : (¬f 15 → ¬f 79 → ¬(14 ∉ w) → False) := fun a b n => n (absent 14 (by decide) a b)
  have p18195 : (c 7 3 → ¬c 8 3 → False) := fun u h => h (stay 7 3 (by decide) u)
  have p18197 : (c 7 4 → ¬c 8 4 → False) := fun u h => h (stay 7 4 (by decide) u)
  have p18198 : ((14 ∉ w) → c 7 3 → ¬c 8 4 → False) := fun m u h => h (advance 7 3 (by decide) m u)
  have p18200 : ((14 ∉ w) → c 7 4 → ¬c 8 5 → False) := fun m u h => h (advance 7 4 (by decide) m u)
  have p18211 : (¬f 17 → ¬f 81 → ¬(16 ∉ w) → False) := fun a b n => n (absent 16 (by decide) a b)
  have p18219 : ((16 ∉ w) → c 8 3 → ¬c 9 4 → False) := fun m u h => h (advance 8 3 (by decide) m u)
  have p18221 : ((16 ∉ w) → c 8 4 → ¬c 9 5 → False) := fun m u h => h (advance 8 4 (by decide) m u)
  have p18223 : ((16 ∉ w) → c 8 5 → ¬c 9 6 → False) := fun m u h => h (advance 8 5 (by decide) m u)
  have p18239 : (c 9 4 → ¬c 10 4 → False) := fun u h => h (stay 9 4 (by decide) u)
  have p18241 : (c 9 5 → ¬c 10 5 → False) := fun u h => h (stay 9 5 (by decide) u)
  have p18243 : (c 9 6 → ¬c 10 6 → False) := fun u h => h (stay 9 6 (by decide) u)
  have p18260 : (c 10 4 → ¬c 11 4 → False) := fun u h => h (stay 10 4 (by decide) u)
  have p18262 : (c 10 5 → ¬c 11 5 → False) := fun u h => h (stay 10 5 (by decide) u)
  have p18264 : (c 10 6 → ¬c 11 6 → False) := fun u h => h (stay 10 6 (by decide) u)
  have p18281 : (c 11 4 → ¬c 12 4 → False) := fun u h => h (stay 11 4 (by decide) u)
  have p18283 : (c 11 5 → ¬c 12 5 → False) := fun u h => h (stay 11 5 (by decide) u)
  have p18285 : (c 11 6 → ¬c 12 6 → False) := fun u h => h (stay 11 6 (by decide) u)
  have p18295 : (¬f 26 → ¬f 90 → ¬(25 ∉ w) → False) := fun a b n => n (absent 25 (by decide) a b)
  have p18302 : (c 12 4 → ¬c 13 4 → False) := fun u h => h (stay 12 4 (by decide) u)
  have p18304 : (c 12 5 → ¬c 13 5 → False) := fun u h => h (stay 12 5 (by decide) u)
  have p18305 : ((25 ∉ w) → c 12 4 → ¬c 13 5 → False) := fun m u h => h (advance 12 4 (by decide) m u)
  have p18306 : (c 12 6 → ¬c 13 6 → False) := fun u h => h (stay 12 6 (by decide) u)
  have p18307 : ((25 ∉ w) → c 12 5 → ¬c 13 6 → False) := fun m u h => h (advance 12 5 (by decide) m u)
  have p18309 : ((25 ∉ w) → c 12 6 → ¬c 13 7 → False) := fun m u h => h (advance 12 6 (by decide) m u)
  have p18323 : (c 13 4 → ¬c 14 4 → False) := fun u h => h (stay 13 4 (by decide) u)
  have p18325 : (c 13 5 → ¬c 14 5 → False) := fun u h => h (stay 13 5 (by decide) u)
  have p18327 : (c 13 6 → ¬c 14 6 → False) := fun u h => h (stay 13 6 (by decide) u)
  have p18329 : (c 13 7 → ¬c 14 7 → False) := fun u h => h (stay 13 7 (by decide) u)
  have p18337 : (¬f 29 → ¬f 93 → ¬(28 ∉ w) → False) := fun a b n => n (absent 28 (by decide) a b)
  have p18346 : (c 14 5 → ¬c 15 5 → False) := fun u h => h (stay 14 5 (by decide) u)
  have p18347 : ((28 ∉ w) → c 14 4 → ¬c 15 5 → False) := fun m u h => h (advance 14 4 (by decide) m u)
  have p18348 : (c 14 6 → ¬c 15 6 → False) := fun u h => h (stay 14 6 (by decide) u)
  have p18349 : ((28 ∉ w) → c 14 5 → ¬c 15 6 → False) := fun m u h => h (advance 14 5 (by decide) m u)
  have p18350 : (c 14 7 → ¬c 15 7 → False) := fun u h => h (stay 14 7 (by decide) u)
  have p18351 : ((28 ∉ w) → c 14 6 → ¬c 15 7 → False) := fun m u h => h (advance 14 6 (by decide) m u)
  have p18367 : (c 15 5 → ¬c 16 5 → False) := fun u h => h (stay 15 5 (by decide) u)
  have p18369 : (c 15 6 → ¬c 16 6 → False) := fun u h => h (stay 15 6 (by decide) u)
  have p18371 : (c 15 7 → ¬c 16 7 → False) := fun u h => h (stay 15 7 (by decide) u)
  have p18379 : (¬f 33 → ¬f 97 → ¬(32 ∉ w) → False) := fun a b n => n (absent 32 (by decide) a b)
  have p18391 : ((32 ∉ w) → c 16 5 → ¬c 17 6 → False) := fun m u h => h (advance 16 5 (by decide) m u)
  have p18392 : (c 16 7 → ¬c 17 7 → False) := fun u h => h (stay 16 7 (by decide) u)
  have p18393 : ((32 ∉ w) → c 16 6 → ¬c 17 7 → False) := fun m u h => h (advance 16 6 (by decide) m u)
  have p18395 : ((32 ∉ w) → c 16 7 → ¬c 17 8 → False) := fun m u h => h (advance 16 7 (by decide) m u)
  have p18411 : (c 17 6 → ¬c 18 6 → False) := fun u h => h (stay 17 6 (by decide) u)
  have p18413 : (c 17 7 → ¬c 18 7 → False) := fun u h => h (stay 17 7 (by decide) u)
  have p18415 : (c 17 8 → ¬c 18 8 → False) := fun u h => h (stay 17 8 (by decide) u)
  have p18432 : (c 18 6 → ¬c 19 6 → False) := fun u h => h (stay 18 6 (by decide) u)
  have p18434 : (c 18 7 → ¬c 19 7 → False) := fun u h => h (stay 18 7 (by decide) u)
  have p18436 : (c 18 8 → ¬c 19 8 → False) := fun u h => h (stay 18 8 (by decide) u)
  have p18453 : (c 19 6 → ¬c 20 6 → False) := fun u h => h (stay 19 6 (by decide) u)
  have p18455 : (c 19 7 → ¬c 20 7 → False) := fun u h => h (stay 19 7 (by decide) u)
  have p18457 : (c 19 8 → ¬c 20 8 → False) := fun u h => h (stay 19 8 (by decide) u)
  have p18463 : (¬f 42 → ¬f 106 → ¬(41 ∉ w) → False) := fun a b n => n (absent 41 (by decide) a b)
  have p18476 : (c 20 7 → ¬c 21 7 → False) := fun u h => h (stay 20 7 (by decide) u)
  have p18477 : ((41 ∉ w) → c 20 6 → ¬c 21 7 → False) := fun m u h => h (advance 20 6 (by decide) m u)
  have p18478 : (c 20 8 → ¬c 21 8 → False) := fun u h => h (stay 20 8 (by decide) u)
  have p18479 : ((41 ∉ w) → c 20 7 → ¬c 21 8 → False) := fun m u h => h (advance 20 7 (by decide) m u)
  have p18497 : (c 21 7 → ¬c 22 7 → False) := fun u h => h (stay 21 7 (by decide) u)
  have p18499 : (c 21 8 → ¬c 22 8 → False) := fun u h => h (stay 21 8 (by decide) u)
  have p18505 : (¬f 45 → ¬f 109 → ¬(44 ∉ w) → False) := fun a b n => n (absent 44 (by decide) a b)
  have p18518 : (c 22 7 → ¬c 23 7 → False) := fun u h => h (stay 22 7 (by decide) u)
  have p18520 : (c 22 8 → ¬c 23 8 → False) := fun u h => h (stay 22 8 (by decide) u)
  have p18521 : ((44 ∉ w) → c 22 7 → ¬c 23 8 → False) := fun m u h => h (advance 22 7 (by decide) m u)
  have p18539 : (c 23 7 → ¬c 24 7 → False) := fun u h => h (stay 23 7 (by decide) u)
  have p18541 : (c 23 8 → ¬c 24 8 → False) := fun u h => h (stay 23 8 (by decide) u)
  have p18547 : (¬f 50 → ¬f 114 → ¬(49 ∉ w) → False) := fun a b n => n (absent 49 (by decide) a b)
  have p18560 : (c 24 7 → ¬c 25 7 → False) := fun u h => h (stay 24 7 (by decide) u)
  have p18562 : (c 24 8 → ¬c 25 8 → False) := fun u h => h (stay 24 8 (by decide) u)
  have p18563 : ((49 ∉ w) → c 24 7 → ¬c 25 8 → False) := fun m u h => h (advance 24 7 (by decide) m u)
  have p18565 : ((49 ∉ w) → c 24 8 → ¬c 25 9 → False) := fun m u h => h (advance 24 8 (by decide) m u)
  have p18568 : (¬f 51 → ¬f 115 → ¬(50 ∉ w) → False) := fun a b n => n (absent 50 (by decide) a b)
  have p18583 : (c 25 8 → ¬c 26 8 → False) := fun u h => h (stay 25 8 (by decide) u)
  have p18584 : ((50 ∉ w) → c 25 7 → ¬c 26 8 → False) := fun m u h => h (advance 25 7 (by decide) m u)
  have p18585 : (c 25 9 → ¬c 26 9 → False) := fun u h => h (stay 25 9 (by decide) u)
  have p18586 : ((50 ∉ w) → c 25 8 → ¬c 26 9 → False) := fun m u h => h (advance 25 8 (by decide) m u)
  have p18588 : ((50 ∉ w) → c 25 9 → ¬c 26 10 → False) := fun m u h => h (advance 25 9 (by decide) m u)
  have p18589 : (¬f 53 → ¬f 117 → ¬(52 ∉ w) → False) := fun a b n => n (absent 52 (by decide) a b)
  have p18606 : (c 26 9 → ¬c 27 9 → False) := fun u h => h (stay 26 9 (by decide) u)
  have p18607 : ((52 ∉ w) → c 26 8 → ¬c 27 9 → False) := fun m u h => h (advance 26 8 (by decide) m u)
  have p18608 : (c 26 10 → ¬c 27 10 → False) := fun u h => h (stay 26 10 (by decide) u)
  have p18609 : ((52 ∉ w) → c 26 9 → ¬c 27 10 → False) := fun m u h => h (advance 26 9 (by decide) m u)
  have p18627 : (c 27 9 → ¬c 28 9 → False) := fun u h => h (stay 27 9 (by decide) u)
  have p18629 : (c 27 10 → ¬c 28 10 → False) := fun u h => h (stay 27 10 (by decide) u)
  have p18631 : (¬f 57 → ¬f 121 → ¬(56 ∉ w) → False) := fun a b n => n (absent 56 (by decide) a b)
  have p18650 : (c 28 10 → ¬c 29 10 → False) := fun u h => h (stay 28 10 (by decide) u)
  have p18651 : ((56 ∉ w) → c 28 9 → ¬c 29 10 → False) := fun m u h => h (advance 28 9 (by decide) m u)
  have p18671 : (c 29 10 → ¬c 30 10 → False) := fun u h => h (stay 29 10 (by decide) u)
  have p18692 : (c 30 10 → ¬c 31 10 → False) := fun u h => h (stay 30 10 (by decide) u)
  have p54546 : (c 30 10 → False) := fun u0 => p18692 u0 (fun tmp => p54545 tmp)
  have p54547 : (c 29 10 → False) := fun u0 => p18671 u0 (fun tmp => p54546 tmp)
  have p54548 : (c 28 10 → False) := fun u0 => p18650 u0 (fun tmp => p54547 tmp)
  have p54549 : (c 27 10 → False) := fun u0 => p18629 u0 (fun tmp => p54548 tmp)
  have p54550 : (c 26 10 → False) := fun u0 => p18608 u0 (fun tmp => p54549 tmp)
  have p54989 : ((50 ∉ w) → c 25 9 → False) := fun u0 u1 => p18588 u0 u1 (fun tmp => p54550 tmp)
  have p54990 : ((52 ∉ w) → c 26 9 → False) := fun u0 u1 => p18609 u0 u1 (fun tmp => p54549 tmp)
  have p54992 : ((56 ∉ w) → c 28 9 → False) := fun u0 u1 => p18651 u0 u1 (fun tmp => p54547 tmp)
  have p96623 : ((13 ∉ w) → (14 ∉ w) → c 6 3 → ¬c 8 5 → False) := fun u0 u1 u2 u3 => p18177 u0 u2 (fun tmp => p18200 u1 tmp u3)
  have p96624 : (¬f 15 → ¬f 79 → (13 ∉ w) → c 6 3 → ¬c 8 5 → False) := fun u0 u1 u2 u3 u4 => p18190 u0 u1 (fun tmp => p96623 u2 tmp u3 u4)
  have p96625 : (¬f 14 → ¬f 15 → ¬f 78 → ¬f 79 → c 6 3 → ¬c 8 5 → False) := fun u0 u1 u2 u3 u4 u5 => p18169 u0 u2 (fun tmp => p96624 u1 u3 tmp u4 u5)
  have p112399 : (¬f 57 → ¬f 121 → c 28 9 → False) := fun u0 u1 u2 => p18631 u0 u1 (fun tmp => p54992 tmp u2)
  have p112400 : (¬f 57 → f 115 → c 28 9 → False) := fun u0 u1 u2 => p112399 u0 (fun tmp => p6374 u1 tmp) u2
  have p112401 : (¬f 57 → f 115 → c 27 9 → False) := fun u0 u1 u2 => p18627 u2 (fun tmp => p112400 u0 u1 tmp)
  have p112402 : (¬f 51 → ¬f 57 → ¬(50 ∉ w) → c 27 9 → False) := fun u0 u1 u2 u3 => p18568 u0 (fun tmp => p112401 u1 tmp u3) u2
  have p112403 : (¬f 51 → ¬f 57 → ¬(50 ∉ w) → c 26 9 → False) := fun u0 u1 u2 u3 => p18606 u3 (fun tmp => p112402 u0 u1 u2 tmp)
  have p112404 : (¬f 51 → ¬f 57 → c 25 9 → c 26 9 → False) := fun u0 u1 u2 u3 => p112403 u0 u1 (fun tmp => p54989 tmp u2) u3
  have p112405 : (¬f 51 → ¬f 57 → c 25 9 → False) := fun u0 u1 u2 => p18585 u2 (fun tmp => p112404 u0 u1 u2 tmp)
  have p112450 : (f 53 → ¬f 57 → c 25 9 → False) := fun u0 u1 u2 => p112405 (fun tmp => p2971 tmp u0) u1 u2
  have p112451 : (f 53 → c 25 9 → False) := fun u0 u1 => p112450 u0 (fun tmp => p2980 u0 tmp) u1
  have p112452 : (¬f 53 → ¬f 117 → c 26 9 → False) := fun u0 u1 u2 => p18589 u0 u1 (fun tmp => p54990 tmp u2)
  have p112453 : (¬f 53 → ¬f 117 → c 25 9 → False) := fun u0 u1 u2 => p18585 u2 (fun tmp => p112452 u0 u1 tmp)
  have p112454 : (¬f 117 → c 25 9 → False) := fun u0 u1 => p112453 (fun tmp => p112451 tmp u1) u0 u1
  have p112455 : (¬f 51 → f 117 → ¬(50 ∉ w) → False) := fun u0 u1 u2 => p18568 u0 (fun tmp => p6371 tmp u1) u2
  have p112456 : (¬f 51 → ¬(50 ∉ w) → c 25 9 → False) := fun u0 u1 u2 => p112454 (fun tmp => p112455 u0 tmp u1) u2
  have p112457 : (¬f 51 → c 25 9 → False) := fun u0 u1 => p112456 u0 (fun tmp => p54989 tmp u1) u1
  have p112458 : (¬f 57 → f 117 → ¬(56 ∉ w) → False) := fun u0 u1 u2 => p18631 u0 (fun tmp => p6380 u1 tmp) u2
  have p112459 : (¬f 57 → ¬(56 ∉ w) → c 25 9 → False) := fun u0 u1 u2 => p112454 (fun tmp => p112458 u0 tmp u1) u2
  have p112460 : (f 51 → ¬(56 ∉ w) → c 25 9 → False) := fun u0 u1 u2 => p112459 (fun tmp => p2974 u0 tmp) u1 u2
  have p112461 : (¬(56 ∉ w) → c 25 9 → False) := fun u0 u1 => p112457 (fun tmp => p112460 tmp u0 u1) u1
  have p112462 : (c 25 9 → c 28 9 → False) := fun u0 u1 => p112461 (fun tmp => p54992 tmp u1) u0
  have p112463 : (c 25 9 → c 27 9 → False) := fun u0 u1 => p18627 u1 (fun tmp => p112462 u0 tmp)
  have p112464 : (c 25 9 → c 26 9 → False) := fun u0 u1 => p18606 u1 (fun tmp => p112463 u0 tmp)
  have p112465 : (c 25 9 → False) := fun u0 => p18585 u0 (fun tmp => p112464 u0 tmp)
  have p112474 : (f 51 → ¬f 121 → ¬(56 ∉ w) → False) := fun u0 u1 u2 => p18631 (fun tmp => p2974 u0 tmp) u1 u2
  have p112475 : (f 51 → ¬f 121 → c 28 9 → False) := fun u0 u1 u2 => p112474 u0 u1 (fun tmp => p54992 tmp u2)
  have p112476 : (¬f 115 → ¬f 121 → ¬(50 ∉ w) → c 28 9 → False) := fun u0 u1 u2 u3 => p18568 (fun tmp => p112475 tmp u1 u3) u0 u2
  have p112477 : (¬f 115 → ¬f 121 → ¬(50 ∉ w) → c 27 9 → False) := fun u0 u1 u2 u3 => p18627 u3 (fun tmp => p112476 u0 u1 u2 tmp)
  have p112478 : (¬f 115 → ¬f 121 → c 25 8 → ¬c 26 9 → c 27 9 → False) := fun u0 u1 u2 u3 u4 => p112477 u0 u1 (fun tmp => p18586 tmp u2 u3) u4
  have p112479 : (¬f 115 → ¬f 121 → (52 ∉ w) → c 25 8 → c 26 8 → ¬c 26 9 → False) := fun u0 u1 u2 u3 u4 u5 => p18607 u2 u4 (fun tmp => p112478 u0 u1 u3 u5 tmp)
  have p112480 : (¬f 115 → ¬f 121 → (52 ∉ w) → c 25 8 → c 26 8 → False) := fun u0 u1 u2 u3 u4 => p112479 u0 u1 u2 u3 u4 (fun tmp => p54990 u2 tmp)
  have p112481 : (¬f 53 → ¬f 115 → ¬f 117 → ¬f 121 → c 25 8 → c 26 8 → False) := fun u0 u1 u2 u3 u4 u5 => p18589 u0 u2 (fun tmp => p112480 u1 u3 tmp u4 u5)
  have p112482 : (¬f 53 → f 114 → ¬f 115 → ¬f 121 → c 25 8 → c 26 8 → False) := fun u0 u1 u2 u3 u4 u5 => p112481 u0 u2 (fun tmp => p6361 u1 tmp) u3 u4 u5
  have p112483 : (¬f 53 → f 114 → ¬f 121 → c 25 8 → c 26 8 → False) := fun u0 u1 u2 u3 u4 => p112482 u0 u1 (fun tmp => p6357 u1 tmp) u2 u3 u4
  have p112484 : (¬f 53 → f 114 → c 25 8 → c 26 8 → False) := fun u0 u1 u2 u3 => p112483 u0 u1 (fun tmp => p6364 u1 tmp) u2 u3
  have p112485 : (¬f 53 → f 114 → c 25 8 → False) := fun u0 u1 u2 => p18583 u2 (fun tmp => p112484 u0 u1 u2 tmp)
  have p112488 : (¬f 51 → ¬f 57 → c 25 8 → ¬c 26 9 → c 27 9 → False) := fun u0 u1 u2 u3 u4 => p112402 u0 u1 (fun tmp => p18586 tmp u2 u3) u4
  have p112489 : (¬f 51 → ¬f 57 → (52 ∉ w) → c 25 8 → c 26 8 → ¬c 26 9 → False) := fun u0 u1 u2 u3 u4 u5 => p18607 u2 u4 (fun tmp => p112488 u0 u1 u3 u5 tmp)
  have p112490 : (¬f 51 → ¬f 57 → (52 ∉ w) → c 25 8 → c 26 8 → False) := fun u0 u1 u2 u3 u4 => p112489 u0 u1 u2 u3 u4 (fun tmp => p54990 u2 tmp)
  have p112491 : (¬f 51 → ¬f 57 → (52 ∉ w) → c 25 8 → False) := fun u0 u1 u2 u3 => p18583 u3 (fun tmp => p112490 u0 u1 u2 u3 tmp)
  have p112492 : (c 26 9 → ¬c 28 9 → False) := fun u0 u1 => p18606 u0 (fun tmp => p18627 tmp u1)
  have p112493 : ((50 ∉ w) → c 25 8 → ¬c 28 9 → False) := fun u0 u1 u2 => p18586 u0 u1 (fun tmp => p112492 tmp u2)
  have p112494 : ((50 ∉ w) → (56 ∉ w) → c 25 8 → False) := fun u0 u1 u2 => p112493 u0 u2 (fun tmp => p54992 u1 tmp)
  have p112495 : (¬f 51 → ¬f 115 → (56 ∉ w) → c 25 8 → False) := fun u0 u1 u2 u3 => p18568 u0 u1 (fun tmp => p112494 tmp u2 u3)
  have p112496 : (¬f 51 → ¬f 57 → ¬f 115 → ¬f 121 → c 25 8 → False) := fun u0 u1 u2 u3 u4 => p18631 u1 u3 (fun tmp => p112495 u0 u2 tmp u4)
  have p112497 : (¬f 51 → ¬f 57 → f 117 → ¬f 121 → c 25 8 → False) := fun u0 u1 u2 u3 u4 => p112496 u0 u1 (fun tmp => p6371 tmp u2) u3 u4
  have p112498 : (¬f 51 → ¬f 57 → f 117 → c 25 8 → False) := fun u0 u1 u2 u3 => p112497 u0 u1 u2 (fun tmp => p6380 u2 tmp) u3
  have p112499 : (¬f 51 → ¬f 53 → ¬f 57 → ¬(52 ∉ w) → c 25 8 → False) := fun u0 u1 u2 u3 u4 => p18589 u1 (fun tmp => p112498 u0 u2 tmp u4) u3
  have p112500 : (¬f 51 → ¬f 53 → ¬f 57 → c 25 8 → False) := fun u0 u1 u2 u3 => p112499 u0 u1 u2 (fun tmp => p112491 u0 u2 tmp u3) u3
  have p112501 : (f 50 → ¬f 53 → ¬f 57 → c 25 8 → False) := fun u0 u1 u2 u3 => p112500 (fun tmp => p2957 u0 tmp) u1 u2 u3
  have p112502 : (f 50 → ¬f 57 → c 25 8 → False) := fun u0 u1 u2 => p112501 u0 (fun tmp => p2961 u0 tmp) u1 u2
  have p112503 : (f 50 → c 25 8 → False) := fun u0 u1 => p112502 u0 (fun tmp => p2964 u0 tmp) u1
  have p112545 : (¬f 114 → ¬(49 ∉ w) → c 25 8 → False) := fun u0 u1 u2 => p18547 (fun tmp => p112503 tmp u2) u0 u1
  have p112546 : (¬f 114 → c 24 8 → c 25 8 → ¬c 25 9 → False) := fun u0 u1 u2 u3 => p112545 u0 (fun tmp => p18565 tmp u1 u3) u2
  have p112547 : (¬f 114 → c 24 8 → ¬c 25 9 → False) := fun u0 u1 u2 => p18562 u1 (fun tmp => p112546 u0 u1 tmp u2)
  have p112548 : (¬f 114 → c 24 8 → False) := fun u0 u1 => p112547 u0 u1 (fun tmp => p112465 tmp)
  have p112647 : (¬f 51 → f 53 → ¬f 115 → ¬f 121 → c 25 8 → False) := fun u0 u1 u2 u3 u4 => p112496 u0 (fun tmp => p2980 u1 tmp) u2 u3 u4
  have p112648 : (f 53 → ¬f 115 → ¬f 121 → c 25 8 → False) := fun u0 u1 u2 u3 => p112647 (fun tmp => p2971 tmp u0) u0 u1 u2 u3
  have p112649 : (f 114 → ¬f 115 → ¬f 121 → c 25 8 → False) := fun u0 u1 u2 u3 => p112485 (fun tmp => p112648 tmp u1 u2 u3) u0 u3
  have p112650 : (f 114 → ¬f 121 → c 25 8 → False) := fun u0 u1 u2 => p112649 u0 (fun tmp => p6357 u0 tmp) u1 u2
  have p112651 : (f 114 → c 25 8 → False) := fun u0 u1 => p112650 u0 (fun tmp => p6364 u0 tmp) u1
  have p112652 : (c 24 8 → c 25 8 → False) := fun u0 u1 => p112548 (fun tmp => p112651 tmp u1) u0
  have p112653 : (c 24 8 → False) := fun u0 => p18562 u0 (fun tmp => p112652 u0 tmp)
  have p112654 : (c 23 8 → False) := fun u0 => p18541 u0 (fun tmp => p112653 tmp)
  have p112655 : (c 22 8 → False) := fun u0 => p18520 u0 (fun tmp => p112654 tmp)
  have p112656 : (c 21 8 → False) := fun u0 => p18499 u0 (fun tmp => p112655 tmp)
  have p112657 : (c 20 8 → False) := fun u0 => p18478 u0 (fun tmp => p112656 tmp)
  have p112658 : (c 19 8 → False) := fun u0 => p18457 u0 (fun tmp => p112657 tmp)
  have p112659 : (c 18 8 → False) := fun u0 => p18436 u0 (fun tmp => p112658 tmp)
  have p112660 : (c 17 8 → False) := fun u0 => p18415 u0 (fun tmp => p112659 tmp)
  have p112679 : ((44 ∉ w) → c 22 7 → False) := fun u0 u1 => p18521 u0 u1 (fun tmp => p112654 tmp)
  have p112680 : ((32 ∉ w) → c 16 7 → False) := fun u0 u1 => p18395 u0 u1 (fun tmp => p112660 tmp)
  have p112683 : ((41 ∉ w) → c 20 7 → False) := fun u0 u1 => p18479 u0 u1 (fun tmp => p112656 tmp)
  have p112699 : ((28 ∉ w) → c 13 4 → ¬c 15 5 → False) := fun u0 u1 u2 => p18323 u1 (fun tmp => p18347 u0 tmp u2)
  have p112700 : (¬f 29 → ¬f 93 → c 13 4 → ¬c 15 5 → False) := fun u0 u1 u2 u3 => p18337 u0 u1 (fun tmp => p112699 tmp u2 u3)
  have p112808 : ((56 ∉ w) → c 27 9 → False) := fun u0 u1 => p18627 u1 (fun tmp => p54992 u0 tmp)
  have p112809 : ((52 ∉ w) → (56 ∉ w) → c 26 8 → False) := fun u0 u1 u2 => p18607 u0 u2 (fun tmp => p112808 u1 tmp)
  have p112810 : ((50 ∉ w) → (52 ∉ w) → (56 ∉ w) → c 25 7 → False) := fun u0 u1 u2 u3 => p18584 u0 u3 (fun tmp => p112809 u1 u2 tmp)
  have p112811 : (¬f 57 → ¬f 121 → (50 ∉ w) → (52 ∉ w) → c 25 7 → False) := fun u0 u1 u2 u3 u4 => p18631 u0 u1 (fun tmp => p112810 u2 u3 tmp u4)
  have p112812 : (¬f 53 → ¬f 57 → ¬f 117 → ¬f 121 → (50 ∉ w) → c 25 7 → False) := fun u0 u1 u2 u3 u4 u5 => p18589 u0 u2 (fun tmp => p112811 u1 u3 u4 tmp u5)
  have p112813 : (¬f 51 → ¬f 53 → ¬f 57 → ¬f 115 → ¬f 117 → ¬f 121 → c 25 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p18568 u0 u3 (fun tmp => p112812 u1 u2 u4 u5 tmp u6)
  have p187732 : (¬f 42 → ¬f 67 → f 97 → False) := fun u0 u1 u2 => p187731 u0 (fun tmp => p4135 tmp u2) u1 u2
  have p187733 : (¬f 42 → f 97 → False) := fun u0 u1 => p187732 u0 (fun tmp => p4145 tmp u1) u1
  have p190333 : ((49 ∉ w) → c 24 7 → ¬c 26 8 → False) := fun u0 u1 u2 => p18563 u0 u1 (fun tmp => p18583 tmp u2)
  have p190334 : ((49 ∉ w) → (50 ∉ w) → c 24 7 → ¬c 26 9 → False) := fun u0 u1 u2 u3 => p18563 u0 u2 (fun tmp => p18586 u1 tmp u3)
  have p190335 : ((49 ∉ w) → (50 ∉ w) → c 24 7 → ¬c 27 9 → False) := fun u0 u1 u2 u3 => p190334 u0 u1 u2 (fun tmp => p18606 tmp u3)
  have p190336 : ((49 ∉ w) → (50 ∉ w) → (52 ∉ w) → c 24 7 → False) := fun u0 u1 u2 u3 => p190334 u0 u1 u3 (fun tmp => p54990 u2 tmp)
  have p190525 : ((13 ∉ w) → c 6 3 → ¬c 8 4 → False) := fun u0 u1 u2 => p18177 u0 u1 (fun tmp => p18197 tmp u2)
  have p190529 : ((16 ∉ w) → c 7 3 → ¬c 9 4 → False) := fun u0 u1 u2 => p18195 u1 (fun tmp => p18219 u0 tmp u2)
  have p190532 : ((16 ∉ w) → c 8 4 → ¬c 10 5 → False) := fun u0 u1 u2 => p18221 u0 u1 (fun tmp => p18241 tmp u2)
  have p190535 : ((16 ∉ w) → c 8 5 → ¬c 10 6 → False) := fun u0 u1 u2 => p18223 u0 u1 (fun tmp => p18243 tmp u2)
  have p190540 : (c 9 4 → ¬c 11 4 → False) := fun u0 u1 => p18239 u0 (fun tmp => p18260 tmp u1)
  have p190543 : (c 10 6 → ¬c 12 6 → False) := fun u0 u1 => p18264 u0 (fun tmp => p18285 tmp u1)
  have p190550 : (c 11 4 → ¬c 13 4 → False) := fun u0 u1 => p18281 u0 (fun tmp => p18302 tmp u1)
  have p190551 : ((25 ∉ w) → c 11 4 → ¬c 13 5 → False) := fun u0 u1 u2 => p18281 u1 (fun tmp => p18305 u0 tmp u2)
  have p190553 : (c 11 5 → ¬c 13 5 → False) := fun u0 u1 => p18283 u0 (fun tmp => p18304 tmp u1)
  have p190554 : ((25 ∉ w) → c 11 5 → ¬c 13 6 → False) := fun u0 u1 u2 => p18283 u1 (fun tmp => p18307 u0 tmp u2)
  have p190557 : ((25 ∉ w) → c 12 6 → ¬c 14 7 → False) := fun u0 u1 u2 => p18309 u0 u1 (fun tmp => p18329 tmp u2)
  have p190562 : (c 13 5 → ¬c 15 5 → False) := fun u0 u1 => p18325 u0 (fun tmp => p18346 tmp u1)
  have p190563 : ((28 ∉ w) → c 13 5 → ¬c 15 6 → False) := fun u0 u1 u2 => p18325 u1 (fun tmp => p18349 u0 tmp u2)
  have p190566 : (c 13 6 → ¬c 15 6 → False) := fun u0 u1 => p18327 u0 (fun tmp => p18348 tmp u1)
  have p190567 : ((28 ∉ w) → c 13 6 → ¬c 15 7 → False) := fun u0 u1 u2 => p18327 u1 (fun tmp => p18351 u0 tmp u2)
  have p190573 : ((32 ∉ w) → c 15 5 → ¬c 17 6 → False) := fun u0 u1 u2 => p18367 u1 (fun tmp => p18391 u0 tmp u2)
  have p190576 : ((32 ∉ w) → c 15 6 → ¬c 17 7 → False) := fun u0 u1 u2 => p18369 u1 (fun tmp => p18393 u0 tmp u2)
  have p190578 : ((32 ∉ w) → c 15 7 → False) := fun u0 u1 => p18371 u1 (fun tmp => p112680 u0 tmp)
  have p190579 : (c 15 7 → ¬c 17 7 → False) := fun u0 u1 => p18371 u0 (fun tmp => p18392 tmp u1)
  have p190584 : (c 17 6 → ¬c 19 6 → False) := fun u0 u1 => p18411 u0 (fun tmp => p18432 tmp u1)
  have p190588 : (c 17 7 → ¬c 19 7 → False) := fun u0 u1 => p18413 u0 (fun tmp => p18434 tmp u1)
  have p190594 : ((41 ∉ w) → c 19 6 → ¬c 21 7 → False) := fun u0 u1 u2 => p18453 u1 (fun tmp => p18477 u0 tmp u2)
  have p190596 : (c 19 7 → ¬c 21 7 → False) := fun u0 u1 => p18455 u0 (fun tmp => p18476 tmp u1)
  have p190597 : ((41 ∉ w) → c 19 7 → False) := fun u0 u1 => p18455 u1 (fun tmp => p112683 u0 tmp)
  have p190603 : ((44 ∉ w) → c 21 7 → False) := fun u0 u1 => p18497 u1 (fun tmp => p112679 u0 tmp)
  have p190604 : (c 21 7 → ¬c 23 7 → False) := fun u0 u1 => p18497 u0 (fun tmp => p18518 tmp u1)
  have p190615 : ((49 ∉ w) → (52 ∉ w) → c 24 7 → ¬c 27 9 → False) := fun u0 u1 u2 u3 => p190333 u0 u2 (fun tmp => p18607 u1 tmp u3)
  have p190637 : (¬f 42 → ¬f 106 → c 19 7 → False) := fun u0 u1 u2 => p18463 u0 u1 (fun tmp => p190597 tmp u2)
  have p190639 : (¬f 42 → ¬f 106 → c 19 6 → ¬c 21 7 → False) := fun u0 u1 u2 u3 => p18463 u0 u1 (fun tmp => p190594 tmp u2 u3)
  have p190644 : (¬f 45 → ¬f 109 → c 21 7 → False) := fun u0 u1 u2 => p18505 u0 u1 (fun tmp => p190603 tmp u2)
  have p190654 : (¬f 26 → ¬f 90 → c 11 4 → ¬c 13 5 → False) := fun u0 u1 u2 u3 => p18295 u0 u1 (fun tmp => p190551 tmp u2 u3)
  have p190655 : (¬f 26 → ¬f 90 → c 11 5 → ¬c 13 6 → False) := fun u0 u1 u2 u3 => p18295 u0 u1 (fun tmp => p190554 tmp u2 u3)
  have p190656 : (¬f 26 → ¬f 90 → c 12 6 → ¬c 14 7 → False) := fun u0 u1 u2 u3 => p18295 u0 u1 (fun tmp => p190557 tmp u2 u3)
  have p190658 : (¬f 29 → ¬f 93 → c 13 5 → ¬c 15 6 → False) := fun u0 u1 u2 u3 => p18337 u0 u1 (fun tmp => p190563 tmp u2 u3)
  have p190659 : (¬f 29 → ¬f 93 → c 13 6 → ¬c 15 7 → False) := fun u0 u1 u2 u3 => p18337 u0 u1 (fun tmp => p190567 tmp u2 u3)
  have p190666 : (¬f 33 → ¬f 97 → c 15 7 → False) := fun u0 u1 u2 => p18379 u0 u1 (fun tmp => p190578 tmp u2)
  have p190669 : (¬f 33 → ¬f 97 → c 15 5 → ¬c 17 6 → False) := fun u0 u1 u2 u3 => p18379 u0 u1 (fun tmp => p190573 tmp u2 u3)
  have p190670 : (¬f 33 → ¬f 97 → c 15 6 → ¬c 17 7 → False) := fun u0 u1 u2 u3 => p18379 u0 u1 (fun tmp => p190576 tmp u2 u3)
  have p190677 : (¬f 14 → ¬f 78 → c 6 3 → ¬c 8 4 → False) := fun u0 u1 u2 u3 => p18169 u0 u1 (fun tmp => p190525 tmp u2 u3)
  have p190680 : (¬f 15 → ¬f 79 → c 7 3 → ¬c 8 4 → False) := fun u0 u1 u2 u3 => p18190 u0 u1 (fun tmp => p18198 tmp u2 u3)
  have p190685 : (¬f 17 → ¬f 81 → c 7 3 → ¬c 9 4 → False) := fun u0 u1 u2 u3 => p18211 u0 u1 (fun tmp => p190529 tmp u2 u3)
  have p190686 : (¬f 17 → ¬f 81 → c 8 4 → ¬c 10 5 → False) := fun u0 u1 u2 u3 => p18211 u0 u1 (fun tmp => p190532 tmp u2 u3)
  have p190687 : (¬f 17 → ¬f 81 → c 8 5 → ¬c 10 6 → False) := fun u0 u1 u2 u3 => p18211 u0 u1 (fun tmp => p190535 tmp u2 u3)
  have p190708 : (¬f 50 → ¬f 114 → (50 ∉ w) → c 24 7 → ¬c 27 9 → False) := fun u0 u1 u2 u3 u4 => p18547 u0 u1 (fun tmp => p190335 tmp u2 u3 u4)
  have p190709 : (¬f 50 → ¬f 114 → (50 ∉ w) → (52 ∉ w) → c 24 7 → False) := fun u0 u1 u2 u3 u4 => p18547 u0 u1 (fun tmp => p190336 tmp u2 u3 u4)
  have p190710 : (¬f 50 → ¬f 114 → (52 ∉ w) → c 24 7 → ¬c 27 9 → False) := fun u0 u1 u2 u3 u4 => p18547 u0 u1 (fun tmp => p190615 tmp u2 u3 u4)
  have p190714 : (¬f 50 → ¬f 51 → ¬f 114 → ¬f 115 → c 24 7 → ¬c 27 9 → False) := fun u0 u1 u2 u3 u4 u5 => p18568 u1 u3 (fun tmp => p190708 u0 u2 tmp u4 u5)
  have p190715 : (¬f 50 → ¬f 51 → ¬f 114 → ¬f 115 → (52 ∉ w) → c 24 7 → False) := fun u0 u1 u2 u3 u4 u5 => p18568 u1 u3 (fun tmp => p190709 u0 u2 tmp u4 u5)
  have p190718 : (¬f 50 → ¬f 53 → ¬f 114 → ¬f 117 → c 24 7 → ¬c 27 9 → False) := fun u0 u1 u2 u3 u4 u5 => p18589 u1 u3 (fun tmp => p190710 u0 u2 tmp u4 u5)
  have p190721 : (¬f 50 → ¬f 51 → ¬f 53 → ¬f 114 → ¬f 115 → ¬f 117 → c 24 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p18589 u2 u5 (fun tmp => p190715 u0 u1 u3 u4 tmp u6)
  have p190726 : (¬f 57 → ¬f 121 → c 27 9 → False) := fun u0 u1 u2 => p18631 u0 u1 (fun tmp => p112808 tmp u2)
  have p206451 : (c 10 5 → ¬c 13 5 → False) := fun u0 u1 => p18262 u0 (fun tmp => p190553 tmp u1)
  have p206452 : (¬f 29 → ¬f 93 → c 10 5 → ¬c 15 6 → False) := fun u0 u1 u2 u3 => p206451 u2 (fun tmp => p190658 u0 u1 tmp u3)
  have p206453 : (¬f 17 → ¬f 29 → ¬f 81 → ¬f 93 → c 8 4 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 => p190686 u0 u2 u4 (fun tmp => p206452 u1 u3 tmp u5)
  have p207681 : (¬f 17 → ¬f 81 → c 8 4 → ¬c 13 5 → False) := fun u0 u1 u2 u3 => p190686 u0 u1 u2 (fun tmp => p206451 tmp u3)
  have p208681 : (f 14 → ¬f 79 → c 7 3 → ¬c 8 4 → False) := fun u0 u1 u2 u3 => p190680 (fun tmp => p690 u0 tmp) u1 u2 u3
  have p208682 : (¬f 78 → ¬f 79 → c 6 3 → c 7 3 → ¬c 8 4 → False) := fun u0 u1 u2 u3 u4 => p190677 (fun tmp => p208681 tmp u1 u3 u4) u0 u2 u4
  have p208683 : (¬f 78 → ¬f 79 → c 6 3 → ¬c 8 4 → False) := fun u0 u1 u2 u3 => p18174 u2 (fun tmp => p208682 u0 u1 u2 tmp u3)
  have p209525 : (¬f 29 → ¬f 93 → c 11 4 → ¬c 15 5 → False) := fun u0 u1 u2 u3 => p190550 u2 (fun tmp => p112700 u0 u1 tmp u3)
  have p209526 : (¬f 29 → ¬f 93 → c 9 4 → ¬c 15 5 → False) := fun u0 u1 u2 u3 => p190540 u2 (fun tmp => p209525 u0 u1 tmp u3)
  have p209527 : (f 14 → ¬f 93 → c 9 4 → ¬c 15 5 → False) := fun u0 u1 u2 u3 => p209526 (fun tmp => p699 u0 tmp) u1 u2 u3
  have p209950 : (¬f 17 → ¬f 81 → c 8 4 → ¬c 11 5 → False) := fun u0 u1 u2 u3 => p190686 u0 u1 u2 (fun tmp => p18262 tmp u3)
  have p213786 : (¬f 45 → ¬f 109 → c 19 7 → False) := fun u0 u1 u2 => p190596 u2 (fun tmp => p190644 u0 u1 tmp)
  have p232913 : (¬f 14 → ¬f 17 → ¬f 78 → ¬f 81 → c 6 3 → ¬c 13 5 → False) := fun u0 u1 u2 u3 u4 u5 => p190677 u0 u2 u4 (fun tmp => p207681 u1 u3 tmp u5)
  have p232914 : (¬f 14 → ¬f 17 → ¬f 29 → ¬f 78 → ¬f 81 → ¬f 93 → c 6 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p232913 u0 u1 u3 u4 u6 (fun tmp => p190658 u2 u5 tmp u7)
  have p265786 : (¬f 45 → ¬f 109 → c 17 7 → False) := fun u0 u1 u2 => p190588 u2 (fun tmp => p213786 u0 u1 tmp)
  have p270732 : (f 14 → ¬f 17 → ¬f 81 → ¬f 93 → c 8 4 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 => p206453 u1 (fun tmp => p699 u0 tmp) u2 u3 u4 u5
  have p270733 : (f 14 → ¬f 15 → ¬f 17 → ¬f 79 → ¬f 81 → ¬f 93 → c 7 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p190680 u1 u3 u6 (fun tmp => p270732 u0 u2 u4 u5 tmp u7)
  have p279089 : (f 14 → ¬f 17 → ¬f 81 → ¬f 93 → c 7 3 → ¬c 15 5 → False) := fun u0 u1 u2 u3 u4 u5 => p190685 u1 u2 u4 (fun tmp => p209527 u0 u3 tmp u5)
  have p279090 : (¬f 17 → ¬f 78 → ¬f 81 → ¬f 93 → c 6 3 → c 7 3 → ¬c 8 4 → ¬c 15 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p190677 (fun tmp => p279089 tmp u0 u2 u3 u5 u7) u1 u4 u6
  have p279091 : (¬f 17 → ¬f 78 → ¬f 81 → ¬f 93 → c 6 3 → ¬c 8 4 → ¬c 15 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p18174 u4 (fun tmp => p279090 u0 u1 u2 u3 u4 tmp u5 u6)
  have p279092 : (¬f 17 → ¬f 78 → ¬f 81 → ¬f 93 → c 6 3 → ¬c 10 5 → ¬c 15 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p279091 u0 u1 u2 u3 u4 (fun tmp => p190686 u0 u2 tmp u5) u6
  have p279093 : (¬f 17 → ¬f 78 → ¬f 81 → ¬f 93 → c 6 3 → ¬c 11 5 → ¬c 15 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p279092 u0 u1 u2 u3 u4 (fun tmp => p18262 tmp u5) u6
  have p279094 : (¬f 17 → ¬f 78 → ¬f 81 → ¬f 93 → c 6 3 → ¬c 13 5 → ¬c 15 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p279093 u0 u1 u2 u3 u4 (fun tmp => p190553 tmp u5) u6
  have p279095 : (¬f 17 → ¬f 78 → ¬f 81 → ¬f 93 → c 6 3 → ¬c 15 5 → False) := fun u0 u1 u2 u3 u4 u5 => p279094 u0 u1 u2 u3 u4 (fun tmp => p190562 tmp u5) u5
  have p279123 : (¬f 15 → ¬f 17 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 93 → c 6 3 → c 7 3 → ¬c 8 5 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p96625 (fun tmp => p270733 tmp u0 u1 u3 u4 u5 u7 u9) u0 u2 u3 u6 u8
  have p279124 : (¬f 15 → ¬f 17 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 93 → c 6 3 → ¬c 8 5 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p18174 u6 (fun tmp => p279123 u0 u1 u2 u3 u4 u5 u6 tmp u7 u8)
  have p279125 : (¬f 15 → ¬f 17 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 93 → c 6 3 → ¬c 10 6 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p279124 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p190687 u1 u4 tmp u7) u8
  have p279126 : (¬f 15 → ¬f 17 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 93 → c 6 3 → ¬c 12 6 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p279125 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p190543 tmp u7) u8
  have p279127 : (¬f 15 → ¬f 17 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 93 → c 6 3 → ¬c 13 6 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p279126 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p18306 tmp u7) u8
  have p279128 : (¬f 15 → ¬f 17 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 93 → c 6 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p279127 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p190566 tmp u7) u7
  have p300773 : (¬f 14 → ¬f 17 → f 45 → ¬f 78 → ¬f 81 → ¬f 93 → c 6 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p232914 u0 u1 (fun tmp => p720 tmp u2) u3 u4 u5 u6 u7
  have p300774 : (¬f 17 → f 45 → ¬f 78 → ¬f 81 → ¬f 93 → c 6 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p300773 (fun tmp => p700 tmp u1) u0 u1 u2 u3 u4 u5 u6
  have p303319 : (¬f 15 → ¬f 17 → ¬f 79 → ¬f 81 → c 7 3 → ¬c 11 5 → False) := fun u0 u1 u2 u3 u4 u5 => p190680 u0 u2 u4 (fun tmp => p209950 u1 u3 tmp u5)
  have p303961 : (f 15 → ¬f 109 → c 21 7 → False) := fun u0 u1 u2 => p190644 (fun tmp => p710 u0 tmp) u1 u2
  have p303962 : (¬f 14 → ¬f 78 → ¬f 79 → ¬f 109 → c 6 3 → ¬c 8 5 → c 21 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p96625 u0 (fun tmp => p303961 tmp u3 u6) u1 u2 u4 u5
  have p303963 : (¬f 14 → ¬f 78 → ¬f 79 → f 93 → c 6 3 → ¬c 8 5 → c 21 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p303962 u0 u1 u2 (fun tmp => p4750 u3 tmp) u4 u5 u6
  have p303964 : (¬f 14 → ¬f 78 → f 93 → c 6 3 → ¬c 8 5 → c 21 7 → False) := fun u0 u1 u2 u3 u4 u5 => p303963 u0 u1 (fun tmp => p4739 tmp u2) u2 u3 u4 u5
  have p304246 : (¬f 57 → f 117 → c 27 9 → False) := fun u0 u1 u2 => p190726 u0 (fun tmp => p6380 u1 tmp) u2
  have p304247 : (¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → ¬f 114 → ¬f 115 → c 24 7 → c 27 9 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p190721 u0 u1 u2 u4 u5 (fun tmp => p304246 u3 tmp u7) u6
  have p304248 : (¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → ¬f 114 → ¬f 115 → c 24 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p190714 u0 u1 u4 u5 u6 (fun tmp => p304247 u0 u1 u2 u3 u4 u5 u6 tmp)
  have p304438 : (¬f 15 → ¬f 17 → ¬f 81 → f 93 → c 7 3 → ¬c 11 5 → False) := fun u0 u1 u2 u3 u4 u5 => p303319 u0 u1 (fun tmp => p4739 tmp u3) u2 u4 u5
  have p304439 : (¬f 15 → ¬f 17 → ¬f 81 → f 93 → c 7 3 → ¬c 13 5 → False) := fun u0 u1 u2 u3 u4 u5 => p304438 u0 u1 u2 u3 u4 (fun tmp => p190553 tmp u5)
  have p304440 : (¬f 15 → ¬f 17 → ¬f 78 → ¬f 81 → c 6 3 → c 7 3 → ¬c 13 5 → ¬c 15 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p279095 u1 u2 u3 (fun tmp => p304439 u0 u1 u3 tmp u5 u6) u4 u7
  have p304441 : (¬f 15 → ¬f 17 → ¬f 78 → ¬f 81 → c 6 3 → c 7 3 → ¬c 15 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p304440 u0 u1 u2 u3 u4 u5 (fun tmp => p190562 tmp u6) u6
  have p304442 : (f 14 → ¬f 15 → ¬f 17 → ¬f 81 → c 6 3 → c 7 3 → ¬c 15 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p304441 u1 u2 (fun tmp => p731 u0 tmp) u3 u4 u5 u6
  have p304443 : (f 14 → ¬f 17 → ¬f 81 → c 6 3 → c 7 3 → ¬c 15 5 → False) := fun u0 u1 u2 u3 u4 u5 => p304442 u0 (fun tmp => p690 u0 tmp) u1 u2 u3 u4 u5
  have p304444 : (f 14 → ¬f 17 → ¬f 81 → c 6 3 → ¬c 15 5 → False) := fun u0 u1 u2 u3 u4 => p18174 u3 (fun tmp => p304443 u0 u1 u2 u3 tmp u4)
  have p359231 : (¬f 15 → ¬f 17 → ¬f 78 → ¬f 81 → ¬f 93 → f 109 → c 6 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p279128 u0 u1 u2 (fun tmp => p4740 tmp u5) u3 u4 u6 u7
  have p359232 : (¬f 15 → ¬f 17 → ¬f 78 → ¬f 81 → f 109 → c 6 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p359231 u0 u1 u2 u3 (fun tmp => p4750 tmp u4) u4 u5 u6
  have p359233 : (¬f 15 → ¬f 17 → ¬f 45 → ¬f 78 → ¬f 81 → c 6 3 → ¬c 15 6 → c 21 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p190644 u2 (fun tmp => p359232 u0 u1 u3 u4 tmp u5 u6) u7
  have p359234 : (¬f 15 → ¬f 17 → ¬f 42 → ¬f 45 → ¬f 78 → ¬f 81 → ¬f 106 → c 6 3 → ¬c 15 6 → c 19 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p190639 u2 u6 u9 (fun tmp => p359233 u0 u1 u3 u4 u5 u7 u8 tmp)
  have p359235 : (¬f 15 → ¬f 17 → ¬f 42 → ¬f 45 → ¬f 78 → ¬f 81 → ¬f 106 → c 6 3 → ¬c 15 6 → c 17 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p190584 u9 (fun tmp => p359234 u0 u1 u2 u3 u4 u5 u6 u7 u8 tmp)
  have p359236 : (¬f 15 → ¬f 17 → ¬f 33 → ¬f 42 → ¬f 45 → ¬f 78 → ¬f 81 → ¬f 97 → ¬f 106 → c 6 3 → c 15 5 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p190669 u2 u7 u10 (fun tmp => p359235 u0 u1 u3 u4 u5 u6 u8 u9 u11 tmp)
  have p359237 : (f 14 → ¬f 15 → ¬f 17 → ¬f 33 → ¬f 42 → ¬f 45 → ¬f 78 → ¬f 81 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p304444 u0 u2 u7 u10 (fun tmp => p359236 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 tmp u11)
  have p359238 : (f 14 → ¬f 15 → ¬f 17 → ¬f 33 → ¬f 42 → ¬f 45 → ¬f 78 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p359237 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p17205 u4 tmp u8) u7 u8 u9 u10
  have p359239 : (f 14 → ¬f 15 → ¬f 33 → ¬f 42 → ¬f 45 → ¬f 78 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p359238 u0 u1 (fun tmp => p17204 tmp u3 u7) u2 u3 u4 u5 u6 u7 u8 u9
  have p359240 : (f 14 → ¬f 15 → ¬f 33 → ¬f 42 → ¬f 45 → ¬f 78 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 17 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p359239 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun tmp => p190670 u2 u6 tmp u9)
  have p359241 : (f 14 → ¬f 15 → ¬f 33 → ¬f 42 → ¬f 45 → ¬f 78 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 19 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p359240 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun tmp => p190588 tmp u9)
  have p359242 : (f 14 → ¬f 15 → ¬f 33 → ¬f 42 → ¬f 45 → ¬f 78 → ¬f 97 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p359241 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun tmp => p190637 u3 u7 tmp)
  have p359243 : (f 14 → ¬f 15 → ¬f 33 → ¬f 42 → ¬f 45 → ¬f 78 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p359242 u0 u1 u2 u3 u4 u5 (fun tmp => p187733 u3 tmp) u6 u7
  have p359244 : (f 14 → ¬f 15 → ¬f 42 → ¬f 45 → ¬f 78 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p359243 u0 u1 (fun tmp => p17311 tmp u2 u5) u2 u3 u4 u5 u6
  have p359245 : (f 14 → ¬f 15 → ¬f 42 → ¬f 45 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 => p359244 u0 u1 u2 u3 (fun tmp => p731 u0 tmp) u4 u5
  have p359255 : (¬f 42 → ¬f 106 → c 17 6 → ¬c 21 7 → False) := fun u0 u1 u2 u3 => p190584 u2 (fun tmp => p190639 u0 u1 tmp u3)
  have p359256 : (¬f 14 → ¬f 42 → ¬f 78 → f 93 → ¬f 106 → c 6 3 → ¬c 8 5 → c 17 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p359255 u1 u4 u7 (fun tmp => p303964 u0 u2 u3 u5 u6 tmp)
  have p359257 : (¬f 14 → ¬f 33 → ¬f 42 → ¬f 78 → f 93 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 8 5 → c 15 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p190669 u1 u5 u9 (fun tmp => p359256 u0 u2 u3 u4 u6 u7 u8 tmp)
  have p359258 : (¬f 14 → ¬f 29 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 8 5 → c 13 5 → c 15 5 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p190658 u1 (fun tmp => p359257 u0 u2 u3 u4 tmp u5 u6 u7 u8 u10) u9 u11
  have p359259 : (¬f 14 → ¬f 29 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 8 5 → c 13 5 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p190562 u9 (fun tmp => p359258 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 tmp u10)
  have p359260 : (¬f 14 → ¬f 29 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 8 5 → c 11 5 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p190553 u9 (fun tmp => p359259 u0 u1 u2 u3 u4 u5 u6 u7 u8 tmp u10)
  have p359261 : (¬f 14 → ¬f 29 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 8 5 → c 10 5 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p18262 u9 (fun tmp => p359260 u0 u1 u2 u3 u4 u5 u6 u7 u8 tmp u10)
  have p359262 : (¬f 14 → ¬f 17 → ¬f 29 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 81 → ¬f 97 → ¬f 106 → c 6 3 → c 8 4 → ¬c 8 5 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p190686 u1 u6 u10 (fun tmp => p359261 u0 u2 u3 u4 u5 u7 u8 u9 u11 tmp u12)
  have p359263 : (¬f 14 → ¬f 17 → ¬f 29 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 8 5 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p208683 u5 u6 u10 (fun tmp => p359262 u0 u1 u2 u3 u4 u5 u7 u8 u9 u10 tmp u11 u12)
  have p359264 : (¬f 14 → ¬f 17 → ¬f 29 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 10 6 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p359263 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun tmp => p190687 u1 u7 tmp u11) u12
  have p359265 : (¬f 14 → ¬f 17 → ¬f 29 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 12 6 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p359264 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun tmp => p190543 tmp u11) u12
  have p359266 : (¬f 14 → ¬f 17 → ¬f 29 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 13 6 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p359265 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun tmp => p18306 tmp u11) u12
  have p359267 : (¬f 14 → ¬f 17 → ¬f 29 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p359266 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun tmp => p190566 tmp u11) u11
  have p359268 : (¬f 14 → ¬f 17 → ¬f 29 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 17 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p359267 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun tmp => p190670 u3 u8 tmp u11)
  have p359269 : (¬f 14 → ¬f 17 → ¬f 29 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 19 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p359268 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun tmp => p190588 tmp u11)
  have p359270 : (¬f 14 → ¬f 17 → ¬f 29 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 97 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p359269 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun tmp => p190637 u4 u9 tmp)
  have p359271 : (¬f 14 → ¬f 17 → ¬f 29 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p359270 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p187733 u4 tmp) u8 u9
  have p359272 : (¬f 14 → ¬f 17 → ¬f 29 → ¬f 42 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p359271 u0 u1 u2 (fun tmp => p17311 tmp u3 u7) u3 u4 u5 u6 u7 u8
  have p359273 : (¬f 14 → ¬f 17 → ¬f 29 → ¬f 42 → ¬f 78 → ¬f 79 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p359272 u0 u1 u2 u3 u4 u5 (fun tmp => p17205 u3 tmp u6) u6 u7
  have p359274 : (¬f 14 → ¬f 29 → ¬f 42 → ¬f 78 → ¬f 79 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p359273 u0 (fun tmp => p17204 tmp u2 u5) u1 u2 u3 u4 u5 u6
  have p359275 : (¬f 14 → f 15 → ¬f 29 → ¬f 42 → ¬f 78 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p359274 u0 u2 u3 u4 (fun tmp => p734 u1 tmp) u5 u6
  have p359276 : (¬f 14 → f 15 → ¬f 42 → ¬f 78 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 => p359275 u0 u1 (fun tmp => p709 u1 tmp) u2 u3 u4 u5
  have p359277 : (f 15 → ¬f 42 → ¬f 78 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 => p359276 (fun tmp => p690 tmp u0) u0 u1 u2 u3 u4
  have p359278 : (¬f 33 → ¬f 42 → ¬f 97 → ¬f 106 → c 15 5 → ¬c 21 7 → False) := fun u0 u1 u2 u3 u4 u5 => p190669 u0 u2 u4 (fun tmp => p359255 u1 u3 tmp u5)
  have p359279 : (¬f 33 → ¬f 42 → ¬f 45 → ¬f 97 → ¬f 106 → ¬f 109 → c 15 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p359278 u0 u1 u3 u4 u6 (fun tmp => p190644 u2 u5 tmp)
  have p359280 : (¬f 29 → ¬f 33 → ¬f 42 → ¬f 45 → ¬f 93 → ¬f 97 → ¬f 106 → ¬f 109 → c 13 4 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p112700 u0 u4 u8 (fun tmp => p359279 u1 u2 u3 u5 u6 u7 tmp)
  have p359281 : (¬f 29 → ¬f 33 → ¬f 42 → ¬f 45 → f 78 → ¬f 93 → ¬f 97 → ¬f 106 → c 13 4 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p359280 u0 u1 u2 u3 u5 u6 u7 (fun tmp => p4730 u4 tmp) u8
  have p359282 : (¬f 29 → ¬f 33 → ¬f 42 → ¬f 45 → f 78 → ¬f 97 → ¬f 106 → c 13 4 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p359281 u0 u1 u2 u3 u4 (fun tmp => p4729 u4 tmp) u5 u6 u7
  have p359283 : (f 15 → ¬f 29 → ¬f 33 → ¬f 42 → ¬f 45 → ¬f 97 → ¬f 106 → c 6 3 → c 13 4 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p359277 u0 u3 (fun tmp => p359282 u1 u2 u3 u4 tmp u5 u6 u8) u6 u7
  have p359284 : (f 15 → ¬f 33 → ¬f 42 → ¬f 45 → ¬f 97 → ¬f 106 → c 6 3 → c 13 4 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p359283 u0 (fun tmp => p709 u0 tmp) u1 u2 u3 u4 u5 u6 u7
  have p359285 : (f 15 → ¬f 33 → ¬f 42 → ¬f 97 → ¬f 106 → c 6 3 → c 13 4 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p359284 u0 u1 u2 (fun tmp => p710 u0 tmp) u3 u4 u5 u6
  have p359286 : (f 15 → ¬f 33 → ¬f 42 → ¬f 106 → c 6 3 → c 13 4 → False) := fun u0 u1 u2 u3 u4 u5 => p359285 u0 u1 u2 (fun tmp => p187733 u2 tmp) u3 u4 u5
  have p359287 : (f 15 → ¬f 42 → ¬f 106 → c 6 3 → c 13 4 → False) := fun u0 u1 u2 u3 u4 => p359286 u0 (fun tmp => p17311 tmp u1 u2) u1 u2 u3 u4
  have p359288 : (f 15 → ¬f 42 → ¬f 106 → c 6 3 → c 11 4 → False) := fun u0 u1 u2 u3 u4 => p190550 u4 (fun tmp => p359287 u0 u1 u2 u3 tmp)
  have p359289 : (f 15 → ¬f 42 → ¬f 106 → c 6 3 → c 9 4 → False) := fun u0 u1 u2 u3 u4 => p190540 u4 (fun tmp => p359288 u0 u1 u2 u3 tmp)
  have p359290 : (f 15 → ¬f 17 → ¬f 42 → ¬f 81 → ¬f 106 → c 6 3 → c 7 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p190685 u1 u3 u6 (fun tmp => p359289 u0 u2 u4 u5 tmp)
  have p359291 : (f 15 → ¬f 17 → ¬f 42 → ¬f 81 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 => p18174 u5 (fun tmp => p359290 u0 u1 u2 u3 u4 u5 tmp)
  have p359292 : (f 15 → ¬f 17 → ¬f 42 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 => p359291 u0 u1 u2 (fun tmp => p17205 u2 tmp u3) u3 u4
  have p359293 : (f 15 → ¬f 42 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 => p359292 u0 (fun tmp => p17204 tmp u1 u2) u1 u2 u3
  have p359294 : (¬f 42 → ¬f 45 → ¬f 106 → ¬f 109 → c 19 6 → False) := fun u0 u1 u2 u3 u4 => p190639 u0 u2 u4 (fun tmp => p190644 u1 u3 tmp)
  have p359295 : (¬f 42 → ¬f 45 → ¬f 106 → ¬f 109 → c 17 6 → False) := fun u0 u1 u2 u3 u4 => p190584 u4 (fun tmp => p359294 u0 u1 u2 u3 tmp)
  have p359296 : (f 29 → ¬f 42 → ¬f 106 → ¬f 109 → c 17 6 → False) := fun u0 u1 u2 u3 u4 => p359295 u1 (fun tmp => p720 u0 tmp) u2 u3 u4
  have p359297 : (f 29 → ¬f 33 → ¬f 42 → ¬f 97 → ¬f 106 → ¬f 109 → c 15 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p190669 u1 u3 u6 (fun tmp => p359296 u0 u2 u4 u5 tmp)
  have p359298 : (¬f 33 → ¬f 42 → ¬f 93 → ¬f 97 → ¬f 106 → ¬f 109 → c 13 5 → c 15 5 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p190658 (fun tmp => p359297 tmp u0 u1 u3 u4 u5 u7) u2 u6 u8
  have p359299 : (¬f 33 → ¬f 42 → ¬f 93 → ¬f 97 → ¬f 106 → ¬f 109 → c 13 5 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p190562 u6 (fun tmp => p359298 u0 u1 u2 u3 u4 u5 u6 tmp u7)
  have p359300 : (¬f 33 → ¬f 42 → ¬f 93 → ¬f 97 → ¬f 106 → ¬f 109 → c 11 5 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p190553 u6 (fun tmp => p359299 u0 u1 u2 u3 u4 u5 tmp u7)
  have p359301 : (¬f 33 → ¬f 42 → ¬f 93 → ¬f 97 → ¬f 106 → ¬f 109 → c 10 5 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p18262 u6 (fun tmp => p359300 u0 u1 u2 u3 u4 u5 tmp u7)
  have p359302 : (¬f 17 → ¬f 33 → ¬f 42 → ¬f 81 → ¬f 93 → ¬f 97 → ¬f 106 → ¬f 109 → c 8 4 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p190686 u0 u3 u8 (fun tmp => p359301 u1 u2 u4 u5 u6 u7 tmp u9)
  have p359303 : (¬f 15 → ¬f 17 → ¬f 33 → ¬f 42 → ¬f 79 → ¬f 81 → ¬f 93 → ¬f 97 → ¬f 106 → ¬f 109 → c 7 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p190680 u0 u4 u10 (fun tmp => p359302 u1 u2 u3 u5 u6 u7 u8 u9 tmp u11)
  have p359304 : (¬f 15 → ¬f 17 → ¬f 33 → ¬f 42 → f 78 → ¬f 79 → ¬f 81 → ¬f 93 → ¬f 97 → ¬f 106 → c 7 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p359303 u0 u1 u2 u3 u5 u6 u7 u8 u9 (fun tmp => p4730 u4 tmp) u10 u11
  have p359305 : (¬f 15 → ¬f 17 → ¬f 33 → ¬f 42 → f 78 → ¬f 81 → ¬f 93 → ¬f 97 → ¬f 106 → c 7 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p359304 u0 u1 u2 u3 u4 (fun tmp => p4720 u4 tmp) u5 u6 u7 u8 u9 u10
  have p359306 : (¬f 15 → ¬f 17 → ¬f 33 → ¬f 42 → f 78 → ¬f 81 → ¬f 97 → ¬f 106 → c 7 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p359305 u0 u1 u2 u3 u4 u5 (fun tmp => p4729 u4 tmp) u6 u7 u8 u9
  have p359307 : (¬f 15 → ¬f 17 → ¬f 33 → ¬f 42 → f 78 → ¬f 97 → ¬f 106 → c 7 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p359306 u0 u1 u2 u3 u4 (fun tmp => p17205 u3 tmp u6) u5 u6 u7 u8
  have p359308 : (¬f 15 → ¬f 33 → ¬f 42 → f 78 → ¬f 97 → ¬f 106 → c 7 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p359307 u0 (fun tmp => p17204 tmp u2 u5) u1 u2 u3 u4 u5 u6 u7
  have p359309 : (¬f 15 → ¬f 33 → ¬f 42 → f 78 → ¬f 97 → ¬f 106 → c 7 3 → ¬c 17 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p359308 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p190670 u1 u4 tmp u7)
  have p359310 : (¬f 15 → ¬f 33 → ¬f 42 → f 78 → ¬f 97 → ¬f 106 → c 7 3 → ¬c 19 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p359309 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p190588 tmp u7)
  have p359311 : (¬f 15 → ¬f 33 → ¬f 42 → f 78 → ¬f 97 → ¬f 106 → c 7 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p359310 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p190637 u2 u5 tmp)
  have p359312 : (¬f 15 → ¬f 33 → ¬f 42 → f 78 → ¬f 106 → c 7 3 → False) := fun u0 u1 u2 u3 u4 u5 => p359311 u0 u1 u2 u3 (fun tmp => p187733 u2 tmp) u4 u5
  have p359313 : (¬f 15 → ¬f 42 → f 78 → ¬f 106 → c 7 3 → False) := fun u0 u1 u2 u3 u4 => p359312 u0 (fun tmp => p17311 tmp u1 u3) u1 u2 u3 u4
  have p359314 : (¬f 17 → ¬f 78 → ¬f 81 → ¬f 93 → ¬f 109 → c 6 3 → ¬c 15 6 → c 21 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p190644 (fun tmp => p300774 u0 tmp u1 u2 u3 u5 u6) u4 u7
  have p359315 : (¬f 17 → ¬f 42 → ¬f 78 → ¬f 81 → ¬f 93 → ¬f 106 → ¬f 109 → c 6 3 → ¬c 15 6 → c 19 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p190639 u1 u5 u9 (fun tmp => p359314 u0 u2 u3 u4 u6 u7 u8 tmp)
  have p359316 : (¬f 17 → ¬f 42 → ¬f 78 → ¬f 81 → ¬f 93 → ¬f 106 → ¬f 109 → c 6 3 → ¬c 15 6 → c 17 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p190584 u9 (fun tmp => p359315 u0 u1 u2 u3 u4 u5 u6 u7 u8 tmp)
  have p359317 : (¬f 17 → ¬f 42 → ¬f 78 → f 79 → ¬f 81 → ¬f 93 → ¬f 106 → c 6 3 → ¬c 15 6 → c 17 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p359316 u0 u1 u2 u4 u5 u6 (fun tmp => p4740 u3 tmp) u7 u8 u9
  have p359318 : (¬f 17 → ¬f 33 → ¬f 42 → ¬f 78 → f 79 → ¬f 81 → ¬f 93 → ¬f 97 → ¬f 106 → c 6 3 → c 15 5 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p190669 u1 u7 u10 (fun tmp => p359317 u0 u2 u3 u4 u5 u6 u8 u9 u11 tmp)
  have p359319 : (¬f 15 → ¬f 17 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 81 → ¬f 93 → ¬f 97 → ¬f 106 → c 6 3 → c 15 5 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p279128 u0 u1 u4 (fun tmp => p359318 u1 u2 u3 u4 tmp u5 u6 u7 u8 u9 u10 u11) u5 u6 u9 u11
  have p359320 : (¬f 15 → ¬f 17 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 81 → ¬f 93 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p279095 u1 u4 u5 u6 u9 (fun tmp => p359319 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 tmp u10)
  have p359321 : (¬f 15 → ¬f 17 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 93 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p359320 u0 u1 u2 u3 u4 (fun tmp => p17205 u3 tmp u7) u5 u6 u7 u8 u9
  have p359322 : (¬f 15 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 93 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p359321 u0 (fun tmp => p17204 tmp u2 u6) u1 u2 u3 u4 u5 u6 u7 u8
  have p359323 : (¬f 15 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 93 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 17 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p359322 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p190670 u1 u5 tmp u8)
  have p359324 : (¬f 15 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 93 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 19 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p359323 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p190588 tmp u8)
  have p359325 : (¬f 15 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 93 → ¬f 97 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p359324 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p190637 u2 u6 tmp)
  have p359326 : (¬f 15 → ¬f 33 → ¬f 42 → ¬f 78 → ¬f 93 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p359325 u0 u1 u2 u3 u4 (fun tmp => p187733 u2 tmp) u5 u6
  have p359327 : (¬f 15 → ¬f 42 → ¬f 78 → ¬f 93 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 => p359326 u0 (fun tmp => p17311 tmp u1 u4) u1 u2 u3 u4 u5
  have p359328 : (¬f 15 → ¬f 42 → ¬f 93 → ¬f 106 → c 6 3 → c 7 3 → False) := fun u0 u1 u2 u3 u4 u5 => p359327 u0 u1 (fun tmp => p359313 u0 u1 tmp u3 u5) u2 u3 u4
  have p359329 : (¬f 15 → ¬f 42 → ¬f 93 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 => p18174 u4 (fun tmp => p359328 u0 u1 u2 u3 u4 tmp)
  have p359330 : (f 14 → ¬f 15 → ¬f 42 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 => p359245 u0 u1 u2 (fun tmp => p700 u0 tmp) u3 u4
  have p359331 : (¬f 15 → ¬f 42 → ¬f 78 → ¬f 79 → ¬f 106 → c 6 3 → ¬c 8 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p96625 (fun tmp => p359330 tmp u0 u1 u4 u5) u0 u2 u3 u5 u6
  have p359332 : (¬f 15 → ¬f 42 → ¬f 78 → f 93 → ¬f 106 → c 6 3 → ¬c 8 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p359331 u0 u1 u2 (fun tmp => p4739 tmp u3) u4 u5 u6
  have p359333 : (¬f 15 → ¬f 42 → ¬f 78 → ¬f 106 → c 6 3 → ¬c 8 5 → False) := fun u0 u1 u2 u3 u4 u5 => p359329 u0 u1 (fun tmp => p359332 u0 u1 u2 tmp u3 u4 u5) u3 u4
  have p359334 : (¬f 15 → ¬f 42 → ¬f 106 → c 6 3 → c 7 3 → ¬c 8 5 → False) := fun u0 u1 u2 u3 u4 u5 => p359333 u0 u1 (fun tmp => p359313 u0 u1 tmp u2 u4) u2 u3 u5
  have p359335 : (¬f 15 → ¬f 42 → ¬f 106 → c 6 3 → ¬c 8 5 → False) := fun u0 u1 u2 u3 u4 => p18174 u3 (fun tmp => p359334 u0 u1 u2 u3 tmp u4)
  have p359336 : (¬f 15 → ¬f 17 → ¬f 42 → ¬f 81 → ¬f 106 → c 6 3 → ¬c 10 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p359335 u0 u2 u4 u5 (fun tmp => p190687 u1 u3 tmp u6)
  have p359337 : (¬f 15 → ¬f 17 → ¬f 42 → ¬f 81 → ¬f 106 → c 6 3 → ¬c 12 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p359336 u0 u1 u2 u3 u4 u5 (fun tmp => p190543 tmp u6)
  have p359338 : (¬f 15 → ¬f 17 → ¬f 42 → ¬f 81 → ¬f 106 → c 6 3 → ¬c 13 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p359337 u0 u1 u2 u3 u4 u5 (fun tmp => p18306 tmp u6)
  have p359339 : (¬f 15 → ¬f 17 → ¬f 42 → ¬f 81 → ¬f 106 → c 6 3 → ¬c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p359338 u0 u1 u2 u3 u4 u5 (fun tmp => p190566 tmp u6)
  have p359340 : (¬f 15 → ¬f 17 → ¬f 33 → ¬f 42 → ¬f 81 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 17 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p359339 u0 u1 u3 u4 u6 u7 (fun tmp => p190670 u2 u5 tmp u8)
  have p359341 : (¬f 15 → ¬f 17 → ¬f 33 → ¬f 42 → ¬f 81 → ¬f 97 → ¬f 106 → c 6 3 → ¬c 19 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p359340 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p190588 tmp u8)
  have p359342 : (¬f 15 → ¬f 17 → ¬f 33 → ¬f 42 → ¬f 81 → ¬f 97 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p359341 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p190637 u3 u6 tmp)
  have p359343 : (¬f 15 → ¬f 17 → ¬f 33 → ¬f 42 → ¬f 81 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p359342 u0 u1 u2 u3 u4 (fun tmp => p187733 u3 tmp) u5 u6
  have p359344 : (¬f 15 → ¬f 17 → ¬f 42 → ¬f 81 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 => p359343 u0 u1 (fun tmp => p17311 tmp u2 u4) u2 u3 u4 u5
  have p359345 : (¬f 15 → ¬f 17 → ¬f 42 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 u4 => p359344 u0 u1 u2 (fun tmp => p17205 u2 tmp u3) u3 u4
  have p359346 : (¬f 15 → ¬f 42 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 u3 => p359345 u0 (fun tmp => p17204 tmp u1 u2) u1 u2 u3
  have p359385 : (¬f 42 → ¬f 106 → c 6 3 → False) := fun u0 u1 u2 => p359346 (fun tmp => p359293 tmp u0 u1 u2) u0 u1 u2
  have p359411 : (f 29 → ¬f 109 → c 17 7 → False) := fun u0 u1 u2 => p265786 (fun tmp => p720 u0 tmp) u1 u2
  have p604452 : (¬f 33 → c 15 7 → False) := fun u0 u1 => p190666 u0 (fun tmp => p603671 tmp) u1
  have p604458 : (¬f 33 → c 15 6 → ¬c 17 7 → False) := fun u0 u1 u2 => p190670 u0 (fun tmp => p603671 tmp) u1 u2
  have p621256 : (f 29 → ¬f 33 → ¬f 109 → c 15 6 → False) := fun u0 u1 u2 u3 => p604458 u1 u3 (fun tmp => p359411 u0 u2 tmp)
  have p621257 : (¬f 33 → ¬f 93 → ¬f 109 → c 13 6 → c 15 6 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 => p190659 (fun tmp => p621256 tmp u0 u2 u4) u1 u3 u5
  have p621258 : (¬f 33 → ¬f 93 → ¬f 109 → c 13 6 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 => p190566 u3 (fun tmp => p621257 u0 u1 u2 u3 tmp u4)
  have p621259 : (¬f 33 → ¬f 93 → ¬f 109 → c 13 6 → False) := fun u0 u1 u2 u3 => p621258 u0 u1 u2 u3 (fun tmp => p604452 u0 tmp)
  have p621260 : (¬f 33 → c 15 6 → ¬c 19 7 → False) := fun u0 u1 u2 => p604458 u0 u1 (fun tmp => p190588 tmp u2)
  have p621261 : (¬f 33 → c 15 6 → ¬c 21 7 → False) := fun u0 u1 u2 => p621260 u0 u1 (fun tmp => p190596 tmp u2)
  have p621262 : (¬f 29 → ¬f 33 → ¬f 93 → c 13 5 → ¬c 21 7 → False) := fun u0 u1 u2 u3 u4 => p190658 u0 u2 u3 (fun tmp => p621261 u1 tmp u4)
  have p621263 : (¬f 29 → ¬f 33 → ¬f 45 → ¬f 93 → ¬f 109 → c 13 5 → False) := fun u0 u1 u2 u3 u4 u5 => p621262 u0 u1 u3 u5 (fun tmp => p190644 u2 u4 tmp)
  have p621264 : (f 15 → ¬f 33 → ¬f 45 → ¬f 93 → ¬f 109 → c 13 5 → False) := fun u0 u1 u2 u3 u4 u5 => p621263 (fun tmp => p709 u0 tmp) u1 u2 u3 u4 u5
  have p621265 : (f 15 → ¬f 33 → ¬f 93 → ¬f 109 → c 13 5 → False) := fun u0 u1 u2 u3 u4 => p621264 u0 u1 (fun tmp => p710 u0 tmp) u2 u3 u4
  have p621266 : (¬f 33 → ¬f 79 → ¬f 93 → ¬f 109 → c 7 3 → ¬c 8 4 → c 13 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p190680 (fun tmp => p621265 tmp u0 u2 u3 u6) u1 u4 u5
  have p639721 : (¬f 14 → f 29 → ¬f 78 → ¬f 79 → c 6 3 → ¬c 8 5 → False) := fun u0 u1 u2 u3 u4 u5 => p96625 u0 (fun tmp => p709 tmp u1) u2 u3 u4 u5
  have p639722 : (f 29 → ¬f 78 → ¬f 79 → c 6 3 → ¬c 8 5 → False) := fun u0 u1 u2 u3 u4 => p639721 (fun tmp => p699 tmp u0) u0 u1 u2 u3 u4
  have p748907 : (¬f 50 → ¬f 53 → ¬f 57 → ¬f 114 → ¬f 117 → ¬f 121 → c 24 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p190718 u0 u1 u3 u4 u6 (fun tmp => p190726 u2 u5 tmp)
  have p748908 : (¬f 50 → ¬f 53 → ¬f 57 → ¬f 114 → f 115 → ¬f 121 → c 24 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p748907 u0 u1 u2 u3 (fun tmp => p6371 u4 tmp) u5 u6
  have p748909 : (¬f 50 → ¬f 53 → ¬f 57 → ¬f 114 → f 115 → c 24 7 → False) := fun u0 u1 u2 u3 u4 u5 => p748908 u0 u1 u2 u3 u4 (fun tmp => p6374 u4 tmp) u5
  have p748910 : (¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → ¬f 114 → c 24 7 → False) := fun u0 u1 u2 u3 u4 u5 => p304248 u0 u1 u2 u3 u4 (fun tmp => p748909 u0 u2 u3 u4 tmp u5) u5
  have p748911 : (¬f 51 → ¬f 53 → ¬f 57 → f 114 → ¬f 115 → ¬f 121 → c 25 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p112813 u0 u1 u2 u4 (fun tmp => p6361 u3 tmp) u5 u6
  have p748912 : (¬f 51 → ¬f 53 → ¬f 57 → f 114 → ¬f 121 → c 25 7 → False) := fun u0 u1 u2 u3 u4 u5 => p748911 u0 u1 u2 u3 (fun tmp => p6357 u3 tmp) u4 u5
  have p748913 : (¬f 51 → ¬f 53 → ¬f 57 → f 114 → c 25 7 → False) := fun u0 u1 u2 u3 u4 => p748912 u0 u1 u2 u3 (fun tmp => p6364 u3 tmp) u4
  have p748914 : (¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → c 24 7 → c 25 7 → False) := fun u0 u1 u2 u3 u4 u5 => p748910 u0 u1 u2 u3 (fun tmp => p748913 u1 u2 u3 tmp u5) u4
  have p748915 : (¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → c 24 7 → False) := fun u0 u1 u2 u3 u4 => p18560 u4 (fun tmp => p748914 u0 u1 u2 u3 u4 tmp)
  have p804194 : (f 45 → ¬f 78 → f 93 → c 6 3 → ¬c 8 5 → c 21 7 → False) := fun u0 u1 u2 u3 u4 u5 => p303964 (fun tmp => p700 tmp u0) u1 u2 u3 u4 u5
  have p804195 : (¬f 78 → f 93 → ¬f 109 → c 6 3 → ¬c 8 5 → c 21 7 → False) := fun u0 u1 u2 u3 u4 u5 => p190644 (fun tmp => p804194 tmp u0 u1 u3 u4 u5) u2 u5
  have p804196 : (¬f 78 → f 93 → ¬f 109 → c 6 3 → ¬c 8 5 → c 19 7 → False) := fun u0 u1 u2 u3 u4 u5 => p190596 u5 (fun tmp => p804195 u0 u1 u2 u3 u4 tmp)
  have p804197 : (¬f 78 → f 93 → ¬f 109 → c 6 3 → ¬c 8 5 → c 17 7 → False) := fun u0 u1 u2 u3 u4 u5 => p190588 u5 (fun tmp => p804196 u0 u1 u2 u3 u4 tmp)
  have p804198 : (¬f 33 → ¬f 78 → f 93 → ¬f 109 → c 6 3 → ¬c 8 5 → c 15 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p604458 u0 u6 (fun tmp => p804197 u1 u2 u3 u4 u5 tmp)
  have p804199 : (¬f 33 → ¬f 78 → f 93 → ¬f 109 → c 6 3 → ¬c 8 5 → c 13 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p190566 u6 (fun tmp => p804198 u0 u1 u2 u3 u4 u5 tmp)
  have p879492 : (f 33 → ¬f 50 → ¬f 51 → ¬f 53 → c 24 7 → False) := fun u0 u1 u2 u3 u4 => p748915 u1 u2 u3 (fun tmp => p2985 u0 tmp) u4
  have p879493 : (f 33 → ¬f 50 → ¬f 53 → c 24 7 → False) := fun u0 u1 u2 u3 => p879492 u0 u1 (fun tmp => p2976 u0 tmp) u2 u3
  have p879494 : (f 33 → ¬f 53 → c 24 7 → False) := fun u0 u1 u2 => p879493 u0 (fun tmp => p2966 u0 tmp) u1 u2
  have p879495 : (f 33 → c 24 7 → False) := fun u0 u1 => p879494 u0 (fun tmp => p2982 u0 tmp) u1
  have p879496 : (c 15 7 → c 24 7 → False) := fun u0 u1 => p604452 (fun tmp => p879495 tmp u1) u0
  have p879497 : (c 15 7 → c 23 7 → False) := fun u0 u1 => p18539 u1 (fun tmp => p879496 u0 tmp)
  have p879498 : (c 15 7 → c 21 7 → False) := fun u0 u1 => p190604 u1 (fun tmp => p879497 u0 tmp)
  have p879499 : (c 15 7 → c 19 7 → False) := fun u0 u1 => p190596 u1 (fun tmp => p879498 u0 tmp)
  have p879500 : (c 15 7 → c 17 7 → False) := fun u0 u1 => p190588 u1 (fun tmp => p879499 u0 tmp)
  have p879501 : (c 15 7 → False) := fun u0 => p190579 u0 (fun tmp => p879500 u0 tmp)
  have p879502 : (c 14 7 → False) := fun u0 => p18350 u0 (fun tmp => p879501 tmp)
  have p908780 : (¬f 26 → ¬f 90 → c 12 6 → False) := fun u0 u1 u2 => p190656 u0 u1 u2 (fun tmp => p879502 tmp)
  have p908781 : (¬f 29 → ¬f 93 → c 13 6 → False) := fun u0 u1 u2 => p190659 u0 u1 u2 (fun tmp => p879501 tmp)
  have p925953 : (¬f 26 → ¬f 33 → ¬f 78 → ¬f 90 → f 93 → ¬f 109 → c 6 3 → ¬c 8 5 → c 11 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p190655 u0 u3 u8 (fun tmp => p804199 u1 u2 u4 u5 u6 u7 tmp)
  have p925954 : (¬f 26 → ¬f 33 → ¬f 78 → ¬f 90 → f 93 → ¬f 109 → c 6 3 → ¬c 8 5 → c 10 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p18262 u8 (fun tmp => p925953 u0 u1 u2 u3 u4 u5 u6 u7 tmp)
  have p925955 : (¬f 17 → ¬f 26 → ¬f 33 → ¬f 78 → ¬f 81 → ¬f 90 → f 93 → ¬f 109 → c 6 3 → c 8 4 → ¬c 8 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p190686 u0 u4 u9 (fun tmp => p925954 u1 u2 u3 u5 u6 u7 u8 u10 tmp)
  have p925956 : (¬f 17 → ¬f 26 → ¬f 33 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 90 → f 93 → ¬f 109 → c 6 3 → ¬c 8 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p208683 u3 u4 u9 (fun tmp => p925955 u0 u1 u2 u3 u5 u6 u7 u8 u9 tmp u10)
  have p925957 : (¬f 17 → ¬f 26 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 90 → f 93 → ¬f 109 → c 6 3 → ¬c 8 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p925956 u0 u1 (fun tmp => p17268 u1 tmp u5) u2 u3 u4 u5 u6 u7 u8 u9
  have p925958 : (¬f 17 → ¬f 26 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 90 → f 93 → ¬f 109 → c 6 3 → ¬c 10 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p925957 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun tmp => p190687 u0 u4 tmp u9)
  have p925959 : (¬f 17 → ¬f 26 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 90 → f 93 → ¬f 109 → c 6 3 → ¬c 12 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p925958 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun tmp => p190543 tmp u9)
  have p925960 : (¬f 17 → ¬f 26 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 90 → f 93 → ¬f 109 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p925959 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun tmp => p908780 u1 u5 tmp)
  have p925961 : (¬f 26 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 90 → f 93 → ¬f 109 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p925960 (fun tmp => p17188 tmp u0 u4) u0 u1 u2 u3 u4 u5 u6 u7
  have p955146 : (¬f 78 → ¬f 79 → ¬f 93 → c 6 3 → ¬c 8 5 → c 13 6 → False) := fun u0 u1 u2 u3 u4 u5 => p908781 (fun tmp => p639722 tmp u0 u1 u3 u4) u2 u5
  have p955147 : (¬f 26 → ¬f 78 → ¬f 79 → ¬f 90 → ¬f 93 → c 6 3 → ¬c 8 5 → c 11 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p190655 u0 u3 u7 (fun tmp => p955146 u1 u2 u4 u5 u6 tmp)
  have p955148 : (¬f 26 → ¬f 78 → ¬f 79 → ¬f 90 → ¬f 93 → c 6 3 → ¬c 8 5 → c 10 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p18262 u7 (fun tmp => p955147 u0 u1 u2 u3 u4 u5 u6 tmp)
  have p955149 : (¬f 17 → ¬f 26 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 90 → ¬f 93 → c 6 3 → c 8 4 → ¬c 8 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p190686 u0 u4 u8 (fun tmp => p955148 u1 u2 u3 u5 u6 u7 u9 tmp)
  have p955150 : (¬f 17 → ¬f 26 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 90 → ¬f 93 → c 6 3 → ¬c 8 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p208683 u2 u3 u7 (fun tmp => p955149 u0 u1 u2 u3 u4 u5 u6 u7 tmp u8)
  have p957142 : (¬f 26 → ¬f 69 → ¬f 73 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 90 → ¬f 109 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p4757 u1 u2 u3 u4 (fun tmp => p925961 u0 u3 u4 u5 u6 tmp u7 u8) u7
  have p1146716 : (¬f 17 → ¬f 26 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 90 → ¬f 93 → c 6 3 → ¬c 10 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p955150 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p190687 u0 u4 tmp u8)
  have p1146717 : (¬f 17 → ¬f 26 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 90 → ¬f 93 → c 6 3 → ¬c 12 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p1146716 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p190543 tmp u8)
  have p1146718 : (¬f 17 → ¬f 26 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 90 → ¬f 93 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p1146717 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p908780 u1 u5 tmp)
  have p1146719 : (¬f 26 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 90 → ¬f 93 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p1146718 (fun tmp => p17188 tmp u0 u4) u0 u1 u2 u3 u4 u5 u6
  have p1146720 : (¬f 26 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 90 → f 109 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p1146719 u0 u1 u2 u3 u4 (fun tmp => p4750 tmp u5) u6
  have p1146721 : (¬f 26 → ¬f 79 → ¬f 81 → ¬f 90 → f 109 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 => p1146720 u0 (fun tmp => p4730 tmp u4) u1 u2 u3 u4 u5
  have p1146722 : (¬f 26 → ¬f 81 → ¬f 90 → f 109 → c 6 3 → False) := fun u0 u1 u2 u3 u4 => p1146721 u0 (fun tmp => p4740 tmp u3) u1 u2 u3 u4
  have p1148434 : (¬f 17 → ¬f 33 → ¬f 79 → ¬f 81 → ¬f 93 → ¬f 109 → c 7 3 → ¬c 10 5 → c 13 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p621266 u1 u2 u4 u5 u6 (fun tmp => p190686 u0 u3 tmp u7) u8
  have p1148435 : (¬f 17 → ¬f 33 → ¬f 79 → ¬f 81 → ¬f 93 → ¬f 109 → c 7 3 → ¬c 11 5 → c 13 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p1148434 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p18262 tmp u7) u8
  have p1148436 : (¬f 17 → ¬f 26 → ¬f 33 → ¬f 79 → ¬f 81 → ¬f 90 → ¬f 93 → ¬f 109 → c 7 3 → c 13 5 → ¬c 13 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p1148435 u0 u2 u3 u4 u6 u7 u8 (fun tmp => p190655 u1 u5 tmp u10) u9
  have p1148437 : (¬f 17 → ¬f 26 → ¬f 33 → ¬f 79 → ¬f 81 → ¬f 90 → ¬f 93 → ¬f 109 → c 7 3 → c 11 4 → ¬c 13 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p190654 u1 u5 u9 (fun tmp => p1148436 u0 u1 u2 u3 u4 u5 u6 u7 u8 tmp u10)
  have p1148438 : (¬f 17 → ¬f 26 → ¬f 33 → ¬f 79 → ¬f 81 → ¬f 90 → ¬f 93 → ¬f 109 → c 7 3 → c 11 4 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p1148437 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun tmp => p621259 u2 u6 u7 tmp)
  have p1148439 : (¬f 17 → ¬f 26 → ¬f 33 → ¬f 79 → ¬f 81 → ¬f 90 → ¬f 93 → ¬f 109 → c 7 3 → c 9 4 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p190540 u9 (fun tmp => p1148438 u0 u1 u2 u3 u4 u5 u6 u7 u8 tmp)
  have p1148440 : (¬f 17 → ¬f 26 → ¬f 33 → f 78 → ¬f 79 → ¬f 81 → ¬f 90 → ¬f 109 → c 7 3 → c 9 4 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p1148439 u0 u1 u2 u4 u5 u6 (fun tmp => p4729 u3 tmp) u7 u8 u9
  have p1148441 : (¬f 17 → ¬f 26 → ¬f 33 → f 78 → ¬f 79 → ¬f 81 → ¬f 90 → ¬f 109 → c 7 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p190685 u0 u5 u8 (fun tmp => p1148440 u0 u1 u2 u3 u4 u5 u6 u7 u8 tmp)
  have p1148442 : (¬f 17 → ¬f 26 → ¬f 33 → ¬f 69 → ¬f 73 → ¬f 79 → ¬f 81 → ¬f 90 → ¬f 109 → c 6 3 → c 7 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p957142 u1 u3 u4 (fun tmp => p1148441 u0 u1 u2 tmp u5 u6 u7 u8 u10) u5 u6 u7 u8 u9
  have p1148443 : (¬f 17 → ¬f 26 → ¬f 33 → ¬f 69 → ¬f 73 → ¬f 79 → ¬f 81 → ¬f 90 → ¬f 109 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p18174 u9 (fun tmp => p1148442 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 tmp)
  have p1148489 : (¬f 26 → ¬f 29 → ¬f 33 → ¬f 90 → ¬f 93 → c 11 4 → ¬c 21 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p190654 u0 u3 u5 (fun tmp => p621262 u1 u2 u4 tmp u6)
  have p1148490 : (¬f 26 → ¬f 29 → ¬f 33 → ¬f 45 → ¬f 90 → ¬f 93 → ¬f 109 → c 11 4 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p1148489 u0 u1 u2 u4 u5 u7 (fun tmp => p190644 u3 u6 tmp)
  have p1148491 : (¬f 26 → ¬f 29 → ¬f 33 → ¬f 45 → ¬f 90 → ¬f 93 → ¬f 109 → c 9 4 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p190540 u7 (fun tmp => p1148490 u0 u1 u2 u3 u4 u5 u6 tmp)
  have p1148492 : (f 14 → ¬f 26 → ¬f 33 → ¬f 45 → ¬f 90 → ¬f 93 → ¬f 109 → c 9 4 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p1148491 u1 (fun tmp => p699 u0 tmp) u2 u3 u4 u5 u6 u7
  have p1148493 : (f 14 → ¬f 26 → ¬f 33 → ¬f 90 → ¬f 93 → ¬f 109 → c 9 4 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p1148492 u0 u1 u2 (fun tmp => p700 u0 tmp) u3 u4 u5 u6
  have p1148494 : (f 14 → ¬f 17 → ¬f 26 → ¬f 33 → ¬f 81 → ¬f 90 → ¬f 93 → ¬f 109 → c 7 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p190685 u1 u4 u8 (fun tmp => p1148493 u0 u2 u3 u5 u6 u7 tmp)
  have p1148495 : (¬f 17 → ¬f 26 → ¬f 33 → ¬f 78 → ¬f 81 → ¬f 90 → ¬f 93 → ¬f 109 → c 6 3 → c 7 3 → ¬c 8 4 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p190677 (fun tmp => p1148494 tmp u0 u1 u2 u4 u5 u6 u7 u9) u3 u8 u10
  have p1148496 : (¬f 17 → ¬f 26 → ¬f 33 → ¬f 78 → ¬f 81 → ¬f 90 → ¬f 93 → ¬f 109 → c 6 3 → ¬c 8 4 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p18174 u8 (fun tmp => p1148495 u0 u1 u2 u3 u4 u5 u6 u7 u8 tmp u9)
  have p1148535 : (¬f 17 → ¬f 26 → ¬f 33 → ¬f 78 → ¬f 81 → ¬f 90 → ¬f 93 → ¬f 109 → c 6 3 → ¬c 10 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p1148496 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun tmp => p190686 u0 u4 tmp u9)
  have p1148536 : (¬f 17 → ¬f 26 → ¬f 33 → ¬f 78 → ¬f 81 → ¬f 90 → ¬f 93 → ¬f 109 → c 6 3 → ¬c 11 5 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p1148535 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun tmp => p18262 tmp u9)
  have p1148537 : (¬f 17 → ¬f 26 → ¬f 33 → ¬f 78 → ¬f 81 → ¬f 90 → ¬f 93 → ¬f 109 → c 6 3 → ¬c 13 6 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p1148536 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun tmp => p190655 u1 u5 tmp u9)
  have p1148538 : (¬f 17 → ¬f 26 → ¬f 33 → ¬f 78 → ¬f 81 → ¬f 90 → ¬f 93 → ¬f 109 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p1148537 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun tmp => p621259 u2 u6 u7 tmp)
  have p1148539 : (¬f 17 → ¬f 26 → ¬f 78 → ¬f 81 → ¬f 90 → ¬f 93 → ¬f 109 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p1148538 u0 u1 (fun tmp => p17268 u1 tmp u4) u2 u3 u4 u5 u6 u7
  have p1148540 : (¬f 26 → ¬f 78 → ¬f 81 → ¬f 90 → ¬f 93 → ¬f 109 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p1148539 (fun tmp => p17188 tmp u0 u3) u0 u1 u2 u3 u4 u5 u6
  have p1149206 : (¬f 17 → ¬f 26 → ¬f 33 → ¬f 69 → ¬f 79 → ¬f 81 → ¬f 90 → ¬f 109 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p1148443 u0 u1 u2 u3 (fun tmp => p17133 u1 tmp u6) u4 u5 u6 u7 u8
  have p1149207 : (¬f 17 → ¬f 26 → ¬f 33 → ¬f 79 → ¬f 81 → ¬f 90 → ¬f 109 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p1149206 u0 u1 u2 (fun tmp => p17068 u1 tmp u5) u3 u4 u5 u6 u7
  have p1149208 : (¬f 26 → ¬f 33 → ¬f 79 → ¬f 81 → ¬f 90 → ¬f 109 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p1149207 (fun tmp => p17188 tmp u0 u4) u0 u1 u2 u3 u4 u5 u6
  have p1149209 : (¬f 26 → ¬f 79 → ¬f 81 → ¬f 90 → ¬f 109 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 => p1149208 u0 (fun tmp => p17268 u0 tmp u3) u1 u2 u3 u4 u5
  have p1150010 : (¬f 26 → f 79 → ¬f 81 → ¬f 90 → ¬f 93 → ¬f 109 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p1148540 u0 (fun tmp => p4720 tmp u1) u2 u3 u4 u5 u6
  have p1150011 : (¬f 26 → f 79 → ¬f 81 → ¬f 90 → ¬f 109 → c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 => p1150010 u0 u1 u2 u3 (fun tmp => p4739 u1 tmp) u4 u5
  have p1150012 : (¬f 26 → ¬f 81 → ¬f 90 → ¬f 109 → c 6 3 → False) := fun u0 u1 u2 u3 u4 => p1149209 u0 (fun tmp => p1150011 u0 tmp u1 u2 u3 u4) u1 u2 u3 u4
  have p1188313 : (¬f 26 → ¬f 81 → ¬f 90 → c 6 3 → False) := fun u0 u1 u2 u3 => p1150012 u0 u1 u2 (fun tmp => p1146722 u0 u1 u2 tmp u3) u3
  exact ⟨p359385,p1188313⟩
