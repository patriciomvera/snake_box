import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
set_option maxHeartbeats 24000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  let c := fun i j : Nat => j ≤ (([1,2,4,7,8,11] : List Nat).take i).countP (fun x => !w.contains x)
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
  have p61 : (f 3 → f 67 → False) := by
    intro h1 h3
    have h0 : f 1 := basePin 0 (by simp) (by decide)
    have h2 : f 65 := alt 0 (by simp) (by decide)
    change ∃ i, (z i).2.val=0 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=2 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=0 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=2 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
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
  have p552 : (f 2 → f 10 → f 26 → f 74 → False) := fun t2 t10 t26 t74 => upper 10 2 26 74 (by decide) t10 t2 t26 t74
  have p553 : (f 2 → f 10 → f 42 → f 74 → False) := fun t2 t10 t42 t74 => upper 10 2 42 74 (by decide) t10 t2 t42 t74
  have p554 : (f 10 → f 26 → f 42 → f 74 → False) := fun t10 t26 t42 t74 => upper 10 26 42 74 (by decide) t10 t26 t42 t74
  have p4125 : (f 66 → f 67 → False) := fun t66 t67 => upper 65 1 66 67 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t66 t67
  have p4139 : (f 67 → f 69 → False) := fun t67 t69 => upper 65 1 67 69 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t69
  have p4142 : (f 67 → f 73 → False) := fun t67 t73 => upper 65 1 67 73 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t73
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
  have p4528 : (f 73 → f 74 → False) := fun t73 t74 => upper 73 65 74 77 (by decide) t73 (alt 0 (by simp) (by decide)) t74 (alt 12 (by simp) (by decide))
  have p4593 : (f 10 → f 74 → f 76 → f 78 → False) := fun t10 t74 t76 t78 => upper 74 10 76 78 (by decide) t74 t10 t76 t78
  have p4596 : (f 10 → f 66 → f 74 → f 76 → False) := fun t10 t66 t74 t76 => upper 74 10 66 76 (by decide) t74 t10 t66 t76
  have p4598 : (f 10 → f 74 → f 76 → f 90 → False) := fun t10 t74 t76 t90 => upper 74 10 76 90 (by decide) t74 t10 t76 t90
  have p4599 : (f 10 → f 74 → f 76 → f 106 → False) := fun t10 t74 t76 t106 => upper 74 10 76 106 (by decide) t74 t10 t76 t106
  have p4611 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 78 → ¬f 90 → ¬f 106 → False) := by
    intro n10 n66 n73 n74 n78 n90 n106
    have r := n74
    change ∃ i, (z i).2.val=9 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (11 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (9 ^^^ q.val) = true →
            q.val=1 ∨ q.val=8 ∨ q.val=13 ∨ q.val=25 ∨ q.val=41 ∨ q.val=11 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n66 ⟨j,t,sj⟩).elim
        · exact (n73 ⟨j,t,sj⟩).elim
        · exact (n78 ⟨j,t,sj⟩).elim
        · exact (n90 ⟨j,t,sj⟩).elim
        · exact (n106 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n10 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5514 : (f 90 → f 94 → f 96 → f 126 → False) := fun t90 t94 t96 t126 => upper 94 90 96 126 (by decide) t94 t90 t96 t126
  have p5519 : (f 78 → f 94 → f 96 → f 126 → False) := fun t78 t94 t96 t126 => upper 94 78 96 126 (by decide) t94 t78 t96 t126
  have p17067 : (f 5 → ¬f 26 → ¬f 90 → False) := by
    intro hit lo hi
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 4 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have p17068 : (¬f 26 → f 69 → ¬f 90 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 4 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have p17083 : (f 5 → ¬f 42 → ¬f 106 → False) := by
    intro hit lo hi
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 4 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have p17084 : (¬f 42 → f 69 → ¬f 106 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 4 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have p17132 : (f 9 → ¬f 26 → ¬f 90 → False) := by
    intro hit lo hi
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 8 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have p17133 : (¬f 26 → f 73 → ¬f 90 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 8 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have p17148 : (f 9 → ¬f 42 → ¬f 106 → False) := by
    intro hit lo hi
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 8 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have p17149 : (¬f 42 → f 73 → ¬f 106 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 8 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have p17189 : (¬f 26 → f 81 → ¬f 90 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 16 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have p17205 : (¬f 42 → f 81 → ¬f 106 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 16 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have p17273 : (¬f 26 → ¬f 42 → ¬f 90 → ¬f 106 → False) := pair 25 41 (by decide +kernel)
  have p17312 : (¬f 42 → f 97 → ¬f 106 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have p18043 : (¬f 2 → ¬f 66 → ¬(1 ∉ w) → False) := fun a b n => n (absent 1 (by decide) a b)
  have p18045 : ((1 ∉ w) → ¬c 1 1 → False) := by
    intro no
    have miss : w.contains 1 = false := by simpa using no
    simp only [c, List.take_succ_cons, List.take_zero, List.countP_cons, List.countP_nil, Bool.not_eq_true', miss, if_true] <;> intros <;> omega
  have p18064 : (¬f 3 → ¬f 67 → ¬(2 ∉ w) → False) := fun a b n => n (absent 2 (by decide) a b)
  have p18065 : (c 1 1 → ¬c 2 1 → False) := by
    simp only [c, List.take_succ_cons, List.take_zero, List.countP_cons, List.countP_nil, Bool.not_eq_true'] <;> intros <;> omega
  have p18066 : ((2 ∉ w) → ¬c 2 1 → False) := by
    intro no
    have miss : w.contains 2 = false := by simpa using no
    simp only [c, List.take_succ_cons, List.take_zero, List.countP_cons, List.countP_nil, Bool.not_eq_true', miss, if_true] <;> intros <;> omega
  have p18085 : (¬f 5 → ¬f 69 → ¬(4 ∉ w) → False) := fun a b n => n (absent 4 (by decide) a b)
  have p18089 : ((4 ∉ w) → c 2 1 → ¬c 3 2 → False) := by
    intro no
    have miss : w.contains 4 = false := by simpa using no
    simp only [c, List.take_succ_cons, List.take_zero, List.countP_cons, List.countP_nil, Bool.not_eq_true', miss, if_true] <;> intros <;> omega
  have p18109 : (c 3 2 → ¬c 4 2 → False) := by
    simp only [c, List.take_succ_cons, List.take_zero, List.countP_cons, List.countP_nil, Bool.not_eq_true'] <;> intros <;> omega
  have p18127 : (¬f 9 → ¬f 73 → ¬(8 ∉ w) → False) := fun a b n => n (absent 8 (by decide) a b)
  have p18133 : ((8 ∉ w) → c 4 2 → ¬c 5 3 → False) := by
    intro no
    have miss : w.contains 8 = false := by simpa using no
    simp only [c, List.take_succ_cons, List.take_zero, List.countP_cons, List.countP_nil, Bool.not_eq_true', miss, if_true] <;> intros <;> omega
  have p18153 : (c 5 3 → ¬c 6 3 → False) := by
    simp only [c, List.take_succ_cons, List.take_zero, List.countP_cons, List.countP_nil, Bool.not_eq_true'] <;> intros <;> omega
  have p68145 : (¬f 42 → ¬f 66 → ¬f 67 → ¬f 73 → ¬f 81 → ¬f 97 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p4162 u1 u2 (fun tmp => p17084 u0 tmp u6) u3 u4 u5
  have p68146 : (¬f 42 → ¬f 66 → ¬f 67 → ¬f 73 → ¬f 81 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 => p68145 u0 u1 u2 u3 u4 (fun tmp => p17312 u0 tmp u5) u5
  have p86032 : (¬f 42 → ¬f 66 → ¬f 67 → ¬f 81 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 => p68146 u0 u1 u2 (fun tmp => p17149 u0 tmp u4) u3 u4
  have p87579 : (¬f 42 → ¬f 66 → ¬f 67 → ¬f 106 → False) := fun u0 u1 u2 u3 => p86032 u0 u1 u2 (fun tmp => p17205 u0 tmp u3) u3
  have p89873 : (¬f 10 → ¬f 66 → f 74 → ¬f 78 → ¬f 90 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 => p4611 u0 u1 (fun tmp => p4528 tmp u2) u2 u3 u4 u5
  have p189207 : (f 26 → f 42 → ¬f 66 → f 74 → ¬f 78 → ¬f 90 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p89873 (fun tmp => p554 tmp u0 u1 u3) u2 u3 u4 u5 u6
  have p190283 : (¬f 2 → ¬f 66 → ¬c 1 1 → False) := fun u0 u1 u2 => p18043 u0 u1 (fun tmp => p18045 tmp u2)
  have p190290 : (¬f 3 → ¬f 67 → ¬c 2 1 → False) := fun u0 u1 u2 => p18064 u0 u1 (fun tmp => p18066 tmp u2)
  have p190320 : (¬f 2 → ¬f 66 → ¬c 2 1 → False) := fun u0 u1 u2 => p190283 u0 u1 (fun tmp => p18065 tmp u2)
  have p190326 : ((4 ∉ w) → c 2 1 → ¬c 4 2 → False) := fun u0 u1 u2 => p18089 u0 u1 (fun tmp => p18109 tmp u2)
  have p190515 : (¬f 3 → ¬f 67 → (4 ∉ w) → ¬c 4 2 → False) := fun u0 u1 u2 u3 => p190290 u0 u1 (fun tmp => p190326 u2 tmp u3)
  have p190517 : (¬f 2 → ¬f 66 → (4 ∉ w) → ¬c 4 2 → False) := fun u0 u1 u2 u3 => p190320 u0 u1 (fun tmp => p190326 u2 tmp u3)
  have p190518 : ((8 ∉ w) → c 4 2 → ¬c 6 3 → False) := fun u0 u1 u2 => p18133 u0 u1 (fun tmp => p18153 tmp u2)
  have p190731 : (¬f 3 → ¬f 5 → ¬f 67 → ¬f 69 → ¬c 4 2 → False) := fun u0 u1 u2 u3 u4 => p18085 u1 u3 (fun tmp => p190515 u0 u2 tmp u4)
  have p190732 : (¬f 2 → ¬f 5 → ¬f 66 → ¬f 69 → ¬c 4 2 → False) := fun u0 u1 u2 u3 u4 => p18085 u1 u3 (fun tmp => p190517 u0 u2 tmp u4)
  have p190735 : (¬f 9 → ¬f 73 → c 4 2 → ¬c 6 3 → False) := fun u0 u1 u2 u3 => p18127 u0 u1 (fun tmp => p190518 tmp u2 u3)
  have p260672 : (¬f 2 → ¬f 5 → ¬f 9 → ¬f 66 → ¬f 69 → ¬f 73 → ¬c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p190732 u0 u1 u3 u4 (fun tmp => p190735 u2 u5 tmp u6)
  have p286445 : (¬f 2 → ¬f 5 → f 67 → ¬f 69 → ¬c 4 2 → False) := fun u0 u1 u2 u3 u4 => p190732 u0 u1 (fun tmp => p4125 tmp u2) u3 u4
  have p286446 : (¬f 2 → ¬f 3 → ¬f 5 → ¬f 69 → ¬c 4 2 → False) := fun u0 u1 u2 u3 u4 => p190731 u1 u2 (fun tmp => p286445 u0 u2 tmp u3 u4) u3 u4
  have p606922 : (¬f 42 → ¬f 73 → ¬f 106 → c 4 2 → ¬c 6 3 → False) := fun u0 u1 u2 u3 u4 => p190735 (fun tmp => p17148 tmp u0 u2) u1 u3 u4
  have p624163 : (f 2 → f 26 → ¬f 66 → f 74 → ¬f 78 → ¬f 90 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p89873 (fun tmp => p552 u0 tmp u1 u3) u2 u3 u4 u5 u6
  have p1193235 : (¬f 2 → ¬f 5 → ¬f 9 → ¬f 26 → ¬f 66 → ¬f 69 → ¬f 90 → ¬c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p260672 u0 u1 u2 u4 u5 (fun tmp => p17133 u3 tmp u6) u7
  have p1193236 : (¬f 2 → ¬f 9 → ¬f 26 → ¬f 66 → ¬f 69 → ¬f 90 → ¬c 6 3 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p1193235 u0 (fun tmp => p17067 tmp u2 u5) u1 u2 u3 u4 u5 u6
  have p1563867 : (¬f 10 → ¬f 66 → f 74 → ¬f 90 → f 94 → f 96 → ¬f 106 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p89873 u0 u1 u2 (fun tmp => p5519 tmp u4 u5 u7) u3 u6
  have p1563868 : (¬f 10 → ¬f 66 → f 74 → f 94 → f 96 → ¬f 106 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p1563867 u0 u1 u2 (fun tmp => p5514 tmp u3 u4 u6) u3 u4 u5 u6
  exact ⟨p61,p553,p4139,p4142,p4593,p4596,p4598,p4599,p5514,p5519,p17068,p17083,p17132,p17189,p17273,p87579,p89873,p189207,p286446,p606922,p624163,p1193236,p1563868⟩
