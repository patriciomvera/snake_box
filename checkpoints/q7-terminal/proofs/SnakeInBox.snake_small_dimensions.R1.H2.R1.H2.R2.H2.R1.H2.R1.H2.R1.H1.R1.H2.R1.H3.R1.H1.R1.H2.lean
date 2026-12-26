import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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

end BoundRoots7
open BoundRoots7
set_option maxHeartbeats 12000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have p3200 : (f 20 → f 52 → f 56 → f 60 → False) := fun t20 t52 t56 t60 => upper 52 20 56 60 (by decide) t52 t20 t56 t60
  have p3205 : (f 20 → f 36 → f 52 → f 60 → False) := fun t20 t36 t52 t60 => upper 52 20 36 60 (by decide) t52 t20 t36 t60
  have p4232 : (f 67 → f 68 → f 83 → False) := fun t67 t68 t83 => upper 67 65 68 83 (by decide) t67 (alt 0 (by simp) (by decide)) t68 t83
  have p4246 : (f 67 → f 71 → f 83 → False) := fun t67 t71 t83 => upper 67 65 71 83 (by decide) t67 (alt 0 (by simp) (by decide)) t71 t83
  have p4249 : (f 67 → f 75 → f 83 → False) := fun t67 t75 t83 => upper 67 65 75 83 (by decide) t67 (alt 0 (by simp) (by decide)) t75 t83
  have p4287 : (f 67 → f 68 → f 76 → False) := fun t67 t68 t76 => upper 68 67 72 76 (by decide) t68 t67 (alt 7 (by simp) (by decide)) t76
  have p4307 : (f 68 → f 76 → f 84 → False) := fun t68 t76 t84 => upper 68 72 76 84 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t84
  have p4401 : (f 70 → f 78 → f 86 → False) := fun t70 t78 t86 => upper 70 72 78 86 (by decide) t70 (alt 7 (by simp) (by decide)) t78 t86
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
  have p4592 : (f 74 → f 76 → f 78 → f 106 → False) := fun t74 t76 t78 t106 => upper 74 76 78 106 (by decide) t74 t76 t78 t106
  have p4711 : (¬f 12 → ¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → False) := by
    intro n12 n68 n74 n75 n76 n80 n92
    have r := n76
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (43 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (11 ^^^ q.val) = true →
            q.val=3 ∨ q.val=9 ∨ q.val=10 ∨ q.val=15 ∨ q.val=27 ∨ q.val=43 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n68 ⟨j,t,sj⟩).elim
        · exact (n74 ⟨j,t,sj⟩).elim
        · exact (n75 ⟨j,t,sj⟩).elim
        · exact (n80 ⟨j,t,sj⟩).elim
        · exact (n92 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n12 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p4769 : (f 70 → f 74 → f 78 → False) := fun t70 t74 t78 => upper 78 70 74 77 (by decide) t78 t70 t74 (alt 12 (by simp) (by decide))
  have p4799 : (¬f 14 → ¬f 70 → ¬f 74 → f 78 → ¬f 80 → ¬f 94 → ¬f 110 → False) := by
    intro n14 n70 n74 n78 n80 n94 n110
    have r := n78
    change ∃ i, (z i).2.val=13 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (12 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (13 ^^^ q.val) = true →
            q.val=5 ∨ q.val=9 ∨ q.val=15 ∨ q.val=29 ∨ q.val=45 ∨ q.val=12 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n70 ⟨j,t,sj⟩).elim
        · exact (n74 ⟨j,t,sj⟩).elim
        · exact (n80 ⟨j,t,sj⟩).elim
        · exact (n94 ⟨j,t,sj⟩).elim
        · exact (n110 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n14 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p4869 : (f 76 → f 78 → f 80 → False) := fun t76 t78 t80 => upper 80 72 76 78 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t78
  have p4964 : (f 82 → f 84 → f 86 → f 90 → False) := fun t82 t84 t86 t90 => upper 82 84 86 90 (by decide) t82 t84 t86 t90
  have p5086 : (¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False) := by
    intro n68 n82 n83 n84 n88 n92 n116
    have r := n84
    change ∃ i, (z i).2.val=19 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (19 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (19 ^^^ q.val) = true →
            q.val=3 ∨ q.val=17 ∨ q.val=18 ∨ q.val=23 ∨ q.val=27 ∨ q.val=51 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n68 ⟨j,t,sj⟩).elim
        · exact (n82 ⟨j,t,sj⟩).elim
        · exact (n83 ⟨j,t,sj⟩).elim
        · exact (n88 ⟨j,t,sj⟩).elim
        · exact (n92 ⟨j,t,sj⟩).elim
        · exact (n116 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5244 : (f 84 → f 86 → f 88 → False) := fun t84 t86 t88 => upper 88 72 84 86 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t86
  have p5259 : (f 88 → f 96 → f 120 → False) := fun t88 t96 t120 => upper 88 72 96 120 (by decide) t88 (alt 7 (by simp) (by decide)) t96 t120
  have p5428 : (f 76 → f 84 → f 90 → f 92 → False) := fun t76 t84 t90 t92 => upper 92 76 84 90 (by decide) t92 t76 t84 t90
  have p5528 : (f 78 → f 86 → f 94 → f 126 → False) := fun t78 t86 t94 t126 => upper 94 78 86 126 (by decide) t94 t78 t86 t126
  have p5968 : (f 103 → f 104 → f 120 → False) := fun t103 t104 t120 => upper 104 72 103 120 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t120
  have p6253 : (f 78 → f 106 → f 110 → f 126 → False) := fun t78 t106 t110 t126 => upper 110 78 106 126 (by decide) t110 t78 t106 t126
  have p6631 : (f 103 → f 119 → f 120 → f 127 → False) := fun t103 t119 t120 t127 => upper 119 103 120 127 (by decide) t119 t103 t120 t127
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
  have p7017 : (f 96 → f 120 → f 127 → f 128 → False) := fun t96 t120 t127 t128 => upper 128 96 120 127 (by decide) t128 t96 t120 t127
  have p17330 : (¬f 36 → ¬f 56 → ¬f 100 → ¬f 120 → False) := pair 35 55 (by decide +kernel)
  have p55930 : (¬f 14 → ¬f 70 → f 76 → f 78 → ¬f 80 → ¬f 94 → f 106 → ¬f 110 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p4799 u0 u1 (fun tmp => p4592 tmp u2 u3 u6) u3 u4 u5 u7
  have p303945 : (¬f 56 → ¬f 88 → f 96 → ¬f 104 → ¬f 116 → ¬f 119 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6701 u0 u1 u3 u4 u5 u6 (fun tmp => p7017 u2 u6 u7 tmp)
  have p303946 : (¬f 56 → ¬f 88 → f 96 → f 103 → ¬f 104 → ¬f 116 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p303945 u0 u1 u2 u4 u5 (fun tmp => p6631 u3 tmp u6 u7) u6 u7
  have p303947 : (¬f 56 → f 96 → f 103 → ¬f 104 → ¬f 116 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p303946 u0 (fun tmp => p5259 tmp u1 u5) u1 u2 u3 u4 u5 u6
  have p303948 : (¬f 56 → f 96 → f 103 → ¬f 116 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p303947 u0 u1 u2 (fun tmp => p5968 u2 tmp u4) u3 u4 u5
  have p304127 : (f 67 → ¬f 70 → ¬f 71 → ¬f 80 → f 83 → ¬f 88 → ¬f 104 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p4519 (fun tmp => p4232 u0 tmp u4) u1 u2 u3 u5 u6
  have p304128 : (f 67 → ¬f 70 → ¬f 80 → f 83 → ¬f 88 → ¬f 104 → False) := fun u0 u1 u2 u3 u4 u5 => p304127 u0 u1 (fun tmp => p4246 u0 tmp u3) u2 u3 u4 u5
  have p426638 : (¬f 14 → ¬f 70 → f 76 → f 78 → ¬f 80 → ¬f 94 → f 106 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p55930 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p6253 u3 u6 tmp u7)
  have p621503 : (¬f 14 → f 76 → f 78 → ¬f 80 → f 86 → ¬f 94 → f 106 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p426638 u0 (fun tmp => p4401 tmp u2 u4) u1 u2 u3 u5 u6 u7
  have p621504 : (f 76 → f 78 → ¬f 80 → f 86 → ¬f 94 → f 106 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p621503 (fun tmp => p731 tmp u1) u0 u1 u2 u3 u4 u5 u6
  have p852936 : (f 76 → f 78 → f 86 → ¬f 94 → f 106 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p621504 u0 u1 (fun tmp => p4869 u0 u1 tmp) u2 u3 u4 u5
  have p1391250 : (f 20 → ¬f 36 → f 52 → f 60 → ¬f 100 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 => p17330 u1 (fun tmp => p3200 u0 u2 tmp u3) u4 u5
  have p1504040 : (¬f 68 → ¬f 83 → f 84 → f 86 → ¬f 88 → f 90 → ¬f 92 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5086 u0 (fun tmp => p4964 tmp u2 u3 u5) u1 u2 u4 u6 u7
  have p1504041 : (¬f 68 → f 76 → ¬f 83 → f 84 → f 86 → ¬f 88 → f 90 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p1504040 u0 u2 u3 u4 u5 u6 (fun tmp => p5428 u1 u3 u6 tmp) u7
  have p1504042 : (¬f 68 → f 76 → ¬f 83 → f 84 → f 86 → f 90 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p1504041 u0 u1 u2 u3 u4 (fun tmp => p5244 u3 u4 tmp) u5 u6
  have p1665846 : (f 76 → f 78 → f 86 → f 106 → f 126 → False) := fun u0 u1 u2 u3 u4 => p852936 u0 u1 u2 (fun tmp => p5528 u1 u2 tmp u4) u3 u4
  have p2613658 : (f 76 → ¬f 83 → f 84 → f 86 → f 90 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 => p1504042 (fun tmp => p4307 tmp u0 u2) u0 u1 u2 u3 u4 u5
  have p3226051 : (f 20 → f 52 → f 60 → ¬f 100 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 => p1391250 u0 (fun tmp => p3205 u0 tmp u1 u2) u1 u2 u3 u4
  have p5157525 : (¬f 12 → ¬f 68 → f 70 → ¬f 75 → f 76 → f 78 → ¬f 80 → ¬f 92 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p4711 u0 u1 (fun tmp => p4769 u2 tmp u5) u3 u4 u6 u7
  have p5157526 : (¬f 12 → f 67 → ¬f 68 → ¬f 75 → f 76 → f 78 → ¬f 80 → f 83 → ¬f 88 → ¬f 92 → ¬f 104 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p304128 u1 (fun tmp => p5157525 u0 u2 tmp u3 u4 u5 u6 u9) u6 u7 u8 u10
  have p5157527 : (¬f 12 → f 67 → ¬f 68 → f 76 → f 78 → ¬f 80 → f 83 → ¬f 88 → ¬f 92 → ¬f 104 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5157526 u0 u1 u2 (fun tmp => p4249 u1 tmp u6) u3 u4 u5 u6 u7 u8 u9
  have p5157528 : (¬f 12 → f 67 → f 76 → f 78 → ¬f 80 → f 83 → ¬f 88 → ¬f 92 → ¬f 104 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5157527 u0 u1 (fun tmp => p4287 u1 tmp u2) u2 u3 u4 u5 u6 u7 u8
  have p5556263 : (¬f 12 → f 67 → f 76 → f 78 → f 83 → ¬f 88 → ¬f 92 → ¬f 104 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5157528 u0 u1 u2 u3 (fun tmp => p4869 u2 u3 tmp) u4 u5 u6 u7
  exact ⟨p5556263,p303948,p2613658,p3226051,p1665846⟩
