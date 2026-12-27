import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have p3201 : (f 52 → f 56 → f 60 → f 116 → False) := fun t52 t56 t60 t116 => upper 52 56 60 116 (by decide) t52 t56 t60 t116
  have p3203 : (f 36 → f 52 → f 56 → f 116 → False) := fun t36 t52 t56 t116 => upper 52 36 56 116 (by decide) t52 t36 t56 t116
  have p3204 : (f 20 → f 52 → f 56 → f 116 → False) := fun t20 t52 t56 t116 => upper 52 20 56 116 (by decide) t52 t20 t56 t116
  have p3206 : (f 36 → f 52 → f 60 → f 116 → False) := fun t36 t52 t60 t116 => upper 52 36 60 116 (by decide) t52 t36 t60 t116
  have p3207 : (f 20 → f 52 → f 60 → f 116 → False) := fun t20 t52 t60 t116 => upper 52 20 60 116 (by decide) t52 t20 t60 t116
  have p3208 : (f 20 → f 36 → f 52 → f 116 → False) := fun t20 t36 t52 t116 => upper 52 20 36 116 (by decide) t52 t20 t36 t116
  have p4072 : (f 32 → f 62 → f 64 → f 128 → False) := fun t32 t62 t64 t128 => upper 64 32 62 128 (by decide) t64 t32 t62 t128
  have p4075 : (f 56 → f 60 → f 64 → f 128 → False) := fun t56 t60 t64 t128 => upper 64 56 60 128 (by decide) t64 t56 t60 t128
  have p4076 : (f 32 → f 48 → f 60 → f 64 → False) := fun t32 t48 t60 t64 => upper 64 32 48 60 (by decide) t64 t32 t48 t60
  have p4077 : (f 48 → f 60 → f 64 → f 128 → False) := fun t48 t60 t64 t128 => upper 64 48 60 128 (by decide) t64 t48 t60 t128
  have p4080 : (f 48 → f 56 → f 64 → f 128 → False) := fun t48 t56 t64 t128 => upper 64 48 56 128 (by decide) t64 t48 t56 t128
  have p4082 : (f 32 → f 48 → f 64 → f 128 → False) := fun t32 t48 t64 t128 => upper 64 32 48 128 (by decide) t64 t32 t48 t128
  have p4266 : (¬f 3 → f 67 → ¬f 68 → ¬f 71 → ¬f 75 → ¬f 83 → ¬f 99 → False) := by
    intro n3 n67 n68 n71 n75 n83 n99
    have r := n67
    change ∃ i, (z i).2.val=2 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (0 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (2 ^^^ q.val) = true →
            q.val=3 ∨ q.val=6 ∨ q.val=10 ∨ q.val=18 ∨ q.val=34 ∨ q.val=0 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n68 ⟨j,t,sj⟩).elim
        · exact (n71 ⟨j,t,sj⟩).elim
        · exact (n75 ⟨j,t,sj⟩).elim
        · exact (n83 ⟨j,t,sj⟩).elim
        · exact (n99 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n3 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p4288 : (f 67 → f 68 → f 84 → False) := fun t67 t68 t84 => upper 68 67 72 84 (by decide) t68 t67 (alt 7 (by simp) (by decide)) t84
  have p4436 : (f 67 → f 71 → f 87 → False) := fun t67 t71 t87 => upper 71 67 72 87 (by decide) t71 t67 (alt 7 (by simp) (by decide)) t87
  have p4619 : (f 74 → f 76 → f 106 → f 108 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=9 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=41 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=43 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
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
  have p4667 : (f 75 → f 76 → f 107 → f 108 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=10 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=43 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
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
  have p4706 : (¬f 12 → ¬f 68 → ¬f 74 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False) := by
    intro n12 n68 n74 n76 n80 n92 n108
    have r := n76
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (10 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (11 ^^^ q.val) = true →
            q.val=3 ∨ q.val=9 ∨ q.val=15 ∨ q.val=27 ∨ q.val=43 ∨ q.val=10 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n68 ⟨j,t,sj⟩).elim
        · exact (n74 ⟨j,t,sj⟩).elim
        · exact (n80 ⟨j,t,sj⟩).elim
        · exact (n92 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n12 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p4707 : (¬f 12 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False) := by
    intro n12 n68 n75 n76 n80 n92 n108
    have r := n76
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (9 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (11 ^^^ q.val) = true →
            q.val=3 ∨ q.val=10 ∨ q.val=15 ∨ q.val=27 ∨ q.val=43 ∨ q.val=9 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n68 ⟨j,t,sj⟩).elim
        · exact (n75 ⟨j,t,sj⟩).elim
        · exact (n80 ⟨j,t,sj⟩).elim
        · exact (n92 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n12 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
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
  have p4879 : (f 76 → f 80 → f 96 → False) := fun t76 t80 t96 => upper 80 72 76 96 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t96
  have p5003 : (f 67 → f 83 → f 84 → f 87 → False) := fun t67 t83 t84 t87 => upper 83 67 84 87 (by decide) t83 t67 t84 t87
  have p5253 : (f 84 → f 88 → f 96 → False) := fun t84 t88 t96 => upper 88 72 84 96 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t96
  have p5434 : (f 76 → f 84 → f 92 → f 96 → False) := fun t76 t84 t92 t96 => upper 92 76 84 96 (by decide) t92 t76 t84 t96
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
  have p6177 : (¬f 44 → ¬f 100 → ¬f 106 → ¬f 107 → f 108 → ¬f 112 → ¬f 124 → False) := by
    intro n44 n100 n106 n107 n108 n112 n124
    have r := n108
    change ∃ i, (z i).2.val=43 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (11 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (43 ^^^ q.val) = true →
            q.val=35 ∨ q.val=41 ∨ q.val=42 ∨ q.val=47 ∨ q.val=59 ∨ q.val=11 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n100 ⟨j,t,sj⟩).elim
        · exact (n106 ⟨j,t,sj⟩).elim
        · exact (n107 ⟨j,t,sj⟩).elim
        · exact (n112 ⟨j,t,sj⟩).elim
        · exact (n124 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n44 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6357 : (f 114 → f 115 → False) := fun t114 t115 => upper 113 49 114 115 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t114 t115
  have p6518 : (f 52 → f 116 → f 120 → f 124 → False) := fun t52 t116 t120 t124 => upper 116 52 120 124 (by decide) t116 t52 t120 t124
  have p6520 : (f 52 → f 100 → f 116 → f 120 → False) := fun t52 t100 t116 t120 => upper 116 52 100 120 (by decide) t116 t52 t100 t120
  have p6521 : (f 52 → f 84 → f 116 → f 120 → False) := fun t52 t84 t116 t120 => upper 116 52 84 120 (by decide) t116 t52 t84 t120
  have p6523 : (f 52 → f 100 → f 116 → f 124 → False) := fun t52 t100 t116 t124 => upper 116 52 100 124 (by decide) t116 t52 t100 t124
  have p6524 : (f 52 → f 84 → f 116 → f 124 → False) := fun t52 t84 t116 t124 => upper 116 52 84 124 (by decide) t116 t52 t84 t124
  have p6525 : (f 52 → f 84 → f 100 → f 116 → False) := fun t52 t84 t100 t116 => upper 116 52 84 100 (by decide) t116 t52 t84 t100
  have p6526 : (¬f 52 → ¬f 84 → ¬f 100 → ¬f 114 → f 116 → ¬f 120 → ¬f 124 → False) := by
    intro n52 n84 n100 n114 n116 n120 n124
    have r := n116
    change ∃ i, (z i).2.val=51 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (50 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (51 ^^^ q.val) = true →
            q.val=19 ∨ q.val=35 ∨ q.val=49 ∨ q.val=55 ∨ q.val=59 ∨ q.val=50 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n84 ⟨j,t,sj⟩).elim
        · exact (n100 ⟨j,t,sj⟩).elim
        · exact (n114 ⟨j,t,sj⟩).elim
        · exact (n120 ⟨j,t,sj⟩).elim
        · exact (n124 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n52 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6527 : (¬f 52 → ¬f 84 → ¬f 100 → ¬f 115 → f 116 → ¬f 120 → ¬f 124 → False) := by
    intro n52 n84 n100 n115 n116 n120 n124
    have r := n116
    change ∃ i, (z i).2.val=51 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (49 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (51 ^^^ q.val) = true →
            q.val=19 ∨ q.val=35 ∨ q.val=50 ∨ q.val=55 ∨ q.val=59 ∨ q.val=49 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n84 ⟨j,t,sj⟩).elim
        · exact (n100 ⟨j,t,sj⟩).elim
        · exact (n115 ⟨j,t,sj⟩).elim
        · exact (n120 ⟨j,t,sj⟩).elim
        · exact (n124 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n52 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p7025 : (f 64 → f 124 → f 126 → f 128 → False) := fun t64 t124 t126 t128 => upper 128 64 124 126 (by decide) t128 t64 t124 t126
  have p7034 : (f 64 → f 120 → f 124 → f 128 → False) := fun t64 t120 t124 t128 => upper 128 64 120 124 (by decide) t128 t64 t120 t124
  have p7036 : (f 64 → f 112 → f 124 → f 128 → False) := fun t64 t112 t124 t128 => upper 128 64 112 124 (by decide) t128 t64 t112 t124
  have p7037 : (f 64 → f 96 → f 124 → f 128 → False) := fun t64 t96 t124 t128 => upper 128 64 96 124 (by decide) t128 t64 t96 t124
  have p7040 : (f 64 → f 96 → f 120 → f 128 → False) := fun t64 t96 t120 t128 => upper 128 64 96 120 (by decide) t128 t64 t96 t120
  have p7041 : (f 64 → f 96 → f 112 → f 128 → False) := fun t64 t96 t112 t128 => upper 128 64 96 112 (by decide) t128 t64 t96 t112
  have p17225 : (¬f 20 → ¬f 36 → ¬f 84 → ¬f 100 → False) := pair 19 35 (by decide +kernel)
  have p17231 : (¬f 20 → ¬f 56 → ¬f 84 → ¬f 120 → False) := pair 19 55 (by decide +kernel)
  have p17232 : (¬f 20 → ¬f 60 → ¬f 84 → ¬f 124 → False) := pair 19 59 (by decide +kernel)
  have p17300 : (¬f 32 → ¬f 48 → ¬f 96 → ¬f 112 → False) := pair 31 47 (by decide +kernel)
  have p17301 : (¬f 32 → ¬f 56 → ¬f 96 → ¬f 120 → False) := pair 31 55 (by decide +kernel)
  have p17330 : (¬f 36 → ¬f 56 → ¬f 100 → ¬f 120 → False) := pair 35 55 (by decide +kernel)
  have p17331 : (¬f 36 → ¬f 60 → ¬f 100 → ¬f 124 → False) := pair 35 59 (by decide +kernel)
  have p17360 : (¬f 48 → ¬f 56 → ¬f 112 → ¬f 120 → False) := pair 47 55 (by decide +kernel)
  have p17361 : (¬f 48 → ¬f 60 → ¬f 112 → ¬f 124 → False) := pair 47 59 (by decide +kernel)
  have p17362 : (¬f 48 → ¬f 62 → ¬f 112 → ¬f 126 → False) := pair 47 61 (by decide +kernel)
  have p17364 : (¬f 56 → ¬f 60 → ¬f 120 → ¬f 124 → False) := pair 55 59 (by decide +kernel)
  have p77823 : (¬f 36 → f 52 → ¬f 56 → f 84 → ¬f 100 → f 116 → False) := fun u0 u1 u2 u3 u4 u5 => p17330 u0 u2 u4 (fun tmp => p6521 u1 u3 u5 tmp)
  have p78725 : (¬f 48 → ¬f 56 → f 64 → f 96 → ¬f 112 → f 128 → False) := fun u0 u1 u2 u3 u4 u5 => p17360 u0 u1 u4 (fun tmp => p7040 u2 u3 tmp u5)
  have p78726 : (¬f 48 → f 60 → f 64 → f 96 → ¬f 112 → f 128 → False) := fun u0 u1 u2 u3 u4 u5 => p78725 u0 (fun tmp => p4075 tmp u1 u2 u5) u2 u3 u4 u5
  have p78727 : (f 60 → f 64 → f 96 → ¬f 112 → f 128 → False) := fun u0 u1 u2 u3 u4 => p78726 (fun tmp => p4077 tmp u0 u1 u4) u0 u1 u2 u3 u4
  have p80142 : (¬f 36 → f 52 → f 60 → f 84 → ¬f 100 → f 116 → False) := fun u0 u1 u2 u3 u4 u5 => p77823 u0 u1 (fun tmp => p3201 u1 tmp u2 u5) u3 u4 u5
  have p88948 : (¬f 20 → f 52 → ¬f 56 → ¬f 84 → f 100 → f 116 → False) := fun u0 u1 u2 u3 u4 u5 => p17231 u0 u2 u3 (fun tmp => p6520 u1 u4 u5 tmp)
  have p88949 : (¬f 20 → f 52 → f 60 → ¬f 84 → f 100 → f 116 → False) := fun u0 u1 u2 u3 u4 u5 => p88948 u0 u1 (fun tmp => p3201 u1 tmp u2 u5) u3 u4 u5
  have p109133 : (¬f 12 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → f 106 → f 108 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p4711 u0 u1 (fun tmp => p4619 tmp u3 u6 u7) u2 u3 u4 u5
  have p109134 : (¬f 12 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p4707 u0 u1 u2 u3 u4 u5 (fun tmp => p109133 u0 u1 u2 u3 u4 u5 u6 tmp)
  have p112257 : (f 20 → f 52 → ¬f 60 → ¬f 100 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p17331 (fun tmp => p3208 u0 tmp u1 u4) u2 u3 u5
  have p112258 : (f 20 → f 52 → ¬f 100 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p112257 u0 u1 (fun tmp => p3207 u0 u1 tmp u3) u2 u3 u4
  have p112259 : (¬f 20 → f 36 → f 52 → ¬f 84 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p17232 u0 (fun tmp => p3206 u1 u2 tmp u4) u3 u5
  have p112260 : (¬f 20 → f 52 → ¬f 84 → ¬f 100 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p17225 u0 (fun tmp => p112259 u0 tmp u1 u2 u4 u5) u2 u3
  have p112261 : (f 52 → ¬f 84 → ¬f 100 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p112260 (fun tmp => p112258 tmp u0 u2 u3 u4) u0 u1 u2 u3 u4
  have p112262 : (¬f 3 → f 67 → ¬f 68 → ¬f 71 → ¬f 75 → f 84 → f 87 → ¬f 99 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p4266 u0 u1 u2 u3 u4 (fun tmp => p5003 u1 tmp u5 u6) u7
  have p119736 : (f 52 → ¬f 100 → f 116 → f 120 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p112261 u0 (fun tmp => p6521 u0 tmp u2 u3) u1 u2 u4
  have p119737 : (f 52 → f 116 → f 120 → ¬f 124 → False) := fun u0 u1 u2 u3 => p119736 u0 (fun tmp => p6520 u0 tmp u1 u2) u1 u2 u3
  have p134405 : (¬f 32 → f 76 → ¬f 80 → f 84 → ¬f 88 → ¬f 94 → f 96 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5618 u0 u2 u4 (fun tmp => p5434 u1 u3 tmp u6) u5 u6 u7
  have p191208 : (f 52 → f 116 → f 120 → False) := fun u0 u1 u2 => p119737 u0 u1 u2 (fun tmp => p6518 u0 u1 u2 tmp)
  have p191210 : (f 60 → f 64 → f 96 → f 128 → False) := fun u0 u1 u2 u3 => p78727 u0 u1 u2 (fun tmp => p7041 u1 u2 tmp u3) u3
  have p303925 : (¬f 36 → f 52 → f 84 → ¬f 100 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p17331 u0 (fun tmp => p80142 u0 u1 tmp u2 u3 u4) u3 u5
  have p303926 : (¬f 36 → f 52 → f 84 → ¬f 100 → f 116 → False) := fun u0 u1 u2 u3 u4 => p303925 u0 u1 u2 u3 u4 (fun tmp => p6524 u1 u2 u4 tmp)
  have p303970 : (f 52 → f 56 → f 84 → ¬f 100 → f 116 → False) := fun u0 u1 u2 u3 u4 => p303926 (fun tmp => p3203 tmp u0 u1 u4) u0 u2 u3 u4
  have p303971 : (f 52 → f 56 → f 84 → f 116 → False) := fun u0 u1 u2 u3 => p303970 u0 u1 u2 (fun tmp => p6525 u0 u2 tmp u3) u3
  have p304196 : (¬f 20 → ¬f 36 → f 52 → ¬f 100 → f 116 → False) := fun u0 u1 u2 u3 u4 => p17225 u0 u1 (fun tmp => p303926 u1 u2 tmp u3 u4) u3
  have p304197 : (¬f 36 → f 52 → f 56 → ¬f 100 → f 116 → False) := fun u0 u1 u2 u3 u4 => p304196 (fun tmp => p3204 tmp u1 u2 u4) u0 u1 u3 u4
  have p322856 : (¬f 52 → ¬f 84 → ¬f 100 → f 115 → f 116 → ¬f 120 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6526 u0 u1 u2 (fun tmp => p6357 tmp u3) u4 u5 u6
  have p322857 : (¬f 52 → ¬f 84 → ¬f 100 → f 116 → ¬f 120 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p6527 u0 u1 u2 (fun tmp => p322856 u0 u1 u2 tmp u3 u4 u5) u3 u4 u5
  have p380530 : (f 48 → ¬f 56 → f 64 → ¬f 120 → ¬f 124 → f 128 → False) := fun u0 u1 u2 u3 u4 u5 => p17364 u1 (fun tmp => p4077 u0 tmp u2 u5) u3 u4
  have p380531 : (f 48 → f 64 → ¬f 120 → ¬f 124 → f 128 → False) := fun u0 u1 u2 u3 u4 => p380530 u0 (fun tmp => p4080 u0 tmp u1 u4) u1 u2 u3 u4
  have p384424 : (¬f 36 → f 52 → f 56 → f 116 → f 124 → False) := fun u0 u1 u2 u3 u4 => p304197 u0 u1 u2 (fun tmp => p6523 u1 tmp u3 u4) u3
  have p384425 : (f 52 → f 56 → f 116 → f 124 → False) := fun u0 u1 u2 u3 => p384424 (fun tmp => p3203 tmp u0 u1 u2) u0 u1 u2 u3
  have p514758 : (¬f 84 → ¬f 100 → f 116 → ¬f 120 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p322857 (fun tmp => p112261 tmp u0 u1 u2 u4) u0 u1 u2 u3 u4
  have p606646 : (¬f 3 → f 67 → ¬f 68 → ¬f 75 → f 84 → f 87 → ¬f 99 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p112262 u0 u1 u2 (fun tmp => p4436 u1 tmp u5) u3 u4 u5 u6
  have p606647 : (f 67 → ¬f 68 → ¬f 75 → f 84 → f 87 → ¬f 99 → False) := fun u0 u1 u2 u3 u4 u5 => p606646 (fun tmp => p61 tmp u0) u0 u1 u2 u3 u4 u5
  have p628226 : (¬f 44 → f 75 → f 76 → ¬f 100 → ¬f 106 → f 108 → ¬f 112 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6177 u0 u3 u4 (fun tmp => p4667 u1 u2 tmp u5) u5 u6 u7
  have p628227 : (¬f 12 → ¬f 44 → ¬f 68 → ¬f 74 → f 76 → ¬f 80 → ¬f 92 → ¬f 100 → ¬f 106 → f 108 → ¬f 112 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p4711 u0 u2 u3 (fun tmp => p628226 u1 tmp u4 u7 u8 u9 u10 u11) u4 u5 u6
  have p639484 : (¬f 12 → ¬f 44 → ¬f 68 → ¬f 74 → f 76 → ¬f 80 → ¬f 92 → ¬f 100 → ¬f 106 → ¬f 112 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p4706 u0 u2 u3 u4 u5 u6 (fun tmp => p628227 u0 u1 u2 u3 u4 u5 u6 u7 u8 tmp u9 u10)
  have p732856 : (f 52 → f 60 → ¬f 84 → f 100 → f 116 → False) := fun u0 u1 u2 u3 u4 => p88949 (fun tmp => p3207 tmp u0 u1 u4) u0 u1 u2 u3 u4
  have p1095202 : (f 52 → f 60 → f 100 → f 116 → False) := fun u0 u1 u2 u3 => p732856 u0 u1 (fun tmp => p6525 u0 tmp u2 u3) u2 u3
  have p1095208 : (¬f 36 → f 52 → f 84 → f 116 → False) := fun u0 u1 u2 u3 => p303926 u0 u1 u2 (fun tmp => p6525 u1 u2 tmp u3) u3
  have p1131764 : (f 52 → f 60 → f 84 → f 116 → False) := fun u0 u1 u2 u3 => p1095208 (fun tmp => p3206 tmp u0 u1 u3) u0 u2 u3
  have p1378206 : (f 36 → f 52 → ¬f 56 → ¬f 84 → f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 => p17231 (fun tmp => p3208 tmp u0 u1 u4) u2 u3 u5
  have p1378207 : (f 36 → f 52 → ¬f 56 → f 116 → ¬f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p1378206 u0 u1 u2 (fun tmp => p6524 u1 tmp u3 u5) u3 u4
  have p1380130 : (¬f 32 → f 76 → f 84 → ¬f 88 → ¬f 94 → f 96 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p134405 u0 u1 (fun tmp => p4879 u1 tmp u5) u2 u3 u4 u5 u6
  have p1399544 : (f 52 → f 56 → ¬f 60 → ¬f 84 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p17232 (fun tmp => p3204 tmp u0 u1 u4) u2 u3 u5
  have p1399545 : (¬f 36 → f 52 → f 56 → ¬f 60 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p1399544 u1 u2 u3 (fun tmp => p1095208 u0 u1 tmp u4) u4 u5
  have p1404145 : (f 52 → ¬f 56 → ¬f 60 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p17364 u1 u2 (fun tmp => p191208 u0 u3 tmp) u4
  have p1404146 : (f 52 → ¬f 60 → f 84 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p1404145 u0 (fun tmp => p303971 u0 tmp u2 u3) u1 u3 u4
  have p1409005 : (¬f 60 → f 64 → ¬f 112 → ¬f 120 → ¬f 124 → f 128 → False) := fun u0 u1 u2 u3 u4 u5 => p17361 (fun tmp => p380531 tmp u1 u3 u4 u5) u0 u2 u4
  have p1409006 : (¬f 60 → f 64 → f 96 → ¬f 120 → ¬f 124 → f 128 → False) := fun u0 u1 u2 u3 u4 u5 => p1409005 u0 u1 (fun tmp => p7041 u1 u2 tmp u5) u3 u4 u5
  have p1409007 : (¬f 60 → f 64 → f 96 → ¬f 124 → f 128 → False) := fun u0 u1 u2 u3 u4 => p1409006 u0 u1 u2 (fun tmp => p7040 u1 u2 tmp u4) u3 u4
  have p1443554 : (¬f 36 → f 52 → f 56 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p1399545 u0 u1 u2 (fun tmp => p3201 u1 u2 tmp u3) u3 u4
  have p1443555 : (¬f 36 → f 52 → f 56 → f 116 → False) := fun u0 u1 u2 u3 => p1443554 u0 u1 u2 u3 (fun tmp => p384425 u1 u2 u3 tmp)
  have p1502457 : (¬f 32 → f 48 → f 64 → ¬f 96 → ¬f 120 → f 128 → False) := fun u0 u1 u2 u3 u4 u5 => p17301 u0 (fun tmp => p4080 u1 tmp u2 u5) u3 u4
  have p1502458 : (¬f 32 → f 64 → ¬f 96 → ¬f 112 → ¬f 120 → f 128 → False) := fun u0 u1 u2 u3 u4 u5 => p17300 u0 (fun tmp => p1502457 u0 tmp u1 u2 u4 u5) u2 u3
  have p1502459 : (f 32 → ¬f 48 → f 64 → ¬f 112 → ¬f 126 → f 128 → False) := fun u0 u1 u2 u3 u4 u5 => p17362 u1 (fun tmp => p4072 u0 tmp u2 u5) u3 u4
  have p1502460 : (f 32 → f 64 → ¬f 112 → ¬f 126 → f 128 → False) := fun u0 u1 u2 u3 u4 => p1502459 u0 (fun tmp => p4082 u0 tmp u1 u4) u1 u2 u3 u4
  have p1502461 : (f 64 → ¬f 96 → ¬f 112 → ¬f 120 → ¬f 126 → f 128 → False) := fun u0 u1 u2 u3 u4 u5 => p1502458 (fun tmp => p1502460 tmp u0 u2 u4 u5) u0 u1 u2 u3 u5
  have p1502462 : (f 64 → ¬f 96 → ¬f 112 → f 124 → ¬f 126 → f 128 → False) := fun u0 u1 u2 u3 u4 u5 => p1502461 u0 u1 u2 (fun tmp => p7034 u0 tmp u3 u5) u4 u5
  have p1509514 : (f 64 → ¬f 96 → ¬f 112 → f 124 → f 128 → False) := fun u0 u1 u2 u3 u4 => p1502462 u0 u1 u2 u3 (fun tmp => p7025 u0 u3 tmp u4) u4
  have p1509515 : (f 64 → ¬f 112 → f 124 → f 128 → False) := fun u0 u1 u2 u3 => p1509514 u0 (fun tmp => p7037 u0 tmp u2 u3) u1 u2 u3
  have p1509516 : (f 64 → f 124 → f 128 → False) := fun u0 u1 u2 => p1509515 u0 (fun tmp => p7036 u0 tmp u1 u2) u1 u2
  have p1515675 : (f 20 → f 52 → ¬f 60 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p1404145 u1 (fun tmp => p3204 u0 u1 tmp u3) u2 u3 u4
  have p1538219 : (¬f 36 → f 52 → ¬f 56 → f 60 → f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 => p17330 u0 u2 (fun tmp => p1095202 u1 u3 tmp u4) u5
  have p1538220 : (f 52 → ¬f 56 → f 60 → f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 => p1538219 (fun tmp => p3206 tmp u0 u2 u3) u0 u1 u2 u3 u4
  have p1556174 : (¬f 36 → f 52 → ¬f 100 → f 116 → ¬f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p17330 u0 (fun tmp => p384425 u1 tmp u3 u5) u2 u4
  have p1556189 : (¬f 36 → f 52 → ¬f 100 → f 116 → f 124 → False) := fun u0 u1 u2 u3 u4 => p1556174 u0 u1 u2 u3 (fun tmp => p191208 u1 u3 tmp) u4
  have p1569598 : (f 52 → f 84 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 => p1404146 u0 (fun tmp => p1131764 u0 tmp u1 u2) u1 u2 u3
  have p1569599 : (f 52 → f 84 → f 116 → False) := fun u0 u1 u2 => p1569598 u0 u1 u2 (fun tmp => p6524 u0 u1 u2 tmp)
  have p1664732 : (f 67 → ¬f 75 → f 84 → f 87 → ¬f 99 → False) := fun u0 u1 u2 u3 u4 => p606647 u0 (fun tmp => p4288 u0 tmp u2) u1 u2 u3 u4
  have p1665778 : (f 52 → ¬f 56 → f 60 → f 116 → False) := fun u0 u1 u2 u3 => p1538220 u0 u1 u2 u3 (fun tmp => p191208 u0 u3 tmp)
  have p1665779 : (f 52 → f 60 → f 116 → False) := fun u0 u1 u2 => p1665778 u0 (fun tmp => p3201 u0 tmp u1 u2) u1 u2
  have p1665780 : (f 52 → ¬f 100 → f 116 → ¬f 120 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p514758 (fun tmp => p1569599 u0 tmp u2) u1 u2 u3 u4
  have p1665781 : (f 52 → ¬f 100 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 => p1665780 u0 u1 u2 (fun tmp => p191208 u0 u2 tmp) u3
  have p1665813 : (f 52 → f 56 → f 116 → False) := fun u0 u1 u2 => p1443555 (fun tmp => p3203 tmp u0 u1 u2) u0 u1 u2
  have p1665832 : (¬f 60 → f 64 → f 96 → f 128 → False) := fun u0 u1 u2 u3 => p1409007 u0 u1 u2 (fun tmp => p1509516 u1 tmp u3) u3
  have p1665835 : (f 20 → f 52 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 => p1515675 u0 u1 (fun tmp => p1665779 u1 tmp u2) u2 u3
  have p1665836 : (¬f 36 → f 52 → ¬f 100 → f 116 → False) := fun u0 u1 u2 u3 => p1665781 u1 u2 u3 (fun tmp => p1556189 u0 u1 u2 u3 tmp)
  have p1665868 : (f 36 → f 52 → ¬f 56 → f 116 → f 124 → False) := fun u0 u1 u2 u3 u4 => p1378207 u0 u1 u2 u3 (fun tmp => p191208 u1 u3 tmp) u4
  have p1789139 : (¬f 12 → ¬f 44 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 100 → ¬f 107 → f 108 → ¬f 112 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6177 u1 u7 (fun tmp => p109134 u0 u2 u3 u4 u5 u6 tmp) u8 u9 u10 u11
  have p1789140 : (¬f 12 → ¬f 44 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 112 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p4707 u0 u2 u3 u4 u5 u6 (fun tmp => p1789139 u0 u1 u2 u3 u4 u5 u6 u7 u8 tmp u9 u10)
  have p1893915 : (f 64 → f 96 → f 128 → False) := fun u0 u1 u2 => p1665832 (fun tmp => p191210 tmp u0 u1 u2) u0 u1 u2
  have p1968782 : (f 36 → f 52 → f 116 → f 124 → False) := fun u0 u1 u2 u3 => p1665868 u0 u1 (fun tmp => p384425 u1 tmp u2 u3) u2 u3
  have p1969995 : (f 52 → ¬f 100 → f 116 → f 124 → False) := fun u0 u1 u2 u3 => p1665836 (fun tmp => p1968782 tmp u0 u2 u3) u0 u1 u2
  have p1969996 : (f 52 → f 116 → f 124 → False) := fun u0 u1 u2 => p1969995 u0 (fun tmp => p6523 u0 tmp u1 u2) u1 u2
  have p2613631 : (¬f 32 → f 76 → f 84 → ¬f 94 → f 96 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 => p1380130 u0 u1 u2 (fun tmp => p5253 u2 tmp u4) u3 u4 u5
  have p2614539 : (f 20 → f 52 → f 116 → False) := fun u0 u1 u2 => p1665835 u0 u1 u2 (fun tmp => p1969996 u1 u2 tmp)
  have p2747345 : (f 52 → ¬f 56 → ¬f 84 → f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 => p17231 (fun tmp => p2614539 tmp u0 u3) u1 u2 u4
  have p2747346 : (f 52 → ¬f 84 → f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 => p2747345 u0 (fun tmp => p1665813 u0 tmp u2) u1 u2 u3
  have p2934193 : (f 52 → ¬f 84 → f 116 → False) := fun u0 u1 u2 => p2747346 u0 u1 u2 (fun tmp => p191208 u0 u2 tmp)
  have p2934194 : (f 52 → f 116 → False) := fun u0 u1 => p2934193 u0 (fun tmp => p1569599 u0 tmp u1) u1
  have p4839726 : (f 48 → f 60 → f 64 → f 76 → f 84 → ¬f 94 → f 96 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2613631 (fun tmp => p4076 tmp u0 u1 u2) u3 u4 u5 u6 u7
  have p4839727 : (f 48 → f 60 → f 64 → f 76 → f 84 → ¬f 94 → f 96 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p4839726 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p1893915 u2 u6 tmp)
  exact ⟨p109134,p639484,p1664732,p1789140,p2934194,p4839727⟩
