import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have advance (i j : Nat) (b : i < track.length) (hx : track[i] ∉ w) (t : c i j) : c (i+1) (j+1) := by
    unfold c at *
    rw [List.take_succ_eq_append_getElem b, List.countP_append]
    have miss : w.contains track[i] = false := by simpa using hx
    simp only [List.countP_cons, miss, Bool.not_false, if_true, List.countP_nil]
    omega
  have tooMany : c 32 10 → False := by
    intro bad
    have large := bad
    have bound : (track.take 32).countP (fun x => !w.contains x) = 9 := by
      have table : track.take 32 = (List.range 64).filter odd := by decide +kernel
      rw [table]
      have bal : ((List.range 64).filter fun x => !w.contains x).countP (fun x => odd x == true) = 9 :=
        h.2.2.2.2.2.2.2.2.2.2.1 true
      simpa [List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
    change 10 ≤ (track.take 32).countP (fun x => !w.contains x) at large
    rw [bound] at large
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
  have p193 : (f 3 → f 4 → f 20 → False) := fun t3 t4 t20 => upper 4 3 8 20 (by decide) t4 t3 (basePin 7 (by simp) (by decide)) t20
  have p203 : (f 2 → f 4 → f 20 → False) := fun t2 t4 t20 => upper 4 2 8 20 (by decide) t4 t2 (basePin 7 (by simp) (by decide)) t20
  have p212 : (f 4 → f 12 → f 20 → False) := fun t4 t12 t20 => upper 4 8 12 20 (by decide) t4 (basePin 7 (by simp) (by decide)) t12 t20
  have p435 : (f 4 → f 16 → False) := fun t4 t16 => upper 8 4 16 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t16 (alt 7 (by simp) (by decide))
  have p542 : (f 10 → f 12 → f 26 → f 42 → False) := fun t10 t12 t26 t42 => upper 10 12 26 42 (by decide) t10 t12 t26 t42
  have p588 : (f 11 → f 12 → f 27 → f 43 → False) := fun t11 t12 t27 t43 => upper 11 12 27 43 (by decide) t11 t12 t27 t43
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
  have p690 : (f 14 → f 15 → False) := fun t14 t15 => upper 13 14 15 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t15 (alt 12 (by simp) (by decide))
  have p699 : (f 14 → f 29 → False) := fun t14 t29 => upper 13 14 29 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t29 (alt 12 (by simp) (by decide))
  have p709 : (f 15 → f 29 → False) := fun t15 t29 => upper 13 15 29 77 (by decide) (basePin 12 (by simp) (by decide)) t15 t29 (alt 12 (by simp) (by decide))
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
  have p878 : (f 12 → f 16 → f 32 → False) := fun t12 t16 t32 => upper 16 8 12 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t32
  have p985 : (f 18 → f 20 → f 22 → f 26 → False) := fun t18 t20 t22 t26 => upper 18 20 22 26 (by decide) t18 t20 t22 t26
  have p989 : (f 2 → f 18 → f 20 → f 26 → False) := fun t2 t18 t20 t26 => upper 18 2 20 26 (by decide) t18 t2 t20 t26
  have p1035 : (f 19 → f 20 → f 23 → f 27 → False) := fun t19 t20 t23 t27 => upper 19 20 23 27 (by decide) t19 t20 t23 t27
  have p1039 : (f 3 → f 19 → f 20 → f 27 → False) := fun t3 t19 t20 t27 => upper 19 3 20 27 (by decide) t19 t3 t20 t27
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
  have p1144 : (f 140 → f 148 → False) := exclude 11 19 (by decide +kernel)
  have p1333 : (f 20 → f 23 → f 24 → False) := fun t20 t23 t24 => upper 24 8 20 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t23
  have p1343 : (f 20 → f 22 → f 24 → False) := fun t20 t22 t24 => upper 24 8 20 22 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t22
  have p1570 : (f 12 → f 26 → f 27 → f 28 → False) := fun t12 t26 t27 t28 => upper 28 12 26 27 (by decide) t28 t12 t26 t27
  have p1574 : (f 12 → f 27 → f 28 → f 32 → False) := fun t12 t27 t28 t32 => upper 28 12 27 32 (by decide) t28 t12 t27 t32
  have p1577 : (f 12 → f 20 → f 27 → f 28 → False) := fun t12 t20 t27 t28 => upper 28 12 20 27 (by decide) t28 t12 t20 t27
  have p1587 : (f 12 → f 20 → f 26 → f 28 → False) := fun t12 t20 t26 t28 => upper 28 12 20 26 (by decide) t28 t12 t20 t26
  have p2011 : (f 35 → f 36 → f 39 → f 43 → False) := fun t35 t36 t39 t43 => upper 35 36 39 43 (by decide) t35 t36 t39 t43
  have p2128 : (f 140 → f 164 → False) := exclude 11 35 (by decide +kernel)
  have p2355 : (f 39 → f 40 → f 56 → False) := fun t39 t40 t56 => upper 40 8 39 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t39 t56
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
  have p2619 : (f 12 → f 42 → f 43 → f 44 → False) := fun t12 t42 t43 t44 => upper 44 12 42 43 (by decide) t44 t12 t42 t43
  have p2626 : (f 12 → f 36 → f 43 → f 44 → False) := fun t12 t36 t43 t44 => upper 44 12 36 43 (by decide) t44 t12 t36 t43
  have p2957 : (f 50 → f 51 → False) := fun t50 t51 => upper 49 50 51 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t51 (alt 48 (by simp) (by decide))
  have p2961 : (f 50 → f 53 → False) := fun t50 t53 => upper 49 50 53 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t53 (alt 48 (by simp) (by decide))
  have p2964 : (f 50 → f 57 → False) := fun t50 t57 => upper 49 50 57 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t57 (alt 48 (by simp) (by decide))
  have p2971 : (f 51 → f 53 → False) := fun t51 t53 => upper 49 51 53 113 (by decide) (basePin 48 (by simp) (by decide)) t51 t53 (alt 48 (by simp) (by decide))
  have p2974 : (f 51 → f 57 → False) := fun t51 t57 => upper 49 51 57 113 (by decide) (basePin 48 (by simp) (by decide)) t51 t57 (alt 48 (by simp) (by decide))
  have p2980 : (f 53 → f 57 → False) := fun t53 t57 => upper 49 53 57 113 (by decide) (basePin 48 (by simp) (by decide)) t53 t57 (alt 48 (by simp) (by decide))
  have p3201 : (f 52 → f 56 → f 60 → f 116 → False) := fun t52 t56 t60 t116 => upper 52 56 60 116 (by decide) t52 t56 t60 t116
  have p3203 : (f 36 → f 52 → f 56 → f 116 → False) := fun t36 t52 t56 t116 => upper 52 36 56 116 (by decide) t52 t36 t56 t116
  have p3206 : (f 36 → f 52 → f 60 → f 116 → False) := fun t36 t52 t60 t116 => upper 52 36 60 116 (by decide) t52 t36 t60 t116
  have p3207 : (f 20 → f 52 → f 60 → f 116 → False) := fun t20 t52 t60 t116 => upper 52 20 60 116 (by decide) t52 t20 t60 t116
  have p3208 : (f 20 → f 36 → f 52 → f 116 → False) := fun t20 t36 t52 t116 => upper 52 20 36 116 (by decide) t52 t20 t36 t116
  have p3360 : (f 54 → f 56 → f 62 → f 64 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=53 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=55 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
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
  have p4145 : (f 67 → f 97 → False) := fun t67 t97 => upper 65 1 67 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t97
  have p4439 : (f 71 → f 79 → f 87 → False) := fun t71 t79 t87 => upper 71 72 79 87 (by decide) t71 (alt 7 (by simp) (by decide)) t79 t87
  have p4442 : (f 71 → f 87 → f 103 → False) := fun t71 t87 t103 => upper 71 72 87 103 (by decide) t71 (alt 7 (by simp) (by decide)) t87 t103
  have p4502 : (f 70 → f 104 → False) := fun t70 t104 => upper 72 8 70 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t104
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
  have p5034 : (¬f 19 → ¬f 67 → ¬f 81 → f 83 → ¬f 84 → ¬f 91 → ¬f 115 → False) := by
    intro n19 n67 n81 n83 n84 n91 n115
    have r := n83
    change ∃ i, (z i).2.val=18 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (22 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (18 ^^^ q.val) = true →
            q.val=2 ∨ q.val=16 ∨ q.val=19 ∨ q.val=26 ∨ q.val=50 ∨ q.val=22 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n67 ⟨j,t,sj⟩).elim
        · exact (n81 ⟨j,t,sj⟩).elim
        · exact (n84 ⟨j,t,sj⟩).elim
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
  have p5219 : (¬f 23 → ¬f 71 → ¬f 83 → f 87 → ¬f 88 → ¬f 95 → ¬f 119 → False) := by
    intro n23 n71 n83 n87 n88 n95 n119
    have r := n87
    change ∃ i, (z i).2.val=22 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (20 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (22 ^^^ q.val) = true →
            q.val=6 ∨ q.val=18 ∨ q.val=23 ∨ q.val=30 ∨ q.val=54 ∨ q.val=20 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n71 ⟨j,t,sj⟩).elim
        · exact (n83 ⟨j,t,sj⟩).elim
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
  have p5259 : (f 88 → f 96 → f 120 → False) := fun t88 t96 t120 => upper 88 72 96 120 (by decide) t88 (alt 7 (by simp) (by decide)) t96 t120
  have p5498 : (f 86 → f 93 → f 94 → f 96 → False) := fun t86 t93 t94 t96 => upper 94 86 93 96 (by decide) t94 t86 t93 t96
  have p5500 : (f 93 → f 94 → f 96 → f 126 → False) := fun t93 t94 t96 t126 => upper 94 93 96 126 (by decide) t94 t93 t96 t126
  have p5516 : (f 78 → f 86 → f 94 → f 96 → False) := fun t78 t86 t94 t96 => upper 94 78 86 96 (by decide) t94 t78 t86 t96
  have p5517 : (f 86 → f 94 → f 96 → f 126 → False) := fun t86 t94 t96 t126 => upper 94 86 96 126 (by decide) t94 t86 t96 t126
  have p5519 : (f 78 → f 94 → f 96 → f 126 → False) := fun t78 t94 t96 t126 => upper 94 78 96 126 (by decide) t94 t78 t96 t126
  have p5543 : (f 93 → f 95 → f 96 → f 127 → False) := fun t93 t95 t96 t127 => upper 95 93 96 127 (by decide) t95 t93 t96 t127
  have p5550 : (f 87 → f 95 → f 96 → f 127 → False) := fun t87 t95 t96 t127 => upper 95 87 96 127 (by decide) t95 t87 t96 t127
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
  have p5966 : (f 103 → f 104 → f 112 → False) := fun t103 t104 t112 => upper 104 72 103 112 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t112
  have p5968 : (f 103 → f 104 → f 120 → False) := fun t103 t104 t120 => upper 104 72 103 120 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t120
  have p6132 : (¬f 43 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → ¬f 123 → False) := by
    intro n43 n99 n105 n107 n108 n111 n123
    have r := n107
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (10 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (42 ^^^ q.val) = true →
            q.val=34 ∨ q.val=40 ∨ q.val=43 ∨ q.val=46 ∨ q.val=58 ∨ q.val=10 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n99 ⟨j,t,sj⟩).elim
        · exact (n105 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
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
  have p6143 : (f 107 → f 108 → f 112 → f 124 → False) := fun t107 t108 t112 t124 => upper 108 107 112 124 (by decide) t108 t107 t112 t124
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
  have p6244 : (f 102 → f 110 → f 112 → f 126 → False) := fun t102 t110 t112 t126 => upper 110 102 112 126 (by decide) t110 t102 t112 t126
  have p6247 : (f 78 → f 110 → f 112 → f 126 → False) := fun t78 t110 t112 t126 => upper 110 78 112 126 (by decide) t110 t78 t112 t126
  have p6270 : (f 109 → f 111 → f 112 → f 127 → False) := fun t109 t111 t112 t127 => upper 111 109 112 127 (by decide) t111 t109 t112 t127
  have p6274 : (f 107 → f 111 → f 112 → f 127 → False) := fun t107 t111 t112 t127 => upper 111 107 112 127 (by decide) t111 t107 t112 t127
  have p6280 : (f 79 → f 111 → f 112 → f 127 → False) := fun t79 t111 t112 t127 => upper 111 79 112 127 (by decide) t111 t79 t112 t127
  have p6366 : (f 97 → f 114 → False) := fun t97 t114 => upper 113 49 97 114 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t114
  have p6376 : (f 97 → f 115 → False) := fun t97 t115 => upper 113 49 97 115 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t115
  have p6382 : (f 97 → f 117 → False) := fun t97 t117 => upper 113 49 97 117 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t117
  have p6385 : (f 97 → f 121 → False) := fun t97 t121 => upper 113 49 97 121 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t121
  have p6518 : (f 52 → f 116 → f 120 → f 124 → False) := fun t52 t116 t120 t124 => upper 116 52 120 124 (by decide) t116 t52 t120 t124
  have p6520 : (f 52 → f 100 → f 116 → f 120 → False) := fun t52 t100 t116 t120 => upper 116 52 100 120 (by decide) t116 t52 t100 t120
  have p6521 : (f 52 → f 84 → f 116 → f 120 → False) := fun t52 t84 t116 t120 => upper 116 52 84 120 (by decide) t116 t52 t84 t120
  have p6523 : (f 52 → f 100 → f 116 → f 124 → False) := fun t52 t100 t116 t124 => upper 116 52 100 124 (by decide) t116 t52 t100 t124
  have p6598 : (f 102 → f 118 → f 120 → f 126 → False) := fun t102 t118 t120 t126 => upper 118 102 120 126 (by decide) t118 t102 t120 t126
  have p6599 : (f 86 → f 118 → f 120 → f 126 → False) := fun t86 t118 t120 t126 => upper 118 86 120 126 (by decide) t118 t86 t120 t126
  have p6655 : (f 55 → f 87 → f 119 → f 127 → False) := fun t55 t87 t119 t127 => upper 119 55 87 127 (by decide) t119 t55 t87 t127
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
  have p6801 : (f 107 → f 123 → f 124 → f 127 → False) := fun t107 t123 t124 t127 => upper 123 107 124 127 (by decide) t123 t107 t124 t127
  have p6882 : (f 109 → f 125 → f 126 → f 127 → False) := fun t109 t125 t126 t127 => upper 125 109 126 127 (by decide) t125 t109 t126 t127
  have p6883 : (f 93 → f 125 → f 126 → f 127 → False) := fun t93 t125 t126 t127 => upper 125 93 126 127 (by decide) t125 t93 t126 t127
  have p7017 : (f 96 → f 120 → f 127 → f 128 → False) := fun t96 t120 t127 t128 => upper 128 96 120 127 (by decide) t128 t96 t120 t127
  have p7029 : (f 96 → f 112 → f 126 → f 128 → False) := fun t96 t112 t126 t128 => upper 128 96 112 126 (by decide) t128 t96 t112 t126
  have p7038 : (f 96 → f 112 → f 120 → f 128 → False) := fun t96 t112 t120 t128 => upper 128 96 112 120 (by decide) t128 t96 t112 t120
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
  have p17322 : (¬f 62 → f 97 → ¬f 126 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 61 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 61 (by decide) lo hi)
  have p17331 : (¬f 36 → ¬f 60 → ¬f 100 → ¬f 124 → False) := pair 35 59 (by decide +kernel)
  have p18043 : (¬f 2 → ¬f 66 → ¬(1 ∉ w) → False) := fun a b n => n (absent 1 (by decide) a b)
  have p18045 : (1 ∉ w) → ¬c 1 1 → False := fun u h => h (advance 0 0 (by decide) u (Nat.zero_le _))
  have p18064 : (¬f 3 → ¬f 67 → ¬(2 ∉ w) → False) := fun a b n => n (absent 2 (by decide) a b)
  have p18068 : ((2 ∉ w) → c 1 1 → ¬c 2 2 → False) := fun m u h => h (advance 1 1 (by decide) m u)
  have p18085 : (¬f 5 → ¬f 69 → ¬(4 ∉ w) → False) := fun a b n => n (absent 4 (by decide) a b)
  have p18091 : ((4 ∉ w) → c 2 2 → ¬c 3 3 → False) := fun m u h => h (advance 2 2 (by decide) m u)
  have p18111 : (c 3 3 → ¬c 4 3 → False) := fun u h => h (stay 3 3 (by decide) u)
  have p18127 : (¬f 9 → ¬f 73 → ¬(8 ∉ w) → False) := fun a b n => n (absent 8 (by decide) a b)
  have p18135 : ((8 ∉ w) → c 4 3 → ¬c 5 4 → False) := fun m u h => h (advance 4 3 (by decide) m u)
  have p18155 : (c 5 4 → ¬c 6 4 → False) := fun u h => h (stay 5 4 (by decide) u)
  have p18169 : (¬f 14 → ¬f 78 → ¬(13 ∉ w) → False) := fun a b n => n (absent 13 (by decide) a b)
  have p18176 : (c 6 4 → ¬c 7 4 → False) := fun u h => h (stay 6 4 (by decide) u)
  have p18179 : ((13 ∉ w) → c 6 4 → ¬c 7 5 → False) := fun m u h => h (advance 6 4 (by decide) m u)
  have p18190 : (¬f 15 → ¬f 79 → ¬(14 ∉ w) → False) := fun a b n => n (absent 14 (by decide) a b)
  have p18199 : (c 7 5 → ¬c 8 5 → False) := fun u h => h (stay 7 5 (by decide) u)
  have p18200 : ((14 ∉ w) → c 7 4 → ¬c 8 5 → False) := fun m u h => h (advance 7 4 (by decide) m u)
  have p18202 : ((14 ∉ w) → c 7 5 → ¬c 8 6 → False) := fun m u h => h (advance 7 5 (by decide) m u)
  have p18211 : (¬f 17 → ¬f 81 → ¬(16 ∉ w) → False) := fun a b n => n (absent 16 (by decide) a b)
  have p18223 : ((16 ∉ w) → c 8 5 → ¬c 9 6 → False) := fun m u h => h (advance 8 5 (by decide) m u)
  have p18225 : ((16 ∉ w) → c 8 6 → ¬c 9 7 → False) := fun m u h => h (advance 8 6 (by decide) m u)
  have p18243 : (c 9 6 → ¬c 10 6 → False) := fun u h => h (stay 9 6 (by decide) u)
  have p18245 : (c 9 7 → ¬c 10 7 → False) := fun u h => h (stay 9 7 (by decide) u)
  have p18264 : (c 10 6 → ¬c 11 6 → False) := fun u h => h (stay 10 6 (by decide) u)
  have p18266 : (c 10 7 → ¬c 11 7 → False) := fun u h => h (stay 10 7 (by decide) u)
  have p18285 : (c 11 6 → ¬c 12 6 → False) := fun u h => h (stay 11 6 (by decide) u)
  have p18287 : (c 11 7 → ¬c 12 7 → False) := fun u h => h (stay 11 7 (by decide) u)
  have p18306 : (c 12 6 → ¬c 13 6 → False) := fun u h => h (stay 12 6 (by decide) u)
  have p18308 : (c 12 7 → ¬c 13 7 → False) := fun u h => h (stay 12 7 (by decide) u)
  have p18327 : (c 13 6 → ¬c 14 6 → False) := fun u h => h (stay 13 6 (by decide) u)
  have p18329 : (c 13 7 → ¬c 14 7 → False) := fun u h => h (stay 13 7 (by decide) u)
  have p18337 : (¬f 29 → ¬f 93 → ¬(28 ∉ w) → False) := fun a b n => n (absent 28 (by decide) a b)
  have p18350 : (c 14 7 → ¬c 15 7 → False) := fun u h => h (stay 14 7 (by decide) u)
  have p18351 : ((28 ∉ w) → c 14 6 → ¬c 15 7 → False) := fun m u h => h (advance 14 6 (by decide) m u)
  have p18547 : (¬f 50 → ¬f 114 → ¬(49 ∉ w) → False) := fun a b n => n (absent 49 (by decide) a b)
  have p18560 : (c 24 7 → ¬c 25 7 → False) := fun u h => h (stay 24 7 (by decide) u)
  have p18563 : ((49 ∉ w) → c 24 7 → ¬c 25 8 → False) := fun m u h => h (advance 24 7 (by decide) m u)
  have p18568 : (¬f 51 → ¬f 115 → ¬(50 ∉ w) → False) := fun a b n => n (absent 50 (by decide) a b)
  have p18583 : (c 25 8 → ¬c 26 8 → False) := fun u h => h (stay 25 8 (by decide) u)
  have p18584 : ((50 ∉ w) → c 25 7 → ¬c 26 8 → False) := fun m u h => h (advance 25 7 (by decide) m u)
  have p18586 : ((50 ∉ w) → c 25 8 → ¬c 26 9 → False) := fun m u h => h (advance 25 8 (by decide) m u)
  have p18589 : (¬f 53 → ¬f 117 → ¬(52 ∉ w) → False) := fun a b n => n (absent 52 (by decide) a b)
  have p18606 : (c 26 9 → ¬c 27 9 → False) := fun u h => h (stay 26 9 (by decide) u)
  have p18607 : ((52 ∉ w) → c 26 8 → ¬c 27 9 → False) := fun m u h => h (advance 26 8 (by decide) m u)
  have p18609 : ((52 ∉ w) → c 26 9 → ¬c 27 10 → False) := fun m u h => h (advance 26 9 (by decide) m u)
  have p18627 : (c 27 9 → ¬c 28 9 → False) := fun u h => h (stay 27 9 (by decide) u)
  have p18629 : (c 27 10 → ¬c 28 10 → False) := fun u h => h (stay 27 10 (by decide) u)
  have p18631 : (¬f 57 → ¬f 121 → ¬(56 ∉ w) → False) := fun a b n => n (absent 56 (by decide) a b)
  have p18650 : (c 28 10 → ¬c 29 10 → False) := fun u h => h (stay 28 10 (by decide) u)
  have p18651 : ((56 ∉ w) → c 28 9 → ¬c 29 10 → False) := fun m u h => h (advance 28 9 (by decide) m u)
  have p18671 : (c 29 10 → ¬c 30 10 → False) := fun u h => h (stay 29 10 (by decide) u)
  have p18692 : (c 30 10 → ¬c 31 10 → False) := fun u h => h (stay 30 10 (by decide) u)
  have p18713 : (c 31 10 → ¬c 32 10 → False) := fun u h => h (stay 31 10 (by decide) u)
  have p18715 : c 32 10 → False := tooMany
  have p54545 : (c 31 10 → False) := fun u0 => p18713 u0 (fun tmp => p18715 tmp)
  have p54546 : (c 30 10 → False) := fun u0 => p18692 u0 (fun tmp => p54545 tmp)
  have p54547 : (c 29 10 → False) := fun u0 => p18671 u0 (fun tmp => p54546 tmp)
  have p54548 : (c 28 10 → False) := fun u0 => p18650 u0 (fun tmp => p54547 tmp)
  have p54549 : (c 27 10 → False) := fun u0 => p18629 u0 (fun tmp => p54548 tmp)
  have p54990 : ((52 ∉ w) → c 26 9 → False) := fun u0 u1 => p18609 u0 u1 (fun tmp => p54549 tmp)
  have p54992 : ((56 ∉ w) → c 28 9 → False) := fun u0 u1 => p18651 u0 u1 (fun tmp => p54547 tmp)
  have p57419 : (¬f 4 → f 20 → f 23 → ¬f 24 → f 27 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p1127 u0 (fun tmp => p1035 tmp u1 u2 u4) u1 u3 u5 u6 u7 u8
  have p61456 : (f 2 → ¬f 18 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p1126 (fun tmp => p203 u0 tmp u2) u1 u2 u3 u4 u5 u6 u7
  have p61457 : (f 2 → f 20 → ¬f 24 → f 26 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p61456 u0 (fun tmp => p989 u0 tmp u1 u3) u1 u2 u4 u5 u6 u7
  have p68501 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → f 96 → f 112 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5618 u0 u1 u2 u3 u4 u5 (fun tmp => p7029 u5 u6 u7 tmp)
  have p68502 : (¬f 32 → ¬f 88 → ¬f 92 → ¬f 94 → f 96 → f 112 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p68501 u0 (fun tmp => p4885 tmp u4 u5) u1 u2 u3 u4 u5 u6
  have p70157 : (¬f 23 → ¬f 71 → ¬f 83 → f 87 → ¬f 88 → f 96 → ¬f 119 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5219 u0 u1 u2 u3 u4 (fun tmp => p5550 u3 tmp u5 u7) u6
  have p72426 : (¬f 56 → f 86 → ¬f 88 → ¬f 104 → ¬f 116 → f 120 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6700 u0 u2 u3 u4 (fun tmp => p6599 u1 tmp u5 u6) u5 u7
  have p80320 : (¬f 69 → ¬f 73 → ¬f 78 → ¬f 93 → f 95 → f 96 → ¬f 109 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p4757 u0 u1 u2 (fun tmp => p5552 tmp u4 u5 u7) u3 u6
  have p80321 : (¬f 69 → ¬f 73 → ¬f 78 → f 95 → f 96 → ¬f 109 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p80320 u0 u1 u2 (fun tmp => p5543 tmp u3 u4 u6) u3 u4 u5 u6
  have p97579 : (¬f 101 → ¬f 105 → f 109 → ¬f 110 → ¬f 111 → ¬f 125 → False) := fun u0 u1 u2 u3 u4 u5 => p6220 (fun tmp => p737 tmp u2) u0 u1 u2 u3 u4 u5
  have p99551 : (¬f 69 → ¬f 73 → ¬f 78 → ¬f 79 → ¬f 109 → f 125 → f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p4757 u0 u1 u2 u3 (fun tmp => p6883 tmp u5 u6 u7) u4
  have p100949 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 95 → f 96 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5619 u0 u1 u2 u3 u4 u5 (fun tmp => p7017 u5 u6 u7 tmp)
  have p100950 : (¬f 32 → ¬f 80 → ¬f 92 → ¬f 95 → f 96 → f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p100949 u0 u1 (fun tmp => p5259 tmp u4 u5) u2 u3 u4 u5 u6
  have p102254 : (¬f 69 → ¬f 73 → ¬f 79 → ¬f 93 → f 94 → f 96 → ¬f 109 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p4757 u0 u1 (fun tmp => p5519 tmp u4 u5 u7) u2 u3 u6
  have p102255 : (¬f 69 → ¬f 73 → ¬f 79 → f 94 → f 96 → ¬f 109 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p102254 u0 u1 u2 (fun tmp => p5500 tmp u3 u4 u6) u3 u4 u5 u6
  have p112257 : (f 20 → f 52 → ¬f 60 → ¬f 100 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p17331 (fun tmp => p3208 u0 tmp u1 u4) u2 u3 u5
  have p112258 : (f 20 → f 52 → ¬f 100 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p112257 u0 u1 (fun tmp => p3207 u0 u1 tmp u3) u2 u3 u4
  have p112259 : (¬f 20 → f 36 → f 52 → ¬f 84 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p17232 u0 (fun tmp => p3206 u1 u2 tmp u4) u3 u5
  have p112260 : (¬f 20 → f 52 → ¬f 84 → ¬f 100 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p17225 u0 (fun tmp => p112259 u0 tmp u1 u2 u4 u5) u2 u3
  have p112261 : (f 52 → ¬f 84 → ¬f 100 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p112260 (fun tmp => p112258 tmp u0 u2 u3 u4) u0 u1 u2 u3 u4
  have p112420 : (¬f 56 → ¬f 88 → f 96 → ¬f 104 → f 112 → ¬f 116 → ¬f 119 → f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6701 u0 u1 u3 u5 u6 u7 (fun tmp => p7038 u2 u4 u7 tmp)
  have p112808 : ((56 ∉ w) → c 27 9 → False) := fun u0 u1 => p18627 u1 (fun tmp => p54992 u0 tmp)
  have p112809 : ((52 ∉ w) → (56 ∉ w) → c 26 8 → False) := fun u0 u1 u2 => p18607 u0 u2 (fun tmp => p112808 u1 tmp)
  have p112810 : ((50 ∉ w) → (52 ∉ w) → (56 ∉ w) → c 25 7 → False) := fun u0 u1 u2 u3 => p18584 u0 u3 (fun tmp => p112809 u1 u2 tmp)
  have p112811 : (¬f 57 → ¬f 121 → (50 ∉ w) → (52 ∉ w) → c 25 7 → False) := fun u0 u1 u2 u3 u4 => p18631 u0 u1 (fun tmp => p112810 u2 u3 tmp u4)
  have p112812 : (¬f 53 → ¬f 57 → ¬f 117 → ¬f 121 → (50 ∉ w) → c 25 7 → False) := fun u0 u1 u2 u3 u4 u5 => p18589 u0 u2 (fun tmp => p112811 u1 u3 u4 tmp u5)
  have p112813 : (¬f 51 → ¬f 53 → ¬f 57 → ¬f 115 → ¬f 117 → ¬f 121 → c 25 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p18568 u0 u3 (fun tmp => p112812 u1 u2 u4 u5 tmp u6)
  have p112814 : (f 50 → ¬f 51 → ¬f 53 → ¬f 115 → ¬f 117 → ¬f 121 → c 25 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p112813 u1 u2 (fun tmp => p2964 u0 tmp) u3 u4 u5 u6
  have p112815 : (f 50 → ¬f 51 → ¬f 115 → ¬f 117 → ¬f 121 → c 25 7 → False) := fun u0 u1 u2 u3 u4 u5 => p112814 u0 u1 (fun tmp => p2961 u0 tmp) u2 u3 u4 u5
  have p112816 : (f 50 → ¬f 115 → ¬f 117 → ¬f 121 → c 25 7 → False) := fun u0 u1 u2 u3 u4 => p112815 u0 (fun tmp => p2957 u0 tmp) u1 u2 u3 u4
  have p113195 : (¬f 43 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → f 112 → ¬f 123 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6132 u0 u1 u2 u3 u4 (fun tmp => p6274 u3 tmp u5 u7) u6
  have p113196 : (¬f 43 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → f 112 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p113195 u0 u1 u2 u3 u4 u5 (fun tmp => p6801 u3 tmp u6 u7) u7
  have p113197 : (¬f 43 → f 97 → ¬f 105 → f 107 → ¬f 108 → f 112 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p113196 u0 (fun tmp => p5647 u1 tmp) u2 u3 u4 u5 u6 u7
  have p113198 : (¬f 43 → f 97 → f 107 → ¬f 108 → f 112 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p113197 u0 u1 (fun tmp => p5656 u1 tmp) u2 u3 u4 u5 u6
  have p116514 : (¬f 4 → f 20 → f 23 → f 27 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p57419 u0 u1 u2 (fun tmp => p1333 u1 u2 tmp) u3 u4 u5 u6 u7
  have p117767 : (¬f 39 → ¬f 71 → f 97 → ¬f 99 → ¬f 101 → ¬f 104 → ¬f 111 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p17310 u0 u2 (fun tmp => p5950 u0 u1 u3 u4 tmp u5 u6)
  have p119736 : (f 52 → ¬f 100 → f 116 → f 120 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p112261 u0 (fun tmp => p6521 u0 tmp u2 u3) u1 u2 u4
  have p119737 : (f 52 → f 116 → f 120 → ¬f 124 → False) := fun u0 u1 u2 u3 => p119736 u0 (fun tmp => p6520 u0 tmp u1 u2) u1 u2 u3
  have p119899 : (f 52 → ¬f 56 → f 97 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p17318 u1 u2 (fun tmp => p119737 u0 u3 tmp u4)
  have p119900 : (f 52 → f 60 → f 97 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p119899 u0 (fun tmp => p3201 u0 tmp u1 u3) u2 u3 u4
  have p119901 : (f 52 → f 97 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 => p17320 (fun tmp => p119900 u0 tmp u1 u2 u3) u1 u3
  have p120607 : (¬f 39 → ¬f 99 → ¬f 101 → f 103 → ¬f 111 → ¬f 119 → f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5951 u0 u1 u2 u3 (fun tmp => p5968 u3 tmp u6) u4 u5
  have p123325 : (¬f 73 → ¬f 79 → f 94 → f 96 → f 97 → ¬f 109 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p102255 (fun tmp => p17076 tmp u4) u0 u1 u2 u3 u5 u6
  have p123326 : (¬f 79 → f 94 → f 96 → f 97 → ¬f 109 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p123325 (fun tmp => p17141 tmp u3) u0 u1 u2 u3 u4 u5
  have p125334 : (¬f 39 → ¬f 71 → f 97 → ¬f 101 → ¬f 104 → ¬f 111 → False) := fun u0 u1 u2 u3 u4 u5 => p117767 u0 u1 u2 (fun tmp => p5647 u2 tmp) u3 u4 u5
  have p125335 : (¬f 39 → ¬f 71 → f 97 → ¬f 104 → ¬f 111 → False) := fun u0 u1 u2 u3 u4 => p125334 u0 u1 u2 (fun tmp => p5653 u2 tmp) u3 u4
  have p131544 : (¬f 4 → ¬f 18 → f 20 → f 22 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p1126 u0 u1 u2 (fun tmp => p1343 u2 u3 tmp) u4 u5 u6 u7
  have p132068 : (¬f 32 → ¬f 79 → ¬f 80 → ¬f 88 → ¬f 95 → f 96 → f 97 → ¬f 109 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5620 u0 u2 u3 (fun tmp => p123326 u1 tmp u5 u6 u7 u8) u4 u5 u9
  have p132069 : (¬f 32 → ¬f 69 → ¬f 73 → ¬f 78 → ¬f 79 → ¬f 80 → ¬f 88 → f 96 → f 97 → ¬f 109 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p132068 u0 u4 u5 u6 (fun tmp => p80321 u1 u2 u3 tmp u7 u9 u11) u7 u8 u9 u10 u12
  have p132070 : (¬f 32 → ¬f 69 → ¬f 73 → ¬f 78 → ¬f 80 → ¬f 88 → f 96 → f 97 → ¬f 109 → f 111 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p132069 u0 u1 u2 u3 (fun tmp => p6280 tmp u9 u10 u12) u4 u5 u6 u7 u8 u11 u12 u13
  have p132071 : (¬f 32 → ¬f 69 → ¬f 73 → ¬f 78 → ¬f 80 → ¬f 88 → f 96 → f 97 → f 111 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p132070 u0 u1 u2 u3 u4 u5 u6 u7 (fun tmp => p6270 tmp u8 u9 u11) u8 u9 u10 u11 u12
  have p132196 : (¬f 43 → f 97 → ¬f 108 → f 112 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p17314 u0 u1 (fun tmp => p113198 u0 u1 tmp u2 u3 u4 u5)
  have p134839 : (f 20 → f 27 → ¬f 67 → ¬f 81 → f 83 → ¬f 84 → ¬f 91 → ¬f 115 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5034 (fun tmp => p1041 tmp u0 u1 u4) u2 u3 u4 u5 u6 u7
  have p134983 : (¬f 38 → f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 110 → ¬f 118 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5906 u0 u2 u3 u4 (fun tmp => p4502 u1 tmp) u5 u6
  have p134984 : (¬f 38 → ¬f 98 → ¬f 101 → f 102 → ¬f 110 → ¬f 118 → False) := fun u0 u1 u2 u3 u4 u5 => p5902 u0 (fun tmp => p134983 u0 tmp u1 u2 u3 u4 u5) u1 u2 u3 u4 u5
  have p135013 : (¬f 38 → f 97 → ¬f 98 → ¬f 101 → ¬f 110 → ¬f 118 → False) := fun u0 u1 u2 u3 u4 u5 => p17308 u0 u1 (fun tmp => p134984 u0 u2 u3 tmp u4 u5)
  have p138892 : (¬f 38 → f 97 → ¬f 101 → ¬f 110 → ¬f 118 → False) := fun u0 u1 u2 u3 u4 => p135013 u0 u1 (fun tmp => p5637 u1 tmp) u2 u3 u4
  have p138893 : (¬f 38 → f 97 → ¬f 110 → ¬f 118 → False) := fun u0 u1 u2 u3 => p138892 u0 u1 (fun tmp => p5653 u1 tmp) u2 u3
  have p145207 : (¬f 32 → ¬f 73 → ¬f 78 → ¬f 80 → ¬f 88 → f 96 → f 97 → f 111 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p132071 u0 (fun tmp => p17076 tmp u6) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have p145208 : (¬f 32 → ¬f 78 → ¬f 80 → ¬f 88 → f 96 → f 97 → f 111 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p145207 u0 (fun tmp => p17141 tmp u5) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have p145209 : (¬f 32 → ¬f 78 → ¬f 80 → ¬f 88 → f 97 → f 111 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p17294 u0 (fun tmp => p145208 u0 u1 u2 u3 tmp u4 u5 u6 u7 u8 u9) u4
  have p145239 : (¬f 4 → f 20 → f 22 → f 26 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p131544 u0 (fun tmp => p985 tmp u1 u2 u3) u1 u2 u4 u5 u6 u7
  have p145698 : (f 20 → f 27 → ¬f 67 → f 83 → ¬f 84 → ¬f 91 → f 97 → ¬f 115 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p134839 u0 u1 u2 (fun tmp => p17197 tmp u6) u3 u4 u5 u7
  have p145699 : (f 20 → f 27 → ¬f 67 → f 83 → ¬f 84 → ¬f 91 → f 97 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p145698 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p6376 u6 tmp)
  have p145700 : (f 20 → f 27 → f 83 → ¬f 84 → ¬f 91 → f 97 → False) := fun u0 u1 u2 u3 u4 u5 => p145699 u0 u1 (fun tmp => p4145 tmp u5) u2 u3 u4 u5
  have p145701 : (f 27 → f 83 → ¬f 84 → ¬f 91 → f 97 → False) := fun u0 u1 u2 u3 u4 => p17224 (fun tmp => p145700 tmp u0 u1 u2 u3 u4) u2 u4
  have p188070 : (¬f 36 → f 52 → f 97 → f 116 → f 124 → False) := fun u0 u1 u2 u3 u4 => p17306 u0 u2 (fun tmp => p6523 u1 tmp u3 u4)
  have p188071 : (f 52 → f 56 → f 97 → f 116 → f 124 → False) := fun u0 u1 u2 u3 u4 => p188070 (fun tmp => p3203 tmp u0 u1 u3) u0 u2 u3 u4
  have p190283 : (¬f 2 → ¬f 66 → ¬c 1 1 → False) := fun u0 u1 u2 => p18043 u0 u1 (fun tmp => p18045 tmp u2)
  have p190288 : ((4 ∉ w) → c 2 2 → ¬c 4 3 → False) := fun u0 u1 u2 => p18091 u0 u1 (fun tmp => p18111 tmp u2)
  have p190291 : (¬f 3 → ¬f 67 → c 1 1 → ¬c 2 2 → False) := fun u0 u1 u2 u3 => p18064 u0 u1 (fun tmp => p18068 tmp u2 u3)
  have p190321 : (¬f 2 → ¬f 3 → ¬f 66 → ¬f 67 → ¬c 2 2 → False) := fun u0 u1 u2 u3 u4 => p190283 u0 u2 (fun tmp => p190291 u1 u3 tmp u4)
  have p190323 : (¬f 2 → ¬f 3 → ¬f 66 → ¬f 67 → (4 ∉ w) → ¬c 4 3 → False) := fun u0 u1 u2 u3 u4 u5 => p190321 u0 u1 u2 u3 (fun tmp => p190288 u4 tmp u5)
  have p190329 : (¬f 2 → ¬f 3 → ¬f 66 → ¬f 67 → (4 ∉ w) → (8 ∉ w) → ¬c 5 4 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p190323 u0 u1 u2 u3 u4 (fun tmp => p18135 u5 tmp u6)
  have p190330 : (¬f 2 → ¬f 3 → ¬f 66 → ¬f 67 → (4 ∉ w) → (8 ∉ w) → ¬c 6 4 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p190329 u0 u1 u2 u3 u4 u5 (fun tmp => p18155 tmp u6)
  have p190333 : ((49 ∉ w) → c 24 7 → ¬c 26 8 → False) := fun u0 u1 u2 => p18563 u0 u1 (fun tmp => p18583 tmp u2)
  have p190334 : ((49 ∉ w) → (50 ∉ w) → c 24 7 → ¬c 26 9 → False) := fun u0 u1 u2 u3 => p18563 u0 u2 (fun tmp => p18586 u1 tmp u3)
  have p190335 : ((49 ∉ w) → (50 ∉ w) → c 24 7 → ¬c 27 9 → False) := fun u0 u1 u2 u3 => p190334 u0 u1 u2 (fun tmp => p18606 tmp u3)
  have p190336 : ((49 ∉ w) → (50 ∉ w) → (52 ∉ w) → c 24 7 → False) := fun u0 u1 u2 u3 => p190334 u0 u1 u3 (fun tmp => p54990 u2 tmp)
  have p190524 : ((14 ∉ w) → c 6 4 → ¬c 8 5 → False) := fun u0 u1 u2 => p18176 u1 (fun tmp => p18200 u0 tmp u2)
  have p190526 : ((13 ∉ w) → c 6 4 → ¬c 8 5 → False) := fun u0 u1 u2 => p18179 u0 u1 (fun tmp => p18199 tmp u2)
  have p190527 : ((13 ∉ w) → (14 ∉ w) → c 6 4 → ¬c 8 6 → False) := fun u0 u1 u2 u3 => p18179 u0 u2 (fun tmp => p18202 u1 tmp u3)
  have p190535 : ((16 ∉ w) → c 8 5 → ¬c 10 6 → False) := fun u0 u1 u2 => p18223 u0 u1 (fun tmp => p18243 tmp u2)
  have p190537 : ((16 ∉ w) → c 8 6 → ¬c 10 7 → False) := fun u0 u1 u2 => p18225 u0 u1 (fun tmp => p18245 tmp u2)
  have p190543 : (c 10 6 → ¬c 12 6 → False) := fun u0 u1 => p18264 u0 (fun tmp => p18285 tmp u1)
  have p190546 : (c 10 7 → ¬c 12 7 → False) := fun u0 u1 => p18266 u0 (fun tmp => p18287 tmp u1)
  have p190556 : (c 12 7 → ¬c 14 7 → False) := fun u0 u1 => p18308 u0 (fun tmp => p18329 tmp u1)
  have p190567 : ((28 ∉ w) → c 13 6 → ¬c 15 7 → False) := fun u0 u1 u2 => p18327 u1 (fun tmp => p18351 u0 tmp u2)
  have p190615 : ((49 ∉ w) → (52 ∉ w) → c 24 7 → ¬c 27 9 → False) := fun u0 u1 u2 u3 => p190333 u0 u2 (fun tmp => p18607 u1 tmp u3)
  have p190659 : (¬f 29 → ¬f 93 → c 13 6 → ¬c 15 7 → False) := fun u0 u1 u2 u3 => p18337 u0 u1 (fun tmp => p190567 tmp u2 u3)
  have p190678 : (¬f 14 → ¬f 78 → c 6 4 → ¬c 8 5 → False) := fun u0 u1 u2 u3 => p18169 u0 u1 (fun tmp => p190526 tmp u2 u3)
  have p190679 : (¬f 14 → ¬f 78 → (14 ∉ w) → c 6 4 → ¬c 8 6 → False) := fun u0 u1 u2 u3 u4 => p18169 u0 u1 (fun tmp => p190527 tmp u2 u3 u4)
  have p190681 : (¬f 15 → ¬f 79 → c 6 4 → ¬c 8 5 → False) := fun u0 u1 u2 u3 => p18190 u0 u1 (fun tmp => p190524 tmp u2 u3)
  have p190683 : (¬f 14 → ¬f 15 → ¬f 78 → ¬f 79 → c 6 4 → ¬c 8 6 → False) := fun u0 u1 u2 u3 u4 u5 => p18190 u1 u3 (fun tmp => p190679 u0 u2 tmp u4 u5)
  have p190687 : (¬f 17 → ¬f 81 → c 8 5 → ¬c 10 6 → False) := fun u0 u1 u2 u3 => p18211 u0 u1 (fun tmp => p190535 tmp u2 u3)
  have p190688 : (¬f 17 → ¬f 81 → c 8 6 → ¬c 10 7 → False) := fun u0 u1 u2 u3 => p18211 u0 u1 (fun tmp => p190537 tmp u2 u3)
  have p190708 : (¬f 50 → ¬f 114 → (50 ∉ w) → c 24 7 → ¬c 27 9 → False) := fun u0 u1 u2 u3 u4 => p18547 u0 u1 (fun tmp => p190335 tmp u2 u3 u4)
  have p190709 : (¬f 50 → ¬f 114 → (50 ∉ w) → (52 ∉ w) → c 24 7 → False) := fun u0 u1 u2 u3 u4 => p18547 u0 u1 (fun tmp => p190336 tmp u2 u3 u4)
  have p190710 : (¬f 50 → ¬f 114 → (52 ∉ w) → c 24 7 → ¬c 27 9 → False) := fun u0 u1 u2 u3 u4 => p18547 u0 u1 (fun tmp => p190615 tmp u2 u3 u4)
  have p190714 : (¬f 50 → ¬f 51 → ¬f 114 → ¬f 115 → c 24 7 → ¬c 27 9 → False) := fun u0 u1 u2 u3 u4 u5 => p18568 u1 u3 (fun tmp => p190708 u0 u2 tmp u4 u5)
  have p190715 : (¬f 50 → ¬f 51 → ¬f 114 → ¬f 115 → (52 ∉ w) → c 24 7 → False) := fun u0 u1 u2 u3 u4 u5 => p18568 u1 u3 (fun tmp => p190709 u0 u2 tmp u4 u5)
  have p190718 : (¬f 50 → ¬f 53 → ¬f 114 → ¬f 117 → c 24 7 → ¬c 27 9 → False) := fun u0 u1 u2 u3 u4 u5 => p18589 u1 u3 (fun tmp => p190710 u0 u2 tmp u4 u5)
  have p190721 : (¬f 50 → ¬f 51 → ¬f 53 → ¬f 114 → ¬f 115 → ¬f 117 → c 24 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p18589 u2 u5 (fun tmp => p190715 u0 u1 u3 u4 tmp u6)
  have p190726 : (¬f 57 → ¬f 121 → c 27 9 → False) := fun u0 u1 u2 => p18631 u0 u1 (fun tmp => p112808 tmp u2)
  have p190734 : (¬f 2 → ¬f 3 → ¬f 5 → ¬f 66 → ¬f 67 → ¬f 69 → (8 ∉ w) → ¬c 6 4 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p18085 u2 u5 (fun tmp => p190330 u0 u1 u3 u4 tmp u6 u7)
  have p190740 : (¬f 2 → ¬f 3 → ¬f 5 → ¬f 9 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬c 6 4 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p18127 u3 u7 (fun tmp => p190734 u0 u1 u2 u4 u5 u6 tmp u8)
  have p191208 : (f 52 → f 116 → f 120 → False) := fun u0 u1 u2 => p119737 u0 u1 u2 (fun tmp => p6518 u0 u1 u2 tmp)
  have p191222 : (f 83 → ¬f 84 → ¬f 91 → f 97 → False) := fun u0 u1 u2 u3 => p17282 (fun tmp => p145701 tmp u0 u1 u2 u3) u2 u3
  have p191223 : (f 52 → f 56 → f 97 → f 116 → False) := fun u0 u1 u2 u3 => p119901 u0 u2 u3 (fun tmp => p188071 u0 u1 u2 u3 tmp)
  have p191332 : (¬f 4 → ¬f 11 → f 12 → ¬f 16 → f 27 → f 32 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p669 u0 u1 u2 u3 (fun tmp => p1574 u2 u4 tmp u5) u6 u7 u8
  have p191333 : (¬f 4 → f 12 → ¬f 16 → f 27 → f 32 → f 43 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p191332 u0 (fun tmp => p588 tmp u1 u3 u5) u1 u2 u3 u4 u6 u7 u8
  have p191334 : (¬f 4 → f 12 → f 27 → f 32 → f 43 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p191333 u0 u1 (fun tmp => p878 u1 tmp u3) u2 u3 u4 u5 u6 u7
  have p191425 : (¬f 38 → f 97 → f 102 → f 112 → ¬f 118 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p138893 u0 u1 (fun tmp => p6244 u2 tmp u3 u5) u4
  have p191426 : (¬f 38 → f 97 → f 112 → ¬f 118 → f 126 → False) := fun u0 u1 u2 u3 u4 => p17308 u0 u1 (fun tmp => p191425 u0 u1 tmp u2 u3 u4)
  have p191543 : (¬f 69 → ¬f 73 → f 95 → f 96 → ¬f 109 → f 110 → f 112 → f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p80321 u0 u1 (fun tmp => p6247 tmp u5 u6 u7) u2 u3 u4 u8
  have p191544 : (¬f 69 → ¬f 73 → f 95 → f 96 → f 110 → f 112 → f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p191543 u0 u1 u2 u3 (fun tmp => p6227 tmp u4 u5 u6) u4 u5 u6 u7
  have p191545 : (¬f 73 → f 95 → f 96 → f 97 → f 110 → f 112 → f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p191544 (fun tmp => p17076 tmp u3) u0 u1 u2 u4 u5 u6 u7
  have p191546 : (f 95 → f 96 → f 97 → f 110 → f 112 → f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p191545 (fun tmp => p17141 tmp u2) u0 u1 u2 u3 u4 u5 u6
  have p195264 : (¬f 43 → f 97 → f 107 → f 112 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p132196 u0 u1 (fun tmp => p6143 u2 tmp u3 u4) u3 u4 u5
  have p195265 : (¬f 43 → f 97 → f 112 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 => p17314 u0 u1 (fun tmp => p195264 u0 u1 tmp u2 u3 u4)
  have p210765 : (f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p671 u1 u2 u3 (fun tmp => p435 u0 tmp) u4 u5 u6 u7
  have p210766 : (¬f 10 → ¬f 11 → f 12 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p670 (fun tmp => p210765 tmp u0 u1 u2 u3 u4 u5 u6) u0 u1 u2 u3 u4 u5 u6
  have p216340 : (f 3 → ¬f 4 → f 20 → ¬f 24 → f 27 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p1127 u1 (fun tmp => p1039 u0 tmp u2 u4) u2 u3 u5 u6 u7 u8
  have p216341 : (f 3 → f 20 → ¬f 24 → f 27 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p216340 u0 (fun tmp => p193 u0 tmp u1) u1 u2 u3 u4 u5 u6 u7
  have p228936 : (¬f 10 → f 12 → f 27 → ¬f 28 → f 43 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p210766 u0 (fun tmp => p588 tmp u1 u2 u4) u1 u3 u5 u6 u7
  have p228937 : (¬f 10 → f 12 → f 26 → f 27 → f 43 → ¬f 44 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p228936 u0 u1 u3 (fun tmp => p1570 u1 u2 u3 tmp) u4 u5 u6 u7
  have p228973 : (¬f 10 → f 12 → f 26 → f 27 → f 42 → f 43 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p228937 u0 u1 u2 u3 u5 (fun tmp => p2619 u1 u4 u5 tmp) u6 u7
  have p228974 : (f 12 → f 26 → f 27 → f 42 → f 43 → ¬f 76 → ¬f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p228973 (fun tmp => p542 tmp u0 u1 u3) u0 u1 u2 u3 u4 u5 u6
  have p272418 : (¬f 4 → f 12 → f 20 → f 22 → f 26 → ¬f 52 → ¬f 84 → ¬f 148 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p145239 u0 u2 u3 u4 (fun tmp => p1587 u1 u2 u4 tmp) u5 u6 u7
  have p272419 : (f 12 → f 20 → f 22 → f 26 → ¬f 52 → ¬f 84 → ¬f 148 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p272418 (fun tmp => p212 tmp u0 u1) u0 u1 u2 u3 u4 u5 u6
  have p275330 : (¬f 4 → f 12 → f 20 → f 23 → f 27 → ¬f 52 → ¬f 84 → ¬f 148 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p116514 u0 u2 u3 u4 (fun tmp => p1577 u1 u2 u4 tmp) u5 u6 u7
  have p282129 : (f 12 → f 20 → f 23 → f 27 → ¬f 52 → ¬f 84 → ¬f 148 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p275330 (fun tmp => p212 tmp u0 u1) u0 u1 u2 u3 u4 u5 u6
  have p290387 : (f 3 → f 12 → f 20 → ¬f 24 → f 27 → ¬f 52 → ¬f 84 → ¬f 148 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p216341 u0 u2 u3 u4 (fun tmp => p1577 u1 u2 u4 tmp) u5 u6 u7
  have p302190 : (f 2 → f 12 → f 20 → ¬f 24 → f 26 → ¬f 52 → ¬f 84 → ¬f 148 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p61457 u0 u2 u3 u4 (fun tmp => p1587 u1 u2 u4 tmp) u5 u6 u7
  have p304323 : (c 10 6 → ¬c 13 6 → False) := fun u0 u1 => p190543 u0 (fun tmp => p18306 tmp u1)
  have p304324 : (¬f 17 → ¬f 81 → c 8 5 → ¬c 13 6 → False) := fun u0 u1 u2 u3 => p190687 u0 u1 u2 (fun tmp => p304323 tmp u3)
  have p304325 : (¬f 17 → ¬f 29 → ¬f 81 → ¬f 93 → c 8 5 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 => p304324 u0 u2 u4 (fun tmp => p190659 u1 u3 tmp u5)
  have p304326 : (¬f 15 → ¬f 17 → ¬f 29 → ¬f 79 → ¬f 81 → ¬f 93 → c 6 4 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p190681 u0 u3 u6 (fun tmp => p304325 u1 u2 u4 u5 tmp u7)
  have p304353 : (f 15 → ¬f 17 → ¬f 81 → ¬f 93 → c 8 5 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 => p304325 u1 (fun tmp => p709 u0 tmp) u2 u3 u4 u5
  have p304354 : (¬f 14 → f 15 → ¬f 17 → ¬f 78 → ¬f 81 → ¬f 93 → c 6 4 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p190678 u0 u3 u6 (fun tmp => p304353 u1 u2 u4 u5 tmp u7)
  have p304355 : (¬f 14 → ¬f 17 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 93 → c 6 4 → ¬c 8 6 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p190683 u0 (fun tmp => p304354 u0 tmp u1 u2 u4 u5 u6 u8) u2 u3 u6 u7
  have p304356 : (¬f 14 → ¬f 17 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 93 → c 6 4 → ¬c 10 7 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p304355 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p190688 u1 u4 tmp u7) u8
  have p304357 : (¬f 14 → ¬f 17 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 93 → c 6 4 → ¬c 12 7 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p304356 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p190546 tmp u7) u8
  have p304358 : (¬f 14 → ¬f 17 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 93 → c 6 4 → ¬c 14 7 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p304357 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p190556 tmp u7) u8
  have p304359 : (¬f 14 → ¬f 17 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 93 → c 6 4 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p304358 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p18350 tmp u7) u7
  have p304362 : (f 14 → ¬f 17 → ¬f 29 → ¬f 79 → ¬f 81 → ¬f 93 → c 6 4 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p304326 (fun tmp => p690 u0 tmp) u1 u2 u3 u4 u5 u6 u7
  have p304363 : (f 14 → ¬f 17 → ¬f 79 → ¬f 81 → ¬f 93 → c 6 4 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p304362 u0 u1 (fun tmp => p699 u0 tmp) u2 u3 u4 u5 u6
  have p304364 : (¬f 17 → ¬f 78 → ¬f 79 → ¬f 81 → ¬f 93 → c 6 4 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p304359 (fun tmp => p304363 tmp u0 u2 u3 u4 u5 u6) u0 u1 u2 u3 u4 u5 u6
  have p322071 : (¬f 32 → ¬f 80 → f 87 → ¬f 88 → ¬f 94 → f 96 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5620 u0 u1 u3 u4 (fun tmp => p5550 u2 tmp u5 u6) u5 u7
  have p322072 : (¬f 32 → ¬f 80 → f 87 → ¬f 94 → f 96 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p322071 u0 u1 u2 (fun tmp => p5237 u2 tmp u4) u3 u4 u5 u6
  have p344306 : (¬f 32 → ¬f 88 → ¬f 92 → ¬f 94 → f 96 → f 112 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5618 u0 (fun tmp => p4885 tmp u4 u5) u1 u2 u3 u4 u6
  have p354233 : (¬f 69 → ¬f 73 → ¬f 78 → ¬f 79 → f 125 → f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p99551 u0 u1 u2 u3 (fun tmp => p6882 tmp u4 u5 u6) u4 u5 u6
  have p387825 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → f 56 → f 87 → f 119 → ¬f 120 → f 127 → ¬f 184 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p3499 u0 u1 u2 u3 (fun tmp => p6655 tmp u5 u6 u8) u4 u7 u9
  have p411438 : (f 51 → ¬f 121 → c 27 9 → False) := fun u0 u1 u2 => p190726 (fun tmp => p2974 u0 tmp) u1 u2
  have p411439 : (¬f 50 → f 51 → ¬f 53 → ¬f 114 → ¬f 117 → ¬f 121 → c 24 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p190718 u0 u2 u3 u4 u6 (fun tmp => p411438 u1 u5 tmp)
  have p452304 : (¬f 11 → ¬f 35 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2583 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p2600 u7 tmp)
  have p480931 : (¬f 4 → ¬f 11 → f 12 → f 27 → f 32 → ¬f 35 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 76 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p191334 u0 u2 u3 u4 u6 u7 u10 (fun tmp => p452304 u1 u5 u6 u7 u8 u9 u11 tmp)
  have p480932 : (¬f 4 → f 12 → f 27 → f 32 → ¬f 35 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 76 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p480931 u0 (fun tmp => p588 tmp u1 u2 u5) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have p481020 : (¬f 4 → f 12 → f 27 → f 32 → f 36 → f 39 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 76 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p480932 u0 u1 u2 u3 (fun tmp => p2011 tmp u4 u5 u6) u6 u7 u8 u9 u10 u11
  have p481021 : (¬f 4 → f 12 → f 27 → f 32 → f 36 → f 39 → f 43 → ¬f 47 → ¬f 59 → ¬f 76 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p481020 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p2626 u1 u4 u6 tmp) u7 u8 u9 u10
  have p510805 : (¬f 50 → ¬f 53 → ¬f 114 → ¬f 115 → ¬f 117 → ¬f 121 → c 24 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p190721 u0 (fun tmp => p411439 u0 tmp u1 u2 u4 u5 u6) u1 u2 u3 u4 u6
  have p510806 : (¬f 53 → ¬f 114 → ¬f 115 → ¬f 117 → ¬f 121 → c 24 7 → c 25 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p510805 (fun tmp => p112816 tmp u2 u3 u4 u6) u0 u1 u2 u3 u4 u5
  have p510807 : (¬f 53 → ¬f 114 → ¬f 115 → ¬f 117 → ¬f 121 → c 24 7 → False) := fun u0 u1 u2 u3 u4 u5 => p18560 u5 (fun tmp => p510806 u0 u1 u2 u3 u4 u5 tmp)
  have p510808 : (¬f 53 → f 97 → ¬f 114 → ¬f 115 → ¬f 117 → c 24 7 → False) := fun u0 u1 u2 u3 u4 u5 => p510807 u0 u2 u3 u4 (fun tmp => p6385 u1 tmp) u5
  have p510809 : (¬f 53 → f 97 → ¬f 114 → ¬f 117 → c 24 7 → False) := fun u0 u1 u2 u3 u4 => p510808 u0 u1 u2 (fun tmp => p6376 u1 tmp) u3 u4
  have p510810 : (¬f 53 → f 97 → ¬f 117 → c 24 7 → False) := fun u0 u1 u2 u3 => p510809 u0 u1 (fun tmp => p6366 u1 tmp) u2 u3
  have p510811 : (¬f 53 → f 97 → c 24 7 → False) := fun u0 u1 u2 => p510810 u0 u1 (fun tmp => p6382 u1 tmp) u2
  have p511577 : (¬f 32 → ¬f 78 → ¬f 80 → ¬f 88 → f 97 → ¬f 101 → ¬f 105 → f 109 → ¬f 110 → f 112 → ¬f 125 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p97579 u5 u6 u7 u8 (fun tmp => p145209 u0 u1 u2 u3 u4 tmp u9 u11 u12 u13) u10
  have p511578 : (¬f 32 → ¬f 69 → ¬f 73 → ¬f 78 → ¬f 79 → ¬f 80 → ¬f 88 → f 97 → ¬f 101 → ¬f 105 → f 109 → ¬f 110 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p511577 u0 u3 u5 u6 u7 u8 u9 u10 u11 u12 (fun tmp => p354233 u1 u2 u3 u4 tmp u13 u14) u13 u14 u15
  have p511579 : (¬f 32 → ¬f 69 → ¬f 73 → ¬f 79 → ¬f 80 → ¬f 88 → f 94 → f 96 → f 97 → ¬f 101 → ¬f 105 → f 109 → ¬f 110 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p511578 u0 u1 u2 (fun tmp => p5519 tmp u6 u7 u14) u3 u4 u5 u8 u9 u10 u11 u12 u13 u14 u15 u16
  have p511580 : (¬f 32 → ¬f 69 → ¬f 73 → ¬f 79 → ¬f 80 → ¬f 88 → f 94 → f 96 → f 97 → ¬f 101 → ¬f 105 → ¬f 110 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p102255 u1 u2 u3 u6 u7 (fun tmp => p511579 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 tmp u11 u12 u13 u14 u15) u13
  have p514875 : (f 52 → f 97 → f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 => p17318 (fun tmp => p191223 u0 tmp u1 u2) u1 u3
  have p514876 : (f 52 → f 97 → f 116 → False) := fun u0 u1 u2 => p514875 u0 u1 u2 (fun tmp => p191208 u0 u2 tmp)
  have p516115 : (¬f 38 → f 97 → f 102 → f 112 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p191426 u0 u1 u3 (fun tmp => p6598 u2 tmp u4 u5) u5
  have p516612 : (¬f 38 → f 97 → f 112 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 => p17308 u0 u1 (fun tmp => p516115 u0 u1 tmp u2 u3 u4)
  have p522065 : (¬f 39 → f 87 → f 97 → f 103 → ¬f 104 → ¬f 111 → False) := fun u0 u1 u2 u3 u4 u5 => p125335 u0 (fun tmp => p4442 tmp u1 u3) u2 u4 u5
  have p522066 : (¬f 39 → f 87 → f 97 → f 103 → ¬f 111 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 => p522065 u0 u1 u2 u3 (fun tmp => p5966 u3 tmp u5) u4
  have p522067 : (¬f 39 → f 87 → f 97 → ¬f 111 → f 112 → False) := fun u0 u1 u2 u3 u4 => p17310 u0 u2 (fun tmp => p522066 u0 u1 u2 tmp u3 u4)
  have p531659 : (¬f 32 → ¬f 69 → ¬f 73 → ¬f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 101 → ¬f 105 → ¬f 110 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p68502 u0 u5 u6 (fun tmp => p511580 u0 u1 u2 u3 u4 u5 tmp u7 u8 u9 u10 u11 u12 u13 u14 u15) u7 u12 u13
  have p531660 : (¬f 32 → ¬f 69 → ¬f 73 → ¬f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 101 → ¬f 110 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p531659 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun tmp => p5656 u8 tmp) u10 u11 u12 u13 u14
  have p531661 : (¬f 32 → ¬f 69 → ¬f 73 → ¬f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 110 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p531660 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun tmp => p5653 u8 tmp) u9 u10 u11 u12 u13
  have p531662 : (¬f 32 → ¬f 73 → ¬f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 110 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p531661 u0 (fun tmp => p17076 tmp u7) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have p531663 : (¬f 32 → ¬f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 110 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p531662 u0 (fun tmp => p17141 tmp u6) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have p531664 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → f 95 → f 96 → f 97 → ¬f 110 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p531663 u0 (fun tmp => p5552 tmp u4 u5 u10) u1 u2 u3 u5 u6 u7 u8 u9 u10 u11
  have p531665 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → f 95 → f 96 → f 97 → f 112 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p531664 u0 u1 u2 u3 u4 u5 u6 (fun tmp => p191546 u4 u5 u6 tmp u7 u8 u9) u7 u8 u9 u10
  have p550515 : (¬f 50 → ¬f 51 → ¬f 57 → ¬f 114 → ¬f 115 → ¬f 121 → c 24 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p190714 u0 u1 u3 u4 u6 (fun tmp => p190726 u2 u5 tmp)
  have p550516 : (¬f 50 → ¬f 51 → f 53 → ¬f 114 → ¬f 115 → ¬f 121 → c 24 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p550515 u0 u1 (fun tmp => p2980 u2 tmp) u3 u4 u5 u6
  have p550517 : (¬f 50 → f 53 → ¬f 114 → ¬f 115 → ¬f 121 → c 24 7 → False) := fun u0 u1 u2 u3 u4 u5 => p550516 u0 (fun tmp => p2971 tmp u1) u1 u2 u3 u4 u5
  have p568152 : (f 12 → f 26 → f 27 → f 42 → f 43 → ¬f 76 → f 164 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p228974 u0 u1 u2 u3 u4 u5 (fun tmp => p2128 tmp u6)
  have p590904 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → f 120 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p100950 u0 u1 u3 (fun tmp => p531665 u0 u1 u2 u3 tmp u4 u5 u6 u8 u9 u10) u4 u7 u9
  have p590905 : (¬f 32 → ¬f 80 → ¬f 92 → f 96 → f 97 → f 112 → f 120 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p590904 u0 u1 (fun tmp => p5259 tmp u3 u6) u2 u3 u4 u5 u6 u7 u8 u9
  have p590906 : (¬f 32 → ¬f 92 → f 96 → f 97 → f 112 → f 120 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p590905 u0 (fun tmp => p4885 tmp u2 u4) u1 u2 u3 u4 u5 u6 u7 u8
  have p590907 : (¬f 32 → ¬f 92 → f 97 → f 112 → f 120 → f 126 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p17294 u0 (fun tmp => p590906 u0 u1 tmp u2 u3 u4 u5 u6 u7) u2
  have p596229 : (f 53 → ¬f 114 → ¬f 115 → ¬f 117 → ¬f 121 → c 24 7 → c 25 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p550517 (fun tmp => p112816 tmp u2 u3 u4 u6) u0 u1 u2 u4 u5
  have p596230 : (f 97 → ¬f 114 → ¬f 115 → ¬f 117 → ¬f 121 → c 24 7 → c 25 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p510811 (fun tmp => p596229 tmp u1 u2 u3 u4 u5 u6) u0 u5
  have p596231 : (f 97 → ¬f 114 → ¬f 115 → ¬f 117 → ¬f 121 → c 24 7 → False) := fun u0 u1 u2 u3 u4 u5 => p18560 u5 (fun tmp => p596230 u0 u1 u2 u3 u4 u5 tmp)
  have p596232 : (f 97 → ¬f 114 → ¬f 115 → ¬f 117 → c 24 7 → False) := fun u0 u1 u2 u3 u4 => p596231 u0 u1 u2 u3 (fun tmp => p6385 u0 tmp) u4
  have p596233 : (f 97 → ¬f 114 → ¬f 117 → c 24 7 → False) := fun u0 u1 u2 u3 => p596232 u0 u1 (fun tmp => p6376 u0 tmp) u2 u3
  have p596234 : (f 97 → ¬f 117 → c 24 7 → False) := fun u0 u1 u2 => p596233 u0 (fun tmp => p6366 u0 tmp) u1 u2
  have p596235 : (f 97 → c 24 7 → False) := fun u0 u1 => p596234 u0 (fun tmp => p6382 u0 tmp) u1
  have p603212 : (¬f 24 → f 39 → ¬f 52 → ¬f 54 → f 56 → f 87 → f 119 → ¬f 120 → f 127 → ¬f 184 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p387825 u0 (fun tmp => p2355 u1 tmp u4) u2 u3 u4 u5 u6 u7 u8 u9
  have p603213 : (¬f 23 → ¬f 24 → f 39 → ¬f 52 → ¬f 54 → f 56 → ¬f 71 → ¬f 83 → f 87 → ¬f 88 → f 96 → ¬f 120 → f 127 → ¬f 184 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p70157 u0 u6 u7 u8 u9 u10 (fun tmp => p603212 u1 u2 u3 u4 u5 u8 tmp u11 u12 u13) u12
  have p603214 : (¬f 23 → ¬f 24 → ¬f 52 → ¬f 54 → f 56 → ¬f 71 → ¬f 83 → f 87 → ¬f 88 → f 96 → f 97 → ¬f 111 → f 112 → ¬f 120 → f 127 → ¬f 184 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p522067 (fun tmp => p603213 u0 u1 tmp u2 u3 u4 u5 u6 u7 u8 u9 u13 u14 u15) u7 u10 u11 u12
  have p603215 : (¬f 23 → ¬f 24 → ¬f 52 → f 56 → f 62 → f 64 → ¬f 71 → ¬f 83 → f 87 → ¬f 88 → f 96 → f 97 → ¬f 111 → f 112 → ¬f 120 → f 127 → ¬f 184 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p603214 u0 u1 u2 (fun tmp => p3360 tmp u3 u4 u5) u3 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
  have p603216 : (¬f 23 → ¬f 24 → ¬f 52 → f 56 → f 62 → f 64 → f 79 → ¬f 83 → f 87 → ¬f 88 → f 96 → f 97 → ¬f 111 → f 112 → ¬f 120 → f 127 → ¬f 184 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p603215 u0 u1 u2 u3 u4 u5 (fun tmp => p4439 tmp u6 u8) u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
  have p603217 : (¬f 23 → ¬f 24 → ¬f 52 → f 56 → f 62 → f 64 → f 79 → ¬f 83 → f 87 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 184 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p603216 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun tmp => p6280 u6 tmp u12 u14) u12 u13 u14 u15
  have p603218 : (¬f 23 → ¬f 24 → ¬f 52 → f 56 → f 64 → f 79 → ¬f 83 → f 87 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 120 → ¬f 126 → f 127 → ¬f 184 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p17322 (fun tmp => p603217 u0 u1 u2 u3 tmp u4 u5 u6 u7 u8 u9 u10 u11 u12 u14 u15) u10 u13
  have p603219 : (¬f 17 → ¬f 23 → ¬f 24 → ¬f 52 → f 56 → f 64 → ¬f 78 → ¬f 81 → ¬f 83 → f 87 → ¬f 88 → ¬f 93 → f 96 → f 97 → f 112 → ¬f 120 → ¬f 126 → f 127 → ¬f 184 → c 6 4 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p304364 u0 u6 (fun tmp => p603218 u1 u2 u3 u4 u5 tmp u8 u9 u10 u12 u13 u14 u15 u16 u17 u18) u7 u11 u19 u20
  have p603220 : (¬f 17 → ¬f 23 → ¬f 24 → ¬f 52 → f 56 → f 64 → ¬f 78 → ¬f 81 → ¬f 83 → f 86 → f 87 → ¬f 88 → f 94 → f 96 → f 97 → f 112 → ¬f 120 → ¬f 126 → f 127 → ¬f 184 → c 6 4 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 => p603219 u0 u1 u2 u3 u4 u5 u6 u7 u8 u10 u11 (fun tmp => p5498 u9 tmp u12 u13) u13 u14 u15 u16 u17 u18 u19 u20 u21
  have p603221 : (¬f 17 → ¬f 23 → ¬f 24 → ¬f 52 → f 56 → f 64 → ¬f 78 → ¬f 81 → ¬f 83 → f 86 → f 87 → ¬f 88 → f 94 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 184 → c 6 4 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p603220 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 (fun tmp => p5517 u9 u12 u13 tmp) u17 u18 u19 u20
  have p603222 : (¬f 17 → ¬f 23 → ¬f 24 → ¬f 52 → f 56 → f 64 → ¬f 81 → ¬f 83 → f 86 → f 87 → ¬f 88 → f 94 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 184 → c 6 4 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p603221 u0 u1 u2 u3 u4 u5 (fun tmp => p5516 tmp u8 u11 u12) u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
  have p603223 : (¬f 17 → ¬f 23 → ¬f 24 → ¬f 32 → ¬f 52 → f 56 → f 64 → ¬f 80 → ¬f 81 → ¬f 83 → f 86 → f 87 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 128 → ¬f 184 → c 6 4 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 => p322072 u3 u7 u11 (fun tmp => p603222 u0 u1 u2 u4 u5 u6 u8 u9 u10 u11 u12 tmp u13 u14 u15 u16 u17 u19 u20 u21) u13 u17 u18
  have p603224 : (¬f 2 → ¬f 3 → ¬f 5 → ¬f 9 → ¬f 17 → ¬f 23 → ¬f 24 → ¬f 32 → ¬f 52 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 80 → ¬f 81 → ¬f 83 → f 86 → f 87 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 128 → ¬f 184 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 => p190740 u0 u1 u2 u3 u11 u12 u13 u14 (fun tmp => p603223 u4 u5 u6 u7 u8 u9 u10 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 tmp u28)
  have p603225 : (¬f 2 → ¬f 3 → ¬f 5 → ¬f 9 → ¬f 17 → ¬f 22 → ¬f 23 → ¬f 24 → ¬f 32 → ¬f 52 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 80 → ¬f 81 → ¬f 83 → f 87 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 128 → ¬f 184 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 => p17240 u5 (fun tmp => p603224 u0 u1 u2 u3 u4 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 tmp u19 u20 u21 u22 u23 u24 u25 u26 u27 u28) u22
  have p603226 : (¬f 2 → ¬f 3 → ¬f 5 → ¬f 9 → ¬f 17 → ¬f 22 → ¬f 23 → ¬f 24 → ¬f 32 → ¬f 52 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 80 → ¬f 81 → ¬f 83 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 128 → ¬f 184 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 => p17255 u6 (fun tmp => p603225 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 tmp u19 u20 u21 u22 u23 u24 u25 u26 u27) u21
  have p603227 : (¬f 2 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → ¬f 22 → ¬f 23 → ¬f 24 → f 27 → ¬f 32 → ¬f 52 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 80 → ¬f 81 → ¬f 83 → ¬f 84 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 128 → ¬f 148 → ¬f 184 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 => p603226 u0 (fun tmp => p290387 tmp u3 u5 u8 u9 u11 u21 u29) u1 u2 u4 u6 u7 u8 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u22 u23 u24 u25 u26 u27 u28 u30 u31
  have p603228 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → ¬f 22 → ¬f 23 → ¬f 24 → f 26 → f 27 → ¬f 32 → ¬f 52 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 80 → ¬f 81 → ¬f 83 → ¬f 84 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 128 → ¬f 148 → ¬f 184 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 => p603227 (fun tmp => p302190 tmp u2 u4 u7 u8 u11 u21 u29) u0 u1 u2 u3 u4 u5 u6 u7 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31
  have p603229 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → ¬f 23 → ¬f 24 → f 26 → f 27 → ¬f 32 → ¬f 52 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 80 → ¬f 81 → ¬f 83 → ¬f 84 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 128 → ¬f 148 → ¬f 184 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 => p603228 u0 u1 u2 u3 u4 (fun tmp => p272419 u2 u4 tmp u7 u10 u20 u28) u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30
  have p603230 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → ¬f 24 → f 26 → f 27 → ¬f 32 → ¬f 52 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 80 → ¬f 81 → ¬f 83 → ¬f 84 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 128 → ¬f 148 → ¬f 184 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 => p603229 u0 u1 u2 u3 u4 (fun tmp => p282129 u2 u4 tmp u7 u9 u19 u27) u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29
  have p603231 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → ¬f 24 → f 26 → f 27 → ¬f 32 → ¬f 52 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 80 → ¬f 81 → ¬f 83 → ¬f 84 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 128 → f 140 → ¬f 148 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 => p603230 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u28 (fun tmp => p3509 u27 tmp) u29
  have p603232 : (¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → ¬f 24 → f 26 → f 27 → ¬f 32 → ¬f 52 → f 56 → f 64 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 80 → ¬f 81 → ¬f 83 → ¬f 84 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 120 → f 127 → ¬f 128 → f 140 → ¬c 15 7 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 => p603231 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 (fun tmp => p1144 u27 tmp) u28
  dsimp only
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p596235
  · exact p603232
  · exact p481021
  · exact p72426
  · exact p112420
  · exact p590907
  · exact p120607
  · exact p344306
  · exact p568152
  · exact p195265
  · exact p516612
  · exact p191222
  · exact p514876
