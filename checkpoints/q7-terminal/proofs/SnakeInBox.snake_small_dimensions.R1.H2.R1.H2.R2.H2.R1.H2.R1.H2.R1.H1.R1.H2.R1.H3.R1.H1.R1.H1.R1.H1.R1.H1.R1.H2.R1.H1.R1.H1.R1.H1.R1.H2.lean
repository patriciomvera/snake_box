import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have doubleAt (x : Nat) (lt : x < 64) (a : f (x+1)) (b : f (x+65)) : x ∈ d := by
    simp only [f,if_pos (show x+1 ≤ 128 by omega),if_pos (show x+65 ≤ 128 by omega)] at a b
    obtain ⟨i,xi,si⟩ := a
    obtain ⟨j,xj,sj⟩ := b
    have ei : (z i).2.val = x := by omega
    have ej : (z j).2.val = x := by omega
    have ne : (z i).1 ≠ (z j).1 := by
      intro e
      rw [e] at si
      omega
    apply (h.2.2.2.2.2.2.2.2.1 x).mpr
    rcases (edge i j).mp (.inr ⟨ne, Fin.ext (ei.trans ej.symm)⟩) with r|r
    · exact ⟨i,j,r,ei,ej,ne⟩
    exact ⟨j,i,r,ej,ei,Ne.symm ne⟩
  have triple (x y r : Nat) (ok : x < 64 ∧ y < 64 ∧ r < 64 ∧ [0,12,48,7,x,y,r].Nodup)
      (a : f (x+1)) (b : f (y+1)) (e : f (r+1)) (u : f (x+65)) (v : f (y+65)) (q : f (r+65)) : False := by
    have inc : [0,12,48,7,x,y,r] ⊆ d := by
      intro m hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact sub (by simp)
      · exact sub (by simp)
      · exact sub (by simp)
      · exact sub (by simp)
      · exact doubleAt _ ok.1 a u
      · exact doubleAt _ ok.2.1 b v
      · exact doubleAt _ ok.2.2.1 e q
    have len : 7 ≤ d.length := List.Nodup.length_le_of_subset ok.2.2.2 inc
    rw [h.2.2.2.2.2.2.1] at len
    exact (by decide : ¬ 7 ≤ 6) len
  have sideFive (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+65)) (off : ¬ f (x.val+1)) (na : ¬f (a.val+65)) (nb : ¬f (b.val+65))
      (nc : ¬f (c.val+65)) (ne : ¬f (e.val+65)) (ng : ¬f (g.val+65)) : False := by
    simp only [f, if_pos (show x.val+65 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩ := hit
    have xi' : (z i).2.val=x.val := by omega
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; rw [if_pos eq] at si; omega
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1,m) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+65) := by
          simp only [f, if_pos (show u.val+65 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_neg diff];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      apply False.elim
      apply off
      simp only [f, if_pos (show x.val+1 ≤ 128 by omega)]
      exact ⟨j,by rw [←same];omega,by rw [if_pos sj];omega⟩
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p13 : (f 2 → f 3 → False) := fun t2 t3 => upper 1 2 3 65 (by decide) (basePin 0 (by simp) (by decide)) t2 t3 (alt 0 (by simp) (by decide))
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
  have p165 : (f 3 → ¬f 4 → ¬f 7 → ¬f 11 → ¬f 19 → ¬f 35 → ¬f 67 → ¬f 131 → False) := by
    intro n3 n4 n7 n11 n19 n35 n67 n131
    have r := n3
    change ∃ i, (z i).2.val=2 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n131 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n131 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (0 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (2 ^^^ q.val) = true →
            q.val=3 ∨ q.val=6 ∨ q.val=10 ∨ q.val=18 ∨ q.val=34 ∨ q.val=0 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n7 ⟨j,t,sj⟩).elim
        · exact (n11 ⟨j,t,sj⟩).elim
        · exact (n19 ⟨j,t,sj⟩).elim
        · exact (n35 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n67 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p316 : (f 2 → f 6 → f 38 → False) := fun t2 t6 t38 => upper 6 2 8 38 (by decide) t6 t2 (basePin 7 (by simp) (by decide)) t38
  have p318 : (f 6 → f 14 → f 22 → False) := fun t6 t14 t22 => upper 6 8 14 22 (by decide) t6 (basePin 7 (by simp) (by decide)) t14 t22
  have p319 : (f 6 → f 14 → f 38 → False) := fun t6 t14 t38 => upper 6 8 14 38 (by decide) t6 (basePin 7 (by simp) (by decide)) t14 t38
  have p321 : (f 6 → f 22 → f 38 → False) := fun t6 t22 t38 => upper 6 8 22 38 (by decide) t6 (basePin 7 (by simp) (by decide)) t22 t38
  have p344 : (f 6 → f 70 → False) := by
    intro h1 h3
    have h0 : f 8 := basePin 7 (by simp) (by decide)
    have h2 : f 72 := alt 7 (by simp) (by decide)
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=5 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=5 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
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
  have p412 : (f 6 → f 7 → False) := fun t6 t7 => upper 8 6 7 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t7 (alt 7 (by simp) (by decide))
  have p440 : (f 16 → f 24 → False) := fun t16 t24 => upper 8 16 24 72 (by decide) (basePin 7 (by simp) (by decide)) t16 t24 (alt 7 (by simp) (by decide))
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
  have p542 : (f 10 → f 12 → f 26 → f 42 → False) := fun t10 t12 t26 t42 => upper 10 12 26 42 (by decide) t10 t12 t26 t42
  have p554 : (f 10 → f 26 → f 42 → f 74 → False) := fun t10 t26 t42 t74 => upper 10 26 42 74 (by decide) t10 t26 t42 t74
  have p586 : (f 3 → f 11 → f 12 → f 43 → False) := fun t3 t11 t12 t43 => upper 11 3 12 43 (by decide) t11 t3 t12 t43
  have p588 : (f 11 → f 12 → f 27 → f 43 → False) := fun t11 t12 t27 t43 => upper 11 12 27 43 (by decide) t11 t12 t27 t43
  have p590 : (f 11 → f 12 → f 43 → f 75 → False) := fun t11 t12 t43 t75 => upper 11 12 43 75 (by decide) t11 t12 t43 t75
  have p610 : (f 11 → f 27 → f 43 → f 75 → False) := fun t11 t27 t43 t75 => upper 11 27 43 75 (by decide) t11 t27 t43 t75
  have p682 : (f 131 → f 140 → False) := exclude 2 11 (by decide +kernel)
  have p684 : (f 136 → f 140 → False) := exclude 7 11 (by decide +kernel)
  have p727 : (¬f 5 → ¬f 9 → ¬f 14 → ¬f 15 → ¬f 29 → ¬f 45 → ¬f 141 → False) := by
    intro n5 n9 n14 n15 n29 n45 n141
    have n13 := basePin 12 (by simp) (by decide)
    have r := n13
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n141 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n141 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (12 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (12 ^^^ q.val) = true →
            q.val=4 ∨ q.val=8 ∨ q.val=13 ∨ q.val=14 ∨ q.val=28 ∨ q.val=44 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n5 ⟨j,t,sj⟩).elim
        · exact (n9 ⟨j,t,sj⟩).elim
        · exact (n14 ⟨j,t,sj⟩).elim
        · exact (n15 ⟨j,t,sj⟩).elim
        · exact (n29 ⟨j,t,sj⟩).elim
        · exact (n45 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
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
  have p738 : (f 129 → f 141 → False) := exclude 0 12 (by decide +kernel)
  have p878 : (f 12 → f 16 → f 32 → False) := fun t12 t16 t32 => upper 16 8 12 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t32
  have p879 : (f 12 → f 16 → f 48 → False) := fun t12 t16 t48 => upper 16 8 12 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t48
  have p884 : (f 16 → f 32 → f 48 → False) := fun t16 t32 t48 => upper 16 8 32 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t32 t48
  have p985 : (f 18 → f 20 → f 22 → f 26 → False) := fun t18 t20 t22 t26 => upper 18 20 22 26 (by decide) t18 t20 t22 t26
  have p989 : (f 2 → f 18 → f 20 → f 26 → False) := fun t2 t18 t20 t26 => upper 18 2 20 26 (by decide) t18 t2 t20 t26
  have p990 : (f 18 → f 20 → f 26 → f 50 → False) := fun t18 t20 t26 t50 => upper 18 20 26 50 (by decide) t18 t20 t26 t50
  have p997 : (f 18 → f 22 → f 26 → f 82 → False) := fun t18 t22 t26 t82 => upper 18 22 26 82 (by decide) t18 t22 t26 t82
  have p1035 : (f 19 → f 20 → f 23 → f 27 → False) := fun t19 t20 t23 t27 => upper 19 20 23 27 (by decide) t19 t20 t23 t27
  have p1036 : (f 3 → f 19 → f 20 → f 23 → False) := fun t3 t19 t20 t23 => upper 19 3 20 23 (by decide) t19 t3 t20 t23
  have p1037 : (f 19 → f 20 → f 23 → f 51 → False) := fun t19 t20 t23 t51 => upper 19 20 23 51 (by decide) t19 t20 t23 t51
  have p1038 : (f 19 → f 20 → f 23 → f 83 → False) := fun t19 t20 t23 t83 => upper 19 20 23 83 (by decide) t19 t20 t23 t83
  have p1055 : (f 3 → f 19 → f 23 → f 27 → False) := fun t3 t19 t23 t27 => upper 19 3 23 27 (by decide) t19 t3 t23 t27
  have p1056 : (f 19 → f 23 → f 27 → f 51 → False) := fun t19 t23 t27 t51 => upper 19 23 27 51 (by decide) t19 t23 t27 t51
  have p1057 : (f 19 → f 23 → f 27 → f 83 → False) := fun t19 t23 t27 t83 => upper 19 23 27 83 (by decide) t19 t23 t27 t83
  have p1094 : (f 18 → f 19 → f 20 → f 52 → False) := fun t18 t19 t20 t52 => upper 20 18 19 52 (by decide) t20 t18 t19 t52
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
  have p1132 : (¬f 4 → ¬f 18 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 148 → False) := by
    intro n4 n18 n19 n20 n24 n28 n52 n148
    have r := n20
    change ∃ i, (z i).2.val=19 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n148 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n148 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (19 : Fin 64)) := by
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
        · exact (n52 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p1144 : (f 140 → f 148 → False) := exclude 11 19 (by decide +kernel)
  have p1149 : (f 21 → f 22 → f 23 → f 29 → False) := fun t21 t22 t23 t29 => upper 21 22 23 29 (by decide) t21 t22 t23 t29
  have p1151 : (f 21 → f 22 → f 23 → f 53 → False) := fun t21 t22 t23 t53 => upper 21 22 23 53 (by decide) t21 t22 t23 t53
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
  have p1247 : (¬f 6 → ¬f 21 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False) := by
    intro n6 n21 n22 n24 n30 n54 n86 n150
    have r := n22
    change ∃ i, (z i).2.val=21 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n150 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n150 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (17 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (21 ^^^ q.val) = true →
            q.val=5 ∨ q.val=20 ∨ q.val=23 ∨ q.val=29 ∨ q.val=53 ∨ q.val=17 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n6 ⟨j,t,sj⟩).elim
        · exact (n21 ⟨j,t,sj⟩).elim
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
  have p1305 : (¬f 7 → ¬f 21 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → ¬f 151 → False) := by
    intro n7 n21 n23 n24 n31 n55 n87 n151
    have r := n23
    change ∃ i, (z i).2.val=22 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n151 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n151 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (18 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (22 ^^^ q.val) = true →
            q.val=6 ∨ q.val=20 ∨ q.val=23 ∨ q.val=30 ∨ q.val=54 ∨ q.val=18 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n7 ⟨j,t,sj⟩).elim
        · exact (n21 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n31 ⟨j,t,sj⟩).elim
        · exact (n55 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n87 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p1306 : (¬f 7 → ¬f 19 → ¬f 21 → f 23 → ¬f 24 → ¬f 55 → ¬f 87 → ¬f 151 → False) := by
    intro n7 n19 n21 n23 n24 n55 n87 n151
    have r := n23
    change ∃ i, (z i).2.val=22 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n151 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n151 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (30 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (22 ^^^ q.val) = true →
            q.val=6 ∨ q.val=18 ∨ q.val=20 ∨ q.val=23 ∨ q.val=54 ∨ q.val=30 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n7 ⟨j,t,sj⟩).elim
        · exact (n19 ⟨j,t,sj⟩).elim
        · exact (n21 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n55 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n87 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p1321 : (f 140 → f 151 → False) := exclude 11 22 (by decide +kernel)
  have p1329 : (f 22 → f 23 → f 24 → False) := fun t22 t23 t24 => upper 24 8 22 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t23
  have p1333 : (f 20 → f 23 → f 24 → False) := fun t20 t23 t24 => upper 24 8 20 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t23
  have p1336 : (f 23 → f 24 → f 32 → False) := fun t23 t24 t32 => upper 24 8 23 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t32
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
  have p1485 : (¬f 10 → ¬f 25 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False) := by
    intro n10 n25 n26 n28 n30 n58 n90 n154
    have r := n26
    change ∃ i, (z i).2.val=25 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n154 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n154 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (17 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (25 ^^^ q.val) = true →
            q.val=9 ∨ q.val=24 ∨ q.val=27 ∨ q.val=29 ∨ q.val=57 ∨ q.val=17 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n10 ⟨j,t,sj⟩).elim
        · exact (n25 ⟨j,t,sj⟩).elim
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
  have p1560 : (f 140 → f 155 → False) := exclude 11 26 (by decide +kernel)
  have p1569 : (f 20 → f 26 → f 27 → f 28 → False) := fun t20 t26 t27 t28 => upper 28 20 26 27 (by decide) t28 t20 t26 t27
  have p1574 : (f 12 → f 27 → f 28 → f 32 → False) := fun t12 t27 t28 t32 => upper 28 12 27 32 (by decide) t28 t12 t27 t32
  have p1577 : (f 12 → f 20 → f 27 → f 28 → False) := fun t12 t20 t27 t28 => upper 28 12 20 27 (by decide) t28 t12 t20 t27
  have p1578 : (f 20 → f 27 → f 28 → f 60 → False) := fun t20 t27 t28 t60 => upper 28 20 27 60 (by decide) t28 t20 t27 t60
  have p1580 : (f 12 → f 27 → f 28 → f 60 → False) := fun t12 t27 t28 t60 => upper 28 12 27 60 (by decide) t28 t12 t27 t60
  have p1584 : (f 12 → f 26 → f 28 → f 32 → False) := fun t12 t26 t28 t32 => upper 28 12 26 32 (by decide) t28 t12 t26 t32
  have p1593 : (f 12 → f 20 → f 28 → f 32 → False) := fun t12 t20 t28 t32 => upper 28 12 20 32 (by decide) t28 t12 t20 t32
  have p1597 : (f 12 → f 28 → f 32 → f 92 → False) := fun t12 t28 t32 t92 => upper 28 12 32 92 (by decide) t28 t12 t32 t92
  have p1705 : (f 26 → f 30 → f 32 → f 62 → False) := fun t26 t30 t32 t62 => upper 30 26 32 62 (by decide) t30 t26 t32 t62
  have p1714 : (f 22 → f 26 → f 30 → f 62 → False) := fun t22 t26 t30 t62 => upper 30 22 26 62 (by decide) t30 t22 t26 t62
  have p1718 : (f 26 → f 30 → f 62 → f 94 → False) := fun t26 t30 t62 t94 => upper 30 26 62 94 (by decide) t30 t26 t62 t94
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
  have p1748 : (f 23 → f 29 → f 31 → f 32 → False) := fun t23 t29 t31 t32 => upper 31 23 29 32 (by decide) t31 t23 t29 t32
  have p1752 : (f 23 → f 27 → f 31 → f 32 → False) := fun t23 t27 t31 t32 => upper 31 23 27 32 (by decide) t31 t23 t27 t32
  have p1756 : (f 15 → f 23 → f 31 → f 32 → False) := fun t15 t23 t31 t32 => upper 31 15 23 32 (by decide) t31 t15 t23 t32
  have p1758 : (f 23 → f 31 → f 32 → f 95 → False) := fun t23 t31 t32 t95 => upper 31 23 32 95 (by decide) t31 t23 t32 t95
  have p1814 : (f 28 → f 31 → f 32 → f 64 → False) := fun t28 t31 t32 t64 => upper 32 28 31 64 (by decide) t32 t28 t31 t64
  have p1821 : (f 31 → f 32 → f 64 → f 96 → False) := fun t31 t32 t64 t96 => upper 32 31 64 96 (by decide) t32 t31 t64 t96
  have p1840 : (f 24 → f 32 → f 64 → f 96 → False) := fun t24 t32 t64 t96 => upper 32 24 64 96 (by decide) t32 t24 t64 t96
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
  have p1855 : (f 140 → f 160 → False) := exclude 11 31 (by decide +kernel)
  have p1953 : (f 34 → f 36 → f 38 → f 42 → False) := fun t34 t36 t38 t42 => upper 34 36 38 42 (by decide) t34 t36 t38 t42
  have p1957 : (f 34 → f 36 → f 42 → f 50 → False) := fun t34 t36 t42 t50 => upper 34 36 42 50 (by decide) t34 t36 t42 t50
  have p1958 : (f 2 → f 34 → f 36 → f 42 → False) := fun t2 t34 t36 t42 => upper 34 2 36 42 (by decide) t34 t2 t36 t42
  have p2110 : (¬f 4 → ¬f 34 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False) := by
    intro n4 n34 n36 n40 n44 n52 n100 n164
    have r := n36
    change ∃ i, (z i).2.val=35 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n164 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n164 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (34 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (35 ^^^ q.val) = true →
            q.val=3 ∨ q.val=33 ∨ q.val=39 ∨ q.val=43 ∨ q.val=51 ∨ q.val=34 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n34 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n100 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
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
  have p2115 : (¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False) := by
    intro n34 n35 n36 n40 n44 n52 n100 n164
    have r := n36
    change ∃ i, (z i).2.val=35 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n164 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n164 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (3 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (35 ^^^ q.val) = true →
            q.val=33 ∨ q.val=34 ∨ q.val=39 ∨ q.val=43 ∨ q.val=51 ∨ q.val=3 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n34 ⟨j,t,sj⟩).elim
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
  have p2116 : (¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 164 → False) := by
    intro n4 n34 n35 n36 n40 n44 n52 n164
    have r := n36
    change ∃ i, (z i).2.val=35 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n164 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n164 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (35 : Fin 64)) := by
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
        · exact (n52 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p2128 : (f 140 → f 164 → False) := exclude 11 35 (by decide +kernel)
  have p2176 : (¬f 5 → ¬f 33 → f 37 → ¬f 38 → ¬f 45 → ¬f 53 → ¬f 101 → ¬f 165 → False) := by
    intro n5 n33 n37 n38 n45 n53 n101 n165
    have r := n37
    change ∃ i, (z i).2.val=36 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n165 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n165 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (38 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (36 ^^^ q.val) = true →
            q.val=4 ∨ q.val=32 ∨ q.val=37 ∨ q.val=44 ∨ q.val=52 ∨ q.val=38 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n5 ⟨j,t,sj⟩).elim
        · exact (n33 ⟨j,t,sj⟩).elim
        · exact (n38 ⟨j,t,sj⟩).elim
        · exact (n45 ⟨j,t,sj⟩).elim
        · exact (n53 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n101 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p2198 : (f 141 → f 165 → False) := exclude 12 36 (by decide +kernel)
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
  have p2314 : (¬f 7 → ¬f 35 → ¬f 37 → f 39 → ¬f 40 → ¬f 55 → ¬f 103 → ¬f 167 → False) := by
    intro n7 n35 n37 n39 n40 n55 n103 n167
    have r := n39
    change ∃ i, (z i).2.val=38 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n167 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n167 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (46 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (38 ^^^ q.val) = true →
            q.val=6 ∨ q.val=34 ∨ q.val=36 ∨ q.val=39 ∨ q.val=54 ∨ q.val=46 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n7 ⟨j,t,sj⟩).elim
        · exact (n35 ⟨j,t,sj⟩).elim
        · exact (n37 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n55 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n103 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p2329 : (f 140 → f 167 → False) := exclude 11 38 (by decide +kernel)
  have p2409 : (f 41 → f 42 → f 43 → f 57 → False) := fun t41 t42 t43 t57 => upper 41 42 43 57 (by decide) t41 t42 t43 t57
  have p2514 : (¬f 10 → ¬f 34 → f 42 → ¬f 44 → ¬f 46 → ¬f 58 → ¬f 106 → ¬f 170 → False) := by
    intro n10 n34 n42 n44 n46 n58 n106 n170
    have r := n42
    change ∃ i, (z i).2.val=41 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n170 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n170 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (40 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (41 ^^^ q.val) = true →
            q.val=9 ∨ q.val=33 ∨ q.val=43 ∨ q.val=45 ∨ q.val=57 ∨ q.val=40 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n10 ⟨j,t,sj⟩).elim
        · exact (n34 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n106 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p2532 : (f 140 → f 170 → False) := exclude 11 41 (by decide +kernel)
  have p2584 : (¬f 11 → ¬f 35 → ¬f 41 → f 43 → ¬f 44 → ¬f 59 → ¬f 107 → ¬f 171 → False) := by
    intro n11 n35 n41 n43 n44 n59 n107 n171
    have r := n43
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n171 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n171 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (46 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (42 ^^^ q.val) = true →
            q.val=10 ∨ q.val=34 ∨ q.val=40 ∨ q.val=43 ∨ q.val=58 ∨ q.val=46 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n11 ⟨j,t,sj⟩).elim
        · exact (n35 ⟨j,t,sj⟩).elim
        · exact (n41 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n107 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p2600 : (f 140 → f 171 → False) := exclude 11 42 (by decide +kernel)
  have p2777 : (f 38 → f 42 → f 46 → f 62 → False) := fun t38 t42 t46 t62 => upper 46 38 42 62 (by decide) t46 t38 t42 t62
  have p2781 : (f 42 → f 46 → f 62 → f 110 → False) := fun t42 t46 t62 t110 => upper 46 42 62 110 (by decide) t46 t42 t62 t110
  have p2824 : (f 39 → f 43 → f 47 → f 48 → False) := fun t39 t43 t47 t48 => upper 47 39 43 48 (by decide) t47 t39 t43 t48
  have p2834 : (f 39 → f 43 → f 45 → f 47 → False) := fun t39 t43 t45 t47 => upper 47 39 43 45 (by decide) t47 t39 t43 t45
  have p2845 : (f 15 → f 39 → f 43 → f 47 → False) := fun t15 t39 t43 t47 => upper 47 15 39 43 (by decide) t47 t15 t39 t43
  have p2957 : (f 50 → f 51 → False) := fun t50 t51 => upper 49 50 51 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t51 (alt 48 (by simp) (by decide))
  have p2961 : (f 50 → f 53 → False) := fun t50 t53 => upper 49 50 53 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t53 (alt 48 (by simp) (by decide))
  have p2964 : (f 50 → f 57 → False) := fun t50 t57 => upper 49 50 57 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t57 (alt 48 (by simp) (by decide))
  have p2971 : (f 51 → f 53 → False) := fun t51 t53 => upper 49 51 53 113 (by decide) (basePin 48 (by simp) (by decide)) t51 t53 (alt 48 (by simp) (by decide))
  have p2974 : (f 51 → f 57 → False) := fun t51 t57 => upper 49 51 57 113 (by decide) (basePin 48 (by simp) (by decide)) t51 t57 (alt 48 (by simp) (by decide))
  have p2980 : (f 53 → f 57 → False) := fun t53 t57 => upper 49 53 57 113 (by decide) (basePin 48 (by simp) (by decide)) t53 t57 (alt 48 (by simp) (by decide))
  have p2994 : (¬f 17 → ¬f 33 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → ¬f 177 → False) := by
    intro n17 n33 n50 n51 n53 n57 n177
    have n49 := basePin 48 (by simp) (by decide)
    have r := n49
    change ∃ i, (z i).2.val=48 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n177 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n177 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (48 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (48 ^^^ q.val) = true →
            q.val=16 ∨ q.val=32 ∨ q.val=49 ∨ q.val=50 ∨ q.val=52 ∨ q.val=56 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n17 ⟨j,t,sj⟩).elim
        · exact (n33 ⟨j,t,sj⟩).elim
        · exact (n50 ⟨j,t,sj⟩).elim
        · exact (n51 ⟨j,t,sj⟩).elim
        · exact (n53 ⟨j,t,sj⟩).elim
        · exact (n57 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p3005 : (f 129 → f 177 → False) := exclude 0 48 (by decide +kernel)
  have p3032 : (f 18 → f 50 → f 52 → False) := fun t18 t50 t52 => upper 50 18 49 52 (by decide) t50 t18 (basePin 48 (by simp) (by decide)) t52
  have p3104 : (f 19 → f 51 → f 52 → False) := fun t19 t51 t52 => upper 51 19 49 52 (by decide) t51 t19 (basePin 48 (by simp) (by decide)) t52
  have p3199 : (f 36 → f 52 → f 56 → f 60 → False) := fun t36 t52 t56 t60 => upper 52 36 56 60 (by decide) t52 t36 t56 t60
  have p3202 : (f 20 → f 36 → f 52 → f 56 → False) := fun t20 t36 t52 t56 => upper 52 20 36 56 (by decide) t52 t20 t36 t56
  have p3205 : (f 20 → f 36 → f 52 → f 60 → False) := fun t20 t36 t52 t60 => upper 52 20 36 60 (by decide) t52 t20 t36 t60
  have p3213 : (¬f 20 → ¬f 50 → ¬f 51 → f 52 → ¬f 56 → ¬f 60 → ¬f 116 → ¬f 180 → False) := by
    intro n20 n50 n51 n52 n56 n60 n116 n180
    have r := n52
    change ∃ i, (z i).2.val=51 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n180 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n180 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (35 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (51 ^^^ q.val) = true →
            q.val=19 ∨ q.val=49 ∨ q.val=50 ∨ q.val=55 ∨ q.val=59 ∨ q.val=35 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n20 ⟨j,t,sj⟩).elim
        · exact (n50 ⟨j,t,sj⟩).elim
        · exact (n51 ⟨j,t,sj⟩).elim
        · exact (n56 ⟨j,t,sj⟩).elim
        · exact (n60 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n116 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p3243 : (f 177 → f 180 → False) := exclude 48 51 (by decide +kernel)
  have p3269 : (f 37 → f 53 → f 61 → False) := fun t37 t53 t61 => upper 53 37 49 61 (by decide) t53 t37 (basePin 48 (by simp) (by decide)) t61
  have p3272 : (f 21 → f 37 → f 53 → False) := fun t21 t37 t53 => upper 53 21 37 49 (by decide) t53 t21 t37 (basePin 48 (by simp) (by decide))
  have p3350 : (f 38 → f 54 → f 62 → f 118 → False) := fun t38 t54 t62 t118 => upper 54 38 62 118 (by decide) t54 t38 t62 t118
  have p3401 : (f 23 → f 39 → f 55 → f 56 → False) := fun t23 t39 t55 t56 => upper 55 23 39 56 (by decide) t55 t23 t39 t56
  have p3423 : (f 23 → f 39 → f 55 → f 119 → False) := fun t23 t39 t55 t119 => upper 55 23 39 119 (by decide) t55 t23 t39 t119
  have p3488 : (f 52 → f 56 → f 64 → f 120 → False) := fun t52 t56 t64 t120 => upper 56 52 64 120 (by decide) t56 t52 t64 t120
  have p3557 : (f 25 → f 57 → f 61 → False) := fun t25 t57 t61 => upper 57 25 49 61 (by decide) t57 t25 (basePin 48 (by simp) (by decide)) t61
  have p3629 : (f 26 → f 42 → f 58 → f 60 → False) := fun t26 t42 t58 t60 => upper 58 26 42 60 (by decide) t58 t26 t42 t60
  have p3635 : (f 26 → f 42 → f 58 → f 62 → False) := fun t26 t42 t58 t62 => upper 58 26 42 62 (by decide) t58 t26 t42 t62
  have p3636 : (f 42 → f 58 → f 62 → f 122 → False) := fun t42 t58 t62 t122 => upper 58 42 62 122 (by decide) t58 t42 t62 t122
  have p3692 : (f 27 → f 43 → f 59 → f 60 → False) := fun t27 t43 t59 t60 => upper 59 27 43 60 (by decide) t59 t27 t43 t60
  have p3702 : (f 27 → f 43 → f 57 → f 59 → False) := fun t27 t43 t57 t59 => upper 59 27 43 57 (by decide) t59 t27 t43 t57
  have p3714 : (f 27 → f 43 → f 59 → f 123 → False) := fun t27 t43 t59 t123 => upper 59 27 43 123 (by decide) t59 t27 t43 t123
  have p3837 : (f 53 → f 61 → f 62 → f 125 → False) := fun t53 t61 t62 t125 => upper 61 53 62 125 (by decide) t61 t53 t62 t125
  have p3839 : (f 45 → f 61 → f 62 → f 125 → False) := fun t45 t61 t62 t125 => upper 61 45 62 125 (by decide) t61 t45 t62 t125
  have p3840 : (f 29 → f 61 → f 62 → f 125 → False) := fun t29 t61 t62 t125 => upper 61 29 62 125 (by decide) t61 t29 t62 t125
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
  have p3949 : (f 140 → f 190 → False) := exclude 11 61 (by decide +kernel)
  have p4051 : (f 32 → f 62 → f 63 → f 64 → False) := fun t32 t62 t63 t64 => upper 64 32 62 63 (by decide) t64 t32 t62 t63
  have p4064 : (f 48 → f 60 → f 62 → f 64 → False) := fun t48 t60 t62 t64 => upper 64 48 60 62 (by decide) t64 t48 t60 t62
  have p4065 : (f 32 → f 60 → f 62 → f 64 → False) := fun t32 t60 t62 t64 => upper 64 32 60 62 (by decide) t64 t32 t60 t62
  have p4067 : (f 48 → f 56 → f 62 → f 64 → False) := fun t48 t56 t62 t64 => upper 64 48 56 62 (by decide) t64 t48 t56 t62
  have p4068 : (f 32 → f 56 → f 62 → f 64 → False) := fun t32 t56 t62 t64 => upper 64 32 56 62 (by decide) t64 t32 t56 t62
  have p4070 : (f 32 → f 48 → f 62 → f 64 → False) := fun t32 t48 t62 t64 => upper 64 32 48 62 (by decide) t64 t32 t48 t62
  have p4079 : (f 32 → f 48 → f 56 → f 64 → False) := fun t32 t48 t56 t64 => upper 64 32 48 56 (by decide) t64 t32 t48 t56
  have p4135 : (f 66 → f 97 → False) := fun t66 t97 => upper 65 1 66 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t66 t97
  have p4145 : (f 67 → f 97 → False) := fun t67 t97 => upper 65 1 67 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t97
  have p4307 : (f 68 → f 76 → f 84 → False) := fun t68 t76 t84 => upper 68 72 76 84 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t84
  have p4308 : (f 68 → f 76 → f 100 → False) := fun t68 t76 t100 => upper 68 72 76 100 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t100
  have p4310 : (f 68 → f 84 → f 100 → False) := fun t68 t84 t100 => upper 68 72 84 100 (by decide) t68 (alt 7 (by simp) (by decide)) t84 t100
  have p4402 : (f 70 → f 78 → f 102 → False) := fun t70 t78 t102 => upper 70 72 78 102 (by decide) t70 (alt 7 (by simp) (by decide)) t78 t102
  have p4404 : (f 70 → f 86 → f 102 → False) := fun t70 t86 t102 => upper 70 72 86 102 (by decide) t70 (alt 7 (by simp) (by decide)) t86 t102
  have p4496 : (f 68 → f 70 → False) := fun t68 t70 => upper 72 8 68 70 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t70
  have p4505 : (f 68 → f 80 → False) := fun t68 t80 => upper 72 8 68 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t80
  have p4598 : (f 10 → f 74 → f 76 → f 90 → False) := fun t10 t74 t76 t90 => upper 74 10 76 90 (by decide) t74 t10 t76 t90
  have p4611 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 78 → ¬f 90 → ¬f 106 → False) := fun n10 n66 n73 n74 n78 n90 n106 => sideFive 9 1 8 13 25 41 11 (by decide +kernel) n74 n10 n66 n73 n78 n90 n106
  have p4658 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 79 → ¬f 91 → ¬f 107 → False) := fun n11 n67 n73 n75 n79 n91 n107 => sideFive 10 2 8 14 26 42 11 (by decide +kernel) n75 n11 n67 n73 n79 n91 n107
  have p4662 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 76 → ¬f 79 → ¬f 107 → False) := fun n11 n67 n73 n75 n76 n79 n107 => sideFive 10 2 8 11 14 42 26 (by decide +kernel) n75 n11 n67 n73 n76 n79 n107
  have p4706 : (¬f 12 → ¬f 68 → ¬f 74 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False) := fun n12 n68 n74 n76 n80 n92 n108 => sideFive 11 3 9 15 27 43 10 (by decide +kernel) n76 n12 n68 n74 n80 n92 n108
  have p4707 : (¬f 12 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False) := fun n12 n68 n75 n76 n80 n92 n108 => sideFive 11 3 10 15 27 43 9 (by decide +kernel) n76 n12 n68 n75 n80 n92 n108
  have p4709 : (¬f 12 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False) := fun n12 n74 n75 n76 n80 n92 n108 => sideFive 11 9 10 15 27 43 3 (by decide +kernel) n76 n12 n74 n75 n80 n92 n108
  have p4712 : (¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False) := by
    intro n68 n74 n75 n76 n80 n92 n108
    have r := n76
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (11 : Fin 64)) := by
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
        · exact (n108 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p4739 : (f 79 → f 93 → False) := fun t79 t93 => upper 77 13 79 93 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t79 t93
  have p4740 : (f 79 → f 109 → False) := fun t79 t109 => upper 77 13 79 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t79 t109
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
  have p4770 : (f 74 → f 78 → f 94 → False) := fun t74 t78 t94 => upper 78 74 77 94 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t94
  have p4771 : (f 74 → f 78 → f 110 → False) := fun t74 t78 t110 => upper 78 74 77 110 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t110
  have p4773 : (f 70 → f 78 → f 94 → False) := fun t70 t78 t94 => upper 78 70 77 94 (by decide) t78 t70 (alt 12 (by simp) (by decide)) t94
  have p4776 : (f 78 → f 94 → f 110 → False) := fun t78 t94 t110 => upper 78 77 94 110 (by decide) t78 (alt 12 (by simp) (by decide)) t94 t110
  have p4825 : (f 75 → f 79 → f 95 → False) := fun t75 t79 t95 => upper 79 75 77 95 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t95
  have p4826 : (f 75 → f 79 → f 111 → False) := fun t75 t79 t111 => upper 79 75 77 111 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t111
  have p4831 : (f 79 → f 95 → f 111 → False) := fun t79 t95 t111 => upper 79 77 95 111 (by decide) t79 (alt 12 (by simp) (by decide)) t95 t111
  have p4879 : (f 76 → f 80 → f 96 → False) := fun t76 t80 t96 => upper 80 72 76 96 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t96
  have p4880 : (f 76 → f 80 → f 112 → False) := fun t76 t80 t112 => upper 80 72 76 112 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t112
  have p4885 : (f 80 → f 96 → f 112 → False) := fun t80 t96 t112 => upper 80 72 96 112 (by decide) t80 (alt 7 (by simp) (by decide)) t96 t112
  have p4970 : (f 18 → f 82 → f 84 → f 90 → False) := fun t18 t82 t84 t90 => upper 82 18 84 90 (by decide) t82 t18 t84 t90
  have p4985 : (¬f 18 → ¬f 66 → ¬f 81 → f 82 → ¬f 86 → ¬f 90 → ¬f 114 → False) := fun n18 n66 n81 n82 n86 n90 n114 => sideFive 17 1 16 21 25 49 19 (by decide +kernel) n82 n18 n66 n81 n86 n90 n114
  have p5005 : (f 19 → f 83 → f 84 → f 87 → False) := fun t19 t83 t84 t87 => upper 83 19 84 87 (by decide) t83 t19 t84 t87
  have p5008 : (f 19 → f 83 → f 84 → f 91 → False) := fun t19 t83 t84 t91 => upper 83 19 84 91 (by decide) t83 t19 t84 t91
  have p5032 : (¬f 19 → ¬f 67 → ¬f 81 → f 83 → ¬f 87 → ¬f 91 → ¬f 115 → False) := fun n19 n67 n81 n83 n87 n91 n115 => sideFive 18 2 16 22 26 50 19 (by decide +kernel) n83 n19 n67 n81 n87 n91 n115
  have p5047 : (f 68 → f 82 → f 83 → f 84 → False) := fun t68 t82 t83 t84 => upper 84 68 82 83 (by decide) t84 t68 t82 t83
  have p5080 : (¬f 20 → ¬f 68 → ¬f 82 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False) := fun n20 n68 n82 n84 n88 n92 n116 => sideFive 19 3 17 23 27 51 18 (by decide +kernel) n84 n20 n68 n82 n88 n92 n116
  have p5081 : (¬f 20 → ¬f 68 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False) := fun n20 n68 n83 n84 n88 n92 n116 => sideFive 19 3 18 23 27 51 17 (by decide +kernel) n84 n20 n68 n83 n88 n92 n116
  have p5084 : (¬f 20 → ¬f 82 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False) := fun n20 n82 n83 n84 n88 n92 n116 => sideFive 19 17 18 23 27 51 3 (by decide +kernel) n84 n20 n82 n83 n88 n92 n116
  have p5085 : (¬f 20 → ¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → False) := fun n20 n68 n82 n83 n84 n88 n92 => sideFive 19 3 17 18 23 27 51 (by decide +kernel) n84 n20 n68 n82 n83 n88 n92
  have p5164 : (f 82 → f 86 → f 94 → f 118 → False) := fun t82 t86 t94 t118 => upper 86 82 94 118 (by decide) t86 t82 t94 t118
  have p5209 : (f 83 → f 87 → f 95 → f 119 → False) := fun t83 t87 t95 t119 => upper 87 83 95 119 (by decide) t87 t83 t95 t119
  have p5271 : (f 89 → f 90 → f 91 → f 93 → False) := fun t89 t90 t91 t93 => upper 89 90 91 93 (by decide) t89 t90 t91 t93
  have p5329 : (f 82 → f 89 → f 90 → f 122 → False) := fun t82 t89 t90 t122 => upper 90 82 89 122 (by decide) t90 t82 t89 t122
  have p5344 : (f 74 → f 82 → f 90 → f 94 → False) := fun t74 t82 t90 t94 => upper 90 74 82 94 (by decide) t90 t74 t82 t94
  have p5347 : (f 74 → f 90 → f 94 → f 122 → False) := fun t74 t90 t94 t122 => upper 90 74 94 122 (by decide) t90 t74 t94 t122
  have p5350 : (f 74 → f 82 → f 90 → f 122 → False) := fun t74 t82 t90 t122 => upper 90 74 82 122 (by decide) t90 t74 t82 t122
  have p5389 : (f 75 → f 83 → f 91 → f 95 → False) := fun t75 t83 t91 t95 => upper 91 75 83 95 (by decide) t91 t75 t83 t95
  have p5393 : (f 27 → f 75 → f 91 → f 95 → False) := fun t27 t75 t91 t95 => upper 91 27 75 95 (by decide) t91 t27 t75 t95
  have p5400 : (¬f 27 → ¬f 75 → ¬f 83 → f 91 → ¬f 92 → ¬f 95 → ¬f 123 → False) := fun n27 n75 n83 n91 n92 n95 n123 => sideFive 26 10 18 27 30 58 24 (by decide +kernel) n91 n27 n75 n83 n92 n95 n123
  have p5402 : (¬f 27 → ¬f 75 → ¬f 89 → f 91 → ¬f 92 → ¬f 95 → ¬f 123 → False) := fun n27 n75 n89 n91 n92 n95 n123 => sideFive 26 10 24 27 30 58 18 (by decide +kernel) n91 n27 n75 n89 n92 n95 n123
  have p5412 : (f 90 → f 91 → f 92 → f 124 → False) := fun t90 t91 t92 t124 => upper 92 90 91 124 (by decide) t92 t90 t91 t124
  have p5414 : (f 84 → f 91 → f 92 → f 96 → False) := fun t84 t91 t92 t96 => upper 92 84 91 96 (by decide) t92 t84 t91 t96
  have p5419 : (f 84 → f 91 → f 92 → f 124 → False) := fun t84 t91 t92 t124 => upper 92 84 91 124 (by decide) t92 t84 t91 t124
  have p5426 : (f 90 → f 92 → f 96 → f 124 → False) := fun t90 t92 t96 t124 => upper 92 90 96 124 (by decide) t92 t90 t96 t124
  have p5434 : (f 76 → f 84 → f 92 → f 96 → False) := fun t76 t84 t92 t96 => upper 92 76 84 96 (by decide) t92 t76 t84 t96
  have p5435 : (f 84 → f 92 → f 96 → f 124 → False) := fun t84 t92 t96 t124 => upper 92 84 96 124 (by decide) t92 t84 t96 t124
  have p5437 : (f 76 → f 92 → f 96 → f 124 → False) := fun t76 t92 t96 t124 => upper 92 76 96 124 (by decide) t92 t76 t96 t124
  have p5439 : (f 28 → f 92 → f 96 → f 124 → False) := fun t28 t92 t96 t124 => upper 92 28 96 124 (by decide) t92 t28 t96 t124
  have p5440 : (f 76 → f 84 → f 92 → f 124 → False) := fun t76 t84 t92 t124 => upper 92 76 84 124 (by decide) t92 t76 t84 t124
  have p5454 : (f 93 → f 94 → f 95 → False) := fun t93 t94 t95 => upper 93 77 94 95 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t95
  have p5497 : (f 90 → f 93 → f 94 → f 96 → False) := fun t90 t93 t94 t96 => upper 94 90 93 96 (by decide) t94 t90 t93 t96
  have p5512 : (f 86 → f 90 → f 94 → f 96 → False) := fun t86 t90 t94 t96 => upper 94 86 90 96 (by decide) t94 t86 t90 t96
  have p5513 : (f 78 → f 90 → f 94 → f 96 → False) := fun t78 t90 t94 t96 => upper 94 78 90 96 (by decide) t94 t78 t90 t96
  have p5514 : (f 90 → f 94 → f 96 → f 126 → False) := fun t90 t94 t96 t126 => upper 94 90 96 126 (by decide) t94 t90 t96 t126
  have p5517 : (f 86 → f 94 → f 96 → f 126 → False) := fun t86 t94 t96 t126 => upper 94 86 96 126 (by decide) t94 t86 t96 t126
  have p5521 : (f 30 → f 94 → f 96 → f 126 → False) := fun t30 t94 t96 t126 => upper 94 30 96 126 (by decide) t94 t30 t96 t126
  have p5533 : (¬f 30 → ¬f 78 → ¬f 86 → ¬f 90 → ¬f 93 → f 94 → ¬f 126 → False) := fun n30 n78 n86 n90 n93 n94 n126 => sideFive 29 13 21 25 28 61 31 (by decide +kernel) n94 n30 n78 n86 n90 n93 n126
  have p5543 : (f 93 → f 95 → f 96 → f 127 → False) := fun t93 t95 t96 t127 => upper 95 93 96 127 (by decide) t95 t93 t96 t127
  have p5547 : (f 91 → f 95 → f 96 → f 127 → False) := fun t91 t95 t96 t127 => upper 95 91 96 127 (by decide) t95 t91 t96 t127
  have p5550 : (f 87 → f 95 → f 96 → f 127 → False) := fun t87 t95 t96 t127 => upper 95 87 96 127 (by decide) t95 t87 t96 t127
  have p5552 : (f 79 → f 95 → f 96 → f 127 → False) := fun t79 t95 t96 t127 => upper 95 79 96 127 (by decide) t95 t79 t96 t127
  have p5554 : (f 31 → f 95 → f 96 → f 127 → False) := fun t31 t95 t96 t127 => upper 95 31 96 127 (by decide) t95 t31 t96 t127
  have p5557 : (f 91 → f 93 → f 95 → f 127 → False) := fun t91 t93 t95 t127 => upper 95 91 93 127 (by decide) t95 t91 t93 t127
  have p5568 : (f 79 → f 91 → f 95 → f 127 → False) := fun t79 t91 t95 t127 => upper 95 79 91 127 (by decide) t95 t79 t91 t127
  have p5570 : (f 31 → f 91 → f 95 → f 127 → False) := fun t31 t91 t95 t127 => upper 95 31 91 127 (by decide) t95 t31 t91 t127
  have p5618 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → f 96 → ¬f 128 → False) := fun n32 n80 n88 n92 n94 n96 n128 => sideFive 31 15 23 27 29 63 30 (by decide +kernel) n96 n32 n80 n88 n92 n94 n128
  have p5619 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 95 → f 96 → ¬f 128 → False) := fun n32 n80 n88 n92 n95 n96 n128 => sideFive 31 15 23 27 30 63 29 (by decide +kernel) n96 n32 n80 n88 n92 n95 n128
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
  have p5653 : (f 97 → f 101 → False) := fun t97 t101 => upper 97 65 101 113 (by decide) t97 (alt 0 (by simp) (by decide)) t101 (alt 48 (by simp) (by decide))
  have p5659 : (f 33 → f 97 → False) := fun t33 t97 => upper 97 33 65 113 (by decide) t97 t33 (alt 0 (by simp) (by decide)) (alt 48 (by simp) (by decide))
  have p5814 : (¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False) := by
    intro n68 n98 n99 n100 n104 n108 n116
    have r := n100
    change ∃ i, (z i).2.val=35 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (35 : Fin 64)) := by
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
        · exact (n116 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5904 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 118 → False) := fun n38 n70 n98 n101 n102 n104 n118 => sideFive 37 5 33 36 39 53 45 (by decide +kernel) n102 n38 n70 n98 n101 n104 n118
  have p5905 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → False) := fun n38 n70 n98 n101 n102 n104 n110 => sideFive 37 5 33 36 39 45 53 (by decide +kernel) n102 n38 n70 n98 n101 n104 n110
  have p5906 : (¬f 38 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False) := fun n38 n98 n101 n102 n104 n110 n118 => sideFive 37 33 36 39 45 53 5 (by decide +kernel) n102 n38 n98 n101 n104 n110 n118
  have p5949 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 119 → False) := fun n39 n71 n99 n101 n103 n104 n119 => sideFive 38 6 34 36 39 54 46 (by decide +kernel) n103 n39 n71 n99 n101 n104 n119
  have p5951 : (¬f 39 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False) := fun n39 n99 n101 n103 n104 n111 n119 => sideFive 38 34 36 39 46 54 6 (by decide +kernel) n103 n39 n99 n101 n104 n111 n119
  have p6077 : (f 42 → f 74 → f 106 → f 110 → False) := fun t42 t74 t106 t110 => upper 106 42 74 110 (by decide) t106 t42 t74 t110
  have p6081 : (f 42 → f 74 → f 106 → f 122 → False) := fun t42 t74 t106 t122 => upper 106 42 74 122 (by decide) t106 t42 t74 t122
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
  have p6121 : (f 43 → f 107 → f 111 → f 123 → False) := fun t43 t107 t111 t123 => upper 107 43 111 123 (by decide) t107 t43 t111 t123
  have p6122 : (f 43 → f 75 → f 107 → f 111 → False) := fun t43 t75 t107 t111 => upper 107 43 75 111 (by decide) t107 t43 t75 t111
  have p6126 : (f 43 → f 75 → f 107 → f 123 → False) := fun t43 t75 t107 t123 => upper 107 43 75 123 (by decide) t107 t43 t75 t123
  have p6143 : (f 107 → f 108 → f 112 → f 124 → False) := fun t107 t108 t112 t124 => upper 108 107 112 124 (by decide) t108 t107 t112 t124
  have p6152 : (f 100 → f 106 → f 108 → f 112 → False) := fun t100 t106 t108 t112 => upper 108 100 106 112 (by decide) t108 t100 t106 t112
  have p6162 : (f 100 → f 108 → f 112 → f 124 → False) := fun t100 t108 t112 t124 => upper 108 100 112 124 (by decide) t108 t100 t112 t124
  have p6165 : (f 76 → f 108 → f 112 → f 124 → False) := fun t76 t108 t112 t124 => upper 108 76 112 124 (by decide) t108 t76 t112 t124
  have p6168 : (f 76 → f 100 → f 108 → f 124 → False) := fun t76 t100 t108 t124 => upper 108 76 100 124 (by decide) t108 t76 t100 t124
  have p6183 : (f 109 → f 110 → f 111 → False) := fun t109 t110 t111 => upper 109 77 110 111 (by decide) t109 (alt 12 (by simp) (by decide)) t110 t111
  have p6192 : (f 109 → f 110 → f 125 → False) := fun t109 t110 t125 => upper 109 77 110 125 (by decide) t109 (alt 12 (by simp) (by decide)) t110 t125
  have p6202 : (f 109 → f 111 → f 125 → False) := fun t109 t111 t125 => upper 109 77 111 125 (by decide) t109 (alt 12 (by simp) (by decide)) t111 t125
  have p6226 : (f 102 → f 109 → f 110 → f 112 → False) := fun t102 t109 t110 t112 => upper 110 102 109 112 (by decide) t110 t102 t109 t112
  have p6227 : (f 109 → f 110 → f 112 → f 126 → False) := fun t109 t110 t112 t126 => upper 110 109 112 126 (by decide) t110 t109 t112 t126
  have p6242 : (f 78 → f 106 → f 110 → f 112 → False) := fun t78 t106 t110 t112 => upper 110 78 106 112 (by decide) t110 t78 t106 t112
  have p6244 : (f 102 → f 110 → f 112 → f 126 → False) := fun t102 t110 t112 t126 => upper 110 102 112 126 (by decide) t110 t102 t112 t126
  have p6245 : (f 78 → f 102 → f 110 → f 112 → False) := fun t78 t102 t110 t112 => upper 110 78 102 112 (by decide) t110 t78 t102 t112
  have p6247 : (f 78 → f 110 → f 112 → f 126 → False) := fun t78 t110 t112 t126 => upper 110 78 112 126 (by decide) t110 t78 t112 t126
  have p6270 : (f 109 → f 111 → f 112 → f 127 → False) := fun t109 t111 t112 t127 => upper 111 109 112 127 (by decide) t111 t109 t112 t127
  have p6274 : (f 107 → f 111 → f 112 → f 127 → False) := fun t107 t111 t112 t127 => upper 111 107 112 127 (by decide) t111 t107 t112 t127
  have p6277 : (f 103 → f 111 → f 112 → f 127 → False) := fun t103 t111 t112 t127 => upper 111 103 112 127 (by decide) t111 t103 t112 t127
  have p6280 : (f 79 → f 111 → f 112 → f 127 → False) := fun t79 t111 t112 t127 => upper 111 79 112 127 (by decide) t111 t79 t112 t127
  have p6281 : (f 47 → f 111 → f 112 → f 127 → False) := fun t47 t111 t112 t127 => upper 111 47 112 127 (by decide) t111 t47 t112 t127
  have p6311 : (f 108 → f 110 → f 111 → f 112 → False) := fun t108 t110 t111 t112 => upper 112 108 110 111 (by decide) t112 t108 t110 t111
  have p6346 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → f 112 → ¬f 128 → False) := fun n48 n80 n104 n108 n110 n112 n128 => sideFive 47 15 39 43 45 63 46 (by decide +kernel) n112 n48 n80 n104 n108 n110 n128
  have p6347 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 111 → f 112 → ¬f 128 → False) := fun n48 n80 n104 n108 n111 n112 n128 => sideFive 47 15 39 43 46 63 45 (by decide +kernel) n112 n48 n80 n104 n108 n111 n128
  have p6348 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False) := fun n48 n80 n104 n110 n111 n112 n128 => sideFive 47 15 39 45 46 63 43 (by decide +kernel) n112 n48 n80 n104 n110 n111 n128
  have p6366 : (f 97 → f 114 → False) := fun t97 t114 => upper 113 49 97 114 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t114
  have p6376 : (f 97 → f 115 → False) := fun t97 t115 => upper 113 49 97 115 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t115
  have p6382 : (f 97 → f 117 → False) := fun t97 t117 => upper 113 49 97 117 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t117
  have p6385 : (f 97 → f 121 → False) := fun t97 t121 => upper 113 49 97 121 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t121
  have p6598 : (f 102 → f 118 → f 120 → f 126 → False) := fun t102 t118 t120 t126 => upper 118 102 120 126 (by decide) t118 t102 t120 t126
  have p6601 : (f 86 → f 102 → f 118 → f 120 → False) := fun t86 t102 t118 t120 => upper 118 86 102 120 (by decide) t118 t86 t102 t120
  have p6602 : (f 54 → f 102 → f 118 → f 120 → False) := fun t54 t102 t118 t120 => upper 118 54 102 120 (by decide) t118 t54 t102 t120
  have p6615 : (¬f 54 → ¬f 86 → ¬f 102 → ¬f 114 → ¬f 117 → f 118 → ¬f 126 → False) := fun n54 n86 n102 n114 n117 n118 n126 => sideFive 53 21 37 49 52 61 55 (by decide +kernel) n118 n54 n86 n102 n114 n117 n126
  have p6631 : (f 103 → f 119 → f 120 → f 127 → False) := fun t103 t119 t120 t127 => upper 119 103 120 127 (by decide) t119 t103 t120 t127
  have p6632 : (f 87 → f 119 → f 120 → f 127 → False) := fun t87 t119 t120 t127 => upper 119 87 120 127 (by decide) t119 t87 t120 t127
  have p6633 : (f 55 → f 119 → f 120 → f 127 → False) := fun t55 t119 t120 t127 => upper 119 55 120 127 (by decide) t119 t55 t120 t127
  have p6700 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 118 → f 120 → ¬f 128 → False) := fun n56 n88 n104 n116 n118 n120 n128 => sideFive 55 23 39 51 53 63 54 (by decide +kernel) n120 n56 n88 n104 n116 n118 n128
  have p6701 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 119 → f 120 → ¬f 128 → False) := fun n56 n88 n104 n116 n119 n120 n128 => sideFive 55 23 39 51 54 63 53 (by decide +kernel) n120 n56 n88 n104 n116 n119 n128
  have p6706 : (¬f 88 → ¬f 104 → ¬f 116 → ¬f 118 → ¬f 119 → f 120 → ¬f 128 → False) := by
    intro n88 n104 n116 n118 n119 n120 n128
    have r := n120
    change ∃ i, (z i).2.val=55 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (55 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (55 ^^^ q.val) = true →
            q.val=23 ∨ q.val=39 ∨ q.val=51 ∨ q.val=53 ∨ q.val=54 ∨ q.val=63 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n88 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
        · exact (n116 ⟨j,t,sj⟩).elim
        · exact (n118 ⟨j,t,sj⟩).elim
        · exact (n119 ⟨j,t,sj⟩).elim
        · exact (n128 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6769 : (f 90 → f 122 → f 124 → f 126 → False) := fun t90 t122 t124 t126 => upper 122 90 124 126 (by decide) t122 t90 t124 t126
  have p6788 : (¬f 58 → ¬f 90 → ¬f 106 → ¬f 114 → ¬f 121 → f 122 → ¬f 126 → False) := fun n58 n90 n106 n114 n121 n122 n126 => sideFive 57 25 41 49 56 61 59 (by decide +kernel) n122 n58 n90 n106 n114 n121 n126
  have p6802 : (f 91 → f 123 → f 124 → f 127 → False) := fun t91 t123 t124 t127 => upper 123 91 124 127 (by decide) t123 t91 t124 t127
  have p6807 : (f 91 → f 107 → f 123 → f 124 → False) := fun t91 t107 t123 t124 => upper 123 91 107 124 (by decide) t123 t91 t107 t124
  have p6873 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → f 124 → ¬f 128 → False) := fun n60 n92 n108 n116 n122 n124 n128 => sideFive 59 27 43 51 57 63 58 (by decide +kernel) n124 n60 n92 n108 n116 n122 n128
  have p6874 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 123 → f 124 → ¬f 128 → False) := fun n60 n92 n108 n116 n123 n124 n128 => sideFive 59 27 43 51 58 63 57 (by decide +kernel) n124 n60 n92 n108 n116 n123 n128
  have p6876 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False) := fun n60 n92 n108 n122 n123 n124 n128 => sideFive 59 27 43 57 58 63 51 (by decide +kernel) n124 n60 n92 n108 n122 n123 n128
  have p6877 : (¬f 60 → ¬f 92 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False) := fun n60 n92 n116 n122 n123 n124 n128 => sideFive 59 27 51 57 58 63 43 (by decide +kernel) n124 n60 n92 n116 n122 n123 n128
  have p6916 : (¬f 61 → ¬f 93 → ¬f 109 → ¬f 117 → ¬f 121 → f 125 → ¬f 126 → False) := fun n61 n93 n109 n117 n121 n125 n126 => sideFive 60 28 44 52 56 61 62 (by decide +kernel) n125 n61 n93 n109 n117 n121 n126
  have p6948 : (f 110 → f 118 → f 122 → f 126 → False) := fun t110 t118 t122 t126 => upper 126 110 118 122 (by decide) t126 t110 t118 t122
  have p6990 : (f 111 → f 119 → f 123 → f 127 → False) := fun t111 t119 t123 t127 => upper 127 111 119 123 (by decide) t127 t111 t119 t123
  have p6991 : (f 95 → f 119 → f 123 → f 127 → False) := fun t95 t119 t123 t127 => upper 127 95 119 123 (by decide) t127 t95 t119 t123
  have p6996 : (f 95 → f 111 → f 119 → f 127 → False) := fun t95 t111 t119 t127 => upper 127 95 111 119 (by decide) t127 t95 t111 t119
  have p7003 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 123 → ¬f 125 → f 127 → ¬f 128 → False) := fun n63 n95 n111 n123 n125 n127 n128 => sideFive 62 30 46 58 60 63 54 (by decide +kernel) n127 n63 n95 n111 n123 n125 n128
  have p7012 : (f 120 → f 124 → f 127 → f 128 → False) := fun t120 t124 t127 t128 => upper 128 120 124 127 (by decide) t128 t120 t124 t127
  have p7793 : (f 10 → f 43 → f 48 → f 74 → f 107 → f 112 → False) := triple 9 42 47 (by decide +kernel)
  have p8689 : (f 12 → f 20 → f 27 → f 76 → f 84 → f 91 → False) := triple 11 19 26 (by decide +kernel)
  have p8693 : (f 12 → f 20 → f 32 → f 76 → f 84 → f 96 → False) := triple 11 19 31 (by decide +kernel)
  have p8990 : (f 12 → f 32 → f 47 → f 76 → f 96 → f 111 → False) := triple 11 31 46 (by decide +kernel)
  have p8991 : (f 12 → f 32 → f 48 → f 76 → f 96 → f 112 → False) := triple 11 31 47 (by decide +kernel)
  have p8995 : (f 12 → f 32 → f 56 → f 76 → f 96 → f 120 → False) := triple 11 31 55 (by decide +kernel)
  have p10948 : (f 20 → f 43 → f 48 → f 84 → f 107 → f 112 → False) := triple 19 42 47 (by decide +kernel)
  have p14893 : (f 32 → f 42 → f 48 → f 96 → f 106 → f 112 → False) := triple 31 41 47 (by decide +kernel)
  have p16372 : (f 42 → f 43 → f 48 → f 106 → f 107 → f 112 → False) := triple 41 42 47 (by decide +kernel)
  have p17074 : (f 5 → f 97 → False) := by
    intro hit hit2
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩ := hit
    obtain ⟨m,em,_⟩ := hit2
    exact twice 4 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17076 : (f 69 → f 97 → False) := by
    intro hit hit2
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩ := hit
    obtain ⟨m,em,_⟩ := hit2
    exact twice 4 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17139 : (f 9 → f 97 → False) := by
    intro hit hit2
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩ := hit
    obtain ⟨m,em,_⟩ := hit2
    exact twice 8 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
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
  have p17195 : (f 17 → f 97 → False) := by
    intro hit hit2
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩ := hit
    obtain ⟨m,em,_⟩ := hit2
    exact twice 16 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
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
  have p17322 : (¬f 62 → f 97 → ¬f 126 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 61 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 61 (by decide) lo hi)
  have p18043 : (¬f 2 → ¬f 66 → ¬(1 ∉ w) → False) := fun a b n => n (absent 1 (by decide) a b)
  have p18045 : (1 ∉ w) → ¬c 1 1 → False := fun u h => h (advance 0 0 (by decide) u (Nat.zero_le _))
  have p18064 : (¬f 3 → ¬f 67 → ¬(2 ∉ w) → False) := fun a b n => n (absent 2 (by decide) a b)
  have p18065 : (c 1 1 → ¬c 2 1 → False) := fun u h => h (stay 1 1 (by decide) u)
  have p18066 : ((2 ∉ w) → ¬c 2 1 → False) := fun u h => h (advance 1 0 (by decide) u (Nat.zero_le _))
  have p18085 : (¬f 5 → ¬f 69 → ¬(4 ∉ w) → False) := fun a b n => n (absent 4 (by decide) a b)
  have p18089 : ((4 ∉ w) → c 2 1 → ¬c 3 2 → False) := fun m u h => h (advance 2 1 (by decide) m u)
  have p18109 : (c 3 2 → ¬c 4 2 → False) := fun u h => h (stay 3 2 (by decide) u)
  have p18127 : (¬f 9 → ¬f 73 → ¬(8 ∉ w) → False) := fun a b n => n (absent 8 (by decide) a b)
  have p18133 : ((8 ∉ w) → c 4 2 → ¬c 5 3 → False) := fun m u h => h (advance 4 2 (by decide) m u)
  have p18153 : (c 5 3 → ¬c 6 3 → False) := fun u h => h (stay 5 3 (by decide) u)
  have p18169 : (¬f 14 → ¬f 78 → ¬(13 ∉ w) → False) := fun a b n => n (absent 13 (by decide) a b)
  have p18177 : ((13 ∉ w) → c 6 3 → ¬c 7 4 → False) := fun m u h => h (advance 6 3 (by decide) m u)
  have p18197 : (c 7 4 → ¬c 8 4 → False) := fun u h => h (stay 7 4 (by decide) u)
  have p18211 : (¬f 17 → ¬f 81 → ¬(16 ∉ w) → False) := fun a b n => n (absent 16 (by decide) a b)
  have p18221 : ((16 ∉ w) → c 8 4 → ¬c 9 5 → False) := fun m u h => h (advance 8 4 (by decide) m u)
  have p18241 : (c 9 5 → ¬c 10 5 → False) := fun u h => h (stay 9 5 (by decide) u)
  have p18262 : (c 10 5 → ¬c 11 5 → False) := fun u h => h (stay 10 5 (by decide) u)
  have p18283 : (c 11 5 → ¬c 12 5 → False) := fun u h => h (stay 11 5 (by decide) u)
  have p18304 : (c 12 5 → ¬c 13 5 → False) := fun u h => h (stay 12 5 (by decide) u)
  have p18325 : (c 13 5 → ¬c 14 5 → False) := fun u h => h (stay 13 5 (by decide) u)
  have p18337 : (¬f 29 → ¬f 93 → ¬(28 ∉ w) → False) := fun a b n => n (absent 28 (by decide) a b)
  have p18349 : ((28 ∉ w) → c 14 5 → ¬c 15 6 → False) := fun m u h => h (advance 14 5 (by decide) m u)
  have p18369 : (c 15 6 → ¬c 16 6 → False) := fun u h => h (stay 15 6 (by decide) u)
  have p18390 : (c 16 6 → ¬c 17 6 → False) := fun u h => h (stay 16 6 (by decide) u)
  have p18411 : (c 17 6 → ¬c 18 6 → False) := fun u h => h (stay 17 6 (by decide) u)
  have p18432 : (c 18 6 → ¬c 19 6 → False) := fun u h => h (stay 18 6 (by decide) u)
  have p18453 : (c 19 6 → ¬c 20 6 → False) := fun u h => h (stay 19 6 (by decide) u)
  have p18474 : (c 20 6 → ¬c 21 6 → False) := fun u h => h (stay 20 6 (by decide) u)
  have p18495 : (c 21 6 → ¬c 22 6 → False) := fun u h => h (stay 21 6 (by decide) u)
  have p18505 : (¬f 45 → ¬f 109 → ¬(44 ∉ w) → False) := fun a b n => n (absent 44 (by decide) a b)
  have p18519 : ((44 ∉ w) → c 22 6 → ¬c 23 7 → False) := fun m u h => h (advance 22 6 (by decide) m u)
  have p18539 : (c 23 7 → ¬c 24 7 → False) := fun u h => h (stay 23 7 (by decide) u)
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
  have p602936 : (¬f 4 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 88 → f 97 → ¬f 98 → ¬f 99 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → f 140 → False) := by
    intro h4 h35 h36 h40 h42 h43 h44 h64 h88 h97 h98 h99 h104 h112 h116 h120 h124 h127 h140
    have h131 : ¬f 131 := fun tmp => p682 tmp h140
    have h136 : ¬f 136 := fun tmp => p684 tmp h140
    have h148 : ¬f 148 := fun tmp => p1144 h140 tmp
    have h150 : ¬f 150 := fun tmp => p1263 h140 tmp
    have h151 : ¬f 151 := fun tmp => p1321 h140 tmp
    have h154 : ¬f 154 := fun tmp => p1500 h140 tmp
    have h155 : ¬f 155 := fun tmp => p1560 h140 tmp
    have h160 : ¬f 160 := fun tmp => p1855 h140 tmp
    have h164 : ¬f 164 := fun tmp => p2128 h140 tmp
    have h167 : ¬f 167 := fun tmp => p2329 h140 tmp
    have h170 : ¬f 170 := fun tmp => p2532 h140 tmp
    have h171 : ¬f 171 := fun tmp => p2600 h140 tmp
    have h190 : ¬f 190 := fun tmp => p3949 h140 tmp
    have h66 : ¬f 66 := fun tmp => p4135 tmp h97
    have h67 : ¬f 67 := fun tmp => p4145 tmp h97
    have h101 : ¬f 101 := fun tmp => p5653 h97 tmp
    have h33 : ¬f 33 := fun tmp => p5659 tmp h97
    have h114 : ¬f 114 := fun tmp => p6366 h97 tmp
    have h115 : ¬f 115 := fun tmp => p6376 h97 tmp
    have h117 : ¬f 117 := fun tmp => p6382 h97 tmp
    have h121 : ¬f 121 := fun tmp => p6385 h97 tmp
    have h128 : ¬f 128 := fun tmp => p7012 h120 h124 h127 tmp
    have h5 : ¬f 5 := fun tmp => p17074 tmp h97
    have h69 : ¬f 69 := fun tmp => p17076 tmp h97
    have h9 : ¬f 9 := fun tmp => p17139 tmp h97
    have h73 : ¬f 73 := fun tmp => p17141 tmp h97
    have h17 : ¬f 17 := fun tmp => p17195 tmp h97
    have h81 : ¬f 81 := fun tmp => p17197 tmp h97
    have h261 : (4 ∉ w) := Classical.byContradiction (fun tmp => p18085 h5 h69 tmp)
    have h265 : (8 ∉ w) := Classical.byContradiction (fun tmp => p18127 h9 h73 tmp)
    have h273 : (16 ∉ w) := Classical.byContradiction (fun tmp => p18211 h17 h81 tmp)
    have h980 : ¬c 32 10 := fun tmp => p18715 tmp
    have h970 : ¬c 31 10 := fun tmp => p18713 tmp h980
    have h960 : ¬c 30 10 := fun tmp => p18692 tmp h970
    have h950 : ¬c 29 10 := fun tmp => p18671 tmp h960
    have h940 : ¬c 28 10 := fun tmp => p18650 tmp h950
    have h930 : ¬c 27 10 := fun tmp => p18629 tmp h940
    have q13 : f 2 → f 3 → False := fun u2 u3 => p13 u2 u3
    have q50 : ¬f 2 → ¬f 3 → ¬f 129 → False := fun u2 u3 u129 => p50 u2 u3 h5 h9 h17 h33 u129
    have q165 : f 3 → ¬f 7 → ¬f 11 → ¬f 19 → False := fun u3 u7 u11 u19 => p165 u3 h4 u7 u11 u19 h35 h67 h131
    have q316 : f 2 → f 6 → f 38 → False := fun u2 u6 u38 => p316 u2 u6 u38
    have q318 : f 6 → f 14 → f 22 → False := fun u6 u14 u22 => p318 u6 u14 u22
    have q319 : f 6 → f 14 → f 38 → False := fun u6 u14 u38 => p319 u6 u14 u38
    have q321 : f 6 → f 22 → f 38 → False := fun u6 u22 u38 => p321 u6 u22 u38
    have q344 : f 6 → f 70 → False := fun u6 u70 => p344 u6 u70
    have q365 : f 7 → f 23 → f 39 → False := fun u7 u23 u39 => p365 u7 u23 u39
    have q398 : f 7 → f 71 → False := fun u7 u71 => p398 u7 u71
    have q412 : f 6 → f 7 → False := fun u6 u7 => p412 u6 u7
    have q440 : f 16 → f 24 → False := fun u16 u24 => p440 u16 u24
    have q449 : ¬f 6 → ¬f 7 → ¬f 16 → ¬f 24 → False := fun u6 u7 u16 u24 => p449 h4 u6 u7 u16 u24 h40 h136
    have q452 : f 16 → f 80 → False := fun u16 u80 => p452 u16 u80
    have q542 : f 10 → f 12 → f 26 → False := fun u10 u12 u26 => p542 u10 u12 u26 h42
    have q554 : f 10 → f 26 → f 74 → False := fun u10 u26 u74 => p554 u10 u26 h42 u74
    have q586 : f 3 → f 11 → f 12 → False := fun u3 u11 u12 => p586 u3 u11 u12 h43
    have q588 : f 11 → f 12 → f 27 → False := fun u11 u12 u27 => p588 u11 u12 u27 h43
    have q590 : f 11 → f 12 → f 75 → False := fun u11 u12 u75 => p590 u11 u12 h43 u75
    have q610 : f 11 → f 27 → f 75 → False := fun u11 u27 u75 => p610 u11 u27 h43 u75
    have q727 : ¬f 14 → ¬f 15 → ¬f 29 → ¬f 45 → ¬f 141 → False := fun u14 u15 u29 u45 u141 => p727 h5 h9 u14 u15 u29 u45 u141
    have q734 : f 15 → f 79 → False := fun u15 u79 => p734 u15 u79
    have q738 : f 129 → f 141 → False := fun u129 u141 => p738 u129 u141
    have q878 : f 12 → f 16 → f 32 → False := fun u12 u16 u32 => p878 u12 u16 u32
    have q879 : f 12 → f 16 → f 48 → False := fun u12 u16 u48 => p879 u12 u16 u48
    have q884 : f 16 → f 32 → f 48 → False := fun u16 u32 u48 => p884 u16 u32 u48
    have q985 : f 18 → f 20 → f 22 → f 26 → False := fun u18 u20 u22 u26 => p985 u18 u20 u22 u26
    have q989 : f 2 → f 18 → f 20 → f 26 → False := fun u2 u18 u20 u26 => p989 u2 u18 u20 u26
    have q990 : f 18 → f 20 → f 26 → f 50 → False := fun u18 u20 u26 u50 => p990 u18 u20 u26 u50
    have q997 : f 18 → f 22 → f 26 → f 82 → False := fun u18 u22 u26 u82 => p997 u18 u22 u26 u82
    have q1035 : f 19 → f 20 → f 23 → f 27 → False := fun u19 u20 u23 u27 => p1035 u19 u20 u23 u27
    have q1036 : f 3 → f 19 → f 20 → f 23 → False := fun u3 u19 u20 u23 => p1036 u3 u19 u20 u23
    have q1037 : f 19 → f 20 → f 23 → f 51 → False := fun u19 u20 u23 u51 => p1037 u19 u20 u23 u51
    have q1038 : f 19 → f 20 → f 23 → f 83 → False := fun u19 u20 u23 u83 => p1038 u19 u20 u23 u83
    have q1055 : f 3 → f 19 → f 23 → f 27 → False := fun u3 u19 u23 u27 => p1055 u3 u19 u23 u27
    have q1056 : f 19 → f 23 → f 27 → f 51 → False := fun u19 u23 u27 u51 => p1056 u19 u23 u27 u51
    have q1057 : f 19 → f 23 → f 27 → f 83 → False := fun u19 u23 u27 u83 => p1057 u19 u23 u27 u83
    have q1094 : f 18 → f 19 → f 20 → f 52 → False := fun u18 u19 u20 u52 => p1094 u18 u19 u20 u52
    have q1127 : ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → False := fun u19 u20 u24 u28 u52 u84 => p1127 h4 u19 u20 u24 u28 u52 u84 h148
    have q1132 : ¬f 18 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → False := fun u18 u19 u20 u24 u28 u52 => p1132 h4 u18 u19 u20 u24 u28 u52 h148
    have q1149 : f 21 → f 22 → f 23 → f 29 → False := fun u21 u22 u23 u29 => p1149 u21 u22 u23 u29
    have q1151 : f 21 → f 22 → f 23 → f 53 → False := fun u21 u22 u23 u53 => p1151 u21 u22 u23 u53
    have q1245 : ¬f 6 → ¬f 18 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → False := fun u6 u18 u22 u24 u30 u54 u86 => p1245 u6 u18 u22 u24 u30 u54 u86 h150
    have q1247 : ¬f 6 → ¬f 21 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → False := fun u6 u21 u22 u24 u30 u54 u86 => p1247 u6 u21 u22 u24 u30 u54 u86 h150
    have q1304 : ¬f 7 → ¬f 19 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → False := fun u7 u19 u23 u24 u31 u55 u87 => p1304 u7 u19 u23 u24 u31 u55 u87 h151
    have q1305 : ¬f 7 → ¬f 21 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → False := fun u7 u21 u23 u24 u31 u55 u87 => p1305 u7 u21 u23 u24 u31 u55 u87 h151
    have q1306 : ¬f 7 → ¬f 19 → ¬f 21 → f 23 → ¬f 24 → ¬f 55 → ¬f 87 → False := fun u7 u19 u21 u23 u24 u55 u87 => p1306 u7 u19 u21 u23 u24 u55 u87 h151
    have q1329 : f 22 → f 23 → f 24 → False := fun u22 u23 u24 => p1329 u22 u23 u24
    have q1333 : f 20 → f 23 → f 24 → False := fun u20 u23 u24 => p1333 u20 u23 u24
    have q1336 : f 23 → f 24 → f 32 → False := fun u23 u24 u32 => p1336 u23 u24 u32
    have q1482 : ¬f 10 → ¬f 18 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → False := fun u10 u18 u26 u28 u30 u58 u90 => p1482 u10 u18 u26 u28 u30 u58 u90 h154
    have q1485 : ¬f 10 → ¬f 25 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → False := fun u10 u25 u26 u28 u30 u58 u90 => p1485 u10 u25 u26 u28 u30 u58 u90 h154
    have q1543 : ¬f 11 → ¬f 19 → f 27 → ¬f 28 → ¬f 31 → ¬f 59 → ¬f 91 → False := fun u11 u19 u27 u28 u31 u59 u91 => p1543 u11 u19 u27 u28 u31 u59 u91 h155
    have q1569 : f 20 → f 26 → f 27 → f 28 → False := fun u20 u26 u27 u28 => p1569 u20 u26 u27 u28
    have q1574 : f 12 → f 27 → f 28 → f 32 → False := fun u12 u27 u28 u32 => p1574 u12 u27 u28 u32
    have q1577 : f 12 → f 20 → f 27 → f 28 → False := fun u12 u20 u27 u28 => p1577 u12 u20 u27 u28
    have q1578 : f 20 → f 27 → f 28 → f 60 → False := fun u20 u27 u28 u60 => p1578 u20 u27 u28 u60
    have q1580 : f 12 → f 27 → f 28 → f 60 → False := fun u12 u27 u28 u60 => p1580 u12 u27 u28 u60
    have q1584 : f 12 → f 26 → f 28 → f 32 → False := fun u12 u26 u28 u32 => p1584 u12 u26 u28 u32
    have q1593 : f 12 → f 20 → f 28 → f 32 → False := fun u12 u20 u28 u32 => p1593 u12 u20 u28 u32
    have q1597 : f 12 → f 28 → f 32 → f 92 → False := fun u12 u28 u32 u92 => p1597 u12 u28 u32 u92
    have q1705 : f 26 → f 30 → f 32 → f 62 → False := fun u26 u30 u32 u62 => p1705 u26 u30 u32 u62
    have q1714 : f 22 → f 26 → f 30 → f 62 → False := fun u22 u26 u30 u62 => p1714 u22 u26 u30 u62
    have q1718 : f 26 → f 30 → f 62 → f 94 → False := fun u26 u30 u62 u94 => p1718 u26 u30 u62 u94
    have q1730 : f 30 → f 32 → f 62 → False := fun u30 u32 u62 => p1730 u30 u32 u62 h64
    have q1748 : f 23 → f 29 → f 31 → f 32 → False := fun u23 u29 u31 u32 => p1748 u23 u29 u31 u32
    have q1752 : f 23 → f 27 → f 31 → f 32 → False := fun u23 u27 u31 u32 => p1752 u23 u27 u31 u32
    have q1756 : f 15 → f 23 → f 31 → f 32 → False := fun u15 u23 u31 u32 => p1756 u15 u23 u31 u32
    have q1758 : f 23 → f 31 → f 32 → f 95 → False := fun u23 u31 u32 u95 => p1758 u23 u31 u32 u95
    have q1814 : f 28 → f 31 → f 32 → False := fun u28 u31 u32 => p1814 u28 u31 u32 h64
    have q1821 : f 31 → f 32 → f 96 → False := fun u31 u32 u96 => p1821 u31 u32 h64 u96
    have q1840 : f 24 → f 32 → f 96 → False := fun u24 u32 u96 => p1840 u24 u32 h64 u96
    have q1847 : ¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 96 → False := fun u16 u24 u28 u30 u31 u32 u96 => p1847 u16 u24 u28 u30 u31 u32 u96 h160
    have q1953 : f 34 → f 38 → False := fun u34 u38 => p1953 u34 h36 u38 h42
    have q1957 : f 34 → f 50 → False := fun u34 u50 => p1957 u34 h36 h42 u50
    have q1958 : f 2 → f 34 → False := fun u2 u34 => p1958 u2 u34 h36 h42
    have q2110 : ¬f 34 → ¬f 52 → ¬f 100 → False := fun u34 u52 u100 => p2110 h4 u34 h36 h40 h44 u52 u100 h164
    have q2111 : ¬f 52 → ¬f 100 → False := fun u52 u100 => p2111 h4 h35 h36 h40 h44 u52 u100 h164
    have q2114 : ¬f 34 → ¬f 100 → False := fun u34 u100 => p2114 h4 u34 h35 h36 h40 h44 u100 h164
    have q2115 : ¬f 34 → ¬f 52 → ¬f 100 → False := fun u34 u52 u100 => p2115 u34 h35 h36 h40 h44 u52 u100 h164
    have q2116 : ¬f 34 → ¬f 52 → False := fun u34 u52 => p2116 h4 u34 h35 h36 h40 h44 u52 h164
    have q2176 : f 37 → ¬f 38 → ¬f 45 → ¬f 53 → ¬f 165 → False := fun u37 u38 u45 u53 u165 => p2176 h5 h33 u37 u38 u45 u53 h101 u165
    have q2198 : f 141 → f 165 → False := fun u141 u165 => p2198 u141 u165
    have q2312 : ¬f 7 → f 39 → ¬f 47 → ¬f 55 → ¬f 103 → False := fun u7 u39 u47 u55 u103 => p2312 u7 h35 u39 h40 u47 u55 u103 h167
    have q2314 : ¬f 7 → ¬f 37 → f 39 → ¬f 55 → ¬f 103 → False := fun u7 u37 u39 u55 u103 => p2314 u7 h35 u37 u39 h40 u55 u103 h167
    have q2409 : f 41 → f 57 → False := fun u41 u57 => p2409 u41 h42 h43 u57
    have q2514 : ¬f 10 → ¬f 34 → ¬f 46 → ¬f 58 → ¬f 106 → False := fun u10 u34 u46 u58 u106 => p2514 u10 u34 h42 h44 u46 u58 u106 h170
    have q2584 : ¬f 11 → ¬f 41 → ¬f 59 → ¬f 107 → False := fun u11 u41 u59 u107 => p2584 u11 h35 u41 h43 h44 u59 u107 h171
    have q2777 : f 38 → f 46 → f 62 → False := fun u38 u46 u62 => p2777 u38 h42 u46 u62
    have q2781 : f 46 → f 62 → f 110 → False := fun u46 u62 u110 => p2781 h42 u46 u62 u110
    have q2824 : f 39 → f 47 → f 48 → False := fun u39 u47 u48 => p2824 u39 h43 u47 u48
    have q2834 : f 39 → f 45 → f 47 → False := fun u39 u45 u47 => p2834 u39 h43 u45 u47
    have q2845 : f 15 → f 39 → f 47 → False := fun u15 u39 u47 => p2845 u15 u39 h43 u47
    have q2957 : f 50 → f 51 → False := fun u50 u51 => p2957 u50 u51
    have q2961 : f 50 → f 53 → False := fun u50 u53 => p2961 u50 u53
    have q2964 : f 50 → f 57 → False := fun u50 u57 => p2964 u50 u57
    have q2971 : f 51 → f 53 → False := fun u51 u53 => p2971 u51 u53
    have q2974 : f 51 → f 57 → False := fun u51 u57 => p2974 u51 u57
    have q2980 : f 53 → f 57 → False := fun u53 u57 => p2980 u53 u57
    have q2994 : ¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → ¬f 177 → False := fun u50 u51 u53 u57 u177 => p2994 h17 h33 u50 u51 u53 u57 u177
    have q3005 : f 129 → f 177 → False := fun u129 u177 => p3005 u129 u177
    have q3032 : f 18 → f 50 → f 52 → False := fun u18 u50 u52 => p3032 u18 u50 u52
    have q3104 : f 19 → f 51 → f 52 → False := fun u19 u51 u52 => p3104 u19 u51 u52
    have q3199 : f 52 → f 56 → f 60 → False := fun u52 u56 u60 => p3199 h36 u52 u56 u60
    have q3202 : f 20 → f 52 → f 56 → False := fun u20 u52 u56 => p3202 u20 h36 u52 u56
    have q3205 : f 20 → f 52 → f 60 → False := fun u20 u52 u60 => p3205 u20 h36 u52 u60
    have q3213 : ¬f 20 → ¬f 50 → ¬f 51 → f 52 → ¬f 56 → ¬f 60 → ¬f 180 → False := fun u20 u50 u51 u52 u56 u60 u180 => p3213 u20 u50 u51 u52 u56 u60 h116 u180
    have q3243 : f 177 → f 180 → False := fun u177 u180 => p3243 u177 u180
    have q3269 : f 37 → f 53 → f 61 → False := fun u37 u53 u61 => p3269 u37 u53 u61
    have q3272 : f 21 → f 37 → f 53 → False := fun u21 u37 u53 => p3272 u21 u37 u53
    have q3350 : f 38 → f 54 → f 62 → f 118 → False := fun u38 u54 u62 u118 => p3350 u38 u54 u62 u118
    have q3401 : f 23 → f 39 → f 55 → f 56 → False := fun u23 u39 u55 u56 => p3401 u23 u39 u55 u56
    have q3423 : f 23 → f 39 → f 55 → f 119 → False := fun u23 u39 u55 u119 => p3423 u23 u39 u55 u119
    have q3488 : f 52 → f 56 → False := fun u52 u56 => p3488 u52 u56 h64 h120
    have q3557 : f 25 → f 57 → f 61 → False := fun u25 u57 u61 => p3557 u25 u57 u61
    have q3629 : f 26 → f 58 → f 60 → False := fun u26 u58 u60 => p3629 u26 h42 u58 u60
    have q3635 : f 26 → f 58 → f 62 → False := fun u26 u58 u62 => p3635 u26 h42 u58 u62
    have q3636 : f 58 → f 62 → f 122 → False := fun u58 u62 u122 => p3636 h42 u58 u62 u122
    have q3692 : f 27 → f 59 → f 60 → False := fun u27 u59 u60 => p3692 u27 h43 u59 u60
    have q3702 : f 27 → f 57 → f 59 → False := fun u27 u57 u59 => p3702 u27 h43 u57 u59
    have q3714 : f 27 → f 59 → f 123 → False := fun u27 u59 u123 => p3714 u27 h43 u59 u123
    have q3837 : f 53 → f 61 → f 62 → f 125 → False := fun u53 u61 u62 u125 => p3837 u53 u61 u62 u125
    have q3839 : f 45 → f 61 → f 62 → f 125 → False := fun u45 u61 u62 u125 => p3839 u45 u61 u62 u125
    have q3840 : f 29 → f 61 → f 62 → f 125 → False := fun u29 u61 u62 u125 => p3840 u29 u61 u62 u125
    have q3937 : ¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → ¬f 61 → f 62 → ¬f 126 → False := fun u30 u46 u54 u58 u61 u62 u126 => p3937 u30 u46 u54 u58 u61 u62 u126 h190
    have q4051 : f 32 → f 62 → f 63 → False := fun u32 u62 u63 => p4051 u32 u62 u63 h64
    have q4064 : f 48 → f 60 → f 62 → False := fun u48 u60 u62 => p4064 u48 u60 u62 h64
    have q4065 : f 32 → f 60 → f 62 → False := fun u32 u60 u62 => p4065 u32 u60 u62 h64
    have q4067 : f 48 → f 56 → f 62 → False := fun u48 u56 u62 => p4067 u48 u56 u62 h64
    have q4068 : f 32 → f 56 → f 62 → False := fun u32 u56 u62 => p4068 u32 u56 u62 h64
    have q4070 : f 32 → f 48 → f 62 → False := fun u32 u48 u62 => p4070 u32 u48 u62 h64
    have q4079 : f 32 → f 48 → f 56 → False := fun u32 u48 u56 => p4079 u32 u48 u56 h64
    have q4307 : f 68 → f 76 → f 84 → False := fun u68 u76 u84 => p4307 u68 u76 u84
    have q4308 : f 68 → f 76 → f 100 → False := fun u68 u76 u100 => p4308 u68 u76 u100
    have q4310 : f 68 → f 84 → f 100 → False := fun u68 u84 u100 => p4310 u68 u84 u100
    have q4402 : f 70 → f 78 → f 102 → False := fun u70 u78 u102 => p4402 u70 u78 u102
    have q4404 : f 70 → f 86 → f 102 → False := fun u70 u86 u102 => p4404 u70 u86 u102
    have q4496 : f 68 → f 70 → False := fun u68 u70 => p4496 u68 u70
    have q4505 : f 68 → f 80 → False := fun u68 u80 => p4505 u68 u80
    have q4598 : f 10 → f 74 → f 76 → f 90 → False := fun u10 u74 u76 u90 => p4598 u10 u74 u76 u90
    have q4611 : ¬f 10 → f 74 → ¬f 78 → ¬f 90 → ¬f 106 → False := fun u10 u74 u78 u90 u106 => p4611 u10 h66 h73 u74 u78 u90 u106
    have q4658 : ¬f 11 → f 75 → ¬f 79 → ¬f 91 → ¬f 107 → False := fun u11 u75 u79 u91 u107 => p4658 u11 h67 h73 u75 u79 u91 u107
    have q4662 : ¬f 11 → f 75 → ¬f 76 → ¬f 79 → ¬f 107 → False := fun u11 u75 u76 u79 u107 => p4662 u11 h67 h73 u75 u76 u79 u107
    have q4706 : ¬f 12 → ¬f 68 → ¬f 74 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False := fun u12 u68 u74 u76 u80 u92 u108 => p4706 u12 u68 u74 u76 u80 u92 u108
    have q4707 : ¬f 12 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False := fun u12 u68 u75 u76 u80 u92 u108 => p4707 u12 u68 u75 u76 u80 u92 u108
    have q4709 : ¬f 12 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False := fun u12 u74 u75 u76 u80 u92 u108 => p4709 u12 u74 u75 u76 u80 u92 u108
    have q4712 : ¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False := fun u68 u74 u75 u76 u80 u92 u108 => p4712 u68 u74 u75 u76 u80 u92 u108
    have q4739 : f 79 → f 93 → False := fun u79 u93 => p4739 u79 u93
    have q4740 : f 79 → f 109 → False := fun u79 u109 => p4740 u79 u109
    have q4757 : ¬f 78 → ¬f 79 → ¬f 93 → ¬f 109 → False := fun u78 u79 u93 u109 => p4757 h69 h73 u78 u79 u93 u109
    have q4770 : f 74 → f 78 → f 94 → False := fun u74 u78 u94 => p4770 u74 u78 u94
    have q4771 : f 74 → f 78 → f 110 → False := fun u74 u78 u110 => p4771 u74 u78 u110
    have q4773 : f 70 → f 78 → f 94 → False := fun u70 u78 u94 => p4773 u70 u78 u94
    have q4776 : f 78 → f 94 → f 110 → False := fun u78 u94 u110 => p4776 u78 u94 u110
    have q4825 : f 75 → f 79 → f 95 → False := fun u75 u79 u95 => p4825 u75 u79 u95
    have q4826 : f 75 → f 79 → f 111 → False := fun u75 u79 u111 => p4826 u75 u79 u111
    have q4831 : f 79 → f 95 → f 111 → False := fun u79 u95 u111 => p4831 u79 u95 u111
    have q4879 : f 76 → f 80 → f 96 → False := fun u76 u80 u96 => p4879 u76 u80 u96
    have q4880 : f 76 → f 80 → False := fun u76 u80 => p4880 u76 u80 h112
    have q4885 : f 80 → f 96 → False := fun u80 u96 => p4885 u80 u96 h112
    have q4970 : f 18 → f 82 → f 84 → f 90 → False := fun u18 u82 u84 u90 => p4970 u18 u82 u84 u90
    have q4985 : ¬f 18 → f 82 → ¬f 86 → ¬f 90 → False := fun u18 u82 u86 u90 => p4985 u18 h66 h81 u82 u86 u90 h114
    have q5005 : f 19 → f 83 → f 84 → f 87 → False := fun u19 u83 u84 u87 => p5005 u19 u83 u84 u87
    have q5008 : f 19 → f 83 → f 84 → f 91 → False := fun u19 u83 u84 u91 => p5008 u19 u83 u84 u91
    have q5032 : ¬f 19 → f 83 → ¬f 87 → ¬f 91 → False := fun u19 u83 u87 u91 => p5032 u19 h67 h81 u83 u87 u91 h115
    have q5047 : f 68 → f 82 → f 83 → f 84 → False := fun u68 u82 u83 u84 => p5047 u68 u82 u83 u84
    have q5080 : ¬f 20 → ¬f 68 → ¬f 82 → f 84 → ¬f 92 → False := fun u20 u68 u82 u84 u92 => p5080 u20 u68 u82 u84 h88 u92 h116
    have q5081 : ¬f 20 → ¬f 68 → ¬f 83 → f 84 → ¬f 92 → False := fun u20 u68 u83 u84 u92 => p5081 u20 u68 u83 u84 h88 u92 h116
    have q5084 : ¬f 20 → ¬f 82 → ¬f 83 → f 84 → ¬f 92 → False := fun u20 u82 u83 u84 u92 => p5084 u20 u82 u83 u84 h88 u92 h116
    have q5085 : ¬f 20 → ¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 92 → False := fun u20 u68 u82 u83 u84 u92 => p5085 u20 u68 u82 u83 u84 h88 u92
    have q5164 : f 82 → f 86 → f 94 → f 118 → False := fun u82 u86 u94 u118 => p5164 u82 u86 u94 u118
    have q5209 : f 83 → f 87 → f 95 → f 119 → False := fun u83 u87 u95 u119 => p5209 u83 u87 u95 u119
    have q5271 : f 89 → f 90 → f 91 → f 93 → False := fun u89 u90 u91 u93 => p5271 u89 u90 u91 u93
    have q5329 : f 82 → f 89 → f 90 → f 122 → False := fun u82 u89 u90 u122 => p5329 u82 u89 u90 u122
    have q5344 : f 74 → f 82 → f 90 → f 94 → False := fun u74 u82 u90 u94 => p5344 u74 u82 u90 u94
    have q5347 : f 74 → f 90 → f 94 → f 122 → False := fun u74 u90 u94 u122 => p5347 u74 u90 u94 u122
    have q5350 : f 74 → f 82 → f 90 → f 122 → False := fun u74 u82 u90 u122 => p5350 u74 u82 u90 u122
    have q5389 : f 75 → f 83 → f 91 → f 95 → False := fun u75 u83 u91 u95 => p5389 u75 u83 u91 u95
    have q5393 : f 27 → f 75 → f 91 → f 95 → False := fun u27 u75 u91 u95 => p5393 u27 u75 u91 u95
    have q5400 : ¬f 27 → ¬f 75 → ¬f 83 → f 91 → ¬f 92 → ¬f 95 → ¬f 123 → False := fun u27 u75 u83 u91 u92 u95 u123 => p5400 u27 u75 u83 u91 u92 u95 u123
    have q5402 : ¬f 27 → ¬f 75 → ¬f 89 → f 91 → ¬f 92 → ¬f 95 → ¬f 123 → False := fun u27 u75 u89 u91 u92 u95 u123 => p5402 u27 u75 u89 u91 u92 u95 u123
    have q5412 : f 90 → f 91 → f 92 → False := fun u90 u91 u92 => p5412 u90 u91 u92 h124
    have q5414 : f 84 → f 91 → f 92 → f 96 → False := fun u84 u91 u92 u96 => p5414 u84 u91 u92 u96
    have q5419 : f 84 → f 91 → f 92 → False := fun u84 u91 u92 => p5419 u84 u91 u92 h124
    have q5426 : f 90 → f 92 → f 96 → False := fun u90 u92 u96 => p5426 u90 u92 u96 h124
    have q5434 : f 76 → f 84 → f 92 → f 96 → False := fun u76 u84 u92 u96 => p5434 u76 u84 u92 u96
    have q5435 : f 84 → f 92 → f 96 → False := fun u84 u92 u96 => p5435 u84 u92 u96 h124
    have q5437 : f 76 → f 92 → f 96 → False := fun u76 u92 u96 => p5437 u76 u92 u96 h124
    have q5439 : f 28 → f 92 → f 96 → False := fun u28 u92 u96 => p5439 u28 u92 u96 h124
    have q5440 : f 76 → f 84 → f 92 → False := fun u76 u84 u92 => p5440 u76 u84 u92 h124
    have q5454 : f 93 → f 94 → f 95 → False := fun u93 u94 u95 => p5454 u93 u94 u95
    have q5497 : f 90 → f 93 → f 94 → f 96 → False := fun u90 u93 u94 u96 => p5497 u90 u93 u94 u96
    have q5512 : f 86 → f 90 → f 94 → f 96 → False := fun u86 u90 u94 u96 => p5512 u86 u90 u94 u96
    have q5513 : f 78 → f 90 → f 94 → f 96 → False := fun u78 u90 u94 u96 => p5513 u78 u90 u94 u96
    have q5514 : f 90 → f 94 → f 96 → f 126 → False := fun u90 u94 u96 u126 => p5514 u90 u94 u96 u126
    have q5517 : f 86 → f 94 → f 96 → f 126 → False := fun u86 u94 u96 u126 => p5517 u86 u94 u96 u126
    have q5521 : f 30 → f 94 → f 96 → f 126 → False := fun u30 u94 u96 u126 => p5521 u30 u94 u96 u126
    have q5533 : ¬f 30 → ¬f 78 → ¬f 86 → ¬f 90 → ¬f 93 → f 94 → ¬f 126 → False := fun u30 u78 u86 u90 u93 u94 u126 => p5533 u30 u78 u86 u90 u93 u94 u126
    have q5543 : f 93 → f 95 → f 96 → False := fun u93 u95 u96 => p5543 u93 u95 u96 h127
    have q5547 : f 91 → f 95 → f 96 → False := fun u91 u95 u96 => p5547 u91 u95 u96 h127
    have q5550 : f 87 → f 95 → f 96 → False := fun u87 u95 u96 => p5550 u87 u95 u96 h127
    have q5552 : f 79 → f 95 → f 96 → False := fun u79 u95 u96 => p5552 u79 u95 u96 h127
    have q5554 : f 31 → f 95 → f 96 → False := fun u31 u95 u96 => p5554 u31 u95 u96 h127
    have q5557 : f 91 → f 93 → f 95 → False := fun u91 u93 u95 => p5557 u91 u93 u95 h127
    have q5568 : f 79 → f 91 → f 95 → False := fun u79 u91 u95 => p5568 u79 u91 u95 h127
    have q5570 : f 31 → f 91 → f 95 → False := fun u31 u91 u95 => p5570 u31 u91 u95 h127
    have q5618 : ¬f 32 → ¬f 80 → ¬f 92 → ¬f 94 → f 96 → False := fun u32 u80 u92 u94 u96 => p5618 u32 u80 h88 u92 u94 u96 h128
    have q5619 : ¬f 32 → ¬f 80 → ¬f 92 → ¬f 95 → f 96 → False := fun u32 u80 u92 u95 u96 => p5619 u32 u80 h88 u92 u95 u96 h128
    have q5624 : ¬f 80 → ¬f 92 → ¬f 94 → ¬f 95 → f 96 → False := fun u80 u92 u94 u95 u96 => p5624 u80 h88 u92 u94 u95 u96 h128
    have q5814 : ¬f 68 → f 100 → ¬f 108 → False := fun u68 u100 u108 => p5814 u68 h98 h99 u100 h104 u108 h116
    have q5904 : ¬f 38 → ¬f 70 → f 102 → ¬f 118 → False := fun u38 u70 u102 u118 => p5904 u38 u70 h98 h101 u102 h104 u118
    have q5905 : ¬f 38 → ¬f 70 → f 102 → ¬f 110 → False := fun u38 u70 u102 u110 => p5905 u38 u70 h98 h101 u102 h104 u110
    have q5906 : ¬f 38 → f 102 → ¬f 110 → ¬f 118 → False := fun u38 u102 u110 u118 => p5906 u38 h98 h101 u102 h104 u110 u118
    have q5949 : ¬f 39 → ¬f 71 → f 103 → ¬f 119 → False := fun u39 u71 u103 u119 => p5949 u39 u71 h99 h101 u103 h104 u119
    have q5951 : ¬f 39 → f 103 → ¬f 111 → ¬f 119 → False := fun u39 u103 u111 u119 => p5951 u39 h99 h101 u103 h104 u111 u119
    have q6077 : f 74 → f 106 → f 110 → False := fun u74 u106 u110 => p6077 h42 u74 u106 u110
    have q6081 : f 74 → f 106 → f 122 → False := fun u74 u106 u122 => p6081 h42 u74 u106 u122
    have q6090 : f 106 → f 108 → f 122 → False := fun u106 u108 u122 => p6090 u106 u108 u122 h124
    have q6121 : f 107 → f 111 → f 123 → False := fun u107 u111 u123 => p6121 h43 u107 u111 u123
    have q6122 : f 75 → f 107 → f 111 → False := fun u75 u107 u111 => p6122 h43 u75 u107 u111
    have q6126 : f 75 → f 107 → f 123 → False := fun u75 u107 u123 => p6126 h43 u75 u107 u123
    have q6143 : f 107 → f 108 → False := fun u107 u108 => p6143 u107 u108 h112 h124
    have q6152 : f 100 → f 106 → f 108 → False := fun u100 u106 u108 => p6152 u100 u106 u108 h112
    have q6162 : f 100 → f 108 → False := fun u100 u108 => p6162 u100 u108 h112 h124
    have q6165 : f 76 → f 108 → False := fun u76 u108 => p6165 u76 u108 h112 h124
    have q6168 : f 76 → f 100 → f 108 → False := fun u76 u100 u108 => p6168 u76 u100 u108 h124
    have q6183 : f 109 → f 110 → f 111 → False := fun u109 u110 u111 => p6183 u109 u110 u111
    have q6192 : f 109 → f 110 → f 125 → False := fun u109 u110 u125 => p6192 u109 u110 u125
    have q6202 : f 109 → f 111 → f 125 → False := fun u109 u111 u125 => p6202 u109 u111 u125
    have q6226 : f 102 → f 109 → f 110 → False := fun u102 u109 u110 => p6226 u102 u109 u110 h112
    have q6227 : f 109 → f 110 → f 126 → False := fun u109 u110 u126 => p6227 u109 u110 h112 u126
    have q6242 : f 78 → f 106 → f 110 → False := fun u78 u106 u110 => p6242 u78 u106 u110 h112
    have q6244 : f 102 → f 110 → f 126 → False := fun u102 u110 u126 => p6244 u102 u110 h112 u126
    have q6245 : f 78 → f 102 → f 110 → False := fun u78 u102 u110 => p6245 u78 u102 u110 h112
    have q6247 : f 78 → f 110 → f 126 → False := fun u78 u110 u126 => p6247 u78 u110 h112 u126
    have q6270 : f 109 → f 111 → False := fun u109 u111 => p6270 u109 u111 h112 h127
    have q6274 : f 107 → f 111 → False := fun u107 u111 => p6274 u107 u111 h112 h127
    have q6277 : f 103 → f 111 → False := fun u103 u111 => p6277 u103 u111 h112 h127
    have q6280 : f 79 → f 111 → False := fun u79 u111 => p6280 u79 u111 h112 h127
    have q6281 : f 47 → f 111 → False := fun u47 u111 => p6281 u47 u111 h112 h127
    have q6311 : f 108 → f 110 → f 111 → False := fun u108 u110 u111 => p6311 u108 u110 u111 h112
    have q6346 : ¬f 48 → ¬f 80 → ¬f 108 → ¬f 110 → False := fun u48 u80 u108 u110 => p6346 u48 u80 h104 u108 u110 h112 h128
    have q6347 : ¬f 48 → ¬f 80 → ¬f 108 → ¬f 111 → False := fun u48 u80 u108 u111 => p6347 u48 u80 h104 u108 u111 h112 h128
    have q6348 : ¬f 48 → ¬f 80 → ¬f 110 → ¬f 111 → False := fun u48 u80 u110 u111 => p6348 u48 u80 h104 u110 u111 h112 h128
    have q6598 : f 102 → f 118 → f 126 → False := fun u102 u118 u126 => p6598 u102 u118 h120 u126
    have q6601 : f 86 → f 102 → f 118 → False := fun u86 u102 u118 => p6601 u86 u102 u118 h120
    have q6602 : f 54 → f 102 → f 118 → False := fun u54 u102 u118 => p6602 u54 u102 u118 h120
    have q6615 : ¬f 54 → ¬f 86 → ¬f 102 → f 118 → ¬f 126 → False := fun u54 u86 u102 u118 u126 => p6615 u54 u86 u102 h114 h117 u118 u126
    have q6631 : f 103 → f 119 → False := fun u103 u119 => p6631 u103 u119 h120 h127
    have q6632 : f 87 → f 119 → False := fun u87 u119 => p6632 u87 u119 h120 h127
    have q6633 : f 55 → f 119 → False := fun u55 u119 => p6633 u55 u119 h120 h127
    have q6700 : ¬f 56 → ¬f 118 → False := fun u56 u118 => p6700 u56 h88 h104 h116 u118 h120 h128
    have q6701 : ¬f 56 → ¬f 119 → False := fun u56 u119 => p6701 u56 h88 h104 h116 u119 h120 h128
    have q6706 : ¬f 118 → ¬f 119 → False := fun u118 u119 => p6706 h88 h104 h116 u118 u119 h120 h128
    have q6769 : f 90 → f 122 → f 126 → False := fun u90 u122 u126 => p6769 u90 u122 h124 u126
    have q6788 : ¬f 58 → ¬f 90 → ¬f 106 → f 122 → ¬f 126 → False := fun u58 u90 u106 u122 u126 => p6788 u58 u90 u106 h114 h121 u122 u126
    have q6802 : f 91 → f 123 → False := fun u91 u123 => p6802 u91 u123 h124 h127
    have q6807 : f 91 → f 107 → f 123 → False := fun u91 u107 u123 => p6807 u91 u107 u123 h124
    have q6873 : ¬f 60 → ¬f 92 → ¬f 108 → ¬f 122 → False := fun u60 u92 u108 u122 => p6873 u60 u92 u108 h116 u122 h124 h128
    have q6874 : ¬f 60 → ¬f 92 → ¬f 108 → ¬f 123 → False := fun u60 u92 u108 u123 => p6874 u60 u92 u108 h116 u123 h124 h128
    have q6876 : ¬f 60 → ¬f 92 → ¬f 108 → ¬f 122 → ¬f 123 → False := fun u60 u92 u108 u122 u123 => p6876 u60 u92 u108 u122 u123 h124 h128
    have q6877 : ¬f 60 → ¬f 92 → ¬f 122 → ¬f 123 → False := fun u60 u92 u122 u123 => p6877 u60 u92 h116 u122 u123 h124 h128
    have q6916 : ¬f 61 → ¬f 93 → ¬f 109 → f 125 → ¬f 126 → False := fun u61 u93 u109 u125 u126 => p6916 u61 u93 u109 h117 h121 u125 u126
    have q6948 : f 110 → f 118 → f 122 → f 126 → False := fun u110 u118 u122 u126 => p6948 u110 u118 u122 u126
    have q6990 : f 111 → f 119 → f 123 → False := fun u111 u119 u123 => p6990 u111 u119 u123 h127
    have q6991 : f 95 → f 119 → f 123 → False := fun u95 u119 u123 => p6991 u95 u119 u123 h127
    have q6996 : f 95 → f 111 → f 119 → False := fun u95 u111 u119 => p6996 u95 u111 u119 h127
    have q7003 : ¬f 63 → ¬f 95 → ¬f 111 → ¬f 123 → ¬f 125 → False := fun u63 u95 u111 u123 u125 => p7003 u63 u95 u111 u123 u125 h127 h128
    have q7793 : f 10 → f 48 → f 74 → f 107 → False := fun u10 u48 u74 u107 => p7793 u10 h43 u48 u74 u107 h112
    have q8689 : f 12 → f 20 → f 27 → f 76 → f 84 → f 91 → False := fun u12 u20 u27 u76 u84 u91 => p8689 u12 u20 u27 u76 u84 u91
    have q8693 : f 12 → f 20 → f 32 → f 76 → f 84 → f 96 → False := fun u12 u20 u32 u76 u84 u96 => p8693 u12 u20 u32 u76 u84 u96
    have q8990 : f 12 → f 32 → f 47 → f 76 → f 96 → f 111 → False := fun u12 u32 u47 u76 u96 u111 => p8990 u12 u32 u47 u76 u96 u111
    have q8991 : f 12 → f 32 → f 48 → f 76 → f 96 → False := fun u12 u32 u48 u76 u96 => p8991 u12 u32 u48 u76 u96 h112
    have q8995 : f 12 → f 32 → f 56 → f 76 → f 96 → False := fun u12 u32 u56 u76 u96 => p8995 u12 u32 u56 u76 u96 h120
    have q10948 : f 20 → f 48 → f 84 → f 107 → False := fun u20 u48 u84 u107 => p10948 u20 h43 u48 u84 u107 h112
    have q14893 : f 32 → f 48 → f 96 → f 106 → False := fun u32 u48 u96 u106 => p14893 u32 h42 u48 u96 u106 h112
    have q16372 : f 48 → f 106 → f 107 → False := fun u48 u106 u107 => p16372 h42 h43 u48 u106 u107 h112
    have q17171 : ¬f 12 → ¬f 76 → False := fun u12 u76 => p17171 u12 u76 h97
    have q17224 : ¬f 20 → ¬f 84 → False := fun u20 u84 => p17224 u20 u84 h97
    have q17240 : ¬f 22 → ¬f 86 → False := fun u22 u86 => p17240 u22 u86 h97
    have q17255 : ¬f 23 → ¬f 87 → False := fun u23 u87 => p17255 u23 u87 h97
    have q17269 : ¬f 26 → ¬f 90 → False := fun u26 u90 => p17269 u26 u90 h97
    have q17282 : ¬f 27 → ¬f 91 → False := fun u27 u91 => p17282 u27 u91 h97
    have q17294 : ¬f 32 → ¬f 96 → False := fun u32 u96 => p17294 u32 u96 h97
    have q17308 : ¬f 38 → ¬f 102 → False := fun u38 u102 => p17308 u38 h97 u102
    have q17310 : ¬f 39 → ¬f 103 → False := fun u39 u103 => p17310 u39 h97 u103
    have q17322 : ¬f 62 → ¬f 126 → False := fun u62 u126 => p17322 u62 h97 u126
    have q18043 : ¬f 2 → ¬(1 ∉ w) → False := fun u2 u258 => p18043 u2 h66 u258
    have q18045 : (1 ∉ w) → ¬c 1 1 → False := fun u258 u661 => p18045 u258 u661
    have q18064 : ¬f 3 → ¬(2 ∉ w) → False := fun u3 u259 => p18064 u3 h67 u259
    have q18065 : c 1 1 → ¬c 2 1 → False := fun u661 u671 => p18065 u661 u671
    have q18066 : (2 ∉ w) → ¬c 2 1 → False := fun u259 u671 => p18066 u259 u671
    have q18089 : c 2 1 → ¬c 3 2 → False := fun u671 u682 => p18089 h261 u671 u682
    have q18109 : c 3 2 → ¬c 4 2 → False := fun u682 u692 => p18109 u682 u692
    have q18133 : c 4 2 → ¬c 5 3 → False := fun u692 u703 => p18133 h265 u692 u703
    have q18153 : c 5 3 → ¬c 6 3 → False := fun u703 u713 => p18153 u703 u713
    have q18169 : ¬f 14 → ¬f 78 → ¬(13 ∉ w) → False := fun u14 u78 u270 => p18169 u14 u78 u270
    have q18177 : (13 ∉ w) → c 6 3 → ¬c 7 4 → False := fun u270 u713 u724 => p18177 u270 u713 u724
    have q18197 : c 7 4 → ¬c 8 4 → False := fun u724 u734 => p18197 u724 u734
    have q18221 : c 8 4 → ¬c 9 5 → False := fun u734 u745 => p18221 h273 u734 u745
    have q18241 : c 9 5 → ¬c 10 5 → False := fun u745 u755 => p18241 u745 u755
    have q18262 : c 10 5 → ¬c 11 5 → False := fun u755 u765 => p18262 u755 u765
    have q18283 : c 11 5 → ¬c 12 5 → False := fun u765 u775 => p18283 u765 u775
    have q18304 : c 12 5 → ¬c 13 5 → False := fun u775 u785 => p18304 u775 u785
    have q18325 : c 13 5 → ¬c 14 5 → False := fun u785 u795 => p18325 u785 u795
    have q18337 : ¬f 29 → ¬f 93 → ¬(28 ∉ w) → False := fun u29 u93 u285 => p18337 u29 u93 u285
    have q18349 : (28 ∉ w) → c 14 5 → ¬c 15 6 → False := fun u285 u795 u806 => p18349 u285 u795 u806
    have q18369 : c 15 6 → ¬c 16 6 → False := fun u806 u816 => p18369 u806 u816
    have q18390 : c 16 6 → ¬c 17 6 → False := fun u816 u826 => p18390 u816 u826
    have q18411 : c 17 6 → ¬c 18 6 → False := fun u826 u836 => p18411 u826 u836
    have q18432 : c 18 6 → ¬c 19 6 → False := fun u836 u846 => p18432 u836 u846
    have q18453 : c 19 6 → ¬c 20 6 → False := fun u846 u856 => p18453 u846 u856
    have q18474 : c 20 6 → ¬c 21 6 → False := fun u856 u866 => p18474 u856 u866
    have q18495 : c 21 6 → ¬c 22 6 → False := fun u866 u876 => p18495 u866 u876
    have q18505 : ¬f 45 → ¬f 109 → ¬(44 ∉ w) → False := fun u45 u109 u301 => p18505 u45 u109 u301
    have q18519 : (44 ∉ w) → c 22 6 → ¬c 23 7 → False := fun u301 u876 u887 => p18519 u301 u876 u887
    have q18539 : c 23 7 → ¬c 24 7 → False := fun u887 u897 => p18539 u887 u897
    have q18547 : ¬f 50 → ¬(49 ∉ w) → False := fun u50 u306 => p18547 u50 h114 u306
    have q18560 : c 24 7 → ¬c 25 7 → False := fun u897 u907 => p18560 u897 u907
    have q18563 : (49 ∉ w) → c 24 7 → ¬c 25 8 → False := fun u306 u897 u908 => p18563 u306 u897 u908
    have q18568 : ¬f 51 → ¬(50 ∉ w) → False := fun u51 u307 => p18568 u51 h115 u307
    have q18583 : c 25 8 → ¬c 26 8 → False := fun u908 u918 => p18583 u908 u918
    have q18584 : (50 ∉ w) → c 25 7 → ¬c 26 8 → False := fun u307 u907 u918 => p18584 u307 u907 u918
    have q18586 : (50 ∉ w) → c 25 8 → ¬c 26 9 → False := fun u307 u908 u919 => p18586 u307 u908 u919
    have q18589 : ¬f 53 → ¬(52 ∉ w) → False := fun u53 u309 => p18589 u53 h117 u309
    have q18606 : c 26 9 → ¬c 27 9 → False := fun u919 u929 => p18606 u919 u929
    have q18607 : (52 ∉ w) → c 26 8 → ¬c 27 9 → False := fun u309 u918 u929 => p18607 u309 u918 u929
    have q18609 : (52 ∉ w) → c 26 9 → False := fun u309 u919 => p18609 u309 u919 h930
    have q18627 : c 27 9 → ¬c 28 9 → False := fun u929 u939 => p18627 u929 u939
    have q18631 : ¬f 57 → ¬(56 ∉ w) → False := fun u57 u313 => p18631 u57 h121 u313
    have q18651 : (56 ∉ w) → c 28 9 → False := fun u313 u939 => p18651 u313 u939 h950
    have q54551 : ¬f 38 → f 86 → f 102 → ¬f 118 → False := fun u38 u86 u102 u118 => q5904 u38 (fun tmp => q4404 tmp u86 u102) u102 u118
    have q54565 : f 37 → ¬f 38 → ¬f 45 → ¬f 53 → f 141 → False := fun u37 u38 u45 u53 u141 => q2176 u37 u38 u45 u53 (fun tmp => q2198 u141 tmp)
    have q54566 : ¬f 14 → ¬f 15 → ¬f 29 → f 37 → ¬f 38 → ¬f 45 → ¬f 53 → False := fun u14 u15 u29 u37 u38 u45 u53 => q727 u14 u15 u29 u45 (fun tmp => q54565 u37 u38 u45 u53 tmp)
    have q54751 : ¬f 2 → ¬f 3 → f 177 → False := fun u2 u3 u177 => q50 u2 u3 (fun tmp => q3005 tmp u177)
    have q54832 : f 12 → f 75 → ¬f 76 → ¬f 79 → ¬f 107 → False := fun u12 u75 u76 u79 u107 => q4662 (fun tmp => q590 tmp u12 u75) u75 u76 u79 u107
    have q55073 : ¬f 19 → f 20 → f 22 → ¬f 24 → f 26 → ¬f 28 → ¬f 52 → False := fun u19 u20 u22 u24 u26 u28 u52 => q1132 (fun tmp => q985 tmp u20 u22 u26) u19 u20 u24 u28 u52
    have q55074 : f 20 → f 22 → f 23 → ¬f 24 → f 26 → f 27 → ¬f 28 → ¬f 52 → False := fun u20 u22 u23 u24 u26 u27 u28 u52 => q55073 (fun tmp => q1035 tmp u20 u23 u27) u20 u22 u24 u26 u28 u52
    have q55311 : ¬f 48 → f 76 → ¬f 108 → ¬f 110 → False := fun u48 u76 u108 u110 => q6346 u48 (fun tmp => q4880 u76 tmp) u108 u110
    have q55590 : ¬f 2 → ¬f 3 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → False := fun u2 u3 u50 u51 u53 u57 => q2994 u50 u51 u53 u57 (fun tmp => q54751 u2 u3 tmp)
    have q55896 : ¬f 48 → ¬f 80 → f 103 → ¬f 108 → False := fun u48 u80 u103 u108 => q6347 u48 u80 u108 (fun tmp => q6277 u103 tmp)
    have q57335 : ¬f 48 → ¬f 80 → f 107 → ¬f 108 → False := fun u48 u80 u107 u108 => q6347 u48 u80 u108 (fun tmp => q6274 u107 tmp)
    have q57419 : f 20 → f 23 → ¬f 24 → f 27 → ¬f 28 → ¬f 52 → ¬f 84 → False := fun u20 u23 u24 u27 u28 u52 u84 => q1127 (fun tmp => q1035 tmp u20 u23 u27) u20 u24 u28 u52 u84
    have q62145 : f 47 → ¬f 48 → ¬f 80 → ¬f 108 → False := fun u47 u48 u80 u108 => q6347 u48 u80 u108 (fun tmp => q6281 u47 tmp)
    have q62908 : ¬f 11 → f 75 → ¬f 91 → ¬f 107 → f 111 → False := fun u11 u75 u91 u107 u111 => q4658 u11 u75 (fun tmp => q4826 u75 tmp u111) u91 u107
    have q65425 : f 19 → ¬f 27 → f 83 → f 84 → False := fun u19 u27 u83 u84 => q17282 u27 (fun tmp => q5008 u19 u83 u84 tmp)
    have q65433 : f 19 → ¬f 20 → ¬f 27 → f 83 → False := fun u19 u20 u27 u83 => q17224 u20 (fun tmp => q65425 u19 u27 u83 tmp)
    have q66150 : ¬f 7 → f 39 → f 48 → ¬f 55 → ¬f 103 → False := fun u7 u39 u48 u55 u103 => q2312 u7 u39 (fun tmp => q2824 u39 tmp u48) u55 u103
    have q67351 : ¬f 32 → ¬f 80 → f 91 → ¬f 92 → f 96 → False := fun u32 u80 u91 u92 u96 => q5619 u32 u80 u92 (fun tmp => q5547 u91 tmp u96) u96
    have q69701 : f 19 → ¬f 23 → f 83 → f 84 → False := fun u19 u23 u83 u84 => q17255 u23 (fun tmp => q5005 u19 u83 u84 tmp)
    have q70795 : f 19 → f 27 → f 83 → f 84 → False := fun u19 u27 u83 u84 => q69701 u19 (fun tmp => q1057 u19 tmp u27 u83) u83 u84
    have q80320 : ¬f 78 → ¬f 93 → f 95 → f 96 → ¬f 109 → False := fun u78 u93 u95 u96 u109 => q4757 u78 (fun tmp => q5552 tmp u95 u96) u93 u109
    have q80321 : ¬f 78 → f 95 → f 96 → ¬f 109 → False := fun u78 u95 u96 u109 => q80320 u78 (fun tmp => q5543 tmp u95 u96) u95 u96 u109
    have q95083 : ¬f 10 → f 20 → f 22 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → False := fun u10 u20 u22 u26 u28 u30 u58 u90 => q1482 u10 (fun tmp => q985 tmp u20 u22 u26) u26 u28 u30 u58 u90
    have q98651 : ¬f 32 → ¬f 80 → ¬f 92 → f 93 → f 95 → f 96 → False := fun u32 u80 u92 u93 u95 u96 => q5618 u32 u80 u92 (fun tmp => q5454 u93 tmp u95) u96
    have q98652 : ¬f 32 → ¬f 80 → ¬f 92 → f 93 → f 96 → False := fun u32 u80 u92 u93 u96 => q5619 u32 u80 u92 (fun tmp => q98651 u32 u80 u92 u93 tmp u96) u96
    have q99529 : ¬f 32 → f 76 → ¬f 80 → ¬f 95 → f 96 → False := fun u32 u76 u80 u95 u96 => q5619 u32 u80 (fun tmp => q5437 u76 tmp u96) u95 u96
    have q99530 : ¬f 32 → f 76 → ¬f 95 → f 96 → False := fun u32 u76 u95 u96 => q99529 u32 u76 (fun tmp => q4879 u76 tmp u96) u95 u96
    have q105258 : ¬f 19 → f 23 → ¬f 24 → ¬f 31 → f 39 → ¬f 55 → ¬f 87 → False := fun u19 u23 u24 u31 u39 u55 u87 => q1304 (fun tmp => q365 tmp u23 u39) u19 u23 u24 u31 u55 u87
    have q105907 : f 95 → f 96 → f 102 → ¬f 109 → f 110 → False := fun u95 u96 u102 u109 u110 => q80321 (fun tmp => q6245 tmp u102 u110) u95 u96 u109
    have q105908 : f 95 → f 96 → f 102 → f 110 → False := fun u95 u96 u102 u110 => q105907 u95 u96 u102 (fun tmp => q6226 u102 tmp u110) u110
    have q112267 : f 22 → f 26 → f 82 → ¬f 86 → ¬f 90 → False := fun u22 u26 u82 u86 u90 => q4985 (fun tmp => q997 tmp u22 u26 u82) u82 u86 u90
    have q112268 : f 22 → f 82 → ¬f 86 → ¬f 90 → False := fun u22 u82 u86 u90 => q17269 (fun tmp => q112267 u22 tmp u82 u86 u90) u90
    have q112269 : f 82 → ¬f 86 → ¬f 90 → False := fun u82 u86 u90 => q17240 (fun tmp => q112268 tmp u82 u86 u90) u86
    have q112362 : ¬f 80 → f 86 → ¬f 92 → ¬f 95 → f 96 → f 126 → False := fun u80 u86 u92 u95 u96 u126 => q5624 u80 u92 (fun tmp => q5517 u86 tmp u96 u126) u95 u96
    have q112365 : ¬f 79 → f 90 → ¬f 93 → f 94 → f 96 → ¬f 109 → False := fun u79 u90 u93 u94 u96 u109 => q4757 (fun tmp => q5513 tmp u90 u94 u96) u79 u93 u109
    have q112366 : ¬f 79 → f 90 → f 94 → f 96 → ¬f 109 → False := fun u79 u90 u94 u96 u109 => q112365 u79 u90 (fun tmp => q5497 u90 tmp u94 u96) u94 u96 u109
    have q112466 : ¬f 2 → ¬f 3 → f 141 → False := fun u2 u3 u141 => q50 u2 u3 (fun tmp => q738 tmp u141)
    have q112467 : ¬f 2 → ¬f 3 → ¬f 14 → ¬f 15 → ¬f 29 → ¬f 45 → False := fun u2 u3 u14 u15 u29 u45 => q727 u14 u15 u29 u45 (fun tmp => q112466 u2 u3 tmp)
    have q112734 : ¬f 32 → ¬f 80 → f 84 → ¬f 95 → f 96 → False := fun u32 u80 u84 u95 u96 => q5619 u32 u80 (fun tmp => q5435 u84 tmp u96) u95 u96
    have q112808 : (56 ∉ w) → c 27 9 → False := fun u313 u929 => q18627 u929 (fun tmp => q18651 u313 tmp)
    have q112809 : (52 ∉ w) → (56 ∉ w) → c 26 8 → False := fun u309 u313 u918 => q18607 u309 u918 (fun tmp => q112808 u313 tmp)
    have q112810 : (50 ∉ w) → (52 ∉ w) → (56 ∉ w) → c 25 7 → False := fun u307 u309 u313 u907 => q18584 u307 u907 (fun tmp => q112809 u309 u313 tmp)
    have q112811 : ¬f 57 → (50 ∉ w) → (52 ∉ w) → c 25 7 → False := fun u57 u307 u309 u907 => q18631 u57 (fun tmp => q112810 u307 u309 tmp u907)
    have q112812 : ¬f 53 → ¬f 57 → (50 ∉ w) → c 25 7 → False := fun u53 u57 u307 u907 => q18589 u53 (fun tmp => q112811 u57 u307 tmp u907)
    have q112813 : ¬f 51 → ¬f 53 → ¬f 57 → c 25 7 → False := fun u51 u53 u57 u907 => q18568 u51 (fun tmp => q112812 u53 u57 tmp u907)
    have q112814 : f 50 → ¬f 51 → ¬f 53 → c 25 7 → False := fun u50 u51 u53 u907 => q112813 u51 u53 (fun tmp => q2964 u50 tmp) u907
    have q112815 : f 50 → ¬f 51 → c 25 7 → False := fun u50 u51 u907 => q112814 u50 u51 (fun tmp => q2961 u50 tmp) u907
    have q112816 : f 50 → c 25 7 → False := fun u50 u907 => q112815 u50 (fun tmp => q2957 u50 tmp) u907
    have q113294 : ¬f 48 → f 96 → ¬f 108 → ¬f 111 → False := fun u48 u96 u108 u111 => q6347 u48 (fun tmp => q4885 tmp u96) u108 u111
    have q115129 : ¬f 32 → ¬f 80 → ¬f 92 → ¬f 95 → False := fun u32 u80 u92 u95 => q17294 u32 (fun tmp => q5619 u32 u80 u92 u95 tmp)
    have q116514 : f 20 → f 23 → f 27 → ¬f 28 → ¬f 52 → ¬f 84 → False := fun u20 u23 u27 u28 u52 u84 => q57419 u20 u23 (fun tmp => q1333 u20 u23 tmp) u27 u28 u52 u84
    have q116515 : f 23 → f 27 → ¬f 28 → ¬f 52 → ¬f 84 → False := fun u23 u27 u28 u52 u84 => q17224 (fun tmp => q116514 tmp u23 u27 u28 u52 u84) u84
    have q116809 : ¬f 38 → f 68 → f 102 → ¬f 110 → False := fun u38 u68 u102 u110 => q5905 u38 (fun tmp => q4496 u68 tmp) u102 u110
    have q117002 : ¬f 78 → ¬f 93 → f 95 → ¬f 109 → f 111 → False := fun u78 u93 u95 u109 u111 => q4757 u78 (fun tmp => q4831 tmp u95 u111) u93 u109
    have q117117 : ¬f 20 → ¬f 68 → ¬f 82 → ¬f 92 → False := fun u20 u68 u82 u92 => q17224 u20 (fun tmp => q5080 u20 u68 u82 tmp u92)
    have q117182 : ¬f 38 → ¬f 70 → ¬f 110 → False := fun u38 u70 u110 => q17308 u38 (fun tmp => q5905 u38 u70 tmp u110)
    have q117661 : ¬f 20 → ¬f 68 → ¬f 83 → ¬f 92 → False := fun u20 u68 u83 u92 => q17224 u20 (fun tmp => q5081 u20 u68 u83 tmp u92)
    have q118207 : f 54 → f 62 → ¬f 102 → f 118 → False := fun u54 u62 u102 u118 => q17308 (fun tmp => q3350 tmp u54 u62 u118) u102
    have q118208 : f 54 → f 62 → f 118 → False := fun u54 u62 u118 => q118207 u54 u62 (fun tmp => q6602 u54 tmp u118) u118
    have q120608 : ¬f 39 → f 103 → ¬f 111 → False := fun u39 u103 u111 => q5951 u39 u103 u111 (fun tmp => q6631 u103 tmp)
    have q123086 : f 23 → f 27 → f 83 → ¬f 87 → ¬f 91 → False := fun u23 u27 u83 u87 u91 => q5032 (fun tmp => q1057 tmp u23 u27 u83) u83 u87 u91
    have q123142 : f 27 → f 83 → ¬f 87 → ¬f 91 → False := fun u27 u83 u87 u91 => q17255 (fun tmp => q123086 tmp u27 u83 u87 u91) u87
    have q125052 : ¬f 56 → f 87 → False := fun u56 u87 => q6701 u56 (fun tmp => q6632 u87 tmp)
    have q127053 : f 23 → f 39 → ¬f 47 → ¬f 55 → ¬f 103 → False := fun u23 u39 u47 u55 u103 => q2312 (fun tmp => q365 tmp u23 u39) u39 u47 u55 u103
    have q127317 : ¬f 16 → ¬f 24 → ¬f 28 → ¬f 31 → f 32 → f 62 → ¬f 96 → False := fun u16 u24 u28 u31 u32 u62 u96 => q1847 u16 u24 u28 (fun tmp => q1730 tmp u32 u62) u31 u32 u96
    have q129261 : f 76 → f 100 → ¬f 108 → False := fun u76 u100 u108 => q5814 (fun tmp => q4308 tmp u76 u100) u100 u108
    have q130068 : f 84 → f 100 → ¬f 108 → False := fun u84 u100 u108 => q5814 (fun tmp => q4310 tmp u84 u100) u100 u108
    have q133196 : f 26 → f 30 → ¬f 32 → f 62 → ¬f 80 → ¬f 92 → f 96 → False := fun u26 u30 u32 u62 u80 u92 u96 => q5618 u32 u80 u92 (fun tmp => q1718 u26 u30 u62 tmp) u96
    have q133197 : f 26 → f 30 → f 62 → ¬f 80 → ¬f 92 → f 96 → False := fun u26 u30 u62 u80 u92 u96 => q133196 u26 u30 (fun tmp => q1705 u26 u30 tmp u62) u62 u80 u92 u96
    have q135013 : ¬f 38 → ¬f 110 → ¬f 118 → False := fun u38 u110 u118 => q17308 u38 (fun tmp => q5906 u38 tmp u110 u118)
    have q140500 : ¬f 20 → f 68 → f 76 → False := fun u20 u68 u76 => q17224 u20 (fun tmp => q4307 u68 u76 tmp)
    have q144045 : ¬f 11 → f 75 → ¬f 91 → f 95 → ¬f 107 → False := fun u11 u75 u91 u95 u107 => q4658 u11 u75 (fun tmp => q4825 u75 tmp u95) u91 u107
    have q144046 : ¬f 11 → f 27 → f 75 → f 95 → ¬f 107 → False := fun u11 u27 u75 u95 u107 => q144045 u11 u75 (fun tmp => q5393 u27 u75 tmp u95) u95 u107
    have q144842 : f 27 → f 75 → ¬f 91 → ¬f 107 → f 111 → False := fun u27 u75 u91 u107 u111 => q62908 (fun tmp => q610 tmp u27 u75) u75 u91 u107 u111
    have q147884 : ¬f 60 → f 91 → ¬f 92 → ¬f 108 → False := fun u60 u91 u92 u108 => q6874 u60 u92 u108 (fun tmp => q6802 u91 tmp)
    have q155971 : f 75 → ¬f 76 → ¬f 79 → ¬f 107 → False := fun u75 u76 u79 u107 => q17171 (fun tmp => q54832 tmp u75 u76 u79 u107) u76
    have q158124 : ¬f 60 → f 91 → ¬f 92 → ¬f 122 → False := fun u60 u91 u92 u122 => q6877 u60 u92 u122 (fun tmp => q6802 u91 tmp)
    have q166723 : ¬f 39 → ¬f 71 → f 103 → False := fun u39 u71 u103 => q5949 u39 u71 u103 (fun tmp => q6631 u103 tmp)
    have q167165 : ¬f 27 → ¬f 75 → f 90 → f 91 → ¬f 92 → f 93 → ¬f 95 → ¬f 123 → False := fun u27 u75 u90 u91 u92 u93 u95 u123 => q5402 u27 u75 (fun tmp => q5271 tmp u90 u91 u93) u91 u92 u95 u123
    have q172047 : ¬f 20 → ¬f 83 → f 84 → ¬f 92 → f 100 → False := fun u20 u83 u84 u92 u100 => q5081 u20 (fun tmp => q4310 tmp u84 u100) u83 u84 u92
    have q182446 : ¬f 20 → f 76 → ¬f 82 → ¬f 92 → False := fun u20 u76 u82 u92 => q117117 u20 (fun tmp => q140500 u20 tmp u76) u82 u92
    have q183669 : ¬f 39 → f 103 → False := fun u39 u103 => q120608 u39 u103 (fun tmp => q6277 u103 tmp)
    have q183670 : ¬f 39 → False := fun u39 => q17310 u39 (fun tmp => q183669 u39 tmp)
    have q183996 : ¬f 27 → f 31 → ¬f 75 → ¬f 83 → f 91 → ¬f 92 → ¬f 123 → False := fun u27 u31 u75 u83 u91 u92 u123 => q5400 u27 u75 u83 u91 u92 (fun tmp => q5570 u31 u91 tmp) u123
    have q186653 : ¬f 60 → f 91 → ¬f 92 → f 106 → f 108 → False := fun u60 u91 u92 u106 u108 => q158124 u60 u91 u92 (fun tmp => q6090 u106 u108 tmp)
    have q186654 : ¬f 60 → f 91 → ¬f 92 → f 106 → ¬f 123 → False := fun u60 u91 u92 u106 u123 => q6874 u60 u92 (fun tmp => q186653 u60 u91 u92 u106 tmp) u123
    have q186655 : ¬f 60 → f 91 → ¬f 92 → f 106 → False := fun u60 u91 u92 u106 => q186654 u60 u91 u92 u106 (fun tmp => q6802 u91 tmp)
    have q188221 : f 84 → f 100 → False := fun u84 u100 => q130068 u84 u100 (fun tmp => q6162 u100 tmp)
    have q188328 : ¬f 58 → f 74 → f 82 → ¬f 106 → f 122 → ¬f 126 → False := fun u58 u74 u82 u106 u122 u126 => q6788 u58 (fun tmp => q5350 u74 u82 tmp u122) u106 u122 u126
    have q189636 : f 83 → ¬f 87 → ¬f 91 → False := fun u83 u87 u91 => q17282 (fun tmp => q123142 tmp u83 u87 u91) u91
    have q189637 : f 83 → ¬f 91 → f 95 → f 96 → False := fun u83 u91 u95 u96 => q189636 u83 (fun tmp => q5550 tmp u95 u96) u91
    have q189638 : f 83 → f 95 → f 96 → False := fun u83 u95 u96 => q189637 u83 (fun tmp => q5547 tmp u95 u96) u95 u96
    have q190283 : ¬f 2 → ¬c 1 1 → False := fun u2 u661 => q18043 u2 (fun tmp => q18045 tmp u661)
    have q190290 : ¬f 3 → ¬c 2 1 → False := fun u3 u671 => q18064 u3 (fun tmp => q18066 tmp u671)
    have q190320 : ¬f 2 → ¬c 2 1 → False := fun u2 u671 => q190283 u2 (fun tmp => q18065 tmp u671)
    have q190326 : c 2 1 → ¬c 4 2 → False := fun u671 u692 => q18089 u671 (fun tmp => q18109 tmp u692)
    have q190333 : (49 ∉ w) → c 24 7 → ¬c 26 8 → False := fun u306 u897 u918 => q18563 u306 u897 (fun tmp => q18583 tmp u918)
    have q190334 : (49 ∉ w) → (50 ∉ w) → c 24 7 → ¬c 26 9 → False := fun u306 u307 u897 u919 => q18563 u306 u897 (fun tmp => q18586 u307 tmp u919)
    have q190335 : (49 ∉ w) → (50 ∉ w) → c 24 7 → ¬c 27 9 → False := fun u306 u307 u897 u929 => q190334 u306 u307 u897 (fun tmp => q18606 tmp u929)
    have q190336 : (49 ∉ w) → (50 ∉ w) → (52 ∉ w) → c 24 7 → False := fun u306 u307 u309 u897 => q190334 u306 u307 u897 (fun tmp => q18609 u309 tmp)
    have q190515 : ¬f 3 → ¬c 4 2 → False := fun u3 u692 => q190290 u3 (fun tmp => q190326 tmp u692)
    have q190517 : ¬f 2 → ¬c 4 2 → False := fun u2 u692 => q190320 u2 (fun tmp => q190326 tmp u692)
    have q190518 : c 4 2 → ¬c 6 3 → False := fun u692 u713 => q18133 u692 (fun tmp => q18153 tmp u713)
    have q190525 : (13 ∉ w) → c 6 3 → ¬c 8 4 → False := fun u270 u713 u734 => q18177 u270 u713 (fun tmp => q18197 tmp u734)
    have q190532 : c 8 4 → ¬c 10 5 → False := fun u734 u755 => q18221 u734 (fun tmp => q18241 tmp u755)
    have q190553 : c 11 5 → ¬c 13 5 → False := fun u765 u785 => q18283 u765 (fun tmp => q18304 tmp u785)
    have q190563 : (28 ∉ w) → c 13 5 → ¬c 15 6 → False := fun u285 u785 u806 => q18325 u785 (fun tmp => q18349 u285 tmp u806)
    have q190575 : c 15 6 → ¬c 17 6 → False := fun u806 u826 => q18369 u806 (fun tmp => q18390 tmp u826)
    have q190584 : c 17 6 → ¬c 19 6 → False := fun u826 u846 => q18411 u826 (fun tmp => q18432 tmp u846)
    have q190593 : c 19 6 → ¬c 21 6 → False := fun u846 u866 => q18453 u846 (fun tmp => q18474 tmp u866)
    have q190601 : (44 ∉ w) → c 21 6 → ¬c 23 7 → False := fun u301 u866 u887 => q18495 u866 (fun tmp => q18519 u301 tmp u887)
    have q190615 : (49 ∉ w) → (52 ∉ w) → c 24 7 → ¬c 27 9 → False := fun u306 u309 u897 u929 => q190333 u306 u897 (fun tmp => q18607 u309 tmp u929)
    have q190646 : ¬f 45 → ¬f 109 → c 21 6 → ¬c 23 7 → False := fun u45 u109 u866 u887 => q18505 u45 u109 (fun tmp => q190601 tmp u866 u887)
    have q190658 : ¬f 29 → ¬f 93 → c 13 5 → ¬c 15 6 → False := fun u29 u93 u785 u806 => q18337 u29 u93 (fun tmp => q190563 tmp u785 u806)
    have q190677 : ¬f 14 → ¬f 78 → c 6 3 → ¬c 8 4 → False := fun u14 u78 u713 u734 => q18169 u14 u78 (fun tmp => q190525 tmp u713 u734)
    have q190708 : ¬f 50 → (50 ∉ w) → c 24 7 → ¬c 27 9 → False := fun u50 u307 u897 u929 => q18547 u50 (fun tmp => q190335 tmp u307 u897 u929)
    have q190709 : ¬f 50 → (50 ∉ w) → (52 ∉ w) → c 24 7 → False := fun u50 u307 u309 u897 => q18547 u50 (fun tmp => q190336 tmp u307 u309 u897)
    have q190710 : ¬f 50 → (52 ∉ w) → c 24 7 → ¬c 27 9 → False := fun u50 u309 u897 u929 => q18547 u50 (fun tmp => q190615 tmp u309 u897 u929)
    have q190714 : ¬f 50 → ¬f 51 → c 24 7 → ¬c 27 9 → False := fun u50 u51 u897 u929 => q18568 u51 (fun tmp => q190708 u50 tmp u897 u929)
    have q190715 : ¬f 50 → ¬f 51 → (52 ∉ w) → c 24 7 → False := fun u50 u51 u309 u897 => q18568 u51 (fun tmp => q190709 u50 tmp u309 u897)
    have q190718 : ¬f 50 → ¬f 53 → c 24 7 → ¬c 27 9 → False := fun u50 u53 u897 u929 => q18589 u53 (fun tmp => q190710 u50 tmp u897 u929)
    have q190721 : ¬f 50 → ¬f 51 → ¬f 53 → c 24 7 → False := fun u50 u51 u53 u897 => q18589 u53 (fun tmp => q190715 u50 u51 tmp u897)
    have q190726 : ¬f 57 → c 27 9 → False := fun u57 u929 => q18631 u57 (fun tmp => q112808 tmp u929)
    have q191198 : ¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → f 180 → False := fun u50 u51 u53 u57 u180 => q2994 u50 u51 u53 u57 (fun tmp => q3243 tmp u180)
    have q191213 : f 19 → f 83 → f 84 → False := fun u19 u83 u84 => q65425 u19 (fun tmp => q70795 u19 tmp u83 u84) u83 u84
    have q191214 : f 19 → ¬f 20 → f 83 → False := fun u19 u20 u83 => q17224 u20 (fun tmp => q191213 u19 u83 tmp)
    have q191425 : ¬f 38 → f 102 → ¬f 118 → f 126 → False := fun u38 u102 u118 u126 => q135013 u38 (fun tmp => q6244 u102 tmp u126) u118
    have q191426 : ¬f 38 → ¬f 118 → f 126 → False := fun u38 u118 u126 => q17308 u38 (fun tmp => q191425 u38 tmp u118 u126)
    have q191543 : f 95 → f 96 → ¬f 109 → f 110 → f 126 → False := fun u95 u96 u109 u110 u126 => q80321 (fun tmp => q6247 tmp u110 u126) u95 u96 u109
    have q191544 : f 95 → f 96 → f 110 → f 126 → False := fun u95 u96 u110 u126 => q191543 u95 u96 (fun tmp => q6227 tmp u110 u126) u110 u126
    have q191704 : ¬f 20 → ¬f 68 → ¬f 86 → ¬f 90 → ¬f 92 → False := fun u20 u68 u86 u90 u92 => q117117 u20 u68 (fun tmp => q112269 tmp u86 u90) u92
    have q193625 : ¬f 38 → f 68 → ¬f 110 → False := fun u38 u68 u110 => q17308 u38 (fun tmp => q116809 u38 u68 tmp u110)
    have q196638 : ¬f 27 → ¬f 75 → f 90 → f 91 → ¬f 92 → f 93 → ¬f 123 → False := fun u27 u75 u90 u91 u92 u93 u123 => q167165 u27 u75 u90 u91 u92 u93 (fun tmp => q5557 u91 u93 tmp) u123
    have q198414 : ¬f 11 → f 27 → ¬f 41 → f 57 → ¬f 107 → False := fun u11 u27 u41 u57 u107 => q2584 u11 u41 (fun tmp => q3702 u27 u57 tmp) u107
    have q198415 : ¬f 11 → f 27 → f 57 → ¬f 107 → False := fun u11 u27 u57 u107 => q198414 u11 u27 (fun tmp => q2409 tmp u57) u57 u107
    have q199553 : ¬f 2 → ¬f 3 → f 6 → ¬f 15 → ¬f 29 → f 38 → ¬f 45 → False := fun u2 u3 u6 u15 u29 u38 u45 => q112467 u2 u3 (fun tmp => q319 u6 tmp u38) u15 u29 u45
    have q199554 : ¬f 3 → f 6 → ¬f 15 → ¬f 29 → f 38 → ¬f 45 → False := fun u3 u6 u15 u29 u38 u45 => q199553 (fun tmp => q316 tmp u6 u38) u3 u6 u15 u29 u38 u45
    have q201776 : ¬f 7 → f 48 → ¬f 55 → ¬f 103 → False := fun u7 u48 u55 u103 => q17310 (fun tmp => q66150 u7 tmp u48 u55 u103) u103
    have q220286 : ¬f 2 → ¬f 3 → f 19 → f 20 → f 23 → ¬f 50 → ¬f 53 → ¬f 57 → False := fun u2 u3 u19 u20 u23 u50 u53 u57 => q55590 u2 u3 u50 (fun tmp => q1037 u19 u20 u23 tmp) u53 u57
    have q220287 : ¬f 2 → f 19 → f 20 → f 23 → ¬f 50 → ¬f 53 → ¬f 57 → False := fun u2 u19 u20 u23 u50 u53 u57 => q220286 u2 (fun tmp => q1036 tmp u19 u20 u23) u19 u20 u23 u50 u53 u57
    have q223948 : f 20 → f 23 → ¬f 24 → f 27 → ¬f 31 → f 39 → ¬f 55 → ¬f 87 → False := fun u20 u23 u24 u27 u31 u39 u55 u87 => q105258 (fun tmp => q1035 tmp u20 u23 u27) u23 u24 u31 u39 u55 u87
    have q277885 : f 6 → ¬f 21 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → False := fun u6 u21 u23 u24 u31 u55 u87 => q1305 (fun tmp => q412 u6 tmp) u21 u23 u24 u31 u55 u87
    have q283774 : ¬f 93 → f 94 → f 95 → ¬f 109 → f 110 → f 111 → False := fun u93 u94 u95 u109 u110 u111 => q117002 (fun tmp => q4776 tmp u94 u110) u93 u95 u109 u111
    have q283775 : ¬f 32 → ¬f 80 → ¬f 92 → f 94 → f 95 → f 96 → ¬f 109 → f 110 → f 111 → False := fun u32 u80 u92 u94 u95 u96 u109 u110 u111 => q283774 (fun tmp => q98652 u32 u80 u92 tmp u96) u94 u95 u109 u110 u111
    have q283776 : ¬f 32 → ¬f 80 → ¬f 92 → f 94 → f 96 → ¬f 109 → f 110 → f 111 → False := fun u32 u80 u92 u94 u96 u109 u110 u111 => q5619 u32 u80 u92 (fun tmp => q283775 u32 u80 u92 u94 tmp u96 u109 u110 u111) u96
    have q283777 : ¬f 32 → ¬f 80 → ¬f 92 → f 96 → ¬f 109 → f 110 → f 111 → False := fun u32 u80 u92 u96 u109 u110 u111 => q5618 u32 u80 u92 (fun tmp => q283776 u32 u80 u92 tmp u96 u109 u110 u111) u96
    have q294430 : ¬f 10 → f 26 → ¬f 34 → ¬f 46 → f 62 → ¬f 106 → False := fun u10 u26 u34 u46 u62 u106 => q2514 u10 u34 u46 (fun tmp => q3635 u26 tmp u62) u106
    have q294431 : f 12 → f 26 → ¬f 34 → ¬f 46 → f 62 → ¬f 106 → False := fun u12 u26 u34 u46 u62 u106 => q294430 (fun tmp => q542 tmp u12 u26) u26 u34 u46 u62 u106
    have q303946 : ¬f 56 → f 103 → False := fun u56 u103 => q6701 u56 (fun tmp => q6631 u103 tmp)
    have q304139 : ¬f 48 → f 76 → ¬f 110 → False := fun u48 u76 u110 => q55311 u48 u76 (fun tmp => q6165 u76 tmp) u110
    have q304200 : ¬f 12 → f 68 → f 84 → False := fun u12 u68 u84 => q17171 u12 (fun tmp => q4307 u68 tmp u84)
    have q304243 : f 20 → f 23 → f 26 → f 27 → ¬f 52 → ¬f 84 → False := fun u20 u23 u26 u27 u52 u84 => q116514 u20 u23 u27 (fun tmp => q1569 u20 u26 u27 tmp) u52 u84
    have q304253 : ¬f 21 → f 22 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → ¬f 54 → ¬f 55 → ¬f 86 → ¬f 87 → False := fun u21 u22 u23 u24 u30 u31 u54 u55 u86 u87 => q1247 (fun tmp => q277885 tmp u21 u23 u24 u31 u55 u87) u21 u22 u24 u30 u54 u86
    have q304281 : ¬f 48 → ¬f 80 → f 109 → ¬f 110 → f 125 → False := fun u48 u80 u109 u110 u125 => q6348 u48 u80 u110 (fun tmp => q6202 u109 tmp u125)
    have q304282 : ¬f 48 → ¬f 80 → f 109 → f 125 → False := fun u48 u80 u109 u125 => q304281 u48 u80 u109 (fun tmp => q6192 u109 tmp u125) u125
    have q305101 : ¬f 32 → ¬f 80 → ¬f 92 → f 96 → f 110 → f 111 → False := fun u32 u80 u92 u96 u110 u111 => q283777 u32 u80 u92 u96 (fun tmp => q6183 tmp u110 u111) u110 u111
    have q311151 : ¬f 32 → ¬f 80 → f 84 → f 91 → f 96 → False := fun u32 u80 u84 u91 u96 => q67351 u32 u80 u91 (fun tmp => q5414 u84 u91 tmp u96) u96
    have q313237 : ¬f 32 → ¬f 48 → ¬f 80 → ¬f 92 → f 96 → ¬f 108 → f 111 → False := fun u32 u48 u80 u92 u96 u108 u111 => q6346 u48 u80 u108 (fun tmp => q305101 u32 u80 u92 u96 tmp u111)
    have q313238 : ¬f 32 → ¬f 48 → ¬f 80 → ¬f 92 → f 96 → ¬f 108 → False := fun u32 u48 u80 u92 u96 u108 => q6347 u48 u80 u108 (fun tmp => q313237 u32 u48 u80 u92 u96 u108 tmp)
    have q316186 : f 23 → f 39 → f 55 → ¬f 119 → False := fun u23 u39 u55 u119 => q6701 (fun tmp => q3401 u23 u39 u55 tmp) u119
    have q316800 : f 23 → f 39 → f 55 → False := fun u23 u39 u55 => q316186 u23 u39 u55 (fun tmp => q6633 u55 tmp)
    have q344306 : ¬f 32 → ¬f 92 → ¬f 94 → f 96 → False := fun u32 u92 u94 u96 => q5618 u32 (fun tmp => q4885 tmp u96) u92 u94 u96
    have q354294 : ¬f 10 → f 74 → ¬f 78 → f 82 → f 94 → ¬f 106 → False := fun u10 u74 u78 u82 u94 u106 => q4611 u10 u74 u78 (fun tmp => q5344 u74 u82 tmp u94) u106
    have q354296 : ¬f 10 → f 74 → f 82 → f 94 → ¬f 106 → False := fun u10 u74 u82 u94 u106 => q354294 u10 u74 (fun tmp => q4770 u74 tmp u94) u82 u94 u106
    have q354297 : f 12 → ¬f 16 → ¬f 24 → f 27 → ¬f 31 → f 32 → f 62 → ¬f 96 → False := fun u12 u16 u24 u27 u31 u32 u62 u96 => q127317 u16 u24 (fun tmp => q1574 u12 u27 tmp u32) u31 u32 u62 u96
    have q354298 : f 12 → ¬f 16 → f 23 → ¬f 24 → f 27 → f 32 → f 62 → ¬f 96 → False := fun u12 u16 u23 u24 u27 u32 u62 u96 => q354297 u12 u16 u24 u27 (fun tmp => q1752 u23 u27 tmp u32) u32 u62 u96
    have q354312 : f 27 → f 59 → ¬f 60 → ¬f 92 → ¬f 108 → False := fun u27 u59 u60 u92 u108 => q6874 u60 u92 u108 (fun tmp => q3714 u27 u59 tmp)
    have q354313 : f 27 → f 59 → ¬f 92 → ¬f 108 → False := fun u27 u59 u92 u108 => q354312 u27 u59 (fun tmp => q3692 u27 u59 tmp) u92 u108
    have q355478 : ¬f 11 → ¬f 19 → f 27 → ¬f 28 → ¬f 31 → ¬f 91 → ¬f 92 → ¬f 108 → False := fun u11 u19 u27 u28 u31 u91 u92 u108 => q1543 u11 u19 u27 u28 u31 (fun tmp => q354313 u27 tmp u92 u108) u91
    have q355485 : ¬f 11 → f 12 → ¬f 19 → f 20 → f 27 → ¬f 28 → ¬f 31 → f 76 → f 84 → ¬f 92 → ¬f 108 → False := fun u11 u12 u19 u20 u27 u28 u31 u76 u84 u92 u108 => q355478 u11 u19 u27 u28 u31 (fun tmp => q8689 u12 u20 u27 u76 u84 tmp) u92 u108
    have q355486 : ¬f 11 → f 12 → ¬f 19 → f 20 → f 27 → ¬f 31 → f 76 → f 84 → ¬f 92 → ¬f 108 → False := fun u11 u12 u19 u20 u27 u31 u76 u84 u92 u108 => q355485 u11 u12 u19 u20 u27 (fun tmp => q1577 u12 u20 u27 tmp) u31 u76 u84 u92 u108
    have q355490 : ¬f 11 → f 12 → ¬f 19 → f 20 → f 27 → f 76 → f 84 → ¬f 92 → f 95 → f 96 → ¬f 108 → False := fun u11 u12 u19 u20 u27 u76 u84 u92 u95 u96 u108 => q355486 u11 u12 u19 u20 u27 (fun tmp => q5554 tmp u95 u96) u76 u84 u92 u108
    have q355492 : ¬f 11 → f 12 → ¬f 19 → f 20 → f 27 → ¬f 32 → f 76 → f 84 → ¬f 92 → f 96 → ¬f 108 → False := fun u11 u12 u19 u20 u27 u32 u76 u84 u92 u96 u108 => q99530 u32 u76 (fun tmp => q355490 u11 u12 u19 u20 u27 u76 u84 u92 tmp u96 u108) u96
    have q355496 : ¬f 11 → f 12 → ¬f 19 → f 20 → f 27 → f 76 → f 84 → ¬f 92 → f 96 → ¬f 108 → False := fun u11 u12 u19 u20 u27 u76 u84 u92 u96 u108 => q355492 u11 u12 u19 u20 u27 (fun tmp => q8693 u12 u20 tmp u76 u84 u96) u76 u84 u92 u96 u108
    have q355497 : ¬f 11 → f 12 → ¬f 19 → f 20 → f 27 → f 76 → f 84 → f 96 → ¬f 108 → False := fun u11 u12 u19 u20 u27 u76 u84 u96 u108 => q355496 u11 u12 u19 u20 u27 u76 u84 (fun tmp => q5434 u76 u84 tmp u96) u96 u108
    have q355500 : f 12 → ¬f 19 → f 20 → f 27 → f 76 → f 84 → f 96 → ¬f 108 → False := fun u12 u19 u20 u27 u76 u84 u96 u108 => q355497 (fun tmp => q588 tmp u12 u27) u12 u19 u20 u27 u76 u84 u96 u108
    have q355716 : f 12 → ¬f 19 → f 20 → f 27 → f 76 → f 84 → f 96 → False := fun u12 u19 u20 u27 u76 u84 u96 => q355500 u12 u19 u20 u27 u76 u84 u96 (fun tmp => q6165 u76 tmp)
    have q355882 : f 19 → f 20 → f 27 → ¬f 87 → False := fun u19 u20 u27 u87 => q17255 (fun tmp => q1035 u19 u20 tmp u27) u87
    have q355886 : f 12 → f 20 → f 27 → f 76 → f 84 → ¬f 87 → f 96 → False := fun u12 u20 u27 u76 u84 u87 u96 => q355716 u12 (fun tmp => q355882 tmp u20 u27 u87) u20 u27 u76 u84 u96
    have q355898 : f 12 → f 20 → f 27 → f 76 → f 84 → f 95 → f 96 → False := fun u12 u20 u27 u76 u84 u95 u96 => q355886 u12 u20 u27 u76 u84 (fun tmp => q5550 tmp u95 u96) u96
    have q355899 : f 12 → f 20 → f 27 → ¬f 32 → f 76 → f 84 → f 96 → False := fun u12 u20 u27 u32 u76 u84 u96 => q99530 u32 u76 (fun tmp => q355898 u12 u20 u27 u76 u84 tmp u96) u96
    have q355900 : f 12 → f 20 → f 27 → f 76 → f 84 → f 96 → False := fun u12 u20 u27 u76 u84 u96 => q355899 u12 u20 u27 (fun tmp => q8693 u12 u20 tmp u76 u84 u96) u76 u84 u96
    have q356275 : ¬f 19 → f 83 → ¬f 91 → f 95 → f 119 → False := fun u19 u83 u91 u95 u119 => q5032 u19 u83 (fun tmp => q5209 u83 tmp u95 u119) u91
    have q382090 : f 20 → ¬f 24 → f 27 → ¬f 31 → f 39 → ¬f 55 → ¬f 87 → False := fun u20 u24 u27 u31 u39 u55 u87 => q17255 (fun tmp => q223948 u20 tmp u24 u27 u31 u39 u55 u87) u87
    have q411438 : f 51 → c 27 9 → False := fun u51 u929 => q190726 (fun tmp => q2974 u51 tmp) u929
    have q411439 : ¬f 50 → f 51 → ¬f 53 → c 24 7 → False := fun u50 u51 u53 u897 => q190718 u50 u53 u897 (fun tmp => q411438 u51 tmp)
    have q417165 : ¬f 2 → ¬f 3 → f 34 → ¬f 51 → ¬f 53 → ¬f 57 → False := fun u2 u3 u34 u51 u53 u57 => q55590 u2 u3 (fun tmp => q1957 u34 tmp) u51 u53 u57
    have q417166 : ¬f 3 → f 34 → ¬f 51 → ¬f 53 → ¬f 57 → False := fun u3 u34 u51 u53 u57 => q417165 (fun tmp => q1958 tmp u34) u3 u34 u51 u53 u57
    have q422228 : f 3 → ¬c 4 2 → False := fun u3 u692 => q190517 (fun tmp => q13 tmp u3) u692
    have q422229 : ¬c 4 2 → False := fun u692 => q190515 (fun tmp => q422228 tmp u692) u692
    have q422448 : ¬f 32 → f 76 → ¬f 80 → ¬f 94 → f 96 → False := fun u32 u76 u80 u94 u96 => q5618 u32 u80 (fun tmp => q5437 u76 tmp u96) u94 u96
    have q422449 : ¬f 32 → f 76 → ¬f 94 → f 96 → False := fun u32 u76 u94 u96 => q422448 u32 u76 (fun tmp => q4879 u76 tmp u96) u94 u96
    have q442865 : ¬f 60 → f 91 → ¬f 92 → f 107 → ¬f 108 → False := fun u60 u91 u92 u107 u108 => q6874 u60 u92 u108 (fun tmp => q6807 u91 u107 tmp)
    have q452898 : ¬f 10 → ¬f 18 → f 22 → f 26 → ¬f 28 → ¬f 58 → f 62 → ¬f 90 → False := fun u10 u18 u22 u26 u28 u58 u62 u90 => q1482 u10 u18 u26 u28 (fun tmp => q1714 u22 u26 tmp u62) u58 u90
    have q452899 : ¬f 10 → f 20 → f 22 → f 26 → ¬f 28 → ¬f 58 → f 62 → ¬f 90 → False := fun u10 u20 u22 u26 u28 u58 u62 u90 => q452898 u10 (fun tmp => q985 tmp u20 u22 u26) u22 u26 u28 u58 u62 u90
    have q457820 : f 23 → ¬f 47 → ¬f 55 → ¬f 103 → False := fun u23 u47 u55 u103 => q17310 (fun tmp => q127053 u23 tmp u47 u55 u103) u103
    have q509509 : ¬f 20 → f 76 → ¬f 83 → f 84 → ¬f 92 → False := fun u20 u76 u83 u84 u92 => q117661 u20 (fun tmp => q4307 tmp u76 u84) u83 u92
    have q509510 : ¬f 20 → f 76 → ¬f 83 → f 84 → f 96 → False := fun u20 u76 u83 u84 u96 => q509509 u20 u76 u83 u84 (fun tmp => q5434 u76 u84 tmp u96)
    have q509511 : ¬f 20 → f 76 → ¬f 83 → f 96 → False := fun u20 u76 u83 u96 => q17224 u20 (fun tmp => q509510 u20 u76 u83 tmp u96)
    have q509512 : f 52 → f 60 → f 76 → ¬f 83 → f 96 → False := fun u52 u60 u76 u83 u96 => q509511 (fun tmp => q3205 tmp u52 u60) u76 u83 u96
    have q509703 : ¬f 48 → ¬f 80 → f 95 → f 96 → f 102 → ¬f 111 → False := fun u48 u80 u95 u96 u102 u111 => q6348 u48 u80 (fun tmp => q105908 u95 u96 u102 tmp) u111
    have q510057 : ¬f 52 → f 68 → f 76 → False := fun u52 u68 u76 => q2111 u52 (fun tmp => q4308 u68 u76 tmp)
    have q510093 : f 20 → f 23 → f 27 → ¬f 52 → ¬f 84 → ¬f 90 → False := fun u20 u23 u27 u52 u84 u90 => q17269 (fun tmp => q304243 u20 u23 tmp u27 u52 u84) u90
    have q510095 : f 23 → f 27 → ¬f 52 → ¬f 84 → ¬f 90 → False := fun u23 u27 u52 u84 u90 => q17224 (fun tmp => q510093 tmp u23 u27 u52 u84 u90) u84
    have q510099 : f 27 → ¬f 52 → ¬f 84 → ¬f 87 → ¬f 90 → False := fun u27 u52 u84 u87 u90 => q17255 (fun tmp => q510095 tmp u27 u52 u84 u90) u87
    have q510100 : f 27 → ¬f 52 → ¬f 84 → ¬f 90 → f 95 → f 96 → False := fun u27 u52 u84 u90 u95 u96 => q510099 u27 u52 u84 (fun tmp => q5550 tmp u95 u96) u90
    have q510101 : ¬f 52 → ¬f 84 → ¬f 90 → ¬f 91 → f 95 → f 96 → False := fun u52 u84 u90 u91 u95 u96 => q17282 (fun tmp => q510100 tmp u52 u84 u90 u95 u96) u91
    have q510102 : ¬f 52 → ¬f 84 → ¬f 90 → f 95 → f 96 → False := fun u52 u84 u90 u95 u96 => q510101 u52 u84 u90 (fun tmp => q5547 tmp u95 u96) u95 u96
    have q510124 : f 23 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 91 → False := fun u23 u28 u52 u84 u91 => q17282 (fun tmp => q116515 u23 tmp u28 u52 u84) u91
    have q510133 : ¬f 32 → f 74 → f 76 → f 90 → f 96 → f 122 → False := fun u32 u74 u76 u90 u96 u122 => q422449 u32 u76 (fun tmp => q5347 u74 u90 tmp u122) u96
    have q510134 : ¬f 32 → ¬f 60 → f 74 → f 76 → f 90 → ¬f 92 → f 96 → ¬f 108 → ¬f 123 → False := fun u32 u60 u74 u76 u90 u92 u96 u108 u123 => q6876 u60 u92 u108 (fun tmp => q510133 u32 u74 u76 u90 u96 tmp) u123
    have q510136 : f 20 → f 27 → f 28 → ¬f 32 → f 74 → f 76 → f 90 → ¬f 92 → f 96 → ¬f 108 → ¬f 123 → False := fun u20 u27 u28 u32 u74 u76 u90 u92 u96 u108 u123 => q510134 u32 (fun tmp => q1578 u20 u27 u28 tmp) u74 u76 u90 u92 u96 u108 u123
    have q510137 : f 20 → f 23 → f 27 → ¬f 32 → ¬f 52 → f 74 → f 76 → ¬f 84 → f 90 → ¬f 91 → ¬f 92 → f 96 → ¬f 108 → ¬f 123 → False := fun u20 u23 u27 u32 u52 u74 u76 u84 u90 u91 u92 u96 u108 u123 => q510124 u23 (fun tmp => q510136 u20 u27 tmp u32 u74 u76 u90 u92 u96 u108 u123) u52 u84 u91
    have q510139 : f 20 → f 23 → f 27 → ¬f 32 → ¬f 52 → f 74 → f 76 → ¬f 84 → ¬f 91 → ¬f 92 → f 95 → f 96 → ¬f 108 → ¬f 123 → False := fun u20 u23 u27 u32 u52 u74 u76 u84 u91 u92 u95 u96 u108 u123 => q510102 u52 u84 (fun tmp => q510137 u20 u23 u27 u32 u52 u74 u76 u84 tmp u91 u92 u96 u108 u123) u95 u96
    have q510140 : f 20 → f 23 → f 27 → ¬f 32 → ¬f 52 → f 74 → f 75 → f 76 → ¬f 84 → ¬f 91 → ¬f 92 → f 95 → f 96 → f 107 → ¬f 108 → False := fun u20 u23 u27 u32 u52 u74 u75 u76 u84 u91 u92 u95 u96 u107 u108 => q510139 u20 u23 u27 u32 u52 u74 u76 u84 u91 u92 u95 u96 u108 (fun tmp => q6126 u75 u107 tmp)
    have q510141 : ¬f 11 → f 20 → f 23 → f 27 → ¬f 32 → ¬f 52 → f 74 → f 75 → f 76 → ¬f 84 → ¬f 91 → ¬f 92 → f 95 → f 96 → ¬f 108 → False := fun u11 u20 u23 u27 u32 u52 u74 u75 u76 u84 u91 u92 u95 u96 u108 => q144046 u11 u27 u75 u95 (fun tmp => q510140 u20 u23 u27 u32 u52 u74 u75 u76 u84 u91 u92 u95 u96 tmp u108)
    have q510142 : f 20 → f 23 → f 27 → ¬f 32 → ¬f 52 → f 74 → f 75 → f 76 → ¬f 84 → ¬f 91 → ¬f 92 → f 95 → f 96 → ¬f 108 → False := fun u20 u23 u27 u32 u52 u74 u75 u76 u84 u91 u92 u95 u96 u108 => q510141 (fun tmp => q610 tmp u27 u75) u20 u23 u27 u32 u52 u74 u75 u76 u84 u91 u92 u95 u96 u108
    have q510143 : ¬f 12 → f 20 → f 23 → f 27 → ¬f 32 → ¬f 52 → ¬f 68 → f 75 → f 76 → ¬f 80 → ¬f 84 → ¬f 91 → ¬f 92 → f 95 → f 96 → ¬f 108 → False := fun u12 u20 u23 u27 u32 u52 u68 u75 u76 u80 u84 u91 u92 u95 u96 u108 => q4706 u12 u68 (fun tmp => q510142 u20 u23 u27 u32 u52 tmp u75 u76 u84 u91 u92 u95 u96 u108) u76 u80 u92 u108
    have q510144 : ¬f 12 → f 20 → f 23 → f 27 → ¬f 32 → ¬f 52 → ¬f 68 → f 76 → ¬f 80 → ¬f 84 → ¬f 91 → ¬f 92 → f 95 → f 96 → ¬f 108 → False := fun u12 u20 u23 u27 u32 u52 u68 u76 u80 u84 u91 u92 u95 u96 u108 => q4707 u12 u68 (fun tmp => q510143 u12 u20 u23 u27 u32 u52 u68 tmp u76 u80 u84 u91 u92 u95 u96 u108) u76 u80 u92 u108
    have q510145 : ¬f 12 → f 20 → f 23 → f 27 → ¬f 32 → ¬f 52 → f 76 → ¬f 80 → ¬f 84 → ¬f 91 → ¬f 92 → f 95 → f 96 → ¬f 108 → False := fun u12 u20 u23 u27 u32 u52 u76 u80 u84 u91 u92 u95 u96 u108 => q510144 u12 u20 u23 u27 u32 u52 (fun tmp => q510057 u52 tmp u76) u76 u80 u84 u91 u92 u95 u96 u108
    have q510146 : ¬f 12 → f 16 → f 20 → f 23 → f 27 → ¬f 32 → ¬f 52 → f 76 → ¬f 84 → ¬f 91 → ¬f 92 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u20 u23 u27 u32 u52 u76 u84 u91 u92 u95 u96 u108 => q510145 u12 u20 u23 u27 u32 u52 u76 (fun tmp => q452 u16 tmp) u84 u91 u92 u95 u96 u108
    have q510150 : ¬f 12 → f 16 → f 23 → f 27 → ¬f 32 → ¬f 52 → f 76 → ¬f 84 → ¬f 91 → ¬f 92 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u23 u27 u32 u52 u76 u84 u91 u92 u95 u96 u108 => q17224 (fun tmp => q510146 u12 u16 tmp u23 u27 u32 u52 u76 u84 u91 u92 u95 u96 u108) u84
    have q510152 : ¬f 12 → f 16 → f 23 → f 27 → ¬f 32 → ¬f 52 → f 76 → ¬f 84 → ¬f 91 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u23 u27 u32 u52 u76 u84 u91 u95 u96 u108 => q510150 u12 u16 u23 u27 u32 u52 u76 u84 u91 (fun tmp => q5437 u76 tmp u96) u95 u96 u108
    have q510153 : ¬f 12 → f 16 → f 23 → f 27 → ¬f 32 → ¬f 52 → ¬f 84 → ¬f 91 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u23 u27 u32 u52 u84 u91 u95 u96 u108 => q17171 u12 (fun tmp => q510152 u12 u16 u23 u27 u32 u52 tmp u84 u91 u95 u96 u108)
    have q510155 : ¬f 12 → f 16 → f 27 → ¬f 32 → ¬f 52 → ¬f 84 → ¬f 87 → ¬f 91 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u27 u32 u52 u84 u87 u91 u95 u96 u108 => q17255 (fun tmp => q510153 u12 u16 tmp u27 u32 u52 u84 u91 u95 u96 u108) u87
    have q510156 : ¬f 12 → f 16 → f 27 → ¬f 32 → ¬f 52 → ¬f 84 → ¬f 91 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u27 u32 u52 u84 u91 u95 u96 u108 => q510155 u12 u16 u27 u32 u52 u84 (fun tmp => q5550 tmp u95 u96) u91 u95 u96 u108
    have q510157 : ¬f 12 → f 16 → ¬f 32 → ¬f 52 → ¬f 84 → ¬f 91 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u32 u52 u84 u91 u95 u96 u108 => q17282 (fun tmp => q510156 u12 u16 tmp u32 u52 u84 u91 u95 u96 u108) u91
    have q510158 : ¬f 12 → f 16 → ¬f 32 → ¬f 52 → ¬f 84 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u32 u52 u84 u95 u96 u108 => q510157 u12 u16 u32 u52 u84 (fun tmp => q5547 tmp u95 u96) u95 u96 u108
    have q510314 : ¬f 56 → f 95 → f 123 → False := fun u56 u95 u123 => q6701 u56 (fun tmp => q6991 u95 tmp u123)
    have q510318 : ¬f 56 → ¬f 60 → ¬f 92 → f 95 → ¬f 108 → False := fun u56 u60 u92 u95 u108 => q6874 u60 u92 u108 (fun tmp => q510314 u56 u95 tmp)
    have q510323 : f 52 → ¬f 56 → f 76 → ¬f 83 → ¬f 92 → f 95 → f 96 → ¬f 108 → False := fun u52 u56 u76 u83 u92 u95 u96 u108 => q510318 u56 (fun tmp => q509512 u52 tmp u76 u83 u96) u92 u95 u108
    have q510324 : f 20 → f 52 → f 76 → ¬f 83 → ¬f 92 → f 95 → f 96 → ¬f 108 → False := fun u20 u52 u76 u83 u92 u95 u96 u108 => q510323 u52 (fun tmp => q3202 u20 u52 tmp) u76 u83 u92 u95 u96 u108
    have q510326 : ¬f 12 → f 16 → f 20 → ¬f 32 → f 76 → ¬f 83 → ¬f 84 → ¬f 92 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u20 u32 u76 u83 u84 u92 u95 u96 u108 => q510158 u12 u16 u32 (fun tmp => q510324 u20 tmp u76 u83 u92 u95 u96 u108) u84 u95 u96 u108
    have q510333 : ¬f 12 → f 16 → ¬f 32 → f 76 → ¬f 83 → ¬f 84 → ¬f 92 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u32 u76 u83 u84 u92 u95 u96 u108 => q17224 (fun tmp => q510326 u12 u16 tmp u32 u76 u83 u84 u92 u95 u96 u108) u84
    have q510334 : ¬f 12 → f 16 → ¬f 32 → f 76 → ¬f 83 → ¬f 84 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u32 u76 u83 u84 u95 u96 u108 => q510333 u12 u16 u32 u76 u83 u84 (fun tmp => q5437 u76 tmp u96) u95 u96 u108
    have q510335 : ¬f 12 → f 16 → ¬f 32 → ¬f 83 → ¬f 84 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u32 u83 u84 u95 u96 u108 => q17171 u12 (fun tmp => q510334 u12 u16 u32 tmp u83 u84 u95 u96 u108)
    have q510343 : ¬f 12 → f 16 → ¬f 32 → ¬f 84 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u32 u84 u95 u96 u108 => q510335 u12 u16 u32 (fun tmp => q189638 tmp u95 u96) u84 u95 u96 u108
    have q510345 : ¬f 12 → ¬f 75 → f 76 → f 78 → ¬f 80 → ¬f 92 → ¬f 108 → f 110 → False := fun u12 u75 u76 u78 u80 u92 u108 u110 => q4709 u12 (fun tmp => q4771 tmp u78 u110) u75 u76 u80 u92 u108
    have q510346 : ¬f 12 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → f 95 → f 96 → ¬f 108 → ¬f 109 → f 110 → False := fun u12 u75 u76 u80 u92 u95 u96 u108 u109 u110 => q80321 (fun tmp => q510345 u12 u75 u76 tmp u80 u92 u108 u110) u95 u96 u109
    have q510347 : ¬f 12 → f 27 → f 76 → ¬f 80 → ¬f 91 → ¬f 92 → f 95 → f 96 → ¬f 107 → ¬f 108 → ¬f 109 → f 110 → f 111 → False := fun u12 u27 u76 u80 u91 u92 u95 u96 u107 u108 u109 u110 u111 => q510346 u12 (fun tmp => q144842 u27 tmp u91 u107 u111) u76 u80 u92 u95 u96 u108 u109 u110
    have q510348 : ¬f 12 → f 27 → f 76 → ¬f 80 → ¬f 91 → ¬f 92 → f 95 → f 96 → ¬f 107 → ¬f 108 → f 110 → f 111 → False := fun u12 u27 u76 u80 u91 u92 u95 u96 u107 u108 u110 u111 => q510347 u12 u27 u76 u80 u91 u92 u95 u96 u107 u108 (fun tmp => q6270 tmp u111) u110 u111
    have q510349 : ¬f 12 → f 27 → ¬f 48 → f 76 → ¬f 80 → ¬f 91 → ¬f 92 → f 95 → f 96 → ¬f 108 → f 110 → f 111 → False := fun u12 u27 u48 u76 u80 u91 u92 u95 u96 u108 u110 u111 => q510348 u12 u27 u76 u80 u91 u92 u95 u96 (fun tmp => q57335 u48 u80 tmp u108) u108 u110 u111
    have q510350 : ¬f 12 → f 27 → ¬f 48 → f 76 → ¬f 80 → ¬f 91 → ¬f 92 → f 95 → f 96 → ¬f 108 → f 110 → False := fun u12 u27 u48 u76 u80 u91 u92 u95 u96 u108 u110 => q113294 u48 u96 u108 (fun tmp => q510349 u12 u27 u48 u76 u80 u91 u92 u95 u96 u108 u110 tmp)
    have q510351 : ¬f 12 → f 27 → ¬f 48 → f 76 → ¬f 80 → ¬f 91 → ¬f 92 → f 95 → f 96 → ¬f 108 → False := fun u12 u27 u48 u76 u80 u91 u92 u95 u96 u108 => q55311 u48 u76 u108 (fun tmp => q510350 u12 u27 u48 u76 u80 u91 u92 u95 u96 u108 tmp)
    have q510354 : ¬f 12 → f 16 → f 27 → f 32 → f 76 → ¬f 80 → ¬f 91 → ¬f 92 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u27 u32 u76 u80 u91 u92 u95 u96 u108 => q510351 u12 u27 (fun tmp => q884 u16 u32 tmp) u76 u80 u91 u92 u95 u96 u108
    have q510355 : ¬f 12 → f 16 → f 27 → f 76 → ¬f 80 → ¬f 84 → ¬f 91 → ¬f 92 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u27 u76 u80 u84 u91 u92 u95 u96 u108 => q510343 u12 u16 (fun tmp => q510354 u12 u16 u27 tmp u76 u80 u91 u92 u95 u96 u108) u84 u95 u96 u108
    have q510356 : ¬f 12 → f 16 → f 27 → f 76 → ¬f 80 → ¬f 84 → ¬f 91 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u27 u76 u80 u84 u91 u95 u96 u108 => q510355 u12 u16 u27 u76 u80 u84 u91 (fun tmp => q5437 u76 tmp u96) u95 u96 u108
    have q510359 : ¬f 12 → f 16 → f 27 → f 76 → ¬f 84 → ¬f 91 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u27 u76 u84 u91 u95 u96 u108 => q510356 u12 u16 u27 u76 (fun tmp => q452 u16 tmp) u84 u91 u95 u96 u108
    have q510363 : ¬f 12 → f 16 → f 76 → ¬f 84 → ¬f 91 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u76 u84 u91 u95 u96 u108 => q17282 (fun tmp => q510359 u12 u16 tmp u76 u84 u91 u95 u96 u108) u91
    have q510364 : ¬f 12 → f 16 → f 76 → ¬f 84 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u76 u84 u95 u96 u108 => q510363 u12 u16 u76 u84 (fun tmp => q5547 tmp u95 u96) u95 u96 u108
    have q510368 : ¬f 12 → f 16 → ¬f 84 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u84 u95 u96 u108 => q17171 u12 (fun tmp => q510364 u12 u16 tmp u84 u95 u96 u108)
    have q510373 : f 16 → f 32 → ¬f 80 → f 107 → ¬f 108 → False := fun u16 u32 u80 u107 u108 => q57335 (fun tmp => q884 u16 u32 tmp) u80 u107 u108
    have q510374 : f 16 → f 32 → f 107 → ¬f 108 → False := fun u16 u32 u107 u108 => q510373 u16 u32 (fun tmp => q452 u16 tmp) u107 u108
    have q510375 : ¬f 10 → ¬f 20 → ¬f 68 → f 74 → ¬f 83 → f 84 → ¬f 92 → f 94 → ¬f 106 → False := fun u10 u20 u68 u74 u83 u84 u92 u94 u106 => q5085 u20 u68 (fun tmp => q354296 u10 u74 tmp u94 u106) u83 u84 u92
    have q510376 : ¬f 10 → ¬f 20 → f 48 → ¬f 68 → f 74 → ¬f 83 → f 84 → ¬f 92 → f 94 → f 107 → False := fun u10 u20 u48 u68 u74 u83 u84 u92 u94 u107 => q510375 u10 u20 u68 u74 u83 u84 u92 u94 (fun tmp => q16372 u48 tmp u107)
    have q510377 : ¬f 10 → f 48 → ¬f 68 → f 74 → ¬f 83 → f 84 → ¬f 92 → f 94 → f 107 → False := fun u10 u48 u68 u74 u83 u84 u92 u94 u107 => q510376 u10 (fun tmp => q10948 tmp u48 u84 u107) u48 u68 u74 u83 u84 u92 u94 u107
    have q510378 : f 48 → ¬f 68 → f 74 → ¬f 83 → f 84 → ¬f 92 → f 94 → f 107 → False := fun u48 u68 u74 u83 u84 u92 u94 u107 => q510377 (fun tmp => q7793 tmp u48 u74 u107) u48 u68 u74 u83 u84 u92 u94 u107
    have q510379 : ¬f 68 → f 74 → ¬f 83 → f 84 → ¬f 92 → f 94 → f 96 → f 107 → ¬f 108 → ¬f 111 → False := fun u68 u74 u83 u84 u92 u94 u96 u107 u108 u111 => q113294 (fun tmp => q510378 tmp u68 u74 u83 u84 u92 u94 u107) u96 u108 u111
    have q510424 : ¬f 68 → f 74 → f 84 → ¬f 92 → f 94 → f 95 → f 96 → f 107 → ¬f 108 → ¬f 111 → False := fun u68 u74 u84 u92 u94 u95 u96 u107 u108 u111 => q510379 u68 u74 (fun tmp => q189638 tmp u95 u96) u84 u92 u94 u96 u107 u108 u111
    have q510431 : ¬f 32 → ¬f 68 → f 74 → ¬f 80 → f 84 → ¬f 92 → f 95 → f 96 → f 107 → ¬f 108 → ¬f 111 → False := fun u32 u68 u74 u80 u84 u92 u95 u96 u107 u108 u111 => q5618 u32 u80 u92 (fun tmp => q510424 u68 u74 u84 u92 tmp u95 u96 u107 u108 u111) u96
    have q510432 : f 16 → ¬f 68 → f 74 → ¬f 80 → f 84 → ¬f 92 → f 95 → f 96 → f 107 → ¬f 108 → ¬f 111 → False := fun u16 u68 u74 u80 u84 u92 u95 u96 u107 u108 u111 => q510431 (fun tmp => q510374 u16 tmp u107 u108) u68 u74 u80 u84 u92 u95 u96 u107 u108 u111
    have q510434 : f 16 → ¬f 68 → f 74 → f 84 → ¬f 92 → f 95 → f 96 → f 107 → ¬f 108 → ¬f 111 → False := fun u16 u68 u74 u84 u92 u95 u96 u107 u108 u111 => q510432 u16 u68 u74 (fun tmp => q452 u16 tmp) u84 u92 u95 u96 u107 u108 u111
    have q510435 : f 16 → ¬f 68 → f 74 → f 76 → f 84 → f 95 → f 96 → f 107 → ¬f 108 → ¬f 111 → False := fun u16 u68 u74 u76 u84 u95 u96 u107 u108 u111 => q510434 u16 u68 u74 u84 (fun tmp => q5434 u76 u84 tmp u96) u95 u96 u107 u108 u111
    have q510501 : f 16 → ¬f 68 → f 74 → f 75 → f 76 → f 84 → f 95 → f 96 → f 107 → ¬f 108 → False := fun u16 u68 u74 u75 u76 u84 u95 u96 u107 u108 => q510435 u16 u68 u74 u76 u84 u95 u96 u107 u108 (fun tmp => q6122 u75 u107 tmp)
    have q510503 : ¬f 11 → f 16 → f 27 → ¬f 68 → f 74 → f 75 → f 76 → f 84 → f 95 → f 96 → ¬f 108 → False := fun u11 u16 u27 u68 u74 u75 u76 u84 u95 u96 u108 => q144046 u11 u27 u75 u95 (fun tmp => q510501 u16 u68 u74 u75 u76 u84 u95 u96 tmp u108)
    have q510504 : f 16 → f 27 → ¬f 68 → f 74 → f 75 → f 76 → f 84 → f 95 → f 96 → ¬f 108 → False := fun u16 u27 u68 u74 u75 u76 u84 u95 u96 u108 => q510503 (fun tmp => q610 tmp u27 u75) u16 u27 u68 u74 u75 u76 u84 u95 u96 u108
    have q510505 : ¬f 12 → f 16 → f 27 → ¬f 68 → f 75 → f 76 → ¬f 80 → f 84 → ¬f 92 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u27 u68 u75 u76 u80 u84 u92 u95 u96 u108 => q4706 u12 u68 (fun tmp => q510504 u16 u27 u68 tmp u75 u76 u84 u95 u96 u108) u76 u80 u92 u108
    have q510506 : ¬f 12 → f 16 → f 27 → ¬f 68 → f 76 → ¬f 80 → f 84 → ¬f 92 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u27 u68 u76 u80 u84 u92 u95 u96 u108 => q4707 u12 u68 (fun tmp => q510505 u12 u16 u27 u68 tmp u76 u80 u84 u92 u95 u96 u108) u76 u80 u92 u108
    have q510507 : ¬f 12 → f 16 → f 27 → ¬f 68 → f 76 → ¬f 80 → f 84 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u27 u68 u76 u80 u84 u95 u96 u108 => q510506 u12 u16 u27 u68 u76 u80 u84 (fun tmp => q5434 u76 u84 tmp u96) u95 u96 u108
    have q510508 : ¬f 12 → f 16 → f 27 → f 76 → ¬f 80 → f 84 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u27 u76 u80 u84 u95 u96 u108 => q510507 u12 u16 u27 (fun tmp => q304200 u12 tmp u84) u76 u80 u84 u95 u96 u108
    have q510510 : ¬f 12 → f 16 → f 27 → f 76 → ¬f 80 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u27 u76 u80 u95 u96 u108 => q510368 u12 u16 (fun tmp => q510508 u12 u16 u27 u76 u80 tmp u95 u96 u108) u95 u96 u108
    have q510516 : ¬f 12 → f 16 → f 27 → f 76 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u27 u76 u95 u96 u108 => q510510 u12 u16 u27 u76 (fun tmp => q452 u16 tmp) u95 u96 u108
    have q510522 : ¬f 12 → f 16 → f 76 → ¬f 91 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u76 u91 u95 u96 u108 => q17282 (fun tmp => q510516 u12 u16 tmp u76 u95 u96 u108) u91
    have q510523 : ¬f 12 → f 16 → f 76 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u76 u95 u96 u108 => q510522 u12 u16 u76 (fun tmp => q5547 tmp u95 u96) u95 u96 u108
    have q510525 : ¬f 12 → f 16 → f 95 → f 96 → ¬f 108 → False := fun u12 u16 u95 u96 u108 => q17171 u12 (fun tmp => q510523 u12 u16 tmp u95 u96 u108)
    have q510805 : ¬f 50 → ¬f 53 → c 24 7 → False := fun u50 u53 u897 => q190721 u50 (fun tmp => q411439 u50 tmp u53 u897) u53 u897
    have q510806 : ¬f 53 → c 24 7 → c 25 7 → False := fun u53 u897 u907 => q510805 (fun tmp => q112816 tmp u907) u53 u897
    have q510807 : ¬f 53 → c 24 7 → False := fun u53 u897 => q18560 u897 (fun tmp => q510806 u53 u897 tmp)
    have q510901 : ¬f 12 → f 108 → False := fun u12 u108 => q17171 u12 (fun tmp => q6165 tmp u108)
    have q510917 : ¬f 12 → f 16 → f 95 → f 96 → False := fun u12 u16 u95 u96 => q510525 u12 u16 u95 u96 (fun tmp => q510901 u12 tmp)
    have q511411 : f 70 → f 94 → f 95 → f 96 → ¬f 109 → False := fun u70 u94 u95 u96 u109 => q80321 (fun tmp => q4773 u70 tmp u94) u95 u96 u109
    have q511412 : ¬f 38 → f 94 → f 95 → f 96 → ¬f 109 → ¬f 110 → False := fun u38 u94 u95 u96 u109 u110 => q117182 u38 (fun tmp => q511411 tmp u94 u95 u96 u109) u110
    have q511413 : ¬f 38 → f 94 → f 95 → f 96 → ¬f 110 → f 111 → False := fun u38 u94 u95 u96 u110 u111 => q511412 u38 u94 u95 u96 (fun tmp => q6270 tmp u111) u110
    have q511414 : ¬f 38 → f 94 → f 95 → f 96 → f 108 → f 111 → False := fun u38 u94 u95 u96 u108 u111 => q511413 u38 u94 u95 u96 (fun tmp => q6311 u108 tmp u111) u111
    have q511415 : ¬f 38 → ¬f 48 → ¬f 80 → f 94 → f 95 → f 96 → f 102 → f 108 → False := fun u38 u48 u80 u94 u95 u96 u102 u108 => q509703 u48 u80 u95 u96 u102 (fun tmp => q511414 u38 u94 u95 u96 u108 tmp)
    have q511416 : ¬f 38 → ¬f 48 → ¬f 80 → f 94 → f 95 → f 96 → f 108 → False := fun u38 u48 u80 u94 u95 u96 u108 => q17308 u38 (fun tmp => q511415 u38 u48 u80 u94 u95 u96 tmp u108)
    have q511417 : f 34 → ¬f 48 → ¬f 80 → f 94 → f 95 → f 96 → f 108 → False := fun u34 u48 u80 u94 u95 u96 u108 => q511416 (fun tmp => q1953 u34 tmp) u48 u80 u94 u95 u96 u108
    have q511418 : ¬f 48 → ¬f 80 → f 94 → f 95 → f 96 → ¬f 100 → f 108 → False := fun u48 u80 u94 u95 u96 u100 u108 => q2114 (fun tmp => q511417 tmp u48 u80 u94 u95 u96 u108) u100
    have q511420 : ¬f 32 → ¬f 48 → ¬f 80 → ¬f 92 → f 95 → f 96 → ¬f 100 → f 108 → False := fun u32 u48 u80 u92 u95 u96 u100 u108 => q5618 u32 u80 u92 (fun tmp => q511418 u48 u80 tmp u95 u96 u100 u108) u96
    have q511421 : ¬f 32 → ¬f 48 → ¬f 80 → f 84 → f 95 → f 96 → ¬f 100 → f 108 → False := fun u32 u48 u80 u84 u95 u96 u100 u108 => q511420 u32 u48 u80 (fun tmp => q5435 u84 tmp u96) u95 u96 u100 u108
    have q511424 : f 16 → ¬f 32 → ¬f 48 → f 84 → f 95 → f 96 → ¬f 100 → f 108 → False := fun u16 u32 u48 u84 u95 u96 u100 u108 => q511421 u32 u48 (fun tmp => q452 u16 tmp) u84 u95 u96 u100 u108
    have q511428 : f 12 → f 16 → ¬f 48 → f 84 → f 95 → f 96 → ¬f 100 → f 108 → False := fun u12 u16 u48 u84 u95 u96 u100 u108 => q511424 u16 (fun tmp => q878 u12 u16 tmp) u48 u84 u95 u96 u100 u108
    have q511434 : f 12 → f 16 → ¬f 48 → f 84 → f 95 → f 96 → f 108 → False := fun u12 u16 u48 u84 u95 u96 u108 => q511428 u12 u16 u48 u84 u95 u96 (fun tmp => q6162 tmp u108) u108
    have q511438 : f 12 → f 16 → f 84 → f 95 → f 96 → f 108 → False := fun u12 u16 u84 u95 u96 u108 => q511434 u12 u16 (fun tmp => q879 u12 u16 tmp) u84 u95 u96 u108
    have q511439 : f 16 → f 84 → f 95 → f 96 → f 108 → False := fun u16 u84 u95 u96 u108 => q510917 (fun tmp => q511438 tmp u16 u84 u95 u96 u108) u16 u95 u96
    have q511452 : f 20 → f 23 → ¬f 24 → f 27 → ¬f 31 → f 39 → ¬f 87 → False := fun u20 u23 u24 u27 u31 u39 u87 => q382090 u20 u24 u27 u31 u39 (fun tmp => q316800 u23 u39 tmp) u87
    have q511456 : f 23 → ¬f 24 → f 27 → ¬f 31 → f 39 → ¬f 84 → ¬f 87 → False := fun u23 u24 u27 u31 u39 u84 u87 => q17224 (fun tmp => q511452 tmp u23 u24 u27 u31 u39 u87) u84
    have q511457 : f 16 → f 23 → ¬f 24 → f 27 → ¬f 31 → f 39 → ¬f 87 → f 95 → f 96 → f 108 → False := fun u16 u23 u24 u27 u31 u39 u87 u95 u96 u108 => q511456 u23 u24 u27 u31 u39 (fun tmp => q511439 u16 tmp u95 u96 u108) u87
    have q511466 : f 16 → f 23 → f 27 → ¬f 31 → f 39 → ¬f 87 → f 95 → f 96 → f 108 → False := fun u16 u23 u27 u31 u39 u87 u95 u96 u108 => q511457 u16 u23 (fun tmp => q440 u16 tmp) u27 u31 u39 u87 u95 u96 u108
    have q511469 : f 16 → f 23 → f 27 → f 39 → ¬f 87 → f 95 → f 96 → f 108 → False := fun u16 u23 u27 u39 u87 u95 u96 u108 => q511466 u16 u23 u27 (fun tmp => q5554 tmp u95 u96) u39 u87 u95 u96 u108
    have q511470 : f 16 → f 27 → f 39 → ¬f 87 → f 95 → f 96 → f 108 → False := fun u16 u27 u39 u87 u95 u96 u108 => q17255 (fun tmp => q511469 u16 tmp u27 u39 u87 u95 u96 u108) u87
    have q511471 : f 16 → f 27 → f 39 → f 95 → f 96 → f 108 → False := fun u16 u27 u39 u95 u96 u108 => q511470 u16 u27 u39 (fun tmp => q5550 tmp u95 u96) u95 u96 u108
    have q511475 : f 16 → f 39 → ¬f 91 → f 95 → f 96 → f 108 → False := fun u16 u39 u91 u95 u96 u108 => q17282 (fun tmp => q511471 u16 tmp u39 u95 u96 u108) u91
    have q511476 : f 16 → f 39 → f 95 → f 96 → f 108 → False := fun u16 u39 u95 u96 u108 => q511475 u16 u39 (fun tmp => q5547 tmp u95 u96) u95 u96 u108
    have q511481 : f 16 → f 95 → f 96 → f 108 → False := fun u16 u95 u96 u108 => q183670 (fun tmp => q511476 u16 tmp u95 u96 u108)
    have q511489 : f 34 → ¬f 102 → False := fun u34 u102 => q17308 (fun tmp => q1953 u34 tmp) u102
    have q511490 : ¬f 10 → ¬f 46 → ¬f 58 → ¬f 102 → ¬f 106 → False := fun u10 u46 u58 u102 u106 => q2514 u10 (fun tmp => q511489 tmp u102) u46 u58 u106
    have q511492 : ¬f 10 → ¬f 46 → ¬f 58 → f 78 → ¬f 106 → f 110 → False := fun u10 u46 u58 u78 u106 u110 => q511490 u10 u46 u58 (fun tmp => q6245 u78 tmp u110) u106
    have q511493 : ¬f 10 → ¬f 46 → ¬f 58 → f 78 → f 110 → False := fun u10 u46 u58 u78 u110 => q511492 u10 u46 u58 u78 (fun tmp => q6242 u78 tmp u110) u110
    have q511494 : ¬f 10 → ¬f 58 → f 62 → f 78 → f 110 → False := fun u10 u58 u62 u78 u110 => q511493 u10 (fun tmp => q2781 tmp u62 u110) u58 u78 u110
    have q511495 : ¬f 10 → f 26 → f 62 → f 78 → f 110 → False := fun u10 u26 u62 u78 u110 => q511494 u10 (fun tmp => q3635 u26 tmp u62) u62 u78 u110
    have q511496 : f 12 → f 26 → f 62 → f 78 → f 110 → False := fun u12 u26 u62 u78 u110 => q511495 (fun tmp => q542 tmp u12 u26) u26 u62 u78 u110
    have q511499 : f 12 → f 26 → f 62 → f 95 → f 96 → ¬f 109 → f 110 → False := fun u12 u26 u62 u95 u96 u109 u110 => q80321 (fun tmp => q511496 u12 u26 u62 tmp u110) u95 u96 u109
    have q511500 : f 12 → f 26 → f 95 → f 96 → ¬f 109 → f 110 → ¬f 126 → False := fun u12 u26 u95 u96 u109 u110 u126 => q17322 (fun tmp => q511499 u12 u26 tmp u95 u96 u109 u110) u126
    have q511501 : f 12 → ¬f 90 → f 95 → f 96 → ¬f 109 → f 110 → ¬f 126 → False := fun u12 u90 u95 u96 u109 u110 u126 => q17269 (fun tmp => q511500 u12 tmp u95 u96 u109 u110 u126) u90
    have q511503 : f 12 → ¬f 90 → f 95 → f 96 → f 110 → f 111 → ¬f 126 → False := fun u12 u90 u95 u96 u110 u111 u126 => q511501 u12 u90 u95 u96 (fun tmp => q6270 tmp u111) u110 u126
    have q511504 : f 12 → ¬f 90 → f 95 → f 96 → f 110 → f 111 → False := fun u12 u90 u95 u96 u110 u111 => q511503 u12 u90 u95 u96 u110 u111 (fun tmp => q191544 u95 u96 u110 tmp)
    have q511505 : f 12 → f 92 → f 95 → f 96 → f 110 → f 111 → False := fun u12 u92 u95 u96 u110 u111 => q511504 u12 (fun tmp => q5426 tmp u92 u96) u95 u96 u110 u111
    have q511509 : f 12 → ¬f 48 → f 92 → f 95 → f 96 → ¬f 108 → f 110 → False := fun u12 u48 u92 u95 u96 u108 u110 => q113294 u48 u96 u108 (fun tmp => q511505 u12 u92 u95 u96 u110 tmp)
    have q511510 : f 12 → ¬f 48 → ¬f 80 → f 92 → f 95 → f 96 → ¬f 108 → False := fun u12 u48 u80 u92 u95 u96 u108 => q6346 u48 u80 u108 (fun tmp => q511509 u12 u48 u92 u95 u96 u108 tmp)
    have q511511 : f 12 → ¬f 32 → ¬f 48 → ¬f 80 → f 95 → f 96 → ¬f 108 → False := fun u12 u32 u48 u80 u95 u96 u108 => q313238 u32 u48 u80 (fun tmp => q511510 u12 u48 u80 tmp u95 u96 u108) u96 u108
    have q511513 : f 12 → f 16 → ¬f 32 → ¬f 48 → ¬f 80 → f 95 → f 96 → False := fun u12 u16 u32 u48 u80 u95 u96 => q511511 u12 u32 u48 u80 u95 u96 (fun tmp => q511481 u16 u95 u96 tmp)
    have q511518 : f 12 → f 16 → ¬f 32 → ¬f 48 → f 95 → f 96 → False := fun u12 u16 u32 u48 u95 u96 => q511513 u12 u16 u32 u48 (fun tmp => q452 u16 tmp) u95 u96
    have q511529 : f 12 → f 16 → ¬f 48 → f 95 → f 96 → False := fun u12 u16 u48 u95 u96 => q511518 u12 u16 (fun tmp => q878 u12 u16 tmp) u48 u95 u96
    have q511534 : f 12 → f 16 → f 95 → f 96 → False := fun u12 u16 u95 u96 => q511529 u12 u16 (fun tmp => q879 u12 u16 tmp) u95 u96
    have q511535 : f 16 → f 95 → f 96 → False := fun u16 u95 u96 => q510917 (fun tmp => q511534 tmp u16 u95 u96) u16 u95 u96
    have q514239 : ¬f 7 → ¬f 21 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → False := fun u7 u21 u24 u31 u55 u87 => q17255 (fun tmp => q1305 u7 u21 tmp u24 u31 u55 u87) u87
    have q514772 : f 16 → ¬f 32 → ¬f 80 → ¬f 92 → f 96 → False := fun u16 u32 u80 u92 u96 => q5619 u32 u80 u92 (fun tmp => q511535 u16 tmp u96) u96
    have q514774 : f 12 → f 16 → ¬f 80 → ¬f 92 → f 96 → False := fun u12 u16 u80 u92 u96 => q514772 u16 (fun tmp => q878 u12 u16 tmp) u80 u92 u96
    have q515140 : f 22 → f 23 → ¬f 24 → f 26 → f 27 → ¬f 28 → ¬f 52 → ¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 92 → False := fun u22 u23 u24 u26 u27 u28 u52 u68 u82 u83 u84 u92 => q5085 (fun tmp => q55074 tmp u22 u23 u24 u26 u27 u28 u52) u68 u82 u83 u84 u92
    have q515141 : f 22 → f 23 → f 26 → f 27 → ¬f 28 → ¬f 52 → ¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 92 → False := fun u22 u23 u26 u27 u28 u52 u68 u82 u83 u84 u92 => q515140 u22 u23 (fun tmp => q1329 u22 u23 tmp) u26 u27 u28 u52 u68 u82 u83 u84 u92
    have q515142 : f 22 → f 23 → f 26 → f 27 → ¬f 28 → ¬f 52 → ¬f 68 → ¬f 83 → f 84 → ¬f 86 → ¬f 90 → ¬f 92 → False := fun u22 u23 u26 u27 u28 u52 u68 u83 u84 u86 u90 u92 => q515141 u22 u23 u26 u27 u28 u52 u68 (fun tmp => q112269 tmp u86 u90) u83 u84 u92
    have q515143 : f 22 → f 23 → f 27 → ¬f 28 → ¬f 52 → ¬f 68 → ¬f 83 → f 84 → ¬f 86 → ¬f 90 → ¬f 92 → False := fun u22 u23 u27 u28 u52 u68 u83 u84 u86 u90 u92 => q17269 (fun tmp => q515142 u22 u23 tmp u27 u28 u52 u68 u83 u84 u86 u90 u92) u90
    have q515144 : f 23 → f 27 → ¬f 28 → ¬f 52 → ¬f 68 → ¬f 83 → f 84 → ¬f 86 → ¬f 90 → ¬f 92 → False := fun u23 u27 u28 u52 u68 u83 u84 u86 u90 u92 => q17240 (fun tmp => q515143 tmp u23 u27 u28 u52 u68 u83 u84 u86 u90 u92) u86
    have q515145 : f 23 → f 27 → ¬f 28 → ¬f 52 → ¬f 68 → ¬f 83 → f 84 → ¬f 86 → ¬f 92 → f 94 → f 96 → f 126 → False := fun u23 u27 u28 u52 u68 u83 u84 u86 u92 u94 u96 u126 => q515144 u23 u27 u28 u52 u68 u83 u84 u86 (fun tmp => q5514 tmp u94 u96 u126) u92
    have q515146 : f 23 → f 27 → ¬f 28 → ¬f 52 → ¬f 68 → ¬f 83 → f 84 → ¬f 92 → f 94 → f 96 → f 126 → False := fun u23 u27 u28 u52 u68 u83 u84 u92 u94 u96 u126 => q515145 u23 u27 u28 u52 u68 u83 u84 (fun tmp => q5517 tmp u94 u96 u126) u92 u94 u96 u126
    have q515150 : f 23 → f 27 → ¬f 28 → ¬f 52 → ¬f 68 → ¬f 83 → ¬f 92 → f 94 → f 96 → f 126 → False := fun u23 u27 u28 u52 u68 u83 u92 u94 u96 u126 => q116515 u23 u27 u28 u52 (fun tmp => q515146 u23 u27 u28 u52 u68 u83 tmp u92 u94 u96 u126)
    have q515257 : ¬f 32 → ¬f 80 → f 87 → ¬f 92 → f 96 → False := fun u32 u80 u87 u92 u96 => q5619 u32 u80 u92 (fun tmp => q5550 u87 tmp u96) u96
    have q516115 : ¬f 38 → f 102 → f 126 → False := fun u38 u102 u126 => q191426 u38 (fun tmp => q6598 u102 tmp u126) u126
    have q516612 : ¬f 38 → f 126 → False := fun u38 u126 => q17308 u38 (fun tmp => q516115 u38 tmp u126)
    have q517055 : f 52 → f 60 → ¬f 68 → ¬f 83 → ¬f 92 → False := fun u52 u60 u68 u83 u92 => q117661 (fun tmp => q3205 tmp u52 u60) u68 u83 u92
    have q523147 : ¬f 38 → f 86 → f 102 → False := fun u38 u86 u102 => q54551 u38 u86 u102 (fun tmp => q6601 u86 u102 tmp)
    have q523150 : ¬f 38 → f 86 → False := fun u38 u86 => q17308 u38 (fun tmp => q523147 u38 u86 tmp)
    have q524179 : f 23 → f 39 → ¬f 47 → ¬f 103 → f 119 → False := fun u23 u39 u47 u103 u119 => q457820 u23 u47 (fun tmp => q3423 u23 u39 tmp u119) u103
    have q524180 : f 39 → ¬f 47 → ¬f 87 → ¬f 103 → f 119 → False := fun u39 u47 u87 u103 u119 => q17255 (fun tmp => q524179 tmp u39 u47 u103 u119) u87
    have q524181 : f 39 → ¬f 47 → ¬f 56 → ¬f 87 → ¬f 103 → False := fun u39 u47 u56 u87 u103 => q6701 u56 (fun tmp => q524180 u39 u47 u87 u103 tmp)
    have q524182 : f 39 → ¬f 47 → ¬f 56 → ¬f 103 → False := fun u39 u47 u56 u103 => q524181 u39 u47 u56 (fun tmp => q125052 u56 tmp) u103
    have q524190 : f 12 → f 32 → f 39 → ¬f 47 → f 76 → f 96 → ¬f 103 → False := fun u12 u32 u39 u47 u76 u96 u103 => q524182 u39 u47 (fun tmp => q8995 u12 u32 tmp u76 u96) u103
    have q524193 : f 12 → f 32 → f 39 → ¬f 47 → ¬f 48 → f 76 → ¬f 80 → f 96 → ¬f 108 → False := fun u12 u32 u39 u47 u48 u76 u80 u96 u108 => q524190 u12 u32 u39 u47 u76 u96 (fun tmp => q55896 u48 u80 tmp u108)
    have q524197 : f 12 → f 32 → f 39 → ¬f 48 → f 76 → ¬f 80 → f 96 → ¬f 108 → f 111 → False := fun u12 u32 u39 u48 u76 u80 u96 u108 u111 => q524193 u12 u32 u39 (fun tmp => q8990 u12 u32 tmp u76 u96 u111) u48 u76 u80 u96 u108
    have q524199 : f 12 → f 32 → f 39 → ¬f 48 → f 76 → ¬f 80 → f 96 → ¬f 108 → False := fun u12 u32 u39 u48 u76 u80 u96 u108 => q113294 u48 u96 u108 (fun tmp => q524197 u12 u32 u39 u48 u76 u80 u96 u108 tmp)
    have q524201 : f 12 → f 32 → ¬f 48 → f 76 → ¬f 80 → f 96 → ¬f 108 → False := fun u12 u32 u48 u76 u80 u96 u108 => q183670 (fun tmp => q524199 u12 u32 tmp u48 u76 u80 u96 u108)
    have q524206 : f 12 → f 32 → ¬f 48 → f 76 → f 96 → ¬f 108 → False := fun u12 u32 u48 u76 u96 u108 => q524201 u12 u32 u48 u76 (fun tmp => q4879 u76 tmp u96) u96 u108
    have q524207 : f 12 → f 32 → ¬f 48 → f 76 → f 96 → False := fun u12 u32 u48 u76 u96 => q524206 u12 u32 u48 u76 u96 (fun tmp => q6165 u76 tmp)
    have q524513 : f 12 → f 32 → f 76 → f 96 → False := fun u12 u32 u76 u96 => q524207 u12 u32 (fun tmp => q8991 u12 u32 tmp u76 u96) u76 u96
    have q524528 : ¬f 32 → ¬f 80 → f 83 → ¬f 92 → f 96 → False := fun u32 u80 u83 u92 u96 => q5619 u32 u80 u92 (fun tmp => q189638 u83 tmp u96) u96
    have q524529 : ¬f 32 → f 52 → f 60 → f 76 → ¬f 80 → ¬f 92 → f 96 → False := fun u32 u52 u60 u76 u80 u92 u96 => q509512 u52 u60 u76 (fun tmp => q524528 u32 u80 tmp u92 u96) u96
    have q524531 : ¬f 32 → f 52 → f 60 → f 76 → ¬f 92 → f 96 → False := fun u32 u52 u60 u76 u92 u96 => q524529 u32 u52 u60 u76 (fun tmp => q4879 u76 tmp u96) u92 u96
    have q524535 : f 12 → f 52 → f 60 → f 76 → ¬f 92 → f 96 → False := fun u12 u52 u60 u76 u92 u96 => q524531 (fun tmp => q524513 u12 tmp u76 u96) u52 u60 u76 u92 u96
    have q524656 : ¬f 32 → f 60 → f 62 → ¬f 80 → ¬f 92 → f 96 → ¬f 108 → False := fun u32 u60 u62 u80 u92 u96 u108 => q313238 u32 (fun tmp => q4064 tmp u60 u62) u80 u92 u96 u108
    have q524659 : ¬f 32 → f 60 → ¬f 80 → ¬f 92 → f 96 → ¬f 108 → ¬f 126 → False := fun u32 u60 u80 u92 u96 u108 u126 => q17322 (fun tmp => q524656 u32 u60 tmp u80 u92 u96 u108) u126
    have q524662 : ¬f 32 → f 60 → f 76 → ¬f 80 → ¬f 92 → f 96 → ¬f 126 → False := fun u32 u60 u76 u80 u92 u96 u126 => q524659 u32 u60 u80 u92 u96 (fun tmp => q6165 u76 tmp) u126
    have q524672 : f 12 → f 60 → f 76 → ¬f 80 → ¬f 92 → f 96 → ¬f 126 → False := fun u12 u60 u76 u80 u92 u96 u126 => q524662 (fun tmp => q524513 u12 tmp u76 u96) u60 u76 u80 u92 u96 u126
    have q524673 : f 12 → f 60 → f 76 → ¬f 92 → f 96 → ¬f 126 → False := fun u12 u60 u76 u92 u96 u126 => q524672 u12 u60 u76 (fun tmp => q4879 u76 tmp u96) u92 u96 u126
    have q524676 : ¬f 10 → f 22 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 84 → ¬f 90 → False := fun u10 u22 u26 u28 u30 u58 u84 u90 => q17224 (fun tmp => q95083 u10 tmp u22 u26 u28 u30 u58 u90) u84
    have q524677 : ¬f 10 → f 22 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 84 → ¬f 90 → False := fun u10 u22 u28 u30 u58 u84 u90 => q17269 (fun tmp => q524676 u10 u22 tmp u28 u30 u58 u84 u90) u90
    have q524681 : f 23 → f 27 → ¬f 28 → ¬f 52 → f 76 → ¬f 83 → f 84 → ¬f 92 → f 94 → f 96 → f 126 → False := fun u23 u27 u28 u52 u76 u83 u84 u92 u94 u96 u126 => q515150 u23 u27 u28 u52 (fun tmp => q4307 tmp u76 u84) u83 u92 u94 u96 u126
    have q524682 : ¬f 10 → f 22 → f 23 → f 27 → ¬f 28 → ¬f 30 → ¬f 52 → ¬f 58 → f 76 → ¬f 83 → ¬f 90 → ¬f 92 → f 94 → f 96 → f 126 → False := fun u10 u22 u23 u27 u28 u30 u52 u58 u76 u83 u90 u92 u94 u96 u126 => q524677 u10 u22 u28 u30 u58 (fun tmp => q524681 u23 u27 u28 u52 u76 u83 tmp u92 u94 u96 u126) u90
    have q524684 : ¬f 10 → f 22 → f 23 → f 26 → f 27 → ¬f 28 → ¬f 30 → ¬f 52 → f 60 → f 76 → ¬f 83 → ¬f 90 → ¬f 92 → f 94 → f 96 → f 126 → False := fun u10 u22 u23 u26 u27 u28 u30 u52 u60 u76 u83 u90 u92 u94 u96 u126 => q524682 u10 u22 u23 u27 u28 u30 u52 (fun tmp => q3629 u26 tmp u60) u76 u83 u90 u92 u94 u96 u126
    have q524685 : f 12 → f 22 → f 23 → f 26 → f 27 → ¬f 28 → ¬f 30 → ¬f 52 → f 60 → f 76 → ¬f 83 → ¬f 90 → ¬f 92 → f 94 → f 96 → f 126 → False := fun u12 u22 u23 u26 u27 u28 u30 u52 u60 u76 u83 u90 u92 u94 u96 u126 => q524684 (fun tmp => q542 tmp u12 u26) u22 u23 u26 u27 u28 u30 u52 u60 u76 u83 u90 u92 u94 u96 u126
    have q524686 : f 12 → f 23 → f 26 → f 27 → ¬f 28 → ¬f 30 → ¬f 52 → f 60 → f 76 → ¬f 83 → ¬f 86 → ¬f 90 → ¬f 92 → f 94 → f 96 → f 126 → False := fun u12 u23 u26 u27 u28 u30 u52 u60 u76 u83 u86 u90 u92 u94 u96 u126 => q17240 (fun tmp => q524685 u12 tmp u23 u26 u27 u28 u30 u52 u60 u76 u83 u90 u92 u94 u96 u126) u86
    have q524687 : f 12 → f 23 → f 27 → ¬f 28 → ¬f 30 → ¬f 52 → f 60 → f 76 → ¬f 83 → ¬f 86 → ¬f 90 → ¬f 92 → f 94 → f 96 → f 126 → False := fun u12 u23 u27 u28 u30 u52 u60 u76 u83 u86 u90 u92 u94 u96 u126 => q17269 (fun tmp => q524686 u12 u23 tmp u27 u28 u30 u52 u60 u76 u83 u86 u90 u92 u94 u96 u126) u90
    have q524688 : f 12 → f 23 → f 27 → ¬f 28 → ¬f 52 → f 60 → f 76 → ¬f 83 → ¬f 86 → ¬f 90 → ¬f 92 → f 94 → f 96 → f 126 → False := fun u12 u23 u27 u28 u52 u60 u76 u83 u86 u90 u92 u94 u96 u126 => q524687 u12 u23 u27 u28 (fun tmp => q5521 tmp u94 u96 u126) u52 u60 u76 u83 u86 u90 u92 u94 u96 u126
    have q524690 : f 12 → f 23 → f 27 → ¬f 28 → ¬f 52 → f 60 → f 76 → ¬f 83 → ¬f 90 → ¬f 92 → f 94 → f 96 → f 126 → False := fun u12 u23 u27 u28 u52 u60 u76 u83 u90 u92 u94 u96 u126 => q524688 u12 u23 u27 u28 u52 u60 u76 u83 (fun tmp => q5517 tmp u94 u96 u126) u90 u92 u94 u96 u126
    have q524691 : f 12 → f 23 → f 27 → ¬f 28 → ¬f 52 → f 60 → f 76 → ¬f 83 → ¬f 92 → f 94 → f 96 → f 126 → False := fun u12 u23 u27 u28 u52 u60 u76 u83 u92 u94 u96 u126 => q524690 u12 u23 u27 u28 u52 u60 u76 u83 (fun tmp => q5514 tmp u94 u96 u126) u92 u94 u96 u126
    have q524692 : f 12 → f 23 → f 27 → ¬f 28 → ¬f 52 → f 60 → f 76 → ¬f 83 → ¬f 92 → f 94 → f 96 → False := fun u12 u23 u27 u28 u52 u60 u76 u83 u92 u94 u96 => q524673 u12 u60 u76 u92 u96 (fun tmp => q524691 u12 u23 u27 u28 u52 u60 u76 u83 u92 u94 u96 tmp)
    have q524693 : f 12 → f 23 → f 27 → ¬f 52 → f 60 → f 76 → ¬f 83 → ¬f 92 → f 94 → f 96 → False := fun u12 u23 u27 u52 u60 u76 u83 u92 u94 u96 => q524692 u12 u23 u27 (fun tmp => q1580 u12 u27 tmp u60) u52 u60 u76 u83 u92 u94 u96
    have q524694 : f 12 → f 23 → ¬f 52 → f 60 → f 76 → ¬f 83 → ¬f 91 → ¬f 92 → f 94 → f 96 → False := fun u12 u23 u52 u60 u76 u83 u91 u92 u94 u96 => q17282 (fun tmp => q524693 u12 u23 tmp u52 u60 u76 u83 u92 u94 u96) u91
    have q524695 : f 12 → f 23 → ¬f 52 → f 60 → f 76 → ¬f 91 → ¬f 92 → f 94 → f 95 → f 96 → False := fun u12 u23 u52 u60 u76 u91 u92 u94 u95 u96 => q524694 u12 u23 u52 u60 u76 (fun tmp => q189638 tmp u95 u96) u91 u92 u94 u96
    have q524696 : f 12 → f 23 → ¬f 52 → f 60 → f 76 → ¬f 92 → f 94 → f 95 → f 96 → False := fun u12 u23 u52 u60 u76 u92 u94 u95 u96 => q524695 u12 u23 u52 u60 u76 (fun tmp => q5547 tmp u95 u96) u92 u94 u95 u96
    have q524697 : f 12 → f 23 → ¬f 32 → ¬f 52 → f 60 → f 76 → ¬f 80 → ¬f 92 → f 94 → f 96 → False := fun u12 u23 u32 u52 u60 u76 u80 u92 u94 u96 => q5619 u32 u80 u92 (fun tmp => q524696 u12 u23 u52 u60 u76 u92 u94 tmp u96) u96
    have q524698 : f 12 → f 23 → ¬f 32 → ¬f 52 → f 60 → f 76 → ¬f 80 → ¬f 92 → f 96 → False := fun u12 u23 u32 u52 u60 u76 u80 u92 u96 => q5618 u32 u80 u92 (fun tmp => q524697 u12 u23 u32 u52 u60 u76 u80 u92 tmp u96) u96
    have q524701 : f 12 → ¬f 32 → ¬f 52 → f 60 → f 76 → ¬f 80 → ¬f 87 → ¬f 92 → f 96 → False := fun u12 u32 u52 u60 u76 u80 u87 u92 u96 => q17255 (fun tmp => q524698 u12 tmp u32 u52 u60 u76 u80 u92 u96) u87
    have q524702 : f 12 → ¬f 32 → ¬f 52 → f 60 → f 76 → ¬f 80 → ¬f 92 → f 96 → False := fun u12 u32 u52 u60 u76 u80 u92 u96 => q524701 u12 u32 u52 u60 u76 u80 (fun tmp => q515257 u32 u80 tmp u92 u96) u92 u96
    have q524705 : f 12 → ¬f 52 → f 60 → f 76 → ¬f 80 → ¬f 92 → f 96 → False := fun u12 u52 u60 u76 u80 u92 u96 => q524702 u12 (fun tmp => q524513 u12 tmp u76 u96) u52 u60 u76 u80 u92 u96
    have q524706 : f 12 → ¬f 52 → f 60 → f 76 → ¬f 92 → f 96 → False := fun u12 u52 u60 u76 u92 u96 => q524705 u12 u52 u60 u76 (fun tmp => q4879 u76 tmp u96) u92 u96
    have q524707 : f 12 → f 60 → f 76 → ¬f 92 → f 96 → False := fun u12 u60 u76 u92 u96 => q524706 u12 (fun tmp => q524535 u12 tmp u60 u76 u92 u96) u60 u76 u92 u96
    have q524827 : f 12 → f 20 → f 23 → f 27 → ¬f 52 → ¬f 84 → False := fun u12 u20 u23 u27 u52 u84 => q116515 u23 u27 (fun tmp => q1577 u12 u20 u27 tmp) u52 u84
    have q524828 : f 12 → f 20 → f 23 → ¬f 52 → ¬f 84 → ¬f 91 → False := fun u12 u20 u23 u52 u84 u91 => q17282 (fun tmp => q524827 u12 u20 u23 tmp u52 u84) u91
    have q524831 : f 12 → f 20 → f 23 → ¬f 32 → ¬f 52 → ¬f 80 → ¬f 84 → ¬f 92 → f 96 → False := fun u12 u20 u23 u32 u52 u80 u84 u92 u96 => q524828 u12 u20 u23 u52 u84 (fun tmp => q67351 u32 u80 tmp u92 u96)
    have q524847 : f 12 → f 23 → ¬f 32 → ¬f 52 → ¬f 80 → ¬f 84 → ¬f 92 → f 96 → False := fun u12 u23 u32 u52 u80 u84 u92 u96 => q17224 (fun tmp => q524831 u12 tmp u23 u32 u52 u80 u84 u92 u96) u84
    have q524848 : f 12 → ¬f 32 → ¬f 52 → ¬f 80 → ¬f 84 → ¬f 87 → ¬f 92 → f 96 → False := fun u12 u32 u52 u80 u84 u87 u92 u96 => q17255 (fun tmp => q524847 u12 tmp u32 u52 u80 u84 u92 u96) u87
    have q524849 : f 12 → ¬f 32 → ¬f 52 → ¬f 80 → ¬f 84 → ¬f 92 → f 96 → False := fun u12 u32 u52 u80 u84 u92 u96 => q524848 u12 u32 u52 u80 u84 (fun tmp => q515257 u32 u80 tmp u92 u96) u92 u96
    have q524850 : f 12 → ¬f 52 → f 76 → ¬f 80 → ¬f 84 → ¬f 92 → f 96 → False := fun u12 u52 u76 u80 u84 u92 u96 => q524849 u12 (fun tmp => q524513 u12 tmp u76 u96) u52 u80 u84 u92 u96
    have q524851 : f 12 → ¬f 52 → f 76 → ¬f 84 → ¬f 92 → f 96 → False := fun u12 u52 u76 u84 u92 u96 => q524850 u12 u52 u76 (fun tmp => q4879 u76 tmp u96) u84 u92 u96
    have q524885 : ¬f 56 → f 95 → f 123 → False := fun u56 u95 u123 => q6701 u56 (fun tmp => q6991 u95 tmp u123)
    have q524889 : ¬f 56 → ¬f 60 → ¬f 92 → f 95 → ¬f 108 → False := fun u56 u60 u92 u95 u108 => q6874 u60 u92 u108 (fun tmp => q524885 u56 u95 tmp)
    have q524892 : ¬f 32 → ¬f 56 → ¬f 60 → ¬f 80 → ¬f 92 → f 96 → ¬f 108 → False := fun u32 u56 u60 u80 u92 u96 u108 => q5619 u32 u80 u92 (fun tmp => q524889 u56 u60 u92 tmp u108) u96
    have q524893 : f 20 → ¬f 32 → f 52 → ¬f 60 → ¬f 80 → ¬f 92 → f 96 → ¬f 108 → False := fun u20 u32 u52 u60 u80 u92 u96 u108 => q524892 u32 (fun tmp => q3202 u20 u52 tmp) u60 u80 u92 u96 u108
    have q524896 : f 12 → f 20 → ¬f 32 → ¬f 60 → f 76 → ¬f 80 → ¬f 84 → ¬f 92 → f 96 → ¬f 108 → False := fun u12 u20 u32 u60 u76 u80 u84 u92 u96 u108 => q524851 u12 (fun tmp => q524893 u20 u32 tmp u60 u80 u92 u96 u108) u76 u84 u92 u96
    have q524897 : f 12 → ¬f 32 → ¬f 60 → f 76 → ¬f 80 → ¬f 84 → ¬f 92 → f 96 → ¬f 108 → False := fun u12 u32 u60 u76 u80 u84 u92 u96 u108 => q17224 (fun tmp => q524896 u12 tmp u32 u60 u76 u80 u84 u92 u96 u108) u84
    have q524898 : f 12 → ¬f 32 → ¬f 60 → f 76 → ¬f 84 → ¬f 92 → f 96 → ¬f 108 → False := fun u12 u32 u60 u76 u84 u92 u96 u108 => q524897 u12 u32 u60 u76 (fun tmp => q4879 u76 tmp u96) u84 u92 u96 u108
    have q524899 : f 12 → ¬f 32 → ¬f 60 → f 76 → ¬f 84 → ¬f 92 → f 96 → False := fun u12 u32 u60 u76 u84 u92 u96 => q524898 u12 u32 u60 u76 u84 u92 u96 (fun tmp => q6165 u76 tmp)
    have q524902 : f 12 → ¬f 60 → f 76 → ¬f 84 → ¬f 92 → f 96 → False := fun u12 u60 u76 u84 u92 u96 => q524899 u12 (fun tmp => q524513 u12 tmp u76 u96) u60 u76 u84 u92 u96
    have q524904 : f 12 → f 76 → ¬f 84 → ¬f 92 → f 96 → False := fun u12 u76 u84 u92 u96 => q524902 u12 (fun tmp => q524707 u12 tmp u76 u92 u96) u76 u84 u92 u96
    have q524906 : f 12 → f 27 → ¬f 68 → f 76 → ¬f 83 → f 84 → ¬f 92 → f 96 → False := fun u12 u27 u68 u76 u83 u84 u92 u96 => q5081 (fun tmp => q355900 u12 tmp u27 u76 u84 u96) u68 u83 u84 u92
    have q524907 : f 12 → f 27 → f 76 → ¬f 83 → f 84 → ¬f 92 → f 96 → False := fun u12 u27 u76 u83 u84 u92 u96 => q524906 u12 u27 (fun tmp => q4307 tmp u76 u84) u76 u83 u84 u92 u96
    have q524955 : f 12 → f 76 → ¬f 83 → f 84 → ¬f 91 → ¬f 92 → f 96 → False := fun u12 u76 u83 u84 u91 u92 u96 => q17282 (fun tmp => q524907 u12 tmp u76 u83 u84 u92 u96) u91
    have q524956 : f 12 → ¬f 32 → f 76 → ¬f 80 → ¬f 83 → f 84 → ¬f 92 → f 96 → False := fun u12 u32 u76 u80 u83 u84 u92 u96 => q524955 u12 u76 u83 u84 (fun tmp => q311151 u32 u80 u84 tmp u96) u92 u96
    have q524957 : f 12 → ¬f 32 → f 76 → ¬f 80 → f 84 → ¬f 92 → f 95 → f 96 → False := fun u12 u32 u76 u80 u84 u92 u95 u96 => q524956 u12 u32 u76 u80 (fun tmp => q189638 tmp u95 u96) u84 u92 u96
    have q524958 : f 12 → ¬f 32 → f 76 → ¬f 80 → f 84 → ¬f 92 → f 96 → False := fun u12 u32 u76 u80 u84 u92 u96 => q112734 u32 u80 u84 (fun tmp => q524957 u12 u32 u76 u80 u84 u92 tmp u96) u96
    have q524959 : f 12 → f 76 → ¬f 80 → f 84 → ¬f 92 → f 96 → False := fun u12 u76 u80 u84 u92 u96 => q524958 u12 (fun tmp => q524513 u12 tmp u76 u96) u76 u80 u84 u92 u96
    have q524960 : f 12 → f 76 → f 84 → ¬f 92 → f 96 → False := fun u12 u76 u84 u92 u96 => q524959 u12 u76 (fun tmp => q4879 u76 tmp u96) u84 u92 u96
    have q525004 : f 12 → f 76 → ¬f 92 → f 96 → False := fun u12 u76 u92 u96 => q524904 u12 u76 (fun tmp => q524960 u12 u76 tmp u92 u96) u92 u96
    have q525094 : f 12 → f 76 → f 96 → False := fun u12 u76 u96 => q525004 u12 u76 (fun tmp => q5437 u76 tmp u96) u96
    have q527550 : ¬f 47 → ¬f 55 → ¬f 87 → ¬f 103 → False := fun u47 u55 u87 u103 => q17255 (fun tmp => q457820 tmp u47 u55 u103) u87
    have q527704 : f 10 → ¬f 26 → f 74 → f 76 → False := fun u10 u26 u74 u76 => q17269 u26 (fun tmp => q4598 u10 u74 u76 tmp)
    have q527705 : f 10 → f 74 → f 76 → False := fun u10 u74 u76 => q527704 u10 (fun tmp => q554 u10 tmp u74) u74 u76
    have q527932 : ¬f 47 → ¬f 87 → ¬f 103 → f 119 → False := fun u47 u87 u103 u119 => q527550 u47 (fun tmp => q6633 tmp u119) u87 u103
    have q528753 : ¬f 47 → ¬f 103 → f 119 → False := fun u47 u103 u119 => q527932 u47 (fun tmp => q6632 tmp u119) u103 u119
    have q531258 : f 52 → f 60 → f 76 → ¬f 82 → ¬f 92 → False := fun u52 u60 u76 u82 u92 => q182446 (fun tmp => q3205 tmp u52 u60) u76 u82 u92
    have q531301 : ¬f 20 → f 52 → f 60 → f 76 → ¬f 83 → ¬f 92 → False := fun u20 u52 u60 u76 u83 u92 => q517055 u52 u60 (fun tmp => q140500 u20 tmp u76) u83 u92
    have q531302 : f 52 → f 60 → f 76 → ¬f 83 → ¬f 92 → False := fun u52 u60 u76 u83 u92 => q531301 (fun tmp => q3205 tmp u52 u60) u52 u60 u76 u83 u92
    have q532274 : ¬f 20 → f 76 → ¬f 83 → ¬f 92 → False := fun u20 u76 u83 u92 => q117661 u20 (fun tmp => q140500 u20 tmp u76) u83 u92
    have q532275 : f 52 → f 56 → f 76 → ¬f 83 → ¬f 92 → False := fun u52 u56 u76 u83 u92 => q532274 (fun tmp => q3202 tmp u52 u56) u76 u83 u92
    have q534161 : ¬f 19 → f 75 → f 83 → f 95 → f 119 → False := fun u19 u75 u83 u95 u119 => q356275 u19 u83 (fun tmp => q5389 u75 u83 tmp u95) u95 u119
    have q534164 : ¬f 10 → f 32 → f 48 → f 74 → f 82 → f 94 → f 96 → False := fun u10 u32 u48 u74 u82 u94 u96 => q354296 u10 u74 u82 u94 (fun tmp => q14893 u32 u48 u96 tmp)
    have q534165 : ¬f 10 → f 32 → f 48 → f 74 → ¬f 80 → f 82 → ¬f 92 → ¬f 95 → f 96 → False := fun u10 u32 u48 u74 u80 u82 u92 u95 u96 => q5624 u80 u92 (fun tmp => q534164 u10 u32 u48 u74 u82 tmp u96) u95 u96
    have q534166 : ¬f 10 → f 48 → f 74 → ¬f 80 → f 82 → ¬f 92 → ¬f 95 → f 96 → False := fun u10 u48 u74 u80 u82 u92 u95 u96 => q115129 (fun tmp => q534165 u10 tmp u48 u74 u80 u82 u92 u95 u96) u80 u92 u95
    have q534167 : ¬f 10 → ¬f 19 → f 48 → f 74 → f 75 → ¬f 80 → f 82 → f 83 → ¬f 92 → f 96 → f 119 → False := fun u10 u19 u48 u74 u75 u80 u82 u83 u92 u96 u119 => q534166 u10 u48 u74 u80 u82 u92 (fun tmp => q534161 u19 u75 u83 tmp u119) u96
    have q534168 : ¬f 19 → f 48 → f 74 → f 75 → f 76 → ¬f 80 → f 82 → f 83 → ¬f 92 → f 96 → f 119 → False := fun u19 u48 u74 u75 u76 u80 u82 u83 u92 u96 u119 => q534167 (fun tmp => q527705 tmp u74 u76) u19 u48 u74 u75 u80 u82 u83 u92 u96 u119
    have q534169 : ¬f 12 → ¬f 19 → f 48 → ¬f 68 → f 75 → f 76 → ¬f 80 → f 82 → f 83 → ¬f 92 → f 96 → ¬f 108 → f 119 → False := fun u12 u19 u48 u68 u75 u76 u80 u82 u83 u92 u96 u108 u119 => q4706 u12 u68 (fun tmp => q534168 u19 u48 tmp u75 u76 u80 u82 u83 u92 u96 u119) u76 u80 u92 u108
    have q534170 : ¬f 12 → ¬f 19 → f 48 → ¬f 68 → f 76 → ¬f 80 → f 82 → f 83 → ¬f 92 → f 96 → ¬f 108 → f 119 → False := fun u12 u19 u48 u68 u76 u80 u82 u83 u92 u96 u108 u119 => q4707 u12 u68 (fun tmp => q534169 u12 u19 u48 u68 tmp u76 u80 u82 u83 u92 u96 u108 u119) u76 u80 u92 u108
    have q534171 : ¬f 12 → ¬f 19 → f 48 → f 76 → ¬f 80 → f 82 → f 83 → f 84 → ¬f 92 → f 96 → ¬f 108 → f 119 → False := fun u12 u19 u48 u76 u80 u82 u83 u84 u92 u96 u108 u119 => q534170 u12 u19 u48 (fun tmp => q5047 tmp u82 u83 u84) u76 u80 u82 u83 u92 u96 u108 u119
    have q534172 : ¬f 12 → ¬f 19 → ¬f 20 → f 48 → f 76 → ¬f 80 → f 82 → f 83 → ¬f 92 → f 96 → ¬f 108 → f 119 → False := fun u12 u19 u20 u48 u76 u80 u82 u83 u92 u96 u108 u119 => q17224 u20 (fun tmp => q534171 u12 u19 u48 u76 u80 u82 u83 tmp u92 u96 u108 u119)
    have q534173 : ¬f 12 → ¬f 20 → f 48 → f 76 → ¬f 80 → f 82 → f 83 → ¬f 92 → f 96 → ¬f 108 → f 119 → False := fun u12 u20 u48 u76 u80 u82 u83 u92 u96 u108 u119 => q534172 u12 (fun tmp => q191214 tmp u20 u83) u20 u48 u76 u80 u82 u83 u92 u96 u108 u119
    have q534174 : ¬f 12 → ¬f 20 → f 48 → ¬f 56 → f 76 → ¬f 80 → f 82 → f 83 → ¬f 92 → f 96 → ¬f 108 → False := fun u12 u20 u48 u56 u76 u80 u82 u83 u92 u96 u108 => q6701 u56 (fun tmp => q534173 u12 u20 u48 u76 u80 u82 u83 u92 u96 u108 tmp)
    have q534175 : ¬f 12 → ¬f 20 → f 48 → f 52 → ¬f 56 → f 60 → f 76 → ¬f 80 → f 83 → ¬f 92 → f 96 → ¬f 108 → False := fun u12 u20 u48 u52 u56 u60 u76 u80 u83 u92 u96 u108 => q531258 u52 u60 u76 (fun tmp => q534174 u12 u20 u48 u56 u76 u80 tmp u83 u92 u96 u108) u92
    have q534176 : ¬f 12 → f 48 → f 52 → ¬f 56 → f 60 → f 76 → ¬f 80 → f 83 → ¬f 92 → f 96 → ¬f 108 → False := fun u12 u48 u52 u56 u60 u76 u80 u83 u92 u96 u108 => q534175 u12 (fun tmp => q3205 tmp u52 u60) u48 u52 u56 u60 u76 u80 u83 u92 u96 u108
    have q534177 : ¬f 12 → f 48 → f 52 → ¬f 56 → f 60 → f 76 → ¬f 80 → ¬f 92 → f 96 → ¬f 108 → False := fun u12 u48 u52 u56 u60 u76 u80 u92 u96 u108 => q531302 u52 u60 u76 (fun tmp => q534176 u12 u48 u52 u56 u60 u76 u80 tmp u92 u96 u108) u92
    have q534182 : ¬f 12 → f 48 → f 52 → ¬f 56 → f 60 → f 76 → ¬f 92 → f 96 → ¬f 108 → False := fun u12 u48 u52 u56 u60 u76 u92 u96 u108 => q534177 u12 u48 u52 u56 u60 u76 (fun tmp => q4879 u76 tmp u96) u92 u96 u108
    have q534183 : f 48 → f 52 → ¬f 56 → f 60 → f 76 → ¬f 92 → f 96 → ¬f 108 → False := fun u48 u52 u56 u60 u76 u92 u96 u108 => q534182 (fun tmp => q525094 tmp u76 u96) u48 u52 u56 u60 u76 u92 u96 u108
    have q534184 : f 48 → f 52 → ¬f 56 → f 60 → f 76 → f 96 → ¬f 108 → False := fun u48 u52 u56 u60 u76 u96 u108 => q534183 u48 u52 u56 u60 u76 (fun tmp => q5437 u76 tmp u96) u96 u108
    have q534186 : f 48 → f 52 → ¬f 56 → f 60 → f 76 → f 96 → False := fun u48 u52 u56 u60 u76 u96 => q534184 u48 u52 u56 u60 u76 u96 (fun tmp => q6165 u76 tmp)
    have q534264 : ¬f 10 → f 74 → ¬f 80 → f 82 → ¬f 92 → ¬f 95 → f 96 → ¬f 106 → False := fun u10 u74 u80 u82 u92 u95 u96 u106 => q5624 u80 u92 (fun tmp => q354296 u10 u74 u82 tmp u106) u95 u96
    have q534265 : ¬f 10 → f 74 → ¬f 80 → f 82 → ¬f 92 → ¬f 95 → f 96 → f 110 → False := fun u10 u74 u80 u82 u92 u95 u96 u110 => q534264 u10 u74 u80 u82 u92 u95 u96 (fun tmp => q6077 u74 tmp u110)
    have q534266 : f 74 → f 76 → ¬f 80 → f 82 → ¬f 92 → ¬f 95 → f 96 → f 110 → False := fun u74 u76 u80 u82 u92 u95 u96 u110 => q534265 (fun tmp => q527705 tmp u74 u76) u74 u80 u82 u92 u95 u96 u110
    have q534267 : ¬f 19 → f 74 → f 75 → f 76 → ¬f 80 → f 82 → f 83 → ¬f 92 → f 96 → f 110 → f 119 → False := fun u19 u74 u75 u76 u80 u82 u83 u92 u96 u110 u119 => q534266 u74 u76 u80 u82 u92 (fun tmp => q534161 u19 u75 u83 tmp u119) u96 u110
    have q534268 : ¬f 12 → ¬f 19 → ¬f 68 → f 75 → f 76 → ¬f 80 → f 82 → f 83 → ¬f 92 → f 96 → ¬f 108 → f 110 → f 119 → False := fun u12 u19 u68 u75 u76 u80 u82 u83 u92 u96 u108 u110 u119 => q4706 u12 u68 (fun tmp => q534267 u19 tmp u75 u76 u80 u82 u83 u92 u96 u110 u119) u76 u80 u92 u108
    have q534269 : ¬f 12 → ¬f 19 → ¬f 68 → f 76 → ¬f 80 → f 82 → f 83 → ¬f 92 → f 96 → ¬f 108 → f 110 → f 119 → False := fun u12 u19 u68 u76 u80 u82 u83 u92 u96 u108 u110 u119 => q4707 u12 u68 (fun tmp => q534268 u12 u19 u68 tmp u76 u80 u82 u83 u92 u96 u108 u110 u119) u76 u80 u92 u108
    have q534270 : ¬f 12 → ¬f 19 → f 76 → ¬f 80 → f 82 → f 83 → f 84 → ¬f 92 → f 96 → ¬f 108 → f 110 → f 119 → False := fun u12 u19 u76 u80 u82 u83 u84 u92 u96 u108 u110 u119 => q534269 u12 u19 (fun tmp => q5047 tmp u82 u83 u84) u76 u80 u82 u83 u92 u96 u108 u110 u119
    have q534271 : ¬f 12 → ¬f 19 → ¬f 20 → f 76 → ¬f 80 → f 82 → f 83 → ¬f 92 → f 96 → ¬f 108 → f 110 → f 119 → False := fun u12 u19 u20 u76 u80 u82 u83 u92 u96 u108 u110 u119 => q17224 u20 (fun tmp => q534270 u12 u19 u76 u80 u82 u83 tmp u92 u96 u108 u110 u119)
    have q534272 : ¬f 12 → ¬f 20 → f 76 → ¬f 80 → f 82 → f 83 → ¬f 92 → f 96 → ¬f 108 → f 110 → f 119 → False := fun u12 u20 u76 u80 u82 u83 u92 u96 u108 u110 u119 => q534271 u12 (fun tmp => q191214 tmp u20 u83) u20 u76 u80 u82 u83 u92 u96 u108 u110 u119
    have q534273 : ¬f 12 → ¬f 20 → ¬f 56 → f 76 → ¬f 80 → f 82 → f 83 → ¬f 92 → f 96 → ¬f 108 → f 110 → False := fun u12 u20 u56 u76 u80 u82 u83 u92 u96 u108 u110 => q6701 u56 (fun tmp => q534272 u12 u20 u76 u80 u82 u83 u92 u96 u108 u110 tmp)
    have q534274 : ¬f 12 → ¬f 20 → f 52 → ¬f 56 → f 60 → f 76 → ¬f 80 → f 83 → ¬f 92 → f 96 → ¬f 108 → f 110 → False := fun u12 u20 u52 u56 u60 u76 u80 u83 u92 u96 u108 u110 => q531258 u52 u60 u76 (fun tmp => q534273 u12 u20 u56 u76 u80 tmp u83 u92 u96 u108 u110) u92
    have q534275 : ¬f 12 → f 52 → ¬f 56 → f 60 → f 76 → ¬f 80 → f 83 → ¬f 92 → f 96 → ¬f 108 → f 110 → False := fun u12 u52 u56 u60 u76 u80 u83 u92 u96 u108 u110 => q534274 u12 (fun tmp => q3205 tmp u52 u60) u52 u56 u60 u76 u80 u83 u92 u96 u108 u110
    have q534276 : ¬f 12 → f 52 → ¬f 56 → f 60 → f 76 → ¬f 80 → ¬f 92 → f 96 → ¬f 108 → f 110 → False := fun u12 u52 u56 u60 u76 u80 u92 u96 u108 u110 => q531302 u52 u60 u76 (fun tmp => q534275 u12 u52 u56 u60 u76 u80 tmp u92 u96 u108 u110) u92
    have q534281 : ¬f 12 → f 52 → ¬f 56 → f 60 → f 76 → ¬f 92 → f 96 → ¬f 108 → f 110 → False := fun u12 u52 u56 u60 u76 u92 u96 u108 u110 => q534276 u12 u52 u56 u60 u76 (fun tmp => q4879 u76 tmp u96) u92 u96 u108 u110
    have q534282 : f 52 → ¬f 56 → f 60 → f 76 → ¬f 92 → f 96 → ¬f 108 → f 110 → False := fun u52 u56 u60 u76 u92 u96 u108 u110 => q534281 (fun tmp => q525094 tmp u76 u96) u52 u56 u60 u76 u92 u96 u108 u110
    have q534283 : f 52 → ¬f 56 → f 60 → f 76 → f 96 → ¬f 108 → f 110 → False := fun u52 u56 u60 u76 u96 u108 u110 => q534282 u52 u56 u60 u76 (fun tmp => q5437 u76 tmp u96) u96 u108 u110
    have q534285 : f 52 → ¬f 56 → f 60 → f 76 → f 96 → f 110 → False := fun u52 u56 u60 u76 u96 u110 => q534283 u52 u56 u60 u76 u96 (fun tmp => q6165 u76 tmp) u110
    have q536691 : ¬f 58 → f 74 → f 82 → f 122 → ¬f 126 → False := fun u58 u74 u82 u122 u126 => q188328 u58 u74 u82 (fun tmp => q6081 u74 tmp u122) u122 u126
    have q536692 : ¬f 12 → ¬f 58 → ¬f 68 → f 76 → ¬f 80 → f 82 → ¬f 92 → ¬f 108 → f 122 → ¬f 126 → False := fun u12 u58 u68 u76 u80 u82 u92 u108 u122 u126 => q4706 u12 u68 (fun tmp => q536691 u58 tmp u82 u122 u126) u76 u80 u92 u108
    have q536693 : ¬f 12 → f 62 → ¬f 68 → f 76 → ¬f 80 → f 82 → ¬f 92 → ¬f 108 → f 122 → ¬f 126 → False := fun u12 u62 u68 u76 u80 u82 u92 u108 u122 u126 => q536692 u12 (fun tmp => q3636 tmp u62 u122) u68 u76 u80 u82 u92 u108 u122 u126
    have q536694 : ¬f 12 → ¬f 20 → f 62 → ¬f 68 → f 76 → ¬f 80 → f 84 → ¬f 92 → ¬f 108 → f 122 → ¬f 126 → False := fun u12 u20 u62 u68 u76 u80 u84 u92 u108 u122 u126 => q5080 u20 u68 (fun tmp => q536693 u12 u62 u68 u76 u80 tmp u92 u108 u122 u126) u84 u92
    have q536695 : ¬f 12 → ¬f 20 → f 62 → f 76 → ¬f 80 → f 84 → ¬f 92 → ¬f 108 → f 122 → ¬f 126 → False := fun u12 u20 u62 u76 u80 u84 u92 u108 u122 u126 => q536694 u12 u20 u62 (fun tmp => q4307 tmp u76 u84) u76 u80 u84 u92 u108 u122 u126
    have q536696 : ¬f 12 → ¬f 20 → ¬f 60 → f 62 → f 76 → ¬f 80 → f 84 → ¬f 92 → ¬f 108 → ¬f 126 → False := fun u12 u20 u60 u62 u76 u80 u84 u92 u108 u126 => q6873 u60 u92 u108 (fun tmp => q536695 u12 u20 u62 u76 u80 u84 u92 u108 tmp u126)
    have q536697 : ¬f 12 → ¬f 20 → ¬f 60 → f 62 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → ¬f 126 → False := fun u12 u20 u60 u62 u76 u80 u92 u108 u126 => q17224 u20 (fun tmp => q536696 u12 u20 u60 u62 u76 u80 tmp u92 u108 u126)
    have q537596 : ¬f 12 → f 52 → f 56 → ¬f 60 → f 62 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → ¬f 126 → False := fun u12 u52 u56 u60 u62 u76 u80 u92 u108 u126 => q536697 u12 (fun tmp => q3202 tmp u52 u56) u60 u62 u76 u80 u92 u108 u126
    have q537597 : ¬f 12 → f 52 → f 56 → f 62 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → ¬f 126 → False := fun u12 u52 u56 u62 u76 u80 u92 u108 u126 => q537596 u12 u52 u56 (fun tmp => q3199 u52 u56 tmp) u62 u76 u80 u92 u108 u126
    have q537603 : ¬f 12 → f 52 → f 56 → f 62 → f 76 → ¬f 92 → f 96 → ¬f 108 → ¬f 126 → False := fun u12 u52 u56 u62 u76 u92 u96 u108 u126 => q537597 u12 u52 u56 u62 u76 (fun tmp => q4879 u76 tmp u96) u92 u108 u126
    have q537604 : f 52 → f 56 → f 62 → f 76 → ¬f 92 → f 96 → ¬f 108 → ¬f 126 → False := fun u52 u56 u62 u76 u92 u96 u108 u126 => q537603 (fun tmp => q525094 tmp u76 u96) u52 u56 u62 u76 u92 u96 u108 u126
    have q537605 : f 52 → f 56 → f 62 → f 76 → f 96 → ¬f 108 → ¬f 126 → False := fun u52 u56 u62 u76 u96 u108 u126 => q537604 u52 u56 u62 u76 (fun tmp => q5437 u76 tmp u96) u96 u108 u126
    have q537606 : f 52 → f 56 → f 62 → f 76 → f 96 → ¬f 126 → False := fun u52 u56 u62 u76 u96 u126 => q537605 u52 u56 u62 u76 u96 (fun tmp => q6165 u76 tmp) u126
    have q537607 : f 52 → f 56 → f 76 → f 96 → ¬f 126 → False := fun u52 u56 u76 u96 u126 => q17322 (fun tmp => q537606 u52 u56 tmp u76 u96 u126) u126
    have q540224 : f 7 → ¬f 39 → f 103 → False := fun u7 u39 u103 => q166723 u39 (fun tmp => q398 u7 tmp) u103
    have q540225 : f 7 → ¬f 39 → False := fun u7 u39 => q17310 u39 (fun tmp => q540224 u7 u39 tmp)
    have q540226 : ¬f 19 → f 23 → ¬f 24 → ¬f 31 → ¬f 39 → ¬f 55 → ¬f 87 → False := fun u19 u23 u24 u31 u39 u55 u87 => q1304 (fun tmp => q540225 tmp u39) u19 u23 u24 u31 u55 u87
    have q540227 : ¬f 19 → f 20 → f 23 → ¬f 24 → f 27 → ¬f 31 → ¬f 55 → ¬f 87 → False := fun u19 u20 u23 u24 u27 u31 u55 u87 => q540226 u19 u23 u24 u31 (fun tmp => q382090 u20 u24 u27 u31 tmp u55 u87) u55 u87
    have q540232 : ¬f 19 → f 20 → f 23 → f 27 → ¬f 31 → ¬f 55 → ¬f 87 → False := fun u19 u20 u23 u27 u31 u55 u87 => q540227 u19 u20 u23 (fun tmp => q1333 u20 u23 tmp) u27 u31 u55 u87
    have q540233 : f 20 → f 23 → f 27 → ¬f 31 → ¬f 55 → ¬f 87 → False := fun u20 u23 u27 u31 u55 u87 => q540232 (fun tmp => q1035 tmp u20 u23 u27) u20 u23 u27 u31 u55 u87
    have q540234 : f 20 → f 27 → ¬f 31 → ¬f 55 → ¬f 87 → False := fun u20 u27 u31 u55 u87 => q17255 (fun tmp => q540233 u20 tmp u27 u31 u55 u87) u87
    have q541168 : ¬f 48 → f 52 → ¬f 56 → f 60 → f 76 → f 96 → ¬f 108 → False := fun u48 u52 u56 u60 u76 u96 u108 => q55311 u48 u76 u108 (fun tmp => q534285 u52 u56 u60 u76 u96 tmp)
    have q541169 : f 52 → ¬f 56 → f 60 → f 76 → f 96 → ¬f 108 → False := fun u52 u56 u60 u76 u96 u108 => q541168 (fun tmp => q534186 tmp u52 u56 u60 u76 u96) u52 u56 u60 u76 u96 u108
    have q541170 : f 52 → ¬f 56 → f 60 → f 76 → f 96 → False := fun u52 u56 u60 u76 u96 => q541169 u52 u56 u60 u76 u96 (fun tmp => q6165 u76 tmp)
    have q541179 : ¬f 7 → ¬f 55 → f 96 → ¬f 103 → ¬f 108 → ¬f 111 → False := fun u7 u55 u96 u103 u108 u111 => q113294 (fun tmp => q201776 u7 tmp u55 u103) u96 u108 u111
    have q541181 : ¬f 7 → ¬f 55 → f 96 → ¬f 103 → ¬f 108 → f 119 → f 123 → False := fun u7 u55 u96 u103 u108 u119 u123 => q541179 u7 u55 u96 u103 u108 (fun tmp => q6990 tmp u119 u123)
    have q541183 : ¬f 7 → ¬f 55 → ¬f 60 → ¬f 92 → f 96 → ¬f 103 → ¬f 108 → f 119 → False := fun u7 u55 u60 u92 u96 u103 u108 u119 => q6874 u60 u92 u108 (fun tmp => q541181 u7 u55 u96 u103 u108 u119 tmp)
    have q541185 : ¬f 7 → f 52 → ¬f 55 → ¬f 56 → f 76 → ¬f 92 → f 96 → ¬f 103 → ¬f 108 → f 119 → False := fun u7 u52 u55 u56 u76 u92 u96 u103 u108 u119 => q541183 u7 u55 (fun tmp => q541170 u52 u56 tmp u76 u96) u92 u96 u103 u108 u119
    have q541187 : f 23 → f 39 → f 52 → ¬f 55 → ¬f 56 → f 76 → ¬f 92 → f 96 → ¬f 103 → ¬f 108 → f 119 → False := fun u23 u39 u52 u55 u56 u76 u92 u96 u103 u108 u119 => q541185 (fun tmp => q365 tmp u23 u39) u52 u55 u56 u76 u92 u96 u103 u108 u119
    have q541189 : f 39 → f 52 → ¬f 55 → ¬f 56 → f 76 → ¬f 87 → ¬f 92 → f 96 → ¬f 103 → ¬f 108 → f 119 → False := fun u39 u52 u55 u56 u76 u87 u92 u96 u103 u108 u119 => q17255 (fun tmp => q541187 tmp u39 u52 u55 u56 u76 u92 u96 u103 u108 u119) u87
    have q541190 : f 39 → f 52 → ¬f 56 → f 76 → ¬f 87 → ¬f 92 → f 96 → ¬f 103 → ¬f 108 → f 119 → False := fun u39 u52 u56 u76 u87 u92 u96 u103 u108 u119 => q541189 u39 u52 (fun tmp => q6633 tmp u119) u56 u76 u87 u92 u96 u103 u108 u119
    have q541193 : f 39 → f 52 → ¬f 56 → f 76 → ¬f 92 → f 96 → ¬f 103 → ¬f 108 → f 119 → False := fun u39 u52 u56 u76 u92 u96 u103 u108 u119 => q541190 u39 u52 u56 u76 (fun tmp => q125052 u56 tmp) u92 u96 u103 u108 u119
    have q541194 : f 39 → f 52 → ¬f 56 → f 76 → ¬f 92 → f 96 → ¬f 108 → f 119 → False := fun u39 u52 u56 u76 u92 u96 u108 u119 => q541193 u39 u52 u56 u76 u92 u96 (fun tmp => q303946 u56 tmp) u108 u119
    have q541195 : f 39 → f 52 → ¬f 56 → f 76 → ¬f 92 → f 96 → ¬f 108 → False := fun u39 u52 u56 u76 u92 u96 u108 => q6701 u56 (fun tmp => q541194 u39 u52 u56 u76 u92 u96 u108 tmp)
    have q541200 : f 39 → f 52 → ¬f 56 → f 76 → f 96 → ¬f 108 → False := fun u39 u52 u56 u76 u96 u108 => q541195 u39 u52 u56 u76 (fun tmp => q5437 u76 tmp u96) u96 u108
    have q541204 : f 52 → ¬f 56 → f 76 → f 96 → ¬f 108 → False := fun u52 u56 u76 u96 u108 => q183670 (fun tmp => q541200 tmp u52 u56 u76 u96 u108)
    have q541209 : f 52 → ¬f 56 → f 76 → f 96 → False := fun u52 u56 u76 u96 => q541204 u52 u56 u76 u96 (fun tmp => q6165 u76 tmp)
    have q541307 : ¬f 52 → f 76 → ¬f 108 → False := fun u52 u76 u108 => q2111 u52 (fun tmp => q129261 u76 tmp u108)
    have q541334 : ¬f 52 → f 76 → False := fun u52 u76 => q541307 u52 u76 (fun tmp => q6165 u76 tmp)
    have q541335 : ¬f 56 → f 76 → f 96 → False := fun u56 u76 u96 => q541334 (fun tmp => q541209 tmp u56 u76 u96) u76
    have q541564 : ¬f 20 → f 76 → f 84 → ¬f 86 → ¬f 90 → ¬f 92 → False := fun u20 u76 u84 u86 u90 u92 => q191704 u20 (fun tmp => q4307 tmp u76 u84) u86 u90 u92
    have q541565 : ¬f 20 → f 76 → f 84 → ¬f 86 → ¬f 92 → f 122 → f 126 → False := fun u20 u76 u84 u86 u92 u122 u126 => q541564 u20 u76 u84 u86 (fun tmp => q6769 tmp u122 u126) u92
    have q541566 : ¬f 20 → f 76 → ¬f 80 → f 84 → ¬f 92 → ¬f 95 → f 96 → f 122 → f 126 → False := fun u20 u76 u80 u84 u92 u95 u96 u122 u126 => q541565 u20 u76 u84 (fun tmp => q112362 u80 tmp u92 u95 u96 u126) u92 u122 u126
    have q541567 : ¬f 20 → f 76 → ¬f 80 → f 83 → f 84 → ¬f 92 → f 96 → f 122 → f 126 → False := fun u20 u76 u80 u83 u84 u92 u96 u122 u126 => q541566 u20 u76 u80 u84 u92 (fun tmp => q189638 u83 tmp u96) u96 u122 u126
    have q541568 : ¬f 20 → f 76 → ¬f 80 → f 83 → ¬f 92 → f 96 → f 122 → f 126 → False := fun u20 u76 u80 u83 u92 u96 u122 u126 => q17224 u20 (fun tmp => q541567 u20 u76 u80 u83 tmp u92 u96 u122 u126)
    have q541569 : ¬f 20 → ¬f 60 → f 76 → ¬f 80 → f 83 → ¬f 92 → f 96 → ¬f 108 → f 126 → False := fun u20 u60 u76 u80 u83 u92 u96 u108 u126 => q6873 u60 u92 u108 (fun tmp => q541568 u20 u76 u80 u83 u92 u96 tmp u126)
    have q541570 : ¬f 20 → f 52 → f 56 → ¬f 60 → f 76 → ¬f 80 → f 83 → ¬f 92 → f 96 → ¬f 108 → False := fun u20 u52 u56 u60 u76 u80 u83 u92 u96 u108 => q537607 u52 u56 u76 u96 (fun tmp => q541569 u20 u60 u76 u80 u83 u92 u96 u108 tmp)
    have q541571 : ¬f 20 → f 52 → f 56 → ¬f 60 → f 76 → ¬f 80 → ¬f 92 → f 96 → ¬f 108 → False := fun u20 u52 u56 u60 u76 u80 u92 u96 u108 => q532275 u52 u56 u76 (fun tmp => q541570 u20 u52 u56 u60 u76 u80 tmp u92 u96 u108) u92
    have q541572 : f 52 → f 56 → ¬f 60 → f 76 → ¬f 80 → ¬f 92 → f 96 → ¬f 108 → False := fun u52 u56 u60 u76 u80 u92 u96 u108 => q541571 (fun tmp => q3202 tmp u52 u56) u52 u56 u60 u76 u80 u92 u96 u108
    have q541573 : f 52 → f 56 → f 76 → ¬f 80 → ¬f 92 → f 96 → ¬f 108 → False := fun u52 u56 u76 u80 u92 u96 u108 => q541572 u52 u56 (fun tmp => q3199 u52 u56 tmp) u76 u80 u92 u96 u108
    have q541579 : f 52 → f 56 → f 76 → ¬f 92 → f 96 → ¬f 108 → False := fun u52 u56 u76 u92 u96 u108 => q541573 u52 u56 u76 (fun tmp => q4879 u76 tmp u96) u92 u96 u108
    have q541580 : f 52 → f 56 → f 76 → f 96 → ¬f 108 → False := fun u52 u56 u76 u96 u108 => q541579 u52 u56 u76 (fun tmp => q5437 u76 tmp u96) u96 u108
    have q541581 : f 52 → f 56 → f 76 → f 96 → False := fun u52 u56 u76 u96 => q541580 u52 u56 u76 u96 (fun tmp => q6165 u76 tmp)
    have q541585 : f 52 → f 76 → f 96 → False := fun u52 u76 u96 => q541335 (fun tmp => q541581 u52 tmp u76 u96) u76 u96
    have q541680 : ¬f 52 → f 76 → ¬f 108 → False := fun u52 u76 u108 => q2111 u52 (fun tmp => q129261 u76 tmp u108)
    have q541699 : ¬f 52 → f 76 → False := fun u52 u76 => q541680 u52 u76 (fun tmp => q6165 u76 tmp)
    have q541700 : f 76 → f 96 → False := fun u76 u96 => q541699 (fun tmp => q541585 tmp u76 u96) u76
    have q543826 : ¬f 7 → f 47 → ¬f 55 → ¬f 80 → ¬f 103 → ¬f 108 → False := fun u7 u47 u55 u80 u103 u108 => q62145 u47 (fun tmp => q201776 u7 tmp u55 u103) u80 u108
    have q543827 : ¬f 7 → f 23 → ¬f 55 → ¬f 80 → ¬f 103 → ¬f 108 → False := fun u7 u23 u55 u80 u103 u108 => q457820 u23 (fun tmp => q543826 u7 tmp u55 u80 u103 u108) u55 u103
    have q543883 : f 23 → f 39 → ¬f 55 → ¬f 80 → ¬f 103 → ¬f 108 → False := fun u23 u39 u55 u80 u103 u108 => q543827 (fun tmp => q365 tmp u23 u39) u23 u55 u80 u103 u108
    have q543885 : f 23 → f 39 → ¬f 80 → ¬f 103 → ¬f 108 → f 119 → False := fun u23 u39 u80 u103 u108 u119 => q543883 u23 u39 (fun tmp => q6633 tmp u119) u80 u103 u108
    have q543886 : f 23 → f 39 → ¬f 80 → ¬f 108 → f 119 → False := fun u23 u39 u80 u108 u119 => q543885 u23 u39 u80 (fun tmp => q6631 tmp u119) u108 u119
    have q543887 : f 39 → ¬f 80 → ¬f 87 → ¬f 108 → f 119 → False := fun u39 u80 u87 u108 u119 => q17255 (fun tmp => q543886 tmp u39 u80 u108 u119) u87
    have q543891 : f 39 → f 76 → ¬f 80 → ¬f 87 → f 119 → False := fun u39 u76 u80 u87 u119 => q543887 u39 u80 u87 (fun tmp => q6165 u76 tmp) u119
    have q543892 : f 39 → ¬f 56 → f 76 → ¬f 80 → ¬f 87 → False := fun u39 u56 u76 u80 u87 => q6701 u56 (fun tmp => q543891 u39 u76 u80 u87 tmp)
    have q543893 : f 39 → ¬f 56 → f 76 → ¬f 80 → False := fun u39 u56 u76 u80 => q543892 u39 u56 u76 u80 (fun tmp => q125052 u56 tmp)
    have q543894 : ¬f 56 → f 76 → ¬f 80 → False := fun u56 u76 u80 => q183670 (fun tmp => q543893 tmp u56 u76 u80)
    have q543896 : ¬f 56 → f 76 → False := fun u56 u76 => q543894 u56 u76 (fun tmp => q4880 u76 tmp)
    have q545223 : f 62 → f 74 → f 82 → f 122 → ¬f 126 → False := fun u62 u74 u82 u122 u126 => q536691 (fun tmp => q3636 tmp u62 u122) u74 u82 u122 u126
    have q545224 : f 74 → f 82 → f 122 → ¬f 126 → False := fun u74 u82 u122 u126 => q17322 (fun tmp => q545223 tmp u74 u82 u122 u126) u126
    have q546386 : f 76 → f 100 → False := fun u76 u100 => q129261 u76 u100 (fun tmp => q6168 u76 u100 tmp)
    have q550515 : ¬f 50 → ¬f 51 → ¬f 57 → c 24 7 → False := fun u50 u51 u57 u897 => q190714 u50 u51 u897 (fun tmp => q190726 u57 tmp)
    have q550516 : ¬f 50 → ¬f 51 → f 53 → c 24 7 → False := fun u50 u51 u53 u897 => q550515 u50 u51 (fun tmp => q2980 u53 tmp) u897
    have q550517 : ¬f 50 → f 53 → c 24 7 → False := fun u50 u53 u897 => q550516 u50 (fun tmp => q2971 tmp u53) u53 u897
    have q550902 : f 23 → f 39 → ¬f 55 → ¬f 80 → ¬f 103 → ¬f 108 → False := fun u23 u39 u55 u80 u103 u108 => q543827 (fun tmp => q365 tmp u23 u39) u23 u55 u80 u103 u108
    have q550903 : f 39 → ¬f 55 → ¬f 80 → ¬f 87 → ¬f 103 → ¬f 108 → False := fun u39 u55 u80 u87 u103 u108 => q17255 (fun tmp => q550902 tmp u39 u55 u80 u103 u108) u87
    have q550904 : f 39 → ¬f 80 → ¬f 87 → ¬f 103 → ¬f 108 → f 119 → False := fun u39 u80 u87 u103 u108 u119 => q550903 u39 (fun tmp => q6633 tmp u119) u80 u87 u103 u108
    have q550905 : f 39 → ¬f 80 → ¬f 87 → ¬f 108 → f 119 → False := fun u39 u80 u87 u108 u119 => q550904 u39 u80 u87 (fun tmp => q6631 tmp u119) u108 u119
    have q550906 : f 39 → ¬f 80 → ¬f 108 → f 119 → False := fun u39 u80 u108 u119 => q550905 u39 u80 (fun tmp => q6632 tmp u119) u108 u119
    have q551601 : ¬f 80 → ¬f 108 → f 119 → False := fun u80 u108 u119 => q183670 (fun tmp => q550906 tmp u80 u108 u119)
    have q557455 : f 48 → f 56 → ¬f 96 → False := fun u48 u56 u96 => q17294 (fun tmp => q4079 tmp u48 u56) u96
    have q557456 : f 48 → f 56 → f 76 → False := fun u48 u56 u76 => q557455 u48 u56 (fun tmp => q541700 u76 tmp)
    have q557461 : f 48 → f 76 → False := fun u48 u76 => q543896 (fun tmp => q557456 u48 tmp u76) u76
    have q557485 : ¬f 68 → ¬f 75 → f 76 → ¬f 80 → f 82 → ¬f 92 → ¬f 108 → f 122 → ¬f 126 → False := fun u68 u75 u76 u80 u82 u92 u108 u122 u126 => q4712 u68 (fun tmp => q545224 tmp u82 u122 u126) u75 u76 u80 u92 u108
    have q557486 : f 27 → ¬f 68 → f 76 → ¬f 80 → f 82 → ¬f 91 → ¬f 92 → ¬f 107 → ¬f 108 → f 111 → f 122 → ¬f 126 → False := fun u27 u68 u76 u80 u82 u91 u92 u107 u108 u111 u122 u126 => q557485 u68 (fun tmp => q144842 u27 tmp u91 u107 u111) u76 u80 u82 u92 u108 u122 u126
    have q557487 : f 27 → ¬f 68 → f 76 → ¬f 80 → f 82 → ¬f 91 → ¬f 92 → ¬f 107 → ¬f 108 → f 110 → f 111 → f 118 → f 122 → False := fun u27 u68 u76 u80 u82 u91 u92 u107 u108 u110 u111 u118 u122 => q557486 u27 u68 u76 u80 u82 u91 u92 u107 u108 u111 u122 (fun tmp => q6948 u110 u118 u122 tmp)
    have q557488 : ¬f 68 → f 76 → ¬f 80 → f 82 → ¬f 91 → ¬f 92 → ¬f 107 → ¬f 108 → f 110 → f 111 → f 118 → f 122 → False := fun u68 u76 u80 u82 u91 u92 u107 u108 u110 u111 u118 u122 => q17282 (fun tmp => q557487 tmp u68 u76 u80 u82 u91 u92 u107 u108 u110 u111 u118 u122) u91
    have q557489 : ¬f 68 → f 76 → ¬f 80 → f 82 → ¬f 91 → ¬f 92 → ¬f 107 → ¬f 108 → f 110 → f 111 → ¬f 119 → f 122 → False := fun u68 u76 u80 u82 u91 u92 u107 u108 u110 u111 u119 u122 => q6706 (fun tmp => q557488 u68 u76 u80 u82 u91 u92 u107 u108 u110 u111 tmp u122) u119
    have q557490 : ¬f 60 → ¬f 68 → f 76 → ¬f 80 → f 82 → ¬f 92 → ¬f 107 → ¬f 108 → f 110 → f 111 → ¬f 119 → f 122 → False := fun u60 u68 u76 u80 u82 u92 u107 u108 u110 u111 u119 u122 => q557489 u68 u76 u80 u82 (fun tmp => q147884 u60 tmp u92 u108) u92 u107 u108 u110 u111 u119 u122
    have q557491 : ¬f 60 → ¬f 68 → f 76 → ¬f 80 → f 82 → ¬f 92 → ¬f 107 → ¬f 108 → f 110 → f 111 → f 122 → f 123 → False := fun u60 u68 u76 u80 u82 u92 u107 u108 u110 u111 u122 u123 => q557490 u60 u68 u76 u80 u82 u92 u107 u108 u110 u111 (fun tmp => q6990 u111 tmp u123) u122
    have q557494 : ¬f 60 → ¬f 68 → f 76 → ¬f 80 → f 82 → ¬f 92 → ¬f 108 → f 110 → f 111 → f 122 → f 123 → False := fun u60 u68 u76 u80 u82 u92 u108 u110 u111 u122 u123 => q557491 u60 u68 u76 u80 u82 u92 (fun tmp => q6121 tmp u111 u123) u108 u110 u111 u122 u123
    have q557495 : ¬f 60 → ¬f 68 → f 76 → f 82 → ¬f 92 → ¬f 108 → f 110 → f 111 → f 122 → f 123 → False := fun u60 u68 u76 u82 u92 u108 u110 u111 u122 u123 => q557494 u60 u68 u76 (fun tmp => q4880 u76 tmp) u82 u92 u108 u110 u111 u122 u123
    have q557497 : ¬f 20 → ¬f 60 → ¬f 68 → f 76 → f 84 → ¬f 92 → ¬f 108 → f 110 → f 111 → f 122 → f 123 → False := fun u20 u60 u68 u76 u84 u92 u108 u110 u111 u122 u123 => q5080 u20 u68 (fun tmp => q557495 u60 u68 u76 tmp u92 u108 u110 u111 u122 u123) u84 u92
    have q557500 : ¬f 20 → ¬f 60 → f 76 → f 84 → ¬f 92 → ¬f 108 → f 110 → f 111 → f 122 → f 123 → False := fun u20 u60 u76 u84 u92 u108 u110 u111 u122 u123 => q557497 u20 u60 (fun tmp => q4307 tmp u76 u84) u76 u84 u92 u108 u110 u111 u122 u123
    have q557501 : ¬f 20 → ¬f 60 → f 76 → f 84 → ¬f 92 → ¬f 108 → f 110 → f 111 → f 123 → False := fun u20 u60 u76 u84 u92 u108 u110 u111 u123 => q6873 u60 u92 u108 (fun tmp => q557500 u20 u60 u76 u84 u92 u108 u110 u111 tmp u123)
    have q557502 : ¬f 20 → ¬f 60 → f 76 → f 84 → ¬f 92 → ¬f 108 → f 110 → f 111 → False := fun u20 u60 u76 u84 u92 u108 u110 u111 => q6874 u60 u92 u108 (fun tmp => q557501 u20 u60 u76 u84 u92 u108 u110 u111 tmp)
    have q557503 : ¬f 20 → ¬f 60 → f 76 → f 84 → ¬f 108 → f 110 → f 111 → False := fun u20 u60 u76 u84 u108 u110 u111 => q557502 u20 u60 u76 u84 (fun tmp => q5440 u76 u84 tmp) u108 u110 u111
    have q557504 : ¬f 20 → ¬f 60 → f 76 → ¬f 108 → f 110 → f 111 → False := fun u20 u60 u76 u108 u110 u111 => q17224 u20 (fun tmp => q557503 u20 u60 u76 tmp u108 u110 u111)
    have q557505 : f 52 → f 56 → ¬f 60 → f 76 → ¬f 108 → f 110 → f 111 → False := fun u52 u56 u60 u76 u108 u110 u111 => q557504 (fun tmp => q3202 tmp u52 u56) u60 u76 u108 u110 u111
    have q557508 : f 52 → f 56 → f 76 → ¬f 108 → f 110 → f 111 → False := fun u52 u56 u76 u108 u110 u111 => q557505 u52 u56 (fun tmp => q3199 u52 u56 tmp) u76 u108 u110 u111
    have q557509 : f 52 → f 56 → f 76 → f 110 → f 111 → False := fun u52 u56 u76 u110 u111 => q557508 u52 u56 u76 (fun tmp => q6165 u76 tmp) u110 u111
    have q557510 : f 52 → f 76 → f 110 → f 111 → False := fun u52 u76 u110 u111 => q543896 (fun tmp => q557509 u52 tmp u76 u110 u111) u76
    have q558662 : f 38 → ¬f 52 → ¬f 100 → False := fun u38 u52 u100 => q2115 (fun tmp => q1953 tmp u38) u52 u100
    have q558669 : ¬f 52 → ¬f 100 → f 126 → False := fun u52 u100 u126 => q516612 (fun tmp => q558662 tmp u52 u100) u126
    have q558671 : ¬f 52 → ¬f 62 → ¬f 100 → False := fun u52 u62 u100 => q17322 u62 (fun tmp => q558669 u52 u100 tmp)
    have q558673 : f 32 → ¬f 52 → f 56 → ¬f 100 → False := fun u32 u52 u56 u100 => q558671 u52 (fun tmp => q4068 u32 u56 tmp) u100
    have q558677 : f 32 → f 56 → f 76 → ¬f 100 → f 110 → f 111 → False := fun u32 u56 u76 u100 u110 u111 => q558673 u32 (fun tmp => q557510 tmp u76 u110 u111) u56 u100
    have q558678 : f 32 → ¬f 48 → f 56 → f 76 → ¬f 80 → ¬f 100 → ¬f 108 → f 110 → False := fun u32 u48 u56 u76 u80 u100 u108 u110 => q6347 u48 u80 u108 (fun tmp => q558677 u32 u56 u76 u100 u110 tmp)
    have q558679 : f 32 → ¬f 48 → f 56 → f 76 → ¬f 80 → ¬f 100 → ¬f 108 → False := fun u32 u48 u56 u76 u80 u100 u108 => q304139 u48 u76 (fun tmp => q558678 u32 u48 u56 u76 u80 u100 u108 tmp)
    have q558680 : f 32 → f 56 → f 76 → ¬f 80 → ¬f 100 → ¬f 108 → False := fun u32 u56 u76 u80 u100 u108 => q558679 u32 (fun tmp => q557461 tmp u76) u56 u76 u80 u100 u108
    have q558682 : f 32 → f 56 → f 76 → ¬f 80 → ¬f 108 → False := fun u32 u56 u76 u80 u108 => q558680 u32 u56 u76 u80 (fun tmp => q546386 u76 tmp) u108
    have q558685 : f 56 → f 76 → ¬f 80 → ¬f 96 → ¬f 108 → False := fun u56 u76 u80 u96 u108 => q17294 (fun tmp => q558682 tmp u56 u76 u80 u108) u96
    have q558686 : f 56 → f 76 → ¬f 80 → ¬f 108 → False := fun u56 u76 u80 u108 => q558685 u56 u76 u80 (fun tmp => q541700 u76 tmp) u108
    have q558687 : f 56 → f 76 → ¬f 108 → False := fun u56 u76 u108 => q558686 u56 u76 (fun tmp => q4880 u76 tmp) u108
    have q558690 : f 56 → f 76 → False := fun u56 u76 => q558687 u56 u76 (fun tmp => q6165 u76 tmp)
    have q558693 : f 76 → False := fun u76 => q543896 (fun tmp => q558690 tmp u76) u76
    have q561282 : ¬f 47 → ¬f 56 → ¬f 103 → False := fun u47 u56 u103 => q6701 u56 (fun tmp => q528753 u47 u103 tmp)
    have q561283 : ¬f 47 → ¬f 56 → False := fun u47 u56 => q561282 u47 u56 (fun tmp => q303946 u56 tmp)
    have q564813 : ¬f 20 → ¬f 50 → ¬f 51 → f 52 → ¬f 53 → ¬f 56 → ¬f 57 → ¬f 60 → False := fun u20 u50 u51 u52 u53 u56 u57 u60 => q3213 u20 u50 u51 u52 u56 u60 (fun tmp => q191198 u50 u51 u53 u57 tmp)
    have q565942 : ¬f 60 → f 91 → ¬f 92 → f 107 → False := fun u60 u91 u92 u107 => q442865 u60 u91 u92 u107 (fun tmp => q6143 u107 tmp)
    have q566703 : f 12 → f 20 → f 22 → f 26 → ¬f 28 → ¬f 58 → f 62 → ¬f 90 → False := fun u12 u20 u22 u26 u28 u58 u62 u90 => q452899 (fun tmp => q542 tmp u12 u26) u20 u22 u26 u28 u58 u62 u90
    have q566705 : f 12 → f 20 → f 22 → ¬f 28 → ¬f 58 → f 62 → ¬f 90 → False := fun u12 u20 u22 u28 u58 u62 u90 => q17269 (fun tmp => q566703 u12 u20 u22 tmp u28 u58 u62 u90) u90
    have q566706 : f 12 → f 22 → ¬f 28 → ¬f 58 → f 62 → ¬f 84 → ¬f 90 → False := fun u12 u22 u28 u58 u62 u84 u90 => q17224 (fun tmp => q566705 u12 tmp u22 u28 u58 u62 u90) u84
    have q566708 : f 12 → f 22 → ¬f 28 → ¬f 58 → f 62 → ¬f 84 → f 92 → f 96 → False := fun u12 u22 u28 u58 u62 u84 u92 u96 => q566706 u12 u22 u28 u58 u62 u84 (fun tmp => q5426 tmp u92 u96)
    have q566709 : f 12 → f 22 → ¬f 58 → f 62 → ¬f 84 → f 92 → f 96 → False := fun u12 u22 u58 u62 u84 u92 u96 => q566708 u12 u22 (fun tmp => q5439 tmp u92 u96) u58 u62 u84 u92 u96
    have q566710 : f 12 → f 22 → ¬f 58 → f 62 → f 92 → f 96 → False := fun u12 u22 u58 u62 u92 u96 => q566709 u12 u22 u58 u62 (fun tmp => q5435 tmp u92 u96) u92 u96
    have q566712 : f 22 → ¬f 58 → f 62 → ¬f 76 → f 92 → f 96 → False := fun u22 u58 u62 u76 u92 u96 => q17171 (fun tmp => q566710 tmp u22 u58 u62 u92 u96) u76
    have q566713 : f 22 → ¬f 58 → f 62 → f 92 → f 96 → False := fun u22 u58 u62 u92 u96 => q566712 u22 u58 u62 (fun tmp => q558693 tmp) u92 u96
    have q569634 : c 15 6 → ¬c 19 6 → False := fun u806 u846 => q190575 u806 (fun tmp => q190584 tmp u846)
    have q569635 : c 15 6 → ¬c 21 6 → False := fun u806 u866 => q569634 u806 (fun tmp => q190593 tmp u866)
    have q569636 : ¬f 29 → ¬f 93 → c 13 5 → ¬c 21 6 → False := fun u29 u93 u785 u866 => q190658 u29 u93 u785 (fun tmp => q569635 tmp u866)
    have q569637 : ¬f 29 → ¬f 45 → ¬f 93 → ¬f 109 → c 13 5 → ¬c 23 7 → False := fun u29 u45 u93 u109 u785 u887 => q569636 u29 u93 u785 (fun tmp => q190646 u45 u109 tmp u887)
    have q571248 : f 38 → ¬f 52 → ¬f 100 → False := fun u38 u52 u100 => q2110 (fun tmp => q1953 tmp u38) u52 u100
    have q571249 : ¬f 52 → ¬f 100 → ¬f 102 → False := fun u52 u100 u102 => q17308 (fun tmp => q571248 tmp u52 u100) u102
    have q571572 : ¬f 38 → f 78 → f 102 → ¬f 110 → False := fun u38 u78 u102 u110 => q5905 u38 (fun tmp => q4402 tmp u78 u102) u102 u110
    have q571573 : ¬f 38 → f 78 → f 94 → f 102 → False := fun u38 u78 u94 u102 => q571572 u38 u78 u102 (fun tmp => q4776 u78 u94 tmp)
    have q571574 : ¬f 30 → ¬f 38 → ¬f 86 → ¬f 90 → ¬f 93 → f 94 → f 102 → ¬f 126 → False := fun u30 u38 u86 u90 u93 u94 u102 u126 => q5533 u30 (fun tmp => q571573 u38 tmp u94 u102) u86 u90 u93 u94 u126
    have q571575 : ¬f 30 → ¬f 38 → ¬f 90 → ¬f 93 → f 94 → f 102 → ¬f 126 → False := fun u30 u38 u90 u93 u94 u102 u126 => q571574 u30 u38 (fun tmp => q523150 u38 tmp) u90 u93 u94 u102 u126
    have q571576 : ¬f 30 → ¬f 38 → ¬f 90 → ¬f 93 → f 94 → ¬f 126 → False := fun u30 u38 u90 u93 u94 u126 => q17308 u38 (fun tmp => q571575 u30 u38 u90 u93 u94 tmp u126)
    have q574243 : f 18 → ¬f 20 → ¬f 83 → f 84 → f 90 → ¬f 92 → False := fun u18 u20 u83 u84 u90 u92 => q5084 u20 (fun tmp => q4970 u18 tmp u84 u90) u83 u84 u92
    have q574244 : f 18 → f 19 → ¬f 20 → ¬f 27 → f 84 → f 90 → ¬f 92 → False := fun u18 u19 u20 u27 u84 u90 u92 => q574243 u18 u20 (fun tmp => q65433 u19 u20 u27 tmp) u84 u90 u92
    have q574245 : ¬f 6 → f 19 → ¬f 20 → f 22 → ¬f 24 → ¬f 27 → ¬f 30 → ¬f 54 → f 84 → ¬f 86 → f 90 → ¬f 92 → False := fun u6 u19 u20 u22 u24 u27 u30 u54 u84 u86 u90 u92 => q1245 u6 (fun tmp => q574244 tmp u19 u20 u27 u84 u90 u92) u22 u24 u30 u54 u86
    have q578768 : ¬f 52 → f 108 → False := fun u52 u108 => q2111 u52 (fun tmp => q6162 tmp u108)
    have q585401 : ¬f 38 → f 46 → f 62 → ¬f 70 → False := fun u38 u46 u62 u70 => q117182 u38 u70 (fun tmp => q2781 u46 u62 tmp)
    have q585402 : f 46 → f 62 → ¬f 70 → False := fun u46 u62 u70 => q585401 (fun tmp => q2777 tmp u46 u62) u46 u62 u70
    have q591250 : ¬f 56 → ¬f 80 → ¬f 108 → False := fun u56 u80 u108 => q6701 u56 (fun tmp => q551601 u80 u108 tmp)
    have q591252 : ¬f 56 → f 68 → ¬f 108 → False := fun u56 u68 u108 => q591250 u56 (fun tmp => q4505 u68 tmp) u108
    have q591253 : ¬f 56 → f 100 → ¬f 108 → False := fun u56 u100 u108 => q5814 (fun tmp => q591252 u56 tmp u108) u100 u108
    have q591254 : ¬f 56 → f 100 → False := fun u56 u100 => q591253 u56 u100 (fun tmp => q6162 u100 tmp)
    have q591255 : ¬f 34 → ¬f 56 → False := fun u34 u56 => q2114 u34 (fun tmp => q591254 u56 tmp)
    have q591270 : f 38 → ¬f 56 → False := fun u38 u56 => q591255 (fun tmp => q1953 tmp u38) u56
    have q591273 : ¬f 56 → f 126 → False := fun u56 u126 => q516612 (fun tmp => q591270 tmp u56) u126
    have q591277 : ¬f 34 → f 84 → False := fun u34 u84 => q2114 u34 (fun tmp => q188221 u84 tmp)
    have q591278 : ¬f 20 → ¬f 34 → False := fun u20 u34 => q17224 u20 (fun tmp => q591277 u34 tmp)
    have q591279 : ¬f 34 → f 52 → f 56 → False := fun u34 u52 u56 => q591278 (fun tmp => q3202 tmp u52 u56) u34
    have q591281 : ¬f 34 → f 52 → f 126 → False := fun u34 u52 u126 => q591273 (fun tmp => q591279 u34 u52 tmp) u126
    have q591282 : f 38 → f 52 → f 126 → False := fun u38 u52 u126 => q591281 (fun tmp => q1953 tmp u38) u52 u126
    have q591295 : f 52 → f 126 → False := fun u52 u126 => q516612 (fun tmp => q591282 tmp u52 u126) u126
    have q594303 : ¬f 20 → ¬f 82 → ¬f 83 → ¬f 92 → False := fun u20 u82 u83 u92 => q17224 u20 (fun tmp => q5084 u20 u82 u83 tmp u92)
    have q594304 : f 27 → ¬f 31 → ¬f 55 → ¬f 82 → ¬f 83 → ¬f 87 → ¬f 92 → False := fun u27 u31 u55 u82 u83 u87 u92 => q594303 (fun tmp => q540234 tmp u27 u31 u55 u87) u82 u83 u92
    have q594307 : f 27 → ¬f 31 → ¬f 55 → ¬f 83 → f 86 → ¬f 87 → ¬f 92 → f 94 → f 118 → False := fun u27 u31 u55 u83 u86 u87 u92 u94 u118 => q594304 u27 u31 u55 (fun tmp => q5164 tmp u86 u94 u118) u83 u87 u92
    have q594309 : f 27 → ¬f 31 → ¬f 54 → ¬f 55 → ¬f 83 → ¬f 87 → ¬f 92 → f 94 → ¬f 102 → f 118 → ¬f 126 → False := fun u27 u31 u54 u55 u83 u87 u92 u94 u102 u118 u126 => q6615 u54 (fun tmp => q594307 u27 u31 u55 u83 tmp u87 u92 u94 u118) u102 u118 u126
    have q594311 : f 27 → ¬f 31 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 80 → ¬f 83 → ¬f 87 → ¬f 92 → f 94 → f 95 → f 96 → ¬f 111 → f 118 → ¬f 126 → False := fun u27 u31 u48 u54 u55 u80 u83 u87 u92 u94 u95 u96 u111 u118 u126 => q594309 u27 u31 u54 u55 u83 u87 u92 u94 (fun tmp => q509703 u48 u80 u95 u96 tmp u111) u118 u126
    have q594313 : ¬f 31 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 80 → ¬f 83 → ¬f 87 → ¬f 91 → ¬f 92 → f 94 → f 95 → f 96 → ¬f 111 → f 118 → ¬f 126 → False := fun u31 u48 u54 u55 u80 u83 u87 u91 u92 u94 u95 u96 u111 u118 u126 => q17282 (fun tmp => q594311 tmp u31 u48 u54 u55 u80 u83 u87 u92 u94 u95 u96 u111 u118 u126) u91
    have q594314 : ¬f 31 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 80 → ¬f 83 → ¬f 87 → ¬f 91 → ¬f 92 → f 94 → f 95 → f 96 → f 118 → f 119 → ¬f 126 → False := fun u31 u48 u54 u55 u80 u83 u87 u91 u92 u94 u95 u96 u118 u119 u126 => q594313 u31 u48 u54 u55 u80 u83 u87 u91 u92 u94 u95 u96 (fun tmp => q6996 u95 tmp u119) u118 u126
    have q594316 : ¬f 31 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 80 → ¬f 87 → ¬f 91 → ¬f 92 → f 94 → f 95 → f 96 → f 118 → f 119 → ¬f 126 → False := fun u31 u48 u54 u55 u80 u87 u91 u92 u94 u95 u96 u118 u119 u126 => q594314 u31 u48 u54 u55 u80 (fun tmp => q189638 tmp u95 u96) u87 u91 u92 u94 u95 u96 u118 u119 u126
    have q594318 : ¬f 31 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 80 → ¬f 87 → ¬f 92 → f 94 → f 95 → f 96 → f 118 → f 119 → ¬f 126 → False := fun u31 u48 u54 u55 u80 u87 u92 u94 u95 u96 u118 u119 u126 => q594316 u31 u48 u54 u55 u80 u87 (fun tmp => q5547 tmp u95 u96) u92 u94 u95 u96 u118 u119 u126
    have q594319 : ¬f 48 → ¬f 54 → ¬f 55 → ¬f 80 → ¬f 87 → ¬f 92 → f 94 → f 95 → f 96 → f 118 → f 119 → ¬f 126 → False := fun u48 u54 u55 u80 u87 u92 u94 u95 u96 u118 u119 u126 => q594318 (fun tmp => q5554 tmp u95 u96) u48 u54 u55 u80 u87 u92 u94 u95 u96 u118 u119 u126
    have q594321 : ¬f 32 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 80 → ¬f 87 → ¬f 92 → f 95 → f 96 → f 118 → f 119 → ¬f 126 → False := fun u32 u48 u54 u55 u80 u87 u92 u95 u96 u118 u119 u126 => q5618 u32 u80 u92 (fun tmp => q594319 u48 u54 u55 u80 u87 u92 tmp u95 u96 u118 u119 u126) u96
    have q594322 : ¬f 32 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 80 → ¬f 87 → ¬f 92 → f 96 → f 118 → f 119 → ¬f 126 → False := fun u32 u48 u54 u55 u80 u87 u92 u96 u118 u119 u126 => q5619 u32 u80 u92 (fun tmp => q594321 u32 u48 u54 u55 u80 u87 u92 tmp u96 u118 u119 u126) u96
    have q594331 : ¬f 32 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 87 → ¬f 92 → f 96 → f 118 → f 119 → ¬f 126 → False := fun u32 u48 u54 u55 u87 u92 u96 u118 u119 u126 => q594322 u32 u48 u54 u55 (fun tmp => q4885 tmp u96) u87 u92 u96 u118 u119 u126
    have q594332 : ¬f 32 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 87 → ¬f 92 → f 118 → f 119 → ¬f 126 → False := fun u32 u48 u54 u55 u87 u92 u118 u119 u126 => q17294 u32 (fun tmp => q594331 u32 u48 u54 u55 u87 u92 tmp u118 u119 u126)
    have q594333 : ¬f 32 → ¬f 48 → ¬f 55 → f 62 → ¬f 87 → ¬f 92 → f 118 → f 119 → ¬f 126 → False := fun u32 u48 u55 u62 u87 u92 u118 u119 u126 => q594332 u32 u48 (fun tmp => q118208 tmp u62 u118) u55 u87 u92 u118 u119 u126
    have q594334 : ¬f 32 → ¬f 48 → ¬f 55 → ¬f 87 → ¬f 92 → f 118 → f 119 → ¬f 126 → False := fun u32 u48 u55 u87 u92 u118 u119 u126 => q17322 (fun tmp => q594333 u32 u48 u55 tmp u87 u92 u118 u119 u126) u126
    have q594335 : ¬f 32 → ¬f 48 → ¬f 87 → ¬f 92 → f 118 → f 119 → ¬f 126 → False := fun u32 u48 u87 u92 u118 u119 u126 => q594334 u32 u48 (fun tmp => q6633 tmp u119) u87 u92 u118 u119 u126
    have q594559 : ¬f 34 → f 106 → f 108 → False := fun u34 u106 u108 => q2114 u34 (fun tmp => q6152 tmp u106 u108)
    have q594561 : ¬f 34 → ¬f 80 → f 106 → f 119 → False := fun u34 u80 u106 u119 => q551601 u80 (fun tmp => q594559 u34 u106 tmp) u119
    have q595243 : ¬f 103 → f 111 → f 119 → False := fun u103 u111 u119 => q528753 (fun tmp => q6281 tmp u111) u103 u119
    have q595244 : f 111 → f 119 → False := fun u111 u119 => q595243 (fun tmp => q6631 tmp u119) u111 u119
    have q596229 : f 53 → c 24 7 → c 25 7 → False := fun u53 u897 u907 => q550517 (fun tmp => q112816 tmp u907) u53 u897
    have q596230 : c 24 7 → c 25 7 → False := fun u897 u907 => q510807 (fun tmp => q596229 tmp u897 u907) u897
    have q596231 : c 24 7 → False := fun u897 => q18560 u897 (fun tmp => q596230 u897 tmp)
    have q596414 : ¬f 48 → ¬f 63 → ¬f 80 → ¬f 95 → f 109 → ¬f 111 → ¬f 123 → False := fun u48 u63 u80 u95 u109 u111 u123 => q7003 u63 u95 u111 u123 (fun tmp => q304282 u48 u80 u109 tmp)
    have q596415 : ¬f 48 → ¬f 63 → ¬f 80 → ¬f 95 → f 109 → ¬f 123 → False := fun u48 u63 u80 u95 u109 u123 => q596414 u48 u63 u80 u95 u109 (fun tmp => q6270 u109 tmp) u123
    have q597971 : ¬f 58 → ¬f 60 → ¬f 90 → f 91 → ¬f 92 → ¬f 106 → ¬f 126 → False := fun u58 u60 u90 u91 u92 u106 u126 => q158124 u60 u91 u92 (fun tmp => q6788 u58 u90 u106 tmp u126)
    have q597972 : ¬f 58 → ¬f 60 → ¬f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u58 u60 u90 u91 u92 u126 => q597971 u58 u60 u90 u91 u92 (fun tmp => q186655 u60 u91 u92 tmp) u126
    have q602059 : ¬f 7 → ¬f 32 → ¬f 55 → ¬f 87 → ¬f 92 → ¬f 103 → f 118 → f 119 → ¬f 126 → False := fun u7 u32 u55 u87 u92 u103 u118 u119 u126 => q594335 u32 (fun tmp => q201776 u7 tmp u55 u103) u87 u92 u118 u119 u126
    have q602061 : ¬f 7 → ¬f 32 → ¬f 55 → ¬f 56 → ¬f 87 → ¬f 92 → f 118 → f 119 → ¬f 126 → False := fun u7 u32 u55 u56 u87 u92 u118 u119 u126 => q602059 u7 u32 u55 u87 u92 (fun tmp => q303946 u56 tmp) u118 u119 u126
    have q602062 : ¬f 7 → ¬f 32 → ¬f 55 → ¬f 56 → ¬f 87 → ¬f 92 → f 119 → ¬f 126 → False := fun u7 u32 u55 u56 u87 u92 u119 u126 => q6700 u56 (fun tmp => q602061 u7 u32 u55 u56 u87 u92 tmp u119 u126)
    have q602063 : ¬f 7 → ¬f 32 → ¬f 55 → ¬f 56 → ¬f 87 → ¬f 92 → ¬f 126 → False := fun u7 u32 u55 u56 u87 u92 u126 => q6701 u56 (fun tmp => q602062 u7 u32 u55 u56 u87 u92 tmp u126)
    have q602077 : f 23 → ¬f 32 → f 39 → ¬f 55 → ¬f 56 → ¬f 87 → ¬f 92 → ¬f 126 → False := fun u23 u32 u39 u55 u56 u87 u92 u126 => q602063 (fun tmp => q365 tmp u23 u39) u32 u55 u56 u87 u92 u126
    have q602078 : f 23 → ¬f 32 → f 39 → ¬f 56 → ¬f 87 → ¬f 92 → ¬f 126 → False := fun u23 u32 u39 u56 u87 u92 u126 => q602077 u23 u32 u39 (fun tmp => q316800 u23 u39 tmp) u56 u87 u92 u126
    have q602079 : ¬f 32 → f 39 → ¬f 56 → ¬f 87 → ¬f 92 → ¬f 126 → False := fun u32 u39 u56 u87 u92 u126 => q17255 (fun tmp => q602078 tmp u32 u39 u56 u87 u92 u126) u87
    have q602080 : ¬f 32 → f 39 → ¬f 56 → ¬f 80 → ¬f 92 → f 96 → ¬f 126 → False := fun u32 u39 u56 u80 u92 u96 u126 => q602079 u32 u39 u56 (fun tmp => q515257 u32 u80 tmp u92 u96) u92 u126
    have q602081 : ¬f 32 → f 39 → ¬f 56 → ¬f 92 → f 96 → ¬f 126 → False := fun u32 u39 u56 u92 u96 u126 => q602080 u32 u39 u56 (fun tmp => q4885 tmp u96) u92 u96 u126
    have q602085 : ¬f 32 → ¬f 56 → ¬f 92 → f 96 → ¬f 126 → False := fun u32 u56 u92 u96 u126 => q183670 (fun tmp => q602081 u32 tmp u56 u92 u96 u126)
    have q602090 : ¬f 52 → ¬f 102 → f 108 → False := fun u52 u102 u108 => q571249 u52 (fun tmp => q6162 tmp u108) u102
    have q602091 : ¬f 48 → ¬f 52 → ¬f 80 → f 95 → f 96 → f 108 → ¬f 111 → False := fun u48 u52 u80 u95 u96 u108 u111 => q602090 u52 (fun tmp => q509703 u48 u80 u95 u96 tmp u111) u108
    have q602093 : ¬f 32 → ¬f 48 → ¬f 52 → ¬f 80 → ¬f 92 → f 95 → f 96 → ¬f 111 → False := fun u32 u48 u52 u80 u92 u95 u96 u111 => q313238 u32 u48 u80 u92 u96 (fun tmp => q602091 u48 u52 u80 u95 u96 tmp u111)
    have q602094 : ¬f 32 → ¬f 48 → f 56 → ¬f 80 → ¬f 92 → f 95 → f 96 → ¬f 111 → False := fun u32 u48 u56 u80 u92 u95 u96 u111 => q602093 u32 u48 (fun tmp => q3488 tmp u56) u80 u92 u95 u96 u111
    have q602095 : ¬f 32 → f 56 → f 62 → ¬f 80 → ¬f 92 → f 95 → f 96 → ¬f 111 → False := fun u32 u56 u62 u80 u92 u95 u96 u111 => q602094 u32 (fun tmp => q4067 tmp u56 u62) u56 u80 u92 u95 u96 u111
    have q602096 : ¬f 32 → f 62 → ¬f 80 → ¬f 92 → f 95 → f 96 → ¬f 111 → ¬f 126 → False := fun u32 u62 u80 u92 u95 u96 u111 u126 => q602085 u32 (fun tmp => q602095 u32 tmp u62 u80 u92 u95 u96 u111) u92 u96 u126
    have q602097 : ¬f 32 → f 62 → ¬f 80 → ¬f 92 → f 95 → f 96 → f 109 → ¬f 126 → False := fun u32 u62 u80 u92 u95 u96 u109 u126 => q602096 u32 u62 u80 u92 u95 u96 (fun tmp => q6270 u109 tmp) u126
    have q602099 : ¬f 32 → f 62 → ¬f 78 → ¬f 80 → ¬f 92 → f 95 → f 96 → ¬f 126 → False := fun u32 u62 u78 u80 u92 u95 u96 u126 => q80321 u78 u95 u96 (fun tmp => q602097 u32 u62 u80 u92 u95 u96 tmp u126)
    have q602102 : ¬f 32 → f 62 → ¬f 80 → f 90 → ¬f 92 → f 94 → f 95 → f 96 → ¬f 126 → False := fun u32 u62 u80 u90 u92 u94 u95 u96 u126 => q602099 u32 u62 (fun tmp => q5513 tmp u90 u94 u96) u80 u92 u95 u96 u126
    have q602104 : ¬f 32 → f 62 → ¬f 80 → f 90 → ¬f 92 → f 94 → f 96 → ¬f 126 → False := fun u32 u62 u80 u90 u92 u94 u96 u126 => q5619 u32 u80 u92 (fun tmp => q602102 u32 u62 u80 u90 u92 u94 tmp u96 u126) u96
    have q602105 : ¬f 32 → f 62 → ¬f 80 → f 90 → ¬f 92 → f 96 → ¬f 126 → False := fun u32 u62 u80 u90 u92 u96 u126 => q344306 u32 u92 (fun tmp => q602104 u32 u62 u80 u90 u92 tmp u96 u126) u96
    have q602117 : ¬f 32 → ¬f 80 → f 90 → ¬f 92 → f 96 → ¬f 126 → False := fun u32 u80 u90 u92 u96 u126 => q17322 (fun tmp => q602105 u32 tmp u80 u90 u92 u96 u126) u126
    have q602123 : ¬f 32 → f 90 → ¬f 92 → f 96 → ¬f 126 → False := fun u32 u90 u92 u96 u126 => q602117 u32 (fun tmp => q4885 tmp u96) u90 u92 u96 u126
    have q602125 : ¬f 14 → ¬f 15 → ¬f 29 → f 37 → ¬f 38 → f 39 → f 47 → ¬f 53 → False := fun u14 u15 u29 u37 u38 u39 u47 u53 => q54566 u14 u15 u29 u37 u38 (fun tmp => q2834 u39 tmp u47) u53
    have q602126 : ¬f 14 → ¬f 15 → f 21 → f 22 → f 23 → ¬f 29 → f 37 → ¬f 38 → f 39 → f 47 → False := fun u14 u15 u21 u22 u23 u29 u37 u38 u39 u47 => q602125 u14 u15 u29 u37 u38 u39 u47 (fun tmp => q1151 u21 u22 u23 tmp)
    have q602127 : ¬f 14 → ¬f 15 → f 21 → f 22 → f 23 → f 37 → ¬f 38 → f 39 → f 47 → False := fun u14 u15 u21 u22 u23 u37 u38 u39 u47 => q602126 u14 u15 u21 u22 u23 (fun tmp => q1149 u21 u22 u23 tmp) u37 u38 u39 u47
    have q602128 : f 6 → ¬f 15 → f 21 → f 22 → f 23 → f 37 → ¬f 38 → f 39 → f 47 → False := fun u6 u15 u21 u22 u23 u37 u38 u39 u47 => q602127 (fun tmp => q318 u6 tmp u22) u15 u21 u22 u23 u37 u38 u39 u47
    have q602129 : f 6 → ¬f 15 → f 21 → f 22 → f 23 → f 37 → f 39 → f 47 → False := fun u6 u15 u21 u22 u23 u37 u39 u47 => q602128 u6 u15 u21 u22 u23 u37 (fun tmp => q321 u6 u22 tmp) u39 u47
    have q602130 : f 6 → ¬f 7 → ¬f 15 → f 21 → f 22 → f 23 → f 39 → f 47 → ¬f 55 → ¬f 103 → False := fun u6 u7 u15 u21 u22 u23 u39 u47 u55 u103 => q2314 u7 (fun tmp => q602129 u6 u15 u21 u22 u23 tmp u39 u47) u39 u55 u103
    have q602131 : f 6 → ¬f 7 → ¬f 15 → f 21 → f 22 → f 23 → f 39 → ¬f 55 → ¬f 56 → ¬f 103 → False := fun u6 u7 u15 u21 u22 u23 u39 u55 u56 u103 => q561283 (fun tmp => q602130 u6 u7 u15 u21 u22 u23 u39 tmp u55 u103) u56
    have q602132 : f 6 → ¬f 7 → ¬f 15 → f 22 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 86 → ¬f 87 → ¬f 103 → False := fun u6 u7 u15 u22 u23 u24 u30 u31 u39 u54 u55 u56 u86 u87 u103 => q304253 (fun tmp => q602131 u6 u7 u15 tmp u22 u23 u39 u55 u56 u103) u22 u23 u24 u30 u31 u54 u55 u86 u87
    have q602133 : f 6 → ¬f 7 → ¬f 15 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 86 → ¬f 87 → ¬f 103 → False := fun u6 u7 u15 u23 u24 u30 u31 u39 u54 u55 u56 u86 u87 u103 => q17240 (fun tmp => q602132 u6 u7 u15 tmp u23 u24 u30 u31 u39 u54 u55 u56 u86 u87 u103) u86
    have q602134 : f 6 → ¬f 7 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 54 → ¬f 55 → ¬f 56 → f 79 → ¬f 86 → ¬f 87 → ¬f 103 → False := fun u6 u7 u23 u24 u30 u31 u39 u54 u55 u56 u79 u86 u87 u103 => q602133 u6 u7 (fun tmp => q734 tmp u79) u23 u24 u30 u31 u39 u54 u55 u56 u86 u87 u103
    have q602135 : ¬f 7 → ¬f 16 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 54 → ¬f 55 → ¬f 56 → f 79 → ¬f 86 → ¬f 87 → ¬f 103 → False := fun u7 u16 u23 u24 u30 u31 u39 u54 u55 u56 u79 u86 u87 u103 => q449 (fun tmp => q602134 tmp u7 u23 u24 u30 u31 u39 u54 u55 u56 u79 u86 u87 u103) u7 u16 u24
    have q602139 : ¬f 7 → ¬f 16 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 54 → ¬f 55 → ¬f 56 → f 79 → ¬f 87 → f 90 → f 94 → f 96 → ¬f 103 → False := fun u7 u16 u23 u24 u30 u31 u39 u54 u55 u56 u79 u87 u90 u94 u96 u103 => q602135 u7 u16 u23 u24 u30 u31 u39 u54 u55 u56 u79 (fun tmp => q5512 tmp u90 u94 u96) u87 u103
    have q602140 : ¬f 7 → ¬f 16 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 87 → f 90 → f 94 → f 96 → ¬f 103 → ¬f 109 → False := fun u7 u16 u23 u24 u30 u31 u39 u54 u55 u56 u87 u90 u94 u96 u103 u109 => q112366 (fun tmp => q602139 u7 u16 u23 u24 u30 u31 u39 u54 u55 u56 tmp u87 u90 u94 u96 u103) u90 u94 u96 u109
    have q602142 : ¬f 7 → ¬f 16 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 80 → ¬f 87 → f 90 → ¬f 92 → ¬f 95 → f 96 → ¬f 103 → ¬f 109 → False := fun u7 u16 u23 u24 u30 u31 u39 u54 u55 u56 u80 u87 u90 u92 u95 u96 u103 u109 => q5624 u80 u92 (fun tmp => q602140 u7 u16 u23 u24 u30 u31 u39 u54 u55 u56 u87 u90 tmp u96 u103 u109) u95 u96
    have q602143 : ¬f 7 → ¬f 16 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 63 → ¬f 80 → ¬f 87 → f 90 → ¬f 92 → ¬f 95 → f 96 → ¬f 103 → ¬f 123 → False := fun u7 u16 u23 u24 u30 u31 u39 u48 u54 u55 u56 u63 u80 u87 u90 u92 u95 u96 u103 u123 => q602142 u7 u16 u23 u24 u30 u31 u39 u54 u55 u56 u80 u87 u90 u92 u95 u96 u103 (fun tmp => q596415 u48 u63 u80 u95 tmp u123)
    have q602144 : ¬f 7 → ¬f 16 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 63 → ¬f 80 → ¬f 87 → f 90 → f 91 → ¬f 92 → f 96 → ¬f 103 → ¬f 123 → False := fun u7 u16 u23 u24 u30 u31 u39 u48 u54 u55 u56 u63 u80 u87 u90 u91 u92 u96 u103 u123 => q602143 u7 u16 u23 u24 u30 u31 u39 u48 u54 u55 u56 u63 u80 u87 u90 u92 (fun tmp => q5547 u91 tmp u96) u96 u103 u123
    have q602145 : ¬f 7 → ¬f 16 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 63 → ¬f 80 → ¬f 87 → f 90 → f 91 → ¬f 92 → f 96 → ¬f 103 → False := fun u7 u16 u23 u24 u30 u31 u39 u48 u54 u55 u56 u63 u80 u87 u90 u91 u92 u96 u103 => q602144 u7 u16 u23 u24 u30 u31 u39 u48 u54 u55 u56 u63 u80 u87 u90 u91 u92 u96 u103 (fun tmp => q6802 u91 tmp)
    have q602163 : ¬f 7 → f 12 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 63 → ¬f 80 → ¬f 87 → f 90 → f 91 → ¬f 92 → f 96 → ¬f 103 → False := fun u7 u12 u23 u24 u30 u31 u39 u48 u54 u55 u56 u63 u80 u87 u90 u91 u92 u96 u103 => q602145 u7 (fun tmp => q514774 u12 tmp u80 u92 u96) u23 u24 u30 u31 u39 u48 u54 u55 u56 u63 u80 u87 u90 u91 u92 u96 u103
    have q602164 : ¬f 7 → f 12 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 63 → ¬f 87 → f 90 → f 91 → ¬f 92 → f 96 → ¬f 103 → False := fun u7 u12 u23 u24 u30 u31 u39 u48 u54 u55 u56 u63 u87 u90 u91 u92 u96 u103 => q602163 u7 u12 u23 u24 u30 u31 u39 u48 u54 u55 u56 u63 (fun tmp => q4885 tmp u96) u87 u90 u91 u92 u96 u103
    have q602165 : ¬f 7 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 63 → ¬f 76 → ¬f 87 → f 90 → f 91 → ¬f 92 → f 96 → ¬f 103 → False := fun u7 u23 u24 u30 u31 u39 u48 u54 u55 u56 u63 u76 u87 u90 u91 u92 u96 u103 => q17171 (fun tmp => q602164 u7 tmp u23 u24 u30 u31 u39 u48 u54 u55 u56 u63 u87 u90 u91 u92 u96 u103) u76
    have q602166 : ¬f 7 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 63 → ¬f 87 → f 90 → f 91 → ¬f 92 → f 96 → ¬f 103 → False := fun u7 u23 u24 u30 u31 u39 u48 u54 u55 u56 u63 u87 u90 u91 u92 u96 u103 => q602165 u7 u23 u24 u30 u31 u39 u48 u54 u55 u56 u63 (fun tmp => q558693 tmp) u87 u90 u91 u92 u96 u103
    have q602167 : ¬f 7 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 63 → ¬f 87 → f 90 → f 91 → ¬f 92 → f 96 → False := fun u7 u23 u24 u30 u31 u39 u48 u54 u55 u56 u63 u87 u90 u91 u92 u96 => q602166 u7 u23 u24 u30 u31 u39 u48 u54 u55 u56 u63 u87 u90 u91 u92 u96 (fun tmp => q303946 u56 tmp)
    have q602168 : ¬f 7 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 54 → ¬f 56 → ¬f 63 → ¬f 87 → f 90 → f 91 → ¬f 92 → f 96 → f 119 → False := fun u7 u23 u24 u30 u31 u39 u48 u54 u56 u63 u87 u90 u91 u92 u96 u119 => q602167 u7 u23 u24 u30 u31 u39 u48 u54 (fun tmp => q6633 tmp u119) u56 u63 u87 u90 u91 u92 u96
    have q602169 : ¬f 7 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 54 → ¬f 56 → ¬f 63 → ¬f 87 → f 90 → f 91 → ¬f 92 → f 96 → False := fun u7 u23 u24 u30 u31 u39 u48 u54 u56 u63 u87 u90 u91 u92 u96 => q6701 u56 (fun tmp => q602168 u7 u23 u24 u30 u31 u39 u48 u54 u56 u63 u87 u90 u91 u92 u96 tmp)
    have q602170 : f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 54 → ¬f 56 → ¬f 63 → ¬f 87 → f 90 → f 91 → ¬f 92 → f 96 → False := fun u23 u24 u30 u31 u39 u48 u54 u56 u63 u87 u90 u91 u92 u96 => q602169 (fun tmp => q365 tmp u23 u39) u23 u24 u30 u31 u39 u48 u54 u56 u63 u87 u90 u91 u92 u96
    have q602171 : ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 54 → ¬f 56 → ¬f 63 → ¬f 87 → f 90 → f 91 → ¬f 92 → f 96 → False := fun u24 u30 u31 u39 u48 u54 u56 u63 u87 u90 u91 u92 u96 => q17255 (fun tmp => q602170 tmp u24 u30 u31 u39 u48 u54 u56 u63 u87 u90 u91 u92 u96) u87
    have q602172 : ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 54 → ¬f 56 → ¬f 63 → f 90 → f 91 → ¬f 92 → f 96 → False := fun u24 u30 u31 u39 u48 u54 u56 u63 u90 u91 u92 u96 => q602171 u24 u30 u31 u39 u48 u54 u56 u63 (fun tmp => q125052 u56 tmp) u90 u91 u92 u96
    have q602173 : ¬f 24 → ¬f 30 → ¬f 31 → ¬f 48 → ¬f 54 → ¬f 56 → ¬f 63 → f 90 → f 91 → ¬f 92 → f 96 → False := fun u24 u30 u31 u48 u54 u56 u63 u90 u91 u92 u96 => q183670 (fun tmp => q602172 u24 u30 u31 tmp u48 u54 u56 u63 u90 u91 u92 u96)
    have q602176 : ¬f 3 → ¬f 11 → f 27 → f 34 → ¬f 51 → ¬f 53 → ¬f 107 → False := fun u3 u11 u27 u34 u51 u53 u107 => q417166 u3 u34 u51 u53 (fun tmp => q198415 u11 u27 tmp u107)
    have q602177 : ¬f 3 → ¬f 11 → f 27 → ¬f 51 → ¬f 53 → ¬f 100 → ¬f 107 → False := fun u3 u11 u27 u51 u53 u100 u107 => q2114 (fun tmp => q602176 u3 u11 u27 tmp u51 u53 u107) u100
    have q602178 : ¬f 3 → ¬f 11 → f 27 → ¬f 51 → ¬f 53 → ¬f 100 → f 108 → False := fun u3 u11 u27 u51 u53 u100 u108 => q602177 u3 u11 u27 u51 u53 u100 (fun tmp => q6143 tmp u108)
    have q602179 : ¬f 3 → ¬f 11 → ¬f 20 → f 27 → ¬f 51 → ¬f 53 → ¬f 83 → f 84 → ¬f 92 → f 108 → False := fun u3 u11 u20 u27 u51 u53 u83 u84 u92 u108 => q602178 u3 u11 u27 u51 u53 (fun tmp => q172047 u20 u83 u84 u92 tmp) u108
    have q602180 : ¬f 3 → ¬f 11 → ¬f 20 → f 27 → ¬f 51 → ¬f 53 → ¬f 83 → ¬f 92 → f 108 → False := fun u3 u11 u20 u27 u51 u53 u83 u92 u108 => q17224 u20 (fun tmp => q602179 u3 u11 u20 u27 u51 u53 u83 tmp u92 u108)
    have q602181 : ¬f 11 → f 19 → ¬f 20 → f 23 → f 27 → ¬f 51 → ¬f 53 → ¬f 83 → ¬f 92 → f 108 → False := fun u11 u19 u20 u23 u27 u51 u53 u83 u92 u108 => q602180 (fun tmp => q1055 tmp u19 u23 u27) u11 u20 u27 u51 u53 u83 u92 u108
    have q602182 : ¬f 11 → f 19 → ¬f 20 → f 23 → f 27 → ¬f 53 → ¬f 83 → ¬f 92 → f 108 → False := fun u11 u19 u20 u23 u27 u53 u83 u92 u108 => q602181 u11 u19 u20 u23 u27 (fun tmp => q1056 u19 u23 u27 tmp) u53 u83 u92 u108
    have q602183 : ¬f 11 → f 19 → ¬f 20 → f 21 → f 23 → f 27 → f 37 → ¬f 83 → ¬f 92 → f 108 → False := fun u11 u19 u20 u21 u23 u27 u37 u83 u92 u108 => q602182 u11 u19 u20 u23 u27 (fun tmp => q3272 u21 u37 tmp) u83 u92 u108
    have q602184 : ¬f 7 → ¬f 11 → f 19 → ¬f 20 → f 21 → f 23 → f 27 → f 37 → ¬f 55 → ¬f 80 → ¬f 83 → ¬f 92 → ¬f 103 → False := fun u7 u11 u19 u20 u21 u23 u27 u37 u55 u80 u83 u92 u103 => q543827 u7 u23 u55 u80 u103 (fun tmp => q602183 u11 u19 u20 u21 u23 u27 u37 u83 u92 tmp)
    have q602185 : ¬f 7 → ¬f 11 → f 19 → ¬f 20 → f 21 → f 23 → f 27 → f 39 → ¬f 55 → ¬f 80 → ¬f 83 → ¬f 92 → ¬f 103 → False := fun u7 u11 u19 u20 u21 u23 u27 u39 u55 u80 u83 u92 u103 => q2314 u7 (fun tmp => q602184 u7 u11 u19 u20 u21 u23 u27 tmp u55 u80 u83 u92 u103) u39 u55 u103
    have q602186 : ¬f 7 → ¬f 11 → f 19 → f 21 → f 23 → f 27 → ¬f 31 → f 39 → ¬f 55 → ¬f 80 → ¬f 83 → ¬f 87 → ¬f 92 → ¬f 103 → False := fun u7 u11 u19 u21 u23 u27 u31 u39 u55 u80 u83 u87 u92 u103 => q602185 u7 u11 u19 (fun tmp => q540234 tmp u27 u31 u55 u87) u21 u23 u27 u39 u55 u80 u83 u92 u103
    have q602187 : ¬f 7 → ¬f 11 → f 21 → f 23 → ¬f 24 → f 27 → ¬f 31 → f 39 → ¬f 55 → ¬f 80 → ¬f 83 → ¬f 87 → ¬f 92 → ¬f 103 → False := fun u7 u11 u21 u23 u24 u27 u31 u39 u55 u80 u83 u87 u92 u103 => q1304 u7 (fun tmp => q602186 u7 u11 tmp u21 u23 u27 u31 u39 u55 u80 u83 u87 u92 u103) u23 u24 u31 u55 u87
    have q602188 : ¬f 7 → ¬f 11 → f 23 → ¬f 24 → f 27 → ¬f 31 → f 39 → ¬f 55 → ¬f 80 → ¬f 83 → ¬f 87 → ¬f 92 → ¬f 103 → False := fun u7 u11 u23 u24 u27 u31 u39 u55 u80 u83 u87 u92 u103 => q514239 u7 (fun tmp => q602187 u7 u11 tmp u23 u24 u27 u31 u39 u55 u80 u83 u87 u92 u103) u24 u31 u55 u87
    have q602193 : ¬f 7 → f 12 → f 23 → ¬f 24 → f 27 → ¬f 31 → f 39 → ¬f 55 → ¬f 80 → ¬f 83 → ¬f 87 → ¬f 92 → ¬f 103 → False := fun u7 u12 u23 u24 u27 u31 u39 u55 u80 u83 u87 u92 u103 => q602188 u7 (fun tmp => q588 tmp u12 u27) u23 u24 u27 u31 u39 u55 u80 u83 u87 u92 u103
    have q602195 : ¬f 7 → f 12 → f 23 → ¬f 24 → f 27 → ¬f 31 → f 39 → ¬f 55 → ¬f 80 → ¬f 87 → ¬f 91 → ¬f 92 → ¬f 103 → False := fun u7 u12 u23 u24 u27 u31 u39 u55 u80 u87 u91 u92 u103 => q602193 u7 u12 u23 u24 u27 u31 u39 u55 u80 (fun tmp => q189636 tmp u87 u91) u87 u92 u103
    have q602196 : ¬f 7 → f 12 → f 23 → ¬f 24 → ¬f 31 → f 39 → ¬f 55 → ¬f 80 → ¬f 87 → ¬f 91 → ¬f 92 → ¬f 103 → False := fun u7 u12 u23 u24 u31 u39 u55 u80 u87 u91 u92 u103 => q17282 (fun tmp => q602195 u7 u12 u23 u24 tmp u31 u39 u55 u80 u87 u91 u92 u103) u91
    have q602197 : ¬f 7 → f 12 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 63 → ¬f 80 → ¬f 87 → f 90 → ¬f 92 → f 96 → ¬f 103 → False := fun u7 u12 u23 u24 u30 u31 u39 u48 u54 u55 u56 u63 u80 u87 u90 u92 u96 u103 => q602196 u7 u12 u23 u24 u31 u39 u55 u80 u87 (fun tmp => q602173 u24 u30 u31 u48 u54 u56 u63 u90 tmp u92 u96) u92 u103
    have q602198 : f 12 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 63 → ¬f 80 → ¬f 87 → f 90 → ¬f 92 → f 96 → ¬f 103 → False := fun u12 u23 u24 u30 u31 u39 u48 u54 u55 u56 u63 u80 u87 u90 u92 u96 u103 => q602197 (fun tmp => q365 tmp u23 u39) u12 u23 u24 u30 u31 u39 u48 u54 u55 u56 u63 u80 u87 u90 u92 u96 u103
    have q602199 : f 12 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 55 → ¬f 56 → f 62 → ¬f 63 → ¬f 80 → ¬f 87 → f 90 → ¬f 92 → f 96 → ¬f 103 → f 118 → False := fun u12 u23 u24 u30 u31 u39 u48 u55 u56 u62 u63 u80 u87 u90 u92 u96 u103 u118 => q602198 u12 u23 u24 u30 u31 u39 u48 (fun tmp => q118208 tmp u62 u118) u55 u56 u63 u80 u87 u90 u92 u96 u103
    have q602200 : f 12 → f 23 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 56 → f 62 → ¬f 63 → ¬f 80 → ¬f 87 → f 90 → ¬f 92 → f 96 → ¬f 103 → f 118 → f 119 → False := fun u12 u23 u24 u30 u31 u39 u48 u56 u62 u63 u80 u87 u90 u92 u96 u103 u118 u119 => q602199 u12 u23 u24 u30 u31 u39 u48 (fun tmp => q6633 tmp u119) u56 u62 u63 u80 u87 u90 u92 u96 u103 u118
    have q602201 : f 12 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 56 → f 62 → ¬f 63 → ¬f 80 → ¬f 87 → f 90 → ¬f 92 → f 96 → ¬f 103 → f 118 → f 119 → False := fun u12 u24 u30 u31 u39 u48 u56 u62 u63 u80 u87 u90 u92 u96 u103 u118 u119 => q17255 (fun tmp => q602200 u12 tmp u24 u30 u31 u39 u48 u56 u62 u63 u80 u87 u90 u92 u96 u103 u118 u119) u87
    have q602202 : f 12 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 56 → f 62 → ¬f 63 → ¬f 80 → ¬f 87 → f 90 → ¬f 92 → f 96 → f 118 → f 119 → False := fun u12 u24 u30 u31 u39 u48 u56 u62 u63 u80 u87 u90 u92 u96 u118 u119 => q602201 u12 u24 u30 u31 u39 u48 u56 u62 u63 u80 u87 u90 u92 u96 (fun tmp => q303946 u56 tmp) u118 u119
    have q602203 : f 12 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 56 → f 62 → ¬f 63 → ¬f 80 → ¬f 87 → f 90 → ¬f 92 → f 96 → f 119 → False := fun u12 u24 u30 u31 u39 u48 u56 u62 u63 u80 u87 u90 u92 u96 u119 => q6700 u56 (fun tmp => q602202 u12 u24 u30 u31 u39 u48 u56 u62 u63 u80 u87 u90 u92 u96 tmp u119)
    have q602204 : f 12 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 56 → f 62 → ¬f 63 → ¬f 80 → ¬f 87 → f 90 → ¬f 92 → f 96 → False := fun u12 u24 u30 u31 u39 u48 u56 u62 u63 u80 u87 u90 u92 u96 => q6701 u56 (fun tmp => q602203 u12 u24 u30 u31 u39 u48 u56 u62 u63 u80 u87 u90 u92 u96 tmp)
    have q602205 : f 12 → ¬f 24 → ¬f 30 → ¬f 31 → f 39 → ¬f 48 → ¬f 56 → f 62 → ¬f 63 → ¬f 80 → f 90 → ¬f 92 → f 96 → False := fun u12 u24 u30 u31 u39 u48 u56 u62 u63 u80 u90 u92 u96 => q602204 u12 u24 u30 u31 u39 u48 u56 u62 u63 u80 (fun tmp => q125052 u56 tmp) u90 u92 u96
    have q602206 : f 12 → ¬f 24 → ¬f 30 → ¬f 31 → f 32 → f 39 → ¬f 48 → f 62 → ¬f 63 → ¬f 80 → f 90 → ¬f 92 → f 96 → False := fun u12 u24 u30 u31 u32 u39 u48 u62 u63 u80 u90 u92 u96 => q602205 u12 u24 u30 u31 u39 u48 (fun tmp => q4068 u32 tmp u62) u62 u63 u80 u90 u92 u96
    have q602207 : f 12 → ¬f 30 → ¬f 31 → f 32 → f 39 → ¬f 48 → f 62 → ¬f 63 → ¬f 80 → f 90 → ¬f 92 → f 96 → False := fun u12 u30 u31 u32 u39 u48 u62 u63 u80 u90 u92 u96 => q602206 u12 (fun tmp => q1840 tmp u32 u96) u30 u31 u32 u39 u48 u62 u63 u80 u90 u92 u96
    have q602208 : f 12 → ¬f 30 → f 32 → f 39 → ¬f 48 → f 62 → ¬f 63 → ¬f 80 → f 90 → ¬f 92 → f 96 → False := fun u12 u30 u32 u39 u48 u62 u63 u80 u90 u92 u96 => q602207 u12 u30 (fun tmp => q1821 tmp u32 u96) u32 u39 u48 u62 u63 u80 u90 u92 u96
    have q602209 : f 12 → f 32 → f 39 → ¬f 48 → f 62 → ¬f 63 → ¬f 80 → f 90 → ¬f 92 → f 96 → False := fun u12 u32 u39 u48 u62 u63 u80 u90 u92 u96 => q602208 u12 (fun tmp => q1730 tmp u32 u62) u32 u39 u48 u62 u63 u80 u90 u92 u96
    have q602211 : f 12 → f 32 → f 39 → f 62 → ¬f 63 → ¬f 80 → f 90 → ¬f 92 → f 96 → False := fun u12 u32 u39 u62 u63 u80 u90 u92 u96 => q602209 u12 u32 u39 (fun tmp => q4070 u32 tmp u62) u62 u63 u80 u90 u92 u96
    have q602212 : f 12 → f 32 → f 39 → f 62 → ¬f 80 → f 90 → ¬f 92 → f 96 → False := fun u12 u32 u39 u62 u80 u90 u92 u96 => q602211 u12 u32 u39 u62 (fun tmp => q4051 u32 u62 tmp) u80 u90 u92 u96
    have q602213 : f 12 → f 39 → f 62 → ¬f 80 → f 90 → ¬f 92 → f 96 → ¬f 126 → False := fun u12 u39 u62 u80 u90 u92 u96 u126 => q602123 (fun tmp => q602212 u12 tmp u39 u62 u80 u90 u92 u96) u90 u92 u96 u126
    have q602214 : f 12 → f 39 → f 62 → f 90 → ¬f 92 → f 96 → ¬f 126 → False := fun u12 u39 u62 u90 u92 u96 u126 => q602213 u12 u39 u62 (fun tmp => q4885 tmp u96) u90 u92 u96 u126
    have q602224 : f 39 → f 62 → ¬f 76 → f 90 → ¬f 92 → f 96 → ¬f 126 → False := fun u39 u62 u76 u90 u92 u96 u126 => q17171 (fun tmp => q602214 tmp u39 u62 u90 u92 u96 u126) u76
    have q602225 : f 39 → f 62 → f 90 → ¬f 92 → f 96 → ¬f 126 → False := fun u39 u62 u90 u92 u96 u126 => q602224 u39 u62 (fun tmp => q558693 tmp) u90 u92 u96 u126
    have q602227 : f 39 → f 90 → ¬f 92 → f 96 → ¬f 126 → False := fun u39 u90 u92 u96 u126 => q17322 (fun tmp => q602225 u39 tmp u90 u92 u96 u126) u126
    have q602233 : f 90 → ¬f 92 → f 96 → ¬f 126 → False := fun u90 u92 u96 u126 => q183670 (fun tmp => q602227 tmp u90 u92 u96 u126)
    have q602236 : ¬f 6 → ¬f 7 → ¬f 20 → f 22 → f 23 → ¬f 24 → ¬f 27 → ¬f 30 → ¬f 31 → ¬f 54 → ¬f 55 → f 84 → ¬f 86 → ¬f 87 → f 90 → ¬f 92 → False := fun u6 u7 u20 u22 u23 u24 u27 u30 u31 u54 u55 u84 u86 u87 u90 u92 => q1304 u7 (fun tmp => q574245 u6 tmp u20 u22 u24 u27 u30 u54 u84 u86 u90 u92) u23 u24 u31 u55 u87
    have q602243 : ¬f 6 → ¬f 7 → ¬f 20 → f 22 → ¬f 24 → ¬f 27 → ¬f 30 → ¬f 31 → ¬f 54 → ¬f 55 → f 84 → ¬f 86 → ¬f 87 → f 90 → ¬f 92 → False := fun u6 u7 u20 u22 u24 u27 u30 u31 u54 u55 u84 u86 u87 u90 u92 => q17255 (fun tmp => q602236 u6 u7 u20 u22 tmp u24 u27 u30 u31 u54 u55 u84 u86 u87 u90 u92) u87
    have q602244 : ¬f 6 → ¬f 7 → ¬f 20 → f 22 → ¬f 24 → ¬f 27 → ¬f 30 → ¬f 31 → ¬f 54 → ¬f 55 → ¬f 86 → ¬f 87 → f 90 → ¬f 92 → False := fun u6 u7 u20 u22 u24 u27 u30 u31 u54 u55 u86 u87 u90 u92 => q17224 u20 (fun tmp => q602243 u6 u7 u20 u22 u24 u27 u30 u31 u54 u55 tmp u86 u87 u90 u92)
    have q602245 : ¬f 6 → ¬f 7 → ¬f 20 → ¬f 24 → ¬f 27 → ¬f 30 → ¬f 31 → ¬f 54 → ¬f 55 → ¬f 86 → ¬f 87 → f 90 → ¬f 92 → False := fun u6 u7 u20 u24 u27 u30 u31 u54 u55 u86 u87 u90 u92 => q17240 (fun tmp => q602244 u6 u7 u20 tmp u24 u27 u30 u31 u54 u55 u86 u87 u90 u92) u86
    have q602246 : ¬f 27 → ¬f 75 → ¬f 78 → ¬f 79 → f 90 → f 91 → ¬f 92 → ¬f 109 → ¬f 123 → False := fun u27 u75 u78 u79 u90 u91 u92 u109 u123 => q4757 u78 u79 (fun tmp => q196638 u27 u75 u90 u91 u92 tmp u123) u109
    have q602247 : ¬f 27 → ¬f 76 → ¬f 78 → ¬f 79 → f 90 → f 91 → ¬f 92 → ¬f 107 → ¬f 109 → ¬f 123 → False := fun u27 u76 u78 u79 u90 u91 u92 u107 u109 u123 => q602246 u27 (fun tmp => q155971 tmp u76 u79 u107) u78 u79 u90 u91 u92 u109 u123
    have q602250 : ¬f 27 → ¬f 78 → ¬f 79 → f 90 → f 91 → ¬f 92 → ¬f 107 → ¬f 109 → ¬f 123 → False := fun u27 u78 u79 u90 u91 u92 u107 u109 u123 => q602247 u27 (fun tmp => q558693 tmp) u78 u79 u90 u91 u92 u107 u109 u123
    have q602251 : ¬f 27 → ¬f 78 → ¬f 79 → f 90 → f 91 → ¬f 92 → ¬f 107 → ¬f 109 → False := fun u27 u78 u79 u90 u91 u92 u107 u109 => q602250 u27 u78 u79 u90 u91 u92 u107 u109 (fun tmp => q6802 u91 tmp)
    have q602254 : ¬f 29 → f 61 → f 62 → ¬f 93 → ¬f 109 → f 125 → c 13 5 → ¬c 23 7 → False := fun u29 u61 u62 u93 u109 u125 u785 u887 => q569637 u29 (fun tmp => q3839 tmp u61 u62 u125) u93 u109 u785 u887
    have q602255 : f 61 → f 62 → ¬f 93 → ¬f 109 → f 125 → c 13 5 → ¬c 23 7 → False := fun u61 u62 u93 u109 u125 u785 u887 => q602254 (fun tmp => q3840 tmp u61 u62 u125) u61 u62 u93 u109 u125 u785 u887
    have q602256 : f 61 → f 62 → ¬f 93 → ¬f 109 → f 125 → c 11 5 → ¬c 23 7 → False := fun u61 u62 u93 u109 u125 u765 u887 => q190553 u765 (fun tmp => q602255 u61 u62 u93 u109 u125 tmp u887)
    have q602257 : f 62 → ¬f 93 → ¬f 109 → f 125 → ¬f 126 → c 11 5 → ¬c 23 7 → False := fun u62 u93 u109 u125 u126 u765 u887 => q6916 (fun tmp => q602256 tmp u62 u93 u109 u125 u765 u887) u93 u109 u125 u126
    have q602258 : f 62 → ¬f 93 → ¬f 109 → f 125 → ¬f 126 → c 10 5 → ¬c 23 7 → False := fun u62 u93 u109 u125 u126 u755 u887 => q18262 u755 (fun tmp => q602257 u62 u93 u109 u125 u126 tmp u887)
    have q602259 : f 62 → ¬f 63 → ¬f 93 → ¬f 95 → ¬f 109 → ¬f 111 → ¬f 123 → ¬f 126 → c 10 5 → ¬c 23 7 → False := fun u62 u63 u93 u95 u109 u111 u123 u126 u755 u887 => q7003 u63 u95 u111 u123 (fun tmp => q602258 u62 u93 u109 tmp u126 u755 u887)
    have q602260 : f 62 → ¬f 63 → ¬f 93 → ¬f 95 → ¬f 109 → ¬f 111 → ¬f 123 → ¬f 126 → c 8 4 → ¬c 23 7 → False := fun u62 u63 u93 u95 u109 u111 u123 u126 u734 u887 => q190532 u734 (fun tmp => q602259 u62 u63 u93 u95 u109 u111 u123 u126 tmp u887)
    have q602261 : f 62 → ¬f 63 → f 79 → f 91 → ¬f 93 → ¬f 109 → ¬f 111 → ¬f 123 → ¬f 126 → c 8 4 → ¬c 23 7 → False := fun u62 u63 u79 u91 u93 u109 u111 u123 u126 u734 u887 => q602260 u62 u63 u93 (fun tmp => q5568 u79 u91 tmp) u109 u111 u123 u126 u734 u887
    have q602262 : f 62 → ¬f 63 → f 79 → f 91 → ¬f 109 → ¬f 111 → ¬f 123 → ¬f 126 → c 8 4 → ¬c 23 7 → False := fun u62 u63 u79 u91 u109 u111 u123 u126 u734 u887 => q602261 u62 u63 u79 u91 (fun tmp => q4739 u79 tmp) u109 u111 u123 u126 u734 u887
    have q602263 : ¬f 14 → f 62 → ¬f 63 → ¬f 78 → f 79 → f 91 → ¬f 109 → ¬f 111 → ¬f 123 → ¬f 126 → c 6 3 → ¬c 23 7 → False := fun u14 u62 u63 u78 u79 u91 u109 u111 u123 u126 u713 u887 => q190677 u14 u78 u713 (fun tmp => q602262 u62 u63 u79 u91 u109 u111 u123 u126 tmp u887)
    have q602264 : ¬f 14 → ¬f 27 → f 62 → ¬f 63 → ¬f 78 → f 90 → f 91 → ¬f 92 → ¬f 107 → ¬f 109 → ¬f 111 → ¬f 123 → ¬f 126 → c 6 3 → ¬c 23 7 → False := fun u14 u27 u62 u63 u78 u90 u91 u92 u107 u109 u111 u123 u126 u713 u887 => q602251 u27 u78 (fun tmp => q602263 u14 u62 u63 u78 tmp u91 u109 u111 u123 u126 u713 u887) u90 u91 u92 u107 u109
    have q602265 : ¬f 14 → ¬f 27 → f 62 → ¬f 63 → f 90 → f 91 → ¬f 92 → f 102 → ¬f 107 → ¬f 109 → f 110 → ¬f 111 → ¬f 123 → ¬f 126 → c 6 3 → ¬c 23 7 → False := fun u14 u27 u62 u63 u90 u91 u92 u102 u107 u109 u110 u111 u123 u126 u713 u887 => q602264 u14 u27 u62 u63 (fun tmp => q6245 tmp u102 u110) u90 u91 u92 u107 u109 u111 u123 u126 u713 u887
    have q602266 : ¬f 14 → ¬f 27 → f 62 → ¬f 63 → f 90 → f 91 → ¬f 92 → f 102 → ¬f 107 → f 110 → ¬f 111 → ¬f 123 → ¬f 126 → c 6 3 → ¬c 23 7 → False := fun u14 u27 u62 u63 u90 u91 u92 u102 u107 u110 u111 u123 u126 u713 u887 => q602265 u14 u27 u62 u63 u90 u91 u92 u102 u107 (fun tmp => q6226 u102 tmp u110) u110 u111 u123 u126 u713 u887
    have q602267 : ¬f 14 → ¬f 27 → f 62 → ¬f 63 → f 90 → f 91 → ¬f 92 → f 102 → ¬f 107 → f 108 → f 110 → ¬f 123 → ¬f 126 → c 6 3 → ¬c 23 7 → False := fun u14 u27 u62 u63 u90 u91 u92 u102 u107 u108 u110 u123 u126 u713 u887 => q602266 u14 u27 u62 u63 u90 u91 u92 u102 u107 u110 (fun tmp => q6311 u108 u110 tmp) u123 u126 u713 u887
    have q602268 : ¬f 14 → ¬f 27 → ¬f 38 → f 62 → ¬f 63 → ¬f 70 → f 90 → f 91 → ¬f 92 → f 102 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → c 6 3 → ¬c 23 7 → False := fun u14 u27 u38 u62 u63 u70 u90 u91 u92 u102 u107 u108 u123 u126 u713 u887 => q117182 u38 u70 (fun tmp => q602267 u14 u27 u62 u63 u90 u91 u92 u102 u107 u108 tmp u123 u126 u713 u887)
    have q602269 : f 6 → f 22 → ¬f 27 → ¬f 38 → f 62 → ¬f 63 → ¬f 70 → f 90 → f 91 → ¬f 92 → f 102 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → c 6 3 → ¬c 23 7 → False := fun u6 u22 u27 u38 u62 u63 u70 u90 u91 u92 u102 u107 u108 u123 u126 u713 u887 => q602268 (fun tmp => q318 u6 tmp u22) u27 u38 u62 u63 u70 u90 u91 u92 u102 u107 u108 u123 u126 u713 u887
    have q602270 : f 6 → f 22 → ¬f 27 → ¬f 38 → f 62 → ¬f 63 → f 90 → f 91 → ¬f 92 → f 102 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → c 6 3 → ¬c 23 7 → False := fun u6 u22 u27 u38 u62 u63 u90 u91 u92 u102 u107 u108 u123 u126 u713 u887 => q602269 u6 u22 u27 u38 u62 u63 (fun tmp => q344 u6 tmp) u90 u91 u92 u102 u107 u108 u123 u126 u713 u887
    have q602271 : ¬f 7 → ¬f 20 → f 22 → ¬f 24 → ¬f 27 → ¬f 30 → ¬f 31 → ¬f 38 → ¬f 54 → ¬f 55 → f 62 → ¬f 63 → ¬f 86 → ¬f 87 → f 90 → f 91 → ¬f 92 → f 102 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → c 6 3 → ¬c 23 7 → False := fun u7 u20 u22 u24 u27 u30 u31 u38 u54 u55 u62 u63 u86 u87 u90 u91 u92 u102 u107 u108 u123 u126 u713 u887 => q602245 (fun tmp => q602270 tmp u22 u27 u38 u62 u63 u90 u91 u92 u102 u107 u108 u123 u126 u713 u887) u7 u20 u24 u27 u30 u31 u54 u55 u86 u87 u90 u92
    have q602272 : ¬f 7 → ¬f 20 → ¬f 24 → ¬f 27 → ¬f 30 → ¬f 31 → ¬f 38 → ¬f 54 → ¬f 55 → f 62 → ¬f 63 → ¬f 86 → ¬f 87 → f 90 → f 91 → ¬f 92 → f 102 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → c 6 3 → ¬c 23 7 → False := fun u7 u20 u24 u27 u30 u31 u38 u54 u55 u62 u63 u86 u87 u90 u91 u92 u102 u107 u108 u123 u126 u713 u887 => q17240 (fun tmp => q602271 u7 u20 tmp u24 u27 u30 u31 u38 u54 u55 u62 u63 u86 u87 u90 u91 u92 u102 u107 u108 u123 u126 u713 u887) u86
    have q602273 : ¬f 7 → ¬f 20 → ¬f 24 → ¬f 27 → ¬f 30 → ¬f 31 → ¬f 38 → ¬f 54 → ¬f 55 → f 62 → ¬f 63 → ¬f 87 → f 90 → f 91 → ¬f 92 → f 102 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → c 6 3 → ¬c 23 7 → False := fun u7 u20 u24 u27 u30 u31 u38 u54 u55 u62 u63 u87 u90 u91 u92 u102 u107 u108 u123 u126 u713 u887 => q602272 u7 u20 u24 u27 u30 u31 u38 u54 u55 u62 u63 (fun tmp => q523150 u38 tmp) u87 u90 u91 u92 u102 u107 u108 u123 u126 u713 u887
    have q602274 : ¬f 7 → ¬f 20 → ¬f 24 → ¬f 27 → ¬f 30 → ¬f 31 → ¬f 38 → ¬f 54 → ¬f 55 → f 62 → ¬f 63 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → c 6 3 → ¬c 23 7 → False := fun u7 u20 u24 u27 u30 u31 u38 u54 u55 u62 u63 u87 u90 u91 u92 u107 u108 u123 u126 u713 u887 => q17308 u38 (fun tmp => q602273 u7 u20 u24 u27 u30 u31 u38 u54 u55 u62 u63 u87 u90 u91 u92 tmp u107 u108 u123 u126 u713 u887)
    have q602279 : ¬f 7 → ¬f 20 → ¬f 24 → ¬f 27 → ¬f 30 → ¬f 31 → ¬f 38 → ¬f 54 → ¬f 55 → f 62 → ¬f 63 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → c 4 2 → ¬c 23 7 → False := fun u7 u20 u24 u27 u30 u31 u38 u54 u55 u62 u63 u87 u90 u91 u92 u107 u108 u123 u126 u692 u887 => q190518 u692 (fun tmp => q602274 u7 u20 u24 u27 u30 u31 u38 u54 u55 u62 u63 u87 u90 u91 u92 u107 u108 u123 u126 tmp u887)
    have q602280 : ¬f 7 → ¬f 20 → ¬f 24 → ¬f 27 → ¬f 30 → ¬f 31 → ¬f 38 → ¬f 54 → ¬f 55 → f 62 → ¬f 63 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → ¬c 23 7 → False := fun u7 u20 u24 u27 u30 u31 u38 u54 u55 u62 u63 u87 u90 u91 u92 u107 u108 u123 u126 u887 => q422229 (fun tmp => q602279 u7 u20 u24 u27 u30 u31 u38 u54 u55 u62 u63 u87 u90 u91 u92 u107 u108 u123 u126 tmp u887)
    have q602285 : ¬f 7 → ¬f 20 → ¬f 24 → ¬f 27 → ¬f 30 → ¬f 31 → ¬f 38 → ¬f 54 → ¬f 55 → f 62 → ¬f 63 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → ¬c 24 7 → False := fun u7 u20 u24 u27 u30 u31 u38 u54 u55 u62 u63 u87 u90 u91 u92 u107 u108 u123 u126 u897 => q602280 u7 u20 u24 u27 u30 u31 u38 u54 u55 u62 u63 u87 u90 u91 u92 u107 u108 u123 u126 (fun tmp => q18539 tmp u897)
    have q602286 : ¬f 7 → ¬f 20 → ¬f 24 → ¬f 27 → ¬f 30 → ¬f 31 → ¬f 38 → ¬f 54 → ¬f 55 → f 62 → ¬f 63 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → False := fun u7 u20 u24 u27 u30 u31 u38 u54 u55 u62 u63 u87 u90 u91 u92 u107 u108 u123 u126 => q602285 u7 u20 u24 u27 u30 u31 u38 u54 u55 u62 u63 u87 u90 u91 u92 u107 u108 u123 u126 (fun tmp => q596231 tmp)
    have q602290 : ¬f 7 → ¬f 20 → ¬f 24 → ¬f 27 → ¬f 30 → ¬f 31 → f 32 → ¬f 38 → ¬f 54 → ¬f 55 → f 62 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → False := fun u7 u20 u24 u27 u30 u31 u32 u38 u54 u55 u62 u87 u90 u91 u92 u107 u108 u123 u126 => q602286 u7 u20 u24 u27 u30 u31 u38 u54 u55 u62 (fun tmp => q4051 u32 u62 tmp) u87 u90 u91 u92 u107 u108 u123 u126
    have q602291 : ¬f 7 → ¬f 20 → ¬f 24 → ¬f 27 → ¬f 31 → f 32 → ¬f 38 → ¬f 54 → ¬f 55 → f 62 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → False := fun u7 u20 u24 u27 u31 u32 u38 u54 u55 u62 u87 u90 u91 u92 u107 u108 u123 u126 => q602290 u7 u20 u24 u27 (fun tmp => q1730 tmp u32 u62) u31 u32 u38 u54 u55 u62 u87 u90 u91 u92 u107 u108 u123 u126
    have q602292 : ¬f 7 → ¬f 20 → ¬f 24 → ¬f 27 → ¬f 31 → f 32 → ¬f 38 → ¬f 54 → f 62 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 107 → f 108 → f 119 → ¬f 123 → ¬f 126 → False := fun u7 u20 u24 u27 u31 u32 u38 u54 u62 u87 u90 u91 u92 u107 u108 u119 u123 u126 => q602291 u7 u20 u24 u27 u31 u32 u38 u54 (fun tmp => q6633 tmp u119) u62 u87 u90 u91 u92 u107 u108 u123 u126
    have q602293 : ¬f 7 → ¬f 20 → ¬f 24 → ¬f 27 → ¬f 31 → f 32 → ¬f 38 → ¬f 54 → ¬f 56 → f 62 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → False := fun u7 u20 u24 u27 u31 u32 u38 u54 u56 u62 u87 u90 u91 u92 u107 u108 u123 u126 => q6701 u56 (fun tmp => q602292 u7 u20 u24 u27 u31 u32 u38 u54 u62 u87 u90 u91 u92 u107 u108 tmp u123 u126)
    have q602294 : ¬f 7 → ¬f 20 → ¬f 24 → ¬f 27 → ¬f 31 → f 32 → ¬f 38 → ¬f 56 → f 62 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 107 → f 108 → f 118 → ¬f 123 → ¬f 126 → False := fun u7 u20 u24 u27 u31 u32 u38 u56 u62 u87 u90 u91 u92 u107 u108 u118 u123 u126 => q602293 u7 u20 u24 u27 u31 u32 u38 (fun tmp => q118208 tmp u62 u118) u56 u62 u87 u90 u91 u92 u107 u108 u123 u126
    have q602295 : ¬f 7 → ¬f 20 → ¬f 24 → ¬f 27 → ¬f 31 → f 32 → ¬f 38 → ¬f 56 → f 62 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → False := fun u7 u20 u24 u27 u31 u32 u38 u56 u62 u87 u90 u91 u92 u107 u108 u123 u126 => q6700 u56 (fun tmp => q602294 u7 u20 u24 u27 u31 u32 u38 u56 u62 u87 u90 u91 u92 u107 u108 tmp u123 u126)
    have q602297 : ¬f 7 → ¬f 20 → f 23 → ¬f 27 → ¬f 31 → f 32 → ¬f 38 → ¬f 56 → f 62 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → False := fun u7 u20 u23 u27 u31 u32 u38 u56 u62 u87 u90 u91 u92 u107 u108 u123 u126 => q602295 u7 u20 (fun tmp => q1336 u23 tmp u32) u27 u31 u32 u38 u56 u62 u87 u90 u91 u92 u107 u108 u123 u126
    have q602298 : ¬f 20 → f 23 → ¬f 27 → ¬f 31 → f 32 → ¬f 38 → f 39 → ¬f 56 → f 62 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → False := fun u20 u23 u27 u31 u32 u38 u39 u56 u62 u87 u90 u91 u92 u107 u108 u123 u126 => q602297 (fun tmp => q365 tmp u23 u39) u20 u23 u27 u31 u32 u38 u56 u62 u87 u90 u91 u92 u107 u108 u123 u126
    have q602299 : ¬f 20 → ¬f 27 → ¬f 31 → f 32 → ¬f 38 → f 39 → ¬f 56 → f 62 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → False := fun u20 u27 u31 u32 u38 u39 u56 u62 u87 u90 u91 u92 u107 u108 u123 u126 => q17255 (fun tmp => q602298 u20 tmp u27 u31 u32 u38 u39 u56 u62 u87 u90 u91 u92 u107 u108 u123 u126) u87
    have q602300 : ¬f 20 → ¬f 27 → ¬f 31 → f 32 → ¬f 38 → f 39 → ¬f 56 → f 62 → f 90 → f 91 → ¬f 92 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → False := fun u20 u27 u31 u32 u38 u39 u56 u62 u90 u91 u92 u107 u108 u123 u126 => q602299 u20 u27 u31 u32 u38 u39 u56 u62 (fun tmp => q125052 u56 tmp) u90 u91 u92 u107 u108 u123 u126
    have q602301 : ¬f 20 → ¬f 27 → ¬f 31 → f 32 → ¬f 38 → f 39 → f 62 → f 90 → f 91 → ¬f 92 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → False := fun u20 u27 u31 u32 u38 u39 u62 u90 u91 u92 u107 u108 u123 u126 => q602300 u20 u27 u31 u32 u38 u39 (fun tmp => q4068 u32 tmp u62) u62 u90 u91 u92 u107 u108 u123 u126
    have q602302 : ¬f 20 → ¬f 27 → ¬f 31 → f 32 → ¬f 38 → f 62 → f 90 → f 91 → ¬f 92 → ¬f 107 → f 108 → ¬f 123 → ¬f 126 → False := fun u20 u27 u31 u32 u38 u62 u90 u91 u92 u107 u108 u123 u126 => q183670 (fun tmp => q602301 u20 u27 u31 u32 u38 tmp u62 u90 u91 u92 u107 u108 u123 u126)
    have q602303 : ¬f 20 → ¬f 27 → ¬f 31 → f 32 → ¬f 38 → f 62 → f 90 → f 91 → ¬f 92 → ¬f 107 → f 108 → ¬f 126 → False := fun u20 u27 u31 u32 u38 u62 u90 u91 u92 u107 u108 u126 => q602302 u20 u27 u31 u32 u38 u62 u90 u91 u92 u107 u108 (fun tmp => q6802 u91 tmp) u126
    have q602304 : ¬f 20 → ¬f 27 → ¬f 31 → f 32 → ¬f 38 → ¬f 60 → f 62 → f 90 → f 91 → ¬f 92 → ¬f 107 → ¬f 126 → False := fun u20 u27 u31 u32 u38 u60 u62 u90 u91 u92 u107 u126 => q147884 u60 u91 u92 (fun tmp => q602303 u20 u27 u31 u32 u38 u62 u90 u91 u92 u107 tmp u126)
    have q602306 : ¬f 20 → ¬f 27 → ¬f 31 → f 32 → ¬f 38 → ¬f 60 → f 62 → f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u20 u27 u31 u32 u38 u60 u62 u90 u91 u92 u126 => q602304 u20 u27 u31 u32 u38 u60 u62 u90 u91 u92 (fun tmp => q565942 u60 u91 u92 tmp) u126
    have q602309 : ¬f 20 → ¬f 27 → ¬f 31 → f 32 → ¬f 38 → f 62 → f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u20 u27 u31 u32 u38 u62 u90 u91 u92 u126 => q602306 u20 u27 u31 u32 u38 (fun tmp => q4065 u32 tmp u62) u62 u90 u91 u92 u126
    have q602310 : ¬f 20 → ¬f 27 → ¬f 31 → f 32 → ¬f 38 → f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u20 u27 u31 u32 u38 u90 u91 u92 u126 => q17322 (fun tmp => q602309 u20 u27 u31 u32 u38 tmp u90 u91 u92 u126) u126
    have q602312 : f 12 → ¬f 27 → f 28 → ¬f 31 → f 32 → ¬f 38 → f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u12 u27 u28 u31 u32 u38 u90 u91 u92 u126 => q602310 (fun tmp => q1593 u12 tmp u28 u32) u27 u31 u32 u38 u90 u91 u92 u126
    have q602313 : f 12 → f 28 → ¬f 31 → f 32 → ¬f 38 → f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u12 u28 u31 u32 u38 u90 u91 u92 u126 => q602312 u12 (fun tmp => q1574 u12 tmp u28 u32) u28 u31 u32 u38 u90 u91 u92 u126
    have q602314 : f 28 → ¬f 31 → f 32 → ¬f 38 → ¬f 76 → f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u28 u31 u32 u38 u76 u90 u91 u92 u126 => q17171 (fun tmp => q602313 tmp u28 u31 u32 u38 u90 u91 u92 u126) u76
    have q602315 : f 28 → ¬f 31 → f 32 → ¬f 38 → f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u28 u31 u32 u38 u90 u91 u92 u126 => q602314 u28 u31 u32 u38 (fun tmp => q558693 tmp) u90 u91 u92 u126
    have q602316 : f 28 → f 32 → ¬f 38 → f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u28 u32 u38 u90 u91 u92 u126 => q602315 u28 (fun tmp => q1814 u28 tmp u32) u32 u38 u90 u91 u92 u126
    have q602318 : f 28 → ¬f 38 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 126 → False := fun u28 u38 u90 u91 u92 u96 u126 => q17294 (fun tmp => q602316 u28 tmp u38 u90 u91 u92 u126) u96
    have q602319 : f 28 → ¬f 38 → f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u28 u38 u90 u91 u92 u126 => q602318 u28 u38 u90 u91 u92 (fun tmp => q602233 u90 u92 tmp u126) u126
    have q602338 : f 38 → ¬f 100 → False := fun u38 u100 => q2114 (fun tmp => q1953 tmp u38) u100
    have q602340 : f 28 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 126 → False := fun u28 u90 u91 u92 u100 u126 => q602319 u28 (fun tmp => q602338 tmp u100) u90 u91 u92 u126
    have q602369 : f 28 → f 90 → f 91 → ¬f 92 → f 108 → ¬f 126 → False := fun u28 u90 u91 u92 u108 u126 => q602340 u28 u90 u91 u92 (fun tmp => q6162 tmp u108) u126
    have q602370 : f 28 → ¬f 60 → f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u28 u60 u90 u91 u92 u126 => q147884 u60 u91 u92 (fun tmp => q602369 u28 u90 u91 u92 tmp u126)
    have q602375 : f 28 → f 32 → f 62 → f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u28 u32 u62 u90 u91 u92 u126 => q602370 u28 (fun tmp => q4065 u32 tmp u62) u90 u91 u92 u126
    have q602376 : f 28 → f 62 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 126 → False := fun u28 u62 u90 u91 u92 u96 u126 => q17294 (fun tmp => q602375 u28 tmp u62 u90 u91 u92 u126) u96
    have q602377 : f 28 → f 62 → f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u28 u62 u90 u91 u92 u126 => q602376 u28 u62 u90 u91 u92 (fun tmp => q602233 u90 u92 tmp u126) u126
    have q602380 : f 28 → f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u28 u90 u91 u92 u126 => q17322 (fun tmp => q602377 u28 tmp u90 u91 u92 u126) u126
    have q602398 : ¬f 79 → ¬f 93 → f 102 → ¬f 109 → f 110 → False := fun u79 u93 u102 u109 u110 => q4757 (fun tmp => q6245 tmp u102 u110) u79 u93 u109
    have q602399 : ¬f 48 → ¬f 63 → ¬f 79 → ¬f 80 → ¬f 93 → ¬f 95 → f 102 → f 110 → ¬f 123 → False := fun u48 u63 u79 u80 u93 u95 u102 u110 u123 => q602398 u79 u93 u102 (fun tmp => q596415 u48 u63 u80 u95 tmp u123) u110
    have q602400 : ¬f 38 → ¬f 48 → ¬f 63 → f 68 → ¬f 79 → ¬f 80 → ¬f 93 → ¬f 95 → f 102 → ¬f 123 → False := fun u38 u48 u63 u68 u79 u80 u93 u95 u102 u123 => q193625 u38 u68 (fun tmp => q602399 u48 u63 u79 u80 u93 u95 u102 tmp u123)
    have q602401 : ¬f 38 → ¬f 48 → ¬f 63 → f 68 → ¬f 79 → ¬f 93 → ¬f 95 → f 102 → ¬f 123 → False := fun u38 u48 u63 u68 u79 u93 u95 u102 u123 => q602400 u38 u48 u63 u68 u79 (fun tmp => q4505 u68 tmp) u93 u95 u102 u123
    have q602402 : ¬f 20 → ¬f 38 → ¬f 48 → ¬f 63 → ¬f 79 → ¬f 82 → ¬f 92 → ¬f 93 → ¬f 95 → f 102 → ¬f 123 → False := fun u20 u38 u48 u63 u79 u82 u92 u93 u95 u102 u123 => q117117 u20 (fun tmp => q602401 u38 u48 u63 tmp u79 u93 u95 u102 u123) u82 u92
    have q602403 : ¬f 20 → ¬f 38 → ¬f 48 → ¬f 63 → ¬f 79 → f 89 → f 90 → ¬f 92 → ¬f 93 → ¬f 95 → f 102 → f 122 → ¬f 123 → False := fun u20 u38 u48 u63 u79 u89 u90 u92 u93 u95 u102 u122 u123 => q602402 u20 u38 u48 u63 u79 (fun tmp => q5329 tmp u89 u90 u122) u92 u93 u95 u102 u123
    have q602404 : ¬f 20 → ¬f 38 → ¬f 48 → ¬f 63 → ¬f 79 → f 89 → f 90 → f 91 → ¬f 92 → ¬f 95 → f 102 → f 122 → ¬f 123 → False := fun u20 u38 u48 u63 u79 u89 u90 u91 u92 u95 u102 u122 u123 => q602403 u20 u38 u48 u63 u79 u89 u90 u92 (fun tmp => q5271 u89 u90 u91 tmp) u95 u102 u122 u123
    have q602405 : ¬f 20 → ¬f 27 → ¬f 38 → ¬f 48 → ¬f 63 → ¬f 75 → ¬f 79 → f 90 → f 91 → ¬f 92 → ¬f 95 → f 102 → f 122 → ¬f 123 → False := fun u20 u27 u38 u48 u63 u75 u79 u90 u91 u92 u95 u102 u122 u123 => q5402 u27 u75 (fun tmp => q602404 u20 u38 u48 u63 u79 tmp u90 u91 u92 u95 u102 u122 u123) u91 u92 u95 u123
    have q602406 : ¬f 20 → ¬f 27 → ¬f 38 → ¬f 48 → ¬f 63 → ¬f 76 → ¬f 79 → f 90 → f 91 → ¬f 92 → ¬f 95 → f 102 → ¬f 107 → f 122 → ¬f 123 → False := fun u20 u27 u38 u48 u63 u76 u79 u90 u91 u92 u95 u102 u107 u122 u123 => q602405 u20 u27 u38 u48 u63 (fun tmp => q155971 tmp u76 u79 u107) u79 u90 u91 u92 u95 u102 u122 u123
    have q602409 : ¬f 20 → ¬f 27 → ¬f 38 → ¬f 48 → ¬f 63 → ¬f 79 → f 90 → f 91 → ¬f 92 → ¬f 95 → f 102 → ¬f 107 → f 122 → ¬f 123 → False := fun u20 u27 u38 u48 u63 u79 u90 u91 u92 u95 u102 u107 u122 u123 => q602406 u20 u27 u38 u48 u63 (fun tmp => q558693 tmp) u79 u90 u91 u92 u95 u102 u107 u122 u123
    have q602413 : ¬f 20 → ¬f 27 → ¬f 38 → ¬f 48 → ¬f 63 → ¬f 79 → f 90 → f 91 → ¬f 92 → ¬f 95 → f 102 → ¬f 107 → f 122 → False := fun u20 u27 u38 u48 u63 u79 u90 u91 u92 u95 u102 u107 u122 => q602409 u20 u27 u38 u48 u63 u79 u90 u91 u92 u95 u102 u107 u122 (fun tmp => q6802 u91 tmp)
    have q602416 : ¬f 20 → ¬f 27 → ¬f 38 → ¬f 48 → ¬f 63 → ¬f 79 → f 90 → f 91 → ¬f 92 → ¬f 95 → ¬f 107 → f 122 → False := fun u20 u27 u38 u48 u63 u79 u90 u91 u92 u95 u107 u122 => q17308 u38 (fun tmp => q602413 u20 u27 u38 u48 u63 u79 u90 u91 u92 u95 tmp u107 u122)
    have q602417 : f 6 → ¬f 15 → f 22 → ¬f 29 → f 37 → ¬f 38 → ¬f 45 → ¬f 53 → False := fun u6 u15 u22 u29 u37 u38 u45 u53 => q54566 (fun tmp => q318 u6 tmp u22) u15 u29 u37 u38 u45 u53
    have q602418 : f 6 → ¬f 7 → ¬f 15 → f 22 → ¬f 29 → ¬f 38 → f 39 → ¬f 45 → ¬f 53 → ¬f 55 → ¬f 103 → False := fun u6 u7 u15 u22 u29 u38 u39 u45 u53 u55 u103 => q2314 u7 (fun tmp => q602417 u6 u15 u22 u29 tmp u38 u45 u53) u39 u55 u103
    have q602419 : f 6 → ¬f 7 → ¬f 15 → f 22 → ¬f 29 → ¬f 38 → f 39 → ¬f 53 → ¬f 55 → f 61 → f 62 → ¬f 103 → f 125 → False := fun u6 u7 u15 u22 u29 u38 u39 u53 u55 u61 u62 u103 u125 => q602418 u6 u7 u15 u22 u29 u38 u39 (fun tmp => q3839 tmp u61 u62 u125) u53 u55 u103
    have q602420 : f 6 → ¬f 7 → ¬f 15 → f 22 → ¬f 29 → ¬f 38 → f 39 → ¬f 55 → f 61 → f 62 → ¬f 103 → f 125 → False := fun u6 u7 u15 u22 u29 u38 u39 u55 u61 u62 u103 u125 => q602419 u6 u7 u15 u22 u29 u38 u39 (fun tmp => q3837 tmp u61 u62 u125) u55 u61 u62 u103 u125
    have q602421 : f 6 → ¬f 7 → ¬f 15 → f 22 → ¬f 29 → ¬f 38 → f 39 → ¬f 55 → f 62 → ¬f 93 → ¬f 103 → ¬f 109 → f 125 → ¬f 126 → False := fun u6 u7 u15 u22 u29 u38 u39 u55 u62 u93 u103 u109 u125 u126 => q6916 (fun tmp => q602420 u6 u7 u15 u22 u29 u38 u39 u55 tmp u62 u103 u125) u93 u109 u125 u126
    have q602422 : ¬f 7 → ¬f 15 → ¬f 16 → f 22 → ¬f 24 → ¬f 29 → ¬f 38 → f 39 → ¬f 55 → f 62 → ¬f 93 → ¬f 103 → ¬f 109 → f 125 → ¬f 126 → False := fun u7 u15 u16 u22 u24 u29 u38 u39 u55 u62 u93 u103 u109 u125 u126 => q449 (fun tmp => q602421 tmp u7 u15 u22 u29 u38 u39 u55 u62 u93 u103 u109 u125 u126) u7 u16 u24
    have q602424 : ¬f 7 → ¬f 15 → ¬f 16 → f 22 → ¬f 24 → ¬f 29 → ¬f 38 → f 39 → ¬f 55 → f 62 → ¬f 63 → ¬f 93 → ¬f 95 → ¬f 103 → ¬f 109 → ¬f 111 → ¬f 123 → ¬f 126 → False := fun u7 u15 u16 u22 u24 u29 u38 u39 u55 u62 u63 u93 u95 u103 u109 u111 u123 u126 => q7003 u63 u95 u111 u123 (fun tmp => q602422 u7 u15 u16 u22 u24 u29 u38 u39 u55 u62 u93 u103 u109 tmp u126)
    have q602426 : ¬f 7 → ¬f 15 → ¬f 16 → f 22 → ¬f 24 → ¬f 29 → ¬f 38 → f 39 → ¬f 55 → f 62 → ¬f 63 → f 79 → ¬f 93 → ¬f 95 → ¬f 103 → ¬f 109 → ¬f 123 → ¬f 126 → False := fun u7 u15 u16 u22 u24 u29 u38 u39 u55 u62 u63 u79 u93 u95 u103 u109 u123 u126 => q602424 u7 u15 u16 u22 u24 u29 u38 u39 u55 u62 u63 u93 u95 u103 u109 (fun tmp => q6280 u79 tmp) u123 u126
    have q602427 : ¬f 7 → ¬f 15 → ¬f 16 → f 22 → ¬f 24 → ¬f 29 → ¬f 38 → f 39 → ¬f 55 → f 62 → ¬f 63 → f 79 → ¬f 93 → ¬f 95 → ¬f 103 → ¬f 123 → ¬f 126 → False := fun u7 u15 u16 u22 u24 u29 u38 u39 u55 u62 u63 u79 u93 u95 u103 u123 u126 => q602426 u7 u15 u16 u22 u24 u29 u38 u39 u55 u62 u63 u79 u93 u95 u103 (fun tmp => q4740 u79 tmp) u123 u126
    have q602428 : ¬f 7 → ¬f 15 → ¬f 16 → f 22 → ¬f 24 → ¬f 29 → ¬f 38 → f 39 → ¬f 55 → f 62 → ¬f 63 → f 79 → ¬f 95 → ¬f 103 → ¬f 123 → ¬f 126 → False := fun u7 u15 u16 u22 u24 u29 u38 u39 u55 u62 u63 u79 u95 u103 u123 u126 => q602427 u7 u15 u16 u22 u24 u29 u38 u39 u55 u62 u63 u79 (fun tmp => q4739 u79 tmp) u95 u103 u123 u126
    have q602442 : ¬f 7 → ¬f 15 → ¬f 16 → f 22 → ¬f 24 → ¬f 29 → ¬f 38 → f 39 → ¬f 55 → ¬f 63 → f 79 → ¬f 95 → ¬f 103 → ¬f 123 → ¬f 126 → False := fun u7 u15 u16 u22 u24 u29 u38 u39 u55 u63 u79 u95 u103 u123 u126 => q17322 (fun tmp => q602428 u7 u15 u16 u22 u24 u29 u38 u39 u55 tmp u63 u79 u95 u103 u123 u126) u126
    have q602447 : ¬f 7 → ¬f 15 → ¬f 16 → f 22 → ¬f 24 → ¬f 29 → ¬f 38 → f 39 → ¬f 55 → ¬f 63 → f 79 → f 91 → ¬f 95 → ¬f 103 → ¬f 126 → False := fun u7 u15 u16 u22 u24 u29 u38 u39 u55 u63 u79 u91 u95 u103 u126 => q602442 u7 u15 u16 u22 u24 u29 u38 u39 u55 u63 u79 u95 u103 (fun tmp => q6802 u91 tmp) u126
    have q602462 : ¬f 14 → ¬f 15 → f 21 → ¬f 29 → f 37 → ¬f 38 → f 39 → f 47 → False := fun u14 u15 u21 u29 u37 u38 u39 u47 => q602125 u14 u15 u29 u37 u38 u39 u47 (fun tmp => q3272 u21 u37 tmp)
    have q602463 : f 6 → ¬f 15 → f 21 → f 22 → ¬f 29 → f 37 → ¬f 38 → f 39 → f 47 → False := fun u6 u15 u21 u22 u29 u37 u38 u39 u47 => q602462 (fun tmp => q318 u6 tmp u22) u15 u21 u29 u37 u38 u39 u47
    have q602464 : f 6 → ¬f 7 → ¬f 15 → f 21 → f 22 → ¬f 29 → ¬f 38 → f 39 → f 47 → ¬f 55 → ¬f 103 → False := fun u6 u7 u15 u21 u22 u29 u38 u39 u47 u55 u103 => q2314 u7 (fun tmp => q602463 u6 u15 u21 u22 u29 tmp u38 u39 u47) u39 u55 u103
    have q602465 : f 6 → ¬f 7 → ¬f 15 → f 21 → f 22 → f 23 → ¬f 29 → ¬f 38 → f 39 → ¬f 55 → ¬f 103 → False := fun u6 u7 u15 u21 u22 u23 u29 u38 u39 u55 u103 => q457820 u23 (fun tmp => q602464 u6 u7 u15 u21 u22 u29 u38 u39 tmp u55 u103) u55 u103
    have q602466 : f 6 → ¬f 7 → ¬f 15 → ¬f 19 → f 22 → f 23 → ¬f 24 → ¬f 29 → ¬f 38 → f 39 → ¬f 55 → ¬f 87 → ¬f 103 → False := fun u6 u7 u15 u19 u22 u23 u24 u29 u38 u39 u55 u87 u103 => q1306 u7 u19 (fun tmp => q602465 u6 u7 u15 tmp u22 u23 u29 u38 u39 u55 u103) u23 u24 u55 u87
    have q602467 : ¬f 7 → ¬f 15 → ¬f 16 → ¬f 19 → f 22 → f 23 → ¬f 24 → ¬f 29 → ¬f 38 → f 39 → ¬f 55 → ¬f 87 → ¬f 103 → False := fun u7 u15 u16 u19 u22 u23 u24 u29 u38 u39 u55 u87 u103 => q449 (fun tmp => q602466 tmp u7 u15 u19 u22 u23 u24 u29 u38 u39 u55 u87 u103) u7 u16 u24
    have q602471 : ¬f 7 → ¬f 15 → ¬f 16 → f 20 → f 22 → f 23 → ¬f 24 → ¬f 29 → ¬f 38 → f 39 → ¬f 55 → f 83 → ¬f 87 → ¬f 103 → False := fun u7 u15 u16 u20 u22 u23 u24 u29 u38 u39 u55 u83 u87 u103 => q602467 u7 u15 u16 (fun tmp => q1038 tmp u20 u23 u83) u22 u23 u24 u29 u38 u39 u55 u87 u103
    have q602472 : ¬f 7 → ¬f 15 → ¬f 16 → f 20 → f 22 → f 23 → ¬f 24 → ¬f 27 → ¬f 29 → f 31 → ¬f 38 → f 39 → ¬f 55 → ¬f 75 → ¬f 87 → f 91 → ¬f 92 → ¬f 103 → ¬f 123 → False := fun u7 u15 u16 u20 u22 u23 u24 u27 u29 u31 u38 u39 u55 u75 u87 u91 u92 u103 u123 => q183996 u27 u31 u75 (fun tmp => q602471 u7 u15 u16 u20 u22 u23 u24 u29 u38 u39 u55 tmp u87 u103) u91 u92 u123
    have q602473 : ¬f 7 → ¬f 15 → ¬f 16 → f 22 → f 23 → ¬f 24 → ¬f 27 → ¬f 29 → f 31 → ¬f 38 → f 39 → ¬f 48 → ¬f 55 → ¬f 63 → ¬f 75 → ¬f 79 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 95 → ¬f 103 → ¬f 107 → f 122 → ¬f 123 → False := fun u7 u15 u16 u22 u23 u24 u27 u29 u31 u38 u39 u48 u55 u63 u75 u79 u87 u90 u91 u92 u95 u103 u107 u122 u123 => q602416 (fun tmp => q602472 u7 u15 u16 tmp u22 u23 u24 u27 u29 u31 u38 u39 u55 u75 u87 u91 u92 u103 u123) u27 u38 u48 u63 u79 u90 u91 u92 u95 u107 u122
    have q602474 : ¬f 7 → ¬f 15 → ¬f 16 → f 22 → f 23 → ¬f 24 → ¬f 27 → ¬f 29 → f 31 → ¬f 38 → f 39 → ¬f 48 → ¬f 55 → ¬f 63 → ¬f 76 → ¬f 79 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 95 → ¬f 103 → ¬f 107 → f 122 → ¬f 123 → False := fun u7 u15 u16 u22 u23 u24 u27 u29 u31 u38 u39 u48 u55 u63 u76 u79 u87 u90 u91 u92 u95 u103 u107 u122 u123 => q602473 u7 u15 u16 u22 u23 u24 u27 u29 u31 u38 u39 u48 u55 u63 (fun tmp => q155971 tmp u76 u79 u107) u79 u87 u90 u91 u92 u95 u103 u107 u122 u123
    have q602475 : ¬f 7 → ¬f 15 → ¬f 16 → f 22 → f 23 → ¬f 24 → ¬f 27 → ¬f 29 → f 31 → ¬f 38 → f 39 → ¬f 48 → ¬f 55 → ¬f 63 → ¬f 76 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 95 → ¬f 103 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u7 u15 u16 u22 u23 u24 u27 u29 u31 u38 u39 u48 u55 u63 u76 u87 u90 u91 u92 u95 u103 u107 u122 u123 u126 => q602474 u7 u15 u16 u22 u23 u24 u27 u29 u31 u38 u39 u48 u55 u63 u76 (fun tmp => q602447 u7 u15 u16 u22 u24 u29 u38 u39 u55 u63 tmp u91 u95 u103 u126) u87 u90 u91 u92 u95 u103 u107 u122 u123
    have q602476 : ¬f 7 → ¬f 16 → f 22 → f 23 → ¬f 24 → ¬f 27 → ¬f 29 → f 31 → f 32 → ¬f 38 → f 39 → ¬f 48 → ¬f 55 → ¬f 63 → ¬f 76 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 95 → ¬f 103 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u7 u16 u22 u23 u24 u27 u29 u31 u32 u38 u39 u48 u55 u63 u76 u87 u90 u91 u92 u95 u103 u107 u122 u123 u126 => q602475 u7 (fun tmp => q1756 tmp u23 u31 u32) u16 u22 u23 u24 u27 u29 u31 u38 u39 u48 u55 u63 u76 u87 u90 u91 u92 u95 u103 u107 u122 u123 u126
    have q602477 : ¬f 7 → ¬f 16 → f 22 → f 23 → ¬f 24 → ¬f 27 → f 31 → f 32 → ¬f 38 → f 39 → ¬f 48 → ¬f 55 → ¬f 63 → ¬f 76 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 95 → ¬f 103 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u7 u16 u22 u23 u24 u27 u31 u32 u38 u39 u48 u55 u63 u76 u87 u90 u91 u92 u95 u103 u107 u122 u123 u126 => q602476 u7 u16 u22 u23 u24 u27 (fun tmp => q1748 u23 tmp u31 u32) u31 u32 u38 u39 u48 u55 u63 u76 u87 u90 u91 u92 u95 u103 u107 u122 u123 u126
    have q602478 : ¬f 7 → ¬f 16 → f 22 → f 23 → ¬f 24 → ¬f 27 → f 31 → f 32 → ¬f 38 → f 39 → ¬f 48 → ¬f 55 → ¬f 63 → ¬f 76 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 103 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u7 u16 u22 u23 u24 u27 u31 u32 u38 u39 u48 u55 u63 u76 u87 u90 u91 u92 u103 u107 u122 u123 u126 => q602477 u7 u16 u22 u23 u24 u27 u31 u32 u38 u39 u48 u55 u63 u76 u87 u90 u91 u92 (fun tmp => q1758 u23 u31 u32 tmp) u103 u107 u122 u123 u126
    have q602479 : ¬f 7 → f 12 → ¬f 16 → f 22 → f 23 → ¬f 24 → f 31 → f 32 → ¬f 38 → f 39 → ¬f 48 → ¬f 55 → f 62 → ¬f 63 → ¬f 76 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 103 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u7 u12 u16 u22 u23 u24 u31 u32 u38 u39 u48 u55 u62 u63 u76 u87 u90 u91 u92 u96 u103 u107 u122 u123 u126 => q602478 u7 u16 u22 u23 u24 (fun tmp => q354298 u12 u16 u23 u24 tmp u32 u62 u96) u31 u32 u38 u39 u48 u55 u63 u76 u87 u90 u91 u92 u103 u107 u122 u123 u126
    have q602480 : ¬f 7 → f 12 → ¬f 16 → f 22 → f 23 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → ¬f 38 → f 39 → ¬f 48 → ¬f 55 → f 62 → ¬f 63 → ¬f 76 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 103 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u7 u12 u16 u22 u23 u24 u28 u30 u32 u38 u39 u48 u55 u62 u63 u76 u87 u90 u91 u92 u96 u103 u107 u122 u123 u126 => q1847 u16 u24 u28 u30 (fun tmp => q602479 u7 u12 u16 u22 u23 u24 tmp u32 u38 u39 u48 u55 u62 u63 u76 u87 u90 u91 u92 u96 u103 u107 u122 u123 u126) u32 u96
    have q602482 : ¬f 7 → f 12 → ¬f 16 → f 23 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → ¬f 38 → f 39 → ¬f 48 → ¬f 55 → f 62 → ¬f 63 → ¬f 76 → ¬f 86 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 103 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u7 u12 u16 u23 u24 u28 u30 u32 u38 u39 u48 u55 u62 u63 u76 u86 u87 u90 u91 u92 u96 u103 u107 u122 u123 u126 => q17240 (fun tmp => q602480 u7 u12 u16 tmp u23 u24 u28 u30 u32 u38 u39 u48 u55 u62 u63 u76 u87 u90 u91 u92 u96 u103 u107 u122 u123 u126) u86
    have q602483 : ¬f 7 → f 12 → ¬f 16 → f 23 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → ¬f 38 → f 39 → ¬f 48 → ¬f 55 → f 62 → ¬f 63 → ¬f 76 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 103 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u7 u12 u16 u23 u24 u28 u30 u32 u38 u39 u48 u55 u62 u63 u76 u87 u90 u91 u92 u96 u103 u107 u122 u123 u126 => q602482 u7 u12 u16 u23 u24 u28 u30 u32 u38 u39 u48 u55 u62 u63 u76 (fun tmp => q523150 u38 tmp) u87 u90 u91 u92 u96 u103 u107 u122 u123 u126
    have q602495 : ¬f 7 → f 12 → f 23 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → ¬f 38 → f 39 → ¬f 48 → ¬f 55 → f 62 → ¬f 63 → ¬f 76 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 103 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u7 u12 u23 u24 u28 u30 u32 u38 u39 u48 u55 u62 u63 u76 u87 u90 u91 u92 u96 u103 u107 u122 u123 u126 => q602483 u7 u12 (fun tmp => q878 u12 tmp u32) u23 u24 u28 u30 u32 u38 u39 u48 u55 u62 u63 u76 u87 u90 u91 u92 u96 u103 u107 u122 u123 u126
    have q602496 : ¬f 7 → f 23 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → ¬f 38 → f 39 → ¬f 48 → ¬f 55 → f 62 → ¬f 63 → ¬f 76 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 103 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u7 u23 u24 u28 u30 u32 u38 u39 u48 u55 u62 u63 u76 u87 u90 u91 u92 u96 u103 u107 u122 u123 u126 => q17171 (fun tmp => q602495 u7 tmp u23 u24 u28 u30 u32 u38 u39 u48 u55 u62 u63 u76 u87 u90 u91 u92 u96 u103 u107 u122 u123 u126) u76
    have q602497 : ¬f 7 → f 23 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → ¬f 38 → f 39 → ¬f 48 → ¬f 55 → f 62 → ¬f 63 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 103 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u7 u23 u24 u28 u30 u32 u38 u39 u48 u55 u62 u63 u87 u90 u91 u92 u96 u103 u107 u122 u123 u126 => q602496 u7 u23 u24 u28 u30 u32 u38 u39 u48 u55 u62 u63 (fun tmp => q558693 tmp) u87 u90 u91 u92 u96 u103 u107 u122 u123 u126
    have q602498 : ¬f 7 → f 23 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → ¬f 38 → f 39 → ¬f 48 → ¬f 55 → f 62 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 103 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u7 u23 u24 u28 u30 u32 u38 u39 u48 u55 u62 u87 u90 u91 u92 u96 u103 u107 u122 u123 u126 => q602497 u7 u23 u24 u28 u30 u32 u38 u39 u48 u55 u62 (fun tmp => q4051 u32 u62 tmp) u87 u90 u91 u92 u96 u103 u107 u122 u123 u126
    have q602499 : ¬f 7 → f 23 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → ¬f 38 → f 39 → ¬f 55 → f 62 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 103 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u7 u23 u24 u28 u30 u32 u38 u39 u55 u62 u87 u90 u91 u92 u96 u103 u107 u122 u123 u126 => q602498 u7 u23 u24 u28 u30 u32 u38 u39 (fun tmp => q4070 u32 tmp u62) u55 u62 u87 u90 u91 u92 u96 u103 u107 u122 u123 u126
    have q602500 : ¬f 7 → f 23 → ¬f 24 → ¬f 28 → f 32 → ¬f 38 → f 39 → ¬f 55 → f 62 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 103 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u7 u23 u24 u28 u32 u38 u39 u55 u62 u87 u90 u91 u92 u96 u103 u107 u122 u123 u126 => q602499 u7 u23 u24 u28 (fun tmp => q1730 tmp u32 u62) u32 u38 u39 u55 u62 u87 u90 u91 u92 u96 u103 u107 u122 u123 u126
    have q602501 : ¬f 7 → f 23 → ¬f 24 → ¬f 28 → f 32 → ¬f 38 → f 39 → ¬f 55 → f 62 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 107 → f 119 → f 122 → ¬f 123 → ¬f 126 → False := fun u7 u23 u24 u28 u32 u38 u39 u55 u62 u87 u90 u91 u92 u96 u107 u119 u122 u123 u126 => q602500 u7 u23 u24 u28 u32 u38 u39 u55 u62 u87 u90 u91 u92 u96 (fun tmp => q6631 tmp u119) u107 u122 u123 u126
    have q602502 : ¬f 7 → f 23 → ¬f 24 → ¬f 28 → f 32 → ¬f 38 → f 39 → f 62 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 107 → f 119 → f 122 → ¬f 123 → ¬f 126 → False := fun u7 u23 u24 u28 u32 u38 u39 u62 u87 u90 u91 u92 u96 u107 u119 u122 u123 u126 => q602501 u7 u23 u24 u28 u32 u38 u39 (fun tmp => q6633 tmp u119) u62 u87 u90 u91 u92 u96 u107 u119 u122 u123 u126
    have q602503 : ¬f 7 → f 23 → ¬f 24 → ¬f 28 → f 32 → ¬f 38 → f 39 → ¬f 56 → f 62 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u7 u23 u24 u28 u32 u38 u39 u56 u62 u87 u90 u91 u92 u96 u107 u122 u123 u126 => q6701 u56 (fun tmp => q602502 u7 u23 u24 u28 u32 u38 u39 u62 u87 u90 u91 u92 u96 u107 tmp u122 u123 u126)
    have q602504 : ¬f 7 → f 23 → ¬f 28 → f 32 → ¬f 38 → f 39 → ¬f 56 → f 62 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u7 u23 u28 u32 u38 u39 u56 u62 u87 u90 u91 u92 u96 u107 u122 u123 u126 => q602503 u7 u23 (fun tmp => q1336 u23 tmp u32) u28 u32 u38 u39 u56 u62 u87 u90 u91 u92 u96 u107 u122 u123 u126
    have q602505 : f 23 → ¬f 28 → f 32 → ¬f 38 → f 39 → ¬f 56 → f 62 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u23 u28 u32 u38 u39 u56 u62 u87 u90 u91 u92 u96 u107 u122 u123 u126 => q602504 (fun tmp => q365 tmp u23 u39) u23 u28 u32 u38 u39 u56 u62 u87 u90 u91 u92 u96 u107 u122 u123 u126
    have q602506 : ¬f 28 → f 32 → ¬f 38 → f 39 → ¬f 56 → f 62 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u28 u32 u38 u39 u56 u62 u87 u90 u91 u92 u96 u107 u122 u123 u126 => q17255 (fun tmp => q602505 tmp u28 u32 u38 u39 u56 u62 u87 u90 u91 u92 u96 u107 u122 u123 u126) u87
    have q602507 : ¬f 28 → f 32 → ¬f 38 → f 39 → ¬f 56 → f 62 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u28 u32 u38 u39 u56 u62 u90 u91 u92 u96 u107 u122 u123 u126 => q602506 u28 u32 u38 u39 u56 u62 (fun tmp => q125052 u56 tmp) u90 u91 u92 u96 u107 u122 u123 u126
    have q602508 : ¬f 28 → f 32 → ¬f 38 → f 39 → f 62 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u28 u32 u38 u39 u62 u90 u91 u92 u96 u107 u122 u123 u126 => q602507 u28 u32 u38 u39 (fun tmp => q4068 u32 tmp u62) u62 u90 u91 u92 u96 u107 u122 u123 u126
    have q602509 : ¬f 28 → f 32 → ¬f 38 → f 62 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 107 → f 122 → ¬f 123 → ¬f 126 → False := fun u28 u32 u38 u62 u90 u91 u92 u96 u107 u122 u123 u126 => q183670 (fun tmp => q602508 u28 u32 u38 tmp u62 u90 u91 u92 u96 u107 u122 u123 u126)
    have q602510 : ¬f 28 → f 32 → ¬f 38 → f 62 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 107 → f 122 → ¬f 126 → False := fun u28 u32 u38 u62 u90 u91 u92 u96 u107 u122 u126 => q602509 u28 u32 u38 u62 u90 u91 u92 u96 u107 u122 (fun tmp => q6802 u91 tmp) u126
    have q602511 : ¬f 28 → f 32 → ¬f 38 → ¬f 60 → f 62 → f 90 → f 91 → ¬f 92 → ¬f 96 → f 122 → ¬f 126 → False := fun u28 u32 u38 u60 u62 u90 u91 u92 u96 u122 u126 => q602510 u28 u32 u38 u62 u90 u91 u92 u96 (fun tmp => q565942 u60 u91 u92 tmp) u122 u126
    have q602514 : ¬f 28 → f 32 → ¬f 38 → ¬f 60 → f 62 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 126 → False := fun u28 u32 u38 u60 u62 u90 u91 u92 u96 u126 => q158124 u60 u91 u92 (fun tmp => q602511 u28 u32 u38 u60 u62 u90 u91 u92 u96 tmp u126)
    have q602516 : ¬f 28 → f 32 → ¬f 38 → f 62 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 126 → False := fun u28 u32 u38 u62 u90 u91 u92 u96 u126 => q602514 u28 u32 u38 (fun tmp => q4065 u32 tmp u62) u62 u90 u91 u92 u96 u126
    have q602517 : ¬f 28 → ¬f 38 → f 62 → f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 126 → False := fun u28 u38 u62 u90 u91 u92 u96 u126 => q17294 (fun tmp => q602516 u28 tmp u38 u62 u90 u91 u92 u96 u126) u96
    have q602518 : ¬f 28 → ¬f 38 → f 62 → f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u28 u38 u62 u90 u91 u92 u126 => q602517 u28 u38 u62 u90 u91 u92 (fun tmp => q602233 u90 u92 tmp u126) u126
    have q602519 : ¬f 28 → ¬f 38 → f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u28 u38 u90 u91 u92 u126 => q17322 (fun tmp => q602518 u28 u38 tmp u90 u91 u92 u126) u126
    have q602522 : ¬f 38 → f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u38 u90 u91 u92 u126 => q602519 (fun tmp => q602380 tmp u90 u91 u92 u126) u38 u90 u91 u92 u126
    have q602528 : f 38 → ¬f 100 → False := fun u38 u100 => q2114 (fun tmp => q1953 tmp u38) u100
    have q602529 : f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 126 → False := fun u90 u91 u92 u100 u126 => q602522 (fun tmp => q602528 tmp u100) u90 u91 u92 u126
    have q602531 : f 90 → f 91 → ¬f 92 → f 108 → ¬f 126 → False := fun u90 u91 u92 u108 u126 => q602529 u90 u91 u92 (fun tmp => q6162 tmp u108) u126
    have q602532 : ¬f 60 → f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u60 u90 u91 u92 u126 => q147884 u60 u91 u92 (fun tmp => q602531 u90 u91 u92 tmp u126)
    have q602548 : f 32 → f 62 → f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u32 u62 u90 u91 u92 u126 => q602532 (fun tmp => q4065 u32 tmp u62) u90 u91 u92 u126
    have q602554 : f 32 → f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u32 u90 u91 u92 u126 => q17322 (fun tmp => q602548 u32 tmp u90 u91 u92 u126) u126
    have q602558 : f 90 → f 91 → ¬f 92 → ¬f 96 → ¬f 126 → False := fun u90 u91 u92 u96 u126 => q17294 (fun tmp => q602554 tmp u90 u91 u92 u126) u96
    have q602559 : f 90 → f 91 → ¬f 92 → ¬f 126 → False := fun u90 u91 u92 u126 => q602558 u90 u91 u92 (fun tmp => q602233 u90 u92 tmp u126) u126
    have q602562 : f 12 → ¬f 16 → f 23 → ¬f 24 → f 32 → f 62 → ¬f 91 → ¬f 96 → False := fun u12 u16 u23 u24 u32 u62 u91 u96 => q17282 (fun tmp => q354298 u12 u16 u23 u24 tmp u32 u62 u96) u91
    have q602563 : f 12 → ¬f 16 → f 23 → ¬f 24 → f 32 → f 62 → f 90 → ¬f 92 → ¬f 96 → ¬f 126 → False := fun u12 u16 u23 u24 u32 u62 u90 u92 u96 u126 => q602562 u12 u16 u23 u24 u32 u62 (fun tmp => q602559 u90 tmp u92 u126) u96
    have q602564 : f 12 → ¬f 16 → f 23 → f 32 → f 62 → f 90 → ¬f 92 → ¬f 96 → ¬f 126 → False := fun u12 u16 u23 u32 u62 u90 u92 u96 u126 => q602563 u12 u16 u23 (fun tmp => q1336 u23 tmp u32) u32 u62 u90 u92 u96 u126
    have q602565 : f 12 → ¬f 16 → f 32 → f 62 → ¬f 87 → f 90 → ¬f 92 → ¬f 96 → ¬f 126 → False := fun u12 u16 u32 u62 u87 u90 u92 u96 u126 => q17255 (fun tmp => q602564 u12 u16 tmp u32 u62 u90 u92 u96 u126) u87
    have q602566 : f 12 → ¬f 16 → f 32 → ¬f 56 → f 62 → f 90 → ¬f 92 → ¬f 96 → ¬f 126 → False := fun u12 u16 u32 u56 u62 u90 u92 u96 u126 => q602565 u12 u16 u32 u62 (fun tmp => q125052 u56 tmp) u90 u92 u96 u126
    have q602567 : f 12 → ¬f 16 → f 32 → f 62 → f 90 → ¬f 92 → ¬f 96 → ¬f 126 → False := fun u12 u16 u32 u62 u90 u92 u96 u126 => q602566 u12 u16 u32 (fun tmp => q4068 u32 tmp u62) u62 u90 u92 u96 u126
    have q602568 : f 12 → f 32 → f 62 → f 90 → ¬f 92 → ¬f 96 → ¬f 126 → False := fun u12 u32 u62 u90 u92 u96 u126 => q602567 u12 (fun tmp => q878 u12 tmp u32) u32 u62 u90 u92 u96 u126
    have q602569 : f 12 → f 62 → f 90 → ¬f 92 → ¬f 96 → ¬f 126 → False := fun u12 u62 u90 u92 u96 u126 => q17294 (fun tmp => q602568 u12 tmp u62 u90 u92 u96 u126) u96
    have q602570 : f 12 → f 62 → f 90 → ¬f 92 → ¬f 126 → False := fun u12 u62 u90 u92 u126 => q602569 u12 u62 u90 u92 (fun tmp => q602233 u90 u92 tmp u126) u126
    have q602579 : f 62 → ¬f 76 → f 90 → ¬f 92 → ¬f 126 → False := fun u62 u76 u90 u92 u126 => q17171 (fun tmp => q602570 tmp u62 u90 u92 u126) u76
    have q602580 : f 62 → f 90 → ¬f 92 → ¬f 126 → False := fun u62 u90 u92 u126 => q602579 u62 (fun tmp => q558693 tmp) u90 u92 u126
    have q602581 : f 90 → ¬f 92 → ¬f 126 → False := fun u90 u92 u126 => q17322 (fun tmp => q602580 tmp u90 u92 u126) u126
    have q602582 : ¬f 20 → ¬f 83 → ¬f 92 → f 100 → False := fun u20 u83 u92 u100 => q17224 u20 (fun tmp => q172047 u20 u83 tmp u92 u100)
    have q602583 : ¬f 20 → ¬f 34 → ¬f 83 → ¬f 92 → False := fun u20 u34 u83 u92 => q2114 u34 (fun tmp => q602582 u20 u83 u92 tmp)
    have q602584 : f 27 → ¬f 31 → ¬f 34 → ¬f 55 → ¬f 83 → ¬f 87 → ¬f 92 → False := fun u27 u31 u34 u55 u83 u87 u92 => q602583 (fun tmp => q540234 tmp u27 u31 u55 u87) u34 u83 u92
    have q602587 : f 23 → f 27 → ¬f 31 → ¬f 34 → f 39 → ¬f 83 → ¬f 87 → ¬f 92 → False := fun u23 u27 u31 u34 u39 u83 u87 u92 => q602584 u27 u31 u34 (fun tmp => q316800 u23 u39 tmp) u83 u87 u92
    have q602589 : f 23 → f 27 → ¬f 31 → f 38 → f 39 → ¬f 83 → ¬f 87 → ¬f 92 → False := fun u23 u27 u31 u38 u39 u83 u87 u92 => q602587 u23 u27 u31 (fun tmp => q1953 tmp u38) u39 u83 u87 u92
    have q602590 : f 27 → ¬f 31 → f 38 → f 39 → ¬f 83 → ¬f 87 → ¬f 92 → False := fun u27 u31 u38 u39 u83 u87 u92 => q17255 (fun tmp => q602589 tmp u27 u31 u38 u39 u83 u87 u92) u87
    have q602591 : ¬f 31 → f 38 → f 39 → ¬f 83 → ¬f 87 → ¬f 91 → ¬f 92 → False := fun u31 u38 u39 u83 u87 u91 u92 => q17282 (fun tmp => q602590 tmp u31 u38 u39 u83 u87 u92) u91
    have q602592 : ¬f 30 → ¬f 31 → f 39 → ¬f 83 → ¬f 87 → ¬f 90 → ¬f 91 → ¬f 92 → ¬f 93 → f 94 → ¬f 126 → False := fun u30 u31 u39 u83 u87 u90 u91 u92 u93 u94 u126 => q571576 u30 (fun tmp => q602591 u31 tmp u39 u83 u87 u91 u92) u90 u93 u94 u126
    have q602593 : ¬f 30 → ¬f 31 → f 39 → ¬f 87 → ¬f 90 → ¬f 91 → ¬f 92 → ¬f 93 → f 94 → f 95 → f 96 → ¬f 126 → False := fun u30 u31 u39 u87 u90 u91 u92 u93 u94 u95 u96 u126 => q602592 u30 u31 u39 (fun tmp => q189638 tmp u95 u96) u87 u90 u91 u92 u93 u94 u126
    have q602594 : ¬f 30 → f 39 → ¬f 87 → ¬f 90 → ¬f 91 → ¬f 92 → ¬f 93 → f 94 → f 95 → f 96 → ¬f 126 → False := fun u30 u39 u87 u90 u91 u92 u93 u94 u95 u96 u126 => q602593 u30 (fun tmp => q5554 tmp u95 u96) u39 u87 u90 u91 u92 u93 u94 u95 u96 u126
    have q602595 : ¬f 30 → ¬f 32 → f 39 → ¬f 80 → ¬f 90 → ¬f 91 → ¬f 92 → ¬f 93 → f 94 → f 95 → f 96 → ¬f 126 → False := fun u30 u32 u39 u80 u90 u91 u92 u93 u94 u95 u96 u126 => q602594 u30 u39 (fun tmp => q515257 u32 u80 tmp u92 u96) u90 u91 u92 u93 u94 u95 u96 u126
    have q602596 : ¬f 30 → ¬f 32 → f 39 → ¬f 80 → ¬f 90 → ¬f 92 → ¬f 93 → f 94 → f 95 → f 96 → ¬f 126 → False := fun u30 u32 u39 u80 u90 u92 u93 u94 u95 u96 u126 => q602595 u30 u32 u39 u80 u90 (fun tmp => q67351 u32 u80 tmp u92 u96) u92 u93 u94 u95 u96 u126
    have q602597 : ¬f 30 → ¬f 32 → f 39 → ¬f 80 → ¬f 90 → ¬f 92 → f 94 → f 95 → f 96 → ¬f 126 → False := fun u30 u32 u39 u80 u90 u92 u94 u95 u96 u126 => q602596 u30 u32 u39 u80 u90 u92 (fun tmp => q98652 u32 u80 u92 tmp u96) u94 u95 u96 u126
    have q602598 : ¬f 30 → ¬f 32 → f 39 → ¬f 80 → ¬f 90 → ¬f 92 → f 94 → f 96 → ¬f 126 → False := fun u30 u32 u39 u80 u90 u92 u94 u96 u126 => q5619 u32 u80 u92 (fun tmp => q602597 u30 u32 u39 u80 u90 u92 u94 tmp u96 u126) u96
    have q602599 : f 26 → ¬f 32 → f 39 → f 62 → ¬f 80 → ¬f 90 → ¬f 92 → f 94 → f 96 → ¬f 126 → False := fun u26 u32 u39 u62 u80 u90 u92 u94 u96 u126 => q602598 (fun tmp => q133197 u26 tmp u62 u80 u92 u96) u32 u39 u80 u90 u92 u94 u96 u126
    have q602600 : f 26 → ¬f 32 → f 39 → f 62 → ¬f 90 → ¬f 92 → f 94 → f 96 → ¬f 126 → False := fun u26 u32 u39 u62 u90 u92 u94 u96 u126 => q602599 u26 u32 u39 u62 (fun tmp => q4885 tmp u96) u90 u92 u94 u96 u126
    have q602601 : f 26 → ¬f 32 → f 39 → f 62 → ¬f 90 → ¬f 92 → f 96 → ¬f 126 → False := fun u26 u32 u39 u62 u90 u92 u96 u126 => q344306 u32 u92 (fun tmp => q602600 u26 u32 u39 u62 u90 u92 tmp u96 u126) u96
    have q602602 : f 26 → ¬f 32 → f 39 → f 62 → ¬f 90 → ¬f 92 → ¬f 126 → False := fun u26 u32 u39 u62 u90 u92 u126 => q17294 u32 (fun tmp => q602601 u26 u32 u39 u62 u90 u92 tmp u126)
    have q602611 : f 26 → ¬f 32 → f 39 → ¬f 90 → ¬f 92 → ¬f 126 → False := fun u26 u32 u39 u90 u92 u126 => q17322 (fun tmp => q602602 u26 u32 u39 tmp u90 u92 u126) u126
    have q602617 : f 26 → ¬f 32 → ¬f 90 → ¬f 92 → ¬f 126 → False := fun u26 u32 u90 u92 u126 => q183670 (fun tmp => q602611 u26 u32 tmp u90 u92 u126)
    have q602620 : ¬f 32 → ¬f 90 → ¬f 92 → ¬f 126 → False := fun u32 u90 u92 u126 => q17269 (fun tmp => q602617 tmp u32 u90 u92 u126) u90
    have q602621 : ¬f 32 → ¬f 92 → ¬f 126 → False := fun u32 u92 u126 => q602620 u32 (fun tmp => q602581 tmp u92 u126) u92 u126
    have q602622 : f 18 → ¬f 20 → ¬f 51 → f 52 → ¬f 53 → ¬f 56 → ¬f 57 → ¬f 60 → False := fun u18 u20 u51 u52 u53 u56 u57 u60 => q564813 u20 (fun tmp => q3032 u18 tmp u52) u51 u52 u53 u56 u57 u60
    have q602623 : f 18 → f 19 → ¬f 51 → f 52 → ¬f 53 → ¬f 56 → ¬f 57 → ¬f 60 → False := fun u18 u19 u51 u52 u53 u56 u57 u60 => q602622 u18 (fun tmp => q1094 u18 u19 tmp u52) u51 u52 u53 u56 u57 u60
    have q602624 : f 18 → f 19 → f 52 → ¬f 53 → ¬f 56 → ¬f 57 → ¬f 60 → False := fun u18 u19 u52 u53 u56 u57 u60 => q602623 u18 u19 (fun tmp => q3104 u19 tmp u52) u52 u53 u56 u57 u60
    have q602625 : f 18 → f 19 → ¬f 53 → ¬f 56 → ¬f 57 → ¬f 60 → f 108 → False := fun u18 u19 u53 u56 u57 u60 u108 => q578768 (fun tmp => q602624 u18 u19 tmp u53 u56 u57 u60) u108
    have q602626 : ¬f 7 → f 18 → f 23 → ¬f 24 → ¬f 31 → ¬f 53 → ¬f 55 → ¬f 56 → ¬f 57 → ¬f 60 → ¬f 87 → f 108 → False := fun u7 u18 u23 u24 u31 u53 u55 u56 u57 u60 u87 u108 => q1304 u7 (fun tmp => q602625 u18 tmp u53 u56 u57 u60 u108) u23 u24 u31 u55 u87
    have q602627 : ¬f 7 → f 18 → f 23 → ¬f 24 → ¬f 31 → ¬f 48 → ¬f 53 → ¬f 55 → ¬f 56 → ¬f 57 → ¬f 60 → ¬f 87 → f 96 → ¬f 111 → False := fun u7 u18 u23 u24 u31 u48 u53 u55 u56 u57 u60 u87 u96 u111 => q113294 u48 u96 (fun tmp => q602626 u7 u18 u23 u24 u31 u53 u55 u56 u57 u60 u87 tmp) u111
    have q602628 : ¬f 7 → f 18 → f 23 → ¬f 24 → f 32 → ¬f 48 → ¬f 53 → ¬f 55 → ¬f 56 → ¬f 57 → ¬f 60 → ¬f 87 → f 96 → ¬f 111 → False := fun u7 u18 u23 u24 u32 u48 u53 u55 u56 u57 u60 u87 u96 u111 => q602627 u7 u18 u23 u24 (fun tmp => q1821 tmp u32 u96) u48 u53 u55 u56 u57 u60 u87 u96 u111
    have q602632 : ¬f 7 → f 18 → f 23 → f 32 → ¬f 48 → ¬f 53 → ¬f 55 → ¬f 56 → ¬f 57 → ¬f 60 → ¬f 87 → f 96 → ¬f 111 → False := fun u7 u18 u23 u32 u48 u53 u55 u56 u57 u60 u87 u96 u111 => q602628 u7 u18 u23 (fun tmp => q1336 u23 tmp u32) u32 u48 u53 u55 u56 u57 u60 u87 u96 u111
    have q602633 : ¬f 7 → f 18 → f 32 → ¬f 48 → ¬f 53 → ¬f 55 → ¬f 56 → ¬f 57 → ¬f 60 → ¬f 87 → f 96 → ¬f 111 → False := fun u7 u18 u32 u48 u53 u55 u56 u57 u60 u87 u96 u111 => q17255 (fun tmp => q602632 u7 u18 tmp u32 u48 u53 u55 u56 u57 u60 u87 u96 u111) u87
    have q602634 : ¬f 27 → ¬f 58 → ¬f 60 → ¬f 90 → ¬f 92 → ¬f 126 → False := fun u27 u58 u60 u90 u92 u126 => q17282 u27 (fun tmp => q597972 u58 u60 u90 tmp u92 u126)
    have q602635 : f 12 → ¬f 16 → f 23 → ¬f 24 → f 32 → ¬f 58 → ¬f 60 → f 62 → ¬f 90 → ¬f 92 → ¬f 96 → ¬f 126 → False := fun u12 u16 u23 u24 u32 u58 u60 u62 u90 u92 u96 u126 => q602634 (fun tmp => q354298 u12 u16 u23 u24 tmp u32 u62 u96) u58 u60 u90 u92 u126
    have q602636 : ¬f 7 → f 12 → ¬f 16 → f 18 → f 23 → ¬f 24 → f 32 → ¬f 48 → ¬f 53 → ¬f 55 → ¬f 56 → ¬f 57 → ¬f 58 → ¬f 60 → f 62 → ¬f 87 → ¬f 90 → ¬f 92 → ¬f 111 → ¬f 126 → False := fun u7 u12 u16 u18 u23 u24 u32 u48 u53 u55 u56 u57 u58 u60 u62 u87 u90 u92 u111 u126 => q602635 u12 u16 u23 u24 u32 u58 u60 u62 u90 u92 (fun tmp => q602633 u7 u18 u32 u48 u53 u55 u56 u57 u60 u87 tmp u111) u126
    have q602637 : ¬f 7 → f 12 → ¬f 16 → f 18 → f 23 → ¬f 24 → f 32 → f 37 → ¬f 48 → ¬f 55 → ¬f 56 → ¬f 57 → ¬f 58 → ¬f 60 → f 61 → f 62 → ¬f 87 → ¬f 90 → ¬f 92 → ¬f 111 → ¬f 126 → False := fun u7 u12 u16 u18 u23 u24 u32 u37 u48 u55 u56 u57 u58 u60 u61 u62 u87 u90 u92 u111 u126 => q602636 u7 u12 u16 u18 u23 u24 u32 u48 (fun tmp => q3269 u37 tmp u61) u55 u56 u57 u58 u60 u62 u87 u90 u92 u111 u126
    have q602638 : ¬f 7 → f 12 → ¬f 16 → f 18 → f 23 → ¬f 24 → f 25 → f 32 → f 37 → ¬f 48 → ¬f 55 → ¬f 56 → ¬f 58 → ¬f 60 → f 61 → f 62 → ¬f 87 → ¬f 90 → ¬f 92 → ¬f 111 → ¬f 126 → False := fun u7 u12 u16 u18 u23 u24 u25 u32 u37 u48 u55 u56 u58 u60 u61 u62 u87 u90 u92 u111 u126 => q602637 u7 u12 u16 u18 u23 u24 u32 u37 u48 u55 u56 (fun tmp => q3557 u25 tmp u61) u58 u60 u61 u62 u87 u90 u92 u111 u126
    have q602639 : ¬f 7 → f 12 → ¬f 16 → f 18 → f 23 → ¬f 24 → f 25 → ¬f 30 → f 32 → f 37 → ¬f 46 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 87 → ¬f 90 → ¬f 92 → ¬f 111 → ¬f 126 → False := fun u7 u12 u16 u18 u23 u24 u25 u30 u32 u37 u46 u48 u54 u55 u56 u58 u60 u62 u87 u90 u92 u111 u126 => q3937 u30 u46 u54 u58 (fun tmp => q602638 u7 u12 u16 u18 u23 u24 u25 u32 u37 u48 u55 u56 u58 u60 tmp u62 u87 u90 u92 u111 u126) u62 u126
    have q602640 : ¬f 7 → f 12 → ¬f 16 → f 18 → f 23 → ¬f 24 → f 25 → ¬f 30 → f 32 → f 37 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 70 → ¬f 87 → ¬f 90 → ¬f 92 → ¬f 111 → ¬f 126 → False := fun u7 u12 u16 u18 u23 u24 u25 u30 u32 u37 u48 u54 u55 u56 u58 u60 u62 u70 u87 u90 u92 u111 u126 => q602639 u7 u12 u16 u18 u23 u24 u25 u30 u32 u37 (fun tmp => q585402 tmp u62 u70) u48 u54 u55 u56 u58 u60 u62 u87 u90 u92 u111 u126
    have q602641 : f 6 → ¬f 7 → f 12 → ¬f 16 → f 18 → f 23 → ¬f 24 → f 25 → ¬f 30 → f 32 → f 37 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 87 → ¬f 90 → ¬f 92 → ¬f 111 → ¬f 126 → False := fun u6 u7 u12 u16 u18 u23 u24 u25 u30 u32 u37 u48 u54 u55 u56 u58 u60 u62 u87 u90 u92 u111 u126 => q602640 u7 u12 u16 u18 u23 u24 u25 u30 u32 u37 u48 u54 u55 u56 u58 u60 u62 (fun tmp => q344 u6 tmp) u87 u90 u92 u111 u126
    have q602642 : ¬f 7 → f 12 → ¬f 16 → f 18 → f 23 → ¬f 24 → f 25 → ¬f 30 → f 32 → f 37 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 87 → ¬f 90 → ¬f 92 → ¬f 111 → ¬f 126 → False := fun u7 u12 u16 u18 u23 u24 u25 u30 u32 u37 u48 u54 u55 u56 u58 u60 u62 u87 u90 u92 u111 u126 => q449 (fun tmp => q602641 tmp u7 u12 u16 u18 u23 u24 u25 u30 u32 u37 u48 u54 u55 u56 u58 u60 u62 u87 u90 u92 u111 u126) u7 u16 u24
    have q602643 : ¬f 7 → f 12 → ¬f 16 → f 18 → f 23 → ¬f 24 → f 25 → ¬f 30 → f 32 → f 39 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 87 → ¬f 90 → ¬f 92 → ¬f 103 → ¬f 111 → ¬f 126 → False := fun u7 u12 u16 u18 u23 u24 u25 u30 u32 u39 u48 u54 u55 u56 u58 u60 u62 u87 u90 u92 u103 u111 u126 => q2314 u7 (fun tmp => q602642 u7 u12 u16 u18 u23 u24 u25 u30 u32 tmp u48 u54 u55 u56 u58 u60 u62 u87 u90 u92 u111 u126) u39 u55 u103
    have q602644 : f 12 → ¬f 16 → f 18 → f 23 → ¬f 24 → f 25 → ¬f 30 → f 32 → f 39 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 87 → ¬f 90 → ¬f 92 → ¬f 103 → ¬f 111 → ¬f 126 → False := fun u12 u16 u18 u23 u24 u25 u30 u32 u39 u48 u54 u55 u56 u58 u60 u62 u87 u90 u92 u103 u111 u126 => q602643 (fun tmp => q365 tmp u23 u39) u12 u16 u18 u23 u24 u25 u30 u32 u39 u48 u54 u55 u56 u58 u60 u62 u87 u90 u92 u103 u111 u126
    have q602645 : f 12 → ¬f 16 → f 18 → f 23 → f 25 → ¬f 30 → f 32 → f 39 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 87 → ¬f 90 → ¬f 92 → ¬f 103 → ¬f 111 → ¬f 126 → False := fun u12 u16 u18 u23 u25 u30 u32 u39 u48 u54 u55 u56 u58 u60 u62 u87 u90 u92 u103 u111 u126 => q602644 u12 u16 u18 u23 (fun tmp => q1336 u23 tmp u32) u25 u30 u32 u39 u48 u54 u55 u56 u58 u60 u62 u87 u90 u92 u103 u111 u126
    have q602646 : ¬f 10 → f 12 → ¬f 16 → f 18 → f 23 → f 26 → ¬f 28 → ¬f 30 → f 32 → f 39 → ¬f 48 → ¬f 54 → ¬f 55 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 87 → ¬f 90 → ¬f 92 → ¬f 103 → ¬f 111 → ¬f 126 → False := fun u10 u12 u16 u18 u23 u26 u28 u30 u32 u39 u48 u54 u55 u56 u58 u60 u62 u87 u90 u92 u103 u111 u126 => q1485 u10 (fun tmp => q602645 u12 u16 u18 u23 tmp u30 u32 u39 u48 u54 u55 u56 u58 u60 u62 u87 u90 u92 u103 u111 u126) u26 u28 u30 u58 u90
    have q602647 : ¬f 10 → f 12 → ¬f 16 → f 18 → f 23 → f 26 → ¬f 28 → ¬f 30 → f 32 → f 39 → ¬f 48 → ¬f 55 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 87 → ¬f 90 → ¬f 92 → ¬f 103 → ¬f 111 → f 118 → ¬f 126 → False := fun u10 u12 u16 u18 u23 u26 u28 u30 u32 u39 u48 u55 u56 u58 u60 u62 u87 u90 u92 u103 u111 u118 u126 => q602646 u10 u12 u16 u18 u23 u26 u28 u30 u32 u39 u48 (fun tmp => q118208 tmp u62 u118) u55 u56 u58 u60 u62 u87 u90 u92 u103 u111 u126
    have q602648 : ¬f 10 → f 12 → ¬f 16 → f 18 → f 23 → f 26 → ¬f 28 → ¬f 30 → f 32 → f 39 → ¬f 48 → ¬f 55 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 87 → ¬f 90 → ¬f 92 → ¬f 103 → f 118 → f 119 → ¬f 126 → False := fun u10 u12 u16 u18 u23 u26 u28 u30 u32 u39 u48 u55 u56 u58 u60 u62 u87 u90 u92 u103 u118 u119 u126 => q602647 u10 u12 u16 u18 u23 u26 u28 u30 u32 u39 u48 u55 u56 u58 u60 u62 u87 u90 u92 u103 (fun tmp => q595244 tmp u119) u118 u126
    have q602649 : ¬f 10 → f 12 → ¬f 16 → f 18 → f 23 → f 26 → ¬f 28 → ¬f 30 → f 32 → f 39 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 87 → ¬f 90 → ¬f 92 → ¬f 103 → f 118 → f 119 → ¬f 126 → False := fun u10 u12 u16 u18 u23 u26 u28 u30 u32 u39 u48 u56 u58 u60 u62 u87 u90 u92 u103 u118 u119 u126 => q602648 u10 u12 u16 u18 u23 u26 u28 u30 u32 u39 u48 (fun tmp => q6633 tmp u119) u56 u58 u60 u62 u87 u90 u92 u103 u118 u119 u126
    have q602650 : ¬f 10 → f 12 → ¬f 16 → f 18 → f 23 → f 26 → ¬f 28 → ¬f 30 → f 32 → f 39 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 87 → ¬f 90 → ¬f 92 → f 118 → f 119 → ¬f 126 → False := fun u10 u12 u16 u18 u23 u26 u28 u30 u32 u39 u48 u56 u58 u60 u62 u87 u90 u92 u118 u119 u126 => q602649 u10 u12 u16 u18 u23 u26 u28 u30 u32 u39 u48 u56 u58 u60 u62 u87 u90 u92 (fun tmp => q6631 tmp u119) u118 u119 u126
    have q602651 : ¬f 10 → f 12 → ¬f 16 → f 18 → f 26 → ¬f 28 → ¬f 30 → f 32 → f 39 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 87 → ¬f 90 → ¬f 92 → f 118 → f 119 → ¬f 126 → False := fun u10 u12 u16 u18 u26 u28 u30 u32 u39 u48 u56 u58 u60 u62 u87 u90 u92 u118 u119 u126 => q17255 (fun tmp => q602650 u10 u12 u16 u18 tmp u26 u28 u30 u32 u39 u48 u56 u58 u60 u62 u87 u90 u92 u118 u119 u126) u87
    have q602658 : ¬f 10 → f 12 → ¬f 16 → f 26 → ¬f 28 → ¬f 30 → f 32 → f 39 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 87 → ¬f 90 → ¬f 92 → f 118 → f 119 → ¬f 126 → False := fun u10 u12 u16 u26 u28 u30 u32 u39 u48 u56 u58 u60 u62 u87 u90 u92 u118 u119 u126 => q1482 u10 (fun tmp => q602651 u10 u12 u16 tmp u26 u28 u30 u32 u39 u48 u56 u58 u60 u62 u87 u90 u92 u118 u119 u126) u26 u28 u30 u58 u90
    have q602659 : ¬f 10 → f 12 → ¬f 16 → f 26 → ¬f 28 → ¬f 30 → f 32 → f 39 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 87 → ¬f 90 → ¬f 92 → f 119 → ¬f 126 → False := fun u10 u12 u16 u26 u28 u30 u32 u39 u48 u56 u58 u60 u62 u87 u90 u92 u119 u126 => q6700 u56 (fun tmp => q602658 u10 u12 u16 u26 u28 u30 u32 u39 u48 u56 u58 u60 u62 u87 u90 u92 tmp u119 u126)
    have q602660 : ¬f 10 → f 12 → ¬f 16 → f 26 → ¬f 28 → ¬f 30 → f 32 → f 39 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 87 → ¬f 90 → ¬f 92 → ¬f 126 → False := fun u10 u12 u16 u26 u28 u30 u32 u39 u48 u56 u58 u60 u62 u87 u90 u92 u126 => q6701 u56 (fun tmp => q602659 u10 u12 u16 u26 u28 u30 u32 u39 u48 u56 u58 u60 u62 u87 u90 u92 tmp u126)
    have q602661 : ¬f 10 → f 12 → ¬f 16 → f 26 → ¬f 28 → ¬f 30 → f 32 → f 39 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 90 → ¬f 92 → ¬f 126 → False := fun u10 u12 u16 u26 u28 u30 u32 u39 u48 u56 u58 u60 u62 u90 u92 u126 => q602660 u10 u12 u16 u26 u28 u30 u32 u39 u48 u56 u58 u60 u62 (fun tmp => q125052 u56 tmp) u90 u92 u126
    have q602663 : ¬f 10 → f 12 → ¬f 16 → f 26 → ¬f 30 → f 32 → f 39 → ¬f 48 → ¬f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 90 → ¬f 92 → ¬f 126 → False := fun u10 u12 u16 u26 u30 u32 u39 u48 u56 u58 u60 u62 u90 u92 u126 => q602661 u10 u12 u16 u26 (fun tmp => q1584 u12 u26 tmp u32) u30 u32 u39 u48 u56 u58 u60 u62 u90 u92 u126
    have q602664 : ¬f 10 → f 12 → ¬f 16 → f 26 → ¬f 30 → f 32 → f 39 → ¬f 48 → ¬f 58 → ¬f 60 → f 62 → ¬f 90 → ¬f 92 → ¬f 126 → False := fun u10 u12 u16 u26 u30 u32 u39 u48 u58 u60 u62 u90 u92 u126 => q602663 u10 u12 u16 u26 u30 u32 u39 u48 (fun tmp => q4068 u32 tmp u62) u58 u60 u62 u90 u92 u126
    have q602665 : ¬f 10 → f 12 → ¬f 16 → f 26 → ¬f 30 → f 32 → f 39 → ¬f 48 → ¬f 58 → f 62 → ¬f 90 → ¬f 92 → ¬f 126 → False := fun u10 u12 u16 u26 u30 u32 u39 u48 u58 u62 u90 u92 u126 => q602664 u10 u12 u16 u26 u30 u32 u39 u48 u58 (fun tmp => q4065 u32 tmp u62) u62 u90 u92 u126
    have q602666 : ¬f 10 → f 12 → ¬f 16 → f 26 → f 32 → f 39 → ¬f 48 → ¬f 58 → f 62 → ¬f 90 → ¬f 92 → ¬f 126 → False := fun u10 u12 u16 u26 u32 u39 u48 u58 u62 u90 u92 u126 => q602665 u10 u12 u16 u26 (fun tmp => q1705 u26 tmp u32 u62) u32 u39 u48 u58 u62 u90 u92 u126
    have q602667 : ¬f 10 → f 12 → ¬f 16 → f 26 → f 32 → f 39 → ¬f 58 → f 62 → ¬f 90 → ¬f 92 → ¬f 126 → False := fun u10 u12 u16 u26 u32 u39 u58 u62 u90 u92 u126 => q602666 u10 u12 u16 u26 u32 u39 (fun tmp => q4070 u32 tmp u62) u58 u62 u90 u92 u126
    have q602668 : ¬f 10 → f 12 → f 26 → f 32 → f 39 → ¬f 58 → f 62 → ¬f 90 → ¬f 92 → ¬f 126 → False := fun u10 u12 u26 u32 u39 u58 u62 u90 u92 u126 => q602667 u10 u12 (fun tmp => q878 u12 tmp u32) u26 u32 u39 u58 u62 u90 u92 u126
    have q602669 : ¬f 10 → f 12 → f 26 → f 39 → ¬f 58 → f 62 → ¬f 90 → ¬f 92 → ¬f 126 → False := fun u10 u12 u26 u39 u58 u62 u90 u92 u126 => q602621 (fun tmp => q602668 u10 u12 u26 tmp u39 u58 u62 u90 u92 u126) u92 u126
    have q602670 : ¬f 10 → f 12 → f 26 → f 39 → f 62 → ¬f 90 → ¬f 92 → ¬f 126 → False := fun u10 u12 u26 u39 u62 u90 u92 u126 => q602669 u10 u12 u26 u39 (fun tmp => q3635 u26 tmp u62) u62 u90 u92 u126
    have q602671 : f 12 → f 26 → f 39 → f 62 → ¬f 90 → ¬f 92 → ¬f 126 → False := fun u12 u26 u39 u62 u90 u92 u126 => q602670 (fun tmp => q542 tmp u12 u26) u12 u26 u39 u62 u90 u92 u126
    have q602672 : f 12 → f 39 → f 62 → ¬f 90 → ¬f 92 → ¬f 126 → False := fun u12 u39 u62 u90 u92 u126 => q17269 (fun tmp => q602671 u12 tmp u39 u62 u90 u92 u126) u90
    have q602673 : f 12 → f 39 → f 62 → ¬f 92 → ¬f 126 → False := fun u12 u39 u62 u92 u126 => q602672 u12 u39 u62 (fun tmp => q602581 tmp u92 u126) u92 u126
    have q602686 : f 39 → f 62 → ¬f 76 → ¬f 92 → ¬f 126 → False := fun u39 u62 u76 u92 u126 => q17171 (fun tmp => q602673 tmp u39 u62 u92 u126) u76
    have q602687 : f 39 → f 62 → ¬f 92 → ¬f 126 → False := fun u39 u62 u92 u126 => q602686 u39 u62 (fun tmp => q558693 tmp) u92 u126
    have q602689 : f 62 → ¬f 92 → ¬f 126 → False := fun u62 u92 u126 => q183670 (fun tmp => q602687 tmp u62 u92 u126)
    have q602692 : ¬f 92 → ¬f 126 → False := fun u92 u126 => q17322 (fun tmp => q602689 tmp u92 u126) u126
    have q602763 : f 38 → ¬f 52 → False := fun u38 u52 => q2116 (fun tmp => q1953 tmp u38) u52
    have q602764 : f 38 → f 126 → False := fun u38 u126 => q602763 u38 (fun tmp => q591295 tmp u126)
    have q602766 : f 126 → False := fun u126 => q516612 (fun tmp => q602764 tmp u126) u126
    have q602770 : ¬f 92 → False := fun u92 => q602692 u92 (fun tmp => q602766 tmp)
    have q602786 : ¬f 34 → ¬f 56 → ¬f 80 → f 106 → False := fun u34 u56 u80 u106 => q6701 u56 (fun tmp => q594561 u34 u80 u106 tmp)
    have q602787 : ¬f 34 → f 52 → ¬f 80 → f 106 → False := fun u34 u52 u80 u106 => q602786 u34 (fun tmp => q3488 u52 tmp) u80 u106
    have q602788 : f 12 → f 26 → ¬f 34 → ¬f 46 → f 52 → f 62 → ¬f 80 → False := fun u12 u26 u34 u46 u52 u62 u80 => q294431 u12 u26 u34 u46 u62 (fun tmp => q602787 u34 u52 u80 tmp)
    have q602789 : f 12 → f 26 → ¬f 34 → ¬f 46 → f 62 → ¬f 80 → False := fun u12 u26 u34 u46 u62 u80 => q2116 u34 (fun tmp => q602788 u12 u26 u34 u46 tmp u62 u80)
    have q602790 : f 12 → f 26 → ¬f 34 → f 38 → f 62 → ¬f 80 → False := fun u12 u26 u34 u38 u62 u80 => q602789 u12 u26 u34 (fun tmp => q2777 u38 tmp u62) u62 u80
    have q602791 : f 12 → f 26 → f 38 → f 62 → ¬f 80 → False := fun u12 u26 u38 u62 u80 => q602790 u12 u26 (fun tmp => q1953 tmp u38) u38 u62 u80
    have q602792 : f 12 → f 26 → f 62 → ¬f 80 → f 86 → False := fun u12 u26 u62 u80 u86 => q523150 (fun tmp => q602791 u12 u26 tmp u62 u80) u86
    have q602793 : f 12 → ¬f 22 → f 26 → f 62 → ¬f 80 → False := fun u12 u22 u26 u62 u80 => q17240 u22 (fun tmp => q602792 u12 u26 u62 u80 tmp)
    have q602794 : f 12 → f 26 → ¬f 58 → f 62 → ¬f 80 → f 92 → f 96 → False := fun u12 u26 u58 u62 u80 u92 u96 => q602793 u12 (fun tmp => q566713 tmp u58 u62 u92 u96) u26 u62 u80
    have q602795 : f 12 → f 26 → f 62 → ¬f 80 → f 92 → f 96 → False := fun u12 u26 u62 u80 u92 u96 => q602794 u12 u26 (fun tmp => q3635 u26 tmp u62) u62 u80 u92 u96
    have q602804 : f 12 → f 26 → f 62 → f 92 → f 96 → False := fun u12 u26 u62 u92 u96 => q602795 u12 u26 u62 (fun tmp => q4885 tmp u96) u92 u96
    have q602814 : f 12 → f 62 → ¬f 90 → f 92 → f 96 → False := fun u12 u62 u90 u92 u96 => q17269 (fun tmp => q602804 u12 tmp u62 u92 u96) u90
    have q602815 : f 12 → f 62 → f 92 → f 96 → False := fun u12 u62 u92 u96 => q602814 u12 u62 (fun tmp => q5426 tmp u92 u96) u92 u96
    have q602817 : f 12 → f 62 → f 96 → False := fun u12 u62 u96 => q602770 (fun tmp => q602815 u12 u62 tmp u96)
    have q602818 : f 62 → ¬f 76 → f 96 → False := fun u62 u76 u96 => q17171 (fun tmp => q602817 tmp u62 u96) u76
    have q602819 : f 62 → f 96 → False := fun u62 u96 => q602818 u62 (fun tmp => q558693 tmp) u96
    have q602821 : ¬f 56 → ¬f 80 → f 100 → False := fun u56 u80 u100 => q591250 u56 u80 (fun tmp => q6162 u100 tmp)
    have q602822 : f 52 → ¬f 80 → f 100 → False := fun u52 u80 u100 => q602821 (fun tmp => q3488 u52 tmp) u80 u100
    have q602823 : ¬f 34 → f 52 → ¬f 80 → False := fun u34 u52 u80 => q2114 u34 (fun tmp => q602822 u52 u80 tmp)
    have q602824 : ¬f 34 → ¬f 80 → False := fun u34 u80 => q2116 u34 (fun tmp => q602823 u34 tmp u80)
    have q602825 : f 38 → ¬f 80 → False := fun u38 u80 => q602824 (fun tmp => q1953 tmp u38) u80
    have q602826 : ¬f 80 → f 126 → False := fun u80 u126 => q516612 (fun tmp => q602825 tmp u80) u126
    have q602827 : ¬f 62 → ¬f 80 → False := fun u62 u80 => q17322 u62 (fun tmp => q602826 u80 tmp)
    have q602828 : ¬f 80 → f 96 → False := fun u80 u96 => q602827 (fun tmp => q602819 tmp u96) u80
    have q602836 : f 96 → False := fun u96 => q602828 (fun tmp => q4885 tmp u96) u96
    have q602852 : f 3 → ¬f 7 → f 12 → ¬f 19 → False := fun u3 u7 u12 u19 => q165 u3 u7 (fun tmp => q586 u3 tmp u12) u19
    have q602853 : f 6 → ¬f 7 → f 12 → ¬f 15 → ¬f 19 → ¬f 29 → f 38 → ¬f 45 → False := fun u6 u7 u12 u15 u19 u29 u38 u45 => q199554 (fun tmp => q602852 tmp u7 u12 u19) u6 u15 u29 u38 u45
    have q602854 : ¬f 2 → f 6 → ¬f 7 → f 12 → ¬f 15 → f 20 → f 23 → ¬f 29 → f 38 → ¬f 45 → ¬f 50 → ¬f 53 → ¬f 57 → False := fun u2 u6 u7 u12 u15 u20 u23 u29 u38 u45 u50 u53 u57 => q602853 u6 u7 u12 u15 (fun tmp => q220287 u2 tmp u20 u23 u50 u53 u57) u29 u38 u45
    have q602855 : ¬f 2 → f 6 → ¬f 7 → f 12 → ¬f 15 → f 20 → f 23 → ¬f 29 → ¬f 45 → ¬f 50 → ¬f 53 → ¬f 57 → f 86 → False := fun u2 u6 u7 u12 u15 u20 u23 u29 u45 u50 u53 u57 u86 => q523150 (fun tmp => q602854 u2 u6 u7 u12 u15 u20 u23 u29 tmp u45 u50 u53 u57) u86
    have q602856 : ¬f 2 → f 6 → ¬f 7 → f 12 → ¬f 15 → f 20 → f 23 → ¬f 29 → f 37 → ¬f 45 → ¬f 50 → ¬f 57 → f 61 → f 86 → False := fun u2 u6 u7 u12 u15 u20 u23 u29 u37 u45 u50 u57 u61 u86 => q602855 u2 u6 u7 u12 u15 u20 u23 u29 u45 u50 (fun tmp => q3269 u37 tmp u61) u57 u86
    have q602857 : ¬f 2 → f 6 → ¬f 7 → f 12 → ¬f 15 → f 20 → f 23 → f 25 → ¬f 29 → f 37 → ¬f 45 → ¬f 50 → f 61 → f 86 → False := fun u2 u6 u7 u12 u15 u20 u23 u25 u29 u37 u45 u50 u61 u86 => q602856 u2 u6 u7 u12 u15 u20 u23 u29 u37 u45 u50 (fun tmp => q3557 u25 tmp u61) u61 u86
    have q602858 : f 6 → ¬f 7 → f 12 → ¬f 15 → f 18 → f 20 → f 23 → f 25 → f 26 → ¬f 29 → f 37 → ¬f 45 → ¬f 50 → f 61 → f 86 → False := fun u6 u7 u12 u15 u18 u20 u23 u25 u26 u29 u37 u45 u50 u61 u86 => q602857 (fun tmp => q989 tmp u18 u20 u26) u6 u7 u12 u15 u20 u23 u25 u29 u37 u45 u50 u61 u86
    have q602859 : f 6 → ¬f 7 → f 12 → ¬f 15 → f 18 → f 20 → f 23 → f 25 → f 26 → ¬f 29 → f 37 → ¬f 45 → f 61 → f 86 → False := fun u6 u7 u12 u15 u18 u20 u23 u25 u26 u29 u37 u45 u61 u86 => q602858 u6 u7 u12 u15 u18 u20 u23 u25 u26 u29 u37 u45 (fun tmp => q990 u18 u20 u26 tmp) u61 u86
    have q602860 : f 6 → ¬f 7 → f 12 → ¬f 15 → f 18 → f 20 → ¬f 22 → f 23 → f 25 → f 26 → ¬f 29 → f 37 → ¬f 45 → f 61 → False := fun u6 u7 u12 u15 u18 u20 u22 u23 u25 u26 u29 u37 u45 u61 => q17240 u22 (fun tmp => q602859 u6 u7 u12 u15 u18 u20 u23 u25 u26 u29 u37 u45 u61 tmp)
    have q602861 : f 6 → ¬f 7 → f 12 → ¬f 15 → f 18 → f 20 → ¬f 22 → f 23 → f 25 → f 26 → ¬f 29 → ¬f 30 → f 37 → ¬f 45 → ¬f 46 → ¬f 54 → ¬f 58 → f 62 → ¬f 126 → False := fun u6 u7 u12 u15 u18 u20 u22 u23 u25 u26 u29 u30 u37 u45 u46 u54 u58 u62 u126 => q3937 u30 u46 u54 u58 (fun tmp => q602860 u6 u7 u12 u15 u18 u20 u22 u23 u25 u26 u29 u37 u45 tmp) u62 u126
    have q602862 : f 6 → ¬f 7 → ¬f 10 → f 12 → ¬f 15 → f 20 → ¬f 22 → f 23 → f 25 → f 26 → ¬f 28 → ¬f 29 → ¬f 30 → f 37 → ¬f 45 → ¬f 46 → ¬f 54 → ¬f 58 → f 62 → ¬f 90 → ¬f 126 → False := fun u6 u7 u10 u12 u15 u20 u22 u23 u25 u26 u28 u29 u30 u37 u45 u46 u54 u58 u62 u90 u126 => q1482 u10 (fun tmp => q602861 u6 u7 u12 u15 tmp u20 u22 u23 u25 u26 u29 u30 u37 u45 u46 u54 u58 u62 u126) u26 u28 u30 u58 u90
    have q602863 : f 6 → ¬f 7 → ¬f 10 → f 12 → ¬f 15 → f 20 → f 23 → f 25 → f 26 → ¬f 28 → ¬f 29 → ¬f 30 → f 37 → ¬f 45 → ¬f 46 → ¬f 54 → ¬f 58 → f 62 → ¬f 90 → ¬f 126 → False := fun u6 u7 u10 u12 u15 u20 u23 u25 u26 u28 u29 u30 u37 u45 u46 u54 u58 u62 u90 u126 => q602862 u6 u7 u10 u12 u15 u20 (fun tmp => q452899 u10 u20 tmp u26 u28 u58 u62 u90) u23 u25 u26 u28 u29 u30 u37 u45 u46 u54 u58 u62 u90 u126
    have q602864 : f 6 → ¬f 7 → ¬f 10 → f 12 → ¬f 15 → f 20 → f 23 → f 26 → ¬f 28 → ¬f 29 → ¬f 30 → f 37 → ¬f 45 → ¬f 46 → ¬f 54 → ¬f 58 → f 62 → ¬f 90 → ¬f 126 → False := fun u6 u7 u10 u12 u15 u20 u23 u26 u28 u29 u30 u37 u45 u46 u54 u58 u62 u90 u126 => q1485 u10 (fun tmp => q602863 u6 u7 u10 u12 u15 u20 u23 tmp u26 u28 u29 u30 u37 u45 u46 u54 u58 u62 u90 u126) u26 u28 u30 u58 u90
    have q602865 : f 6 → ¬f 7 → ¬f 10 → f 12 → ¬f 15 → f 20 → f 23 → f 26 → ¬f 28 → ¬f 29 → ¬f 30 → f 37 → ¬f 45 → ¬f 46 → ¬f 54 → f 62 → ¬f 90 → ¬f 126 → False := fun u6 u7 u10 u12 u15 u20 u23 u26 u28 u29 u30 u37 u45 u46 u54 u62 u90 u126 => q602864 u6 u7 u10 u12 u15 u20 u23 u26 u28 u29 u30 u37 u45 u46 u54 (fun tmp => q3635 u26 tmp u62) u62 u90 u126
    have q602866 : f 6 → ¬f 7 → f 12 → ¬f 15 → f 20 → f 23 → f 26 → ¬f 28 → ¬f 29 → ¬f 30 → f 37 → ¬f 45 → ¬f 46 → ¬f 54 → f 62 → ¬f 90 → ¬f 126 → False := fun u6 u7 u12 u15 u20 u23 u26 u28 u29 u30 u37 u45 u46 u54 u62 u90 u126 => q602865 u6 u7 (fun tmp => q542 tmp u12 u26) u12 u15 u20 u23 u26 u28 u29 u30 u37 u45 u46 u54 u62 u90 u126
    have q602867 : f 6 → ¬f 7 → f 12 → ¬f 15 → f 23 → f 26 → ¬f 28 → ¬f 29 → ¬f 30 → f 37 → ¬f 45 → ¬f 46 → ¬f 54 → f 62 → ¬f 84 → ¬f 90 → ¬f 126 → False := fun u6 u7 u12 u15 u23 u26 u28 u29 u30 u37 u45 u46 u54 u62 u84 u90 u126 => q17224 (fun tmp => q602866 u6 u7 u12 u15 tmp u23 u26 u28 u29 u30 u37 u45 u46 u54 u62 u90 u126) u84
    have q602868 : f 6 → ¬f 7 → f 12 → ¬f 15 → f 23 → ¬f 28 → ¬f 29 → ¬f 30 → f 37 → ¬f 45 → ¬f 46 → ¬f 54 → f 62 → ¬f 84 → ¬f 90 → ¬f 126 → False := fun u6 u7 u12 u15 u23 u28 u29 u30 u37 u45 u46 u54 u62 u84 u90 u126 => q17269 (fun tmp => q602867 u6 u7 u12 u15 u23 tmp u28 u29 u30 u37 u45 u46 u54 u62 u84 u90 u126) u90
    have q602869 : f 6 → ¬f 7 → f 12 → ¬f 15 → f 23 → ¬f 28 → ¬f 29 → ¬f 30 → f 37 → ¬f 45 → ¬f 46 → ¬f 54 → f 62 → ¬f 90 → f 91 → f 92 → ¬f 126 → False := fun u6 u7 u12 u15 u23 u28 u29 u30 u37 u45 u46 u54 u62 u90 u91 u92 u126 => q602868 u6 u7 u12 u15 u23 u28 u29 u30 u37 u45 u46 u54 u62 (fun tmp => q5419 tmp u91 u92) u90 u126
    have q602870 : f 6 → ¬f 7 → f 12 → ¬f 15 → f 23 → ¬f 28 → ¬f 29 → ¬f 30 → f 37 → ¬f 45 → ¬f 46 → ¬f 54 → f 62 → f 91 → f 92 → ¬f 126 → False := fun u6 u7 u12 u15 u23 u28 u29 u30 u37 u45 u46 u54 u62 u91 u92 u126 => q602869 u6 u7 u12 u15 u23 u28 u29 u30 u37 u45 u46 u54 u62 (fun tmp => q5412 tmp u91 u92) u91 u92 u126
    have q602871 : f 6 → ¬f 7 → f 12 → ¬f 15 → f 23 → ¬f 28 → ¬f 29 → ¬f 30 → f 37 → ¬f 45 → ¬f 54 → f 62 → ¬f 70 → f 91 → f 92 → ¬f 126 → False := fun u6 u7 u12 u15 u23 u28 u29 u30 u37 u45 u54 u62 u70 u91 u92 u126 => q602870 u6 u7 u12 u15 u23 u28 u29 u30 u37 u45 (fun tmp => q585402 tmp u62 u70) u54 u62 u91 u92 u126
    have q602872 : f 6 → ¬f 7 → f 12 → ¬f 15 → f 23 → ¬f 27 → ¬f 28 → ¬f 29 → ¬f 30 → f 37 → ¬f 45 → ¬f 54 → f 62 → ¬f 70 → f 92 → ¬f 126 → False := fun u6 u7 u12 u15 u23 u27 u28 u29 u30 u37 u45 u54 u62 u70 u92 u126 => q17282 u27 (fun tmp => q602871 u6 u7 u12 u15 u23 u28 u29 u30 u37 u45 u54 u62 u70 tmp u92 u126)
    have q602873 : f 6 → ¬f 7 → f 12 → ¬f 15 → f 23 → ¬f 27 → ¬f 28 → ¬f 30 → f 31 → f 32 → f 37 → ¬f 45 → ¬f 54 → f 62 → ¬f 70 → f 92 → ¬f 126 → False := fun u6 u7 u12 u15 u23 u27 u28 u30 u31 u32 u37 u45 u54 u62 u70 u92 u126 => q602872 u6 u7 u12 u15 u23 u27 u28 (fun tmp => q1748 u23 tmp u31 u32) u30 u37 u45 u54 u62 u70 u92 u126
    have q602874 : f 6 → ¬f 7 → f 12 → ¬f 15 → f 23 → ¬f 27 → ¬f 28 → ¬f 30 → f 31 → f 32 → f 37 → ¬f 45 → ¬f 54 → f 62 → f 92 → ¬f 126 → False := fun u6 u7 u12 u15 u23 u27 u28 u30 u31 u32 u37 u45 u54 u62 u92 u126 => q602873 u6 u7 u12 u15 u23 u27 u28 u30 u31 u32 u37 u45 u54 u62 (fun tmp => q344 u6 tmp) u92 u126
    have q602875 : f 6 → ¬f 7 → f 12 → ¬f 15 → ¬f 16 → f 23 → ¬f 24 → ¬f 28 → ¬f 30 → f 31 → f 32 → f 37 → ¬f 45 → ¬f 54 → f 62 → f 92 → ¬f 96 → ¬f 126 → False := fun u6 u7 u12 u15 u16 u23 u24 u28 u30 u31 u32 u37 u45 u54 u62 u92 u96 u126 => q602874 u6 u7 u12 u15 u23 (fun tmp => q354298 u12 u16 u23 u24 tmp u32 u62 u96) u28 u30 u31 u32 u37 u45 u54 u62 u92 u126
    have q602876 : f 6 → ¬f 7 → f 12 → ¬f 15 → ¬f 16 → f 23 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → f 37 → ¬f 45 → ¬f 54 → f 62 → f 92 → ¬f 96 → ¬f 126 → False := fun u6 u7 u12 u15 u16 u23 u24 u28 u30 u32 u37 u45 u54 u62 u92 u96 u126 => q1847 u16 u24 u28 u30 (fun tmp => q602875 u6 u7 u12 u15 u16 u23 u24 u28 u30 tmp u32 u37 u45 u54 u62 u92 u96 u126) u32 u96
    have q602877 : ¬f 7 → f 12 → ¬f 15 → ¬f 16 → f 23 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → f 37 → ¬f 45 → ¬f 54 → f 62 → f 92 → ¬f 96 → ¬f 126 → False := fun u7 u12 u15 u16 u23 u24 u28 u30 u32 u37 u45 u54 u62 u92 u96 u126 => q449 (fun tmp => q602876 tmp u7 u12 u15 u16 u23 u24 u28 u30 u32 u37 u45 u54 u62 u92 u96 u126) u7 u16 u24
    have q602878 : ¬f 7 → f 12 → ¬f 16 → f 23 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → f 37 → f 39 → ¬f 45 → f 47 → ¬f 54 → f 62 → f 92 → ¬f 96 → ¬f 126 → False := fun u7 u12 u16 u23 u24 u28 u30 u32 u37 u39 u45 u47 u54 u62 u92 u96 u126 => q602877 u7 u12 (fun tmp => q2845 tmp u39 u47) u16 u23 u24 u28 u30 u32 u37 u45 u54 u62 u92 u96 u126
    have q602879 : ¬f 7 → f 12 → ¬f 16 → f 23 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → f 37 → f 39 → f 47 → ¬f 54 → f 62 → f 92 → ¬f 96 → ¬f 126 → False := fun u7 u12 u16 u23 u24 u28 u30 u32 u37 u39 u47 u54 u62 u92 u96 u126 => q602878 u7 u12 u16 u23 u24 u28 u30 u32 u37 u39 (fun tmp => q2834 u39 tmp u47) u47 u54 u62 u92 u96 u126
    have q602880 : ¬f 7 → f 12 → ¬f 16 → f 23 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → f 39 → f 47 → ¬f 54 → ¬f 55 → f 62 → f 92 → ¬f 96 → ¬f 103 → ¬f 126 → False := fun u7 u12 u16 u23 u24 u28 u30 u32 u39 u47 u54 u55 u62 u92 u96 u103 u126 => q2314 u7 (fun tmp => q602879 u7 u12 u16 u23 u24 u28 u30 u32 tmp u39 u47 u54 u62 u92 u96 u126) u39 u55 u103
    have q602881 : f 12 → ¬f 16 → f 23 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → f 39 → f 47 → ¬f 54 → ¬f 55 → f 62 → f 92 → ¬f 96 → ¬f 103 → ¬f 126 → False := fun u12 u16 u23 u24 u28 u30 u32 u39 u47 u54 u55 u62 u92 u96 u103 u126 => q602880 (fun tmp => q365 tmp u23 u39) u12 u16 u23 u24 u28 u30 u32 u39 u47 u54 u55 u62 u92 u96 u103 u126
    have q602882 : f 12 → ¬f 16 → f 23 → ¬f 28 → ¬f 30 → f 32 → f 39 → f 47 → ¬f 54 → ¬f 55 → f 62 → f 92 → ¬f 96 → ¬f 103 → ¬f 126 → False := fun u12 u16 u23 u28 u30 u32 u39 u47 u54 u55 u62 u92 u96 u103 u126 => q602881 u12 u16 u23 (fun tmp => q1336 u23 tmp u32) u28 u30 u32 u39 u47 u54 u55 u62 u92 u96 u103 u126
    have q602883 : f 12 → ¬f 16 → f 23 → ¬f 28 → ¬f 30 → f 32 → f 39 → f 47 → ¬f 55 → f 62 → f 92 → ¬f 96 → ¬f 103 → f 118 → ¬f 126 → False := fun u12 u16 u23 u28 u30 u32 u39 u47 u55 u62 u92 u96 u103 u118 u126 => q602882 u12 u16 u23 u28 u30 u32 u39 u47 (fun tmp => q118208 tmp u62 u118) u55 u62 u92 u96 u103 u126
    have q602884 : f 12 → ¬f 16 → f 23 → ¬f 28 → ¬f 30 → f 32 → f 39 → ¬f 55 → f 62 → f 92 → ¬f 96 → ¬f 103 → f 118 → f 119 → ¬f 126 → False := fun u12 u16 u23 u28 u30 u32 u39 u55 u62 u92 u96 u103 u118 u119 u126 => q528753 (fun tmp => q602883 u12 u16 u23 u28 u30 u32 u39 tmp u55 u62 u92 u96 u103 u118 u126) u103 u119
    have q602885 : f 12 → ¬f 16 → f 23 → ¬f 28 → ¬f 30 → f 32 → f 39 → f 62 → f 92 → ¬f 96 → ¬f 103 → f 118 → f 119 → ¬f 126 → False := fun u12 u16 u23 u28 u30 u32 u39 u62 u92 u96 u103 u118 u119 u126 => q602884 u12 u16 u23 u28 u30 u32 u39 (fun tmp => q6633 tmp u119) u62 u92 u96 u103 u118 u119 u126
    have q602886 : f 12 → ¬f 16 → f 23 → ¬f 28 → ¬f 30 → f 32 → f 39 → f 62 → f 92 → ¬f 96 → f 118 → f 119 → ¬f 126 → False := fun u12 u16 u23 u28 u30 u32 u39 u62 u92 u96 u118 u119 u126 => q602885 u12 u16 u23 u28 u30 u32 u39 u62 u92 u96 (fun tmp => q6631 tmp u119) u118 u119 u126
    have q602887 : f 12 → ¬f 16 → ¬f 28 → ¬f 30 → f 32 → f 39 → f 62 → ¬f 87 → f 92 → ¬f 96 → f 118 → f 119 → ¬f 126 → False := fun u12 u16 u28 u30 u32 u39 u62 u87 u92 u96 u118 u119 u126 => q17255 (fun tmp => q602886 u12 u16 tmp u28 u30 u32 u39 u62 u92 u96 u118 u119 u126) u87
    have q602888 : f 12 → ¬f 16 → ¬f 28 → ¬f 30 → f 32 → f 39 → ¬f 56 → f 62 → ¬f 87 → f 92 → ¬f 96 → f 119 → ¬f 126 → False := fun u12 u16 u28 u30 u32 u39 u56 u62 u87 u92 u96 u119 u126 => q6700 u56 (fun tmp => q602887 u12 u16 u28 u30 u32 u39 u62 u87 u92 u96 tmp u119 u126)
    have q602889 : f 12 → ¬f 16 → ¬f 28 → ¬f 30 → f 32 → f 39 → ¬f 56 → f 62 → ¬f 87 → f 92 → ¬f 96 → ¬f 126 → False := fun u12 u16 u28 u30 u32 u39 u56 u62 u87 u92 u96 u126 => q6701 u56 (fun tmp => q602888 u12 u16 u28 u30 u32 u39 u56 u62 u87 u92 u96 tmp u126)
    have q602890 : f 12 → ¬f 16 → ¬f 28 → ¬f 30 → f 32 → f 39 → ¬f 56 → f 62 → f 92 → ¬f 96 → ¬f 126 → False := fun u12 u16 u28 u30 u32 u39 u56 u62 u92 u96 u126 => q602889 u12 u16 u28 u30 u32 u39 u56 u62 (fun tmp => q125052 u56 tmp) u92 u96 u126
    have q602891 : f 12 → ¬f 16 → ¬f 28 → ¬f 30 → f 32 → f 39 → f 62 → f 92 → ¬f 96 → ¬f 126 → False := fun u12 u16 u28 u30 u32 u39 u62 u92 u96 u126 => q602890 u12 u16 u28 u30 u32 u39 (fun tmp => q4068 u32 tmp u62) u62 u92 u96 u126
    have q602892 : f 12 → ¬f 16 → ¬f 28 → f 32 → f 39 → f 62 → f 92 → ¬f 96 → ¬f 126 → False := fun u12 u16 u28 u32 u39 u62 u92 u96 u126 => q602891 u12 u16 u28 (fun tmp => q1730 tmp u32 u62) u32 u39 u62 u92 u96 u126
    have q602893 : f 12 → ¬f 16 → ¬f 28 → f 32 → f 39 → f 92 → ¬f 96 → ¬f 126 → False := fun u12 u16 u28 u32 u39 u92 u96 u126 => q17322 (fun tmp => q602892 u12 u16 u28 u32 u39 tmp u92 u96 u126) u126
    have q602907 : f 12 → ¬f 16 → ¬f 28 → f 32 → f 92 → ¬f 96 → ¬f 126 → False := fun u12 u16 u28 u32 u92 u96 u126 => q183670 (fun tmp => q602893 u12 u16 u28 u32 tmp u92 u96 u126)
    have q602913 : f 12 → ¬f 28 → f 32 → f 92 → ¬f 96 → ¬f 126 → False := fun u12 u28 u32 u92 u96 u126 => q602907 u12 (fun tmp => q878 u12 tmp u32) u28 u32 u92 u96 u126
    have q602919 : f 12 → f 32 → f 92 → ¬f 96 → ¬f 126 → False := fun u12 u32 u92 u96 u126 => q602913 u12 (fun tmp => q1597 u12 tmp u32 u92) u32 u92 u96 u126
    have q602920 : f 12 → f 92 → ¬f 96 → ¬f 126 → False := fun u12 u92 u96 u126 => q17294 (fun tmp => q602919 u12 tmp u92 u96 u126) u96
    have q602921 : f 12 → f 92 → ¬f 126 → False := fun u12 u92 u126 => q602920 u12 u92 (fun tmp => q602836 tmp) u126
    have q602922 : f 12 → ¬f 126 → False := fun u12 u126 => q602770 (fun tmp => q602921 u12 tmp u126)
    have q602923 : ¬f 76 → ¬f 126 → False := fun u76 u126 => q17171 (fun tmp => q602922 tmp u126) u76
    have q602924 : ¬f 126 → False := fun u126 => q602923 (fun tmp => q558693 tmp) u126
    have q602925 : f 68 → ¬f 108 → f 119 → False := fun u68 u108 u119 => q551601 (fun tmp => q4505 u68 tmp) u108 u119
    have q602926 : ¬f 56 → f 68 → ¬f 108 → False := fun u56 u68 u108 => q6701 u56 (fun tmp => q602925 u68 u108 tmp)
    have q602927 : ¬f 56 → f 100 → ¬f 108 → False := fun u56 u100 u108 => q5814 (fun tmp => q602926 u56 tmp u108) u100 u108
    have q602928 : ¬f 56 → f 100 → False := fun u56 u100 => q602927 u56 u100 (fun tmp => q6162 u100 tmp)
    have q602929 : f 52 → f 100 → False := fun u52 u100 => q602928 (fun tmp => q3488 u52 tmp) u100
    have q602930 : ¬f 34 → f 52 → False := fun u34 u52 => q2114 u34 (fun tmp => q602929 u52 tmp)
    have q602931 : ¬f 34 → False := fun u34 => q2116 u34 (fun tmp => q602930 u34 tmp)
    have q602932 : f 38 → False := fun u38 => q602931 (fun tmp => q1953 tmp u38)
    have q602933 : f 126 → False := fun u126 => q516612 (fun tmp => q602932 tmp) u126
    have q602934 : False := q602924 (fun tmp => q602933 tmp)
    exact q602934
  dsimp only
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact p602936
