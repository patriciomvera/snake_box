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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have p360 : (f 3 → f 7 → f 39 → False) := fun t3 t7 t39 => upper 7 3 8 39 (by decide) t7 t3 (basePin 7 (by simp) (by decide)) t39
  have p362 : (f 7 → f 15 → f 23 → False) := fun t7 t15 t23 => upper 7 8 15 23 (by decide) t7 (basePin 7 (by simp) (by decide)) t15 t23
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
  have p537 : (f 10 → f 12 → f 14 → f 42 → False) := fun t10 t12 t14 t42 => upper 10 12 14 42 (by decide) t10 t12 t14 t42
  have p540 : (f 2 → f 10 → f 12 → f 42 → False) := fun t2 t10 t12 t42 => upper 10 2 12 42 (by decide) t10 t2 t12 t42
  have p542 : (f 10 → f 12 → f 26 → f 42 → False) := fun t10 t12 t26 t42 => upper 10 12 26 42 (by decide) t10 t12 t26 t42
  have p544 : (f 10 → f 12 → f 42 → f 74 → False) := fun t10 t12 t42 t74 => upper 10 12 42 74 (by decide) t10 t12 t42 t74
  have p582 : (f 11 → f 12 → f 15 → f 27 → False) := fun t11 t12 t15 t27 => upper 11 12 15 27 (by decide) t11 t12 t15 t27
  have p583 : (f 11 → f 12 → f 15 → f 43 → False) := fun t11 t12 t15 t43 => upper 11 12 15 43 (by decide) t11 t12 t15 t43
  have p585 : (f 3 → f 11 → f 12 → f 27 → False) := fun t3 t11 t12 t27 => upper 11 3 12 27 (by decide) t11 t3 t12 t27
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
  have p681 : (f 130 → f 140 → False) := exclude 1 11 (by decide +kernel)
  have p684 : (f 136 → f 140 → False) := exclude 7 11 (by decide +kernel)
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
  have p834 : (¬f 7 → ¬f 11 → f 15 → ¬f 16 → ¬f 31 → ¬f 47 → ¬f 79 → ¬f 143 → False) := by
    intro n7 n11 n15 n16 n31 n47 n79 n143
    have r := n15
    change ∃ i, (z i).2.val=14 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n143 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n143 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (12 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (14 ^^^ q.val) = true →
            q.val=6 ∨ q.val=10 ∨ q.val=15 ∨ q.val=30 ∨ q.val=46 ∨ q.val=12 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n7 ⟨j,t,sj⟩).elim
        · exact (n11 ⟨j,t,sj⟩).elim
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n31 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n79 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p849 : (f 136 → f 143 → False) := exclude 7 14 (by decide +kernel)
  have p986 : (f 2 → f 18 → f 20 → f 22 → False) := fun t2 t18 t20 t22 => upper 18 2 20 22 (by decide) t18 t2 t20 t22
  have p988 : (f 18 → f 20 → f 22 → f 82 → False) := fun t18 t20 t22 t82 => upper 18 20 22 82 (by decide) t18 t20 t22 t82
  have p1035 : (f 19 → f 20 → f 23 → f 27 → False) := fun t19 t20 t23 t27 => upper 19 20 23 27 (by decide) t19 t20 t23 t27
  have p1057 : (f 19 → f 23 → f 27 → f 83 → False) := fun t19 t23 t27 t83 => upper 19 23 27 83 (by decide) t19 t23 t27 t83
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
  have p1336 : (f 23 → f 24 → f 32 → False) := fun t23 t24 t32 => upper 24 8 23 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t32
  have p1346 : (f 22 → f 24 → f 32 → False) := fun t22 t24 t32 => upper 24 8 22 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t32
  have p1352 : (f 20 → f 24 → f 32 → False) := fun t20 t24 t32 => upper 24 8 20 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t32
  have p1419 : (¬f 9 → ¬f 17 → f 25 → ¬f 26 → ¬f 29 → ¬f 57 → ¬f 89 → ¬f 153 → False) := by
    intro n9 n17 n25 n26 n29 n57 n89 n153
    have r := n25
    change ∃ i, (z i).2.val=24 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n153 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n153 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (26 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (24 ^^^ q.val) = true →
            q.val=8 ∨ q.val=16 ∨ q.val=25 ∨ q.val=28 ∨ q.val=56 ∨ q.val=26 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n9 ⟨j,t,sj⟩).elim
        · exact (n17 ⟨j,t,sj⟩).elim
        · exact (n26 ⟨j,t,sj⟩).elim
        · exact (n29 ⟨j,t,sj⟩).elim
        · exact (n57 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n89 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p1435 : (f 129 → f 153 → False) := exclude 0 24 (by decide +kernel)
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
  have p1545 : (¬f 11 → ¬f 25 → f 27 → ¬f 28 → ¬f 31 → ¬f 59 → ¬f 91 → ¬f 155 → False) := by
    intro n11 n25 n27 n28 n31 n59 n91 n155
    have r := n27
    change ∃ i, (z i).2.val=26 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n155 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n155 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (18 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (26 ^^^ q.val) = true →
            q.val=10 ∨ q.val=24 ∨ q.val=27 ∨ q.val=30 ∨ q.val=58 ∨ q.val=18 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n11 ⟨j,t,sj⟩).elim
        · exact (n25 ⟨j,t,sj⟩).elim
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
  have p1574 : (f 12 → f 27 → f 28 → f 32 → False) := fun t12 t27 t28 t32 => upper 28 12 27 32 (by decide) t28 t12 t27 t32
  have p1584 : (f 12 → f 26 → f 28 → f 32 → False) := fun t12 t26 t28 t32 => upper 28 12 26 32 (by decide) t28 t12 t26 t32
  have p1593 : (f 12 → f 20 → f 28 → f 32 → False) := fun t12 t20 t28 t32 => upper 28 12 20 32 (by decide) t28 t12 t20 t32
  have p1597 : (f 12 → f 28 → f 32 → f 92 → False) := fun t12 t28 t32 t92 => upper 28 12 32 92 (by decide) t28 t12 t32 t92
  have p1632 : (f 25 → f 29 → f 30 → False) := fun t25 t29 t30 => upper 29 13 25 30 (by decide) t29 (basePin 12 (by simp) (by decide)) t25 t30
  have p1703 : (f 22 → f 26 → f 30 → f 32 → False) := fun t22 t26 t30 t32 => upper 30 22 26 32 (by decide) t30 t22 t26 t32
  have p1789 : (f 31 → f 32 → f 63 → f 64 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=30 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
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
  have p1824 : (f 28 → f 30 → f 32 → f 64 → False) := fun t28 t30 t32 t64 => upper 32 28 30 64 (by decide) t32 t28 t30 t64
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
  have p1964 : (f 2 → f 34 → f 38 → f 42 → False) := fun t2 t34 t38 t42 => upper 34 2 38 42 (by decide) t34 t2 t38 t42
  have p2011 : (f 35 → f 36 → f 39 → f 43 → False) := fun t35 t36 t39 t43 => upper 35 36 39 43 (by decide) t35 t36 t39 t43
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
  have p2128 : (f 140 → f 164 → False) := exclude 11 35 (by decide +kernel)
  have p2132 : (f 148 → f 164 → False) := exclude 19 35 (by decide +kernel)
  have p2133 : (f 150 → f 164 → False) := exclude 21 35 (by decide +kernel)
  have p2134 : (f 151 → f 164 → False) := exclude 22 35 (by decide +kernel)
  have p2138 : (f 160 → f 164 → False) := exclude 31 35 (by decide +kernel)
  have p2245 : (¬f 6 → ¬f 34 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False) := by
    intro n6 n34 n38 n40 n46 n54 n102 n166
    have r := n38
    change ∃ i, (z i).2.val=37 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n166 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n166 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (36 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (37 ^^^ q.val) = true →
            q.val=5 ∨ q.val=33 ∨ q.val=39 ∨ q.val=45 ∨ q.val=53 ∨ q.val=36 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n6 ⟨j,t,sj⟩).elim
        · exact (n34 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n54 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n102 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p2261 : (f 136 → f 166 → False) := exclude 7 37 (by decide +kernel)
  have p2263 : (f 140 → f 166 → False) := exclude 11 37 (by decide +kernel)
  have p2275 : (f 164 → f 166 → False) := exclude 35 37 (by decide +kernel)
  have p2360 : (f 36 → f 38 → f 40 → False) := fun t36 t38 t40 => upper 40 8 36 38 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t38
  have p2486 : (f 10 → f 41 → f 42 → f 46 → False) := fun t10 t41 t42 t46 => upper 42 10 41 46 (by decide) t42 t10 t41 t46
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
  have p2587 : (¬f 35 → ¬f 41 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False) := by
    intro n35 n41 n43 n44 n47 n59 n107 n171
    have r := n43
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n171 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n171 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (10 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (42 ^^^ q.val) = true →
            q.val=34 ∨ q.val=40 ∨ q.val=43 ∨ q.val=46 ∨ q.val=58 ∨ q.val=10 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n35 ⟨j,t,sj⟩).elim
        · exact (n41 ⟨j,t,sj⟩).elim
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
  have p2612 : (f 164 → f 171 → False) := exclude 35 42 (by decide +kernel)
  have p2619 : (f 12 → f 42 → f 43 → f 44 → False) := fun t12 t42 t43 t44 => upper 44 12 42 43 (by decide) t44 t12 t42 t43
  have p2620 : (f 42 → f 43 → f 44 → f 108 → False) := fun t42 t43 t44 t108 => upper 44 42 43 108 (by decide) t44 t42 t43 t108
  have p2626 : (f 12 → f 36 → f 43 → f 44 → False) := fun t12 t36 t43 t44 => upper 44 12 36 43 (by decide) t44 t12 t36 t43
  have p2636 : (f 12 → f 36 → f 42 → f 44 → False) := fun t12 t36 t42 t44 => upper 44 12 36 42 (by decide) t44 t12 t36 t42
  have p2637 : (f 36 → f 42 → f 44 → f 108 → False) := fun t36 t42 t44 t108 => upper 44 36 42 108 (by decide) t44 t36 t42 t108
  have p2844 : (f 39 → f 43 → f 47 → f 63 → False) := fun t39 t43 t47 t63 => upper 47 39 43 63 (by decide) t47 t39 t43 t63
  have p2848 : (f 43 → f 47 → f 63 → f 111 → False) := fun t43 t47 t63 t111 => upper 47 43 63 111 (by decide) t47 t43 t63 t111
  have p2957 : (f 50 → f 51 → False) := fun t50 t51 => upper 49 50 51 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t51 (alt 48 (by simp) (by decide))
  have p2961 : (f 50 → f 53 → False) := fun t50 t53 => upper 49 50 53 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t53 (alt 48 (by simp) (by decide))
  have p2964 : (f 50 → f 57 → False) := fun t50 t57 => upper 49 50 57 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t57 (alt 48 (by simp) (by decide))
  have p2971 : (f 51 → f 53 → False) := fun t51 t53 => upper 49 51 53 113 (by decide) (basePin 48 (by simp) (by decide)) t51 t53 (alt 48 (by simp) (by decide))
  have p2974 : (f 51 → f 57 → False) := fun t51 t57 => upper 49 51 57 113 (by decide) (basePin 48 (by simp) (by decide)) t51 t57 (alt 48 (by simp) (by decide))
  have p2980 : (f 53 → f 57 → False) := fun t53 t57 => upper 49 53 57 113 (by decide) (basePin 48 (by simp) (by decide)) t53 t57 (alt 48 (by simp) (by decide))
  have p3420 : (f 23 → f 39 → f 55 → f 63 → False) := fun t23 t39 t55 t63 => upper 55 23 39 63 (by decide) t55 t23 t39 t63
  have p3422 : (f 23 → f 55 → f 63 → f 119 → False) := fun t23 t55 t63 t119 => upper 55 23 63 119 (by decide) t55 t23 t63 t119
  have p3557 : (f 25 → f 57 → f 61 → False) := fun t25 t57 t61 => upper 57 25 49 61 (by decide) t57 t25 (basePin 48 (by simp) (by decide)) t61
  have p3708 : (f 27 → f 43 → f 59 → f 63 → False) := fun t27 t43 t59 t63 => upper 59 27 43 63 (by decide) t59 t27 t43 t63
  have p3709 : (f 43 → f 59 → f 63 → f 123 → False) := fun t43 t59 t63 t123 => upper 59 43 63 123 (by decide) t59 t43 t63 t123
  have p3849 : (f 45 → f 61 → f 63 → f 125 → False) := fun t45 t61 t63 t125 => upper 61 45 63 125 (by decide) t61 t45 t63 t125
  have p3850 : (f 29 → f 61 → f 63 → f 125 → False) := fun t29 t61 t63 t125 => upper 61 29 63 125 (by decide) t61 t29 t63 t125
  have p4009 : (¬f 31 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 61 → f 63 → ¬f 127 → ¬f 191 → False) := by
    intro n31 n47 n55 n59 n61 n63 n127 n191
    have r := n63
    change ∃ i, (z i).2.val=62 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n191 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n191 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (63 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (62 ^^^ q.val) = true →
            q.val=30 ∨ q.val=46 ∨ q.val=54 ∨ q.val=58 ∨ q.val=60 ∨ q.val=63 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n31 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n55 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        · exact (n61 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n127 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p4020 : (f 136 → f 191 → False) := exclude 7 62 (by decide +kernel)
  have p4022 : (f 140 → f 191 → False) := exclude 11 62 (by decide +kernel)
  have p4051 : (f 32 → f 62 → f 63 → f 64 → False) := fun t32 t62 t63 t64 => upper 64 32 62 63 (by decide) t64 t32 t62 t63
  have p4055 : (f 32 → f 60 → f 63 → f 64 → False) := fun t32 t60 t63 t64 => upper 64 32 60 63 (by decide) t64 t32 t60 t63
  have p4060 : (f 32 → f 48 → f 63 → f 64 → False) := fun t32 t48 t63 t64 => upper 64 32 48 63 (by decide) t64 t32 t48 t63
  have p4135 : (f 66 → f 97 → False) := fun t66 t97 => upper 65 1 66 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t66 t97
  have p4145 : (f 67 → f 97 → False) := fun t67 t97 => upper 65 1 67 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t97
  have p4310 : (f 68 → f 84 → f 100 → False) := fun t68 t84 t100 => upper 68 72 84 100 (by decide) t68 (alt 7 (by simp) (by decide)) t84 t100
  have p4440 : (f 71 → f 79 → f 103 → False) := fun t71 t79 t103 => upper 71 72 79 103 (by decide) t71 (alt 7 (by simp) (by decide)) t79 t103
  have p4442 : (f 71 → f 87 → f 103 → False) := fun t71 t87 t103 => upper 71 72 87 103 (by decide) t71 (alt 7 (by simp) (by decide)) t87 t103
  have p4482 : (f 70 → f 71 → False) := fun t70 t71 => upper 72 8 70 71 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t71
  have p4486 : (f 68 → f 71 → False) := fun t68 t71 => upper 72 8 68 71 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t71
  have p4489 : (f 71 → f 80 → False) := fun t71 t80 => upper 72 8 71 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t80
  have p4505 : (f 68 → f 80 → False) := fun t68 t80 => upper 72 8 68 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t80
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
  have p4614 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 76 → ¬f 78 → ¬f 106 → False) := by
    intro n10 n66 n73 n74 n76 n78 n106
    have r := n74
    change ∃ i, (z i).2.val=9 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (25 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (9 ^^^ q.val) = true →
            q.val=1 ∨ q.val=8 ∨ q.val=11 ∨ q.val=13 ∨ q.val=41 ∨ q.val=25 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n66 ⟨j,t,sj⟩).elim
        · exact (n73 ⟨j,t,sj⟩).elim
        · exact (n76 ⟨j,t,sj⟩).elim
        · exact (n78 ⟨j,t,sj⟩).elim
        · exact (n106 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n10 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p4663 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 76 → ¬f 79 → ¬f 91 → False) := by
    intro n11 n67 n73 n75 n76 n79 n91
    have r := n75
    change ∃ i, (z i).2.val=10 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (42 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (10 ^^^ q.val) = true →
            q.val=2 ∨ q.val=8 ∨ q.val=11 ∨ q.val=14 ∨ q.val=26 ∨ q.val=42 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n67 ⟨j,t,sj⟩).elim
        · exact (n73 ⟨j,t,sj⟩).elim
        · exact (n76 ⟨j,t,sj⟩).elim
        · exact (n79 ⟨j,t,sj⟩).elim
        · exact (n91 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n11 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p4729 : (f 78 → f 93 → False) := fun t78 t93 => upper 77 13 78 93 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t93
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
  have p4874 : (f 78 → f 80 → f 112 → False) := fun t78 t80 t112 => upper 80 72 78 112 (by decide) t80 (alt 7 (by simp) (by decide)) t78 t112
  have p4970 : (f 18 → f 82 → f 84 → f 90 → False) := fun t18 t82 t84 t90 => upper 82 18 84 90 (by decide) t82 t18 t84 t90
  have p4976 : (f 18 → f 82 → f 86 → f 90 → False) := fun t18 t82 t86 t90 => upper 82 18 86 90 (by decide) t82 t18 t86 t90
  have p5002 : (f 83 → f 84 → f 87 → f 91 → False) := fun t83 t84 t87 t91 => upper 83 84 87 91 (by decide) t83 t84 t87 t91
  have p5005 : (f 19 → f 83 → f 84 → f 87 → False) := fun t19 t83 t84 t87 => upper 83 19 84 87 (by decide) t83 t19 t84 t87
  have p5008 : (f 19 → f 83 → f 84 → f 91 → False) := fun t19 t83 t84 t91 => upper 83 19 84 91 (by decide) t83 t19 t84 t91
  have p5081 : (¬f 20 → ¬f 68 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False) := by
    intro n20 n68 n83 n84 n88 n92 n116
    have r := n84
    change ∃ i, (z i).2.val=19 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (17 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (19 ^^^ q.val) = true →
            q.val=3 ∨ q.val=18 ∨ q.val=23 ∨ q.val=27 ∨ q.val=51 ∨ q.val=17 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n68 ⟨j,t,sj⟩).elim
        · exact (n83 ⟨j,t,sj⟩).elim
        · exact (n88 ⟨j,t,sj⟩).elim
        · exact (n92 ⟨j,t,sj⟩).elim
        · exact (n116 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n20 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5084 : (¬f 20 → ¬f 82 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False) := by
    intro n20 n82 n83 n84 n88 n92 n116
    have r := n84
    change ∃ i, (z i).2.val=19 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (3 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (19 ^^^ q.val) = true →
            q.val=17 ∨ q.val=18 ∨ q.val=23 ∨ q.val=27 ∨ q.val=51 ∨ q.val=3 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n82 ⟨j,t,sj⟩).elim
        · exact (n83 ⟨j,t,sj⟩).elim
        · exact (n88 ⟨j,t,sj⟩).elim
        · exact (n92 ⟨j,t,sj⟩).elim
        · exact (n116 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n20 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5271 : (f 89 → f 90 → f 91 → f 93 → False) := fun t89 t90 t91 t93 => upper 89 90 91 93 (by decide) t89 t90 t91 t93
  have p5354 : (¬f 26 → ¬f 74 → ¬f 82 → f 90 → ¬f 92 → ¬f 94 → ¬f 122 → False) := by
    intro n26 n74 n82 n90 n92 n94 n122
    have r := n90
    change ∃ i, (z i).2.val=25 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (24 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (25 ^^^ q.val) = true →
            q.val=9 ∨ q.val=17 ∨ q.val=27 ∨ q.val=29 ∨ q.val=57 ∨ q.val=24 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n74 ⟨j,t,sj⟩).elim
        · exact (n82 ⟨j,t,sj⟩).elim
        · exact (n92 ⟨j,t,sj⟩).elim
        · exact (n94 ⟨j,t,sj⟩).elim
        · exact (n122 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n26 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5357 : (¬f 26 → ¬f 74 → ¬f 89 → f 90 → ¬f 92 → ¬f 94 → ¬f 122 → False) := by
    intro n26 n74 n89 n90 n92 n94 n122
    have r := n90
    change ∃ i, (z i).2.val=25 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (17 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (25 ^^^ q.val) = true →
            q.val=9 ∨ q.val=24 ∨ q.val=27 ∨ q.val=29 ∨ q.val=57 ∨ q.val=17 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n74 ⟨j,t,sj⟩).elim
        · exact (n89 ⟨j,t,sj⟩).elim
        · exact (n92 ⟨j,t,sj⟩).elim
        · exact (n94 ⟨j,t,sj⟩).elim
        · exact (n122 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n26 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5412 : (f 90 → f 91 → f 92 → f 124 → False) := fun t90 t91 t92 t124 => upper 92 90 91 124 (by decide) t92 t90 t91 t124
  have p5429 : (f 84 → f 90 → f 92 → f 124 → False) := fun t84 t90 t92 t124 => upper 92 84 90 124 (by decide) t92 t84 t90 t124
  have p5504 : (f 90 → f 93 → f 94 → f 126 → False) := fun t90 t93 t94 t126 => upper 94 90 93 126 (by decide) t94 t90 t93 t126
  have p5525 : (f 78 → f 90 → f 94 → f 126 → False) := fun t78 t90 t94 t126 => upper 94 78 90 126 (by decide) t94 t78 t90 t126
  have p5527 : (f 30 → f 90 → f 94 → f 126 → False) := fun t30 t90 t94 t126 => upper 94 30 90 126 (by decide) t94 t30 t90 t126
  have p5637 : (f 97 → f 98 → False) := fun t97 t98 => upper 97 65 98 113 (by decide) t97 (alt 0 (by simp) (by decide)) t98 (alt 48 (by simp) (by decide))
  have p5647 : (f 97 → f 99 → False) := fun t97 t99 => upper 97 65 99 113 (by decide) t97 (alt 0 (by simp) (by decide)) t99 (alt 48 (by simp) (by decide))
  have p5653 : (f 97 → f 101 → False) := fun t97 t101 => upper 97 65 101 113 (by decide) t97 (alt 0 (by simp) (by decide)) t101 (alt 48 (by simp) (by decide))
  have p5656 : (f 97 → f 105 → False) := fun t97 t105 => upper 97 65 105 113 (by decide) t97 (alt 0 (by simp) (by decide)) t105 (alt 48 (by simp) (by decide))
  have p5659 : (f 33 → f 97 → False) := fun t33 t97 => upper 97 33 65 113 (by decide) t97 t33 (alt 0 (by simp) (by decide)) (alt 48 (by simp) (by decide))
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
  have p5949 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 119 → False) := by
    intro n39 n71 n99 n101 n103 n104 n119
    have r := n103
    change ∃ i, (z i).2.val=38 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (46 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (38 ^^^ q.val) = true →
            q.val=6 ∨ q.val=34 ∨ q.val=36 ∨ q.val=39 ∨ q.val=54 ∨ q.val=46 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n71 ⟨j,t,sj⟩).elim
        · exact (n99 ⟨j,t,sj⟩).elim
        · exact (n101 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
        · exact (n119 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n39 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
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
  have p6131 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → False) := by
    intro n43 n75 n99 n105 n107 n108 n111
    have r := n107
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (58 : Fin 64)) := by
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
  have p6143 : (f 107 → f 108 → f 112 → f 124 → False) := fun t107 t108 t112 t124 => upper 108 107 112 124 (by decide) t108 t107 t112 t124
  have p6150 : (f 44 → f 107 → f 108 → f 124 → False) := fun t44 t107 t108 t124 => upper 108 44 107 124 (by decide) t108 t44 t107 t124
  have p6153 : (f 106 → f 108 → f 112 → f 124 → False) := fun t106 t108 t112 t124 => upper 108 106 112 124 (by decide) t108 t106 t112 t124
  have p6162 : (f 100 → f 108 → f 112 → f 124 → False) := fun t100 t108 t112 t124 => upper 108 100 112 124 (by decide) t108 t100 t112 t124
  have p6169 : (f 44 → f 100 → f 108 → f 124 → False) := fun t44 t100 t108 t124 => upper 108 44 100 124 (by decide) t108 t44 t100 t124
  have p6192 : (f 109 → f 110 → f 125 → False) := fun t109 t110 t125 => upper 109 77 110 125 (by decide) t109 (alt 12 (by simp) (by decide)) t110 t125
  have p6202 : (f 109 → f 111 → f 125 → False) := fun t109 t111 t125 => upper 109 77 111 125 (by decide) t109 (alt 12 (by simp) (by decide)) t111 t125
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
  have p6238 : (f 46 → f 109 → f 110 → f 126 → False) := fun t46 t109 t110 t126 => upper 110 46 109 126 (by decide) t110 t46 t109 t126
  have p6244 : (f 102 → f 110 → f 112 → f 126 → False) := fun t102 t110 t112 t126 => upper 110 102 112 126 (by decide) t110 t102 t112 t126
  have p6247 : (f 78 → f 110 → f 112 → f 126 → False) := fun t78 t110 t112 t126 => upper 110 78 112 126 (by decide) t110 t78 t112 t126
  have p6248 : (f 46 → f 110 → f 112 → f 126 → False) := fun t46 t110 t112 t126 => upper 110 46 112 126 (by decide) t110 t46 t112 t126
  have p6268 : (f 107 → f 109 → f 111 → f 112 → False) := fun t107 t109 t111 t112 => upper 111 107 109 112 (by decide) t111 t107 t109 t112
  have p6269 : (f 103 → f 109 → f 111 → f 112 → False) := fun t103 t109 t111 t112 => upper 111 103 109 112 (by decide) t111 t103 t109 t112
  have p6273 : (f 103 → f 107 → f 111 → f 112 → False) := fun t103 t107 t111 t112 => upper 111 103 107 112 (by decide) t111 t103 t107 t112
  have p6275 : (f 79 → f 107 → f 111 → f 112 → False) := fun t79 t107 t111 t112 => upper 111 79 107 112 (by decide) t111 t79 t107 t112
  have p6276 : (f 47 → f 107 → f 111 → f 112 → False) := fun t47 t107 t111 t112 => upper 111 47 107 112 (by decide) t111 t47 t107 t112
  have p6278 : (f 79 → f 103 → f 111 → f 112 → False) := fun t79 t103 t111 t112 => upper 111 79 103 112 (by decide) t111 t79 t103 t112
  have p6303 : (¬f 47 → ¬f 79 → ¬f 103 → ¬f 107 → ¬f 109 → f 111 → ¬f 127 → False) := by
    intro n47 n79 n103 n107 n109 n111 n127
    have r := n111
    change ∃ i, (z i).2.val=46 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (47 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (46 ^^^ q.val) = true →
            q.val=14 ∨ q.val=38 ∨ q.val=42 ∨ q.val=44 ∨ q.val=62 ∨ q.val=47 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n79 ⟨j,t,sj⟩).elim
        · exact (n103 ⟨j,t,sj⟩).elim
        · exact (n107 ⟨j,t,sj⟩).elim
        · exact (n109 ⟨j,t,sj⟩).elim
        · exact (n127 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n47 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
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
  have p6376 : (f 97 → f 115 → False) := fun t97 t115 => upper 113 49 97 115 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t115
  have p6382 : (f 97 → f 117 → False) := fun t97 t117 => upper 113 49 97 117 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t117
  have p6385 : (f 97 → f 121 → False) := fun t97 t121 => upper 113 49 97 121 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t121
  have p6516 : (f 100 → f 116 → f 120 → f 124 → False) := fun t100 t116 t120 t124 => upper 116 100 120 124 (by decide) t116 t100 t120 t124
  have p6517 : (f 84 → f 116 → f 120 → f 124 → False) := fun t84 t116 t120 t124 => upper 116 84 120 124 (by decide) t116 t84 t120 t124
  have p6518 : (f 52 → f 116 → f 120 → f 124 → False) := fun t52 t116 t120 t124 => upper 116 52 120 124 (by decide) t116 t52 t120 t124
  have p6522 : (f 84 → f 100 → f 116 → f 124 → False) := fun t84 t100 t116 t124 => upper 116 84 100 124 (by decide) t116 t84 t100 t124
  have p6598 : (f 102 → f 118 → f 120 → f 126 → False) := fun t102 t118 t120 t126 => upper 118 102 120 126 (by decide) t118 t102 t120 t126
  have p6599 : (f 86 → f 118 → f 120 → f 126 → False) := fun t86 t118 t120 t126 => upper 118 86 120 126 (by decide) t118 t86 t120 t126
  have p6600 : (f 54 → f 118 → f 120 → f 126 → False) := fun t54 t118 t120 t126 => upper 118 54 120 126 (by decide) t118 t54 t120 t126
  have p6634 : (f 87 → f 103 → f 119 → f 120 → False) := fun t87 t103 t119 t120 => upper 119 87 103 120 (by decide) t119 t87 t103 t120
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
  have p6769 : (f 90 → f 122 → f 124 → f 126 → False) := fun t90 t122 t124 t126 => upper 122 90 124 126 (by decide) t122 t90 t124 t126
  have p6807 : (f 91 → f 107 → f 123 → f 124 → False) := fun t91 t107 t123 t124 => upper 123 91 107 124 (by decide) t123 t91 t107 t124
  have p6808 : (f 59 → f 107 → f 123 → f 124 → False) := fun t59 t107 t123 t124 => upper 123 59 107 124 (by decide) t123 t59 t107 t124
  have p6830 : (¬f 59 → ¬f 91 → ¬f 107 → ¬f 115 → ¬f 121 → f 123 → ¬f 127 → False) := by
    intro n59 n91 n107 n115 n121 n123 n127
    have r := n123
    change ∃ i, (z i).2.val=58 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (59 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (58 ^^^ q.val) = true →
            q.val=26 ∨ q.val=42 ∨ q.val=50 ∨ q.val=56 ∨ q.val=62 ∨ q.val=59 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n91 ⟨j,t,sj⟩).elim
        · exact (n107 ⟨j,t,sj⟩).elim
        · exact (n115 ⟨j,t,sj⟩).elim
        · exact (n121 ⟨j,t,sj⟩).elim
        · exact (n127 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n59 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6848 : (f 92 → f 116 → f 123 → f 124 → False) := fun t92 t116 t123 t124 => upper 124 92 116 123 (by decide) t124 t92 t116 t123
  have p6873 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → f 124 → ¬f 128 → False) := by
    intro n60 n92 n108 n116 n122 n124 n128
    have r := n124
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (58 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (59 ^^^ q.val) = true →
            q.val=27 ∨ q.val=43 ∨ q.val=51 ∨ q.val=57 ∨ q.val=63 ∨ q.val=58 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n92 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        · exact (n116 ⟨j,t,sj⟩).elim
        · exact (n122 ⟨j,t,sj⟩).elim
        · exact (n128 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n60 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6874 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 123 → f 124 → ¬f 128 → False) := by
    intro n60 n92 n108 n116 n123 n124 n128
    have r := n124
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (57 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (59 ^^^ q.val) = true →
            q.val=27 ∨ q.val=43 ∨ q.val=51 ∨ q.val=58 ∨ q.val=63 ∨ q.val=57 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n92 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        · exact (n116 ⟨j,t,sj⟩).elim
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
  have p6877 : (¬f 60 → ¬f 92 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False) := by
    intro n60 n92 n116 n122 n123 n124 n128
    have r := n124
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (43 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (59 ^^^ q.val) = true →
            q.val=27 ∨ q.val=51 ∨ q.val=57 ∨ q.val=58 ∨ q.val=63 ∨ q.val=43 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n92 ⟨j,t,sj⟩).elim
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
  have p6893 : (f 61 → f 109 → f 125 → f 126 → False) := fun t61 t109 t125 t126 => upper 125 61 109 126 (by decide) t125 t61 t109 t126
  have p6894 : (f 61 → f 93 → f 125 → f 126 → False) := fun t61 t93 t125 t126 => upper 125 61 93 126 (by decide) t125 t61 t93 t126
  have p6915 : (¬f 61 → ¬f 93 → ¬f 109 → ¬f 117 → ¬f 121 → f 125 → ¬f 127 → False) := by
    intro n61 n93 n109 n117 n121 n125 n127
    have r := n125
    change ∃ i, (z i).2.val=60 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (61 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (60 ^^^ q.val) = true →
            q.val=28 ∨ q.val=44 ∨ q.val=52 ∨ q.val=56 ∨ q.val=62 ∨ q.val=61 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n93 ⟨j,t,sj⟩).elim
        · exact (n109 ⟨j,t,sj⟩).elim
        · exact (n117 ⟨j,t,sj⟩).elim
        · exact (n121 ⟨j,t,sj⟩).elim
        · exact (n127 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n61 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6933 : (f 94 → f 118 → f 125 → f 126 → False) := fun t94 t118 t125 t126 => upper 126 94 118 125 (by decide) t126 t94 t118 t125
  have p6961 : (¬f 62 → ¬f 94 → ¬f 110 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False) := by
    intro n62 n94 n110 n122 n125 n126 n128
    have r := n126
    change ∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (53 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (61 ^^^ q.val) = true →
            q.val=29 ∨ q.val=45 ∨ q.val=57 ∨ q.val=60 ∨ q.val=63 ∨ q.val=53 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n94 ⟨j,t,sj⟩).elim
        · exact (n110 ⟨j,t,sj⟩).elim
        · exact (n122 ⟨j,t,sj⟩).elim
        · exact (n125 ⟨j,t,sj⟩).elim
        · exact (n128 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n62 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p7023 : (f 112 → f 124 → f 126 → f 128 → False) := fun t112 t124 t126 t128 => upper 128 112 124 126 (by decide) t128 t112 t124 t126
  have p12763 : (f 25 → f 36 → f 43 → f 89 → f 100 → f 107 → False) := triple 24 35 42 (by decide +kernel)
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
  have p17328 : (¬f 36 → ¬f 43 → ¬f 100 → ¬f 107 → False) := pair 35 42 (by decide +kernel)
  have p18043 : (¬f 2 → ¬f 66 → ¬(1 ∉ w) → False) := fun a b n => n (absent 1 (by decide) a b)
  have p18045 : (1 ∉ w) → ¬c 1 1 → False := fun u h => h (advance 0 0 (by decide) u (Nat.zero_le _))
  have p18064 : (¬f 3 → ¬f 67 → ¬(2 ∉ w) → False) := fun a b n => n (absent 2 (by decide) a b)
  have p18065 : (c 1 1 → ¬c 2 1 → False) := fun u h => h (stay 1 1 (by decide) u)
  have p18066 : ((2 ∉ w) → ¬c 2 1 → False) := fun u h => h (advance 1 0 (by decide) u (Nat.zero_le _))
  have p18068 : ((2 ∉ w) → c 1 1 → ¬c 2 2 → False) := fun m u h => h (advance 1 1 (by decide) m u)
  have p18085 : (¬f 5 → ¬f 69 → ¬(4 ∉ w) → False) := fun a b n => n (absent 4 (by decide) a b)
  have p18089 : ((4 ∉ w) → c 2 1 → ¬c 3 2 → False) := fun m u h => h (advance 2 1 (by decide) m u)
  have p18091 : ((4 ∉ w) → c 2 2 → ¬c 3 3 → False) := fun m u h => h (advance 2 2 (by decide) m u)
  have p18109 : (c 3 2 → ¬c 4 2 → False) := fun u h => h (stay 3 2 (by decide) u)
  have p18111 : (c 3 3 → ¬c 4 3 → False) := fun u h => h (stay 3 3 (by decide) u)
  have p18127 : (¬f 9 → ¬f 73 → ¬(8 ∉ w) → False) := fun a b n => n (absent 8 (by decide) a b)
  have p18133 : ((8 ∉ w) → c 4 2 → ¬c 5 3 → False) := fun m u h => h (advance 4 2 (by decide) m u)
  have p18135 : ((8 ∉ w) → c 4 3 → ¬c 5 4 → False) := fun m u h => h (advance 4 3 (by decide) m u)
  have p18153 : (c 5 3 → ¬c 6 3 → False) := fun u h => h (stay 5 3 (by decide) u)
  have p18155 : (c 5 4 → ¬c 6 4 → False) := fun u h => h (stay 5 4 (by decide) u)
  have p18169 : (¬f 14 → ¬f 78 → ¬(13 ∉ w) → False) := fun a b n => n (absent 13 (by decide) a b)
  have p18174 : (c 6 3 → ¬c 7 3 → False) := fun u h => h (stay 6 3 (by decide) u)
  have p18179 : ((13 ∉ w) → c 6 4 → ¬c 7 5 → False) := fun m u h => h (advance 6 4 (by decide) m u)
  have p18190 : (¬f 15 → ¬f 79 → ¬(14 ∉ w) → False) := fun a b n => n (absent 14 (by decide) a b)
  have p18198 : ((14 ∉ w) → c 7 3 → ¬c 8 4 → False) := fun m u h => h (advance 7 3 (by decide) m u)
  have p18202 : ((14 ∉ w) → c 7 5 → ¬c 8 6 → False) := fun m u h => h (advance 7 5 (by decide) m u)
  have p18211 : (¬f 17 → ¬f 81 → ¬(16 ∉ w) → False) := fun a b n => n (absent 16 (by decide) a b)
  have p18221 : ((16 ∉ w) → c 8 4 → ¬c 9 5 → False) := fun m u h => h (advance 8 4 (by decide) m u)
  have p18225 : ((16 ∉ w) → c 8 6 → ¬c 9 7 → False) := fun m u h => h (advance 8 6 (by decide) m u)
  have p18241 : (c 9 5 → ¬c 10 5 → False) := fun u h => h (stay 9 5 (by decide) u)
  have p18245 : (c 9 7 → ¬c 10 7 → False) := fun u h => h (stay 9 7 (by decide) u)
  have p18262 : (c 10 5 → ¬c 11 5 → False) := fun u h => h (stay 10 5 (by decide) u)
  have p18266 : (c 10 7 → ¬c 11 7 → False) := fun u h => h (stay 10 7 (by decide) u)
  have p18283 : (c 11 5 → ¬c 12 5 → False) := fun u h => h (stay 11 5 (by decide) u)
  have p18287 : (c 11 7 → ¬c 12 7 → False) := fun u h => h (stay 11 7 (by decide) u)
  have p18304 : (c 12 5 → ¬c 13 5 → False) := fun u h => h (stay 12 5 (by decide) u)
  have p18308 : (c 12 7 → ¬c 13 7 → False) := fun u h => h (stay 12 7 (by decide) u)
  have p18325 : (c 13 5 → ¬c 14 5 → False) := fun u h => h (stay 13 5 (by decide) u)
  have p18329 : (c 13 7 → ¬c 14 7 → False) := fun u h => h (stay 13 7 (by decide) u)
  have p18337 : (¬f 29 → ¬f 93 → ¬(28 ∉ w) → False) := fun a b n => n (absent 28 (by decide) a b)
  have p18349 : ((28 ∉ w) → c 14 5 → ¬c 15 6 → False) := fun m u h => h (advance 14 5 (by decide) m u)
  have p18350 : (c 14 7 → ¬c 15 7 → False) := fun u h => h (stay 14 7 (by decide) u)
  have p18369 : (c 15 6 → ¬c 16 6 → False) := fun u h => h (stay 15 6 (by decide) u)
  have p18371 : (c 15 7 → ¬c 16 7 → False) := fun u h => h (stay 15 7 (by decide) u)
  have p18390 : (c 16 6 → ¬c 17 6 → False) := fun u h => h (stay 16 6 (by decide) u)
  have p18392 : (c 16 7 → ¬c 17 7 → False) := fun u h => h (stay 16 7 (by decide) u)
  have p18411 : (c 17 6 → ¬c 18 6 → False) := fun u h => h (stay 17 6 (by decide) u)
  have p18413 : (c 17 7 → ¬c 18 7 → False) := fun u h => h (stay 17 7 (by decide) u)
  have p18432 : (c 18 6 → ¬c 19 6 → False) := fun u h => h (stay 18 6 (by decide) u)
  have p18434 : (c 18 7 → ¬c 19 7 → False) := fun u h => h (stay 18 7 (by decide) u)
  have p18453 : (c 19 6 → ¬c 20 6 → False) := fun u h => h (stay 19 6 (by decide) u)
  have p18455 : (c 19 7 → ¬c 20 7 → False) := fun u h => h (stay 19 7 (by decide) u)
  have p18474 : (c 20 6 → ¬c 21 6 → False) := fun u h => h (stay 20 6 (by decide) u)
  have p18476 : (c 20 7 → ¬c 21 7 → False) := fun u h => h (stay 20 7 (by decide) u)
  have p18495 : (c 21 6 → ¬c 22 6 → False) := fun u h => h (stay 21 6 (by decide) u)
  have p18497 : (c 21 7 → ¬c 22 7 → False) := fun u h => h (stay 21 7 (by decide) u)
  have p18505 : (¬f 45 → ¬f 109 → ¬(44 ∉ w) → False) := fun a b n => n (absent 44 (by decide) a b)
  have p18518 : (c 22 7 → ¬c 23 7 → False) := fun u h => h (stay 22 7 (by decide) u)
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
  have p602044 : (¬f 4 → f 12 → ¬f 16 → f 32 → f 42 → ¬f 56 → f 63 → f 64 → ¬f 76 → ¬f 88 → ¬f 96 → f 97 → f 112 → f 124 → f 126 → ¬f 127 → False) := by
    intro h4 h12 h16 h32 h42 h56 h63 h64 h76 h88 h96 h97 h112 h124 h126 h127
    have h31 : ¬f 31 := fun tmp => p1789 tmp h32 h63 h64
    have h62 : ¬f 62 := fun tmp => p4051 h32 tmp h63 h64
    have h60 : ¬f 60 := fun tmp => p4055 h32 tmp h63 h64
    have h48 : ¬f 48 := fun tmp => p4060 h32 tmp h63 h64
    have h66 : ¬f 66 := fun tmp => p4135 tmp h97
    have h67 : ¬f 67 := fun tmp => p4145 tmp h97
    have h98 : ¬f 98 := fun tmp => p5637 h97 tmp
    have h99 : ¬f 99 := fun tmp => p5647 h97 tmp
    have h101 : ¬f 101 := fun tmp => p5653 h97 tmp
    have h105 : ¬f 105 := fun tmp => p5656 h97 tmp
    have h33 : ¬f 33 := fun tmp => p5659 tmp h97
    have h114 : ¬f 114 := fun tmp => p6366 h97 tmp
    have h115 : ¬f 115 := fun tmp => p6376 h97 tmp
    have h117 : ¬f 117 := fun tmp => p6382 h97 tmp
    have h121 : ¬f 121 := fun tmp => p6385 h97 tmp
    have h128 : ¬f 128 := fun tmp => p7023 h112 h124 h126 tmp
    have h5 : ¬f 5 := fun tmp => p17074 tmp h97
    have h69 : ¬f 69 := fun tmp => p17076 tmp h97
    have h9 : ¬f 9 := fun tmp => p17139 tmp h97
    have h73 : ¬f 73 := fun tmp => p17141 tmp h97
    have h17 : ¬f 17 := fun tmp => p17195 tmp h97
    have h81 : ¬f 81 := fun tmp => p17197 tmp h97
    have h120 : f 120 := Classical.byContradiction (fun tmp => p17318 h56 h97 tmp)
    have h261 : (4 ∉ w) := Classical.byContradiction (fun tmp => p18085 h5 h69 tmp)
    have h265 : (8 ∉ w) := Classical.byContradiction (fun tmp => p18127 h9 h73 tmp)
    have h273 : (16 ∉ w) := Classical.byContradiction (fun tmp => p18211 h17 h81 tmp)
    have h980 : ¬c 32 10 := fun tmp => p18715 tmp
    have h104 : ¬f 104 := fun tmp => p5987 tmp h112 h120
    have h970 : ¬c 31 10 := fun tmp => p18713 tmp h980
    have h960 : ¬c 30 10 := fun tmp => p18692 tmp h970
    have h950 : ¬c 29 10 := fun tmp => p18671 tmp h960
    have h940 : ¬c 28 10 := fun tmp => p18650 tmp h950
    have h930 : ¬c 27 10 := fun tmp => p18629 tmp h940
    have q13 : f 2 → f 3 → False := fun u2 u3 => p13 u2 u3
    have q50 : ¬f 2 → ¬f 3 → ¬f 129 → False := fun u2 u3 u129 => p50 u2 u3 h5 h9 h17 h33 u129
    have q107 : f 2 → ¬f 6 → ¬f 10 → ¬f 18 → ¬f 34 → ¬f 130 → False := fun u2 u6 u10 u18 u34 u130 => p107 u2 h4 u6 u10 u18 u34 h66 u130
    have q321 : f 6 → f 22 → f 38 → False := fun u6 u22 u38 => p321 u6 u22 u38
    have q360 : f 3 → f 7 → f 39 → False := fun u3 u7 u39 => p360 u3 u7 u39
    have q362 : f 7 → f 15 → f 23 → False := fun u7 u15 u23 => p362 u7 u15 u23
    have q365 : f 7 → f 23 → f 39 → False := fun u7 u23 u39 => p365 u7 u23 u39
    have q449 : ¬f 6 → ¬f 7 → ¬f 24 → ¬f 40 → ¬f 136 → False := fun u6 u7 u24 u40 u136 => p449 h4 u6 u7 h16 u24 u40 u136
    have q537 : f 10 → f 14 → False := fun u10 u14 => p537 u10 h12 u14 h42
    have q540 : f 2 → f 10 → False := fun u2 u10 => p540 u2 u10 h12 h42
    have q542 : f 10 → f 26 → False := fun u10 u26 => p542 u10 h12 u26 h42
    have q544 : f 10 → f 74 → False := fun u10 u74 => p544 u10 h12 h42 u74
    have q582 : f 11 → f 15 → f 27 → False := fun u11 u15 u27 => p582 u11 h12 u15 u27
    have q583 : f 11 → f 15 → f 43 → False := fun u11 u15 u43 => p583 u11 h12 u15 u43
    have q585 : f 3 → f 11 → f 27 → False := fun u3 u11 u27 => p585 u3 u11 h12 u27
    have q588 : f 11 → f 27 → f 43 → False := fun u11 u27 u43 => p588 u11 h12 u27 u43
    have q589 : f 11 → f 27 → f 75 → False := fun u11 u27 u75 => p589 u11 h12 u27 u75
    have q668 : ¬f 10 → ¬f 28 → ¬f 44 → ¬f 140 → False := fun u10 u28 u44 u140 => p668 h4 u10 h12 h16 u28 u44 h76 u140
    have q669 : ¬f 11 → ¬f 28 → ¬f 44 → ¬f 140 → False := fun u11 u28 u44 u140 => p669 h4 u11 h12 h16 u28 u44 h76 u140
    have q670 : ¬f 10 → ¬f 11 → ¬f 28 → ¬f 44 → ¬f 140 → False := fun u10 u11 u28 u44 u140 => p670 h4 u10 u11 h12 u28 u44 h76 u140
    have q681 : f 130 → f 140 → False := fun u130 u140 => p681 u130 u140
    have q684 : f 136 → f 140 → False := fun u136 u140 => p684 u136 u140
    have q737 : f 45 → f 109 → False := fun u45 u109 => p737 u45 u109
    have q834 : ¬f 7 → ¬f 11 → f 15 → ¬f 47 → ¬f 79 → ¬f 143 → False := fun u7 u11 u15 u47 u79 u143 => p834 u7 u11 u15 h16 h31 u47 u79 u143
    have q849 : f 136 → f 143 → False := fun u136 u143 => p849 u136 u143
    have q986 : f 2 → f 18 → f 20 → f 22 → False := fun u2 u18 u20 u22 => p986 u2 u18 u20 u22
    have q988 : f 18 → f 20 → f 22 → f 82 → False := fun u18 u20 u22 u82 => p988 u18 u20 u22 u82
    have q1035 : f 19 → f 20 → f 23 → f 27 → False := fun u19 u20 u23 u27 => p1035 u19 u20 u23 u27
    have q1057 : f 19 → f 23 → f 27 → f 83 → False := fun u19 u23 u27 u83 => p1057 u19 u23 u27 u83
    have q1126 : ¬f 18 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False := fun u18 u20 u24 u28 u52 u84 u148 => p1126 h4 u18 u20 u24 u28 u52 u84 u148
    have q1245 : ¬f 6 → ¬f 18 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False := fun u6 u18 u22 u24 u30 u54 u86 u150 => p1245 u6 u18 u22 u24 u30 u54 u86 u150
    have q1304 : ¬f 7 → ¬f 19 → f 23 → ¬f 24 → ¬f 55 → ¬f 87 → ¬f 151 → False := fun u7 u19 u23 u24 u55 u87 u151 => p1304 u7 u19 u23 u24 h31 u55 u87 u151
    have q1336 : f 23 → f 24 → False := fun u23 u24 => p1336 u23 u24 h32
    have q1346 : f 22 → f 24 → False := fun u22 u24 => p1346 u22 u24 h32
    have q1352 : f 20 → f 24 → False := fun u20 u24 => p1352 u20 u24 h32
    have q1419 : f 25 → ¬f 26 → ¬f 29 → ¬f 57 → ¬f 89 → ¬f 153 → False := fun u25 u26 u29 u57 u89 u153 => p1419 h9 h17 u25 u26 u29 u57 u89 u153
    have q1435 : f 129 → f 153 → False := fun u129 u153 => p1435 u129 u153
    have q1543 : ¬f 11 → ¬f 19 → f 27 → ¬f 28 → ¬f 59 → ¬f 91 → ¬f 155 → False := fun u11 u19 u27 u28 u59 u91 u155 => p1543 u11 u19 u27 u28 h31 u59 u91 u155
    have q1545 : ¬f 11 → ¬f 25 → f 27 → ¬f 28 → ¬f 59 → ¬f 91 → ¬f 155 → False := fun u11 u25 u27 u28 u59 u91 u155 => p1545 u11 u25 u27 u28 h31 u59 u91 u155
    have q1560 : f 140 → f 155 → False := fun u140 u155 => p1560 u140 u155
    have q1574 : f 27 → f 28 → False := fun u27 u28 => p1574 h12 u27 u28 h32
    have q1584 : f 26 → f 28 → False := fun u26 u28 => p1584 h12 u26 u28 h32
    have q1593 : f 20 → f 28 → False := fun u20 u28 => p1593 h12 u20 u28 h32
    have q1597 : f 28 → f 92 → False := fun u28 u92 => p1597 h12 u28 h32 u92
    have q1632 : f 25 → f 29 → f 30 → False := fun u25 u29 u30 => p1632 u25 u29 u30
    have q1703 : f 22 → f 26 → f 30 → False := fun u22 u26 u30 => p1703 u22 u26 u30 h32
    have q1824 : f 28 → f 30 → False := fun u28 u30 => p1824 u28 u30 h32 h64
    have q1847 : ¬f 24 → ¬f 28 → ¬f 30 → ¬f 160 → False := fun u24 u28 u30 u160 => p1847 h16 u24 u28 u30 h31 h32 h96 u160
    have q1855 : f 140 → f 160 → False := fun u140 u160 => p1855 u140 u160
    have q1953 : f 34 → f 36 → f 38 → False := fun u34 u36 u38 => p1953 u34 u36 u38 h42
    have q1964 : f 2 → f 34 → f 38 → False := fun u2 u34 u38 => p1964 u2 u34 u38 h42
    have q2011 : f 35 → f 36 → f 39 → f 43 → False := fun u35 u36 u39 u43 => p2011 u35 u36 u39 u43
    have q2110 : ¬f 34 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False := fun u34 u36 u40 u44 u52 u100 u164 => p2110 h4 u34 u36 u40 u44 u52 u100 u164
    have q2114 : ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 100 → ¬f 164 → False := fun u34 u35 u36 u40 u44 u100 u164 => p2114 h4 u34 u35 u36 u40 u44 u100 u164
    have q2128 : f 140 → f 164 → False := fun u140 u164 => p2128 u140 u164
    have q2132 : f 148 → f 164 → False := fun u148 u164 => p2132 u148 u164
    have q2133 : f 150 → f 164 → False := fun u150 u164 => p2133 u150 u164
    have q2134 : f 151 → f 164 → False := fun u151 u164 => p2134 u151 u164
    have q2138 : f 160 → f 164 → False := fun u160 u164 => p2138 u160 u164
    have q2245 : ¬f 6 → ¬f 34 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False := fun u6 u34 u38 u40 u46 u54 u102 u166 => p2245 u6 u34 u38 u40 u46 u54 u102 u166
    have q2261 : f 136 → f 166 → False := fun u136 u166 => p2261 u136 u166
    have q2263 : f 140 → f 166 → False := fun u140 u166 => p2263 u140 u166
    have q2275 : f 164 → f 166 → False := fun u164 u166 => p2275 u164 u166
    have q2360 : f 36 → f 38 → f 40 → False := fun u36 u38 u40 => p2360 u36 u38 u40
    have q2486 : f 10 → f 41 → f 46 → False := fun u10 u41 u46 => p2486 u10 u41 h42 u46
    have q2583 : ¬f 11 → ¬f 35 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False := fun u11 u35 u43 u44 u47 u59 u107 u171 => p2583 u11 u35 u43 u44 u47 u59 u107 u171
    have q2587 : ¬f 35 → ¬f 41 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False := fun u35 u41 u43 u44 u47 u59 u107 u171 => p2587 u35 u41 u43 u44 u47 u59 u107 u171
    have q2600 : f 140 → f 171 → False := fun u140 u171 => p2600 u140 u171
    have q2612 : f 164 → f 171 → False := fun u164 u171 => p2612 u164 u171
    have q2619 : f 43 → f 44 → False := fun u43 u44 => p2619 h12 h42 u43 u44
    have q2620 : f 43 → f 44 → f 108 → False := fun u43 u44 u108 => p2620 h42 u43 u44 u108
    have q2626 : f 36 → f 43 → f 44 → False := fun u36 u43 u44 => p2626 h12 u36 u43 u44
    have q2636 : f 36 → f 44 → False := fun u36 u44 => p2636 h12 u36 h42 u44
    have q2637 : f 36 → f 44 → f 108 → False := fun u36 u44 u108 => p2637 u36 h42 u44 u108
    have q2844 : f 39 → f 43 → f 47 → False := fun u39 u43 u47 => p2844 u39 u43 u47 h63
    have q2848 : f 43 → f 47 → f 111 → False := fun u43 u47 u111 => p2848 u43 u47 h63 u111
    have q2957 : f 50 → f 51 → False := fun u50 u51 => p2957 u50 u51
    have q2961 : f 50 → f 53 → False := fun u50 u53 => p2961 u50 u53
    have q2964 : f 50 → f 57 → False := fun u50 u57 => p2964 u50 u57
    have q2971 : f 51 → f 53 → False := fun u51 u53 => p2971 u51 u53
    have q2974 : f 51 → f 57 → False := fun u51 u57 => p2974 u51 u57
    have q2980 : f 53 → f 57 → False := fun u53 u57 => p2980 u53 u57
    have q3420 : f 23 → f 39 → f 55 → False := fun u23 u39 u55 => p3420 u23 u39 u55 h63
    have q3422 : f 23 → f 55 → f 119 → False := fun u23 u55 u119 => p3422 u23 u55 h63 u119
    have q3557 : f 25 → f 57 → f 61 → False := fun u25 u57 u61 => p3557 u25 u57 u61
    have q3708 : f 27 → f 43 → f 59 → False := fun u27 u43 u59 => p3708 u27 u43 u59 h63
    have q3709 : f 43 → f 59 → f 123 → False := fun u43 u59 u123 => p3709 u43 u59 h63 u123
    have q3849 : f 45 → f 61 → f 125 → False := fun u45 u61 u125 => p3849 u45 u61 h63 u125
    have q3850 : f 29 → f 61 → f 125 → False := fun u29 u61 u125 => p3850 u29 u61 h63 u125
    have q4009 : ¬f 47 → ¬f 55 → ¬f 59 → ¬f 61 → ¬f 191 → False := fun u47 u55 u59 u61 u191 => p4009 h31 u47 u55 u59 u61 h63 h127 u191
    have q4020 : f 136 → f 191 → False := fun u136 u191 => p4020 u136 u191
    have q4022 : f 140 → f 191 → False := fun u140 u191 => p4022 u140 u191
    have q4310 : f 68 → f 84 → f 100 → False := fun u68 u84 u100 => p4310 u68 u84 u100
    have q4440 : f 71 → f 79 → f 103 → False := fun u71 u79 u103 => p4440 u71 u79 u103
    have q4442 : f 71 → f 87 → f 103 → False := fun u71 u87 u103 => p4442 u71 u87 u103
    have q4482 : f 70 → f 71 → False := fun u70 u71 => p4482 u70 u71
    have q4486 : f 68 → f 71 → False := fun u68 u71 => p4486 u68 u71
    have q4489 : f 71 → f 80 → False := fun u71 u80 => p4489 u71 u80
    have q4505 : f 68 → f 80 → False := fun u68 u80 => p4505 u68 u80
    have q4519 : ¬f 68 → ¬f 70 → ¬f 71 → ¬f 80 → False := fun u68 u70 u71 u80 => p4519 u68 u70 u71 u80 h88 h104
    have q4614 : ¬f 10 → f 74 → ¬f 78 → ¬f 106 → False := fun u10 u74 u78 u106 => p4614 u10 h66 h73 u74 h76 u78 u106
    have q4663 : ¬f 11 → f 75 → ¬f 79 → ¬f 91 → False := fun u11 u75 u79 u91 => p4663 u11 h67 h73 u75 h76 u79 u91
    have q4729 : f 78 → f 93 → False := fun u78 u93 => p4729 u78 u93
    have q4757 : ¬f 78 → ¬f 79 → ¬f 93 → ¬f 109 → False := fun u78 u79 u93 u109 => p4757 h69 h73 u78 u79 u93 u109
    have q4864 : f 79 → f 80 → False := fun u79 u80 => p4864 u79 u80 h112
    have q4874 : f 78 → f 80 → False := fun u78 u80 => p4874 u78 u80 h112
    have q4970 : f 18 → f 82 → f 84 → f 90 → False := fun u18 u82 u84 u90 => p4970 u18 u82 u84 u90
    have q4976 : f 18 → f 82 → f 86 → f 90 → False := fun u18 u82 u86 u90 => p4976 u18 u82 u86 u90
    have q5002 : f 83 → f 84 → f 87 → f 91 → False := fun u83 u84 u87 u91 => p5002 u83 u84 u87 u91
    have q5005 : f 19 → f 83 → f 84 → f 87 → False := fun u19 u83 u84 u87 => p5005 u19 u83 u84 u87
    have q5008 : f 19 → f 83 → f 84 → f 91 → False := fun u19 u83 u84 u91 => p5008 u19 u83 u84 u91
    have q5081 : ¬f 20 → ¬f 68 → ¬f 83 → f 84 → ¬f 92 → ¬f 116 → False := fun u20 u68 u83 u84 u92 u116 => p5081 u20 u68 u83 u84 h88 u92 u116
    have q5084 : ¬f 20 → ¬f 82 → ¬f 83 → f 84 → ¬f 92 → ¬f 116 → False := fun u20 u82 u83 u84 u92 u116 => p5084 u20 u82 u83 u84 h88 u92 u116
    have q5271 : f 89 → f 90 → f 91 → f 93 → False := fun u89 u90 u91 u93 => p5271 u89 u90 u91 u93
    have q5354 : ¬f 26 → ¬f 74 → ¬f 82 → f 90 → ¬f 92 → ¬f 94 → ¬f 122 → False := fun u26 u74 u82 u90 u92 u94 u122 => p5354 u26 u74 u82 u90 u92 u94 u122
    have q5357 : ¬f 26 → ¬f 74 → ¬f 89 → f 90 → ¬f 92 → ¬f 94 → ¬f 122 → False := fun u26 u74 u89 u90 u92 u94 u122 => p5357 u26 u74 u89 u90 u92 u94 u122
    have q5412 : f 90 → f 91 → f 92 → False := fun u90 u91 u92 => p5412 u90 u91 u92 h124
    have q5429 : f 84 → f 90 → f 92 → False := fun u84 u90 u92 => p5429 u84 u90 u92 h124
    have q5504 : f 90 → f 93 → f 94 → False := fun u90 u93 u94 => p5504 u90 u93 u94 h126
    have q5525 : f 78 → f 90 → f 94 → False := fun u78 u90 u94 => p5525 u78 u90 u94 h126
    have q5527 : f 30 → f 90 → f 94 → False := fun u30 u90 u94 => p5527 u30 u90 u94 h126
    have q5813 : ¬f 36 → f 100 → ¬f 108 → ¬f 116 → False := fun u36 u100 u108 u116 => p5813 u36 h98 h99 u100 h104 u108 u116
    have q5814 : ¬f 68 → f 100 → ¬f 108 → ¬f 116 → False := fun u68 u100 u108 u116 => p5814 u68 h98 h99 u100 h104 u108 u116
    have q5906 : ¬f 38 → f 102 → ¬f 110 → ¬f 118 → False := fun u38 u102 u110 u118 => p5906 u38 h98 h101 u102 h104 u110 u118
    have q5949 : ¬f 39 → ¬f 71 → f 103 → ¬f 119 → False := fun u39 u71 u103 u119 => p5949 u39 u71 h99 h101 u103 h104 u119
    have q5950 : ¬f 39 → ¬f 71 → f 103 → ¬f 111 → False := fun u39 u71 u103 u111 => p5950 u39 u71 h99 h101 u103 h104 u111
    have q6127 : ¬f 43 → ¬f 75 → f 107 → ¬f 111 → ¬f 123 → False := fun u43 u75 u107 u111 u123 => p6127 u43 u75 h99 h105 u107 u111 u123
    have q6129 : ¬f 43 → ¬f 75 → f 107 → ¬f 108 → ¬f 123 → False := fun u43 u75 u107 u108 u123 => p6129 u43 u75 h99 h105 u107 u108 u123
    have q6131 : ¬f 43 → ¬f 75 → f 107 → ¬f 108 → ¬f 111 → False := fun u43 u75 u107 u108 u111 => p6131 u43 u75 h99 h105 u107 u108 u111
    have q6134 : f 107 → f 108 → f 111 → False := fun u107 u108 u111 => p6134 u107 u108 u111 h112
    have q6143 : f 107 → f 108 → False := fun u107 u108 => p6143 u107 u108 h112 h124
    have q6150 : f 44 → f 107 → f 108 → False := fun u44 u107 u108 => p6150 u44 u107 u108 h124
    have q6153 : f 106 → f 108 → False := fun u106 u108 => p6153 u106 u108 h112 h124
    have q6162 : f 100 → f 108 → False := fun u100 u108 => p6162 u100 u108 h112 h124
    have q6169 : f 44 → f 100 → f 108 → False := fun u44 u100 u108 => p6169 u44 u100 u108 h124
    have q6192 : f 109 → f 110 → f 125 → False := fun u109 u110 u125 => p6192 u109 u110 u125
    have q6202 : f 109 → f 111 → f 125 → False := fun u109 u111 u125 => p6202 u109 u111 u125
    have q6220 : ¬f 45 → f 109 → ¬f 110 → ¬f 111 → ¬f 125 → False := fun u45 u109 u110 u111 u125 => p6220 u45 h101 h105 u109 u110 u111 u125
    have q6227 : f 109 → f 110 → False := fun u109 u110 => p6227 u109 u110 h112 h126
    have q6238 : f 46 → f 109 → f 110 → False := fun u46 u109 u110 => p6238 u46 u109 u110 h126
    have q6244 : f 102 → f 110 → False := fun u102 u110 => p6244 u102 u110 h112 h126
    have q6247 : f 78 → f 110 → False := fun u78 u110 => p6247 u78 u110 h112 h126
    have q6248 : f 46 → f 110 → False := fun u46 u110 => p6248 u46 u110 h112 h126
    have q6268 : f 107 → f 109 → f 111 → False := fun u107 u109 u111 => p6268 u107 u109 u111 h112
    have q6269 : f 103 → f 109 → f 111 → False := fun u103 u109 u111 => p6269 u103 u109 u111 h112
    have q6273 : f 103 → f 107 → f 111 → False := fun u103 u107 u111 => p6273 u103 u107 u111 h112
    have q6275 : f 79 → f 107 → f 111 → False := fun u79 u107 u111 => p6275 u79 u107 u111 h112
    have q6276 : f 47 → f 107 → f 111 → False := fun u47 u107 u111 => p6276 u47 u107 u111 h112
    have q6278 : f 79 → f 103 → f 111 → False := fun u79 u103 u111 => p6278 u79 u103 u111 h112
    have q6303 : ¬f 47 → ¬f 79 → ¬f 103 → ¬f 107 → ¬f 109 → f 111 → False := fun u47 u79 u103 u107 u109 u111 => p6303 u47 u79 u103 u107 u109 u111 h127
    have q6346 : ¬f 80 → ¬f 108 → ¬f 110 → False := fun u80 u108 u110 => p6346 h48 u80 h104 u108 u110 h112 h128
    have q6347 : ¬f 80 → ¬f 108 → ¬f 111 → False := fun u80 u108 u111 => p6347 h48 u80 h104 u108 u111 h112 h128
    have q6348 : ¬f 80 → ¬f 110 → ¬f 111 → False := fun u80 u110 u111 => p6348 h48 u80 h104 u110 u111 h112 h128
    have q6351 : ¬f 108 → ¬f 110 → ¬f 111 → False := fun u108 u110 u111 => p6351 h48 h104 u108 u110 u111 h112 h128
    have q6516 : f 100 → f 116 → False := fun u100 u116 => p6516 u100 u116 h120 h124
    have q6517 : f 84 → f 116 → False := fun u84 u116 => p6517 u84 u116 h120 h124
    have q6518 : f 52 → f 116 → False := fun u52 u116 => p6518 u52 u116 h120 h124
    have q6522 : f 84 → f 100 → f 116 → False := fun u84 u100 u116 => p6522 u84 u100 u116 h124
    have q6598 : f 102 → f 118 → False := fun u102 u118 => p6598 u102 u118 h120 h126
    have q6599 : f 86 → f 118 → False := fun u86 u118 => p6599 u86 u118 h120 h126
    have q6600 : f 54 → f 118 → False := fun u54 u118 => p6600 u54 u118 h120 h126
    have q6634 : f 87 → f 103 → f 119 → False := fun u87 u103 u119 => p6634 u87 u103 u119 h120
    have q6636 : f 55 → f 87 → f 119 → False := fun u55 u87 u119 => p6636 u55 u87 u119 h120
    have q6657 : ¬f 55 → ¬f 87 → ¬f 103 → f 119 → False := fun u55 u87 u103 u119 => p6657 u55 u87 u103 h115 h117 u119 h127
    have q6700 : ¬f 116 → ¬f 118 → False := fun u116 u118 => p6700 h56 h88 h104 u116 u118 h120 h128
    have q6701 : ¬f 116 → ¬f 119 → False := fun u116 u119 => p6701 h56 h88 h104 u116 u119 h120 h128
    have q6769 : f 90 → f 122 → False := fun u90 u122 => p6769 u90 u122 h124 h126
    have q6807 : f 91 → f 107 → f 123 → False := fun u91 u107 u123 => p6807 u91 u107 u123 h124
    have q6808 : f 59 → f 107 → f 123 → False := fun u59 u107 u123 => p6808 u59 u107 u123 h124
    have q6830 : ¬f 59 → ¬f 91 → ¬f 107 → f 123 → False := fun u59 u91 u107 u123 => p6830 u59 u91 u107 h115 h121 u123 h127
    have q6848 : f 92 → f 116 → f 123 → False := fun u92 u116 u123 => p6848 u92 u116 u123 h124
    have q6873 : ¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → False := fun u92 u108 u116 u122 => p6873 h60 u92 u108 u116 u122 h124 h128
    have q6874 : ¬f 92 → ¬f 108 → ¬f 116 → ¬f 123 → False := fun u92 u108 u116 u123 => p6874 h60 u92 u108 u116 u123 h124 h128
    have q6877 : ¬f 92 → ¬f 116 → ¬f 122 → ¬f 123 → False := fun u92 u116 u122 u123 => p6877 h60 u92 u116 u122 u123 h124 h128
    have q6893 : f 61 → f 109 → f 125 → False := fun u61 u109 u125 => p6893 u61 u109 u125 h126
    have q6894 : f 61 → f 93 → f 125 → False := fun u61 u93 u125 => p6894 u61 u93 u125 h126
    have q6915 : ¬f 61 → ¬f 93 → ¬f 109 → f 125 → False := fun u61 u93 u109 u125 => p6915 u61 u93 u109 h117 h121 u125 h127
    have q6933 : f 94 → f 118 → f 125 → False := fun u94 u118 u125 => p6933 u94 u118 u125 h126
    have q6961 : ¬f 94 → ¬f 110 → ¬f 122 → ¬f 125 → False := fun u94 u110 u122 u125 => p6961 h62 u94 u110 u122 u125 h126 h128
    have q12763 : f 25 → f 36 → f 43 → f 89 → f 100 → f 107 → False := fun u25 u36 u43 u89 u100 u107 => p12763 u25 u36 u43 u89 u100 u107
    have q17224 : ¬f 20 → ¬f 84 → False := fun u20 u84 => p17224 u20 u84 h97
    have q17240 : ¬f 22 → ¬f 86 → False := fun u22 u86 => p17240 u22 u86 h97
    have q17255 : ¬f 23 → ¬f 87 → False := fun u23 u87 => p17255 u23 u87 h97
    have q17269 : ¬f 26 → ¬f 90 → False := fun u26 u90 => p17269 u26 u90 h97
    have q17282 : ¬f 27 → ¬f 91 → False := fun u27 u91 => p17282 u27 u91 h97
    have q17306 : ¬f 36 → ¬f 100 → False := fun u36 u100 => p17306 u36 h97 u100
    have q17308 : ¬f 38 → ¬f 102 → False := fun u38 u102 => p17308 u38 h97 u102
    have q17310 : ¬f 39 → ¬f 103 → False := fun u39 u103 => p17310 u39 h97 u103
    have q17314 : ¬f 43 → ¬f 107 → False := fun u43 u107 => p17314 u43 h97 u107
    have q17328 : ¬f 36 → ¬f 43 → ¬f 100 → ¬f 107 → False := fun u36 u43 u100 u107 => p17328 u36 u43 u100 u107
    have q18043 : ¬f 2 → ¬(1 ∉ w) → False := fun u2 u258 => p18043 u2 h66 u258
    have q18045 : (1 ∉ w) → ¬c 1 1 → False := fun u258 u661 => p18045 u258 u661
    have q18064 : ¬f 3 → ¬(2 ∉ w) → False := fun u3 u259 => p18064 u3 h67 u259
    have q18065 : c 1 1 → ¬c 2 1 → False := fun u661 u671 => p18065 u661 u671
    have q18066 : (2 ∉ w) → ¬c 2 1 → False := fun u259 u671 => p18066 u259 u671
    have q18068 : (2 ∉ w) → c 1 1 → ¬c 2 2 → False := fun u259 u661 u672 => p18068 u259 u661 u672
    have q18089 : c 2 1 → ¬c 3 2 → False := fun u671 u682 => p18089 h261 u671 u682
    have q18091 : c 2 2 → ¬c 3 3 → False := fun u672 u683 => p18091 h261 u672 u683
    have q18109 : c 3 2 → ¬c 4 2 → False := fun u682 u692 => p18109 u682 u692
    have q18111 : c 3 3 → ¬c 4 3 → False := fun u683 u693 => p18111 u683 u693
    have q18133 : c 4 2 → ¬c 5 3 → False := fun u692 u703 => p18133 h265 u692 u703
    have q18135 : c 4 3 → ¬c 5 4 → False := fun u693 u704 => p18135 h265 u693 u704
    have q18153 : c 5 3 → ¬c 6 3 → False := fun u703 u713 => p18153 u703 u713
    have q18155 : c 5 4 → ¬c 6 4 → False := fun u704 u714 => p18155 u704 u714
    have q18169 : ¬f 14 → ¬f 78 → ¬(13 ∉ w) → False := fun u14 u78 u270 => p18169 u14 u78 u270
    have q18174 : c 6 3 → ¬c 7 3 → False := fun u713 u723 => p18174 u713 u723
    have q18179 : (13 ∉ w) → c 6 4 → ¬c 7 5 → False := fun u270 u714 u725 => p18179 u270 u714 u725
    have q18190 : ¬f 15 → ¬f 79 → ¬(14 ∉ w) → False := fun u15 u79 u271 => p18190 u15 u79 u271
    have q18198 : (14 ∉ w) → c 7 3 → ¬c 8 4 → False := fun u271 u723 u734 => p18198 u271 u723 u734
    have q18202 : (14 ∉ w) → c 7 5 → ¬c 8 6 → False := fun u271 u725 u736 => p18202 u271 u725 u736
    have q18221 : c 8 4 → ¬c 9 5 → False := fun u734 u745 => p18221 h273 u734 u745
    have q18225 : c 8 6 → ¬c 9 7 → False := fun u736 u747 => p18225 h273 u736 u747
    have q18241 : c 9 5 → ¬c 10 5 → False := fun u745 u755 => p18241 u745 u755
    have q18245 : c 9 7 → ¬c 10 7 → False := fun u747 u757 => p18245 u747 u757
    have q18262 : c 10 5 → ¬c 11 5 → False := fun u755 u765 => p18262 u755 u765
    have q18266 : c 10 7 → ¬c 11 7 → False := fun u757 u767 => p18266 u757 u767
    have q18283 : c 11 5 → ¬c 12 5 → False := fun u765 u775 => p18283 u765 u775
    have q18287 : c 11 7 → ¬c 12 7 → False := fun u767 u777 => p18287 u767 u777
    have q18304 : c 12 5 → ¬c 13 5 → False := fun u775 u785 => p18304 u775 u785
    have q18308 : c 12 7 → ¬c 13 7 → False := fun u777 u787 => p18308 u777 u787
    have q18325 : c 13 5 → ¬c 14 5 → False := fun u785 u795 => p18325 u785 u795
    have q18329 : c 13 7 → ¬c 14 7 → False := fun u787 u797 => p18329 u787 u797
    have q18337 : ¬f 29 → ¬f 93 → ¬(28 ∉ w) → False := fun u29 u93 u285 => p18337 u29 u93 u285
    have q18349 : (28 ∉ w) → c 14 5 → ¬c 15 6 → False := fun u285 u795 u806 => p18349 u285 u795 u806
    have q18350 : c 14 7 → ¬c 15 7 → False := fun u797 u807 => p18350 u797 u807
    have q18369 : c 15 6 → ¬c 16 6 → False := fun u806 u816 => p18369 u806 u816
    have q18371 : c 15 7 → ¬c 16 7 → False := fun u807 u817 => p18371 u807 u817
    have q18390 : c 16 6 → ¬c 17 6 → False := fun u816 u826 => p18390 u816 u826
    have q18392 : c 16 7 → ¬c 17 7 → False := fun u817 u827 => p18392 u817 u827
    have q18411 : c 17 6 → ¬c 18 6 → False := fun u826 u836 => p18411 u826 u836
    have q18413 : c 17 7 → ¬c 18 7 → False := fun u827 u837 => p18413 u827 u837
    have q18432 : c 18 6 → ¬c 19 6 → False := fun u836 u846 => p18432 u836 u846
    have q18434 : c 18 7 → ¬c 19 7 → False := fun u837 u847 => p18434 u837 u847
    have q18453 : c 19 6 → ¬c 20 6 → False := fun u846 u856 => p18453 u846 u856
    have q18455 : c 19 7 → ¬c 20 7 → False := fun u847 u857 => p18455 u847 u857
    have q18474 : c 20 6 → ¬c 21 6 → False := fun u856 u866 => p18474 u856 u866
    have q18476 : c 20 7 → ¬c 21 7 → False := fun u857 u867 => p18476 u857 u867
    have q18495 : c 21 6 → ¬c 22 6 → False := fun u866 u876 => p18495 u866 u876
    have q18497 : c 21 7 → ¬c 22 7 → False := fun u867 u877 => p18497 u867 u877
    have q18505 : ¬f 45 → ¬f 109 → ¬(44 ∉ w) → False := fun u45 u109 u301 => p18505 u45 u109 u301
    have q18518 : c 22 7 → ¬c 23 7 → False := fun u877 u887 => p18518 u877 u887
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
    have q54956 : f 25 → ¬f 26 → ¬f 29 → f 61 → ¬f 89 → ¬f 153 → False := fun u25 u26 u29 u61 u89 u153 => q1419 u25 u26 u29 (fun tmp => q3557 u25 tmp u61) u89 u153
    have q65425 : f 19 → ¬f 27 → f 83 → f 84 → False := fun u19 u27 u83 u84 => q17282 u27 (fun tmp => q5008 u19 u83 u84 tmp)
    have q67320 : ¬f 20 → ¬f 68 → ¬f 83 → f 84 → ¬f 92 → False := fun u20 u68 u83 u84 u92 => q5081 u20 u68 u83 u84 u92 (fun tmp => q6517 u84 tmp)
    have q69701 : f 19 → ¬f 23 → f 83 → f 84 → False := fun u19 u23 u83 u84 => q17255 u23 (fun tmp => q5005 u19 u83 u84 tmp)
    have q70795 : f 19 → f 27 → f 83 → f 84 → False := fun u19 u27 u83 u84 => q69701 u19 (fun tmp => q1057 u19 tmp u27 u83) u83 u84
    have q72426 : f 86 → ¬f 116 → False := fun u86 u116 => q6700 u116 (fun tmp => q6599 u86 tmp)
    have q82445 : f 100 → ¬f 118 → False := fun u100 u118 => q6700 (fun tmp => q6516 u100 tmp) u118
    have q84875 : ¬f 78 → ¬f 79 → ¬f 93 → f 103 → f 111 → False := fun u78 u79 u93 u103 u111 => q4757 u78 u79 u93 (fun tmp => q6269 u103 tmp u111)
    have q94842 : f 46 → ¬f 94 → f 109 → ¬f 122 → ¬f 125 → False := fun u46 u94 u109 u122 u125 => q6961 u94 (fun tmp => q6238 u46 u109 tmp) u122 u125
    have q94936 : f 74 → ¬f 78 → ¬f 106 → False := fun u74 u78 u106 => q4614 (fun tmp => q544 tmp u74) u74 u78 u106
    have q97579 : f 109 → ¬f 110 → ¬f 111 → ¬f 125 → False := fun u109 u110 u111 u125 => q6220 (fun tmp => q737 tmp u109) u109 u110 u111 u125
    have q100686 : f 36 → f 38 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False := fun u36 u38 u40 u44 u52 u100 u164 => q2110 (fun tmp => q1953 tmp u36 u38) u36 u40 u44 u52 u100 u164
    have q112234 : f 26 → ¬f 28 → ¬f 44 → ¬f 140 → False := fun u26 u28 u44 u140 => q668 (fun tmp => q542 tmp u26) u28 u44 u140
    have q112740 : f 36 → f 38 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False := fun u36 u38 u44 u52 u100 u164 => q100686 u36 u38 (fun tmp => q2360 u36 u38 tmp) u44 u52 u100 u164
    have q112808 : (56 ∉ w) → c 27 9 → False := fun u313 u929 => q18627 u929 (fun tmp => q18651 u313 tmp)
    have q112809 : (52 ∉ w) → (56 ∉ w) → c 26 8 → False := fun u309 u313 u918 => q18607 u309 u918 (fun tmp => q112808 u313 tmp)
    have q112810 : (50 ∉ w) → (52 ∉ w) → (56 ∉ w) → c 25 7 → False := fun u307 u309 u313 u907 => q18584 u307 u907 (fun tmp => q112809 u309 u313 tmp)
    have q112811 : ¬f 57 → (50 ∉ w) → (52 ∉ w) → c 25 7 → False := fun u57 u307 u309 u907 => q18631 u57 (fun tmp => q112810 u307 u309 tmp u907)
    have q112812 : ¬f 53 → ¬f 57 → (50 ∉ w) → c 25 7 → False := fun u53 u57 u307 u907 => q18589 u53 (fun tmp => q112811 u57 u307 tmp u907)
    have q112813 : ¬f 51 → ¬f 53 → ¬f 57 → c 25 7 → False := fun u51 u53 u57 u907 => q18568 u51 (fun tmp => q112812 u53 u57 tmp u907)
    have q112814 : f 50 → ¬f 51 → ¬f 53 → c 25 7 → False := fun u50 u51 u53 u907 => q112813 u51 u53 (fun tmp => q2964 u50 tmp) u907
    have q112815 : f 50 → ¬f 51 → c 25 7 → False := fun u50 u51 u907 => q112814 u50 u51 (fun tmp => q2961 u50 tmp) u907
    have q112816 : f 50 → c 25 7 → False := fun u50 u907 => q112815 u50 (fun tmp => q2957 u50 tmp) u907
    have q113199 : f 27 → f 75 → ¬f 79 → ¬f 91 → False := fun u27 u75 u79 u91 => q4663 (fun tmp => q589 tmp u27 u75) u75 u79 u91
    have q117661 : ¬f 20 → ¬f 68 → ¬f 83 → ¬f 92 → ¬f 116 → False := fun u20 u68 u83 u92 u116 => q17224 u20 (fun tmp => q5081 u20 u68 u83 tmp u92 u116)
    have q117767 : ¬f 39 → ¬f 71 → ¬f 111 → False := fun u39 u71 u111 => q17310 u39 (fun tmp => q5950 u39 u71 tmp u111)
    have q118519 : ¬f 39 → f 87 → f 103 → ¬f 119 → False := fun u39 u87 u103 u119 => q5949 u39 (fun tmp => q4442 tmp u87 u103) u103 u119
    have q118900 : ¬f 36 → ¬f 108 → ¬f 116 → False := fun u36 u108 u116 => q17306 u36 (fun tmp => q5813 u36 tmp u108 u116)
    have q120386 : ¬f 39 → f 87 → ¬f 119 → False := fun u39 u87 u119 => q17310 u39 (fun tmp => q118519 u39 u87 tmp u119)
    have q124744 : ¬f 39 → f 87 → f 103 → False := fun u39 u87 u103 => q120386 u39 u87 (fun tmp => q6634 u87 u103 tmp)
    have q125508 : f 6 → f 38 → ¬f 86 → False := fun u6 u38 u86 => q17240 (fun tmp => q321 u6 tmp u38) u86
    have q127178 : ¬f 11 → f 20 → f 23 → f 27 → ¬f 28 → ¬f 59 → ¬f 91 → ¬f 155 → False := fun u11 u20 u23 u27 u28 u59 u91 u155 => q1543 u11 (fun tmp => q1035 tmp u20 u23 u27) u27 u28 u59 u91 u155
    have q128560 : ¬f 39 → f 87 → False := fun u39 u87 => q17310 u39 (fun tmp => q124744 u39 u87 tmp)
    have q130067 : ¬f 68 → f 84 → f 100 → ¬f 108 → False := fun u68 u84 u100 u108 => q5814 u68 u100 u108 (fun tmp => q6522 u84 u100 tmp)
    have q130068 : f 84 → f 100 → ¬f 108 → False := fun u84 u100 u108 => q130067 (fun tmp => q4310 tmp u84 u100) u84 u100 u108
    have q135013 : ¬f 38 → ¬f 110 → ¬f 118 → False := fun u38 u110 u118 => q17308 u38 (fun tmp => q5906 u38 tmp u110 u118)
    have q142162 : f 55 → ¬f 87 → f 119 → False := fun u55 u87 u119 => q17255 (fun tmp => q3422 tmp u55 u119) u87
    have q142163 : f 55 → f 119 → False := fun u55 u119 => q142162 u55 (fun tmp => q6636 u55 tmp u119) u119
    have q155335 : ¬f 36 → f 100 → ¬f 108 → False := fun u36 u100 u108 => q118900 u36 u108 (fun tmp => q6516 u100 tmp)
    have q155336 : ¬f 36 → ¬f 108 → False := fun u36 u108 => q17306 u36 (fun tmp => q155335 u36 tmp u108)
    have q158034 : ¬f 18 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False := fun u18 u24 u28 u52 u84 u148 => q17224 (fun tmp => q1126 u18 tmp u24 u28 u52 u84 u148) u84
    have q171036 : ¬f 7 → ¬f 19 → f 23 → ¬f 55 → ¬f 87 → ¬f 151 → False := fun u7 u19 u23 u55 u87 u151 => q1304 u7 u19 u23 (fun tmp => q1336 u23 tmp) u55 u87 u151
    have q171037 : ¬f 7 → ¬f 19 → f 23 → f 39 → ¬f 87 → ¬f 151 → False := fun u7 u19 u23 u39 u87 u151 => q171036 u7 u19 u23 (fun tmp => q3420 u23 u39 tmp) u87 u151
    have q171038 : ¬f 19 → f 23 → f 39 → ¬f 87 → ¬f 151 → False := fun u19 u23 u39 u87 u151 => q171037 (fun tmp => q365 tmp u23 u39) u19 u23 u39 u87 u151
    have q171039 : ¬f 19 → f 39 → ¬f 87 → ¬f 151 → False := fun u19 u39 u87 u151 => q17255 (fun tmp => q171038 u19 tmp u39 u87 u151) u87
    have q188221 : f 84 → f 100 → False := fun u84 u100 => q130068 u84 u100 (fun tmp => q6162 u100 tmp)
    have q188347 : ¬f 36 → f 100 → ¬f 116 → False := fun u36 u100 u116 => q118900 u36 (fun tmp => q6162 u100 tmp) u116
    have q188348 : ¬f 36 → ¬f 116 → False := fun u36 u116 => q17306 u36 (fun tmp => q188347 u36 tmp u116)
    have q190283 : ¬f 2 → ¬c 1 1 → False := fun u2 u661 => q18043 u2 (fun tmp => q18045 tmp u661)
    have q190288 : c 2 2 → ¬c 4 3 → False := fun u672 u693 => q18091 u672 (fun tmp => q18111 tmp u693)
    have q190290 : ¬f 3 → ¬c 2 1 → False := fun u3 u671 => q18064 u3 (fun tmp => q18066 tmp u671)
    have q190291 : ¬f 3 → c 1 1 → ¬c 2 2 → False := fun u3 u661 u672 => q18064 u3 (fun tmp => q18068 tmp u661 u672)
    have q190320 : ¬f 2 → ¬c 2 1 → False := fun u2 u671 => q190283 u2 (fun tmp => q18065 tmp u671)
    have q190321 : ¬f 2 → ¬f 3 → ¬c 2 2 → False := fun u2 u3 u672 => q190283 u2 (fun tmp => q190291 u3 tmp u672)
    have q190323 : ¬f 2 → ¬f 3 → ¬c 4 3 → False := fun u2 u3 u693 => q190321 u2 u3 (fun tmp => q190288 tmp u693)
    have q190326 : c 2 1 → ¬c 4 2 → False := fun u671 u692 => q18089 u671 (fun tmp => q18109 tmp u692)
    have q190329 : ¬f 2 → ¬f 3 → ¬c 5 4 → False := fun u2 u3 u704 => q190323 u2 u3 (fun tmp => q18135 tmp u704)
    have q190330 : ¬f 2 → ¬f 3 → ¬c 6 4 → False := fun u2 u3 u714 => q190329 u2 u3 (fun tmp => q18155 tmp u714)
    have q190333 : (49 ∉ w) → c 24 7 → ¬c 26 8 → False := fun u306 u897 u918 => q18563 u306 u897 (fun tmp => q18583 tmp u918)
    have q190334 : (49 ∉ w) → (50 ∉ w) → c 24 7 → ¬c 26 9 → False := fun u306 u307 u897 u919 => q18563 u306 u897 (fun tmp => q18586 u307 tmp u919)
    have q190335 : (49 ∉ w) → (50 ∉ w) → c 24 7 → ¬c 27 9 → False := fun u306 u307 u897 u929 => q190334 u306 u307 u897 (fun tmp => q18606 tmp u929)
    have q190336 : (49 ∉ w) → (50 ∉ w) → (52 ∉ w) → c 24 7 → False := fun u306 u307 u309 u897 => q190334 u306 u307 u897 (fun tmp => q18609 u309 tmp)
    have q190515 : ¬f 3 → ¬c 4 2 → False := fun u3 u692 => q190290 u3 (fun tmp => q190326 tmp u692)
    have q190517 : ¬f 2 → ¬c 4 2 → False := fun u2 u692 => q190320 u2 (fun tmp => q190326 tmp u692)
    have q190518 : c 4 2 → ¬c 6 3 → False := fun u692 u713 => q18133 u692 (fun tmp => q18153 tmp u713)
    have q190527 : (13 ∉ w) → (14 ∉ w) → c 6 4 → ¬c 8 6 → False := fun u270 u271 u714 u736 => q18179 u270 u714 (fun tmp => q18202 u271 tmp u736)
    have q190532 : c 8 4 → ¬c 10 5 → False := fun u734 u755 => q18221 u734 (fun tmp => q18241 tmp u755)
    have q190537 : c 8 6 → ¬c 10 7 → False := fun u736 u757 => q18225 u736 (fun tmp => q18245 tmp u757)
    have q190546 : c 10 7 → ¬c 12 7 → False := fun u757 u777 => q18266 u757 (fun tmp => q18287 tmp u777)
    have q190553 : c 11 5 → ¬c 13 5 → False := fun u765 u785 => q18283 u765 (fun tmp => q18304 tmp u785)
    have q190556 : c 12 7 → ¬c 14 7 → False := fun u777 u797 => q18308 u777 (fun tmp => q18329 tmp u797)
    have q190563 : (28 ∉ w) → c 13 5 → ¬c 15 6 → False := fun u285 u785 u806 => q18325 u785 (fun tmp => q18349 u285 tmp u806)
    have q190575 : c 15 6 → ¬c 17 6 → False := fun u806 u826 => q18369 u806 (fun tmp => q18390 tmp u826)
    have q190579 : c 15 7 → ¬c 17 7 → False := fun u807 u827 => q18371 u807 (fun tmp => q18392 tmp u827)
    have q190584 : c 17 6 → ¬c 19 6 → False := fun u826 u846 => q18411 u826 (fun tmp => q18432 tmp u846)
    have q190588 : c 17 7 → ¬c 19 7 → False := fun u827 u847 => q18413 u827 (fun tmp => q18434 tmp u847)
    have q190593 : c 19 6 → ¬c 21 6 → False := fun u846 u866 => q18453 u846 (fun tmp => q18474 tmp u866)
    have q190596 : c 19 7 → ¬c 21 7 → False := fun u847 u867 => q18455 u847 (fun tmp => q18476 tmp u867)
    have q190601 : (44 ∉ w) → c 21 6 → ¬c 23 7 → False := fun u301 u866 u887 => q18495 u866 (fun tmp => q18519 u301 tmp u887)
    have q190604 : c 21 7 → ¬c 23 7 → False := fun u867 u887 => q18497 u867 (fun tmp => q18518 tmp u887)
    have q190615 : (49 ∉ w) → (52 ∉ w) → c 24 7 → ¬c 27 9 → False := fun u306 u309 u897 u929 => q190333 u306 u897 (fun tmp => q18607 u309 tmp u929)
    have q190646 : ¬f 45 → ¬f 109 → c 21 6 → ¬c 23 7 → False := fun u45 u109 u866 u887 => q18505 u45 u109 (fun tmp => q190601 tmp u866 u887)
    have q190658 : ¬f 29 → ¬f 93 → c 13 5 → ¬c 15 6 → False := fun u29 u93 u785 u806 => q18337 u29 u93 (fun tmp => q190563 tmp u785 u806)
    have q190679 : ¬f 14 → ¬f 78 → (14 ∉ w) → c 6 4 → ¬c 8 6 → False := fun u14 u78 u271 u714 u736 => q18169 u14 u78 (fun tmp => q190527 tmp u271 u714 u736)
    have q190680 : ¬f 15 → ¬f 79 → c 7 3 → ¬c 8 4 → False := fun u15 u79 u723 u734 => q18190 u15 u79 (fun tmp => q18198 tmp u723 u734)
    have q190683 : ¬f 14 → ¬f 15 → ¬f 78 → ¬f 79 → c 6 4 → ¬c 8 6 → False := fun u14 u15 u78 u79 u714 u736 => q18190 u15 u79 (fun tmp => q190679 u14 u78 tmp u714 u736)
    have q190708 : ¬f 50 → (50 ∉ w) → c 24 7 → ¬c 27 9 → False := fun u50 u307 u897 u929 => q18547 u50 (fun tmp => q190335 tmp u307 u897 u929)
    have q190709 : ¬f 50 → (50 ∉ w) → (52 ∉ w) → c 24 7 → False := fun u50 u307 u309 u897 => q18547 u50 (fun tmp => q190336 tmp u307 u309 u897)
    have q190710 : ¬f 50 → (52 ∉ w) → c 24 7 → ¬c 27 9 → False := fun u50 u309 u897 u929 => q18547 u50 (fun tmp => q190615 tmp u309 u897 u929)
    have q190714 : ¬f 50 → ¬f 51 → c 24 7 → ¬c 27 9 → False := fun u50 u51 u897 u929 => q18568 u51 (fun tmp => q190708 u50 tmp u897 u929)
    have q190715 : ¬f 50 → ¬f 51 → (52 ∉ w) → c 24 7 → False := fun u50 u51 u309 u897 => q18568 u51 (fun tmp => q190709 u50 tmp u309 u897)
    have q190718 : ¬f 50 → ¬f 53 → c 24 7 → ¬c 27 9 → False := fun u50 u53 u897 u929 => q18589 u53 (fun tmp => q190710 u50 tmp u897 u929)
    have q190721 : ¬f 50 → ¬f 51 → ¬f 53 → c 24 7 → False := fun u50 u51 u53 u897 => q18589 u53 (fun tmp => q190715 u50 u51 tmp u897)
    have q190726 : ¬f 57 → c 27 9 → False := fun u57 u929 => q18631 u57 (fun tmp => q112808 tmp u929)
    have q190914 : f 2 → ¬f 6 → ¬f 10 → ¬f 18 → ¬f 34 → f 140 → False := fun u2 u6 u10 u18 u34 u140 => q107 u2 u6 u10 u18 u34 (fun tmp => q681 tmp u140)
    have q190956 : ¬f 6 → ¬f 7 → ¬f 24 → ¬f 40 → f 191 → False := fun u6 u7 u24 u40 u191 => q449 u6 u7 u24 u40 (fun tmp => q4020 tmp u191)
    have q190957 : ¬f 6 → ¬f 7 → ¬f 24 → ¬f 40 → f 140 → False := fun u6 u7 u24 u40 u140 => q449 u6 u7 u24 u40 (fun tmp => q684 tmp u140)
    have q190960 : ¬f 6 → ¬f 7 → ¬f 24 → ¬f 40 → f 166 → False := fun u6 u7 u24 u40 u166 => q449 u6 u7 u24 u40 (fun tmp => q2261 tmp u166)
    have q190967 : ¬f 6 → ¬f 7 → ¬f 24 → ¬f 40 → f 143 → False := fun u6 u7 u24 u40 u143 => q449 u6 u7 u24 u40 (fun tmp => q849 tmp u143)
    have q191005 : ¬f 6 → ¬f 7 → ¬f 11 → f 15 → ¬f 24 → ¬f 40 → ¬f 47 → ¬f 79 → False := fun u6 u7 u11 u15 u24 u40 u47 u79 => q834 u7 u11 u15 u47 u79 (fun tmp => q190967 u6 u7 u24 u40 tmp)
    have q191092 : ¬f 2 → ¬f 3 → f 153 → False := fun u2 u3 u153 => q50 u2 u3 (fun tmp => q1435 tmp u153)
    have q191213 : f 19 → f 83 → f 84 → False := fun u19 u83 u84 => q65425 u19 (fun tmp => q70795 u19 tmp u83 u84) u83 u84
    have q191332 : ¬f 11 → f 27 → ¬f 44 → ¬f 140 → False := fun u11 u27 u44 u140 => q669 u11 (fun tmp => q1574 u27 tmp) u44 u140
    have q191333 : f 27 → f 43 → ¬f 44 → ¬f 140 → False := fun u27 u43 u44 u140 => q191332 (fun tmp => q588 tmp u27 u43) u27 u44 u140
    have q191425 : ¬f 38 → f 102 → ¬f 118 → False := fun u38 u102 u118 => q135013 u38 (fun tmp => q6244 u102 tmp) u118
    have q191426 : ¬f 38 → ¬f 118 → False := fun u38 u118 => q17308 u38 (fun tmp => q191425 u38 tmp u118)
    have q195005 : ¬f 79 → ¬f 93 → ¬f 109 → f 110 → False := fun u79 u93 u109 u110 => q4757 (fun tmp => q6247 tmp u110) u79 u93 u109
    have q195006 : ¬f 79 → ¬f 93 → f 110 → False := fun u79 u93 u110 => q195005 u79 u93 (fun tmp => q6227 tmp u110) u110
    have q195266 : f 38 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False := fun u38 u44 u52 u100 u164 => q17306 (fun tmp => q112740 tmp u38 u44 u52 u100 u164) u100
    have q196127 : ¬f 26 → f 91 → f 92 → False := fun u26 u91 u92 => q17269 u26 (fun tmp => q5412 tmp u91 u92)
    have q196128 : ¬f 26 → ¬f 27 → f 92 → False := fun u26 u27 u92 => q17282 u27 (fun tmp => q196127 u26 tmp u92)
    have q196129 : f 10 → ¬f 27 → f 92 → False := fun u10 u27 u92 => q196128 (fun tmp => q542 u10 tmp) u27 u92
    have q196130 : f 10 → f 11 → f 43 → f 92 → False := fun u10 u11 u43 u92 => q196129 u10 (fun tmp => q588 u11 tmp u43) u92
    have q196131 : f 11 → ¬f 28 → f 43 → ¬f 44 → f 92 → ¬f 140 → False := fun u11 u28 u43 u44 u92 u140 => q668 (fun tmp => q196130 tmp u11 u43 u92) u28 u44 u140
    have q196132 : ¬f 28 → f 43 → ¬f 44 → f 92 → ¬f 140 → False := fun u28 u43 u44 u92 u140 => q669 (fun tmp => q196131 tmp u28 u43 u44 u92 u140) u28 u44 u140
    have q196133 : ¬f 28 → f 43 → f 92 → ¬f 140 → False := fun u28 u43 u92 u140 => q196132 u28 u43 (fun tmp => q2619 u43 tmp) u92 u140
    have q198540 : f 26 → ¬f 44 → ¬f 140 → False := fun u26 u44 u140 => q112234 u26 (fun tmp => q1584 u26 tmp) u44 u140
    have q199257 : ¬f 6 → ¬f 34 → f 38 → ¬f 40 → ¬f 54 → ¬f 102 → f 110 → ¬f 166 → False := fun u6 u34 u38 u40 u54 u102 u110 u166 => q2245 u6 u34 u38 u40 (fun tmp => q6248 tmp u110) u54 u102 u166
    have q199258 : ¬f 6 → ¬f 34 → f 38 → ¬f 40 → ¬f 54 → f 110 → ¬f 166 → False := fun u6 u34 u38 u40 u54 u110 u166 => q199257 u6 u34 u38 u40 u54 (fun tmp => q6244 tmp u110) u110 u166
    have q200499 : f 90 → f 93 → ¬f 110 → ¬f 122 → ¬f 125 → False := fun u90 u93 u110 u122 u125 => q6961 (fun tmp => q5504 u90 u93 tmp) u110 u122 u125
    have q200500 : f 90 → f 93 → ¬f 110 → ¬f 125 → False := fun u90 u93 u110 u125 => q200499 u90 u93 u110 (fun tmp => q6769 u90 tmp) u125
    have q214837 : f 79 → ¬f 80 → f 107 → ¬f 108 → False := fun u79 u80 u107 u108 => q6347 u80 u108 (fun tmp => q6275 u79 u107 tmp)
    have q228938 : ¬f 80 → f 103 → f 109 → ¬f 110 → False := fun u80 u103 u109 u110 => q6348 u80 u110 (fun tmp => q6269 u103 u109 tmp)
    have q231283 : f 18 → f 20 → f 82 → ¬f 86 → False := fun u18 u20 u82 u86 => q17240 (fun tmp => q988 u18 u20 tmp u82) u86
    have q231284 : f 18 → f 20 → f 82 → f 90 → False := fun u18 u20 u82 u90 => q231283 u18 u20 u82 (fun tmp => q4976 u18 u82 tmp u90)
    have q253533 : ¬f 78 → ¬f 93 → f 103 → f 111 → False := fun u78 u93 u103 u111 => q84875 u78 (fun tmp => q6278 tmp u103 u111) u93 u103 u111
    have q254139 : ¬f 108 → f 109 → ¬f 111 → False := fun u108 u109 u111 => q6351 u108 (fun tmp => q6227 u109 tmp) u111
    have q254140 : f 107 → ¬f 108 → f 109 → False := fun u107 u108 u109 => q254139 u108 u109 (fun tmp => q6268 u107 u109 tmp)
    have q261332 : f 14 → ¬f 28 → ¬f 44 → ¬f 140 → False := fun u14 u28 u44 u140 => q668 (fun tmp => q537 tmp u14) u28 u44 u140
    have q279365 : ¬f 26 → ¬f 78 → ¬f 89 → f 90 → ¬f 92 → ¬f 94 → ¬f 106 → ¬f 122 → False := fun u26 u78 u89 u90 u92 u94 u106 u122 => q5357 u26 (fun tmp => q94936 tmp u78 u106) u89 u90 u92 u94 u122
    have q279366 : ¬f 26 → ¬f 78 → f 90 → f 91 → ¬f 92 → f 93 → ¬f 94 → ¬f 106 → ¬f 122 → False := fun u26 u78 u90 u91 u92 u93 u94 u106 u122 => q279365 u26 u78 (fun tmp => q5271 tmp u90 u91 u93) u90 u92 u94 u106 u122
    have q279367 : ¬f 26 → ¬f 78 → f 90 → f 91 → ¬f 92 → f 93 → ¬f 106 → ¬f 122 → False := fun u26 u78 u90 u91 u92 u93 u106 u122 => q279366 u26 u78 u90 u91 u92 u93 (fun tmp => q5504 u90 u93 tmp) u106 u122
    have q279368 : ¬f 26 → f 90 → f 91 → ¬f 92 → f 93 → ¬f 106 → ¬f 122 → False := fun u26 u90 u91 u92 u93 u106 u122 => q279367 u26 (fun tmp => q4729 tmp u93) u90 u91 u92 u93 u106 u122
    have q303927 : ¬f 24 → ¬f 28 → ¬f 30 → f 140 → False := fun u24 u28 u30 u140 => q1847 u24 u28 u30 (fun tmp => q1855 u140 tmp)
    have q303928 : f 22 → ¬f 24 → f 26 → ¬f 28 → f 140 → False := fun u22 u24 u26 u28 u140 => q303927 u24 u28 (fun tmp => q1703 u22 u26 tmp) u140
    have q304007 : ¬f 68 → ¬f 70 → ¬f 71 → f 79 → False := fun u68 u70 u71 u79 => q4519 u68 u70 u71 (fun tmp => q4864 u79 tmp)
    have q304008 : ¬f 68 → ¬f 70 → f 79 → f 103 → False := fun u68 u70 u79 u103 => q304007 u68 u70 (fun tmp => q4440 tmp u79 u103) u79
    have q304281 : ¬f 80 → f 109 → ¬f 110 → f 125 → False := fun u80 u109 u110 u125 => q6348 u80 u110 (fun tmp => q6202 u109 tmp u125)
    have q304282 : ¬f 80 → f 109 → f 125 → False := fun u80 u109 u125 => q304281 u80 u109 (fun tmp => q6192 u109 tmp u125) u125
    have q354104 : f 87 → f 103 → ¬f 116 → False := fun u87 u103 u116 => q6701 u116 (fun tmp => q6634 u87 u103 tmp)
    have q359456 : f 102 → ¬f 116 → False := fun u102 u116 => q6700 u116 (fun tmp => q6598 u102 tmp)
    have q380656 : f 75 → ¬f 79 → ¬f 91 → False := fun u75 u79 u91 => q17282 (fun tmp => q113199 tmp u75 u79 u91) u91
    have q411438 : f 51 → c 27 9 → False := fun u51 u929 => q190726 (fun tmp => q2974 u51 tmp) u929
    have q411439 : ¬f 50 → f 51 → ¬f 53 → c 24 7 → False := fun u50 u51 u53 u897 => q190718 u50 u53 u897 (fun tmp => q411438 u51 tmp)
    have q422228 : f 3 → ¬c 4 2 → False := fun u3 u692 => q190517 (fun tmp => q13 tmp u3) u692
    have q422229 : ¬c 4 2 → False := fun u692 => q190515 (fun tmp => q422228 tmp u692) u692
    have q442865 : f 91 → ¬f 92 → f 107 → ¬f 108 → ¬f 116 → False := fun u91 u92 u107 u108 u116 => q6874 u92 u108 u116 (fun tmp => q6807 u91 u107 tmp)
    have q447692 : ¬f 6 → ¬f 7 → ¬f 24 → ¬f 34 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → False := fun u6 u7 u24 u34 u38 u40 u46 u54 u102 => q2245 u6 u34 u38 u40 u46 u54 u102 (fun tmp => q190960 u6 u7 u24 u40 tmp)
    have q452304 : ¬f 11 → ¬f 35 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → f 140 → False := fun u11 u35 u43 u44 u47 u59 u107 u140 => q2583 u11 u35 u43 u44 u47 u59 u107 (fun tmp => q2600 u140 tmp)
    have q452720 : f 2 → ¬f 6 → ¬f 10 → ¬f 11 → ¬f 18 → ¬f 28 → ¬f 34 → ¬f 44 → False := fun u2 u6 u10 u11 u18 u28 u34 u44 => q670 u10 u11 u28 u44 (fun tmp => q190914 u2 u6 u10 u18 u34 tmp)
    have q452721 : f 2 → ¬f 6 → ¬f 10 → ¬f 11 → ¬f 18 → ¬f 28 → f 38 → ¬f 44 → False := fun u2 u6 u10 u11 u18 u28 u38 u44 => q452720 u2 u6 u10 u11 u18 u28 (fun tmp => q1964 u2 tmp u38) u44
    have q452722 : f 2 → ¬f 6 → ¬f 10 → ¬f 11 → f 20 → f 22 → ¬f 28 → f 38 → ¬f 44 → False := fun u2 u6 u10 u11 u20 u22 u28 u38 u44 => q452721 u2 u6 u10 u11 (fun tmp => q986 u2 tmp u20 u22) u28 u38 u44
    have q452723 : f 2 → ¬f 6 → ¬f 11 → f 20 → f 22 → ¬f 28 → f 38 → ¬f 44 → False := fun u2 u6 u11 u20 u22 u28 u38 u44 => q452722 u2 u6 (fun tmp => q540 u2 tmp) u11 u20 u22 u28 u38 u44
    have q452724 : f 2 → ¬f 11 → f 20 → f 22 → ¬f 28 → f 38 → ¬f 44 → False := fun u2 u11 u20 u22 u28 u38 u44 => q452723 u2 (fun tmp => q321 tmp u22 u38) u11 u20 u22 u28 u38 u44
    have q470580 : f 78 → ¬f 108 → ¬f 110 → False := fun u78 u108 u110 => q6346 (fun tmp => q4874 u78 tmp) u108 u110
    have q470581 : f 78 → ¬f 108 → False := fun u78 u108 => q470580 u78 u108 (fun tmp => q6247 u78 tmp)
    have q480931 : ¬f 11 → f 27 → ¬f 35 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → False := fun u11 u27 u35 u43 u44 u47 u59 u107 => q191333 u27 u43 u44 (fun tmp => q452304 u11 u35 u43 u44 u47 u59 u107 tmp)
    have q480932 : f 27 → ¬f 35 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → False := fun u27 u35 u43 u44 u47 u59 u107 => q480931 (fun tmp => q588 tmp u27 u43) u27 u35 u43 u44 u47 u59 u107
    have q481020 : f 27 → f 36 → f 39 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → False := fun u27 u36 u39 u43 u44 u47 u59 u107 => q480932 u27 (fun tmp => q2011 tmp u36 u39 u43) u43 u44 u47 u59 u107
    have q481021 : f 27 → f 36 → f 39 → f 43 → ¬f 47 → ¬f 59 → ¬f 107 → False := fun u27 u36 u39 u43 u47 u59 u107 => q481020 u27 u36 u39 u43 (fun tmp => q2626 u36 u43 tmp) u47 u59 u107
    have q492538 : ¬f 11 → f 20 → f 23 → f 27 → ¬f 28 → ¬f 59 → ¬f 91 → f 140 → False := fun u11 u20 u23 u27 u28 u59 u91 u140 => q127178 u11 u20 u23 u27 u28 u59 u91 (fun tmp => q1560 u140 tmp)
    have q508761 : ¬f 36 → ¬f 43 → f 44 → ¬f 100 → f 108 → False := fun u36 u43 u44 u100 u108 => q17328 u36 u43 u100 (fun tmp => q6150 u44 tmp u108)
    have q508762 : ¬f 36 → ¬f 43 → f 44 → f 108 → False := fun u36 u43 u44 u108 => q508761 u36 u43 u44 (fun tmp => q6169 u44 tmp u108) u108
    have q508763 : ¬f 43 → f 44 → f 108 → False := fun u43 u44 u108 => q508762 (fun tmp => q2637 tmp u44 u108) u43 u44 u108
    have q508764 : f 44 → f 108 → False := fun u44 u108 => q508763 (fun tmp => q2620 tmp u44 u108) u44 u108
    have q510805 : ¬f 50 → ¬f 53 → c 24 7 → False := fun u50 u53 u897 => q190721 u50 (fun tmp => q411439 u50 tmp u53 u897) u53 u897
    have q510806 : ¬f 53 → c 24 7 → c 25 7 → False := fun u53 u897 u907 => q510805 (fun tmp => q112816 tmp u907) u53 u897
    have q510807 : ¬f 53 → c 24 7 → False := fun u53 u897 => q18560 u897 (fun tmp => q510806 u53 u897 tmp)
    have q516115 : ¬f 38 → f 102 → False := fun u38 u102 => q191426 u38 (fun tmp => q6598 u102 tmp)
    have q516612 : ¬f 38 → False := fun u38 => q17308 u38 (fun tmp => q516115 u38 tmp)
    have q517512 : ¬f 20 → ¬f 68 → f 84 → f 87 → f 91 → ¬f 92 → ¬f 116 → False := fun u20 u68 u84 u87 u91 u92 u116 => q117661 u20 u68 (fun tmp => q5002 tmp u84 u87 u91) u92 u116
    have q517513 : ¬f 20 → ¬f 68 → f 87 → f 91 → ¬f 92 → ¬f 116 → False := fun u20 u68 u87 u91 u92 u116 => q17224 u20 (fun tmp => q517512 u20 u68 tmp u87 u91 u92 u116)
    have q517707 : ¬f 6 → ¬f 11 → f 15 → f 23 → ¬f 24 → ¬f 40 → ¬f 47 → ¬f 79 → False := fun u6 u11 u15 u23 u24 u40 u47 u79 => q191005 u6 (fun tmp => q362 tmp u15 u23) u11 u15 u24 u40 u47 u79
    have q543922 : ¬f 34 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 86 → ¬f 102 → ¬f 166 → False := fun u34 u38 u40 u46 u54 u86 u102 u166 => q2245 (fun tmp => q125508 tmp u38 u86) u34 u38 u40 u46 u54 u102 u166
    have q543923 : ¬f 34 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → f 118 → ¬f 166 → False := fun u34 u38 u40 u46 u54 u102 u118 u166 => q543922 u34 u38 u40 u46 u54 (fun tmp => q6599 tmp u118) u102 u166
    have q543924 : ¬f 34 → f 38 → ¬f 40 → ¬f 46 → ¬f 102 → f 118 → ¬f 166 → False := fun u34 u38 u40 u46 u102 u118 u166 => q543923 u34 u38 u40 u46 (fun tmp => q6600 tmp u118) u102 u118 u166
    have q543925 : ¬f 34 → f 36 → f 38 → ¬f 46 → ¬f 102 → f 118 → ¬f 166 → False := fun u34 u36 u38 u46 u102 u118 u166 => q543924 u34 u38 (fun tmp => q2360 u36 u38 tmp) u46 u102 u118 u166
    have q543926 : f 36 → f 38 → ¬f 46 → ¬f 102 → f 118 → ¬f 166 → False := fun u36 u38 u46 u102 u118 u166 => q543925 (fun tmp => q1953 tmp u36 u38) u36 u38 u46 u102 u118 u166
    have q543927 : f 36 → ¬f 46 → ¬f 102 → f 118 → ¬f 166 → False := fun u36 u46 u102 u118 u166 => q17308 (fun tmp => q543926 u36 tmp u46 u102 u118 u166) u102
    have q545856 : f 36 → ¬f 46 → f 118 → ¬f 166 → False := fun u36 u46 u118 u166 => q543927 u36 u46 (fun tmp => q6598 tmp u118) u118 u166
    have q550515 : ¬f 50 → ¬f 51 → ¬f 57 → c 24 7 → False := fun u50 u51 u57 u897 => q190714 u50 u51 u897 (fun tmp => q190726 u57 tmp)
    have q550516 : ¬f 50 → ¬f 51 → f 53 → c 24 7 → False := fun u50 u51 u53 u897 => q550515 u50 u51 (fun tmp => q2980 u53 tmp) u897
    have q550517 : ¬f 50 → f 53 → c 24 7 → False := fun u50 u53 u897 => q550516 u50 (fun tmp => q2971 tmp u53) u53 u897
    have q562609 : ¬f 19 → f 39 → f 83 → f 84 → f 91 → ¬f 151 → False := fun u19 u39 u83 u84 u91 u151 => q171039 u19 u39 (fun tmp => q5002 u83 u84 tmp u91) u151
    have q562610 : f 39 → f 83 → f 84 → f 91 → ¬f 151 → False := fun u39 u83 u84 u91 u151 => q562609 (fun tmp => q191213 tmp u83 u84) u39 u83 u84 u91 u151
    have q564601 : ¬f 43 → ¬f 75 → f 107 → f 111 → ¬f 123 → False := fun u43 u75 u107 u111 u123 => q6129 u43 u75 u107 (fun tmp => q6134 u107 tmp u111) u123
    have q564602 : ¬f 43 → ¬f 75 → f 107 → ¬f 123 → False := fun u43 u75 u107 u123 => q6127 u43 u75 u107 (fun tmp => q564601 u43 u75 u107 tmp u123) u123
    have q565920 : ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 100 → f 151 → False := fun u34 u35 u36 u40 u44 u100 u151 => q2114 u34 u35 u36 u40 u44 u100 (fun tmp => q2134 u151 tmp)
    have q565921 : ¬f 34 → f 36 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 100 → f 151 → False := fun u34 u36 u39 u40 u43 u44 u100 u151 => q565920 u34 (fun tmp => q2011 tmp u36 u39 u43) u36 u40 u44 u100 u151
    have q565922 : ¬f 34 → f 36 → f 39 → ¬f 40 → f 43 → ¬f 44 → f 83 → f 84 → f 91 → ¬f 100 → False := fun u34 u36 u39 u40 u43 u44 u83 u84 u91 u100 => q562610 u39 u83 u84 u91 (fun tmp => q565921 u34 u36 u39 u40 u43 u44 u100 tmp)
    have q565923 : ¬f 34 → f 36 → f 39 → ¬f 40 → f 43 → f 83 → f 84 → f 91 → ¬f 100 → False := fun u34 u36 u39 u40 u43 u83 u84 u91 u100 => q565922 u34 u36 u39 u40 u43 (fun tmp => q2636 u36 tmp) u83 u84 u91 u100
    have q565942 : f 91 → ¬f 92 → f 107 → ¬f 116 → False := fun u91 u92 u107 u116 => q442865 u91 u92 u107 (fun tmp => q6143 u107 tmp) u116
    have q567332 : f 43 → f 47 → ¬f 71 → ¬f 111 → False := fun u43 u47 u71 u111 => q117767 (fun tmp => q2844 tmp u43 u47) u71 u111
    have q567333 : f 43 → f 47 → ¬f 71 → False := fun u43 u47 u71 => q567332 u43 u47 u71 (fun tmp => q2848 u43 u47 tmp)
    have q568633 : f 71 → ¬f 110 → ¬f 111 → False := fun u71 u110 u111 => q6348 (fun tmp => q4489 u71 tmp) u110 u111
    have q568634 : f 43 → f 47 → f 71 → ¬f 110 → False := fun u43 u47 u71 u110 => q568633 u71 u110 (fun tmp => q2848 u43 u47 tmp)
    have q568635 : f 43 → f 47 → ¬f 110 → False := fun u43 u47 u110 => q567333 u43 u47 (fun tmp => q568634 u43 u47 tmp u110)
    have q569634 : c 15 6 → ¬c 19 6 → False := fun u806 u846 => q190575 u806 (fun tmp => q190584 tmp u846)
    have q569635 : c 15 6 → ¬c 21 6 → False := fun u806 u866 => q569634 u806 (fun tmp => q190593 tmp u866)
    have q569636 : ¬f 29 → ¬f 93 → c 13 5 → ¬c 21 6 → False := fun u29 u93 u785 u866 => q190658 u29 u93 u785 (fun tmp => q569635 tmp u866)
    have q569637 : ¬f 29 → ¬f 45 → ¬f 93 → ¬f 109 → c 13 5 → ¬c 23 7 → False := fun u29 u45 u93 u109 u785 u887 => q569636 u29 u93 u785 (fun tmp => q190646 u45 u109 tmp u887)
    have q571145 : ¬f 78 → ¬f 93 → f 103 → f 109 → ¬f 110 → ¬f 125 → False := fun u78 u93 u103 u109 u110 u125 => q97579 u109 u110 (fun tmp => q253533 u78 u93 u103 tmp) u125
    have q571770 : f 44 → ¬f 108 → False := fun u44 u108 => q155336 (fun tmp => q2636 tmp u44) u108
    have q571771 : f 44 → False := fun u44 => q571770 u44 (fun tmp => q508764 u44 tmp)
    have q572602 : f 18 → f 20 → ¬f 26 → ¬f 74 → f 90 → ¬f 92 → ¬f 94 → ¬f 122 → False := fun u18 u20 u26 u74 u90 u92 u94 u122 => q5354 u26 u74 (fun tmp => q231284 u18 u20 tmp u90) u90 u92 u94 u122
    have q573218 : ¬f 43 → ¬f 75 → ¬f 123 → False := fun u43 u75 u123 => q17314 u43 (fun tmp => q564602 u43 u75 tmp u123)
    have q577604 : ¬f 34 → f 36 → f 39 → ¬f 40 → f 83 → f 84 → f 91 → ¬f 100 → ¬f 107 → False := fun u34 u36 u39 u40 u83 u84 u91 u100 u107 => q17314 (fun tmp => q565923 u34 u36 u39 u40 tmp u83 u84 u91 u100) u107
    have q577605 : ¬f 34 → f 36 → f 39 → ¬f 40 → f 83 → f 84 → f 91 → ¬f 92 → ¬f 100 → ¬f 116 → False := fun u34 u36 u39 u40 u83 u84 u91 u92 u100 u116 => q577604 u34 u36 u39 u40 u83 u84 u91 u100 (fun tmp => q565942 u91 u92 tmp u116)
    have q577606 : ¬f 34 → f 39 → ¬f 40 → f 83 → f 84 → f 91 → ¬f 92 → ¬f 100 → ¬f 116 → False := fun u34 u39 u40 u83 u84 u91 u92 u100 u116 => q188348 (fun tmp => q577605 u34 tmp u39 u40 u83 u84 u91 u92 u100 u116) u116
    have q577607 : ¬f 34 → f 39 → ¬f 40 → f 83 → f 84 → f 91 → ¬f 92 → ¬f 116 → False := fun u34 u39 u40 u83 u84 u91 u92 u116 => q577606 u34 u39 u40 u83 u84 u91 u92 (fun tmp => q188221 u84 tmp) u116
    have q578078 : ¬f 36 → f 100 → False := fun u36 u100 => q188348 u36 (fun tmp => q6516 u100 tmp)
    have q581904 : ¬f 39 → ¬f 68 → ¬f 70 → f 79 → False := fun u39 u68 u70 u79 => q17310 u39 (fun tmp => q304008 u68 u70 u79 tmp)
    have q581905 : ¬f 39 → ¬f 68 → ¬f 70 → ¬f 93 → f 110 → False := fun u39 u68 u70 u93 u110 => q195006 (fun tmp => q581904 u39 u68 u70 tmp) u93 u110
    have q581906 : ¬f 39 → ¬f 68 → f 71 → ¬f 93 → f 110 → False := fun u39 u68 u71 u93 u110 => q581905 u39 u68 (fun tmp => q4482 tmp u71) u93 u110
    have q581907 : ¬f 39 → f 71 → ¬f 93 → f 110 → False := fun u39 u71 u93 u110 => q581906 u39 (fun tmp => q4486 tmp u71) u71 u93 u110
    have q581908 : f 43 → f 47 → f 71 → ¬f 93 → f 110 → False := fun u43 u47 u71 u93 u110 => q581907 (fun tmp => q2844 tmp u43 u47) u71 u93 u110
    have q581909 : f 43 → f 47 → f 71 → ¬f 93 → False := fun u43 u47 u71 u93 => q568635 u43 u47 (fun tmp => q581908 u43 u47 u71 u93 tmp)
    have q581910 : f 43 → f 47 → ¬f 93 → False := fun u43 u47 u93 => q567333 u43 u47 (fun tmp => q581909 u43 u47 tmp u93)
    have q591375 : f 18 → f 20 → ¬f 26 → f 30 → ¬f 74 → f 90 → ¬f 92 → ¬f 122 → False := fun u18 u20 u26 u30 u74 u90 u92 u122 => q572602 u18 u20 u26 u74 u90 u92 (fun tmp => q5527 u30 u90 tmp) u122
    have q591376 : f 18 → f 20 → ¬f 26 → f 30 → ¬f 74 → f 90 → ¬f 92 → False := fun u18 u20 u26 u30 u74 u90 u92 => q591375 u18 u20 u26 u30 u74 u90 u92 (fun tmp => q6769 u90 tmp)
    have q591377 : f 18 → f 20 → ¬f 26 → f 30 → ¬f 74 → ¬f 92 → False := fun u18 u20 u26 u30 u74 u92 => q17269 u26 (fun tmp => q591376 u18 u20 u26 u30 u74 tmp u92)
    have q591378 : f 10 → f 18 → f 20 → ¬f 26 → f 30 → ¬f 92 → False := fun u10 u18 u20 u26 u30 u92 => q591377 u18 u20 u26 u30 (fun tmp => q544 u10 tmp) u92
    have q591379 : f 10 → f 18 → f 20 → f 30 → ¬f 44 → ¬f 92 → ¬f 140 → False := fun u10 u18 u20 u30 u44 u92 u140 => q591378 u10 u18 u20 (fun tmp => q198540 tmp u44 u140) u30 u92
    have q591380 : f 10 → f 20 → ¬f 24 → ¬f 28 → f 30 → ¬f 44 → ¬f 52 → ¬f 84 → ¬f 92 → ¬f 140 → ¬f 148 → False := fun u10 u20 u24 u28 u30 u44 u52 u84 u92 u140 u148 => q158034 (fun tmp => q591379 u10 tmp u20 u30 u44 u92 u140) u24 u28 u52 u84 u148
    have q591381 : f 20 → ¬f 24 → ¬f 28 → f 30 → ¬f 44 → ¬f 52 → ¬f 84 → ¬f 92 → ¬f 140 → ¬f 148 → False := fun u20 u24 u28 u30 u44 u52 u84 u92 u140 u148 => q668 (fun tmp => q591380 tmp u20 u24 u28 u30 u44 u52 u84 u92 u140 u148) u28 u44 u140
    have q594918 : f 11 → f 27 → ¬f 43 → ¬f 123 → False := fun u11 u27 u43 u123 => q573218 u43 (fun tmp => q589 u11 u27 tmp) u123
    have q596229 : f 53 → c 24 7 → c 25 7 → False := fun u53 u897 u907 => q550517 (fun tmp => q112816 tmp u907) u53 u897
    have q596230 : c 24 7 → c 25 7 → False := fun u897 u907 => q510807 (fun tmp => q596229 tmp u897 u907) u897
    have q596231 : c 24 7 → False := fun u897 => q18560 u897 (fun tmp => q596230 u897 tmp)
    have q596236 : ¬f 2 → ¬f 3 → ¬f 14 → ¬f 15 → ¬f 78 → ¬f 79 → ¬c 8 6 → False := fun u2 u3 u14 u15 u78 u79 u736 => q190330 u2 u3 (fun tmp => q190683 u14 u15 u78 u79 tmp u736)
    have q596237 : ¬f 3 → f 10 → ¬f 14 → ¬f 15 → ¬f 78 → ¬f 79 → ¬c 8 6 → False := fun u3 u10 u14 u15 u78 u79 u736 => q596236 (fun tmp => q540 tmp u10) u3 u14 u15 u78 u79 u736
    have q596238 : f 10 → f 11 → ¬f 14 → ¬f 15 → f 27 → ¬f 78 → ¬f 79 → ¬c 8 6 → False := fun u10 u11 u14 u15 u27 u78 u79 u736 => q596237 (fun tmp => q585 tmp u11 u27) u10 u14 u15 u78 u79 u736
    have q596239 : f 10 → f 11 → ¬f 14 → f 27 → ¬f 78 → ¬f 79 → ¬c 8 6 → False := fun u10 u11 u14 u27 u78 u79 u736 => q596238 u10 u11 u14 (fun tmp => q582 u11 tmp u27) u27 u78 u79 u736
    have q596240 : f 11 → ¬f 14 → f 27 → ¬f 28 → ¬f 44 → ¬f 78 → ¬f 79 → ¬f 140 → ¬c 8 6 → False := fun u11 u14 u27 u28 u44 u78 u79 u140 u736 => q668 (fun tmp => q596239 tmp u11 u14 u27 u78 u79 u736) u28 u44 u140
    have q596241 : ¬f 14 → f 27 → ¬f 28 → ¬f 44 → ¬f 78 → ¬f 79 → ¬f 140 → ¬c 8 6 → False := fun u14 u27 u28 u44 u78 u79 u140 u736 => q669 (fun tmp => q596240 tmp u14 u27 u28 u44 u78 u79 u140 u736) u28 u44 u140
    have q596242 : f 27 → ¬f 28 → ¬f 44 → ¬f 78 → ¬f 79 → ¬f 140 → ¬c 8 6 → False := fun u27 u28 u44 u78 u79 u140 u736 => q596241 (fun tmp => q261332 tmp u28 u44 u140) u27 u28 u44 u78 u79 u140 u736
    have q596252 : f 27 → ¬f 28 → ¬f 44 → ¬f 78 → ¬f 79 → ¬f 140 → ¬c 10 7 → False := fun u27 u28 u44 u78 u79 u140 u757 => q596242 u27 u28 u44 u78 u79 u140 (fun tmp => q190537 tmp u757)
    have q596253 : f 27 → ¬f 28 → ¬f 44 → ¬f 78 → ¬f 79 → ¬f 140 → ¬c 12 7 → False := fun u27 u28 u44 u78 u79 u140 u777 => q596252 u27 u28 u44 u78 u79 u140 (fun tmp => q190546 tmp u777)
    have q596254 : f 27 → ¬f 28 → ¬f 44 → ¬f 78 → ¬f 79 → ¬f 140 → ¬c 14 7 → False := fun u27 u28 u44 u78 u79 u140 u797 => q596253 u27 u28 u44 u78 u79 u140 (fun tmp => q190556 tmp u797)
    have q596255 : f 27 → ¬f 28 → ¬f 44 → ¬f 78 → ¬f 79 → ¬f 140 → ¬c 15 7 → False := fun u27 u28 u44 u78 u79 u140 u807 => q596254 u27 u28 u44 u78 u79 u140 (fun tmp => q18350 tmp u807)
    have q596256 : f 27 → ¬f 28 → ¬f 44 → ¬f 78 → ¬f 79 → ¬f 140 → ¬c 17 7 → False := fun u27 u28 u44 u78 u79 u140 u827 => q596255 u27 u28 u44 u78 u79 u140 (fun tmp => q190579 tmp u827)
    have q596257 : f 27 → ¬f 28 → ¬f 44 → ¬f 78 → ¬f 79 → ¬f 140 → ¬c 19 7 → False := fun u27 u28 u44 u78 u79 u140 u847 => q596256 u27 u28 u44 u78 u79 u140 (fun tmp => q190588 tmp u847)
    have q596258 : f 27 → ¬f 28 → ¬f 44 → ¬f 78 → ¬f 79 → ¬f 140 → ¬c 21 7 → False := fun u27 u28 u44 u78 u79 u140 u867 => q596257 u27 u28 u44 u78 u79 u140 (fun tmp => q190596 tmp u867)
    have q596259 : f 27 → ¬f 28 → ¬f 44 → ¬f 78 → ¬f 79 → ¬f 140 → ¬c 23 7 → False := fun u27 u28 u44 u78 u79 u140 u887 => q596258 u27 u28 u44 u78 u79 u140 (fun tmp => q190604 tmp u887)
    have q596260 : f 27 → ¬f 28 → ¬f 44 → ¬f 78 → ¬f 79 → ¬f 140 → ¬c 24 7 → False := fun u27 u28 u44 u78 u79 u140 u897 => q596259 u27 u28 u44 u78 u79 u140 (fun tmp => q18539 tmp u897)
    have q596261 : f 27 → ¬f 28 → ¬f 44 → ¬f 78 → ¬f 79 → ¬f 140 → False := fun u27 u28 u44 u78 u79 u140 => q596260 u27 u28 u44 u78 u79 u140 (fun tmp => q596231 tmp)
    have q597600 : f 38 → ¬f 44 → ¬f 100 → f 116 → ¬f 164 → False := fun u38 u44 u100 u116 u164 => q195266 u38 u44 (fun tmp => q6518 tmp u116) u100 u164
    have q597601 : f 38 → ¬f 44 → f 116 → ¬f 118 → ¬f 164 → False := fun u38 u44 u116 u118 u164 => q597600 u38 u44 (fun tmp => q82445 tmp u118) u116 u164
    have q600511 : ¬f 36 → False := fun u36 => q17306 u36 (fun tmp => q578078 u36 tmp)
    have q600512 : f 38 → f 40 → False := fun u38 u40 => q600511 (fun tmp => q2360 tmp u38 u40)
    have q601067 : f 40 → False := fun u40 => q516612 (fun tmp => q600512 tmp u40)
    have q601435 : ¬f 78 → ¬f 79 → ¬f 93 → f 103 → ¬f 110 → ¬f 125 → False := fun u78 u79 u93 u103 u110 u125 => q4757 u78 u79 u93 (fun tmp => q571145 u78 u93 u103 tmp u110 u125)
    have q601436 : ¬f 78 → ¬f 79 → ¬f 93 → f 94 → f 103 → ¬f 110 → f 118 → False := fun u78 u79 u93 u94 u103 u110 u118 => q601435 u78 u79 u93 u103 u110 (fun tmp => q6933 u94 u118 tmp)
    have q601437 : ¬f 79 → f 90 → ¬f 93 → f 94 → f 103 → ¬f 110 → f 118 → False := fun u79 u90 u93 u94 u103 u110 u118 => q601436 (fun tmp => q5525 tmp u90 u94) u79 u93 u94 u103 u110 u118
    have q601442 : ¬f 79 → f 90 → ¬f 93 → f 94 → f 103 → f 118 → False := fun u79 u90 u93 u94 u103 u118 => q601437 u79 u90 u93 u94 u103 (fun tmp => q195006 u79 u93 tmp) u118
    have q601446 : ¬f 6 → f 15 → f 23 → ¬f 24 → ¬f 40 → f 43 → ¬f 47 → ¬f 79 → False := fun u6 u15 u23 u24 u40 u43 u47 u79 => q517707 u6 (fun tmp => q583 tmp u15 u43) u15 u23 u24 u40 u47 u79
    have q601452 : ¬f 45 → f 61 → ¬f 93 → ¬f 109 → f 125 → c 13 5 → ¬c 23 7 → False := fun u45 u61 u93 u109 u125 u785 u887 => q569637 (fun tmp => q3850 tmp u61 u125) u45 u93 u109 u785 u887
    have q601453 : f 61 → ¬f 93 → ¬f 109 → f 125 → c 13 5 → ¬c 23 7 → False := fun u61 u93 u109 u125 u785 u887 => q601452 (fun tmp => q3849 tmp u61 u125) u61 u93 u109 u125 u785 u887
    have q601454 : ¬f 93 → ¬f 109 → f 125 → c 13 5 → ¬c 23 7 → False := fun u93 u109 u125 u785 u887 => q6915 (fun tmp => q601453 tmp u93 u109 u125 u785 u887) u93 u109 u125
    have q601457 : ¬f 93 → ¬f 109 → f 125 → c 13 5 → ¬c 24 7 → False := fun u93 u109 u125 u785 u897 => q601454 u93 u109 u125 u785 (fun tmp => q18539 tmp u897)
    have q601458 : ¬f 93 → ¬f 109 → f 125 → c 13 5 → False := fun u93 u109 u125 u785 => q601457 u93 u109 u125 u785 (fun tmp => q596231 tmp)
    have q601460 : ¬f 20 → ¬f 34 → f 39 → ¬f 40 → ¬f 68 → f 84 → f 91 → ¬f 92 → ¬f 116 → False := fun u20 u34 u39 u40 u68 u84 u91 u92 u116 => q67320 u20 u68 (fun tmp => q577607 u34 u39 u40 tmp u84 u91 u92 u116) u84 u92
    have q601461 : ¬f 20 → ¬f 34 → ¬f 40 → ¬f 68 → ¬f 71 → f 84 → f 91 → ¬f 92 → ¬f 111 → ¬f 116 → False := fun u20 u34 u40 u68 u71 u84 u91 u92 u111 u116 => q117767 (fun tmp => q601460 u20 u34 tmp u40 u68 u84 u91 u92 u116) u71 u111
    have q601462 : ¬f 20 → ¬f 34 → ¬f 40 → ¬f 71 → f 80 → f 84 → f 91 → ¬f 92 → ¬f 111 → ¬f 116 → False := fun u20 u34 u40 u71 u80 u84 u91 u92 u111 u116 => q601461 u20 u34 u40 (fun tmp => q4505 tmp u80) u71 u84 u91 u92 u111 u116
    have q601463 : ¬f 20 → ¬f 34 → ¬f 40 → f 80 → f 84 → f 91 → ¬f 92 → ¬f 111 → ¬f 116 → False := fun u20 u34 u40 u80 u84 u91 u92 u111 u116 => q601462 u20 u34 u40 (fun tmp => q4489 tmp u80) u80 u84 u91 u92 u111 u116
    have q601464 : ¬f 20 → ¬f 34 → ¬f 40 → f 80 → f 84 → f 91 → ¬f 92 → f 103 → f 109 → ¬f 116 → False := fun u20 u34 u40 u80 u84 u91 u92 u103 u109 u116 => q601463 u20 u34 u40 u80 u84 u91 u92 (fun tmp => q6269 u103 u109 tmp) u116
    have q601465 : ¬f 20 → ¬f 34 → ¬f 40 → f 84 → f 91 → ¬f 92 → f 103 → f 109 → ¬f 110 → ¬f 116 → False := fun u20 u34 u40 u84 u91 u92 u103 u109 u110 u116 => q228938 (fun tmp => q601464 u20 u34 u40 tmp u84 u91 u92 u103 u109 u116) u103 u109 u110
    have q601466 : ¬f 20 → ¬f 34 → ¬f 40 → f 84 → f 91 → ¬f 92 → ¬f 93 → f 103 → ¬f 110 → ¬f 116 → f 125 → c 13 5 → False := fun u20 u34 u40 u84 u91 u92 u93 u103 u110 u116 u125 u785 => q601458 u93 (fun tmp => q601465 u20 u34 u40 u84 u91 u92 u103 tmp u110 u116) u125 u785
    have q601467 : ¬f 20 → ¬f 34 → ¬f 40 → f 84 → f 91 → ¬f 92 → ¬f 93 → f 103 → ¬f 110 → ¬f 116 → f 125 → c 11 5 → False := fun u20 u34 u40 u84 u91 u92 u93 u103 u110 u116 u125 u765 => q190553 u765 (fun tmp => q601466 u20 u34 u40 u84 u91 u92 u93 u103 u110 u116 u125 tmp)
    have q601468 : ¬f 20 → ¬f 34 → ¬f 40 → f 84 → f 91 → ¬f 92 → ¬f 93 → f 103 → ¬f 110 → ¬f 116 → f 125 → c 10 5 → False := fun u20 u34 u40 u84 u91 u92 u93 u103 u110 u116 u125 u755 => q18262 u755 (fun tmp => q601467 u20 u34 u40 u84 u91 u92 u93 u103 u110 u116 u125 tmp)
    have q601469 : ¬f 20 → ¬f 34 → ¬f 40 → f 84 → f 91 → ¬f 92 → ¬f 93 → f 103 → ¬f 110 → ¬f 116 → f 125 → c 8 4 → False := fun u20 u34 u40 u84 u91 u92 u93 u103 u110 u116 u125 u734 => q190532 u734 (fun tmp => q601468 u20 u34 u40 u84 u91 u92 u93 u103 u110 u116 u125 tmp)
    have q601470 : ¬f 15 → ¬f 20 → ¬f 34 → ¬f 40 → ¬f 79 → f 84 → f 91 → ¬f 92 → ¬f 93 → f 103 → ¬f 110 → ¬f 116 → f 125 → c 7 3 → False := fun u15 u20 u34 u40 u79 u84 u91 u92 u93 u103 u110 u116 u125 u723 => q190680 u15 u79 u723 (fun tmp => q601469 u20 u34 u40 u84 u91 u92 u93 u103 u110 u116 u125 tmp)
    have q601471 : ¬f 6 → ¬f 20 → f 23 → ¬f 24 → ¬f 34 → ¬f 40 → f 43 → ¬f 47 → ¬f 79 → f 84 → f 91 → ¬f 92 → ¬f 93 → f 103 → ¬f 110 → ¬f 116 → f 125 → c 7 3 → False := fun u6 u20 u23 u24 u34 u40 u43 u47 u79 u84 u91 u92 u93 u103 u110 u116 u125 u723 => q601470 (fun tmp => q601446 u6 tmp u23 u24 u40 u43 u47 u79) u20 u34 u40 u79 u84 u91 u92 u93 u103 u110 u116 u125 u723
    have q601472 : ¬f 6 → ¬f 20 → f 23 → ¬f 24 → ¬f 34 → ¬f 40 → f 43 → ¬f 47 → ¬f 79 → f 84 → f 91 → ¬f 92 → ¬f 93 → ¬f 94 → f 103 → ¬f 110 → ¬f 116 → ¬f 122 → c 7 3 → False := fun u6 u20 u23 u24 u34 u40 u43 u47 u79 u84 u91 u92 u93 u94 u103 u110 u116 u122 u723 => q6961 u94 u110 u122 (fun tmp => q601471 u6 u20 u23 u24 u34 u40 u43 u47 u79 u84 u91 u92 u93 u103 u110 u116 tmp u723)
    have q601473 : ¬f 6 → ¬f 20 → f 23 → ¬f 24 → ¬f 34 → ¬f 40 → f 43 → ¬f 47 → ¬f 79 → f 84 → f 90 → f 91 → ¬f 92 → ¬f 93 → f 103 → ¬f 110 → ¬f 116 → f 118 → ¬f 122 → c 7 3 → False := fun u6 u20 u23 u24 u34 u40 u43 u47 u79 u84 u90 u91 u92 u93 u103 u110 u116 u118 u122 u723 => q601472 u6 u20 u23 u24 u34 u40 u43 u47 u79 u84 u91 u92 u93 (fun tmp => q601442 u79 u90 u93 tmp u103 u118) u103 u110 u116 u122 u723
    have q601474 : ¬f 6 → ¬f 20 → f 23 → ¬f 24 → ¬f 34 → ¬f 40 → f 43 → ¬f 47 → ¬f 55 → ¬f 79 → f 84 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 110 → ¬f 116 → f 118 → f 119 → ¬f 122 → c 7 3 → False := fun u6 u20 u23 u24 u34 u40 u43 u47 u55 u79 u84 u87 u90 u91 u92 u93 u110 u116 u118 u119 u122 u723 => q6657 u55 u87 (fun tmp => q601473 u6 u20 u23 u24 u34 u40 u43 u47 u79 u84 u90 u91 u92 u93 tmp u110 u116 u118 u122 u723) u119
    have q601475 : ¬f 6 → ¬f 20 → ¬f 24 → ¬f 34 → ¬f 40 → f 43 → ¬f 47 → ¬f 55 → ¬f 79 → f 84 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 110 → ¬f 116 → f 118 → f 119 → ¬f 122 → c 7 3 → False := fun u6 u20 u24 u34 u40 u43 u47 u55 u79 u84 u87 u90 u91 u92 u93 u110 u116 u118 u119 u122 u723 => q17255 (fun tmp => q601474 u6 u20 tmp u24 u34 u40 u43 u47 u55 u79 u84 u87 u90 u91 u92 u93 u110 u116 u118 u119 u122 u723) u87
    have q601479 : ¬f 6 → ¬f 20 → ¬f 24 → ¬f 34 → ¬f 40 → f 43 → ¬f 47 → ¬f 55 → ¬f 79 → f 84 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 110 → ¬f 116 → f 118 → f 119 → ¬f 122 → c 6 3 → False := fun u6 u20 u24 u34 u40 u43 u47 u55 u79 u84 u87 u90 u91 u92 u93 u110 u116 u118 u119 u122 u713 => q18174 u713 (fun tmp => q601475 u6 u20 u24 u34 u40 u43 u47 u55 u79 u84 u87 u90 u91 u92 u93 u110 u116 u118 u119 u122 tmp)
    have q601480 : ¬f 6 → ¬f 20 → ¬f 24 → ¬f 34 → ¬f 40 → f 43 → ¬f 47 → ¬f 55 → ¬f 79 → f 84 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 110 → ¬f 116 → f 118 → f 119 → ¬f 122 → c 4 2 → False := fun u6 u20 u24 u34 u40 u43 u47 u55 u79 u84 u87 u90 u91 u92 u93 u110 u116 u118 u119 u122 u692 => q190518 u692 (fun tmp => q601479 u6 u20 u24 u34 u40 u43 u47 u55 u79 u84 u87 u90 u91 u92 u93 u110 u116 u118 u119 u122 tmp)
    have q601481 : ¬f 6 → ¬f 20 → ¬f 24 → ¬f 34 → ¬f 40 → f 43 → ¬f 47 → ¬f 55 → ¬f 79 → f 84 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 110 → ¬f 116 → f 118 → f 119 → ¬f 122 → False := fun u6 u20 u24 u34 u40 u43 u47 u55 u79 u84 u87 u90 u91 u92 u93 u110 u116 u118 u119 u122 => q422229 (fun tmp => q601480 u6 u20 u24 u34 u40 u43 u47 u55 u79 u84 u87 u90 u91 u92 u93 u110 u116 u118 u119 u122 tmp)
    have q601492 : ¬f 6 → ¬f 20 → ¬f 24 → ¬f 34 → f 43 → ¬f 47 → ¬f 55 → ¬f 79 → f 84 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 110 → ¬f 116 → f 118 → f 119 → ¬f 122 → False := fun u6 u20 u24 u34 u43 u47 u55 u79 u84 u87 u90 u91 u92 u93 u110 u116 u118 u119 u122 => q601481 u6 u20 u24 u34 (fun tmp => q601067 tmp) u43 u47 u55 u79 u84 u87 u90 u91 u92 u93 u110 u116 u118 u119 u122
    have q601493 : ¬f 6 → ¬f 20 → ¬f 24 → f 36 → f 38 → f 43 → ¬f 47 → ¬f 55 → ¬f 79 → f 84 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 110 → ¬f 116 → f 118 → f 119 → ¬f 122 → False := fun u6 u20 u24 u36 u38 u43 u47 u55 u79 u84 u87 u90 u91 u92 u93 u110 u116 u118 u119 u122 => q601492 u6 u20 u24 (fun tmp => q1953 tmp u36 u38) u43 u47 u55 u79 u84 u87 u90 u91 u92 u93 u110 u116 u118 u119 u122
    have q601494 : ¬f 6 → ¬f 20 → ¬f 24 → f 38 → f 43 → ¬f 47 → ¬f 55 → ¬f 79 → f 84 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 110 → ¬f 116 → f 118 → f 119 → ¬f 122 → False := fun u6 u20 u24 u38 u43 u47 u55 u79 u84 u87 u90 u91 u92 u93 u110 u116 u118 u119 u122 => q188348 (fun tmp => q601493 u6 u20 u24 tmp u38 u43 u47 u55 u79 u84 u87 u90 u91 u92 u93 u110 u116 u118 u119 u122) u116
    have q601495 : ¬f 6 → ¬f 20 → ¬f 24 → f 43 → ¬f 47 → ¬f 55 → ¬f 79 → f 84 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 110 → ¬f 116 → f 118 → f 119 → ¬f 122 → False := fun u6 u20 u24 u43 u47 u55 u79 u84 u87 u90 u91 u92 u93 u110 u116 u118 u119 u122 => q516612 (fun tmp => q601494 u6 u20 u24 tmp u43 u47 u55 u79 u84 u87 u90 u91 u92 u93 u110 u116 u118 u119 u122)
    have q601498 : ¬f 6 → ¬f 20 → ¬f 24 → f 43 → ¬f 47 → ¬f 79 → f 84 → ¬f 87 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 110 → ¬f 116 → f 118 → f 119 → ¬f 122 → False := fun u6 u20 u24 u43 u47 u79 u84 u87 u90 u91 u92 u93 u110 u116 u118 u119 u122 => q601495 u6 u20 u24 u43 u47 (fun tmp => q142163 tmp u119) u79 u84 u87 u90 u91 u92 u93 u110 u116 u118 u119 u122
    have q601501 : ¬f 6 → ¬f 20 → ¬f 24 → f 43 → ¬f 47 → ¬f 59 → ¬f 79 → f 84 → ¬f 87 → f 90 → ¬f 92 → ¬f 93 → ¬f 107 → ¬f 110 → ¬f 116 → f 118 → f 119 → ¬f 122 → f 123 → False := fun u6 u20 u24 u43 u47 u59 u79 u84 u87 u90 u92 u93 u107 u110 u116 u118 u119 u122 u123 => q6830 u59 (fun tmp => q601498 u6 u20 u24 u43 u47 u79 u84 u87 u90 tmp u92 u93 u110 u116 u118 u119 u122) u107 u123
    have q601502 : ¬f 6 → ¬f 20 → ¬f 24 → f 43 → ¬f 47 → ¬f 79 → f 84 → ¬f 87 → f 90 → ¬f 92 → ¬f 93 → ¬f 107 → ¬f 110 → ¬f 116 → f 118 → f 119 → ¬f 122 → f 123 → False := fun u6 u20 u24 u43 u47 u79 u84 u87 u90 u92 u93 u107 u110 u116 u118 u119 u122 u123 => q601501 u6 u20 u24 u43 u47 (fun tmp => q3709 u43 tmp u123) u79 u84 u87 u90 u92 u93 u107 u110 u116 u118 u119 u122 u123
    have q601503 : ¬f 6 → ¬f 20 → ¬f 24 → ¬f 47 → ¬f 79 → f 84 → ¬f 87 → f 90 → ¬f 92 → ¬f 93 → ¬f 107 → ¬f 110 → ¬f 116 → f 118 → f 119 → ¬f 122 → f 123 → False := fun u6 u20 u24 u47 u79 u84 u87 u90 u92 u93 u107 u110 u116 u118 u119 u122 u123 => q17314 (fun tmp => q601502 u6 u20 u24 tmp u47 u79 u84 u87 u90 u92 u93 u107 u110 u116 u118 u119 u122 u123) u107
    have q601504 : ¬f 6 → ¬f 20 → ¬f 24 → ¬f 47 → ¬f 79 → f 84 → ¬f 87 → f 90 → ¬f 92 → ¬f 93 → ¬f 107 → ¬f 110 → ¬f 116 → f 118 → f 119 → ¬f 122 → False := fun u6 u20 u24 u47 u79 u84 u87 u90 u92 u93 u107 u110 u116 u118 u119 u122 => q6877 u92 u116 u122 (fun tmp => q601503 u6 u20 u24 u47 u79 u84 u87 u90 u92 u93 u107 u110 u116 u118 u119 u122 tmp)
    have q601505 : ¬f 6 → ¬f 20 → ¬f 24 → ¬f 47 → ¬f 79 → f 84 → ¬f 87 → f 90 → ¬f 92 → ¬f 93 → f 108 → ¬f 110 → ¬f 116 → f 118 → f 119 → ¬f 122 → False := fun u6 u20 u24 u47 u79 u84 u87 u90 u92 u93 u108 u110 u116 u118 u119 u122 => q601504 u6 u20 u24 u47 u79 u84 u87 u90 u92 u93 (fun tmp => q6143 tmp u108) u110 u116 u118 u119 u122
    have q601506 : ¬f 6 → ¬f 20 → ¬f 24 → ¬f 47 → ¬f 79 → f 84 → ¬f 87 → f 90 → ¬f 92 → ¬f 93 → ¬f 110 → ¬f 116 → f 118 → f 119 → ¬f 122 → False := fun u6 u20 u24 u47 u79 u84 u87 u90 u92 u93 u110 u116 u118 u119 u122 => q6873 u92 (fun tmp => q601505 u6 u20 u24 u47 u79 u84 u87 u90 u92 u93 tmp u110 u116 u118 u119 u122) u116 u122
    have q601507 : ¬f 6 → ¬f 20 → ¬f 24 → ¬f 47 → ¬f 79 → f 84 → ¬f 87 → f 90 → ¬f 92 → ¬f 93 → ¬f 110 → ¬f 116 → f 118 → f 119 → False := fun u6 u20 u24 u47 u79 u84 u87 u90 u92 u93 u110 u116 u118 u119 => q601506 u6 u20 u24 u47 u79 u84 u87 u90 u92 u93 u110 u116 u118 u119 (fun tmp => q6769 u90 tmp)
    have q601515 : ¬f 6 → ¬f 20 → ¬f 24 → ¬f 47 → ¬f 79 → ¬f 87 → f 90 → ¬f 92 → ¬f 93 → ¬f 110 → ¬f 116 → f 118 → f 119 → False := fun u6 u20 u24 u47 u79 u87 u90 u92 u93 u110 u116 u118 u119 => q17224 u20 (fun tmp => q601507 u6 u20 u24 u47 u79 tmp u87 u90 u92 u93 u110 u116 u118 u119)
    have q601516 : ¬f 6 → ¬f 20 → ¬f 24 → ¬f 47 → ¬f 79 → ¬f 87 → f 90 → ¬f 92 → ¬f 93 → ¬f 116 → f 118 → f 119 → False := fun u6 u20 u24 u47 u79 u87 u90 u92 u93 u116 u118 u119 => q601515 u6 u20 u24 u47 u79 u87 u90 u92 u93 (fun tmp => q195006 u79 u93 tmp) u116 u118 u119
    have q601520 : f 30 → f 46 → f 90 → f 109 → ¬f 122 → ¬f 125 → False := fun u30 u46 u90 u109 u122 u125 => q94842 u46 (fun tmp => q5527 u30 u90 tmp) u109 u122 u125
    have q601521 : f 30 → f 46 → ¬f 80 → f 90 → f 109 → ¬f 122 → False := fun u30 u46 u80 u90 u109 u122 => q601520 u30 u46 u90 u109 u122 (fun tmp => q304282 u80 u109 tmp)
    have q601522 : f 30 → f 36 → ¬f 80 → f 90 → f 109 → f 118 → ¬f 122 → ¬f 166 → False := fun u30 u36 u80 u90 u109 u118 u122 u166 => q545856 u36 (fun tmp => q601521 u30 tmp u80 u90 u109 u122) u118 u166
    have q601523 : ¬f 6 → ¬f 18 → f 22 → ¬f 24 → f 36 → ¬f 54 → ¬f 80 → ¬f 86 → f 90 → f 109 → f 118 → ¬f 122 → ¬f 150 → ¬f 166 → False := fun u6 u18 u22 u24 u36 u54 u80 u86 u90 u109 u118 u122 u150 u166 => q1245 u6 u18 u22 u24 (fun tmp => q601522 tmp u36 u80 u90 u109 u118 u122 u166) u54 u86 u150
    have q601524 : ¬f 6 → ¬f 18 → f 22 → ¬f 24 → f 36 → ¬f 47 → ¬f 54 → ¬f 79 → ¬f 80 → ¬f 86 → f 90 → ¬f 103 → ¬f 107 → f 111 → f 118 → ¬f 122 → ¬f 150 → ¬f 166 → False := fun u6 u18 u22 u24 u36 u47 u54 u79 u80 u86 u90 u103 u107 u111 u118 u122 u150 u166 => q6303 u47 u79 u103 u107 (fun tmp => q601523 u6 u18 u22 u24 u36 u54 u80 u86 u90 tmp u118 u122 u150 u166) u111
    have q601525 : ¬f 6 → ¬f 18 → f 22 → ¬f 24 → f 36 → ¬f 47 → ¬f 54 → ¬f 79 → ¬f 80 → ¬f 86 → f 90 → ¬f 103 → ¬f 107 → f 111 → f 118 → ¬f 122 → f 164 → ¬f 166 → False := fun u6 u18 u22 u24 u36 u47 u54 u79 u80 u86 u90 u103 u107 u111 u118 u122 u164 u166 => q601524 u6 u18 u22 u24 u36 u47 u54 u79 u80 u86 u90 u103 u107 u111 u118 u122 (fun tmp => q2133 tmp u164) u166
    have q601526 : ¬f 6 → ¬f 18 → f 22 → ¬f 24 → f 36 → ¬f 47 → ¬f 54 → ¬f 79 → ¬f 80 → ¬f 86 → f 90 → ¬f 103 → ¬f 107 → f 111 → f 118 → ¬f 122 → f 164 → False := fun u6 u18 u22 u24 u36 u47 u54 u79 u80 u86 u90 u103 u107 u111 u118 u122 u164 => q601525 u6 u18 u22 u24 u36 u47 u54 u79 u80 u86 u90 u103 u107 u111 u118 u122 u164 (fun tmp => q2275 u164 tmp)
    have q601527 : ¬f 6 → f 22 → ¬f 24 → f 36 → ¬f 47 → ¬f 54 → ¬f 79 → ¬f 80 → f 82 → f 84 → ¬f 86 → f 90 → ¬f 103 → ¬f 107 → f 111 → f 118 → ¬f 122 → f 164 → False := fun u6 u22 u24 u36 u47 u54 u79 u80 u82 u84 u86 u90 u103 u107 u111 u118 u122 u164 => q601526 u6 (fun tmp => q4970 tmp u82 u84 u90) u22 u24 u36 u47 u54 u79 u80 u86 u90 u103 u107 u111 u118 u122 u164
    have q601528 : ¬f 6 → f 22 → ¬f 24 → f 36 → ¬f 47 → ¬f 54 → ¬f 79 → ¬f 80 → f 82 → f 84 → ¬f 86 → f 90 → ¬f 103 → ¬f 107 → ¬f 110 → f 118 → ¬f 122 → f 164 → False := fun u6 u22 u24 u36 u47 u54 u79 u80 u82 u84 u86 u90 u103 u107 u110 u118 u122 u164 => q6348 u80 u110 (fun tmp => q601527 u6 u22 u24 u36 u47 u54 u79 u80 u82 u84 u86 u90 u103 u107 tmp u118 u122 u164)
    have q601529 : ¬f 6 → f 22 → ¬f 24 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 79 → ¬f 80 → f 82 → f 84 → ¬f 86 → f 90 → ¬f 100 → ¬f 103 → ¬f 107 → ¬f 110 → f 118 → ¬f 122 → False := fun u6 u22 u24 u34 u35 u36 u40 u44 u47 u54 u79 u80 u82 u84 u86 u90 u100 u103 u107 u110 u118 u122 => q2114 u34 u35 u36 u40 u44 u100 (fun tmp => q601528 u6 u22 u24 u36 u47 u54 u79 u80 u82 u84 u86 u90 u103 u107 u110 u118 u122 tmp)
    have q601530 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 79 → ¬f 80 → ¬f 83 → f 84 → ¬f 86 → f 90 → ¬f 92 → ¬f 100 → ¬f 103 → ¬f 107 → ¬f 110 → ¬f 116 → f 118 → ¬f 122 → False := fun u6 u20 u22 u24 u34 u35 u36 u40 u44 u47 u54 u79 u80 u83 u84 u86 u90 u92 u100 u103 u107 u110 u116 u118 u122 => q5084 u20 (fun tmp => q601529 u6 u22 u24 u34 u35 u36 u40 u44 u47 u54 u79 u80 tmp u84 u86 u90 u100 u103 u107 u110 u118 u122) u83 u84 u92 u116
    have q601531 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 47 → ¬f 54 → f 68 → ¬f 79 → ¬f 83 → f 84 → ¬f 86 → f 90 → ¬f 92 → ¬f 100 → ¬f 103 → ¬f 107 → ¬f 110 → ¬f 116 → f 118 → ¬f 122 → False := fun u6 u20 u22 u24 u34 u35 u36 u40 u44 u47 u54 u68 u79 u83 u84 u86 u90 u92 u100 u103 u107 u110 u116 u118 u122 => q601530 u6 u20 u22 u24 u34 u35 u36 u40 u44 u47 u54 u79 (fun tmp => q4505 u68 tmp) u83 u84 u86 u90 u92 u100 u103 u107 u110 u116 u118 u122
    have q601532 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 34 → f 36 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → f 68 → ¬f 79 → ¬f 83 → f 84 → ¬f 86 → f 90 → ¬f 92 → ¬f 100 → ¬f 103 → ¬f 107 → ¬f 110 → ¬f 116 → f 118 → ¬f 122 → False := fun u6 u20 u22 u24 u34 u36 u39 u40 u43 u44 u47 u54 u68 u79 u83 u84 u86 u90 u92 u100 u103 u107 u110 u116 u118 u122 => q601531 u6 u20 u22 u24 u34 (fun tmp => q2011 tmp u36 u39 u43) u36 u40 u44 u47 u54 u68 u79 u83 u84 u86 u90 u92 u100 u103 u107 u110 u116 u118 u122
    have q601533 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 34 → f 36 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → f 68 → ¬f 79 → ¬f 83 → f 84 → ¬f 86 → f 87 → f 90 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 110 → ¬f 116 → f 118 → ¬f 122 → False := fun u6 u20 u22 u24 u34 u36 u39 u40 u43 u44 u47 u54 u68 u79 u83 u84 u86 u87 u90 u92 u100 u107 u110 u116 u118 u122 => q601532 u6 u20 u22 u24 u34 u36 u39 u40 u43 u44 u47 u54 u68 u79 u83 u84 u86 u90 u92 u100 (fun tmp => q354104 u87 tmp u116) u107 u110 u116 u118 u122
    have q601534 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 34 → f 36 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → f 68 → ¬f 79 → f 84 → ¬f 86 → f 87 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 110 → ¬f 116 → f 118 → ¬f 122 → False := fun u6 u20 u22 u24 u34 u36 u39 u40 u43 u44 u47 u54 u68 u79 u84 u86 u87 u90 u91 u92 u100 u107 u110 u116 u118 u122 => q601533 u6 u20 u22 u24 u34 u36 u39 u40 u43 u44 u47 u54 u68 u79 (fun tmp => q5002 tmp u84 u87 u91) u84 u86 u87 u90 u92 u100 u107 u110 u116 u118 u122
    have q601535 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 34 → f 36 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 79 → f 84 → ¬f 86 → f 87 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 110 → ¬f 116 → f 118 → ¬f 122 → False := fun u6 u20 u22 u24 u34 u36 u39 u40 u43 u44 u47 u54 u79 u84 u86 u87 u90 u91 u92 u100 u107 u110 u116 u118 u122 => q517513 u20 (fun tmp => q601534 u6 u20 u22 u24 u34 u36 u39 u40 u43 u44 u47 u54 tmp u79 u84 u86 u87 u90 u91 u92 u100 u107 u110 u116 u118 u122) u87 u91 u92 u116
    have q601536 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 34 → f 36 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 79 → f 84 → ¬f 86 → f 87 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 110 → ¬f 116 → f 118 → ¬f 122 → False := fun u6 u20 u22 u24 u34 u36 u40 u43 u44 u47 u54 u79 u84 u86 u87 u90 u91 u92 u100 u107 u110 u116 u118 u122 => q128560 (fun tmp => q601535 u6 u20 u22 u24 u34 u36 tmp u40 u43 u44 u47 u54 u79 u84 u86 u87 u90 u91 u92 u100 u107 u110 u116 u118 u122) u87
    have q601537 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 34 → f 36 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 79 → f 84 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 107 → ¬f 110 → ¬f 116 → f 118 → f 119 → ¬f 122 → False := fun u6 u20 u22 u24 u34 u36 u40 u43 u44 u47 u54 u79 u84 u86 u90 u91 u92 u93 u100 u107 u110 u116 u118 u119 u122 => q601516 u6 u20 u24 u47 u79 (fun tmp => q601536 u6 u20 u22 u24 u34 u36 u40 u43 u44 u47 u54 u79 u84 u86 tmp u90 u91 u92 u100 u107 u110 u116 u118 u122) u90 u92 u93 u116 u118 u119
    have q601538 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 34 → f 36 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 79 → f 84 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 107 → ¬f 116 → f 118 → f 119 → ¬f 122 → False := fun u6 u20 u22 u24 u34 u36 u40 u43 u44 u47 u54 u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 u118 u119 u122 => q601537 u6 u20 u22 u24 u34 u36 u40 u43 u44 u47 u54 u79 u84 u86 u90 u91 u92 u93 u100 u107 (fun tmp => q195006 u79 u93 tmp) u116 u118 u119 u122
    have q601542 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 34 → f 36 → ¬f 40 → f 43 → ¬f 47 → ¬f 54 → ¬f 79 → f 84 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 107 → ¬f 116 → f 118 → f 119 → ¬f 122 → False := fun u6 u20 u22 u24 u34 u36 u40 u43 u47 u54 u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 u118 u119 u122 => q601538 u6 u20 u22 u24 u34 u36 u40 u43 (fun tmp => q571771 tmp) u47 u54 u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 u118 u119 u122
    have q601543 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 34 → f 36 → f 43 → ¬f 47 → ¬f 54 → ¬f 79 → f 84 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 107 → ¬f 116 → f 118 → f 119 → ¬f 122 → False := fun u6 u20 u22 u24 u34 u36 u43 u47 u54 u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 u118 u119 u122 => q601542 u6 u20 u22 u24 u34 u36 (fun tmp => q601067 tmp) u43 u47 u54 u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 u118 u119 u122
    have q601545 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 34 → f 36 → f 43 → ¬f 47 → ¬f 54 → ¬f 79 → f 84 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 107 → ¬f 116 → f 118 → ¬f 122 → False := fun u6 u20 u22 u24 u34 u36 u43 u47 u54 u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 u118 u122 => q6701 u116 (fun tmp => q601543 u6 u20 u22 u24 u34 u36 u43 u47 u54 u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 u118 tmp u122)
    have q601546 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → f 36 → f 38 → f 43 → ¬f 47 → ¬f 54 → ¬f 79 → f 84 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 107 → ¬f 116 → f 118 → ¬f 122 → False := fun u6 u20 u22 u24 u36 u38 u43 u47 u54 u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 u118 u122 => q601545 u6 u20 u22 u24 (fun tmp => q1953 tmp u36 u38) u36 u43 u47 u54 u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 u118 u122
    have q601547 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → f 38 → f 43 → ¬f 47 → ¬f 54 → ¬f 79 → f 84 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 107 → ¬f 116 → f 118 → ¬f 122 → False := fun u6 u20 u22 u24 u38 u43 u47 u54 u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 u118 u122 => q188348 (fun tmp => q601546 u6 u20 u22 u24 tmp u38 u43 u47 u54 u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 u118 u122) u116
    have q601548 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → f 38 → f 43 → ¬f 47 → ¬f 79 → f 84 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 107 → ¬f 116 → f 118 → ¬f 122 → False := fun u6 u20 u22 u24 u38 u43 u47 u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 u118 u122 => q601547 u6 u20 u22 u24 u38 u43 u47 (fun tmp => q6600 tmp u118) u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 u118 u122
    have q601549 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → f 38 → f 43 → ¬f 47 → ¬f 79 → f 84 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 107 → ¬f 116 → ¬f 122 → False := fun u6 u20 u22 u24 u38 u43 u47 u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 u122 => q6700 u116 (fun tmp => q601548 u6 u20 u22 u24 u38 u43 u47 u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 tmp u122)
    have q601550 : ¬f 6 → ¬f 20 → f 22 → f 38 → f 43 → ¬f 47 → ¬f 79 → f 84 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 107 → ¬f 116 → ¬f 122 → False := fun u6 u20 u22 u38 u43 u47 u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 u122 => q601549 u6 u20 u22 (fun tmp => q1346 u22 tmp) u38 u43 u47 u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 u122
    have q601551 : ¬f 20 → f 22 → f 38 → f 43 → ¬f 47 → ¬f 79 → f 84 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 107 → ¬f 116 → ¬f 122 → False := fun u20 u22 u38 u43 u47 u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 u122 => q601550 (fun tmp => q321 tmp u22 u38) u20 u22 u38 u43 u47 u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 u122
    have q601552 : ¬f 20 → f 38 → f 43 → ¬f 47 → ¬f 79 → f 84 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 107 → ¬f 116 → ¬f 122 → False := fun u20 u38 u43 u47 u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 u122 => q17240 (fun tmp => q601551 u20 tmp u38 u43 u47 u79 u84 u86 u90 u91 u92 u93 u100 u107 u116 u122) u86
    have q601553 : ¬f 20 → f 38 → f 43 → ¬f 47 → ¬f 79 → f 84 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 107 → ¬f 116 → ¬f 122 → False := fun u20 u38 u43 u47 u79 u84 u90 u91 u92 u93 u100 u107 u116 u122 => q601552 u20 u38 u43 u47 u79 u84 (fun tmp => q72426 tmp u116) u90 u91 u92 u93 u100 u107 u116 u122
    have q601554 : ¬f 20 → f 43 → ¬f 47 → ¬f 79 → f 84 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 107 → ¬f 116 → ¬f 122 → False := fun u20 u43 u47 u79 u84 u90 u91 u92 u93 u100 u107 u116 u122 => q516612 (fun tmp => q601553 u20 tmp u43 u47 u79 u84 u90 u91 u92 u93 u100 u107 u116 u122)
    have q601555 : ¬f 20 → f 43 → ¬f 47 → ¬f 79 → f 84 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 107 → f 108 → ¬f 116 → ¬f 122 → False := fun u20 u43 u47 u79 u84 u90 u91 u92 u93 u107 u108 u116 u122 => q601554 u20 u43 u47 u79 u84 u90 u91 u92 u93 (fun tmp => q6162 tmp u108) u107 u116 u122
    have q601556 : ¬f 20 → f 43 → ¬f 79 → f 84 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 107 → f 108 → ¬f 116 → ¬f 122 → False := fun u20 u43 u79 u84 u90 u91 u92 u93 u107 u108 u116 u122 => q601555 u20 u43 (fun tmp => q581910 u43 tmp u93) u79 u84 u90 u91 u92 u93 u107 u108 u116 u122
    have q601557 : ¬f 20 → ¬f 26 → f 43 → ¬f 79 → f 84 → f 90 → f 91 → ¬f 92 → ¬f 106 → ¬f 107 → f 108 → ¬f 116 → ¬f 122 → False := fun u20 u26 u43 u79 u84 u90 u91 u92 u106 u107 u108 u116 u122 => q601556 u20 u43 u79 u84 u90 u91 u92 (fun tmp => q279368 u26 u90 u91 u92 tmp u106 u122) u107 u108 u116 u122
    have q601558 : ¬f 20 → ¬f 26 → f 43 → ¬f 59 → ¬f 79 → f 84 → f 90 → ¬f 92 → ¬f 106 → ¬f 107 → f 108 → ¬f 116 → ¬f 122 → f 123 → False := fun u20 u26 u43 u59 u79 u84 u90 u92 u106 u107 u108 u116 u122 u123 => q6830 u59 (fun tmp => q601557 u20 u26 u43 u79 u84 u90 tmp u92 u106 u107 u108 u116 u122) u107 u123
    have q601559 : ¬f 20 → ¬f 26 → f 43 → ¬f 79 → f 84 → f 90 → ¬f 92 → ¬f 106 → ¬f 107 → f 108 → ¬f 116 → ¬f 122 → f 123 → False := fun u20 u26 u43 u79 u84 u90 u92 u106 u107 u108 u116 u122 u123 => q601558 u20 u26 u43 (fun tmp => q3709 u43 tmp u123) u79 u84 u90 u92 u106 u107 u108 u116 u122 u123
    have q601560 : ¬f 20 → ¬f 26 → f 43 → ¬f 79 → f 84 → f 90 → ¬f 92 → ¬f 106 → ¬f 107 → f 108 → ¬f 116 → ¬f 122 → False := fun u20 u26 u43 u79 u84 u90 u92 u106 u107 u108 u116 u122 => q6877 u92 u116 u122 (fun tmp => q601559 u20 u26 u43 u79 u84 u90 u92 u106 u107 u108 u116 u122 tmp)
    have q601566 : ¬f 20 → ¬f 26 → f 43 → ¬f 79 → f 84 → f 90 → ¬f 92 → ¬f 107 → f 108 → ¬f 116 → ¬f 122 → False := fun u20 u26 u43 u79 u84 u90 u92 u107 u108 u116 u122 => q601560 u20 u26 u43 u79 u84 u90 u92 (fun tmp => q6153 tmp u108) u107 u108 u116 u122
    have q601569 : ¬f 20 → ¬f 26 → ¬f 79 → f 84 → f 90 → ¬f 92 → ¬f 107 → f 108 → ¬f 116 → ¬f 122 → False := fun u20 u26 u79 u84 u90 u92 u107 u108 u116 u122 => q17314 (fun tmp => q601566 u20 u26 tmp u79 u84 u90 u92 u107 u108 u116 u122) u107
    have q601570 : ¬f 20 → ¬f 26 → ¬f 79 → f 84 → f 90 → ¬f 92 → f 108 → ¬f 116 → ¬f 122 → False := fun u20 u26 u79 u84 u90 u92 u108 u116 u122 => q601569 u20 u26 u79 u84 u90 u92 (fun tmp => q6143 tmp u108) u108 u116 u122
    have q601571 : ¬f 20 → ¬f 26 → ¬f 79 → f 84 → f 90 → ¬f 92 → ¬f 116 → ¬f 122 → False := fun u20 u26 u79 u84 u90 u92 u116 u122 => q6873 u92 (fun tmp => q601570 u20 u26 u79 u84 u90 u92 tmp u116 u122) u116 u122
    have q601572 : ¬f 20 → ¬f 26 → ¬f 79 → f 84 → f 90 → ¬f 92 → ¬f 116 → False := fun u20 u26 u79 u84 u90 u92 u116 => q601571 u20 u26 u79 u84 u90 u92 u116 (fun tmp => q6769 u90 tmp)
    have q601573 : ¬f 20 → ¬f 26 → ¬f 79 → f 84 → ¬f 92 → ¬f 116 → False := fun u20 u26 u79 u84 u92 u116 => q17269 u26 (fun tmp => q601572 u20 u26 u79 u84 tmp u92 u116)
    have q601587 : ¬f 20 → ¬f 26 → ¬f 79 → ¬f 92 → ¬f 116 → False := fun u20 u26 u79 u92 u116 => q17224 u20 (fun tmp => q601573 u20 u26 u79 tmp u92 u116)
    have q601588 : ¬f 6 → f 23 → ¬f 24 → ¬f 34 → f 38 → f 39 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → False := fun u6 u23 u24 u34 u38 u39 u40 u46 u54 u102 => q447692 u6 (fun tmp => q365 tmp u23 u39) u24 u34 u38 u40 u46 u54 u102
    have q601589 : ¬f 6 → f 23 → ¬f 24 → ¬f 34 → f 38 → f 39 → ¬f 40 → ¬f 54 → ¬f 102 → f 110 → False := fun u6 u23 u24 u34 u38 u39 u40 u54 u102 u110 => q601588 u6 u23 u24 u34 u38 u39 u40 (fun tmp => q6248 tmp u110) u54 u102
    have q601590 : ¬f 6 → f 23 → ¬f 24 → ¬f 34 → f 38 → ¬f 40 → ¬f 54 → ¬f 71 → ¬f 102 → f 110 → ¬f 111 → False := fun u6 u23 u24 u34 u38 u40 u54 u71 u102 u110 u111 => q117767 (fun tmp => q601589 u6 u23 u24 u34 u38 tmp u40 u54 u102 u110) u71 u111
    have q601591 : ¬f 6 → f 23 → ¬f 24 → ¬f 34 → f 38 → ¬f 40 → ¬f 54 → ¬f 71 → ¬f 80 → ¬f 102 → ¬f 111 → False := fun u6 u23 u24 u34 u38 u40 u54 u71 u80 u102 u111 => q6348 u80 (fun tmp => q601590 u6 u23 u24 u34 u38 u40 u54 u71 u102 tmp u111) u111
    have q601592 : ¬f 6 → f 23 → ¬f 24 → ¬f 34 → f 38 → ¬f 40 → ¬f 54 → ¬f 71 → f 79 → ¬f 80 → ¬f 102 → f 103 → False := fun u6 u23 u24 u34 u38 u40 u54 u71 u79 u80 u102 u103 => q601591 u6 u23 u24 u34 u38 u40 u54 u71 u80 u102 (fun tmp => q6278 u79 u103 tmp)
    have q601593 : ¬f 6 → f 23 → ¬f 24 → ¬f 34 → f 38 → ¬f 40 → ¬f 54 → f 79 → ¬f 80 → ¬f 102 → f 103 → False := fun u6 u23 u24 u34 u38 u40 u54 u79 u80 u102 u103 => q601592 u6 u23 u24 u34 u38 u40 u54 (fun tmp => q4440 tmp u79 u103) u79 u80 u102 u103
    have q601594 : ¬f 6 → f 23 → ¬f 24 → ¬f 34 → f 38 → ¬f 40 → ¬f 54 → ¬f 55 → f 79 → ¬f 80 → ¬f 87 → ¬f 102 → f 119 → False := fun u6 u23 u24 u34 u38 u40 u54 u55 u79 u80 u87 u102 u119 => q6657 u55 u87 (fun tmp => q601593 u6 u23 u24 u34 u38 u40 u54 u79 u80 u102 tmp) u119
    have q601595 : ¬f 6 → ¬f 24 → ¬f 34 → f 38 → ¬f 40 → ¬f 54 → ¬f 55 → f 79 → ¬f 80 → ¬f 87 → ¬f 102 → f 119 → False := fun u6 u24 u34 u38 u40 u54 u55 u79 u80 u87 u102 u119 => q17255 (fun tmp => q601594 u6 tmp u24 u34 u38 u40 u54 u55 u79 u80 u87 u102 u119) u87
    have q601602 : ¬f 6 → ¬f 24 → ¬f 34 → f 38 → ¬f 40 → ¬f 54 → ¬f 55 → f 79 → ¬f 87 → ¬f 102 → f 119 → False := fun u6 u24 u34 u38 u40 u54 u55 u79 u87 u102 u119 => q601595 u6 u24 u34 u38 u40 u54 u55 u79 (fun tmp => q4864 u79 tmp) u87 u102 u119
    have q601604 : ¬f 28 → f 41 → ¬f 44 → f 46 → ¬f 140 → False := fun u28 u41 u44 u46 u140 => q668 (fun tmp => q2486 tmp u41 u46) u28 u44 u140
    have q601605 : f 30 → f 41 → ¬f 44 → f 46 → ¬f 140 → False := fun u30 u41 u44 u46 u140 => q601604 (fun tmp => q1824 tmp u30) u41 u44 u46 u140
    have q601606 : f 30 → ¬f 35 → f 43 → ¬f 44 → f 46 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 140 → ¬f 171 → False := fun u30 u35 u43 u44 u46 u47 u59 u107 u140 u171 => q2587 u35 (fun tmp => q601605 u30 tmp u44 u46 u140) u43 u44 u47 u59 u107 u171
    have q601607 : f 30 → ¬f 35 → f 36 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → f 118 → ¬f 140 → ¬f 166 → ¬f 171 → False := fun u30 u35 u36 u43 u44 u47 u59 u107 u118 u140 u166 u171 => q545856 u36 (fun tmp => q601606 u30 u35 u43 u44 tmp u47 u59 u107 u140 u171) u118 u166
    have q601608 : ¬f 6 → ¬f 18 → f 22 → ¬f 24 → ¬f 35 → f 36 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 59 → ¬f 86 → ¬f 107 → f 118 → ¬f 140 → ¬f 150 → ¬f 166 → ¬f 171 → False := fun u6 u18 u22 u24 u35 u36 u43 u44 u47 u54 u59 u86 u107 u118 u140 u150 u166 u171 => q1245 u6 u18 u22 u24 (fun tmp => q601607 tmp u35 u36 u43 u44 u47 u59 u107 u118 u140 u166 u171) u54 u86 u150
    have q601609 : ¬f 6 → ¬f 18 → f 22 → ¬f 24 → ¬f 35 → f 36 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 59 → ¬f 86 → ¬f 107 → f 118 → ¬f 140 → ¬f 150 → f 164 → ¬f 166 → False := fun u6 u18 u22 u24 u35 u36 u43 u44 u47 u54 u59 u86 u107 u118 u140 u150 u164 u166 => q601608 u6 u18 u22 u24 u35 u36 u43 u44 u47 u54 u59 u86 u107 u118 u140 u150 u166 (fun tmp => q2612 u164 tmp)
    have q601610 : ¬f 6 → ¬f 18 → f 22 → ¬f 24 → ¬f 35 → f 36 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 59 → ¬f 86 → ¬f 107 → f 118 → ¬f 140 → f 164 → ¬f 166 → False := fun u6 u18 u22 u24 u35 u36 u43 u44 u47 u54 u59 u86 u107 u118 u140 u164 u166 => q601609 u6 u18 u22 u24 u35 u36 u43 u44 u47 u54 u59 u86 u107 u118 u140 (fun tmp => q2133 tmp u164) u164 u166
    have q601611 : ¬f 6 → ¬f 18 → f 22 → ¬f 24 → ¬f 35 → f 36 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 59 → ¬f 86 → ¬f 107 → f 118 → ¬f 140 → f 164 → False := fun u6 u18 u22 u24 u35 u36 u43 u44 u47 u54 u59 u86 u107 u118 u140 u164 => q601610 u6 u18 u22 u24 u35 u36 u43 u44 u47 u54 u59 u86 u107 u118 u140 u164 (fun tmp => q2275 u164 tmp)
    have q601612 : ¬f 6 → ¬f 18 → f 22 → ¬f 24 → ¬f 35 → f 36 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 59 → ¬f 86 → ¬f 107 → f 118 → f 164 → False := fun u6 u18 u22 u24 u35 u36 u43 u44 u47 u54 u59 u86 u107 u118 u164 => q601611 u6 u18 u22 u24 u35 u36 u43 u44 u47 u54 u59 u86 u107 u118 (fun tmp => q2128 tmp u164) u164
    have q601613 : ¬f 6 → f 22 → ¬f 24 → ¬f 35 → f 36 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 59 → f 82 → f 84 → ¬f 86 → f 90 → ¬f 107 → f 118 → f 164 → False := fun u6 u22 u24 u35 u36 u43 u44 u47 u54 u59 u82 u84 u86 u90 u107 u118 u164 => q601612 u6 (fun tmp => q4970 tmp u82 u84 u90) u22 u24 u35 u36 u43 u44 u47 u54 u59 u86 u107 u118 u164
    have q601614 : ¬f 6 → f 22 → ¬f 24 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 59 → f 82 → f 84 → ¬f 86 → f 90 → ¬f 100 → ¬f 107 → f 118 → False := fun u6 u22 u24 u34 u35 u36 u40 u43 u44 u47 u54 u59 u82 u84 u86 u90 u100 u107 u118 => q2114 u34 u35 u36 u40 u44 u100 (fun tmp => q601613 u6 u22 u24 u35 u36 u43 u44 u47 u54 u59 u82 u84 u86 u90 u107 u118 tmp)
    have q601615 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 59 → ¬f 83 → f 84 → ¬f 86 → f 90 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 116 → f 118 → False := fun u6 u20 u22 u24 u34 u35 u36 u40 u43 u44 u47 u54 u59 u83 u84 u86 u90 u92 u100 u107 u116 u118 => q5084 u20 (fun tmp => q601614 u6 u22 u24 u34 u35 u36 u40 u43 u44 u47 u54 u59 tmp u84 u86 u90 u100 u107 u118) u83 u84 u92 u116
    have q601616 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 34 → f 36 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 59 → ¬f 83 → f 84 → ¬f 86 → f 90 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 116 → f 118 → False := fun u6 u20 u22 u24 u34 u36 u39 u40 u43 u44 u47 u54 u59 u83 u84 u86 u90 u92 u100 u107 u116 u118 => q601615 u6 u20 u22 u24 u34 (fun tmp => q2011 tmp u36 u39 u43) u36 u40 u43 u44 u47 u54 u59 u83 u84 u86 u90 u92 u100 u107 u116 u118
    have q601617 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 34 → f 36 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 59 → f 84 → ¬f 86 → f 87 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 116 → f 118 → False := fun u6 u20 u22 u24 u34 u36 u39 u40 u43 u44 u47 u54 u59 u84 u86 u87 u90 u91 u92 u100 u107 u116 u118 => q601616 u6 u20 u22 u24 u34 u36 u39 u40 u43 u44 u47 u54 u59 (fun tmp => q5002 tmp u84 u87 u91) u84 u86 u90 u92 u100 u107 u116 u118
    have q601618 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 34 → f 36 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 59 → f 84 → ¬f 86 → f 87 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 116 → f 118 → False := fun u6 u20 u22 u24 u34 u36 u40 u43 u44 u47 u54 u59 u84 u86 u87 u90 u91 u92 u100 u107 u116 u118 => q128560 (fun tmp => q601617 u6 u20 u22 u24 u34 u36 tmp u40 u43 u44 u47 u54 u59 u84 u86 u87 u90 u91 u92 u100 u107 u116 u118) u87
    have q601619 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 34 → f 36 → f 38 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 55 → ¬f 59 → f 79 → f 84 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 102 → ¬f 107 → ¬f 116 → f 118 → f 119 → False := fun u6 u20 u22 u24 u34 u36 u38 u40 u43 u44 u47 u54 u55 u59 u79 u84 u86 u90 u91 u92 u100 u102 u107 u116 u118 u119 => q601602 u6 u24 u34 u38 u40 u54 u55 u79 (fun tmp => q601618 u6 u20 u22 u24 u34 u36 u40 u43 u44 u47 u54 u59 u84 u86 tmp u90 u91 u92 u100 u107 u116 u118) u102 u119
    have q601620 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 26 → ¬f 34 → f 36 → f 38 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 55 → ¬f 59 → f 84 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 102 → ¬f 107 → ¬f 116 → f 118 → f 119 → False := fun u6 u20 u22 u24 u26 u34 u36 u38 u40 u43 u44 u47 u54 u55 u59 u84 u86 u90 u91 u92 u100 u102 u107 u116 u118 u119 => q601587 u20 u26 (fun tmp => q601619 u6 u20 u22 u24 u34 u36 u38 u40 u43 u44 u47 u54 u55 u59 tmp u84 u86 u90 u91 u92 u100 u102 u107 u116 u118 u119) u92 u116
    have q601621 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 26 → ¬f 34 → f 36 → f 38 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 55 → ¬f 59 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 102 → ¬f 107 → ¬f 116 → f 118 → f 119 → False := fun u6 u20 u22 u24 u26 u34 u36 u38 u40 u43 u44 u47 u54 u55 u59 u86 u90 u91 u92 u100 u102 u107 u116 u118 u119 => q17224 u20 (fun tmp => q601620 u6 u20 u22 u24 u26 u34 u36 u38 u40 u43 u44 u47 u54 u55 u59 tmp u86 u90 u91 u92 u100 u102 u107 u116 u118 u119)
    have q601624 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 26 → ¬f 34 → f 36 → f 38 → ¬f 40 → f 43 → ¬f 47 → ¬f 54 → ¬f 55 → ¬f 59 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 102 → ¬f 107 → ¬f 116 → f 118 → f 119 → False := fun u6 u20 u22 u24 u26 u34 u36 u38 u40 u43 u47 u54 u55 u59 u86 u90 u91 u92 u100 u102 u107 u116 u118 u119 => q601621 u6 u20 u22 u24 u26 u34 u36 u38 u40 u43 (fun tmp => q571771 tmp) u47 u54 u55 u59 u86 u90 u91 u92 u100 u102 u107 u116 u118 u119
    have q601625 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 26 → ¬f 34 → f 36 → f 38 → f 43 → ¬f 47 → ¬f 54 → ¬f 55 → ¬f 59 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 102 → ¬f 107 → ¬f 116 → f 118 → f 119 → False := fun u6 u20 u22 u24 u26 u34 u36 u38 u43 u47 u54 u55 u59 u86 u90 u91 u92 u100 u102 u107 u116 u118 u119 => q601624 u6 u20 u22 u24 u26 u34 u36 u38 (fun tmp => q601067 tmp) u43 u47 u54 u55 u59 u86 u90 u91 u92 u100 u102 u107 u116 u118 u119
    have q601626 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 26 → ¬f 34 → f 36 → f 38 → f 43 → ¬f 47 → ¬f 54 → ¬f 55 → ¬f 59 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 116 → f 118 → f 119 → False := fun u6 u20 u22 u24 u26 u34 u36 u38 u43 u47 u54 u55 u59 u86 u90 u91 u92 u100 u107 u116 u118 u119 => q601625 u6 u20 u22 u24 u26 u34 u36 u38 u43 u47 u54 u55 u59 u86 u90 u91 u92 u100 (fun tmp => q359456 tmp u116) u107 u116 u118 u119
    have q601627 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 26 → f 36 → f 38 → f 43 → ¬f 47 → ¬f 54 → ¬f 55 → ¬f 59 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 116 → f 118 → f 119 → False := fun u6 u20 u22 u24 u26 u36 u38 u43 u47 u54 u55 u59 u86 u90 u91 u92 u100 u107 u116 u118 u119 => q601626 u6 u20 u22 u24 u26 (fun tmp => q1953 tmp u36 u38) u36 u38 u43 u47 u54 u55 u59 u86 u90 u91 u92 u100 u107 u116 u118 u119
    have q601628 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 26 → f 38 → f 43 → ¬f 47 → ¬f 54 → ¬f 55 → ¬f 59 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 116 → f 118 → f 119 → False := fun u6 u20 u22 u24 u26 u38 u43 u47 u54 u55 u59 u86 u90 u91 u92 u100 u107 u116 u118 u119 => q188348 (fun tmp => q601627 u6 u20 u22 u24 u26 tmp u38 u43 u47 u54 u55 u59 u86 u90 u91 u92 u100 u107 u116 u118 u119) u116
    have q601629 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 26 → f 38 → f 43 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 116 → f 118 → f 119 → False := fun u6 u20 u22 u24 u26 u38 u43 u47 u55 u59 u86 u90 u91 u92 u100 u107 u116 u118 u119 => q601628 u6 u20 u22 u24 u26 u38 u43 u47 (fun tmp => q6600 tmp u118) u55 u59 u86 u90 u91 u92 u100 u107 u116 u118 u119
    have q601630 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 26 → f 38 → f 43 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 116 → f 119 → False := fun u6 u20 u22 u24 u26 u38 u43 u47 u55 u59 u86 u90 u91 u92 u100 u107 u116 u119 => q6700 u116 (fun tmp => q601629 u6 u20 u22 u24 u26 u38 u43 u47 u55 u59 u86 u90 u91 u92 u100 u107 u116 tmp u119)
    have q601631 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 26 → f 38 → f 43 → ¬f 47 → ¬f 59 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 116 → f 119 → False := fun u6 u20 u22 u24 u26 u38 u43 u47 u59 u86 u90 u91 u92 u100 u107 u116 u119 => q601630 u6 u20 u22 u24 u26 u38 u43 u47 (fun tmp => q142163 tmp u119) u59 u86 u90 u91 u92 u100 u107 u116 u119
    have q601632 : ¬f 6 → ¬f 20 → f 22 → ¬f 24 → ¬f 26 → f 38 → f 43 → ¬f 47 → ¬f 59 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 116 → False := fun u6 u20 u22 u24 u26 u38 u43 u47 u59 u86 u90 u91 u92 u100 u107 u116 => q6701 u116 (fun tmp => q601631 u6 u20 u22 u24 u26 u38 u43 u47 u59 u86 u90 u91 u92 u100 u107 u116 tmp)
    have q601633 : ¬f 6 → ¬f 20 → f 22 → ¬f 26 → f 38 → f 43 → ¬f 47 → ¬f 59 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 116 → False := fun u6 u20 u22 u26 u38 u43 u47 u59 u86 u90 u91 u92 u100 u107 u116 => q601632 u6 u20 u22 (fun tmp => q1346 u22 tmp) u26 u38 u43 u47 u59 u86 u90 u91 u92 u100 u107 u116
    have q601634 : ¬f 20 → f 22 → ¬f 26 → f 38 → f 43 → ¬f 47 → ¬f 59 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 116 → False := fun u20 u22 u26 u38 u43 u47 u59 u86 u90 u91 u92 u100 u107 u116 => q601633 (fun tmp => q321 tmp u22 u38) u20 u22 u26 u38 u43 u47 u59 u86 u90 u91 u92 u100 u107 u116
    have q601635 : ¬f 20 → ¬f 26 → f 38 → f 43 → ¬f 47 → ¬f 59 → ¬f 86 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 116 → False := fun u20 u26 u38 u43 u47 u59 u86 u90 u91 u92 u100 u107 u116 => q17240 (fun tmp => q601634 u20 tmp u26 u38 u43 u47 u59 u86 u90 u91 u92 u100 u107 u116) u86
    have q601636 : ¬f 20 → ¬f 26 → f 38 → f 43 → ¬f 47 → ¬f 59 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 116 → False := fun u20 u26 u38 u43 u47 u59 u90 u91 u92 u100 u107 u116 => q601635 u20 u26 u38 u43 u47 u59 (fun tmp => q72426 tmp u116) u90 u91 u92 u100 u107 u116
    have q601637 : ¬f 20 → ¬f 26 → f 43 → ¬f 47 → ¬f 59 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 107 → ¬f 116 → False := fun u20 u26 u43 u47 u59 u90 u91 u92 u100 u107 u116 => q516612 (fun tmp => q601636 u20 u26 tmp u43 u47 u59 u90 u91 u92 u100 u107 u116)
    have q601638 : ¬f 20 → ¬f 26 → f 43 → ¬f 47 → ¬f 59 → f 90 → f 91 → ¬f 92 → ¬f 107 → f 108 → ¬f 116 → False := fun u20 u26 u43 u47 u59 u90 u91 u92 u107 u108 u116 => q601637 u20 u26 u43 u47 u59 u90 u91 u92 (fun tmp => q6162 tmp u108) u107 u116
    have q601639 : ¬f 20 → ¬f 26 → f 43 → ¬f 59 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 107 → f 108 → ¬f 116 → False := fun u20 u26 u43 u59 u90 u91 u92 u93 u107 u108 u116 => q601638 u20 u26 u43 (fun tmp => q581910 u43 tmp u93) u59 u90 u91 u92 u107 u108 u116
    have q601640 : ¬f 20 → ¬f 26 → f 43 → ¬f 59 → f 90 → f 91 → ¬f 92 → ¬f 106 → ¬f 107 → f 108 → ¬f 116 → ¬f 122 → False := fun u20 u26 u43 u59 u90 u91 u92 u106 u107 u108 u116 u122 => q601639 u20 u26 u43 u59 u90 u91 u92 (fun tmp => q279368 u26 u90 u91 u92 tmp u106 u122) u107 u108 u116
    have q601641 : ¬f 20 → ¬f 26 → f 43 → ¬f 59 → f 90 → ¬f 92 → ¬f 106 → ¬f 107 → f 108 → ¬f 116 → ¬f 122 → f 123 → False := fun u20 u26 u43 u59 u90 u92 u106 u107 u108 u116 u122 u123 => q6830 u59 (fun tmp => q601640 u20 u26 u43 u59 u90 tmp u92 u106 u107 u108 u116 u122) u107 u123
    have q601642 : ¬f 20 → ¬f 26 → f 43 → f 90 → ¬f 92 → ¬f 106 → ¬f 107 → f 108 → ¬f 116 → ¬f 122 → f 123 → False := fun u20 u26 u43 u90 u92 u106 u107 u108 u116 u122 u123 => q601641 u20 u26 u43 (fun tmp => q3709 u43 tmp u123) u90 u92 u106 u107 u108 u116 u122 u123
    have q601643 : ¬f 20 → ¬f 26 → f 43 → f 90 → ¬f 92 → ¬f 106 → ¬f 107 → f 108 → ¬f 116 → ¬f 122 → False := fun u20 u26 u43 u90 u92 u106 u107 u108 u116 u122 => q6877 u92 u116 u122 (fun tmp => q601642 u20 u26 u43 u90 u92 u106 u107 u108 u116 u122 tmp)
    have q601649 : ¬f 20 → ¬f 26 → f 43 → f 90 → ¬f 92 → ¬f 107 → f 108 → ¬f 116 → ¬f 122 → False := fun u20 u26 u43 u90 u92 u107 u108 u116 u122 => q601643 u20 u26 u43 u90 u92 (fun tmp => q6153 tmp u108) u107 u108 u116 u122
    have q601652 : ¬f 20 → ¬f 26 → f 90 → ¬f 92 → ¬f 107 → f 108 → ¬f 116 → ¬f 122 → False := fun u20 u26 u90 u92 u107 u108 u116 u122 => q17314 (fun tmp => q601649 u20 u26 tmp u90 u92 u107 u108 u116 u122) u107
    have q601653 : ¬f 20 → ¬f 26 → f 90 → ¬f 92 → f 108 → ¬f 116 → ¬f 122 → False := fun u20 u26 u90 u92 u108 u116 u122 => q601652 u20 u26 u90 u92 (fun tmp => q6143 tmp u108) u108 u116 u122
    have q601654 : ¬f 20 → ¬f 26 → f 90 → ¬f 92 → ¬f 116 → ¬f 122 → False := fun u20 u26 u90 u92 u116 u122 => q6873 u92 (fun tmp => q601653 u20 u26 u90 u92 tmp u116 u122) u116 u122
    have q601655 : ¬f 20 → ¬f 26 → f 90 → ¬f 92 → ¬f 116 → False := fun u20 u26 u90 u92 u116 => q601654 u20 u26 u90 u92 u116 (fun tmp => q6769 u90 tmp)
    have q601656 : ¬f 20 → ¬f 26 → ¬f 92 → ¬f 116 → False := fun u20 u26 u92 u116 => q17269 u26 (fun tmp => q601655 u20 u26 tmp u92 u116)
    have q601670 : ¬f 6 → f 23 → ¬f 24 → f 39 → ¬f 40 → f 191 → False := fun u6 u23 u24 u39 u40 u191 => q190956 u6 (fun tmp => q365 tmp u23 u39) u24 u40 u191
    have q601671 : ¬f 6 → f 23 → ¬f 24 → f 39 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 61 → False := fun u6 u23 u24 u39 u40 u47 u55 u59 u61 => q4009 u47 u55 u59 u61 (fun tmp => q601670 u6 u23 u24 u39 u40 tmp)
    have q601672 : ¬f 6 → f 23 → ¬f 24 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 61 → ¬f 71 → ¬f 111 → False := fun u6 u23 u24 u40 u47 u55 u59 u61 u71 u111 => q117767 (fun tmp => q601671 u6 u23 u24 tmp u40 u47 u55 u59 u61) u71 u111
    have q601673 : ¬f 6 → f 23 → ¬f 24 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 61 → f 80 → ¬f 111 → False := fun u6 u23 u24 u40 u47 u55 u59 u61 u80 u111 => q601672 u6 u23 u24 u40 u47 u55 u59 u61 (fun tmp => q4489 tmp u80) u111
    have q601674 : ¬f 6 → f 23 → ¬f 24 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 59 → f 80 → f 109 → ¬f 111 → f 125 → False := fun u6 u23 u24 u40 u47 u55 u59 u80 u109 u111 u125 => q601673 u6 u23 u24 u40 u47 u55 u59 (fun tmp => q6893 tmp u109 u125) u80 u111
    have q601675 : ¬f 6 → f 23 → ¬f 24 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 59 → f 80 → f 103 → f 109 → f 125 → False := fun u6 u23 u24 u40 u47 u55 u59 u80 u103 u109 u125 => q601674 u6 u23 u24 u40 u47 u55 u59 u80 u109 (fun tmp => q6269 u103 u109 tmp) u125
    have q601676 : ¬f 6 → f 23 → ¬f 24 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 59 → f 103 → f 109 → ¬f 110 → f 125 → False := fun u6 u23 u24 u40 u47 u55 u59 u103 u109 u110 u125 => q228938 (fun tmp => q601675 u6 u23 u24 u40 u47 u55 u59 tmp u103 u109 u125) u103 u109 u110
    have q601677 : ¬f 6 → f 23 → ¬f 24 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 93 → f 103 → ¬f 110 → f 125 → c 13 5 → False := fun u6 u23 u24 u40 u47 u55 u59 u93 u103 u110 u125 u785 => q601458 u93 (fun tmp => q601676 u6 u23 u24 u40 u47 u55 u59 u103 tmp u110 u125) u125 u785
    have q601678 : ¬f 6 → f 23 → ¬f 24 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 93 → f 103 → ¬f 110 → f 125 → c 11 5 → False := fun u6 u23 u24 u40 u47 u55 u59 u93 u103 u110 u125 u765 => q190553 u765 (fun tmp => q601677 u6 u23 u24 u40 u47 u55 u59 u93 u103 u110 u125 tmp)
    have q601679 : ¬f 6 → f 23 → ¬f 24 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 93 → f 103 → ¬f 110 → f 125 → c 10 5 → False := fun u6 u23 u24 u40 u47 u55 u59 u93 u103 u110 u125 u755 => q18262 u755 (fun tmp => q601678 u6 u23 u24 u40 u47 u55 u59 u93 u103 u110 u125 tmp)
    have q601680 : ¬f 6 → f 23 → ¬f 24 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 93 → f 103 → ¬f 110 → f 125 → c 8 4 → False := fun u6 u23 u24 u40 u47 u55 u59 u93 u103 u110 u125 u734 => q190532 u734 (fun tmp => q601679 u6 u23 u24 u40 u47 u55 u59 u93 u103 u110 u125 tmp)
    have q601681 : ¬f 6 → f 23 → ¬f 24 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 93 → ¬f 94 → f 103 → ¬f 110 → ¬f 122 → c 8 4 → False := fun u6 u23 u24 u40 u47 u55 u59 u93 u94 u103 u110 u122 u734 => q6961 u94 u110 u122 (fun tmp => q601680 u6 u23 u24 u40 u47 u55 u59 u93 u103 u110 tmp u734)
    have q601682 : ¬f 6 → ¬f 15 → f 23 → ¬f 24 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 79 → ¬f 93 → ¬f 94 → f 103 → ¬f 110 → ¬f 122 → c 7 3 → False := fun u6 u15 u23 u24 u40 u47 u55 u59 u79 u93 u94 u103 u110 u122 u723 => q190680 u15 u79 u723 (fun tmp => q601681 u6 u23 u24 u40 u47 u55 u59 u93 u94 u103 u110 u122 tmp)
    have q601683 : ¬f 6 → ¬f 15 → f 23 → ¬f 24 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 79 → f 90 → ¬f 93 → f 103 → ¬f 110 → f 118 → ¬f 122 → c 7 3 → False := fun u6 u15 u23 u24 u40 u47 u55 u59 u79 u90 u93 u103 u110 u118 u122 u723 => q601682 u6 u15 u23 u24 u40 u47 u55 u59 u79 u93 (fun tmp => q601442 u79 u90 u93 tmp u103 u118) u103 u110 u122 u723
    have q601684 : ¬f 6 → f 23 → ¬f 24 → ¬f 40 → f 43 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 79 → f 90 → ¬f 93 → f 103 → ¬f 110 → f 118 → ¬f 122 → c 7 3 → False := fun u6 u23 u24 u40 u43 u47 u55 u59 u79 u90 u93 u103 u110 u118 u122 u723 => q601683 u6 (fun tmp => q601446 u6 tmp u23 u24 u40 u43 u47 u79) u23 u24 u40 u47 u55 u59 u79 u90 u93 u103 u110 u118 u122 u723
    have q601685 : ¬f 6 → f 23 → ¬f 24 → ¬f 40 → f 43 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 79 → ¬f 87 → f 90 → ¬f 93 → ¬f 110 → f 118 → f 119 → ¬f 122 → c 7 3 → False := fun u6 u23 u24 u40 u43 u47 u55 u59 u79 u87 u90 u93 u110 u118 u119 u122 u723 => q6657 u55 u87 (fun tmp => q601684 u6 u23 u24 u40 u43 u47 u55 u59 u79 u90 u93 tmp u110 u118 u122 u723) u119
    have q601686 : ¬f 6 → ¬f 24 → ¬f 40 → f 43 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 79 → ¬f 87 → f 90 → ¬f 93 → ¬f 110 → f 118 → f 119 → ¬f 122 → c 7 3 → False := fun u6 u24 u40 u43 u47 u55 u59 u79 u87 u90 u93 u110 u118 u119 u122 u723 => q17255 (fun tmp => q601685 u6 tmp u24 u40 u43 u47 u55 u59 u79 u87 u90 u93 u110 u118 u119 u122 u723) u87
    have q601691 : ¬f 6 → ¬f 24 → ¬f 40 → f 43 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 79 → ¬f 87 → f 90 → ¬f 93 → ¬f 110 → f 118 → f 119 → ¬f 122 → c 6 3 → False := fun u6 u24 u40 u43 u47 u55 u59 u79 u87 u90 u93 u110 u118 u119 u122 u713 => q18174 u713 (fun tmp => q601686 u6 u24 u40 u43 u47 u55 u59 u79 u87 u90 u93 u110 u118 u119 u122 tmp)
    have q601692 : ¬f 6 → ¬f 24 → ¬f 40 → f 43 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 79 → ¬f 87 → f 90 → ¬f 93 → ¬f 110 → f 118 → f 119 → ¬f 122 → c 4 2 → False := fun u6 u24 u40 u43 u47 u55 u59 u79 u87 u90 u93 u110 u118 u119 u122 u692 => q190518 u692 (fun tmp => q601691 u6 u24 u40 u43 u47 u55 u59 u79 u87 u90 u93 u110 u118 u119 u122 tmp)
    have q601693 : ¬f 6 → ¬f 24 → ¬f 40 → f 43 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 79 → ¬f 87 → f 90 → ¬f 93 → ¬f 110 → f 118 → f 119 → ¬f 122 → False := fun u6 u24 u40 u43 u47 u55 u59 u79 u87 u90 u93 u110 u118 u119 u122 => q422229 (fun tmp => q601692 u6 u24 u40 u43 u47 u55 u59 u79 u87 u90 u93 u110 u118 u119 u122 tmp)
    have q601700 : ¬f 6 → ¬f 24 → ¬f 40 → f 43 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 79 → ¬f 87 → f 90 → ¬f 93 → ¬f 110 → f 118 → f 119 → False := fun u6 u24 u40 u43 u47 u55 u59 u79 u87 u90 u93 u110 u118 u119 => q601693 u6 u24 u40 u43 u47 u55 u59 u79 u87 u90 u93 u110 u118 u119 (fun tmp => q6769 u90 tmp)
    have q601702 : ¬f 6 → ¬f 24 → ¬f 40 → f 43 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 79 → ¬f 87 → f 90 → ¬f 93 → f 118 → f 119 → False := fun u6 u24 u40 u43 u47 u55 u59 u79 u87 u90 u93 u118 u119 => q601700 u6 u24 u40 u43 u47 u55 u59 u79 u87 u90 u93 (fun tmp => q195006 u79 u93 tmp) u118 u119
    have q601706 : f 10 → ¬f 35 → f 43 → ¬f 44 → f 46 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False := fun u10 u35 u43 u44 u46 u47 u59 u107 u171 => q2587 u35 (fun tmp => q2486 u10 tmp u46) u43 u44 u47 u59 u107 u171
    have q601707 : f 10 → ¬f 35 → f 36 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → f 118 → ¬f 166 → ¬f 171 → False := fun u10 u35 u36 u43 u44 u47 u59 u107 u118 u166 u171 => q545856 u36 (fun tmp => q601706 u10 u35 u43 u44 tmp u47 u59 u107 u171) u118 u166
    have q601708 : ¬f 28 → ¬f 35 → f 36 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → f 118 → ¬f 140 → ¬f 166 → ¬f 171 → False := fun u28 u35 u36 u43 u44 u47 u59 u107 u118 u140 u166 u171 => q668 (fun tmp => q601707 tmp u35 u36 u43 u44 u47 u59 u107 u118 u166 u171) u28 u44 u140
    have q601709 : ¬f 28 → ¬f 35 → f 36 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → f 118 → ¬f 140 → f 164 → ¬f 166 → False := fun u28 u35 u36 u43 u44 u47 u59 u107 u118 u140 u164 u166 => q601708 u28 u35 u36 u43 u44 u47 u59 u107 u118 u140 u166 (fun tmp => q2612 u164 tmp)
    have q601710 : ¬f 28 → ¬f 35 → f 36 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → f 118 → ¬f 140 → f 164 → False := fun u28 u35 u36 u43 u44 u47 u59 u107 u118 u140 u164 => q601709 u28 u35 u36 u43 u44 u47 u59 u107 u118 u140 u164 (fun tmp => q2275 u164 tmp)
    have q601711 : ¬f 28 → ¬f 35 → f 36 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → f 118 → f 164 → False := fun u28 u35 u36 u43 u44 u47 u59 u107 u118 u164 => q601710 u28 u35 u36 u43 u44 u47 u59 u107 u118 (fun tmp => q2128 tmp u164) u164
    have q601712 : ¬f 28 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 100 → ¬f 107 → f 118 → False := fun u28 u34 u35 u36 u40 u43 u44 u47 u59 u100 u107 u118 => q2114 u34 u35 u36 u40 u44 u100 (fun tmp => q601711 u28 u35 u36 u43 u44 u47 u59 u107 u118 tmp)
    have q601716 : ¬f 28 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → f 43 → ¬f 47 → ¬f 59 → ¬f 100 → ¬f 107 → f 118 → False := fun u28 u34 u35 u36 u40 u43 u47 u59 u100 u107 u118 => q601712 u28 u34 u35 u36 u40 u43 (fun tmp => q571771 tmp) u47 u59 u100 u107 u118
    have q601718 : ¬f 28 → ¬f 34 → ¬f 35 → f 36 → f 43 → ¬f 47 → ¬f 59 → ¬f 100 → ¬f 107 → f 118 → False := fun u28 u34 u35 u36 u43 u47 u59 u100 u107 u118 => q601716 u28 u34 u35 u36 (fun tmp => q601067 tmp) u43 u47 u59 u100 u107 u118
    have q601719 : ¬f 28 → ¬f 35 → f 36 → f 38 → f 43 → ¬f 47 → ¬f 59 → ¬f 100 → ¬f 107 → f 118 → False := fun u28 u35 u36 u38 u43 u47 u59 u100 u107 u118 => q601718 u28 (fun tmp => q1953 tmp u36 u38) u35 u36 u43 u47 u59 u100 u107 u118
    have q601720 : ¬f 28 → ¬f 35 → f 36 → f 43 → ¬f 47 → ¬f 59 → ¬f 100 → ¬f 107 → f 118 → False := fun u28 u35 u36 u43 u47 u59 u100 u107 u118 => q516612 (fun tmp => q601719 u28 u35 u36 tmp u43 u47 u59 u100 u107 u118)
    have q601723 : ¬f 28 → ¬f 35 → f 36 → ¬f 47 → ¬f 59 → ¬f 100 → ¬f 107 → f 118 → False := fun u28 u35 u36 u47 u59 u100 u107 u118 => q17314 (fun tmp => q601720 u28 u35 u36 tmp u47 u59 u100 u107 u118) u107
    have q601724 : ¬f 6 → ¬f 24 → ¬f 34 → f 38 → ¬f 40 → f 43 → ¬f 47 → ¬f 54 → ¬f 55 → ¬f 59 → ¬f 87 → f 90 → ¬f 93 → ¬f 102 → f 118 → f 119 → False := fun u6 u24 u34 u38 u40 u43 u47 u54 u55 u59 u87 u90 u93 u102 u118 u119 => q601702 u6 u24 u40 u43 u47 u55 u59 (fun tmp => q601602 u6 u24 u34 u38 u40 u54 u55 tmp u87 u102 u119) u87 u90 u93 u118 u119
    have q601725 : ¬f 6 → ¬f 24 → ¬f 34 → f 38 → ¬f 39 → ¬f 40 → f 43 → ¬f 47 → ¬f 54 → ¬f 55 → ¬f 59 → f 90 → ¬f 93 → ¬f 102 → f 118 → f 119 → False := fun u6 u24 u34 u38 u39 u40 u43 u47 u54 u55 u59 u90 u93 u102 u118 u119 => q601724 u6 u24 u34 u38 u40 u43 u47 u54 u55 u59 (fun tmp => q128560 u39 tmp) u90 u93 u102 u118 u119
    have q601726 : ¬f 6 → ¬f 24 → ¬f 34 → f 35 → f 36 → f 38 → ¬f 40 → f 43 → ¬f 47 → ¬f 54 → ¬f 55 → ¬f 59 → f 90 → ¬f 93 → ¬f 102 → f 118 → f 119 → False := fun u6 u24 u34 u35 u36 u38 u40 u43 u47 u54 u55 u59 u90 u93 u102 u118 u119 => q601725 u6 u24 u34 u38 (fun tmp => q2011 u35 u36 tmp u43) u40 u43 u47 u54 u55 u59 u90 u93 u102 u118 u119
    have q601727 : ¬f 6 → ¬f 24 → ¬f 28 → ¬f 34 → f 36 → f 38 → ¬f 40 → f 43 → ¬f 47 → ¬f 54 → ¬f 55 → ¬f 59 → f 90 → ¬f 93 → ¬f 100 → ¬f 102 → ¬f 107 → f 118 → f 119 → False := fun u6 u24 u28 u34 u36 u38 u40 u43 u47 u54 u55 u59 u90 u93 u100 u102 u107 u118 u119 => q601723 u28 (fun tmp => q601726 u6 u24 u34 tmp u36 u38 u40 u43 u47 u54 u55 u59 u90 u93 u102 u118 u119) u36 u47 u59 u100 u107 u118
    have q601728 : ¬f 6 → f 20 → ¬f 24 → ¬f 34 → f 36 → f 38 → ¬f 40 → f 43 → ¬f 47 → ¬f 54 → ¬f 55 → ¬f 59 → f 90 → ¬f 93 → ¬f 100 → ¬f 102 → ¬f 107 → f 118 → f 119 → False := fun u6 u20 u24 u34 u36 u38 u40 u43 u47 u54 u55 u59 u90 u93 u100 u102 u107 u118 u119 => q601727 u6 u24 (fun tmp => q1593 u20 tmp) u34 u36 u38 u40 u43 u47 u54 u55 u59 u90 u93 u100 u102 u107 u118 u119
    have q601729 : ¬f 6 → ¬f 24 → ¬f 26 → ¬f 34 → f 36 → f 38 → ¬f 40 → f 43 → ¬f 47 → ¬f 54 → ¬f 55 → ¬f 59 → f 90 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 102 → ¬f 107 → ¬f 116 → f 118 → f 119 → False := fun u6 u24 u26 u34 u36 u38 u40 u43 u47 u54 u55 u59 u90 u92 u93 u100 u102 u107 u116 u118 u119 => q601656 (fun tmp => q601728 u6 tmp u24 u34 u36 u38 u40 u43 u47 u54 u55 u59 u90 u93 u100 u102 u107 u118 u119) u26 u92 u116
    have q601730 : ¬f 6 → ¬f 24 → ¬f 26 → ¬f 34 → f 36 → f 38 → ¬f 40 → f 43 → ¬f 54 → ¬f 55 → ¬f 59 → f 90 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 102 → ¬f 107 → ¬f 116 → f 118 → f 119 → False := fun u6 u24 u26 u34 u36 u38 u40 u43 u54 u55 u59 u90 u92 u93 u100 u102 u107 u116 u118 u119 => q601729 u6 u24 u26 u34 u36 u38 u40 u43 (fun tmp => q581910 u43 tmp u93) u54 u55 u59 u90 u92 u93 u100 u102 u107 u116 u118 u119
    have q601731 : ¬f 6 → ¬f 24 → ¬f 26 → ¬f 34 → f 36 → f 38 → ¬f 40 → f 43 → ¬f 54 → ¬f 55 → ¬f 59 → f 90 → f 91 → ¬f 92 → ¬f 100 → ¬f 102 → ¬f 106 → ¬f 107 → ¬f 116 → f 118 → f 119 → ¬f 122 → False := fun u6 u24 u26 u34 u36 u38 u40 u43 u54 u55 u59 u90 u91 u92 u100 u102 u106 u107 u116 u118 u119 u122 => q601730 u6 u24 u26 u34 u36 u38 u40 u43 u54 u55 u59 u90 u92 (fun tmp => q279368 u26 u90 u91 u92 tmp u106 u122) u100 u102 u107 u116 u118 u119
    have q601732 : ¬f 6 → ¬f 24 → ¬f 26 → ¬f 34 → f 36 → f 38 → ¬f 40 → f 43 → ¬f 54 → ¬f 55 → ¬f 59 → f 90 → ¬f 92 → ¬f 100 → ¬f 102 → ¬f 106 → ¬f 107 → ¬f 116 → f 118 → f 119 → ¬f 122 → f 123 → False := fun u6 u24 u26 u34 u36 u38 u40 u43 u54 u55 u59 u90 u92 u100 u102 u106 u107 u116 u118 u119 u122 u123 => q6830 u59 (fun tmp => q601731 u6 u24 u26 u34 u36 u38 u40 u43 u54 u55 u59 u90 tmp u92 u100 u102 u106 u107 u116 u118 u119 u122) u107 u123
    have q601733 : ¬f 6 → ¬f 24 → ¬f 26 → ¬f 34 → f 36 → f 38 → ¬f 40 → f 43 → ¬f 54 → ¬f 55 → f 90 → ¬f 92 → ¬f 100 → ¬f 102 → ¬f 106 → ¬f 107 → ¬f 116 → f 118 → f 119 → ¬f 122 → f 123 → False := fun u6 u24 u26 u34 u36 u38 u40 u43 u54 u55 u90 u92 u100 u102 u106 u107 u116 u118 u119 u122 u123 => q601732 u6 u24 u26 u34 u36 u38 u40 u43 u54 u55 (fun tmp => q3709 u43 tmp u123) u90 u92 u100 u102 u106 u107 u116 u118 u119 u122 u123
    have q601734 : ¬f 6 → ¬f 24 → ¬f 26 → ¬f 34 → f 36 → f 38 → ¬f 40 → ¬f 54 → ¬f 55 → f 90 → ¬f 92 → ¬f 100 → ¬f 102 → ¬f 106 → ¬f 107 → ¬f 116 → f 118 → f 119 → ¬f 122 → f 123 → False := fun u6 u24 u26 u34 u36 u38 u40 u54 u55 u90 u92 u100 u102 u106 u107 u116 u118 u119 u122 u123 => q17314 (fun tmp => q601733 u6 u24 u26 u34 u36 u38 u40 tmp u54 u55 u90 u92 u100 u102 u106 u107 u116 u118 u119 u122 u123) u107
    have q601735 : ¬f 6 → ¬f 24 → ¬f 26 → ¬f 34 → f 36 → f 38 → ¬f 40 → ¬f 54 → ¬f 55 → f 90 → ¬f 92 → ¬f 100 → ¬f 102 → ¬f 107 → f 108 → ¬f 116 → f 118 → f 119 → ¬f 122 → f 123 → False := fun u6 u24 u26 u34 u36 u38 u40 u54 u55 u90 u92 u100 u102 u107 u108 u116 u118 u119 u122 u123 => q601734 u6 u24 u26 u34 u36 u38 u40 u54 u55 u90 u92 u100 u102 (fun tmp => q6153 tmp u108) u107 u116 u118 u119 u122 u123
    have q601736 : ¬f 6 → ¬f 24 → ¬f 26 → ¬f 34 → f 36 → f 38 → ¬f 40 → ¬f 54 → ¬f 55 → f 90 → ¬f 92 → ¬f 102 → ¬f 107 → f 108 → ¬f 116 → f 118 → f 119 → ¬f 122 → f 123 → False := fun u6 u24 u26 u34 u36 u38 u40 u54 u55 u90 u92 u102 u107 u108 u116 u118 u119 u122 u123 => q601735 u6 u24 u26 u34 u36 u38 u40 u54 u55 u90 u92 (fun tmp => q6162 tmp u108) u102 u107 u108 u116 u118 u119 u122 u123
    have q601737 : ¬f 6 → ¬f 24 → ¬f 26 → ¬f 34 → f 36 → f 38 → ¬f 40 → ¬f 54 → ¬f 55 → f 90 → ¬f 92 → ¬f 102 → f 108 → ¬f 116 → f 118 → f 119 → ¬f 122 → f 123 → False := fun u6 u24 u26 u34 u36 u38 u40 u54 u55 u90 u92 u102 u108 u116 u118 u119 u122 u123 => q601736 u6 u24 u26 u34 u36 u38 u40 u54 u55 u90 u92 u102 (fun tmp => q6143 tmp u108) u108 u116 u118 u119 u122 u123
    have q601738 : ¬f 6 → ¬f 24 → ¬f 26 → ¬f 34 → f 36 → f 38 → ¬f 40 → ¬f 54 → ¬f 55 → f 90 → ¬f 92 → ¬f 102 → f 108 → ¬f 116 → f 118 → f 119 → ¬f 122 → False := fun u6 u24 u26 u34 u36 u38 u40 u54 u55 u90 u92 u102 u108 u116 u118 u119 u122 => q6877 u92 u116 u122 (fun tmp => q601737 u6 u24 u26 u34 u36 u38 u40 u54 u55 u90 u92 u102 u108 u116 u118 u119 u122 tmp)
    have q601739 : ¬f 6 → ¬f 24 → ¬f 26 → ¬f 34 → f 36 → f 38 → ¬f 40 → ¬f 54 → ¬f 55 → f 90 → ¬f 92 → ¬f 102 → ¬f 116 → f 118 → f 119 → ¬f 122 → False := fun u6 u24 u26 u34 u36 u38 u40 u54 u55 u90 u92 u102 u116 u118 u119 u122 => q6873 u92 (fun tmp => q601738 u6 u24 u26 u34 u36 u38 u40 u54 u55 u90 u92 u102 tmp u116 u118 u119 u122) u116 u122
    have q601740 : ¬f 6 → ¬f 24 → ¬f 26 → ¬f 34 → f 36 → f 38 → ¬f 40 → ¬f 54 → ¬f 55 → f 90 → ¬f 92 → ¬f 102 → ¬f 116 → f 118 → f 119 → False := fun u6 u24 u26 u34 u36 u38 u40 u54 u55 u90 u92 u102 u116 u118 u119 => q601739 u6 u24 u26 u34 u36 u38 u40 u54 u55 u90 u92 u102 u116 u118 u119 (fun tmp => q6769 u90 tmp)
    have q601741 : ¬f 6 → ¬f 24 → ¬f 26 → ¬f 34 → f 36 → f 38 → ¬f 40 → ¬f 54 → ¬f 55 → ¬f 92 → ¬f 102 → ¬f 116 → f 118 → f 119 → False := fun u6 u24 u26 u34 u36 u38 u40 u54 u55 u92 u102 u116 u118 u119 => q17269 u26 (fun tmp => q601740 u6 u24 u26 u34 u36 u38 u40 u54 u55 tmp u92 u102 u116 u118 u119)
    have q601753 : ¬f 6 → ¬f 24 → ¬f 26 → ¬f 34 → f 36 → f 38 → ¬f 54 → ¬f 55 → ¬f 92 → ¬f 102 → ¬f 116 → f 118 → f 119 → False := fun u6 u24 u26 u34 u36 u38 u54 u55 u92 u102 u116 u118 u119 => q601741 u6 u24 u26 u34 u36 u38 (fun tmp => q601067 tmp) u54 u55 u92 u102 u116 u118 u119
    have q601754 : ¬f 6 → ¬f 24 → ¬f 26 → ¬f 34 → f 36 → f 38 → ¬f 54 → ¬f 55 → ¬f 92 → ¬f 116 → f 118 → f 119 → False := fun u6 u24 u26 u34 u36 u38 u54 u55 u92 u116 u118 u119 => q601753 u6 u24 u26 u34 u36 u38 u54 u55 u92 (fun tmp => q359456 tmp u116) u116 u118 u119
    have q601755 : ¬f 6 → ¬f 24 → ¬f 26 → f 36 → f 38 → ¬f 54 → ¬f 55 → ¬f 92 → ¬f 116 → f 118 → f 119 → False := fun u6 u24 u26 u36 u38 u54 u55 u92 u116 u118 u119 => q601754 u6 u24 u26 (fun tmp => q1953 tmp u36 u38) u36 u38 u54 u55 u92 u116 u118 u119
    have q601756 : ¬f 6 → ¬f 24 → ¬f 26 → f 38 → ¬f 54 → ¬f 55 → ¬f 92 → ¬f 116 → f 118 → f 119 → False := fun u6 u24 u26 u38 u54 u55 u92 u116 u118 u119 => q188348 (fun tmp => q601755 u6 u24 u26 tmp u38 u54 u55 u92 u116 u118 u119) u116
    have q601758 : ¬f 6 → ¬f 24 → ¬f 26 → f 38 → ¬f 55 → ¬f 92 → ¬f 116 → f 118 → f 119 → False := fun u6 u24 u26 u38 u55 u92 u116 u118 u119 => q601756 u6 u24 u26 u38 (fun tmp => q6600 tmp u118) u55 u92 u116 u118 u119
    have q601759 : ¬f 6 → ¬f 24 → ¬f 26 → f 38 → ¬f 55 → ¬f 92 → ¬f 116 → f 119 → False := fun u6 u24 u26 u38 u55 u92 u116 u119 => q6700 u116 (fun tmp => q601758 u6 u24 u26 u38 u55 u92 u116 tmp u119)
    have q601760 : ¬f 6 → ¬f 24 → ¬f 26 → f 38 → ¬f 92 → ¬f 116 → f 119 → False := fun u6 u24 u26 u38 u92 u116 u119 => q601759 u6 u24 u26 u38 (fun tmp => q142163 tmp u119) u92 u116 u119
    have q601761 : ¬f 6 → ¬f 24 → ¬f 26 → f 38 → ¬f 92 → ¬f 116 → False := fun u6 u24 u26 u38 u92 u116 => q6701 u116 (fun tmp => q601760 u6 u24 u26 u38 u92 u116 tmp)
    have q601765 : ¬f 6 → f 22 → ¬f 26 → f 38 → ¬f 92 → ¬f 116 → False := fun u6 u22 u26 u38 u92 u116 => q601761 u6 (fun tmp => q1346 u22 tmp) u26 u38 u92 u116
    have q601766 : f 22 → ¬f 26 → f 38 → ¬f 92 → ¬f 116 → False := fun u22 u26 u38 u92 u116 => q601765 (fun tmp => q321 tmp u22 u38) u22 u26 u38 u92 u116
    have q601767 : ¬f 26 → f 38 → ¬f 86 → ¬f 92 → ¬f 116 → False := fun u26 u38 u86 u92 u116 => q17240 (fun tmp => q601766 tmp u26 u38 u92 u116) u86
    have q601768 : ¬f 26 → f 38 → ¬f 92 → ¬f 116 → False := fun u26 u38 u92 u116 => q601767 u26 u38 (fun tmp => q72426 tmp u116) u92 u116
    have q601769 : ¬f 26 → ¬f 92 → ¬f 116 → False := fun u26 u92 u116 => q516612 (fun tmp => q601768 u26 tmp u92 u116)
    have q601778 : f 22 → ¬f 24 → f 26 → ¬f 28 → ¬f 44 → False := fun u22 u24 u26 u28 u44 => q198540 u26 u44 (fun tmp => q303928 u22 u24 u26 u28 tmp)
    have q601779 : f 22 → ¬f 24 → f 26 → ¬f 44 → False := fun u22 u24 u26 u44 => q601778 u22 u24 u26 (fun tmp => q1584 u26 tmp) u44
    have q601780 : f 22 → ¬f 24 → ¬f 44 → ¬f 92 → ¬f 116 → False := fun u22 u24 u44 u92 u116 => q601769 (fun tmp => q601779 u22 u24 tmp u44) u92 u116
    have q601781 : f 22 → ¬f 44 → ¬f 92 → ¬f 116 → False := fun u22 u44 u92 u116 => q601780 u22 (fun tmp => q1346 u22 tmp) u44 u92 u116
    have q601782 : ¬f 44 → ¬f 86 → ¬f 92 → ¬f 116 → False := fun u44 u86 u92 u116 => q17240 (fun tmp => q601781 tmp u44 u92 u116) u86
    have q601783 : ¬f 44 → ¬f 92 → ¬f 116 → False := fun u44 u92 u116 => q601782 u44 (fun tmp => q72426 tmp u116) u92 u116
    have q601792 : ¬f 92 → ¬f 116 → False := fun u92 u116 => q601783 (fun tmp => q571771 tmp) u92 u116
    have q601805 : f 20 → ¬f 24 → ¬f 28 → ¬f 44 → ¬f 52 → ¬f 84 → ¬f 92 → ¬f 140 → ¬f 148 → ¬f 160 → False := fun u20 u24 u28 u44 u52 u84 u92 u140 u148 u160 => q1847 u24 u28 (fun tmp => q591381 u20 u24 u28 tmp u44 u52 u84 u92 u140 u148) u160
    have q601806 : f 20 → ¬f 28 → ¬f 44 → ¬f 52 → ¬f 84 → ¬f 92 → ¬f 140 → ¬f 148 → ¬f 160 → False := fun u20 u28 u44 u52 u84 u92 u140 u148 u160 => q601805 u20 (fun tmp => q1352 u20 tmp) u28 u44 u52 u84 u92 u140 u148 u160
    have q601807 : f 20 → ¬f 44 → ¬f 52 → ¬f 84 → ¬f 92 → ¬f 140 → ¬f 148 → ¬f 160 → False := fun u20 u44 u52 u84 u92 u140 u148 u160 => q601806 u20 (fun tmp => q1593 u20 tmp) u44 u52 u84 u92 u140 u148 u160
    have q601808 : f 20 → ¬f 44 → ¬f 52 → ¬f 84 → ¬f 92 → ¬f 140 → ¬f 160 → f 164 → False := fun u20 u44 u52 u84 u92 u140 u160 u164 => q601807 u20 u44 u52 u84 u92 u140 (fun tmp => q2132 tmp u164) u160
    have q601809 : f 20 → ¬f 44 → ¬f 52 → ¬f 84 → ¬f 92 → ¬f 160 → f 164 → False := fun u20 u44 u52 u84 u92 u160 u164 => q601808 u20 u44 u52 u84 u92 (fun tmp => q2128 tmp u164) u160 u164
    have q601810 : f 20 → ¬f 44 → ¬f 52 → ¬f 84 → ¬f 92 → f 164 → False := fun u20 u44 u52 u84 u92 u164 => q601809 u20 u44 u52 u84 u92 (fun tmp => q2138 tmp u164) u164
    have q601811 : ¬f 44 → ¬f 52 → ¬f 84 → ¬f 92 → f 164 → False := fun u44 u52 u84 u92 u164 => q17224 (fun tmp => q601810 tmp u44 u52 u84 u92 u164) u84
    have q601812 : f 38 → ¬f 44 → ¬f 52 → ¬f 84 → ¬f 92 → ¬f 100 → False := fun u38 u44 u52 u84 u92 u100 => q195266 u38 u44 u52 u100 (fun tmp => q601811 u44 u52 u84 u92 tmp)
    have q601813 : f 38 → ¬f 44 → ¬f 52 → ¬f 84 → ¬f 92 → f 116 → False := fun u38 u44 u52 u84 u92 u116 => q601812 u38 u44 u52 u84 u92 (fun tmp => q6516 tmp u116)
    have q601814 : f 38 → ¬f 44 → ¬f 52 → ¬f 92 → f 116 → False := fun u38 u44 u52 u92 u116 => q601813 u38 u44 u52 (fun tmp => q6517 tmp u116) u92 u116
    have q601815 : f 38 → ¬f 44 → ¬f 92 → f 116 → False := fun u38 u44 u92 u116 => q601814 u38 u44 (fun tmp => q6518 tmp u116) u92 u116
    have q601816 : f 38 → ¬f 44 → ¬f 92 → False := fun u38 u44 u92 => q601792 u92 (fun tmp => q601815 u38 u44 u92 tmp)
    have q601825 : f 38 → ¬f 92 → False := fun u38 u92 => q601816 u38 (fun tmp => q571771 tmp) u92
    have q601827 : ¬f 92 → False := fun u92 => q516612 (fun tmp => q601825 tmp u92)
    have q601836 : ¬f 11 → f 20 → f 23 → f 27 → ¬f 28 → f 43 → ¬f 91 → f 140 → False := fun u11 u20 u23 u27 u28 u43 u91 u140 => q492538 u11 u20 u23 u27 u28 (fun tmp => q3708 u27 u43 tmp) u91 u140
    have q601837 : f 20 → f 23 → f 27 → ¬f 28 → f 43 → ¬f 91 → f 140 → False := fun u20 u23 u27 u28 u43 u91 u140 => q601836 (fun tmp => q588 tmp u27 u43) u20 u23 u27 u28 u43 u91 u140
    have q601838 : f 20 → f 23 → f 27 → ¬f 28 → f 43 → ¬f 44 → ¬f 91 → False := fun u20 u23 u27 u28 u43 u44 u91 => q191333 u27 u43 u44 (fun tmp => q601837 u20 u23 u27 u28 u43 u91 tmp)
    have q601843 : f 20 → f 23 → f 27 → ¬f 28 → f 43 → ¬f 91 → False := fun u20 u23 u27 u28 u43 u91 => q601838 u20 u23 u27 u28 u43 (fun tmp => q571771 tmp) u91
    have q601848 : f 20 → f 23 → ¬f 28 → f 43 → ¬f 91 → False := fun u20 u23 u28 u43 u91 => q17282 (fun tmp => q601843 u20 u23 tmp u28 u43 u91) u91
    have q601849 : ¬f 43 → ¬f 75 → f 103 → f 107 → ¬f 108 → False := fun u43 u75 u103 u107 u108 => q6131 u43 u75 u107 u108 (fun tmp => q6273 u103 u107 tmp)
    have q601850 : ¬f 43 → ¬f 75 → f 103 → f 107 → False := fun u43 u75 u103 u107 => q601849 u43 u75 u103 u107 (fun tmp => q6143 u107 tmp)
    have q601851 : ¬f 43 → ¬f 75 → f 103 → False := fun u43 u75 u103 => q17314 u43 (fun tmp => q601850 u43 u75 u103 tmp)
    have q601852 : f 20 → f 23 → ¬f 28 → ¬f 75 → ¬f 91 → f 103 → False := fun u20 u23 u28 u75 u91 u103 => q601851 (fun tmp => q601848 u20 u23 u28 tmp u91) u75 u103
    have q601853 : f 20 → f 23 → ¬f 28 → ¬f 55 → ¬f 75 → ¬f 87 → ¬f 91 → f 119 → False := fun u20 u23 u28 u55 u75 u87 u91 u119 => q6657 u55 u87 (fun tmp => q601852 u20 u23 u28 u75 u91 tmp) u119
    have q601854 : f 20 → ¬f 28 → ¬f 55 → ¬f 75 → ¬f 87 → ¬f 91 → f 119 → False := fun u20 u28 u55 u75 u87 u91 u119 => q17255 (fun tmp => q601853 u20 tmp u28 u55 u75 u87 u91 u119) u87
    have q601861 : f 20 → ¬f 28 → ¬f 75 → ¬f 87 → ¬f 91 → f 119 → False := fun u20 u28 u75 u87 u91 u119 => q601854 u20 u28 (fun tmp => q142163 tmp u119) u75 u87 u91 u119
    have q601866 : f 25 → ¬f 26 → ¬f 29 → f 36 → f 43 → f 61 → f 100 → f 107 → ¬f 153 → False := fun u25 u26 u29 u36 u43 u61 u100 u107 u153 => q54956 u25 u26 u29 u61 (fun tmp => q12763 u25 u36 u43 tmp u100 u107) u153
    have q601867 : f 25 → ¬f 26 → f 30 → f 36 → f 43 → f 61 → f 100 → f 107 → ¬f 153 → False := fun u25 u26 u30 u36 u43 u61 u100 u107 u153 => q601866 u25 u26 (fun tmp => q1632 u25 tmp u30) u36 u43 u61 u100 u107 u153
    have q601868 : ¬f 2 → ¬f 3 → f 25 → ¬f 26 → f 30 → f 36 → f 43 → f 61 → f 100 → f 107 → False := fun u2 u3 u25 u26 u30 u36 u43 u61 u100 u107 => q601867 u25 u26 u30 u36 u43 u61 u100 u107 (fun tmp => q191092 u2 u3 tmp)
    have q601869 : ¬f 2 → f 7 → f 25 → ¬f 26 → f 30 → f 36 → f 39 → f 43 → f 61 → f 100 → f 107 → False := fun u2 u7 u25 u26 u30 u36 u39 u43 u61 u100 u107 => q601868 u2 (fun tmp => q360 tmp u7 u39) u25 u26 u30 u36 u43 u61 u100 u107
    have q601870 : ¬f 2 → f 7 → f 25 → ¬f 26 → f 30 → ¬f 34 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 43 → ¬f 44 → f 61 → f 107 → ¬f 164 → False := fun u2 u7 u25 u26 u30 u34 u35 u36 u39 u40 u43 u44 u61 u107 u164 => q2114 u34 u35 u36 u40 u44 (fun tmp => q601869 u2 u7 u25 u26 u30 u36 u39 u43 u61 tmp u107) u164
    have q601871 : ¬f 2 → f 7 → ¬f 24 → f 25 → ¬f 26 → ¬f 28 → ¬f 34 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 43 → ¬f 44 → f 61 → f 107 → ¬f 160 → ¬f 164 → False := fun u2 u7 u24 u25 u26 u28 u34 u35 u36 u39 u40 u43 u44 u61 u107 u160 u164 => q1847 u24 u28 (fun tmp => q601870 u2 u7 u25 u26 tmp u34 u35 u36 u39 u40 u43 u44 u61 u107 u164) u160
    have q601872 : ¬f 2 → f 7 → ¬f 24 → f 25 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → f 61 → ¬f 160 → ¬f 164 → False := fun u2 u7 u24 u25 u26 u27 u28 u34 u35 u36 u39 u40 u43 u44 u47 u59 u61 u160 u164 => q481021 u27 u36 u39 u43 u47 u59 (fun tmp => q601871 u2 u7 u24 u25 u26 u28 u34 u35 u36 u39 u40 u43 u44 u61 tmp u160 u164)
    have q601873 : ¬f 2 → f 7 → ¬f 24 → f 25 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 160 → ¬f 164 → ¬f 191 → False := fun u2 u7 u24 u25 u26 u27 u28 u34 u35 u36 u39 u40 u43 u44 u47 u55 u59 u160 u164 u191 => q4009 u47 u55 u59 (fun tmp => q601872 u2 u7 u24 u25 u26 u27 u28 u34 u35 u36 u39 u40 u43 u44 u47 u59 tmp u160 u164) u191
    have q601874 : ¬f 2 → f 7 → ¬f 11 → ¬f 24 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 91 → ¬f 155 → ¬f 160 → ¬f 164 → ¬f 191 → False := fun u2 u7 u11 u24 u26 u27 u28 u34 u35 u36 u39 u40 u43 u44 u47 u55 u59 u91 u155 u160 u164 u191 => q1545 u11 (fun tmp => q601873 u2 u7 u24 tmp u26 u27 u28 u34 u35 u36 u39 u40 u43 u44 u47 u55 u59 u160 u164 u191) u27 u28 u59 u91 u155
    have q601875 : f 7 → ¬f 11 → f 20 → f 22 → ¬f 24 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → ¬f 35 → f 36 → f 38 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 91 → ¬f 155 → ¬f 160 → ¬f 164 → ¬f 191 → False := fun u7 u11 u20 u22 u24 u26 u27 u28 u34 u35 u36 u38 u39 u40 u43 u44 u47 u55 u59 u91 u155 u160 u164 u191 => q601874 (fun tmp => q452724 tmp u11 u20 u22 u28 u38 u44) u7 u11 u24 u26 u27 u28 u34 u35 u36 u39 u40 u43 u44 u47 u55 u59 u91 u155 u160 u164 u191
    have q601876 : ¬f 6 → ¬f 11 → f 20 → f 22 → ¬f 24 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → ¬f 35 → f 36 → f 38 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 91 → f 140 → ¬f 155 → ¬f 160 → ¬f 164 → ¬f 191 → False := fun u6 u11 u20 u22 u24 u26 u27 u28 u34 u35 u36 u38 u39 u40 u43 u44 u47 u55 u59 u91 u140 u155 u160 u164 u191 => q190957 u6 (fun tmp => q601875 tmp u11 u20 u22 u24 u26 u27 u28 u34 u35 u36 u38 u39 u40 u43 u44 u47 u55 u59 u91 u155 u160 u164 u191) u24 u40 u140
    have q601877 : ¬f 6 → ¬f 11 → f 20 → f 22 → ¬f 24 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → ¬f 35 → f 36 → f 38 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 91 → f 140 → ¬f 155 → ¬f 160 → ¬f 191 → False := fun u6 u11 u20 u22 u24 u26 u27 u28 u34 u35 u36 u38 u39 u40 u43 u44 u47 u55 u59 u91 u140 u155 u160 u191 => q601876 u6 u11 u20 u22 u24 u26 u27 u28 u34 u35 u36 u38 u39 u40 u43 u44 u47 u55 u59 u91 u140 u155 u160 (fun tmp => q2128 u140 tmp) u191
    have q601878 : ¬f 6 → ¬f 11 → f 20 → f 22 → ¬f 24 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → ¬f 35 → f 36 → f 38 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 91 → f 140 → ¬f 160 → ¬f 191 → False := fun u6 u11 u20 u22 u24 u26 u27 u28 u34 u35 u36 u38 u39 u40 u43 u44 u47 u55 u59 u91 u140 u160 u191 => q601877 u6 u11 u20 u22 u24 u26 u27 u28 u34 u35 u36 u38 u39 u40 u43 u44 u47 u55 u59 u91 u140 (fun tmp => q1560 u140 tmp) u160 u191
    have q601879 : ¬f 6 → ¬f 11 → f 20 → f 22 → ¬f 24 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → ¬f 35 → f 36 → f 38 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 91 → f 140 → ¬f 160 → False := fun u6 u11 u20 u22 u24 u26 u27 u28 u34 u35 u36 u38 u39 u40 u43 u44 u47 u55 u59 u91 u140 u160 => q601878 u6 u11 u20 u22 u24 u26 u27 u28 u34 u35 u36 u38 u39 u40 u43 u44 u47 u55 u59 u91 u140 u160 (fun tmp => q4022 u140 tmp)
    have q601880 : ¬f 6 → ¬f 11 → f 20 → f 22 → ¬f 24 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → ¬f 35 → f 36 → f 38 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 91 → f 140 → False := fun u6 u11 u20 u22 u24 u26 u27 u28 u34 u35 u36 u38 u39 u40 u43 u44 u47 u55 u59 u91 u140 => q601879 u6 u11 u20 u22 u24 u26 u27 u28 u34 u35 u36 u38 u39 u40 u43 u44 u47 u55 u59 u91 u140 (fun tmp => q1855 u140 tmp)
    have q601881 : ¬f 6 → ¬f 11 → f 20 → f 22 → ¬f 24 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → ¬f 35 → f 36 → f 38 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 55 → ¬f 59 → ¬f 91 → f 140 → False := fun u6 u11 u20 u22 u24 u26 u27 u28 u34 u35 u36 u38 u39 u40 u43 u44 u55 u59 u91 u140 => q601880 u6 u11 u20 u22 u24 u26 u27 u28 u34 u35 u36 u38 u39 u40 u43 u44 (fun tmp => q2844 u39 u43 tmp) u55 u59 u91 u140
    have q601882 : ¬f 6 → ¬f 11 → f 20 → f 22 → ¬f 24 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → f 36 → f 38 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 55 → ¬f 59 → ¬f 91 → f 140 → False := fun u6 u11 u20 u22 u24 u26 u27 u28 u34 u36 u38 u39 u40 u43 u44 u55 u59 u91 u140 => q601881 u6 u11 u20 u22 u24 u26 u27 u28 u34 (fun tmp => q2011 tmp u36 u39 u43) u36 u38 u39 u40 u43 u44 u55 u59 u91 u140
    have q601883 : ¬f 6 → ¬f 11 → f 20 → f 22 → ¬f 24 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → f 36 → f 38 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 55 → ¬f 91 → f 140 → False := fun u6 u11 u20 u22 u24 u26 u27 u28 u34 u36 u38 u39 u40 u43 u44 u55 u91 u140 => q601882 u6 u11 u20 u22 u24 u26 u27 u28 u34 u36 u38 u39 u40 u43 u44 u55 (fun tmp => q3708 u27 u43 tmp) u91 u140
    have q601884 : ¬f 6 → f 20 → f 22 → ¬f 24 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → f 36 → f 38 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 55 → ¬f 91 → f 140 → False := fun u6 u20 u22 u24 u26 u27 u28 u34 u36 u38 u39 u40 u43 u44 u55 u91 u140 => q601883 u6 (fun tmp => q588 tmp u27 u43) u20 u22 u24 u26 u27 u28 u34 u36 u38 u39 u40 u43 u44 u55 u91 u140
    have q601885 : ¬f 6 → f 20 → f 22 → ¬f 24 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → f 36 → f 38 → f 39 → ¬f 40 → f 43 → ¬f 44 → ¬f 55 → ¬f 91 → False := fun u6 u20 u22 u24 u26 u27 u28 u34 u36 u38 u39 u40 u43 u44 u55 u91 => q191333 u27 u43 u44 (fun tmp => q601884 u6 u20 u22 u24 u26 u27 u28 u34 u36 u38 u39 u40 u43 u44 u55 u91 tmp)
    have q601897 : ¬f 6 → f 20 → f 22 → ¬f 24 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → f 36 → f 38 → f 39 → ¬f 40 → f 43 → ¬f 55 → ¬f 91 → False := fun u6 u20 u22 u24 u26 u27 u28 u34 u36 u38 u39 u40 u43 u55 u91 => q601885 u6 u20 u22 u24 u26 u27 u28 u34 u36 u38 u39 u40 u43 (fun tmp => q571771 tmp) u55 u91
    have q601903 : ¬f 6 → f 20 → f 22 → ¬f 24 → ¬f 26 → ¬f 28 → ¬f 34 → f 36 → f 38 → f 39 → ¬f 40 → f 43 → ¬f 55 → ¬f 91 → False := fun u6 u20 u22 u24 u26 u28 u34 u36 u38 u39 u40 u43 u55 u91 => q17282 (fun tmp => q601897 u6 u20 u22 u24 u26 tmp u28 u34 u36 u38 u39 u40 u43 u55 u91) u91
    have q601904 : ¬f 6 → f 20 → f 22 → ¬f 26 → ¬f 28 → ¬f 34 → f 36 → f 38 → f 39 → ¬f 40 → f 43 → ¬f 55 → ¬f 91 → False := fun u6 u20 u22 u26 u28 u34 u36 u38 u39 u40 u43 u55 u91 => q601903 u6 u20 u22 (fun tmp => q1352 u20 tmp) u26 u28 u34 u36 u38 u39 u40 u43 u55 u91
    have q601906 : ¬f 6 → f 20 → f 22 → ¬f 26 → ¬f 28 → f 36 → f 38 → f 39 → ¬f 40 → f 43 → ¬f 55 → ¬f 91 → False := fun u6 u20 u22 u26 u28 u36 u38 u39 u40 u43 u55 u91 => q601904 u6 u20 u22 u26 u28 (fun tmp => q1953 tmp u36 u38) u36 u38 u39 u40 u43 u55 u91
    have q601908 : f 20 → f 22 → ¬f 26 → ¬f 28 → f 36 → f 38 → f 39 → ¬f 40 → f 43 → ¬f 55 → ¬f 91 → False := fun u20 u22 u26 u28 u36 u38 u39 u40 u43 u55 u91 => q601906 (fun tmp => q321 tmp u22 u38) u20 u22 u26 u28 u36 u38 u39 u40 u43 u55 u91
    have q601909 : f 61 → f 90 → f 93 → ¬f 110 → False := fun u61 u90 u93 u110 => q200500 u90 u93 u110 (fun tmp => q6894 u61 u93 tmp)
    have q601910 : ¬f 6 → ¬f 34 → f 38 → ¬f 40 → ¬f 54 → f 61 → f 90 → f 93 → ¬f 166 → False := fun u6 u34 u38 u40 u54 u61 u90 u93 u166 => q601909 u61 u90 u93 (fun tmp => q199258 u6 u34 u38 u40 u54 tmp u166)
    have q601911 : ¬f 6 → ¬f 34 → f 38 → ¬f 40 → ¬f 47 → ¬f 54 → ¬f 55 → ¬f 59 → f 90 → f 93 → ¬f 166 → ¬f 191 → False := fun u6 u34 u38 u40 u47 u54 u55 u59 u90 u93 u166 u191 => q4009 u47 u55 u59 (fun tmp => q601910 u6 u34 u38 u40 u54 tmp u90 u93 u166) u191
    have q601912 : ¬f 6 → ¬f 34 → f 38 → ¬f 40 → ¬f 47 → ¬f 54 → ¬f 55 → ¬f 59 → f 90 → f 93 → f 140 → ¬f 191 → False := fun u6 u34 u38 u40 u47 u54 u55 u59 u90 u93 u140 u191 => q601911 u6 u34 u38 u40 u47 u54 u55 u59 u90 u93 (fun tmp => q2263 u140 tmp) u191
    have q601913 : ¬f 6 → ¬f 34 → f 38 → ¬f 40 → ¬f 47 → ¬f 54 → ¬f 55 → ¬f 59 → f 90 → f 93 → f 140 → False := fun u6 u34 u38 u40 u47 u54 u55 u59 u90 u93 u140 => q601912 u6 u34 u38 u40 u47 u54 u55 u59 u90 u93 u140 (fun tmp => q4022 u140 tmp)
    have q601914 : ¬f 6 → f 27 → ¬f 28 → ¬f 34 → f 38 → ¬f 40 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 55 → ¬f 59 → ¬f 78 → ¬f 79 → f 90 → f 93 → False := fun u6 u27 u28 u34 u38 u40 u44 u47 u54 u55 u59 u78 u79 u90 u93 => q596261 u27 u28 u44 u78 u79 (fun tmp => q601913 u6 u34 u38 u40 u47 u54 u55 u59 u90 u93 tmp)
    have q601915 : ¬f 6 → f 27 → ¬f 28 → ¬f 34 → f 38 → ¬f 40 → ¬f 44 → ¬f 47 → ¬f 54 → ¬f 55 → ¬f 59 → ¬f 78 → ¬f 79 → f 90 → ¬f 109 → False := fun u6 u27 u28 u34 u38 u40 u44 u47 u54 u55 u59 u78 u79 u90 u109 => q4757 u78 u79 (fun tmp => q601914 u6 u27 u28 u34 u38 u40 u44 u47 u54 u55 u59 u78 u79 u90 tmp) u109
    have q601916 : ¬f 6 → f 27 → ¬f 28 → ¬f 34 → f 38 → ¬f 40 → ¬f 44 → ¬f 54 → ¬f 55 → ¬f 59 → ¬f 78 → ¬f 79 → f 90 → f 107 → ¬f 109 → f 111 → False := fun u6 u27 u28 u34 u38 u40 u44 u54 u55 u59 u78 u79 u90 u107 u109 u111 => q601915 u6 u27 u28 u34 u38 u40 u44 (fun tmp => q6276 tmp u107 u111) u54 u55 u59 u78 u79 u90 u109
    have q601917 : ¬f 6 → f 27 → ¬f 28 → ¬f 34 → f 38 → ¬f 40 → ¬f 44 → ¬f 54 → ¬f 55 → ¬f 59 → ¬f 79 → f 90 → f 107 → ¬f 108 → ¬f 109 → f 111 → False := fun u6 u27 u28 u34 u38 u40 u44 u54 u55 u59 u79 u90 u107 u108 u109 u111 => q601916 u6 u27 u28 u34 u38 u40 u44 u54 u55 u59 (fun tmp => q470581 tmp u108) u79 u90 u107 u109 u111
    have q601918 : ¬f 6 → f 27 → ¬f 28 → ¬f 34 → f 38 → ¬f 40 → ¬f 43 → ¬f 44 → ¬f 54 → ¬f 55 → ¬f 59 → ¬f 75 → ¬f 79 → f 90 → f 107 → ¬f 108 → ¬f 109 → False := fun u6 u27 u28 u34 u38 u40 u43 u44 u54 u55 u59 u75 u79 u90 u107 u108 u109 => q6131 u43 u75 u107 u108 (fun tmp => q601917 u6 u27 u28 u34 u38 u40 u44 u54 u55 u59 u79 u90 u107 u108 u109 tmp)
    have q601919 : ¬f 6 → f 27 → ¬f 28 → ¬f 34 → f 38 → ¬f 40 → ¬f 43 → ¬f 44 → ¬f 54 → ¬f 55 → ¬f 59 → ¬f 75 → ¬f 79 → f 90 → f 107 → ¬f 108 → False := fun u6 u27 u28 u34 u38 u40 u43 u44 u54 u55 u59 u75 u79 u90 u107 u108 => q601918 u6 u27 u28 u34 u38 u40 u43 u44 u54 u55 u59 u75 u79 u90 u107 u108 (fun tmp => q254140 u107 u108 tmp)
    have q601920 : ¬f 6 → f 27 → ¬f 28 → ¬f 34 → f 38 → ¬f 40 → ¬f 43 → ¬f 44 → ¬f 54 → ¬f 55 → ¬f 75 → ¬f 79 → f 90 → f 107 → ¬f 108 → f 123 → False := fun u6 u27 u28 u34 u38 u40 u43 u44 u54 u55 u75 u79 u90 u107 u108 u123 => q601919 u6 u27 u28 u34 u38 u40 u43 u44 u54 u55 (fun tmp => q6808 tmp u107 u123) u75 u79 u90 u107 u108
    have q601921 : ¬f 6 → f 27 → ¬f 28 → ¬f 34 → f 38 → ¬f 40 → ¬f 43 → ¬f 44 → ¬f 54 → ¬f 55 → ¬f 75 → ¬f 79 → f 90 → f 107 → f 123 → False := fun u6 u27 u28 u34 u38 u40 u43 u44 u54 u55 u75 u79 u90 u107 u123 => q601920 u6 u27 u28 u34 u38 u40 u43 u44 u54 u55 u75 u79 u90 u107 (fun tmp => q6143 u107 tmp) u123
    have q601922 : ¬f 6 → f 27 → ¬f 28 → ¬f 34 → f 38 → ¬f 40 → ¬f 43 → ¬f 44 → ¬f 54 → ¬f 55 → ¬f 75 → ¬f 79 → f 90 → f 107 → False := fun u6 u27 u28 u34 u38 u40 u43 u44 u54 u55 u75 u79 u90 u107 => q573218 u43 u75 (fun tmp => q601921 u6 u27 u28 u34 u38 u40 u43 u44 u54 u55 u75 u79 u90 u107 tmp)
    have q601923 : ¬f 6 → f 27 → ¬f 28 → ¬f 34 → f 38 → ¬f 40 → ¬f 43 → ¬f 44 → ¬f 54 → ¬f 55 → ¬f 75 → ¬f 79 → f 90 → False := fun u6 u27 u28 u34 u38 u40 u43 u44 u54 u55 u75 u79 u90 => q17314 u43 (fun tmp => q601922 u6 u27 u28 u34 u38 u40 u43 u44 u54 u55 u75 u79 u90 tmp)
    have q601924 : ¬f 6 → f 20 → f 22 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → f 36 → f 38 → f 39 → ¬f 40 → ¬f 44 → ¬f 54 → ¬f 55 → ¬f 75 → ¬f 79 → f 90 → ¬f 91 → False := fun u6 u20 u22 u26 u27 u28 u34 u36 u38 u39 u40 u44 u54 u55 u75 u79 u90 u91 => q601923 u6 u27 u28 u34 u38 u40 (fun tmp => q601908 u20 u22 u26 u28 u36 u38 u39 u40 tmp u55 u91) u44 u54 u55 u75 u79 u90
    have q601925 : ¬f 6 → f 20 → f 22 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → f 36 → f 38 → ¬f 40 → ¬f 44 → ¬f 54 → ¬f 55 → ¬f 75 → ¬f 79 → f 87 → f 90 → ¬f 91 → False := fun u6 u20 u22 u26 u27 u28 u34 u36 u38 u40 u44 u54 u55 u75 u79 u87 u90 u91 => q128560 (fun tmp => q601924 u6 u20 u22 u26 u27 u28 u34 u36 u38 tmp u40 u44 u54 u55 u75 u79 u90 u91) u87
    have q601926 : ¬f 6 → f 20 → f 22 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → f 36 → f 38 → ¬f 40 → ¬f 44 → ¬f 54 → ¬f 55 → ¬f 75 → ¬f 79 → f 90 → ¬f 91 → f 119 → False := fun u6 u20 u22 u26 u27 u28 u34 u36 u38 u40 u44 u54 u55 u75 u79 u90 u91 u119 => q601861 u20 u28 u75 (fun tmp => q601925 u6 u20 u22 u26 u27 u28 u34 u36 u38 u40 u44 u54 u55 u75 u79 tmp u90 u91) u91 u119
    have q601927 : ¬f 6 → f 20 → f 22 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → f 36 → f 38 → ¬f 40 → ¬f 44 → ¬f 54 → ¬f 55 → ¬f 79 → f 90 → ¬f 91 → f 119 → False := fun u6 u20 u22 u26 u27 u28 u34 u36 u38 u40 u44 u54 u55 u79 u90 u91 u119 => q601926 u6 u20 u22 u26 u27 u28 u34 u36 u38 u40 u44 u54 u55 (fun tmp => q380656 tmp u79 u91) u79 u90 u91 u119
    have q601942 : ¬f 6 → f 20 → f 22 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → f 36 → f 38 → ¬f 40 → ¬f 54 → ¬f 55 → ¬f 79 → f 90 → ¬f 91 → f 119 → False := fun u6 u20 u22 u26 u27 u28 u34 u36 u38 u40 u54 u55 u79 u90 u91 u119 => q601927 u6 u20 u22 u26 u27 u28 u34 u36 u38 u40 (fun tmp => q571771 tmp) u54 u55 u79 u90 u91 u119
    have q601944 : ¬f 6 → f 20 → f 22 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → f 36 → f 38 → ¬f 54 → ¬f 55 → ¬f 79 → f 90 → ¬f 91 → f 119 → False := fun u6 u20 u22 u26 u27 u28 u34 u36 u38 u54 u55 u79 u90 u91 u119 => q601942 u6 u20 u22 u26 u27 u28 u34 u36 u38 (fun tmp => q601067 tmp) u54 u55 u79 u90 u91 u119
    have q601945 : ¬f 6 → f 20 → f 22 → ¬f 26 → f 27 → ¬f 28 → ¬f 34 → f 36 → f 38 → ¬f 54 → ¬f 55 → ¬f 79 → ¬f 91 → f 119 → False := fun u6 u20 u22 u26 u27 u28 u34 u36 u38 u54 u55 u79 u91 u119 => q17269 u26 (fun tmp => q601944 u6 u20 u22 u26 u27 u28 u34 u36 u38 u54 u55 u79 tmp u91 u119)
    have q601946 : ¬f 6 → f 20 → f 22 → ¬f 26 → ¬f 28 → ¬f 34 → f 36 → f 38 → ¬f 54 → ¬f 55 → ¬f 79 → ¬f 91 → f 119 → False := fun u6 u20 u22 u26 u28 u34 u36 u38 u54 u55 u79 u91 u119 => q17282 (fun tmp => q601945 u6 u20 u22 u26 tmp u28 u34 u36 u38 u54 u55 u79 u91 u119) u91
    have q601947 : ¬f 6 → f 20 → f 22 → ¬f 26 → ¬f 28 → f 36 → f 38 → ¬f 54 → ¬f 55 → ¬f 79 → ¬f 91 → f 119 → False := fun u6 u20 u22 u26 u28 u36 u38 u54 u55 u79 u91 u119 => q601946 u6 u20 u22 u26 u28 (fun tmp => q1953 tmp u36 u38) u36 u38 u54 u55 u79 u91 u119
    have q601949 : ¬f 6 → f 20 → f 22 → ¬f 26 → ¬f 28 → f 36 → f 38 → ¬f 54 → ¬f 79 → ¬f 91 → f 119 → False := fun u6 u20 u22 u26 u28 u36 u38 u54 u79 u91 u119 => q601947 u6 u20 u22 u26 u28 u36 u38 u54 (fun tmp => q142163 tmp u119) u79 u91 u119
    have q601950 : f 20 → f 22 → ¬f 26 → ¬f 28 → f 36 → f 38 → ¬f 54 → ¬f 79 → ¬f 91 → f 119 → False := fun u20 u22 u26 u28 u36 u38 u54 u79 u91 u119 => q601949 (fun tmp => q321 tmp u22 u38) u20 u22 u26 u28 u36 u38 u54 u79 u91 u119
    have q601951 : f 20 → f 22 → ¬f 26 → ¬f 28 → f 36 → ¬f 54 → ¬f 79 → ¬f 91 → f 119 → False := fun u20 u22 u26 u28 u36 u54 u79 u91 u119 => q516612 (fun tmp => q601950 u20 u22 u26 u28 u36 tmp u54 u79 u91 u119)
    have q601958 : f 79 → ¬f 80 → f 107 → False := fun u79 u80 u107 => q214837 u79 u80 u107 (fun tmp => q6143 u107 tmp)
    have q601959 : ¬f 43 → f 79 → ¬f 80 → False := fun u43 u79 u80 => q17314 u43 (fun tmp => q601958 u79 u80 tmp)
    have q601960 : f 20 → f 22 → ¬f 26 → ¬f 28 → f 36 → f 38 → f 39 → ¬f 40 → ¬f 55 → f 79 → ¬f 80 → ¬f 91 → False := fun u20 u22 u26 u28 u36 u38 u39 u40 u55 u79 u80 u91 => q601959 (fun tmp => q601908 u20 u22 u26 u28 u36 u38 u39 u40 tmp u55 u91) u79 u80
    have q601961 : f 20 → f 22 → ¬f 26 → ¬f 28 → f 36 → f 38 → ¬f 40 → ¬f 55 → f 79 → ¬f 80 → f 87 → ¬f 91 → False := fun u20 u22 u26 u28 u36 u38 u40 u55 u79 u80 u87 u91 => q128560 (fun tmp => q601960 u20 u22 u26 u28 u36 u38 tmp u40 u55 u79 u80 u91) u87
    have q601962 : ¬f 6 → f 20 → f 22 → ¬f 24 → ¬f 26 → ¬f 28 → ¬f 34 → f 36 → f 38 → ¬f 40 → ¬f 54 → ¬f 55 → f 79 → ¬f 80 → ¬f 91 → ¬f 102 → f 119 → False := fun u6 u20 u22 u24 u26 u28 u34 u36 u38 u40 u54 u55 u79 u80 u91 u102 u119 => q601602 u6 u24 u34 u38 u40 u54 u55 u79 (fun tmp => q601961 u20 u22 u26 u28 u36 u38 u40 u55 u79 u80 tmp u91) u102 u119
    have q601963 : ¬f 6 → f 20 → f 22 → ¬f 24 → ¬f 26 → ¬f 28 → ¬f 34 → f 36 → f 38 → ¬f 40 → ¬f 54 → ¬f 55 → f 79 → ¬f 91 → ¬f 102 → f 119 → False := fun u6 u20 u22 u24 u26 u28 u34 u36 u38 u40 u54 u55 u79 u91 u102 u119 => q601962 u6 u20 u22 u24 u26 u28 u34 u36 u38 u40 u54 u55 u79 (fun tmp => q4864 u79 tmp) u91 u102 u119
    have q601964 : ¬f 6 → f 20 → f 22 → ¬f 24 → ¬f 26 → ¬f 28 → ¬f 34 → f 36 → f 38 → ¬f 40 → ¬f 54 → ¬f 55 → ¬f 91 → ¬f 102 → f 119 → False := fun u6 u20 u22 u24 u26 u28 u34 u36 u38 u40 u54 u55 u91 u102 u119 => q601951 u20 u22 u26 u28 u36 u54 (fun tmp => q601963 u6 u20 u22 u24 u26 u28 u34 u36 u38 u40 u54 u55 tmp u91 u102 u119) u91 u119
    have q601965 : f 20 → f 22 → ¬f 24 → ¬f 26 → ¬f 28 → ¬f 34 → f 36 → f 38 → ¬f 40 → ¬f 54 → ¬f 55 → ¬f 91 → ¬f 102 → f 119 → False := fun u20 u22 u24 u26 u28 u34 u36 u38 u40 u54 u55 u91 u102 u119 => q601964 (fun tmp => q321 tmp u22 u38) u20 u22 u24 u26 u28 u34 u36 u38 u40 u54 u55 u91 u102 u119
    have q601966 : f 20 → f 22 → ¬f 24 → ¬f 26 → ¬f 28 → ¬f 34 → f 36 → f 38 → ¬f 40 → ¬f 54 → ¬f 91 → ¬f 102 → f 119 → False := fun u20 u22 u24 u26 u28 u34 u36 u38 u40 u54 u91 u102 u119 => q601965 u20 u22 u24 u26 u28 u34 u36 u38 u40 u54 (fun tmp => q142163 tmp u119) u91 u102 u119
    have q601967 : f 20 → ¬f 24 → ¬f 26 → ¬f 28 → ¬f 34 → f 36 → f 38 → ¬f 40 → ¬f 54 → ¬f 86 → ¬f 91 → ¬f 102 → f 119 → False := fun u20 u24 u26 u28 u34 u36 u38 u40 u54 u86 u91 u102 u119 => q17240 (fun tmp => q601966 u20 tmp u24 u26 u28 u34 u36 u38 u40 u54 u91 u102 u119) u86
    have q601968 : f 20 → ¬f 24 → ¬f 26 → ¬f 28 → ¬f 34 → f 36 → f 38 → ¬f 40 → ¬f 86 → ¬f 91 → ¬f 102 → f 118 → f 119 → False := fun u20 u24 u26 u28 u34 u36 u38 u40 u86 u91 u102 u118 u119 => q601967 u20 u24 u26 u28 u34 u36 u38 u40 (fun tmp => q6600 tmp u118) u86 u91 u102 u119
    have q601969 : f 20 → ¬f 24 → ¬f 26 → ¬f 28 → f 36 → f 38 → ¬f 40 → ¬f 86 → ¬f 91 → ¬f 102 → f 118 → f 119 → False := fun u20 u24 u26 u28 u36 u38 u40 u86 u91 u102 u118 u119 => q601968 u20 u24 u26 u28 (fun tmp => q1953 tmp u36 u38) u36 u38 u40 u86 u91 u102 u118 u119
    have q601970 : f 20 → ¬f 24 → ¬f 26 → ¬f 28 → f 36 → f 38 → ¬f 40 → ¬f 86 → ¬f 91 → ¬f 102 → ¬f 116 → f 118 → False := fun u20 u24 u26 u28 u36 u38 u40 u86 u91 u102 u116 u118 => q6701 u116 (fun tmp => q601969 u20 u24 u26 u28 u36 u38 u40 u86 u91 u102 u118 tmp)
    have q601971 : f 20 → ¬f 24 → ¬f 26 → ¬f 28 → f 36 → f 38 → ¬f 40 → ¬f 91 → ¬f 102 → ¬f 116 → f 118 → False := fun u20 u24 u26 u28 u36 u38 u40 u91 u102 u116 u118 => q601970 u20 u24 u26 u28 u36 u38 u40 (fun tmp => q72426 tmp u116) u91 u102 u116 u118
    have q601972 : f 20 → ¬f 24 → ¬f 26 → ¬f 28 → f 36 → f 38 → ¬f 40 → ¬f 91 → ¬f 102 → ¬f 116 → False := fun u20 u24 u26 u28 u36 u38 u40 u91 u102 u116 => q6700 u116 (fun tmp => q601971 u20 u24 u26 u28 u36 u38 u40 u91 u102 u116 tmp)
    have q601973 : f 20 → ¬f 24 → ¬f 26 → ¬f 28 → f 36 → f 38 → ¬f 40 → ¬f 91 → ¬f 116 → False := fun u20 u24 u26 u28 u36 u38 u40 u91 u116 => q601972 u20 u24 u26 u28 u36 u38 u40 u91 (fun tmp => q359456 tmp u116) u116
    have q601974 : f 20 → ¬f 24 → ¬f 26 → ¬f 28 → f 38 → ¬f 40 → ¬f 91 → ¬f 116 → False := fun u20 u24 u26 u28 u38 u40 u91 u116 => q188348 (fun tmp => q601973 u20 u24 u26 u28 tmp u38 u40 u91 u116) u116
    have q601980 : f 20 → ¬f 24 → ¬f 26 → ¬f 28 → ¬f 40 → ¬f 91 → ¬f 116 → False := fun u20 u24 u26 u28 u40 u91 u116 => q516612 (fun tmp => q601974 u20 u24 u26 u28 tmp u40 u91 u116)
    have q601982 : f 20 → ¬f 24 → ¬f 26 → ¬f 28 → ¬f 91 → ¬f 116 → False := fun u20 u24 u26 u28 u91 u116 => q601980 u20 u24 u26 u28 (fun tmp => q601067 tmp) u91 u116
    have q601988 : f 20 → ¬f 24 → ¬f 26 → ¬f 91 → f 92 → ¬f 116 → False := fun u20 u24 u26 u91 u92 u116 => q601982 u20 u24 u26 (fun tmp => q1597 tmp u92) u91 u116
    have q601991 : f 20 → ¬f 24 → ¬f 26 → f 90 → f 92 → ¬f 116 → False := fun u20 u24 u26 u90 u92 u116 => q601988 u20 u24 u26 (fun tmp => q5412 u90 tmp u92) u92 u116
    have q601992 : f 20 → ¬f 26 → f 90 → f 92 → ¬f 116 → False := fun u20 u26 u90 u92 u116 => q601991 u20 (fun tmp => q1352 u20 tmp) u26 u90 u92 u116
    have q601993 : ¬f 26 → ¬f 84 → f 90 → f 92 → ¬f 116 → False := fun u26 u84 u90 u92 u116 => q17224 (fun tmp => q601992 tmp u26 u90 u92 u116) u84
    have q601994 : ¬f 26 → f 90 → f 92 → ¬f 116 → False := fun u26 u90 u92 u116 => q601993 u26 (fun tmp => q5429 tmp u90 u92) u90 u92 u116
    have q601995 : ¬f 26 → f 92 → ¬f 116 → False := fun u26 u92 u116 => q17269 u26 (fun tmp => q601994 u26 tmp u92 u116)
    have q601997 : ¬f 26 → ¬f 116 → False := fun u26 u116 => q601827 (fun tmp => q601995 u26 tmp u116)
    have q602000 : f 27 → ¬f 28 → ¬f 43 → ¬f 44 → ¬f 123 → ¬f 140 → False := fun u27 u28 u43 u44 u123 u140 => q669 (fun tmp => q594918 tmp u27 u43 u123) u28 u44 u140
    have q602001 : f 27 → ¬f 28 → ¬f 44 → f 92 → ¬f 123 → ¬f 140 → False := fun u27 u28 u44 u92 u123 u140 => q602000 u27 u28 (fun tmp => q196133 u28 tmp u92 u140) u44 u123 u140
    have q602002 : f 27 → ¬f 28 → ¬f 44 → f 92 → ¬f 123 → f 164 → False := fun u27 u28 u44 u92 u123 u164 => q602001 u27 u28 u44 u92 u123 (fun tmp => q2128 tmp u164)
    have q602003 : f 27 → ¬f 28 → f 38 → ¬f 44 → ¬f 52 → f 92 → ¬f 100 → ¬f 123 → False := fun u27 u28 u38 u44 u52 u92 u100 u123 => q195266 u38 u44 u52 u100 (fun tmp => q602002 u27 u28 u44 u92 u123 tmp)
    have q602004 : f 27 → ¬f 28 → f 38 → ¬f 44 → ¬f 52 → f 92 → ¬f 100 → f 116 → False := fun u27 u28 u38 u44 u52 u92 u100 u116 => q602003 u27 u28 u38 u44 u52 u92 u100 (fun tmp => q6848 u92 u116 tmp)
    have q602005 : f 27 → ¬f 28 → f 38 → ¬f 44 → ¬f 52 → f 92 → f 116 → False := fun u27 u28 u38 u44 u52 u92 u116 => q602004 u27 u28 u38 u44 u52 u92 (fun tmp => q6516 tmp u116) u116
    have q602006 : f 27 → ¬f 28 → f 38 → ¬f 44 → f 92 → f 116 → False := fun u27 u28 u38 u44 u92 u116 => q602005 u27 u28 u38 u44 (fun tmp => q6518 tmp u116) u92 u116
    have q602007 : ¬f 26 → f 27 → ¬f 28 → f 38 → ¬f 44 → f 92 → False := fun u26 u27 u28 u38 u44 u92 => q601997 u26 (fun tmp => q602006 u27 u28 u38 u44 u92 tmp)
    have q602008 : ¬f 26 → ¬f 28 → f 38 → ¬f 44 → ¬f 91 → f 92 → False := fun u26 u28 u38 u44 u91 u92 => q17282 (fun tmp => q602007 u26 tmp u28 u38 u44 u92) u91
    have q602009 : ¬f 26 → ¬f 28 → f 38 → ¬f 44 → f 90 → f 92 → False := fun u26 u28 u38 u44 u90 u92 => q602008 u26 u28 u38 u44 (fun tmp => q5412 u90 tmp u92) u92
    have q602010 : ¬f 26 → ¬f 28 → f 38 → ¬f 44 → f 92 → False := fun u26 u28 u38 u44 u92 => q17269 u26 (fun tmp => q602009 u26 u28 u38 u44 tmp u92)
    have q602013 : ¬f 26 → ¬f 28 → f 38 → f 92 → False := fun u26 u28 u38 u92 => q602010 u26 u28 u38 (fun tmp => q571771 tmp) u92
    have q602015 : ¬f 26 → ¬f 28 → f 92 → False := fun u26 u28 u92 => q516612 (fun tmp => q602013 u26 u28 tmp u92)
    have q602022 : ¬f 26 → f 92 → False := fun u26 u92 => q602015 u26 (fun tmp => q1597 tmp u92) u92
    have q602023 : ¬f 26 → False := fun u26 => q601827 (fun tmp => q602022 u26 tmp)
    have q602028 : f 22 → ¬f 24 → f 26 → ¬f 28 → ¬f 160 → False := fun u22 u24 u26 u28 u160 => q1847 u24 u28 (fun tmp => q1703 u22 u26 tmp) u160
    have q602029 : f 22 → f 26 → ¬f 28 → ¬f 160 → False := fun u22 u26 u28 u160 => q602028 u22 (fun tmp => q1346 u22 tmp) u26 u28 u160
    have q602030 : f 38 → ¬f 44 → f 86 → ¬f 118 → ¬f 164 → False := fun u38 u44 u86 u118 u164 => q72426 u86 (fun tmp => q597601 u38 u44 tmp u118 u164)
    have q602031 : f 38 → ¬f 44 → f 86 → ¬f 164 → False := fun u38 u44 u86 u164 => q602030 u38 u44 u86 (fun tmp => q6599 u86 tmp) u164
    have q602032 : ¬f 22 → f 38 → ¬f 44 → ¬f 164 → False := fun u22 u38 u44 u164 => q17240 u22 (fun tmp => q602031 u38 u44 tmp u164)
    have q602033 : f 26 → ¬f 28 → f 38 → ¬f 44 → ¬f 160 → ¬f 164 → False := fun u26 u28 u38 u44 u160 u164 => q602032 (fun tmp => q602029 tmp u26 u28 u160) u38 u44 u164
    have q602034 : f 26 → ¬f 28 → f 38 → ¬f 44 → f 140 → ¬f 160 → False := fun u26 u28 u38 u44 u140 u160 => q602033 u26 u28 u38 u44 u160 (fun tmp => q2128 u140 tmp)
    have q602035 : f 26 → ¬f 28 → f 38 → ¬f 44 → f 140 → False := fun u26 u28 u38 u44 u140 => q602034 u26 u28 u38 u44 u140 (fun tmp => q1855 u140 tmp)
    have q602036 : f 26 → ¬f 28 → f 38 → ¬f 44 → False := fun u26 u28 u38 u44 => q198540 u26 u44 (fun tmp => q602035 u26 u28 u38 u44 tmp)
    have q602037 : ¬f 28 → f 38 → ¬f 44 → False := fun u28 u38 u44 => q602023 (fun tmp => q602036 tmp u28 u38 u44)
    have q602038 : f 38 → ¬f 44 → f 92 → False := fun u38 u44 u92 => q602037 (fun tmp => q1597 tmp u92) u38 u44
    have q602039 : f 38 → ¬f 44 → False := fun u38 u44 => q601827 (fun tmp => q602038 u38 u44 tmp)
    have q602040 : ¬f 44 → False := fun u44 => q516612 (fun tmp => q602039 tmp u44)
    have q602042 : False := q602040 (fun tmp => q571771 tmp)
    exact q602042
  dsimp only
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact p602044
