import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have p537 : (f 10 → f 12 → f 14 → f 42 → False) := fun t10 t12 t14 t42 => upper 10 12 14 42 (by decide) t10 t12 t14 t42
  have p540 : (f 2 → f 10 → f 12 → f 42 → False) := fun t2 t10 t12 t42 => upper 10 2 12 42 (by decide) t10 t2 t12 t42
  have p542 : (f 10 → f 12 → f 26 → f 42 → False) := fun t10 t12 t26 t42 => upper 10 12 26 42 (by decide) t10 t12 t26 t42
  have p544 : (f 10 → f 12 → f 42 → f 74 → False) := fun t10 t12 t42 t74 => upper 10 12 42 74 (by decide) t10 t12 t42 t74
  have p583 : (f 11 → f 12 → f 15 → f 43 → False) := fun t11 t12 t15 t43 => upper 11 12 15 43 (by decide) t11 t12 t15 t43
  have p586 : (f 3 → f 11 → f 12 → f 43 → False) := fun t3 t11 t12 t43 => upper 11 3 12 43 (by decide) t11 t3 t12 t43
  have p588 : (f 11 → f 12 → f 27 → f 43 → False) := fun t11 t12 t27 t43 => upper 11 12 27 43 (by decide) t11 t12 t27 t43
  have p590 : (f 11 → f 12 → f 43 → f 75 → False) := fun t11 t12 t43 t75 => upper 11 12 43 75 (by decide) t11 t12 t43 t75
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
  have p690 : (f 14 → f 15 → False) := fun t14 t15 => upper 13 14 15 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t15 (alt 12 (by simp) (by decide))
  have p699 : (f 14 → f 29 → False) := fun t14 t29 => upper 13 14 29 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t29 (alt 12 (by simp) (by decide))
  have p709 : (f 15 → f 29 → False) := fun t15 t29 => upper 13 15 29 77 (by decide) (basePin 12 (by simp) (by decide)) t15 t29 (alt 12 (by simp) (by decide))
  have p720 : (f 29 → f 45 → False) := fun t29 t45 => upper 13 29 45 77 (by decide) (basePin 12 (by simp) (by decide)) t29 t45 (alt 12 (by simp) (by decide))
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
  have p858 : (f 12 → f 15 → f 16 → False) := fun t12 t15 t16 => upper 16 8 12 15 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t15
  have p868 : (f 12 → f 14 → f 16 → False) := fun t12 t14 t16 => upper 16 8 12 14 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t14
  have p878 : (f 12 → f 16 → f 32 → False) := fun t12 t16 t32 => upper 16 8 12 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t32
  have p988 : (f 18 → f 20 → f 22 → f 82 → False) := fun t18 t20 t22 t82 => upper 18 20 22 82 (by decide) t18 t20 t22 t82
  have p1035 : (f 19 → f 20 → f 23 → f 27 → False) := fun t19 t20 t23 t27 => upper 19 20 23 27 (by decide) t19 t20 t23 t27
  have p1038 : (f 19 → f 20 → f 23 → f 83 → False) := fun t19 t20 t23 t83 => upper 19 20 23 83 (by decide) t19 t20 t23 t83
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
  have p1333 : (f 20 → f 23 → f 24 → False) := fun t20 t23 t24 => upper 24 8 20 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t23
  have p1336 : (f 23 → f 24 → f 32 → False) := fun t23 t24 t32 => upper 24 8 23 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t32
  have p1339 : (f 23 → f 24 → f 56 → False) := fun t23 t24 t56 => upper 24 8 23 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t56
  have p1346 : (f 22 → f 24 → f 32 → False) := fun t22 t24 t32 => upper 24 8 22 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t32
  have p1352 : (f 20 → f 24 → f 32 → False) := fun t20 t24 t32 => upper 24 8 20 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t32
  have p1358 : (f 24 → f 32 → f 56 → False) := fun t24 t32 t56 => upper 24 8 32 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t32 t56
  have p1574 : (f 12 → f 27 → f 28 → f 32 → False) := fun t12 t27 t28 t32 => upper 28 12 27 32 (by decide) t28 t12 t27 t32
  have p1577 : (f 12 → f 20 → f 27 → f 28 → False) := fun t12 t20 t27 t28 => upper 28 12 20 27 (by decide) t28 t12 t20 t27
  have p1578 : (f 20 → f 27 → f 28 → f 60 → False) := fun t20 t27 t28 t60 => upper 28 20 27 60 (by decide) t28 t20 t27 t60
  have p1580 : (f 12 → f 27 → f 28 → f 60 → False) := fun t12 t27 t28 t60 => upper 28 12 27 60 (by decide) t28 t12 t27 t60
  have p1584 : (f 12 → f 26 → f 28 → f 32 → False) := fun t12 t26 t28 t32 => upper 28 12 26 32 (by decide) t28 t12 t26 t32
  have p1585 : (f 26 → f 28 → f 32 → f 60 → False) := fun t26 t28 t32 t60 => upper 28 26 32 60 (by decide) t28 t26 t32 t60
  have p1590 : (f 12 → f 26 → f 28 → f 60 → False) := fun t12 t26 t28 t60 => upper 28 12 26 60 (by decide) t28 t12 t26 t60
  have p1593 : (f 12 → f 20 → f 28 → f 32 → False) := fun t12 t20 t28 t32 => upper 28 12 20 32 (by decide) t28 t12 t20 t32
  have p1594 : (f 20 → f 28 → f 32 → f 60 → False) := fun t20 t28 t32 t60 => upper 28 20 32 60 (by decide) t28 t20 t32 t60
  have p1596 : (f 12 → f 28 → f 32 → f 60 → False) := fun t12 t28 t32 t60 => upper 28 12 32 60 (by decide) t28 t12 t32 t60
  have p1599 : (f 12 → f 20 → f 28 → f 60 → False) := fun t12 t20 t28 t60 => upper 28 12 20 60 (by decide) t28 t12 t20 t60
  have p1610 : (f 28 → f 32 → f 60 → f 64 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=27 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h2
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
  have p1628 : (f 29 → f 30 → f 31 → False) := fun t29 t30 t31 => upper 29 13 30 31 (by decide) t29 (basePin 12 (by simp) (by decide)) t30 t31
  have p1724 : (¬f 14 → ¬f 22 → ¬f 26 → ¬f 29 → f 30 → ¬f 62 → ¬f 94 → ¬f 158 → False) := by
    intro n14 n22 n26 n29 n30 n62 n94 n158
    have r := n30
    change ∃ i, (z i).2.val=29 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n158 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n158 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (31 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (29 ^^^ q.val) = true →
            q.val=13 ∨ q.val=21 ∨ q.val=25 ∨ q.val=28 ∨ q.val=61 ∨ q.val=31 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n14 ⟨j,t,sj⟩).elim
        · exact (n22 ⟨j,t,sj⟩).elim
        · exact (n26 ⟨j,t,sj⟩).elim
        · exact (n29 ⟨j,t,sj⟩).elim
        · exact (n62 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n94 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p1782 : (¬f 15 → ¬f 23 → ¬f 27 → ¬f 29 → f 31 → ¬f 63 → ¬f 95 → ¬f 159 → False) := by
    intro n15 n23 n27 n29 n31 n63 n95 n159
    have r := n31
    change ∃ i, (z i).2.val=30 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n159 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n159 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (31 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (30 ^^^ q.val) = true →
            q.val=14 ∨ q.val=22 ∨ q.val=26 ∨ q.val=28 ∨ q.val=62 ∨ q.val=31 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n15 ⟨j,t,sj⟩).elim
        · exact (n23 ⟨j,t,sj⟩).elim
        · exact (n27 ⟨j,t,sj⟩).elim
        · exact (n29 ⟨j,t,sj⟩).elim
        · exact (n63 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n95 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p1792 : (f 129 → f 159 → False) := exclude 0 30 (by decide +kernel)
  have p1821 : (f 31 → f 32 → f 64 → f 96 → False) := fun t31 t32 t64 t96 => upper 32 31 64 96 (by decide) t32 t31 t64 t96
  have p1841 : (f 16 → f 32 → f 64 → f 96 → False) := fun t16 t32 t64 t96 => upper 32 16 64 96 (by decide) t32 t16 t64 t96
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
  have p1953 : (f 34 → f 36 → f 38 → f 42 → False) := fun t34 t36 t38 t42 => upper 34 36 38 42 (by decide) t34 t36 t38 t42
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
  have p2248 : (¬f 6 → ¬f 34 → ¬f 37 → f 38 → ¬f 40 → ¬f 54 → ¬f 102 → ¬f 166 → False) := by
    intro n6 n34 n37 n38 n40 n54 n102 n166
    have r := n38
    change ∃ i, (z i).2.val=37 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n166 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n166 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (45 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (37 ^^^ q.val) = true →
            q.val=5 ∨ q.val=33 ∨ q.val=36 ∨ q.val=39 ∨ q.val=53 ∨ q.val=45 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n6 ⟨j,t,sj⟩).elim
        · exact (n34 ⟨j,t,sj⟩).elim
        · exact (n37 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n54 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n102 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p2275 : (f 164 → f 166 → False) := exclude 35 37 (by decide +kernel)
  have p2298 : (f 7 → f 37 → f 39 → f 55 → False) := fun t7 t37 t39 t55 => upper 39 7 37 55 (by decide) t39 t7 t37 t55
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
  have p3019 : (f 158 → f 177 → False) := exclude 29 48 (by decide +kernel)
  have p3244 : (f 53 → f 54 → f 55 → False) := fun t53 t54 t55 => upper 53 49 54 55 (by decide) t53 (basePin 48 (by simp) (by decide)) t54 t55
  have p3334 : (f 38 → f 50 → f 54 → f 56 → False) := fun t38 t50 t54 t56 => upper 54 38 50 56 (by decide) t54 t38 t50 t56
  have p3337 : (f 38 → f 54 → f 56 → f 62 → False) := fun t38 t54 t56 t62 => upper 54 38 56 62 (by decide) t54 t38 t56 t62
  have p3338 : (f 22 → f 54 → f 56 → f 62 → False) := fun t22 t54 t56 t62 => upper 54 22 56 62 (by decide) t54 t22 t56 t62
  have p3339 : (f 54 → f 56 → f 62 → f 118 → False) := fun t54 t56 t62 t118 => upper 54 56 62 118 (by decide) t54 t56 t62 t118
  have p3340 : (f 22 → f 38 → f 54 → f 56 → False) := fun t22 t38 t54 t56 => upper 54 22 38 56 (by decide) t54 t22 t38 t56
  have p3341 : (f 38 → f 54 → f 56 → f 118 → False) := fun t38 t54 t56 t118 => upper 54 38 56 118 (by decide) t54 t38 t56 t118
  have p3342 : (f 22 → f 54 → f 56 → f 118 → False) := fun t22 t54 t56 t118 => upper 54 22 56 118 (by decide) t54 t22 t56 t118
  have p3352 : (f 22 → f 38 → f 54 → f 118 → False) := fun t22 t38 t54 t118 => upper 54 22 38 118 (by decide) t54 t22 t38 t118
  have p3395 : (f 39 → f 51 → f 55 → f 56 → False) := fun t39 t51 t55 t56 => upper 55 39 51 56 (by decide) t55 t39 t51 t56
  have p3398 : (f 39 → f 55 → f 56 → f 63 → False) := fun t39 t55 t56 t63 => upper 55 39 56 63 (by decide) t55 t39 t56 t63
  have p3399 : (f 23 → f 55 → f 56 → f 63 → False) := fun t23 t55 t56 t63 => upper 55 23 56 63 (by decide) t55 t23 t56 t63
  have p3400 : (f 55 → f 56 → f 63 → f 119 → False) := fun t55 t56 t63 t119 => upper 55 56 63 119 (by decide) t55 t56 t63 t119
  have p3401 : (f 23 → f 39 → f 55 → f 56 → False) := fun t23 t39 t55 t56 => upper 55 23 39 56 (by decide) t55 t23 t39 t56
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
  have p3497 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 55 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False) := by
    intro n24 n40 n52 n55 n56 n64 n120 n184
    have r := n56
    change ∃ i, (z i).2.val=55 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n184 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n184 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (53 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (55 ^^^ q.val) = true →
            q.val=23 ∨ q.val=39 ∨ q.val=51 ∨ q.val=54 ∨ q.val=63 ∨ q.val=53 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        · exact (n55 ⟨j,t,sj⟩).elim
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
  have p3609 : (f 42 → f 57 → f 58 → f 60 → False) := fun t42 t57 t58 t60 => upper 58 42 57 60 (by decide) t58 t42 t57 t60
  have p3623 : (f 42 → f 58 → f 60 → f 62 → False) := fun t42 t58 t60 t62 => upper 58 42 60 62 (by decide) t58 t42 t60 t62
  have p3629 : (f 26 → f 42 → f 58 → f 60 → False) := fun t26 t42 t58 t60 => upper 58 26 42 60 (by decide) t58 t26 t42 t60
  have p3692 : (f 27 → f 43 → f 59 → f 60 → False) := fun t27 t43 t59 t60 => upper 59 27 43 60 (by decide) t59 t27 t43 t60
  have p3789 : (¬f 28 → ¬f 44 → ¬f 52 → ¬f 58 → f 60 → ¬f 64 → ¬f 124 → ¬f 188 → False) := by
    intro n28 n44 n52 n58 n60 n64 n124 n188
    have r := n60
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n188 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n188 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (58 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (59 ^^^ q.val) = true →
            q.val=27 ∨ q.val=43 ∨ q.val=51 ∨ q.val=57 ∨ q.val=63 ∨ q.val=58 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n124 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p3790 : (¬f 28 → ¬f 44 → ¬f 52 → ¬f 59 → f 60 → ¬f 64 → ¬f 124 → ¬f 188 → False) := by
    intro n28 n44 n52 n59 n60 n64 n124 n188
    have r := n60
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n188 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n188 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (57 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (59 ^^^ q.val) = true →
            q.val=27 ∨ q.val=43 ∨ q.val=51 ∨ q.val=58 ∨ q.val=63 ∨ q.val=57 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n124 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p3814 : (f 164 → f 188 → False) := exclude 35 59 (by decide +kernel)
  have p4063 : (f 56 → f 60 → f 62 → f 64 → False) := fun t56 t60 t62 t64 => upper 64 56 60 62 (by decide) t64 t56 t60 t62
  have p4065 : (f 32 → f 60 → f 62 → f 64 → False) := fun t32 t60 t62 t64 => upper 64 32 60 62 (by decide) t64 t32 t60 t62
  have p4068 : (f 32 → f 56 → f 62 → f 64 → False) := fun t32 t56 t62 t64 => upper 64 32 56 62 (by decide) t64 t32 t56 t62
  have p4074 : (f 32 → f 56 → f 60 → f 64 → False) := fun t32 t56 t60 t64 => upper 64 32 56 60 (by decide) t64 t32 t56 t60
  have p4076 : (f 32 → f 48 → f 60 → f 64 → False) := fun t32 t48 t60 t64 => upper 64 32 48 60 (by decide) t64 t32 t48 t60
  have p4079 : (f 32 → f 48 → f 56 → f 64 → False) := fun t32 t48 t56 t64 => upper 64 32 48 56 (by decide) t64 t32 t48 t56
  have p4404 : (f 70 → f 86 → f 102 → False) := fun t70 t86 t102 => upper 70 72 86 102 (by decide) t70 (alt 7 (by simp) (by decide)) t86 t102
  have p4442 : (f 71 → f 87 → f 103 → False) := fun t71 t87 t103 => upper 71 72 87 103 (by decide) t71 (alt 7 (by simp) (by decide)) t87 t103
  have p4492 : (f 71 → f 104 → False) := fun t71 t104 => upper 72 8 71 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t104
  have p4502 : (f 70 → f 104 → False) := fun t70 t104 => upper 72 8 70 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t104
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
  have p4864 : (f 79 → f 80 → f 112 → False) := fun t79 t80 t112 => upper 80 72 79 112 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t112
  have p4874 : (f 78 → f 80 → f 112 → False) := fun t78 t80 t112 => upper 80 72 78 112 (by decide) t80 (alt 7 (by simp) (by decide)) t78 t112
  have p4885 : (f 80 → f 96 → f 112 → False) := fun t80 t96 t112 => upper 80 72 96 112 (by decide) t80 (alt 7 (by simp) (by decide)) t96 t112
  have p4976 : (f 18 → f 82 → f 86 → f 90 → False) := fun t18 t82 t86 t90 => upper 82 18 86 90 (by decide) t82 t18 t86 t90
  have p4987 : (¬f 18 → ¬f 66 → ¬f 81 → f 82 → ¬f 84 → ¬f 86 → ¬f 114 → False) := by
    intro n18 n66 n81 n82 n84 n86 n114
    have r := n82
    change ∃ i, (z i).2.val=17 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (25 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (17 ^^^ q.val) = true →
            q.val=1 ∨ q.val=16 ∨ q.val=19 ∨ q.val=21 ∨ q.val=49 ∨ q.val=25 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n66 ⟨j,t,sj⟩).elim
        · exact (n81 ⟨j,t,sj⟩).elim
        · exact (n84 ⟨j,t,sj⟩).elim
        · exact (n86 ⟨j,t,sj⟩).elim
        · exact (n114 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n18 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5024 : (f 19 → f 83 → f 87 → f 91 → False) := fun t19 t83 t87 t91 => upper 83 19 87 91 (by decide) t83 t19 t87 t91
  have p5035 : (¬f 19 → ¬f 67 → ¬f 81 → f 83 → ¬f 84 → ¬f 87 → ¬f 115 → False) := by
    intro n19 n67 n81 n83 n84 n87 n115
    have r := n83
    change ∃ i, (z i).2.val=18 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (26 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (18 ^^^ q.val) = true →
            q.val=2 ∨ q.val=16 ∨ q.val=19 ∨ q.val=22 ∨ q.val=50 ∨ q.val=26 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n67 ⟨j,t,sj⟩).elim
        · exact (n81 ⟨j,t,sj⟩).elim
        · exact (n84 ⟨j,t,sj⟩).elim
        · exact (n87 ⟨j,t,sj⟩).elim
        · exact (n115 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n19 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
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
  have p5400 : (¬f 27 → ¬f 75 → ¬f 83 → f 91 → ¬f 92 → ¬f 95 → ¬f 123 → False) := by
    intro n27 n75 n83 n91 n92 n95 n123
    have r := n91
    change ∃ i, (z i).2.val=26 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (24 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (26 ^^^ q.val) = true →
            q.val=10 ∨ q.val=18 ∨ q.val=27 ∨ q.val=30 ∨ q.val=58 ∨ q.val=24 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n75 ⟨j,t,sj⟩).elim
        · exact (n83 ⟨j,t,sj⟩).elim
        · exact (n92 ⟨j,t,sj⟩).elim
        · exact (n95 ⟨j,t,sj⟩).elim
        · exact (n123 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n27 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5500 : (f 93 → f 94 → f 96 → f 126 → False) := fun t93 t94 t96 t126 => upper 94 93 96 126 (by decide) t94 t93 t96 t126
  have p5514 : (f 90 → f 94 → f 96 → f 126 → False) := fun t90 t94 t96 t126 => upper 94 90 96 126 (by decide) t94 t90 t96 t126
  have p5517 : (f 86 → f 94 → f 96 → f 126 → False) := fun t86 t94 t96 t126 => upper 94 86 96 126 (by decide) t94 t86 t96 t126
  have p5519 : (f 78 → f 94 → f 96 → f 126 → False) := fun t78 t94 t96 t126 => upper 94 78 96 126 (by decide) t94 t78 t96 t126
  have p5523 : (f 86 → f 90 → f 94 → f 126 → False) := fun t86 t90 t94 t126 => upper 94 86 90 126 (by decide) t94 t86 t90 t126
  have p5527 : (f 30 → f 90 → f 94 → f 126 → False) := fun t30 t90 t94 t126 => upper 94 30 90 126 (by decide) t94 t30 t90 t126
  have p5543 : (f 93 → f 95 → f 96 → f 127 → False) := fun t93 t95 t96 t127 => upper 95 93 96 127 (by decide) t95 t93 t96 t127
  have p5547 : (f 91 → f 95 → f 96 → f 127 → False) := fun t91 t95 t96 t127 => upper 95 91 96 127 (by decide) t95 t91 t96 t127
  have p5550 : (f 87 → f 95 → f 96 → f 127 → False) := fun t87 t95 t96 t127 => upper 95 87 96 127 (by decide) t95 t87 t96 t127
  have p5552 : (f 79 → f 95 → f 96 → f 127 → False) := fun t79 t95 t96 t127 => upper 95 79 96 127 (by decide) t95 t79 t96 t127
  have p5570 : (f 31 → f 91 → f 95 → f 127 → False) := fun t31 t91 t95 t127 => upper 95 31 91 127 (by decide) t95 t31 t91 t127
  have p5573 : (f 31 → f 87 → f 95 → f 127 → False) := fun t31 t87 t95 t127 => upper 95 31 87 127 (by decide) t95 t31 t87 t127
  have p5587 : (f 32 → f 94 → f 95 → f 96 → False) := fun t32 t94 t95 t96 => upper 96 32 94 95 (by decide) t96 t32 t94 t95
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
  have p5659 : (f 33 → f 97 → False) := fun t33 t97 => upper 97 33 65 113 (by decide) t97 t33 (alt 0 (by simp) (by decide)) (alt 48 (by simp) (by decide))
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
  have p5904 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 118 → False) := by
    intro n38 n70 n98 n101 n102 n104 n118
    have r := n102
    change ∃ i, (z i).2.val=37 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (45 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (37 ^^^ q.val) = true →
            q.val=5 ∨ q.val=33 ∨ q.val=36 ∨ q.val=39 ∨ q.val=53 ∨ q.val=45 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n70 ⟨j,t,sj⟩).elim
        · exact (n98 ⟨j,t,sj⟩).elim
        · exact (n101 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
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
  have p5946 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 111 → ¬f 119 → False) := by
    intro n39 n71 n99 n101 n103 n111 n119
    have r := n103
    change ∃ i, (z i).2.val=38 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (39 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (38 ^^^ q.val) = true →
            q.val=6 ∨ q.val=34 ∨ q.val=36 ∨ q.val=46 ∨ q.val=54 ∨ q.val=39 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n71 ⟨j,t,sj⟩).elim
        · exact (n99 ⟨j,t,sj⟩).elim
        · exact (n101 ⟨j,t,sj⟩).elim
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
  have p5976 : (f 102 → f 104 → f 112 → False) := fun t102 t104 t112 => upper 104 72 102 112 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t112
  have p5987 : (f 104 → f 112 → f 120 → False) := fun t104 t112 t120 => upper 104 72 112 120 (by decide) t104 (alt 7 (by simp) (by decide)) t112 t120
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
  have p6241 : (f 106 → f 110 → f 112 → f 126 → False) := fun t106 t110 t112 t126 => upper 110 106 112 126 (by decide) t110 t106 t112 t126
  have p6244 : (f 102 → f 110 → f 112 → f 126 → False) := fun t102 t110 t112 t126 => upper 110 102 112 126 (by decide) t110 t102 t112 t126
  have p6247 : (f 78 → f 110 → f 112 → f 126 → False) := fun t78 t110 t112 t126 => upper 110 78 112 126 (by decide) t110 t78 t112 t126
  have p6248 : (f 46 → f 110 → f 112 → f 126 → False) := fun t46 t110 t112 t126 => upper 110 46 112 126 (by decide) t110 t46 t112 t126
  have p6270 : (f 109 → f 111 → f 112 → f 127 → False) := fun t109 t111 t112 t127 => upper 111 109 112 127 (by decide) t111 t109 t112 t127
  have p6277 : (f 103 → f 111 → f 112 → f 127 → False) := fun t103 t111 t112 t127 => upper 111 103 112 127 (by decide) t111 t103 t112 t127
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
  have p6366 : (f 97 → f 114 → False) := fun t97 t114 => upper 113 49 97 114 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t114
  have p6376 : (f 97 → f 115 → False) := fun t97 t115 => upper 113 49 97 115 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t115
  have p6382 : (f 97 → f 117 → False) := fun t97 t117 => upper 113 49 97 117 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t117
  have p6385 : (f 97 → f 121 → False) := fun t97 t121 => upper 113 49 97 121 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t121
  have p6529 : (¬f 52 → ¬f 84 → ¬f 100 → ¬f 114 → ¬f 115 → f 116 → ¬f 120 → False) := by
    intro n52 n84 n100 n114 n115 n116 n120
    have r := n116
    change ∃ i, (z i).2.val=51 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (59 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (51 ^^^ q.val) = true →
            q.val=19 ∨ q.val=35 ∨ q.val=49 ∨ q.val=50 ∨ q.val=55 ∨ q.val=59 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n84 ⟨j,t,sj⟩).elim
        · exact (n100 ⟨j,t,sj⟩).elim
        · exact (n114 ⟨j,t,sj⟩).elim
        · exact (n115 ⟨j,t,sj⟩).elim
        · exact (n120 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact (n52 ⟨j,by rw [←same];exact xi,by simp [sj]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6599 : (f 86 → f 118 → f 120 → f 126 → False) := fun t86 t118 t120 t126 => upper 118 86 120 126 (by decide) t118 t86 t120 t126
  have p6600 : (f 54 → f 118 → f 120 → f 126 → False) := fun t54 t118 t120 t126 => upper 118 54 120 126 (by decide) t118 t54 t120 t126
  have p6611 : (f 54 → f 102 → f 118 → f 126 → False) := fun t54 t102 t118 t126 => upper 118 54 102 126 (by decide) t118 t54 t102 t126
  have p6612 : (f 54 → f 86 → f 118 → f 126 → False) := fun t54 t86 t118 t126 => upper 118 54 86 126 (by decide) t118 t54 t86 t126
  have p6632 : (f 87 → f 119 → f 120 → f 127 → False) := fun t87 t119 t120 t127 => upper 119 87 120 127 (by decide) t119 t87 t120 t127
  have p6654 : (f 55 → f 103 → f 119 → f 127 → False) := fun t55 t103 t119 t127 => upper 119 55 103 127 (by decide) t119 t55 t103 t127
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
  have p6769 : (f 90 → f 122 → f 124 → f 126 → False) := fun t90 t122 t124 t126 => upper 122 90 124 126 (by decide) t122 t90 t124 t126
  have p6782 : (f 58 → f 90 → f 122 → f 126 → False) := fun t58 t90 t122 t126 => upper 122 58 90 126 (by decide) t122 t58 t90 t126
  have p6802 : (f 91 → f 123 → f 124 → f 127 → False) := fun t91 t123 t124 t127 => upper 123 91 124 127 (by decide) t123 t91 t124 t127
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
  have p6882 : (f 109 → f 125 → f 126 → f 127 → False) := fun t109 t125 t126 t127 => upper 125 109 126 127 (by decide) t125 t109 t126 t127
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
  have p7008 : (f 120 → f 126 → f 127 → f 128 → False) := fun t120 t126 t127 t128 => upper 128 120 126 127 (by decide) t128 t120 t126 t127
  have p7009 : (f 112 → f 126 → f 127 → f 128 → False) := fun t112 t126 t127 t128 => upper 128 112 126 127 (by decide) t128 t112 t126 t127
  have p7010 : (f 96 → f 126 → f 127 → f 128 → False) := fun t96 t126 t127 t128 => upper 128 96 126 127 (by decide) t128 t96 t126 t127
  have p7014 : (f 96 → f 124 → f 127 → f 128 → False) := fun t96 t124 t127 t128 => upper 128 96 124 127 (by decide) t128 t96 t124 t127
  have p7015 : (f 64 → f 124 → f 127 → f 128 → False) := fun t64 t124 t127 t128 => upper 128 64 124 127 (by decide) t128 t64 t124 t127
  have p7016 : (f 112 → f 120 → f 127 → f 128 → False) := fun t112 t120 t127 t128 => upper 128 112 120 127 (by decide) t128 t112 t120 t127
  have p7017 : (f 96 → f 120 → f 127 → f 128 → False) := fun t96 t120 t127 t128 => upper 128 96 120 127 (by decide) t128 t96 t120 t127
  have p7019 : (f 96 → f 112 → f 127 → f 128 → False) := fun t96 t112 t127 t128 => upper 128 96 112 127 (by decide) t128 t96 t112 t127
  have p7029 : (f 96 → f 112 → f 126 → f 128 → False) := fun t96 t112 t126 t128 => upper 128 96 112 126 (by decide) t128 t96 t112 t126
  have p7036 : (f 64 → f 112 → f 124 → f 128 → False) := fun t64 t112 t124 t128 => upper 128 64 112 124 (by decide) t128 t64 t112 t124
  have p7038 : (f 96 → f 112 → f 120 → f 128 → False) := fun t96 t112 t120 t128 => upper 128 96 112 120 (by decide) t128 t96 t112 t120
  have p14960 : (f 32 → f 48 → f 54 → f 96 → f 112 → f 118 → False) := triple 31 47 53 (by decide +kernel)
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
  have p17338 : (¬f 38 → ¬f 56 → ¬f 102 → ¬f 120 → False) := pair 37 55 (by decide +kernel)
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
  have p18197 : (c 7 4 → ¬c 8 4 → False) := fun u h => h (stay 7 4 (by decide) u)
  have p18199 : (c 7 5 → ¬c 8 5 → False) := fun u h => h (stay 7 5 (by decide) u)
  have p18200 : ((14 ∉ w) → c 7 4 → ¬c 8 5 → False) := fun m u h => h (advance 7 4 (by decide) m u)
  have p18202 : ((14 ∉ w) → c 7 5 → ¬c 8 6 → False) := fun m u h => h (advance 7 5 (by decide) m u)
  have p18211 : (¬f 17 → ¬f 81 → ¬(16 ∉ w) → False) := fun a b n => n (absent 16 (by decide) a b)
  have p18221 : ((16 ∉ w) → c 8 4 → ¬c 9 5 → False) := fun m u h => h (advance 8 4 (by decide) m u)
  have p18223 : ((16 ∉ w) → c 8 5 → ¬c 9 6 → False) := fun m u h => h (advance 8 5 (by decide) m u)
  have p18225 : ((16 ∉ w) → c 8 6 → ¬c 9 7 → False) := fun m u h => h (advance 8 6 (by decide) m u)
  have p18241 : (c 9 5 → ¬c 10 5 → False) := fun u h => h (stay 9 5 (by decide) u)
  have p18243 : (c 9 6 → ¬c 10 6 → False) := fun u h => h (stay 9 6 (by decide) u)
  have p18245 : (c 9 7 → ¬c 10 7 → False) := fun u h => h (stay 9 7 (by decide) u)
  have p18262 : (c 10 5 → ¬c 11 5 → False) := fun u h => h (stay 10 5 (by decide) u)
  have p18264 : (c 10 6 → ¬c 11 6 → False) := fun u h => h (stay 10 6 (by decide) u)
  have p18266 : (c 10 7 → ¬c 11 7 → False) := fun u h => h (stay 10 7 (by decide) u)
  have p18283 : (c 11 5 → ¬c 12 5 → False) := fun u h => h (stay 11 5 (by decide) u)
  have p18285 : (c 11 6 → ¬c 12 6 → False) := fun u h => h (stay 11 6 (by decide) u)
  have p18287 : (c 11 7 → ¬c 12 7 → False) := fun u h => h (stay 11 7 (by decide) u)
  have p18304 : (c 12 5 → ¬c 13 5 → False) := fun u h => h (stay 12 5 (by decide) u)
  have p18306 : (c 12 6 → ¬c 13 6 → False) := fun u h => h (stay 12 6 (by decide) u)
  have p18308 : (c 12 7 → ¬c 13 7 → False) := fun u h => h (stay 12 7 (by decide) u)
  have p18325 : (c 13 5 → ¬c 14 5 → False) := fun u h => h (stay 13 5 (by decide) u)
  have p18327 : (c 13 6 → ¬c 14 6 → False) := fun u h => h (stay 13 6 (by decide) u)
  have p18329 : (c 13 7 → ¬c 14 7 → False) := fun u h => h (stay 13 7 (by decide) u)
  have p18337 : (¬f 29 → ¬f 93 → ¬(28 ∉ w) → False) := fun a b n => n (absent 28 (by decide) a b)
  have p18348 : (c 14 6 → ¬c 15 6 → False) := fun u h => h (stay 14 6 (by decide) u)
  have p18349 : ((28 ∉ w) → c 14 5 → ¬c 15 6 → False) := fun m u h => h (advance 14 5 (by decide) m u)
  have p18350 : (c 14 7 → ¬c 15 7 → False) := fun u h => h (stay 14 7 (by decide) u)
  have p18351 : ((28 ∉ w) → c 14 6 → ¬c 15 7 → False) := fun m u h => h (advance 14 6 (by decide) m u)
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
  have p602719 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → f 20 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 52 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 76 → ¬f 81 → ¬f 84 → ¬f 88 → ¬f 92 → f 97 → ¬f 100 → f 112 → f 127 → ¬c 15 7 → False) := by
    intro h4 h5 h9 h12 h17 h20 h35 h36 h40 h42 h43 h44 h52 h66 h67 h69 h73 h76 h81 h84 h88 h92 h97 h100 h112 h127 h807
    have h164 : f 164 := Classical.byContradiction (fun tmp => p2111 h4 h35 h36 h40 h44 h52 h100 tmp)
    have h136 : ¬f 136 := fun tmp => p2126 tmp h164
    have h140 : ¬f 140 := fun tmp => p2128 tmp h164
    have h148 : ¬f 148 := fun tmp => p2132 tmp h164
    have h151 : ¬f 151 := fun tmp => p2134 tmp h164
    have h160 : ¬f 160 := fun tmp => p2138 tmp h164
    have h166 : ¬f 166 := fun tmp => p2275 h164 tmp
    have h184 : ¬f 184 := fun tmp => p3521 h164 tmp
    have h188 : ¬f 188 := fun tmp => p3814 h164 tmp
    have h98 : ¬f 98 := fun tmp => p5637 h97 tmp
    have h99 : ¬f 99 := fun tmp => p5647 h97 tmp
    have h101 : ¬f 101 := fun tmp => p5653 h97 tmp
    have h105 : ¬f 105 := fun tmp => p5656 h97 tmp
    have h33 : ¬f 33 := fun tmp => p5659 tmp h97
    have h114 : ¬f 114 := fun tmp => p6366 h97 tmp
    have h115 : ¬f 115 := fun tmp => p6376 h97 tmp
    have h117 : ¬f 117 := fun tmp => p6382 h97 tmp
    have h121 : ¬f 121 := fun tmp => p6385 h97 tmp
    have h261 : (4 ∉ w) := Classical.byContradiction (fun tmp => p18085 h5 h69 tmp)
    have h265 : (8 ∉ w) := Classical.byContradiction (fun tmp => p18127 h9 h73 tmp)
    have h273 : (16 ∉ w) := Classical.byContradiction (fun tmp => p18211 h17 h81 tmp)
    have h797 : ¬c 14 7 := fun tmp => p18350 tmp h807
    have h980 : ¬c 32 10 := fun tmp => p18715 tmp
    have h787 : ¬c 13 7 := fun tmp => p18329 tmp h797
    have h970 : ¬c 31 10 := fun tmp => p18713 tmp h980
    have h777 : ¬c 12 7 := fun tmp => p18308 tmp h787
    have h960 : ¬c 30 10 := fun tmp => p18692 tmp h970
    have h767 : ¬c 11 7 := fun tmp => p18287 tmp h777
    have h950 : ¬c 29 10 := fun tmp => p18671 tmp h960
    have h757 : ¬c 10 7 := fun tmp => p18266 tmp h767
    have h940 : ¬c 28 10 := fun tmp => p18650 tmp h950
    have h747 : ¬c 9 7 := fun tmp => p18245 tmp h757
    have h930 : ¬c 27 10 := fun tmp => p18629 tmp h940
    have h736 : ¬c 8 6 := fun tmp => p18225 h273 tmp h747
    have q50 : ¬f 2 → ¬f 3 → ¬f 129 → False := fun u2 u3 u129 => p50 u2 u3 h5 h9 h17 h33 u129
    have q321 : f 6 → f 22 → f 38 → False := fun u6 u22 u38 => p321 u6 u22 u38
    have q365 : f 7 → f 23 → f 39 → False := fun u7 u23 u39 => p365 u7 u23 u39
    have q449 : ¬f 6 → ¬f 7 → ¬f 16 → ¬f 24 → False := fun u6 u7 u16 u24 => p449 h4 u6 u7 u16 u24 h40 h136
    have q452 : f 16 → f 80 → False := fun u16 u80 => p452 u16 u80
    have q537 : f 10 → f 14 → False := fun u10 u14 => p537 u10 h12 u14 h42
    have q540 : f 2 → f 10 → False := fun u2 u10 => p540 u2 u10 h12 h42
    have q542 : f 10 → f 26 → False := fun u10 u26 => p542 u10 h12 u26 h42
    have q544 : f 10 → f 74 → False := fun u10 u74 => p544 u10 h12 h42 u74
    have q583 : f 11 → f 15 → False := fun u11 u15 => p583 u11 h12 u15 h43
    have q586 : f 3 → f 11 → False := fun u3 u11 => p586 u3 u11 h12 h43
    have q588 : f 11 → f 27 → False := fun u11 u27 => p588 u11 h12 u27 h43
    have q590 : f 11 → f 75 → False := fun u11 u75 => p590 u11 h12 h43 u75
    have q668 : ¬f 10 → ¬f 16 → ¬f 28 → False := fun u10 u16 u28 => p668 h4 u10 h12 u16 u28 h44 h76 h140
    have q669 : ¬f 11 → ¬f 16 → ¬f 28 → False := fun u11 u16 u28 => p669 h4 u11 h12 u16 u28 h44 h76 h140
    have q690 : f 14 → f 15 → False := fun u14 u15 => p690 u14 u15
    have q699 : f 14 → f 29 → False := fun u14 u29 => p699 u14 u29
    have q709 : f 15 → f 29 → False := fun u15 u29 => p709 u15 u29
    have q720 : f 29 → f 45 → False := fun u29 u45 => p720 u29 u45
    have q737 : f 45 → f 109 → False := fun u45 u109 => p737 u45 u109
    have q858 : f 15 → f 16 → False := fun u15 u16 => p858 h12 u15 u16
    have q868 : f 14 → f 16 → False := fun u14 u16 => p868 h12 u14 u16
    have q878 : f 16 → f 32 → False := fun u16 u32 => p878 h12 u16 u32
    have q988 : f 18 → f 22 → f 82 → False := fun u18 u22 u82 => p988 u18 h20 u22 u82
    have q1035 : f 19 → f 23 → f 27 → False := fun u19 u23 u27 => p1035 u19 h20 u23 u27
    have q1038 : f 19 → f 23 → f 83 → False := fun u19 u23 u83 => p1038 u19 h20 u23 u83
    have q1126 : ¬f 18 → ¬f 24 → ¬f 28 → False := fun u18 u24 u28 => p1126 h4 u18 h20 u24 u28 h52 h84 h148
    have q1127 : ¬f 19 → ¬f 24 → ¬f 28 → False := fun u19 u24 u28 => p1127 h4 u19 h20 u24 u28 h52 h84 h148
    have q1304 : ¬f 7 → ¬f 19 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → False := fun u7 u19 u23 u24 u31 u55 u87 => p1304 u7 u19 u23 u24 u31 u55 u87 h151
    have q1333 : f 23 → f 24 → False := fun u23 u24 => p1333 h20 u23 u24
    have q1336 : f 23 → f 24 → f 32 → False := fun u23 u24 u32 => p1336 u23 u24 u32
    have q1339 : f 23 → f 24 → f 56 → False := fun u23 u24 u56 => p1339 u23 u24 u56
    have q1346 : f 22 → f 24 → f 32 → False := fun u22 u24 u32 => p1346 u22 u24 u32
    have q1352 : f 24 → f 32 → False := fun u24 u32 => p1352 h20 u24 u32
    have q1358 : f 24 → f 32 → f 56 → False := fun u24 u32 u56 => p1358 u24 u32 u56
    have q1574 : f 27 → f 28 → f 32 → False := fun u27 u28 u32 => p1574 h12 u27 u28 u32
    have q1577 : f 27 → f 28 → False := fun u27 u28 => p1577 h12 h20 u27 u28
    have q1578 : f 27 → f 28 → f 60 → False := fun u27 u28 u60 => p1578 h20 u27 u28 u60
    have q1580 : f 27 → f 28 → f 60 → False := fun u27 u28 u60 => p1580 h12 u27 u28 u60
    have q1584 : f 26 → f 28 → f 32 → False := fun u26 u28 u32 => p1584 h12 u26 u28 u32
    have q1585 : f 26 → f 28 → f 32 → f 60 → False := fun u26 u28 u32 u60 => p1585 u26 u28 u32 u60
    have q1590 : f 26 → f 28 → f 60 → False := fun u26 u28 u60 => p1590 h12 u26 u28 u60
    have q1593 : f 28 → f 32 → False := fun u28 u32 => p1593 h12 h20 u28 u32
    have q1594 : f 28 → f 32 → f 60 → False := fun u28 u32 u60 => p1594 h20 u28 u32 u60
    have q1596 : f 28 → f 32 → f 60 → False := fun u28 u32 u60 => p1596 h12 u28 u32 u60
    have q1599 : f 28 → f 60 → False := fun u28 u60 => p1599 h12 h20 u28 u60
    have q1610 : f 28 → f 32 → f 60 → f 64 → False := fun u28 u32 u60 u64 => p1610 u28 u32 u60 u64
    have q1628 : f 29 → f 30 → f 31 → False := fun u29 u30 u31 => p1628 u29 u30 u31
    have q1724 : ¬f 14 → ¬f 22 → ¬f 26 → ¬f 29 → f 30 → ¬f 62 → ¬f 94 → ¬f 158 → False := fun u14 u22 u26 u29 u30 u62 u94 u158 => p1724 u14 u22 u26 u29 u30 u62 u94 u158
    have q1782 : ¬f 15 → ¬f 23 → ¬f 27 → ¬f 29 → f 31 → ¬f 63 → ¬f 95 → ¬f 159 → False := fun u15 u23 u27 u29 u31 u63 u95 u159 => p1782 u15 u23 u27 u29 u31 u63 u95 u159
    have q1792 : f 129 → f 159 → False := fun u129 u159 => p1792 u129 u159
    have q1821 : f 31 → f 32 → f 64 → f 96 → False := fun u31 u32 u64 u96 => p1821 u31 u32 u64 u96
    have q1841 : f 16 → f 32 → f 64 → f 96 → False := fun u16 u32 u64 u96 => p1841 u16 u32 u64 u96
    have q1842 : ¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → ¬f 64 → ¬f 96 → False := fun u16 u24 u28 u30 u32 u64 u96 => p1842 u16 u24 u28 u30 u32 u64 u96 h160
    have q1843 : ¬f 16 → ¬f 24 → ¬f 28 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → False := fun u16 u24 u28 u31 u32 u64 u96 => p1843 u16 u24 u28 u31 u32 u64 u96 h160
    have q1953 : f 34 → f 38 → False := fun u34 u38 => p1953 u34 h36 u38 h42
    have q2245 : ¬f 6 → ¬f 34 → f 38 → ¬f 46 → ¬f 54 → ¬f 102 → False := fun u6 u34 u38 u46 u54 u102 => p2245 u6 u34 u38 h40 u46 u54 u102 h166
    have q2248 : ¬f 6 → ¬f 34 → ¬f 37 → f 38 → ¬f 54 → ¬f 102 → False := fun u6 u34 u37 u38 u54 u102 => p2248 u6 u34 u37 u38 h40 u54 u102 h166
    have q2298 : f 7 → f 37 → f 39 → f 55 → False := fun u7 u37 u39 u55 => p2298 u7 u37 u39 u55
    have q2957 : f 50 → f 51 → False := fun u50 u51 => p2957 u50 u51
    have q2961 : f 50 → f 53 → False := fun u50 u53 => p2961 u50 u53
    have q2964 : f 50 → f 57 → False := fun u50 u57 => p2964 u50 u57
    have q2971 : f 51 → f 53 → False := fun u51 u53 => p2971 u51 u53
    have q2974 : f 51 → f 57 → False := fun u51 u57 => p2974 u51 u57
    have q2980 : f 53 → f 57 → False := fun u53 u57 => p2980 u53 u57
    have q2994 : ¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → ¬f 177 → False := fun u50 u51 u53 u57 u177 => p2994 h17 h33 u50 u51 u53 u57 u177
    have q3019 : f 158 → f 177 → False := fun u158 u177 => p3019 u158 u177
    have q3244 : f 53 → f 54 → f 55 → False := fun u53 u54 u55 => p3244 u53 u54 u55
    have q3334 : f 38 → f 50 → f 54 → f 56 → False := fun u38 u50 u54 u56 => p3334 u38 u50 u54 u56
    have q3337 : f 38 → f 54 → f 56 → f 62 → False := fun u38 u54 u56 u62 => p3337 u38 u54 u56 u62
    have q3338 : f 22 → f 54 → f 56 → f 62 → False := fun u22 u54 u56 u62 => p3338 u22 u54 u56 u62
    have q3339 : f 54 → f 56 → f 62 → f 118 → False := fun u54 u56 u62 u118 => p3339 u54 u56 u62 u118
    have q3340 : f 22 → f 38 → f 54 → f 56 → False := fun u22 u38 u54 u56 => p3340 u22 u38 u54 u56
    have q3341 : f 38 → f 54 → f 56 → f 118 → False := fun u38 u54 u56 u118 => p3341 u38 u54 u56 u118
    have q3342 : f 22 → f 54 → f 56 → f 118 → False := fun u22 u54 u56 u118 => p3342 u22 u54 u56 u118
    have q3352 : f 22 → f 38 → f 54 → f 118 → False := fun u22 u38 u54 u118 => p3352 u22 u38 u54 u118
    have q3395 : f 39 → f 51 → f 55 → f 56 → False := fun u39 u51 u55 u56 => p3395 u39 u51 u55 u56
    have q3398 : f 39 → f 55 → f 56 → f 63 → False := fun u39 u55 u56 u63 => p3398 u39 u55 u56 u63
    have q3399 : f 23 → f 55 → f 56 → f 63 → False := fun u23 u55 u56 u63 => p3399 u23 u55 u56 u63
    have q3400 : f 55 → f 56 → f 63 → f 119 → False := fun u55 u56 u63 u119 => p3400 u55 u56 u63 u119
    have q3401 : f 23 → f 39 → f 55 → f 56 → False := fun u23 u39 u55 u56 => p3401 u23 u39 u55 u56
    have q3496 : ¬f 24 → ¬f 54 → f 56 → ¬f 64 → ¬f 120 → False := fun u24 u54 u56 u64 u120 => p3496 u24 h40 h52 u54 u56 u64 u120 h184
    have q3497 : ¬f 24 → ¬f 55 → f 56 → ¬f 64 → ¬f 120 → False := fun u24 u55 u56 u64 u120 => p3497 u24 h40 h52 u55 u56 u64 u120 h184
    have q3499 : ¬f 24 → ¬f 54 → ¬f 55 → f 56 → ¬f 120 → False := fun u24 u54 u55 u56 u120 => p3499 u24 h40 h52 u54 u55 u56 u120 h184
    have q3609 : f 57 → f 58 → f 60 → False := fun u57 u58 u60 => p3609 h42 u57 u58 u60
    have q3623 : f 58 → f 60 → f 62 → False := fun u58 u60 u62 => p3623 h42 u58 u60 u62
    have q3629 : f 26 → f 58 → f 60 → False := fun u26 u58 u60 => p3629 u26 h42 u58 u60
    have q3692 : f 27 → f 59 → f 60 → False := fun u27 u59 u60 => p3692 u27 h43 u59 u60
    have q3789 : ¬f 28 → ¬f 58 → f 60 → ¬f 64 → ¬f 124 → False := fun u28 u58 u60 u64 u124 => p3789 u28 h44 h52 u58 u60 u64 u124 h188
    have q3790 : ¬f 28 → ¬f 59 → f 60 → ¬f 64 → ¬f 124 → False := fun u28 u59 u60 u64 u124 => p3790 u28 h44 h52 u59 u60 u64 u124 h188
    have q4063 : f 56 → f 60 → f 62 → f 64 → False := fun u56 u60 u62 u64 => p4063 u56 u60 u62 u64
    have q4065 : f 32 → f 60 → f 62 → f 64 → False := fun u32 u60 u62 u64 => p4065 u32 u60 u62 u64
    have q4068 : f 32 → f 56 → f 62 → f 64 → False := fun u32 u56 u62 u64 => p4068 u32 u56 u62 u64
    have q4074 : f 32 → f 56 → f 60 → f 64 → False := fun u32 u56 u60 u64 => p4074 u32 u56 u60 u64
    have q4076 : f 32 → f 48 → f 60 → f 64 → False := fun u32 u48 u60 u64 => p4076 u32 u48 u60 u64
    have q4079 : f 32 → f 48 → f 56 → f 64 → False := fun u32 u48 u56 u64 => p4079 u32 u48 u56 u64
    have q4404 : f 70 → f 86 → f 102 → False := fun u70 u86 u102 => p4404 u70 u86 u102
    have q4442 : f 71 → f 87 → f 103 → False := fun u71 u87 u103 => p4442 u71 u87 u103
    have q4492 : f 71 → f 104 → False := fun u71 u104 => p4492 u71 u104
    have q4502 : f 70 → f 104 → False := fun u70 u104 => p4502 u70 u104
    have q4614 : ¬f 10 → f 74 → ¬f 78 → ¬f 106 → False := fun u10 u74 u78 u106 => p4614 u10 h66 h73 u74 h76 u78 u106
    have q4720 : f 78 → f 79 → False := fun u78 u79 => p4720 u78 u79
    have q4729 : f 78 → f 93 → False := fun u78 u93 => p4729 u78 u93
    have q4730 : f 78 → f 109 → False := fun u78 u109 => p4730 u78 u109
    have q4739 : f 79 → f 93 → False := fun u79 u93 => p4739 u79 u93
    have q4740 : f 79 → f 109 → False := fun u79 u109 => p4740 u79 u109
    have q4750 : f 93 → f 109 → False := fun u93 u109 => p4750 u93 u109
    have q4757 : ¬f 78 → ¬f 79 → ¬f 93 → ¬f 109 → False := fun u78 u79 u93 u109 => p4757 h69 h73 u78 u79 u93 u109
    have q4864 : f 79 → f 80 → False := fun u79 u80 => p4864 u79 u80 h112
    have q4874 : f 78 → f 80 → False := fun u78 u80 => p4874 u78 u80 h112
    have q4885 : f 80 → f 96 → False := fun u80 u96 => p4885 u80 u96 h112
    have q4976 : f 18 → f 82 → f 86 → f 90 → False := fun u18 u82 u86 u90 => p4976 u18 u82 u86 u90
    have q4987 : ¬f 18 → f 82 → ¬f 86 → False := fun u18 u82 u86 => p4987 u18 h66 h81 u82 h84 u86 h114
    have q5024 : f 19 → f 83 → f 87 → f 91 → False := fun u19 u83 u87 u91 => p5024 u19 u83 u87 u91
    have q5035 : ¬f 19 → f 83 → ¬f 87 → False := fun u19 u83 u87 => p5035 u19 h67 h81 u83 h84 u87 h115
    have q5354 : ¬f 26 → ¬f 74 → ¬f 82 → f 90 → ¬f 94 → ¬f 122 → False := fun u26 u74 u82 u90 u94 u122 => p5354 u26 u74 u82 u90 h92 u94 u122
    have q5400 : ¬f 27 → ¬f 75 → ¬f 83 → f 91 → ¬f 95 → ¬f 123 → False := fun u27 u75 u83 u91 u95 u123 => p5400 u27 u75 u83 u91 h92 u95 u123
    have q5500 : f 93 → f 94 → f 96 → f 126 → False := fun u93 u94 u96 u126 => p5500 u93 u94 u96 u126
    have q5514 : f 90 → f 94 → f 96 → f 126 → False := fun u90 u94 u96 u126 => p5514 u90 u94 u96 u126
    have q5517 : f 86 → f 94 → f 96 → f 126 → False := fun u86 u94 u96 u126 => p5517 u86 u94 u96 u126
    have q5519 : f 78 → f 94 → f 96 → f 126 → False := fun u78 u94 u96 u126 => p5519 u78 u94 u96 u126
    have q5523 : f 86 → f 90 → f 94 → f 126 → False := fun u86 u90 u94 u126 => p5523 u86 u90 u94 u126
    have q5527 : f 30 → f 90 → f 94 → f 126 → False := fun u30 u90 u94 u126 => p5527 u30 u90 u94 u126
    have q5543 : f 93 → f 95 → f 96 → False := fun u93 u95 u96 => p5543 u93 u95 u96 h127
    have q5547 : f 91 → f 95 → f 96 → False := fun u91 u95 u96 => p5547 u91 u95 u96 h127
    have q5550 : f 87 → f 95 → f 96 → False := fun u87 u95 u96 => p5550 u87 u95 u96 h127
    have q5552 : f 79 → f 95 → f 96 → False := fun u79 u95 u96 => p5552 u79 u95 u96 h127
    have q5570 : f 31 → f 91 → f 95 → False := fun u31 u91 u95 => p5570 u31 u91 u95 h127
    have q5573 : f 31 → f 87 → f 95 → False := fun u31 u87 u95 => p5573 u31 u87 u95 h127
    have q5587 : f 32 → f 94 → f 95 → f 96 → False := fun u32 u94 u95 u96 => p5587 u32 u94 u95 u96
    have q5618 : ¬f 32 → ¬f 80 → ¬f 94 → f 96 → ¬f 128 → False := fun u32 u80 u94 u96 u128 => p5618 u32 u80 h88 h92 u94 u96 u128
    have q5619 : ¬f 32 → ¬f 80 → ¬f 95 → f 96 → ¬f 128 → False := fun u32 u80 u95 u96 u128 => p5619 u32 u80 h88 h92 u95 u96 u128
    have q5624 : ¬f 80 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False := fun u80 u94 u95 u96 u128 => p5624 u80 h88 h92 u94 u95 u96 u128
    have q5902 : ¬f 38 → ¬f 70 → f 102 → ¬f 110 → ¬f 118 → False := fun u38 u70 u102 u110 u118 => p5902 u38 u70 h98 h101 u102 u110 u118
    have q5904 : ¬f 38 → ¬f 70 → f 102 → ¬f 104 → ¬f 118 → False := fun u38 u70 u102 u104 u118 => p5904 u38 u70 h98 h101 u102 u104 u118
    have q5905 : ¬f 38 → ¬f 70 → f 102 → ¬f 104 → ¬f 110 → False := fun u38 u70 u102 u104 u110 => p5905 u38 u70 h98 h101 u102 u104 u110
    have q5906 : ¬f 38 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False := fun u38 u102 u104 u110 u118 => p5906 u38 h98 h101 u102 u104 u110 u118
    have q5946 : ¬f 39 → ¬f 71 → f 103 → ¬f 111 → ¬f 119 → False := fun u39 u71 u103 u111 u119 => p5946 u39 u71 h99 h101 u103 u111 u119
    have q5949 : ¬f 39 → ¬f 71 → f 103 → ¬f 104 → ¬f 119 → False := fun u39 u71 u103 u104 u119 => p5949 u39 u71 h99 h101 u103 u104 u119
    have q5951 : ¬f 39 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False := fun u39 u103 u104 u111 u119 => p5951 u39 h99 h101 u103 u104 u111 u119
    have q5966 : f 103 → f 104 → False := fun u103 u104 => p5966 u103 u104 h112
    have q5976 : f 102 → f 104 → False := fun u102 u104 => p5976 u102 u104 h112
    have q5987 : f 104 → f 120 → False := fun u104 u120 => p5987 u104 h112 u120
    have q6220 : ¬f 45 → f 109 → ¬f 110 → ¬f 111 → ¬f 125 → False := fun u45 u109 u110 u111 u125 => p6220 u45 h101 h105 u109 u110 u111 u125
    have q6227 : f 109 → f 110 → f 126 → False := fun u109 u110 u126 => p6227 u109 u110 h112 u126
    have q6241 : f 106 → f 110 → f 126 → False := fun u106 u110 u126 => p6241 u106 u110 h112 u126
    have q6244 : f 102 → f 110 → f 126 → False := fun u102 u110 u126 => p6244 u102 u110 h112 u126
    have q6247 : f 78 → f 110 → f 126 → False := fun u78 u110 u126 => p6247 u78 u110 h112 u126
    have q6248 : f 46 → f 110 → f 126 → False := fun u46 u110 u126 => p6248 u46 u110 h112 u126
    have q6270 : f 109 → f 111 → False := fun u109 u111 => p6270 u109 u111 h112 h127
    have q6277 : f 103 → f 111 → False := fun u103 u111 => p6277 u103 u111 h112 h127
    have q6280 : f 79 → f 111 → False := fun u79 u111 => p6280 u79 u111 h112 h127
    have q6348 : ¬f 48 → ¬f 80 → ¬f 104 → ¬f 110 → ¬f 111 → ¬f 128 → False := fun u48 u80 u104 u110 u111 u128 => p6348 u48 u80 u104 u110 u111 h112 u128
    have q6529 : f 116 → ¬f 120 → False := fun u116 u120 => p6529 h52 h84 h100 h114 h115 u116 u120
    have q6599 : f 86 → f 118 → f 120 → f 126 → False := fun u86 u118 u120 u126 => p6599 u86 u118 u120 u126
    have q6600 : f 54 → f 118 → f 120 → f 126 → False := fun u54 u118 u120 u126 => p6600 u54 u118 u120 u126
    have q6611 : f 54 → f 102 → f 118 → f 126 → False := fun u54 u102 u118 u126 => p6611 u54 u102 u118 u126
    have q6612 : f 54 → f 86 → f 118 → f 126 → False := fun u54 u86 u118 u126 => p6612 u54 u86 u118 u126
    have q6632 : f 87 → f 119 → f 120 → False := fun u87 u119 u120 => p6632 u87 u119 u120 h127
    have q6654 : f 55 → f 103 → f 119 → False := fun u55 u103 u119 => p6654 u55 u103 u119 h127
    have q6702 : ¬f 56 → ¬f 104 → ¬f 118 → ¬f 119 → f 120 → ¬f 128 → False := fun u56 u104 u118 u119 u120 u128 => p6702 u56 h88 u104 u118 u119 u120 u128
    have q6769 : f 90 → f 122 → f 124 → f 126 → False := fun u90 u122 u124 u126 => p6769 u90 u122 u124 u126
    have q6782 : f 58 → f 90 → f 122 → f 126 → False := fun u58 u90 u122 u126 => p6782 u58 u90 u122 u126
    have q6802 : f 91 → f 123 → f 124 → False := fun u91 u123 u124 => p6802 u91 u123 u124 h127
    have q6877 : ¬f 60 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False := fun u60 u116 u122 u123 u124 u128 => p6877 u60 h92 u116 u122 u123 u124 u128
    have q6882 : f 109 → f 125 → f 126 → False := fun u109 u125 u126 => p6882 u109 u125 u126 h127
    have q6958 : ¬f 62 → ¬f 94 → ¬f 110 → ¬f 118 → ¬f 122 → f 126 → ¬f 128 → False := fun u62 u94 u110 u118 u122 u126 u128 => p6958 u62 u94 u110 u118 u122 u126 u128
    have q7008 : f 120 → f 126 → f 128 → False := fun u120 u126 u128 => p7008 u120 u126 h127 u128
    have q7009 : f 126 → f 128 → False := fun u126 u128 => p7009 h112 u126 h127 u128
    have q7010 : f 96 → f 126 → f 128 → False := fun u96 u126 u128 => p7010 u96 u126 h127 u128
    have q7014 : f 96 → f 124 → f 128 → False := fun u96 u124 u128 => p7014 u96 u124 h127 u128
    have q7015 : f 64 → f 124 → f 128 → False := fun u64 u124 u128 => p7015 u64 u124 h127 u128
    have q7016 : f 120 → f 128 → False := fun u120 u128 => p7016 h112 u120 h127 u128
    have q7017 : f 96 → f 120 → f 128 → False := fun u96 u120 u128 => p7017 u96 u120 h127 u128
    have q7019 : f 96 → f 128 → False := fun u96 u128 => p7019 u96 h112 h127 u128
    have q7029 : f 96 → f 126 → f 128 → False := fun u96 u126 u128 => p7029 u96 h112 u126 u128
    have q7036 : f 64 → f 124 → f 128 → False := fun u64 u124 u128 => p7036 u64 h112 u124 u128
    have q7038 : f 96 → f 120 → f 128 → False := fun u96 u120 u128 => p7038 u96 h112 u120 u128
    have q14960 : f 32 → f 48 → f 54 → f 96 → f 118 → False := fun u32 u48 u54 u96 u118 => p14960 u32 u48 u54 u96 h112 u118
    have q17240 : ¬f 22 → ¬f 86 → False := fun u22 u86 => p17240 u22 u86 h97
    have q17242 : ¬f 22 → ¬f 38 → ¬f 86 → ¬f 102 → False := fun u22 u38 u86 u102 => p17242 u22 u38 u86 u102
    have q17247 : ¬f 22 → ¬f 56 → ¬f 86 → ¬f 120 → False := fun u22 u56 u86 u120 => p17247 u22 u56 u86 u120
    have q17255 : ¬f 23 → ¬f 87 → False := fun u23 u87 => p17255 u23 u87 h97
    have q17269 : ¬f 26 → ¬f 90 → False := fun u26 u90 => p17269 u26 u90 h97
    have q17282 : ¬f 27 → ¬f 91 → False := fun u27 u91 => p17282 u27 u91 h97
    have q17294 : ¬f 32 → ¬f 96 → False := fun u32 u96 => p17294 u32 u96 h97
    have q17308 : ¬f 38 → ¬f 102 → False := fun u38 u102 => p17308 u38 h97 u102
    have q17310 : ¬f 39 → ¬f 103 → False := fun u39 u103 => p17310 u39 h97 u103
    have q17318 : ¬f 56 → ¬f 120 → False := fun u56 u120 => p17318 u56 h97 u120
    have q17320 : ¬f 60 → ¬f 124 → False := fun u60 u124 => p17320 u60 h97 u124
    have q17322 : ¬f 62 → ¬f 126 → False := fun u62 u126 => p17322 u62 h97 u126
    have q17338 : ¬f 38 → ¬f 56 → ¬f 102 → ¬f 120 → False := fun u38 u56 u102 u120 => p17338 u38 u56 u102 u120
    have q18043 : ¬f 2 → ¬(1 ∉ w) → False := fun u2 u258 => p18043 u2 h66 u258
    have q18045 : (1 ∉ w) → ¬c 1 1 → False := fun u258 u661 => p18045 u258 u661
    have q18064 : ¬f 3 → ¬(2 ∉ w) → False := fun u3 u259 => p18064 u3 h67 u259
    have q18068 : (2 ∉ w) → c 1 1 → ¬c 2 2 → False := fun u259 u661 u672 => p18068 u259 u661 u672
    have q18091 : c 2 2 → ¬c 3 3 → False := fun u672 u683 => p18091 h261 u672 u683
    have q18111 : c 3 3 → ¬c 4 3 → False := fun u683 u693 => p18111 u683 u693
    have q18135 : c 4 3 → ¬c 5 4 → False := fun u693 u704 => p18135 h265 u693 u704
    have q18155 : c 5 4 → ¬c 6 4 → False := fun u704 u714 => p18155 u704 u714
    have q18169 : ¬f 14 → ¬f 78 → ¬(13 ∉ w) → False := fun u14 u78 u270 => p18169 u14 u78 u270
    have q18176 : c 6 4 → ¬c 7 4 → False := fun u714 u724 => p18176 u714 u724
    have q18179 : (13 ∉ w) → c 6 4 → ¬c 7 5 → False := fun u270 u714 u725 => p18179 u270 u714 u725
    have q18190 : ¬f 15 → ¬f 79 → ¬(14 ∉ w) → False := fun u15 u79 u271 => p18190 u15 u79 u271
    have q18197 : c 7 4 → ¬c 8 4 → False := fun u724 u734 => p18197 u724 u734
    have q18199 : c 7 5 → ¬c 8 5 → False := fun u725 u735 => p18199 u725 u735
    have q18200 : (14 ∉ w) → c 7 4 → ¬c 8 5 → False := fun u271 u724 u735 => p18200 u271 u724 u735
    have q18202 : (14 ∉ w) → c 7 5 → False := fun u271 u725 => p18202 u271 u725 h736
    have q18221 : c 8 4 → ¬c 9 5 → False := fun u734 u745 => p18221 h273 u734 u745
    have q18223 : c 8 5 → ¬c 9 6 → False := fun u735 u746 => p18223 h273 u735 u746
    have q18241 : c 9 5 → ¬c 10 5 → False := fun u745 u755 => p18241 u745 u755
    have q18243 : c 9 6 → ¬c 10 6 → False := fun u746 u756 => p18243 u746 u756
    have q18262 : c 10 5 → ¬c 11 5 → False := fun u755 u765 => p18262 u755 u765
    have q18264 : c 10 6 → ¬c 11 6 → False := fun u756 u766 => p18264 u756 u766
    have q18283 : c 11 5 → ¬c 12 5 → False := fun u765 u775 => p18283 u765 u775
    have q18285 : c 11 6 → ¬c 12 6 → False := fun u766 u776 => p18285 u766 u776
    have q18304 : c 12 5 → ¬c 13 5 → False := fun u775 u785 => p18304 u775 u785
    have q18306 : c 12 6 → ¬c 13 6 → False := fun u776 u786 => p18306 u776 u786
    have q18325 : c 13 5 → ¬c 14 5 → False := fun u785 u795 => p18325 u785 u795
    have q18327 : c 13 6 → ¬c 14 6 → False := fun u786 u796 => p18327 u786 u796
    have q18337 : ¬f 29 → ¬f 93 → ¬(28 ∉ w) → False := fun u29 u93 u285 => p18337 u29 u93 u285
    have q18348 : c 14 6 → ¬c 15 6 → False := fun u796 u806 => p18348 u796 u806
    have q18349 : (28 ∉ w) → c 14 5 → ¬c 15 6 → False := fun u285 u795 u806 => p18349 u285 u795 u806
    have q18351 : (28 ∉ w) → c 14 6 → False := fun u285 u796 => p18351 u285 u796 h807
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
    have q54551 : ¬f 38 → f 86 → f 102 → ¬f 104 → ¬f 118 → False := fun u38 u86 u102 u104 u118 => q5904 u38 (fun tmp => q4404 tmp u86 u102) u102 u104 u118
    have q55316 : ¬f 24 → f 39 → f 56 → f 63 → ¬f 64 → ¬f 120 → False := fun u24 u39 u56 u63 u64 u120 => q3497 u24 (fun tmp => q3398 u39 tmp u56 u63) u56 u64 u120
    have q57419 : f 23 → ¬f 24 → f 27 → ¬f 28 → False := fun u23 u24 u27 u28 => q1127 (fun tmp => q1035 tmp u23 u27) u24 u28
    have q67351 : ¬f 32 → ¬f 80 → f 91 → f 96 → ¬f 128 → False := fun u32 u80 u91 u96 u128 => q5619 u32 u80 (fun tmp => q5547 u91 tmp u96) u96 u128
    have q68501 : ¬f 32 → ¬f 80 → ¬f 94 → f 96 → f 126 → False := fun u32 u80 u94 u96 u126 => q5618 u32 u80 u94 u96 (fun tmp => q7029 u96 u126 tmp)
    have q68502 : ¬f 32 → ¬f 94 → f 96 → f 126 → False := fun u32 u94 u96 u126 => q68501 u32 (fun tmp => q4885 tmp u96) u94 u96 u126
    have q75819 : ¬f 32 → f 90 → f 96 → f 126 → False := fun u32 u90 u96 u126 => q68502 u32 (fun tmp => q5514 u90 tmp u96 u126) u96 u126
    have q78139 : ¬f 7 → ¬f 19 → f 23 → ¬f 24 → ¬f 31 → f 39 → f 56 → ¬f 87 → False := fun u7 u19 u23 u24 u31 u39 u56 u87 => q1304 u7 u19 u23 u24 u31 (fun tmp => q3401 u23 u39 tmp u56) u87
    have q80318 : ¬f 48 → ¬f 80 → ¬f 104 → f 109 → ¬f 110 → ¬f 128 → False := fun u48 u80 u104 u109 u110 u128 => q6348 u48 u80 u104 u110 (fun tmp => q6270 u109 tmp) u128
    have q80319 : ¬f 48 → ¬f 80 → ¬f 104 → f 109 → f 126 → ¬f 128 → False := fun u48 u80 u104 u109 u126 u128 => q80318 u48 u80 u104 u109 (fun tmp => q6227 u109 tmp u126) u128
    have q80320 : ¬f 78 → ¬f 93 → f 95 → f 96 → ¬f 109 → False := fun u78 u93 u95 u96 u109 => q4757 u78 (fun tmp => q5552 tmp u95 u96) u93 u109
    have q80321 : ¬f 78 → f 95 → f 96 → ¬f 109 → False := fun u78 u95 u96 u109 => q80320 u78 (fun tmp => q5543 tmp u95 u96) u95 u96 u109
    have q84903 : ¬f 78 → ¬f 79 → ¬f 93 → f 111 → False := fun u78 u79 u93 u111 => q4757 u78 u79 u93 (fun tmp => q6270 tmp u111)
    have q94843 : f 22 → f 54 → ¬f 56 → ¬f 102 → f 118 → ¬f 120 → False := fun u22 u54 u56 u102 u118 u120 => q17338 (fun tmp => q3352 u22 tmp u54 u118) u56 u102 u120
    have q94844 : f 54 → ¬f 56 → ¬f 86 → ¬f 102 → f 118 → ¬f 120 → False := fun u54 u56 u86 u102 u118 u120 => q17247 (fun tmp => q94843 tmp u54 u56 u102 u118 u120) u56 u86 u120
    have q94845 : ¬f 22 → f 54 → f 56 → ¬f 86 → ¬f 102 → f 118 → False := fun u22 u54 u56 u86 u102 u118 => q17242 u22 (fun tmp => q3341 tmp u54 u56 u118) u86 u102
    have q94846 : f 54 → f 56 → ¬f 86 → ¬f 102 → f 118 → False := fun u54 u56 u86 u102 u118 => q94845 (fun tmp => q3342 tmp u54 u56 u118) u54 u56 u86 u102 u118
    have q94847 : f 54 → ¬f 86 → ¬f 102 → f 118 → ¬f 120 → False := fun u54 u86 u102 u118 u120 => q94844 u54 (fun tmp => q94846 u54 tmp u86 u102 u118) u86 u102 u118 u120
    have q94880 : f 54 → ¬f 102 → f 118 → ¬f 120 → f 126 → False := fun u54 u102 u118 u120 u126 => q94847 u54 (fun tmp => q6612 u54 tmp u118 u126) u102 u118 u120
    have q94881 : f 54 → f 118 → ¬f 120 → f 126 → False := fun u54 u118 u120 u126 => q94880 u54 (fun tmp => q6611 u54 tmp u118 u126) u118 u120 u126
    have q94936 : f 74 → ¬f 78 → ¬f 106 → False := fun u74 u78 u106 => q4614 (fun tmp => q544 tmp u74) u74 u78 u106
    have q97579 : f 109 → ¬f 110 → ¬f 111 → ¬f 125 → False := fun u109 u110 u111 u125 => q6220 (fun tmp => q737 tmp u109) u109 u110 u111 u125
    have q100898 : ¬f 28 → f 60 → ¬f 64 → f 90 → f 122 → ¬f 124 → f 126 → False := fun u28 u60 u64 u90 u122 u124 u126 => q3789 u28 (fun tmp => q6782 tmp u90 u122 u126) u60 u64 u124
    have q100899 : ¬f 28 → f 60 → ¬f 64 → f 90 → f 122 → f 126 → False := fun u28 u60 u64 u90 u122 u126 => q100898 u28 u60 u64 u90 u122 (fun tmp => q6769 u90 u122 tmp u126) u126
    have q100949 : ¬f 32 → ¬f 80 → ¬f 95 → f 96 → f 120 → False := fun u32 u80 u95 u96 u120 => q5619 u32 u80 u95 u96 (fun tmp => q7017 u96 u120 tmp)
    have q104199 : ¬f 19 → f 23 → ¬f 24 → ¬f 31 → f 39 → f 56 → ¬f 87 → False := fun u19 u23 u24 u31 u39 u56 u87 => q78139 (fun tmp => q365 tmp u23 u39) u19 u23 u24 u31 u39 u56 u87
    have q108270 : ¬f 28 → f 60 → f 62 → ¬f 64 → ¬f 124 → False := fun u28 u60 u62 u64 u124 => q3789 u28 (fun tmp => q3623 tmp u60 u62) u60 u64 u124
    have q112234 : ¬f 16 → f 26 → ¬f 28 → False := fun u16 u26 u28 => q668 (fun tmp => q542 tmp u26) u16 u28
    have q112342 : ¬f 27 → f 95 → f 96 → False := fun u27 u95 u96 => q17282 u27 (fun tmp => q5547 tmp u95 u96)
    have q112344 : f 59 → f 60 → f 95 → f 96 → False := fun u59 u60 u95 u96 => q112342 (fun tmp => q3692 tmp u59 u60) u95 u96
    have q112362 : ¬f 80 → f 86 → ¬f 95 → f 96 → f 126 → ¬f 128 → False := fun u80 u86 u95 u96 u126 u128 => q5624 u80 (fun tmp => q5517 u86 tmp u96 u126) u95 u96 u128
    have q112363 : ¬f 80 → f 86 → ¬f 95 → f 96 → f 126 → False := fun u80 u86 u95 u96 u126 => q112362 u80 u86 u95 u96 u126 (fun tmp => q7029 u96 u126 tmp)
    have q112376 : ¬f 56 → f 86 → ¬f 104 → ¬f 119 → f 120 → f 126 → ¬f 128 → False := fun u56 u86 u104 u119 u120 u126 u128 => q6702 u56 u104 (fun tmp => q6599 u86 tmp u120 u126) u119 u120 u128
    have q112377 : ¬f 56 → f 86 → ¬f 104 → ¬f 119 → f 120 → f 126 → False := fun u56 u86 u104 u119 u120 u126 => q112376 u56 u86 u104 u119 u120 u126 (fun tmp => q7008 u120 u126 tmp)
    have q112561 : ¬f 24 → f 53 → f 54 → f 56 → ¬f 64 → ¬f 120 → False := fun u24 u53 u54 u56 u64 u120 => q3497 u24 (fun tmp => q3244 u53 u54 tmp) u56 u64 u120
    have q112562 : ¬f 24 → f 53 → f 56 → ¬f 64 → ¬f 120 → False := fun u24 u53 u56 u64 u120 => q3496 u24 (fun tmp => q112561 u24 u53 tmp u56 u64 u120) u56 u64 u120
    have q112578 : f 26 → ¬f 28 → f 60 → ¬f 64 → ¬f 124 → False := fun u26 u28 u60 u64 u124 => q3789 u28 (fun tmp => q3629 u26 tmp u60) u60 u64 u124
    have q112636 : ¬f 48 → f 79 → ¬f 80 → ¬f 104 → ¬f 110 → ¬f 128 → False := fun u48 u79 u80 u104 u110 u128 => q6348 u48 u80 u104 u110 (fun tmp => q6280 u79 tmp) u128
    have q112637 : ¬f 48 → f 79 → ¬f 104 → ¬f 110 → ¬f 128 → False := fun u48 u79 u104 u110 u128 => q112636 u48 u79 (fun tmp => q4864 u79 tmp) u104 u110 u128
    have q112732 : f 27 → ¬f 28 → f 60 → ¬f 64 → ¬f 124 → False := fun u27 u28 u60 u64 u124 => q3790 u28 (fun tmp => q3692 u27 tmp u60) u60 u64 u124
    have q112808 : (56 ∉ w) → c 27 9 → False := fun u313 u929 => q18627 u929 (fun tmp => q18651 u313 tmp)
    have q112809 : (52 ∉ w) → (56 ∉ w) → c 26 8 → False := fun u309 u313 u918 => q18607 u309 u918 (fun tmp => q112808 u313 tmp)
    have q112810 : (50 ∉ w) → (52 ∉ w) → (56 ∉ w) → c 25 7 → False := fun u307 u309 u313 u907 => q18584 u307 u907 (fun tmp => q112809 u309 u313 tmp)
    have q112811 : ¬f 57 → (50 ∉ w) → (52 ∉ w) → c 25 7 → False := fun u57 u307 u309 u907 => q18631 u57 (fun tmp => q112810 u307 u309 tmp u907)
    have q112812 : ¬f 53 → ¬f 57 → (50 ∉ w) → c 25 7 → False := fun u53 u57 u307 u907 => q18589 u53 (fun tmp => q112811 u57 u307 tmp u907)
    have q112813 : ¬f 51 → ¬f 53 → ¬f 57 → c 25 7 → False := fun u51 u53 u57 u907 => q18568 u51 (fun tmp => q112812 u53 u57 tmp u907)
    have q112814 : f 50 → ¬f 51 → ¬f 53 → c 25 7 → False := fun u50 u51 u53 u907 => q112813 u51 u53 (fun tmp => q2964 u50 tmp) u907
    have q112815 : f 50 → ¬f 51 → c 25 7 → False := fun u50 u51 u907 => q112814 u50 u51 (fun tmp => q2961 u50 tmp) u907
    have q112816 : f 50 → c 25 7 → False := fun u50 u907 => q112815 u50 (fun tmp => q2957 u50 tmp) u907
    have q113872 : ¬f 10 → ¬f 28 → f 80 → False := fun u10 u28 u80 => q668 u10 (fun tmp => q452 tmp u80) u28
    have q115128 : ¬f 32 → ¬f 80 → ¬f 95 → f 96 → f 120 → False := fun u32 u80 u95 u96 u120 => q5619 u32 u80 u95 u96 (fun tmp => q7038 u96 u120 tmp)
    have q115129 : ¬f 32 → ¬f 80 → ¬f 95 → f 120 → False := fun u32 u80 u95 u120 => q17294 u32 (fun tmp => q115128 u32 u80 u95 tmp u120)
    have q116514 : f 23 → f 27 → ¬f 28 → False := fun u23 u27 u28 => q57419 u23 (fun tmp => q1333 u23 tmp) u27 u28
    have q117181 : ¬f 38 → ¬f 70 → f 102 → ¬f 110 → False := fun u38 u70 u102 u110 => q5905 u38 u70 u102 (fun tmp => q5976 u102 tmp) u110
    have q117182 : ¬f 38 → ¬f 70 → ¬f 110 → False := fun u38 u70 u110 => q17308 u38 (fun tmp => q117181 u38 u70 tmp u110)
    have q118519 : ¬f 39 → f 87 → f 103 → ¬f 104 → ¬f 119 → False := fun u39 u87 u103 u104 u119 => q5949 u39 (fun tmp => q4442 tmp u87 u103) u103 u104 u119
    have q119139 : ¬f 80 → f 87 → ¬f 94 → f 96 → ¬f 128 → False := fun u80 u87 u94 u96 u128 => q5624 u80 u94 (fun tmp => q5550 u87 tmp u96) u96 u128
    have q119140 : ¬f 80 → f 87 → ¬f 94 → f 96 → f 120 → False := fun u80 u87 u94 u96 u120 => q119139 u80 u87 u94 u96 (fun tmp => q7017 u96 u120 tmp)
    have q120723 : ¬f 39 → f 103 → f 104 → ¬f 111 → ¬f 119 → False := fun u39 u103 u104 u111 u119 => q5946 u39 (fun tmp => q4492 tmp u104) u103 u111 u119
    have q120724 : ¬f 39 → f 103 → ¬f 111 → ¬f 119 → False := fun u39 u103 u111 u119 => q5951 u39 u103 (fun tmp => q120723 u39 u103 tmp u111 u119) u111 u119
    have q122728 : ¬f 19 → f 23 → ¬f 31 → f 39 → f 56 → ¬f 87 → False := fun u19 u23 u31 u39 u56 u87 => q104199 u19 u23 (fun tmp => q1339 u23 tmp u56) u31 u39 u56 u87
    have q123532 : ¬f 39 → f 55 → f 103 → ¬f 111 → False := fun u39 u55 u103 u111 => q120724 u39 u103 u111 (fun tmp => q6654 u55 u103 tmp)
    have q125756 : ¬f 48 → ¬f 80 → f 103 → ¬f 104 → ¬f 110 → ¬f 128 → False := fun u48 u80 u103 u104 u110 u128 => q6348 u48 u80 u104 u110 (fun tmp => q6277 u103 tmp) u128
    have q125757 : ¬f 48 → ¬f 80 → f 96 → f 103 → ¬f 104 → ¬f 110 → False := fun u48 u80 u96 u103 u104 u110 => q125756 u48 u80 u103 u104 u110 (fun tmp => q7019 u96 tmp)
    have q125758 : ¬f 48 → ¬f 80 → f 96 → f 103 → ¬f 110 → False := fun u48 u80 u96 u103 u110 => q125757 u48 u80 u96 u103 (fun tmp => q5966 u103 tmp) u110
    have q132028 : ¬f 39 → f 87 → f 103 → ¬f 119 → False := fun u39 u87 u103 u119 => q118519 u39 u87 u103 (fun tmp => q5966 u103 tmp) u119
    have q132029 : ¬f 23 → ¬f 39 → f 103 → ¬f 119 → False := fun u23 u39 u103 u119 => q17255 u23 (fun tmp => q132028 u39 tmp u103 u119)
    have q132030 : ¬f 23 → ¬f 39 → ¬f 119 → False := fun u23 u39 u119 => q17310 u39 (fun tmp => q132029 u23 u39 tmp u119)
    have q132031 : ¬f 23 → ¬f 39 → f 55 → f 56 → f 63 → False := fun u23 u39 u55 u56 u63 => q132030 u23 u39 (fun tmp => q3400 u55 u56 u63 tmp)
    have q132032 : ¬f 39 → f 55 → f 56 → f 63 → False := fun u39 u55 u56 u63 => q132031 (fun tmp => q3399 tmp u55 u56 u63) u39 u55 u56 u63
    have q132033 : ¬f 24 → f 55 → f 56 → f 63 → ¬f 64 → ¬f 120 → False := fun u24 u55 u56 u63 u64 u120 => q132032 (fun tmp => q55316 u24 tmp u56 u63 u64 u120) u55 u56 u63
    have q132036 : ¬f 24 → f 55 → f 63 → ¬f 64 → ¬f 120 → False := fun u24 u55 u63 u64 u120 => q17318 (fun tmp => q132033 u24 u55 tmp u63 u64 u120) u120
    have q132316 : ¬f 24 → f 56 → f 63 → ¬f 64 → ¬f 120 → False := fun u24 u56 u63 u64 u120 => q3497 u24 (fun tmp => q132036 u24 tmp u63 u64 u120) u56 u64 u120
    have q132720 : ¬f 24 → f 63 → ¬f 64 → ¬f 120 → False := fun u24 u63 u64 u120 => q17318 (fun tmp => q132316 u24 tmp u63 u64 u120) u120
    have q134983 : ¬f 38 → f 70 → f 102 → ¬f 110 → ¬f 118 → False := fun u38 u70 u102 u110 u118 => q5906 u38 u102 (fun tmp => q4502 u70 tmp) u110 u118
    have q134984 : ¬f 38 → f 102 → ¬f 110 → ¬f 118 → False := fun u38 u102 u110 u118 => q5902 u38 (fun tmp => q134983 u38 tmp u102 u110 u118) u102 u110 u118
    have q135013 : ¬f 38 → ¬f 110 → ¬f 118 → False := fun u38 u110 u118 => q17308 u38 (fun tmp => q134984 u38 tmp u110 u118)
    have q141357 : ¬f 38 → f 86 → ¬f 104 → ¬f 118 → False := fun u38 u86 u104 u118 => q17308 u38 (fun tmp => q54551 u38 u86 tmp u104 u118)
    have q141358 : ¬f 22 → ¬f 38 → ¬f 104 → ¬f 118 → False := fun u22 u38 u104 u118 => q17240 u22 (fun tmp => q141357 u38 tmp u104 u118)
    have q148462 : ¬f 32 → ¬f 80 → f 91 → f 96 → f 124 → False := fun u32 u80 u91 u96 u124 => q67351 u32 u80 u91 u96 (fun tmp => q7014 u96 u124 tmp)
    have q149833 : f 23 → f 83 → ¬f 87 → False := fun u23 u83 u87 => q5035 (fun tmp => q1038 tmp u23 u83) u83 u87
    have q149838 : f 83 → ¬f 87 → False := fun u83 u87 => q17255 (fun tmp => q149833 tmp u83 u87) u87
    have q150237 : ¬f 24 → ¬f 28 → f 83 → f 87 → f 91 → False := fun u24 u28 u83 u87 u91 => q1127 (fun tmp => q5024 tmp u83 u87 u91) u24 u28
    have q153072 : ¬f 39 → f 55 → f 103 → False := fun u39 u55 u103 => q123532 u39 u55 u103 (fun tmp => q6277 u103 tmp)
    have q153854 : f 26 → ¬f 58 → f 60 → ¬f 64 → ¬f 124 → False := fun u26 u58 u60 u64 u124 => q3789 (fun tmp => q1590 u26 tmp u60) u58 u60 u64 u124
    have q154064 : ¬f 24 → ¬f 39 → f 56 → ¬f 64 → f 103 → ¬f 120 → False := fun u24 u39 u56 u64 u103 u120 => q3497 u24 (fun tmp => q153072 u39 tmp u103) u56 u64 u120
    have q154067 : ¬f 24 → ¬f 39 → ¬f 64 → f 103 → ¬f 120 → False := fun u24 u39 u64 u103 u120 => q17318 (fun tmp => q154064 u24 u39 tmp u64 u103 u120) u120
    have q154068 : ¬f 24 → ¬f 39 → ¬f 64 → ¬f 120 → False := fun u24 u39 u64 u120 => q17310 u39 (fun tmp => q154067 u24 u39 u64 tmp u120)
    have q169198 : ¬f 2 → ¬f 3 → f 159 → False := fun u2 u3 u159 => q50 u2 u3 (fun tmp => q1792 tmp u159)
    have q169199 : ¬f 2 → ¬f 3 → ¬f 15 → ¬f 23 → ¬f 27 → ¬f 29 → f 31 → ¬f 63 → ¬f 95 → False := fun u2 u3 u15 u23 u27 u29 u31 u63 u95 => q1782 u15 u23 u27 u29 u31 u63 u95 (fun tmp => q169198 u2 u3 tmp)
    have q177807 : ¬f 48 → ¬f 78 → ¬f 93 → ¬f 104 → ¬f 110 → f 111 → ¬f 128 → False := fun u48 u78 u93 u104 u110 u111 u128 => q84903 u78 (fun tmp => q112637 u48 tmp u104 u110 u128) u93 u111
    have q177808 : ¬f 48 → ¬f 78 → ¬f 80 → ¬f 93 → ¬f 104 → ¬f 110 → ¬f 128 → False := fun u48 u78 u80 u93 u104 u110 u128 => q6348 u48 u80 u104 u110 (fun tmp => q177807 u48 u78 u93 u104 u110 tmp u128) u128
    have q187828 : ¬f 16 → f 27 → ¬f 28 → False := fun u16 u27 u28 => q669 (fun tmp => q588 tmp u27) u16 u28
    have q187930 : f 27 → ¬f 28 → f 32 → False := fun u27 u28 u32 => q187828 (fun tmp => q878 tmp u32) u27 u28
    have q188385 : ¬f 38 → f 54 → f 56 → f 62 → ¬f 104 → ¬f 118 → False := fun u38 u54 u56 u62 u104 u118 => q141358 (fun tmp => q3338 tmp u54 u56 u62) u38 u104 u118
    have q188386 : f 54 → f 56 → f 62 → ¬f 104 → ¬f 118 → False := fun u54 u56 u62 u104 u118 => q188385 (fun tmp => q3337 tmp u54 u56 u62) u54 u56 u62 u104 u118
    have q188387 : f 54 → f 56 → f 62 → ¬f 104 → False := fun u54 u56 u62 u104 => q188386 u54 u56 u62 u104 (fun tmp => q3339 u54 u56 u62 tmp)
    have q189983 : f 32 → ¬f 54 → f 56 → ¬f 64 → ¬f 120 → False := fun u32 u54 u56 u64 u120 => q3496 (fun tmp => q1358 tmp u32 u56) u54 u56 u64 u120
    have q189984 : f 32 → ¬f 54 → f 56 → f 62 → ¬f 120 → False := fun u32 u54 u56 u62 u120 => q189983 u32 u54 u56 (fun tmp => q4068 u32 u56 u62 tmp) u120
    have q189985 : ¬f 38 → f 104 → False := fun u38 u104 => q17308 u38 (fun tmp => q5976 tmp u104)
    have q189986 : ¬f 38 → f 54 → f 56 → f 62 → False := fun u38 u54 u56 u62 => q188387 u54 u56 u62 (fun tmp => q189985 u38 tmp)
    have q189987 : f 54 → f 56 → f 62 → False := fun u54 u56 u62 => q189986 (fun tmp => q3337 tmp u54 u56 u62) u54 u56 u62
    have q190040 : f 32 → f 56 → f 62 → ¬f 120 → False := fun u32 u56 u62 u120 => q189984 u32 (fun tmp => q189987 tmp u56 u62) u56 u62 u120
    have q190041 : f 32 → f 56 → ¬f 120 → ¬f 126 → False := fun u32 u56 u120 u126 => q17322 (fun tmp => q190040 u32 u56 tmp u120) u126
    have q190042 : f 32 → ¬f 120 → ¬f 126 → False := fun u32 u120 u126 => q17318 (fun tmp => q190041 u32 tmp u120 u126) u120
    have q190274 : ¬f 48 → f 96 → f 103 → ¬f 110 → False := fun u48 u96 u103 u110 => q125758 u48 (fun tmp => q4885 tmp u96) u96 u103 u110
    have q190277 : ¬f 48 → ¬f 80 → ¬f 104 → f 109 → f 126 → False := fun u48 u80 u104 u109 u126 => q80319 u48 u80 u104 u109 u126 (fun tmp => q7009 u126 tmp)
    have q190283 : ¬f 2 → ¬c 1 1 → False := fun u2 u661 => q18043 u2 (fun tmp => q18045 tmp u661)
    have q190288 : c 2 2 → ¬c 4 3 → False := fun u672 u693 => q18091 u672 (fun tmp => q18111 tmp u693)
    have q190291 : ¬f 3 → c 1 1 → ¬c 2 2 → False := fun u3 u661 u672 => q18064 u3 (fun tmp => q18068 tmp u661 u672)
    have q190321 : ¬f 2 → ¬f 3 → ¬c 2 2 → False := fun u2 u3 u672 => q190283 u2 (fun tmp => q190291 u3 tmp u672)
    have q190323 : ¬f 2 → ¬f 3 → ¬c 4 3 → False := fun u2 u3 u693 => q190321 u2 u3 (fun tmp => q190288 tmp u693)
    have q190329 : ¬f 2 → ¬f 3 → ¬c 5 4 → False := fun u2 u3 u704 => q190323 u2 u3 (fun tmp => q18135 tmp u704)
    have q190330 : ¬f 2 → ¬f 3 → ¬c 6 4 → False := fun u2 u3 u714 => q190329 u2 u3 (fun tmp => q18155 tmp u714)
    have q190333 : (49 ∉ w) → c 24 7 → ¬c 26 8 → False := fun u306 u897 u918 => q18563 u306 u897 (fun tmp => q18583 tmp u918)
    have q190334 : (49 ∉ w) → (50 ∉ w) → c 24 7 → ¬c 26 9 → False := fun u306 u307 u897 u919 => q18563 u306 u897 (fun tmp => q18586 u307 tmp u919)
    have q190335 : (49 ∉ w) → (50 ∉ w) → c 24 7 → ¬c 27 9 → False := fun u306 u307 u897 u929 => q190334 u306 u307 u897 (fun tmp => q18606 tmp u929)
    have q190336 : (49 ∉ w) → (50 ∉ w) → (52 ∉ w) → c 24 7 → False := fun u306 u307 u309 u897 => q190334 u306 u307 u897 (fun tmp => q18609 u309 tmp)
    have q190523 : c 6 4 → ¬c 8 4 → False := fun u714 u734 => q18176 u714 (fun tmp => q18197 tmp u734)
    have q190524 : (14 ∉ w) → c 6 4 → ¬c 8 5 → False := fun u271 u714 u735 => q18176 u714 (fun tmp => q18200 u271 tmp u735)
    have q190526 : (13 ∉ w) → c 6 4 → ¬c 8 5 → False := fun u270 u714 u735 => q18179 u270 u714 (fun tmp => q18199 tmp u735)
    have q190527 : (13 ∉ w) → (14 ∉ w) → c 6 4 → False := fun u270 u271 u714 => q18179 u270 u714 (fun tmp => q18202 u271 tmp)
    have q190532 : c 8 4 → ¬c 10 5 → False := fun u734 u755 => q18221 u734 (fun tmp => q18241 tmp u755)
    have q190535 : c 8 5 → ¬c 10 6 → False := fun u735 u756 => q18223 u735 (fun tmp => q18243 tmp u756)
    have q190543 : c 10 6 → ¬c 12 6 → False := fun u756 u776 => q18264 u756 (fun tmp => q18285 tmp u776)
    have q190553 : c 11 5 → ¬c 13 5 → False := fun u765 u785 => q18283 u765 (fun tmp => q18304 tmp u785)
    have q190563 : (28 ∉ w) → c 13 5 → ¬c 15 6 → False := fun u285 u785 u806 => q18325 u785 (fun tmp => q18349 u285 tmp u806)
    have q190566 : c 13 6 → ¬c 15 6 → False := fun u786 u806 => q18327 u786 (fun tmp => q18348 tmp u806)
    have q190567 : (28 ∉ w) → c 13 6 → False := fun u285 u786 => q18327 u786 (fun tmp => q18351 u285 tmp)
    have q190575 : c 15 6 → ¬c 17 6 → False := fun u806 u826 => q18369 u806 (fun tmp => q18390 tmp u826)
    have q190584 : c 17 6 → ¬c 19 6 → False := fun u826 u846 => q18411 u826 (fun tmp => q18432 tmp u846)
    have q190593 : c 19 6 → ¬c 21 6 → False := fun u846 u866 => q18453 u846 (fun tmp => q18474 tmp u866)
    have q190601 : (44 ∉ w) → c 21 6 → ¬c 23 7 → False := fun u301 u866 u887 => q18495 u866 (fun tmp => q18519 u301 tmp u887)
    have q190615 : (49 ∉ w) → (52 ∉ w) → c 24 7 → ¬c 27 9 → False := fun u306 u309 u897 u929 => q190333 u306 u897 (fun tmp => q18607 u309 tmp u929)
    have q190646 : ¬f 45 → ¬f 109 → c 21 6 → ¬c 23 7 → False := fun u45 u109 u866 u887 => q18505 u45 u109 (fun tmp => q190601 tmp u866 u887)
    have q190658 : ¬f 29 → ¬f 93 → c 13 5 → ¬c 15 6 → False := fun u29 u93 u785 u806 => q18337 u29 u93 (fun tmp => q190563 tmp u785 u806)
    have q190659 : ¬f 29 → ¬f 93 → c 13 6 → False := fun u29 u93 u786 => q18337 u29 u93 (fun tmp => q190567 tmp u786)
    have q190678 : ¬f 14 → ¬f 78 → c 6 4 → ¬c 8 5 → False := fun u14 u78 u714 u735 => q18169 u14 u78 (fun tmp => q190526 tmp u714 u735)
    have q190679 : ¬f 14 → ¬f 78 → (14 ∉ w) → c 6 4 → False := fun u14 u78 u271 u714 => q18169 u14 u78 (fun tmp => q190527 tmp u271 u714)
    have q190681 : ¬f 15 → ¬f 79 → c 6 4 → ¬c 8 5 → False := fun u15 u79 u714 u735 => q18190 u15 u79 (fun tmp => q190524 tmp u714 u735)
    have q190683 : ¬f 14 → ¬f 15 → ¬f 78 → ¬f 79 → c 6 4 → False := fun u14 u15 u78 u79 u714 => q18190 u15 u79 (fun tmp => q190679 u14 u78 tmp u714)
    have q190708 : ¬f 50 → (50 ∉ w) → c 24 7 → ¬c 27 9 → False := fun u50 u307 u897 u929 => q18547 u50 (fun tmp => q190335 tmp u307 u897 u929)
    have q190709 : ¬f 50 → (50 ∉ w) → (52 ∉ w) → c 24 7 → False := fun u50 u307 u309 u897 => q18547 u50 (fun tmp => q190336 tmp u307 u309 u897)
    have q190710 : ¬f 50 → (52 ∉ w) → c 24 7 → ¬c 27 9 → False := fun u50 u309 u897 u929 => q18547 u50 (fun tmp => q190615 tmp u309 u897 u929)
    have q190714 : ¬f 50 → ¬f 51 → c 24 7 → ¬c 27 9 → False := fun u50 u51 u897 u929 => q18568 u51 (fun tmp => q190708 u50 tmp u897 u929)
    have q190715 : ¬f 50 → ¬f 51 → (52 ∉ w) → c 24 7 → False := fun u50 u51 u309 u897 => q18568 u51 (fun tmp => q190709 u50 tmp u309 u897)
    have q190718 : ¬f 50 → ¬f 53 → c 24 7 → ¬c 27 9 → False := fun u50 u53 u897 u929 => q18589 u53 (fun tmp => q190710 u50 tmp u897 u929)
    have q190721 : ¬f 50 → ¬f 51 → ¬f 53 → c 24 7 → False := fun u50 u51 u53 u897 => q18589 u53 (fun tmp => q190715 u50 u51 tmp u897)
    have q190726 : ¬f 57 → c 27 9 → False := fun u57 u929 => q18631 u57 (fun tmp => q112808 tmp u929)
    have q191190 : ¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → f 158 → False := fun u50 u51 u53 u57 u158 => q2994 u50 u51 u53 u57 (fun tmp => q3019 u158 tmp)
    have q191206 : f 54 → f 118 → f 126 → False := fun u54 u118 u126 => q94881 u54 u118 (fun tmp => q6600 u54 u118 tmp u126) u126
    have q191328 : ¬f 24 → ¬f 54 → ¬f 64 → ¬f 120 → False := fun u24 u54 u64 u120 => q17318 (fun tmp => q3496 u24 u54 tmp u64 u120) u120
    have q191332 : ¬f 11 → ¬f 16 → f 27 → f 32 → False := fun u11 u16 u27 u32 => q669 u11 u16 (fun tmp => q1574 u27 tmp u32)
    have q191333 : ¬f 16 → f 27 → f 32 → False := fun u16 u27 u32 => q191332 (fun tmp => q588 tmp u27) u16 u27 u32
    have q191334 : f 27 → f 32 → False := fun u27 u32 => q191333 (fun tmp => q878 tmp u32) u27 u32
    have q191425 : ¬f 38 → f 102 → ¬f 118 → f 126 → False := fun u38 u102 u118 u126 => q135013 u38 (fun tmp => q6244 u102 tmp u126) u118
    have q191426 : ¬f 38 → ¬f 118 → f 126 → False := fun u38 u118 u126 => q17308 u38 (fun tmp => q191425 u38 tmp u118 u126)
    have q191434 : ¬f 80 → f 87 → ¬f 94 → f 96 → ¬f 128 → False := fun u80 u87 u94 u96 u128 => q5624 u80 u94 (fun tmp => q5550 u87 tmp u96) u96 u128
    have q191435 : ¬f 23 → ¬f 80 → ¬f 94 → f 96 → ¬f 128 → False := fun u23 u80 u94 u96 u128 => q17255 u23 (fun tmp => q191434 u80 tmp u94 u96 u128)
    have q191436 : f 39 → f 55 → f 56 → ¬f 80 → ¬f 94 → f 96 → ¬f 128 → False := fun u39 u55 u56 u80 u94 u96 u128 => q191435 (fun tmp => q3401 tmp u39 u55 u56) u80 u94 u96 u128
    have q191437 : ¬f 24 → f 55 → f 56 → ¬f 64 → ¬f 80 → ¬f 94 → f 96 → ¬f 120 → ¬f 128 → False := fun u24 u55 u56 u64 u80 u94 u96 u120 u128 => q154068 u24 (fun tmp => q191436 tmp u55 u56 u80 u94 u96 u128) u64 u120
    have q191438 : ¬f 24 → f 56 → ¬f 64 → ¬f 80 → ¬f 94 → f 96 → ¬f 120 → ¬f 128 → False := fun u24 u56 u64 u80 u94 u96 u120 u128 => q3497 u24 (fun tmp => q191437 u24 tmp u56 u64 u80 u94 u96 u120 u128) u56 u64 u120
    have q191444 : f 32 → f 56 → ¬f 64 → ¬f 80 → ¬f 94 → f 96 → ¬f 120 → ¬f 128 → False := fun u32 u56 u64 u80 u94 u96 u120 u128 => q191438 (fun tmp => q1358 tmp u32 u56) u56 u64 u80 u94 u96 u120 u128
    have q191445 : f 32 → ¬f 64 → ¬f 80 → ¬f 94 → f 96 → ¬f 120 → ¬f 128 → False := fun u32 u64 u80 u94 u96 u120 u128 => q17318 (fun tmp => q191444 u32 tmp u64 u80 u94 u96 u120 u128) u120
    have q191446 : f 32 → ¬f 64 → ¬f 80 → ¬f 94 → f 96 → ¬f 120 → f 126 → False := fun u32 u64 u80 u94 u96 u120 u126 => q191445 u32 u64 u80 u94 u96 u120 (fun tmp => q7010 u96 u126 tmp)
    have q191447 : f 32 → ¬f 64 → ¬f 80 → ¬f 94 → f 96 → ¬f 120 → False := fun u32 u64 u80 u94 u96 u120 => q190042 u32 u120 (fun tmp => q191446 u32 u64 u80 u94 u96 u120 tmp)
    have q191448 : f 32 → ¬f 64 → ¬f 94 → f 96 → ¬f 120 → False := fun u32 u64 u94 u96 u120 => q191447 u32 u64 (fun tmp => q4885 tmp u96) u94 u96 u120
    have q191456 : f 32 → ¬f 64 → f 86 → f 96 → ¬f 120 → f 126 → False := fun u32 u64 u86 u96 u120 u126 => q191448 u32 u64 (fun tmp => q5517 u86 tmp u96 u126) u96 u120
    have q191457 : ¬f 22 → f 32 → ¬f 64 → f 96 → ¬f 120 → f 126 → False := fun u22 u32 u64 u96 u120 u126 => q17240 u22 (fun tmp => q191456 u32 u64 tmp u96 u120 u126)
    have q191459 : f 32 → f 38 → f 54 → f 56 → ¬f 64 → f 96 → ¬f 120 → f 126 → False := fun u32 u38 u54 u56 u64 u96 u120 u126 => q191457 (fun tmp => q3340 tmp u38 u54 u56) u32 u64 u96 u120 u126
    have q191460 : f 32 → f 54 → f 56 → ¬f 64 → f 96 → ¬f 118 → ¬f 120 → f 126 → False := fun u32 u54 u56 u64 u96 u118 u120 u126 => q191426 (fun tmp => q191459 u32 tmp u54 u56 u64 u96 u120 u126) u118 u126
    have q191461 : f 32 → f 54 → f 56 → ¬f 64 → f 96 → ¬f 120 → f 126 → False := fun u32 u54 u56 u64 u96 u120 u126 => q191460 u32 u54 u56 u64 u96 (fun tmp => q191206 u54 tmp u126) u120 u126
    have q191462 : ¬f 24 → f 32 → f 56 → ¬f 64 → f 96 → ¬f 120 → f 126 → False := fun u24 u32 u56 u64 u96 u120 u126 => q191328 u24 (fun tmp => q191461 u32 tmp u56 u64 u96 u120 u126) u64 u120
    have q191464 : f 32 → f 56 → ¬f 64 → f 96 → ¬f 120 → f 126 → False := fun u32 u56 u64 u96 u120 u126 => q191462 (fun tmp => q1358 tmp u32 u56) u32 u56 u64 u96 u120 u126
    have q191466 : f 32 → f 56 → ¬f 64 → f 96 → ¬f 120 → False := fun u32 u56 u64 u96 u120 => q190042 u32 u120 (fun tmp => q191464 u32 u56 u64 u96 u120 tmp)
    have q191468 : f 32 → ¬f 64 → f 96 → ¬f 120 → False := fun u32 u64 u96 u120 => q17318 (fun tmp => q191466 u32 tmp u64 u96 u120) u120
    have q191484 : f 6 → f 38 → ¬f 86 → False := fun u6 u38 u86 => q17240 (fun tmp => q321 u6 tmp u38) u86
    have q191485 : ¬f 34 → f 38 → ¬f 46 → ¬f 54 → ¬f 86 → ¬f 102 → False := fun u34 u38 u46 u54 u86 u102 => q2245 (fun tmp => q191484 tmp u38 u86) u34 u38 u46 u54 u102
    have q191486 : ¬f 34 → f 38 → ¬f 46 → ¬f 54 → ¬f 80 → ¬f 95 → f 96 → ¬f 102 → f 126 → False := fun u34 u38 u46 u54 u80 u95 u96 u102 u126 => q191485 u34 u38 u46 u54 (fun tmp => q112363 u80 tmp u95 u96 u126) u102
    have q191487 : f 38 → ¬f 46 → ¬f 54 → ¬f 80 → ¬f 95 → f 96 → ¬f 102 → f 126 → False := fun u38 u46 u54 u80 u95 u96 u102 u126 => q191486 (fun tmp => q1953 tmp u38) u38 u46 u54 u80 u95 u96 u102 u126
    have q191488 : f 38 → ¬f 46 → ¬f 54 → ¬f 78 → ¬f 80 → f 96 → ¬f 102 → ¬f 109 → f 126 → False := fun u38 u46 u54 u78 u80 u96 u102 u109 u126 => q191487 u38 u46 u54 u80 (fun tmp => q80321 u78 tmp u96 u109) u96 u102 u126
    have q191489 : ¬f 46 → ¬f 54 → ¬f 78 → ¬f 80 → f 96 → ¬f 102 → ¬f 109 → f 126 → False := fun u46 u54 u78 u80 u96 u102 u109 u126 => q17308 (fun tmp => q191488 tmp u46 u54 u78 u80 u96 u102 u109 u126) u102
    have q191490 : ¬f 46 → ¬f 54 → ¬f 80 → f 96 → ¬f 102 → ¬f 109 → f 110 → f 126 → False := fun u46 u54 u80 u96 u102 u109 u110 u126 => q191489 u46 u54 (fun tmp => q6247 tmp u110 u126) u80 u96 u102 u109 u126
    have q191491 : ¬f 46 → ¬f 54 → ¬f 80 → f 96 → ¬f 109 → f 110 → f 126 → False := fun u46 u54 u80 u96 u109 u110 u126 => q191490 u46 u54 u80 u96 (fun tmp => q6244 tmp u110 u126) u109 u110 u126
    have q191492 : ¬f 54 → ¬f 80 → f 96 → ¬f 109 → f 110 → f 126 → False := fun u54 u80 u96 u109 u110 u126 => q191491 (fun tmp => q6248 tmp u110 u126) u54 u80 u96 u109 u110 u126
    have q191493 : ¬f 54 → ¬f 80 → f 96 → f 110 → f 126 → False := fun u54 u80 u96 u110 u126 => q191492 u54 u80 u96 (fun tmp => q6227 tmp u110 u126) u110 u126
    have q191499 : ¬f 54 → f 96 → f 110 → f 126 → False := fun u54 u96 u110 u126 => q191493 u54 (fun tmp => q4885 tmp u96) u96 u110 u126
    have q191500 : ¬f 6 → f 7 → ¬f 34 → f 38 → f 39 → ¬f 54 → f 55 → ¬f 102 → False := fun u6 u7 u34 u38 u39 u54 u55 u102 => q2248 u6 u34 (fun tmp => q2298 u7 tmp u39 u55) u38 u54 u102
    have q191501 : ¬f 6 → ¬f 16 → ¬f 24 → ¬f 34 → f 38 → f 39 → ¬f 54 → f 55 → ¬f 102 → False := fun u6 u16 u24 u34 u38 u39 u54 u55 u102 => q449 u6 (fun tmp => q191500 u6 tmp u34 u38 u39 u54 u55 u102) u16 u24
    have q191502 : ¬f 16 → f 22 → ¬f 24 → ¬f 34 → f 38 → f 39 → ¬f 54 → f 55 → ¬f 102 → False := fun u16 u22 u24 u34 u38 u39 u54 u55 u102 => q191501 (fun tmp => q321 tmp u22 u38) u16 u24 u34 u38 u39 u54 u55 u102
    have q191503 : ¬f 16 → f 22 → ¬f 24 → f 38 → f 39 → ¬f 54 → f 55 → ¬f 102 → False := fun u16 u22 u24 u38 u39 u54 u55 u102 => q191502 u16 u22 u24 (fun tmp => q1953 tmp u38) u38 u39 u54 u55 u102
    have q191504 : ¬f 16 → f 22 → ¬f 24 → f 39 → ¬f 54 → f 55 → ¬f 70 → ¬f 102 → ¬f 110 → False := fun u16 u22 u24 u39 u54 u55 u70 u102 u110 => q117182 (fun tmp => q191503 u16 u22 u24 tmp u39 u54 u55 u102) u70 u110
    have q191505 : ¬f 16 → f 22 → ¬f 24 → f 39 → ¬f 54 → f 55 → ¬f 70 → f 104 → ¬f 110 → False := fun u16 u22 u24 u39 u54 u55 u70 u104 u110 => q191504 u16 u22 u24 u39 u54 u55 u70 (fun tmp => q5976 tmp u104) u110
    have q191506 : ¬f 16 → f 22 → ¬f 24 → f 39 → ¬f 54 → f 55 → f 104 → ¬f 110 → False := fun u16 u22 u24 u39 u54 u55 u104 u110 => q191505 u16 u22 u24 u39 u54 u55 (fun tmp => q4502 tmp u104) u104 u110
    have q191507 : ¬f 16 → f 22 → ¬f 24 → f 39 → ¬f 48 → ¬f 54 → f 55 → ¬f 78 → ¬f 80 → ¬f 93 → ¬f 110 → ¬f 128 → False := fun u16 u22 u24 u39 u48 u54 u55 u78 u80 u93 u110 u128 => q177808 u48 u78 u80 u93 (fun tmp => q191506 u16 u22 u24 u39 u54 u55 tmp u110) u110 u128
    have q191508 : ¬f 16 → f 22 → ¬f 24 → f 39 → ¬f 48 → ¬f 54 → f 55 → ¬f 80 → ¬f 93 → f 94 → f 96 → ¬f 110 → f 126 → ¬f 128 → False := fun u16 u22 u24 u39 u48 u54 u55 u80 u93 u94 u96 u110 u126 u128 => q191507 u16 u22 u24 u39 u48 u54 u55 (fun tmp => q5519 tmp u94 u96 u126) u80 u93 u110 u128
    have q191509 : ¬f 16 → f 22 → ¬f 24 → f 39 → ¬f 48 → ¬f 54 → f 55 → ¬f 80 → f 94 → f 96 → ¬f 110 → f 126 → ¬f 128 → False := fun u16 u22 u24 u39 u48 u54 u55 u80 u94 u96 u110 u126 u128 => q191508 u16 u22 u24 u39 u48 u54 u55 u80 (fun tmp => q5500 tmp u94 u96 u126) u94 u96 u110 u126 u128
    have q191510 : ¬f 16 → ¬f 24 → f 39 → ¬f 48 → ¬f 54 → f 55 → ¬f 80 → ¬f 86 → f 94 → f 96 → ¬f 110 → f 126 → ¬f 128 → False := fun u16 u24 u39 u48 u54 u55 u80 u86 u94 u96 u110 u126 u128 => q17240 (fun tmp => q191509 u16 tmp u24 u39 u48 u54 u55 u80 u94 u96 u110 u126 u128) u86
    have q191511 : ¬f 16 → ¬f 24 → f 39 → ¬f 48 → ¬f 54 → f 55 → ¬f 80 → ¬f 86 → ¬f 95 → f 96 → ¬f 110 → f 126 → ¬f 128 → False := fun u16 u24 u39 u48 u54 u55 u80 u86 u95 u96 u110 u126 u128 => q5624 u80 (fun tmp => q191510 u16 u24 u39 u48 u54 u55 u80 u86 tmp u96 u110 u126 u128) u95 u96 u128
    have q191512 : ¬f 16 → ¬f 24 → f 39 → ¬f 48 → ¬f 54 → f 55 → ¬f 80 → ¬f 95 → f 96 → ¬f 110 → f 126 → ¬f 128 → False := fun u16 u24 u39 u48 u54 u55 u80 u95 u96 u110 u126 u128 => q191511 u16 u24 u39 u48 u54 u55 u80 (fun tmp => q112363 u80 tmp u95 u96 u126) u95 u96 u110 u126 u128
    have q191513 : ¬f 16 → ¬f 24 → f 39 → ¬f 48 → ¬f 54 → f 55 → ¬f 80 → f 87 → f 96 → ¬f 110 → f 126 → ¬f 128 → False := fun u16 u24 u39 u48 u54 u55 u80 u87 u96 u110 u126 u128 => q191512 u16 u24 u39 u48 u54 u55 u80 (fun tmp => q5550 u87 tmp u96) u96 u110 u126 u128
    have q191514 : ¬f 16 → ¬f 23 → ¬f 24 → f 39 → ¬f 48 → ¬f 54 → f 55 → ¬f 80 → f 96 → ¬f 110 → f 126 → ¬f 128 → False := fun u16 u23 u24 u39 u48 u54 u55 u80 u96 u110 u126 u128 => q17255 u23 (fun tmp => q191513 u16 u24 u39 u48 u54 u55 u80 tmp u96 u110 u126 u128)
    have q191515 : ¬f 16 → ¬f 24 → f 39 → ¬f 48 → ¬f 54 → f 55 → f 56 → ¬f 80 → f 96 → ¬f 110 → f 126 → ¬f 128 → False := fun u16 u24 u39 u48 u54 u55 u56 u80 u96 u110 u126 u128 => q191514 u16 (fun tmp => q3401 tmp u39 u55 u56) u24 u39 u48 u54 u55 u80 u96 u110 u126 u128
    have q191516 : ¬f 16 → ¬f 24 → ¬f 48 → ¬f 54 → f 55 → f 56 → ¬f 80 → f 96 → ¬f 103 → ¬f 110 → f 126 → ¬f 128 → False := fun u16 u24 u48 u54 u55 u56 u80 u96 u103 u110 u126 u128 => q17310 (fun tmp => q191515 u16 u24 tmp u48 u54 u55 u56 u80 u96 u110 u126 u128) u103
    have q191517 : ¬f 16 → ¬f 24 → ¬f 48 → ¬f 54 → f 55 → f 56 → ¬f 80 → f 96 → ¬f 110 → f 126 → ¬f 128 → False := fun u16 u24 u48 u54 u55 u56 u80 u96 u110 u126 u128 => q191516 u16 u24 u48 u54 u55 u56 u80 u96 (fun tmp => q190274 u48 u96 tmp u110) u110 u126 u128
    have q191518 : ¬f 16 → ¬f 24 → ¬f 48 → ¬f 54 → f 55 → f 56 → ¬f 80 → f 96 → f 126 → ¬f 128 → False := fun u16 u24 u48 u54 u55 u56 u80 u96 u126 u128 => q191517 u16 u24 u48 u54 u55 u56 u80 u96 (fun tmp => q191499 u54 u96 tmp u126) u126 u128
    have q191520 : ¬f 16 → ¬f 24 → ¬f 48 → ¬f 54 → f 56 → ¬f 80 → f 96 → ¬f 120 → f 126 → ¬f 128 → False := fun u16 u24 u48 u54 u56 u80 u96 u120 u126 u128 => q3499 u24 u54 (fun tmp => q191518 u16 u24 u48 u54 tmp u56 u80 u96 u126 u128) u56 u120
    have q191527 : ¬f 16 → ¬f 24 → ¬f 48 → ¬f 54 → f 56 → ¬f 80 → f 96 → ¬f 120 → f 126 → False := fun u16 u24 u48 u54 u56 u80 u96 u120 u126 => q191520 u16 u24 u48 u54 u56 u80 u96 u120 u126 (fun tmp => q7010 u96 u126 tmp)
    have q191529 : ¬f 16 → ¬f 24 → ¬f 48 → ¬f 54 → ¬f 80 → f 96 → ¬f 120 → f 126 → False := fun u16 u24 u48 u54 u80 u96 u120 u126 => q17318 (fun tmp => q191527 u16 u24 u48 u54 tmp u80 u96 u120 u126) u120
    have q191530 : ¬f 16 → ¬f 24 → ¬f 48 → ¬f 54 → f 96 → ¬f 120 → f 126 → False := fun u16 u24 u48 u54 u96 u120 u126 => q191529 u16 u24 u48 u54 (fun tmp => q4885 tmp u96) u96 u120 u126
    have q191543 : f 95 → f 96 → ¬f 109 → f 110 → f 126 → False := fun u95 u96 u109 u110 u126 => q80321 (fun tmp => q6247 tmp u110 u126) u95 u96 u109
    have q191544 : f 95 → f 96 → f 110 → f 126 → False := fun u95 u96 u110 u126 => q191543 u95 u96 (fun tmp => q6227 tmp u110 u126) u110 u126
    have q191552 : f 23 → f 27 → ¬f 31 → f 39 → f 56 → ¬f 87 → False := fun u23 u27 u31 u39 u56 u87 => q122728 (fun tmp => q1035 tmp u23 u27) u23 u31 u39 u56 u87
    have q191554 : f 23 → f 27 → ¬f 31 → f 56 → ¬f 87 → ¬f 103 → False := fun u23 u27 u31 u56 u87 u103 => q17310 (fun tmp => q191552 u23 u27 u31 tmp u56 u87) u103
    have q191557 : f 23 → f 27 → ¬f 31 → ¬f 48 → f 56 → ¬f 87 → f 96 → ¬f 110 → False := fun u23 u27 u31 u48 u56 u87 u96 u110 => q191554 u23 u27 u31 u56 u87 (fun tmp => q190274 u48 u96 tmp u110)
    have q191558 : f 23 → f 27 → ¬f 31 → ¬f 48 → f 56 → ¬f 87 → f 95 → f 96 → f 126 → False := fun u23 u27 u31 u48 u56 u87 u95 u96 u126 => q191557 u23 u27 u31 u48 u56 u87 u96 (fun tmp => q191544 u95 u96 tmp u126)
    have q191559 : f 23 → ¬f 31 → ¬f 48 → f 56 → ¬f 87 → ¬f 91 → f 95 → f 96 → f 126 → False := fun u23 u31 u48 u56 u87 u91 u95 u96 u126 => q17282 (fun tmp => q191558 u23 tmp u31 u48 u56 u87 u95 u96 u126) u91
    have q191560 : ¬f 31 → ¬f 48 → f 56 → ¬f 87 → ¬f 91 → f 95 → f 96 → f 126 → False := fun u31 u48 u56 u87 u91 u95 u96 u126 => q17255 (fun tmp => q191559 tmp u31 u48 u56 u87 u91 u95 u96 u126) u87
    have q191561 : ¬f 31 → ¬f 48 → f 56 → ¬f 87 → f 95 → f 96 → f 126 → False := fun u31 u48 u56 u87 u95 u96 u126 => q191560 u31 u48 u56 u87 (fun tmp => q5547 tmp u95 u96) u95 u96 u126
    have q191562 : ¬f 31 → ¬f 48 → f 56 → f 95 → f 96 → f 126 → False := fun u31 u48 u56 u95 u96 u126 => q191561 u31 u48 u56 (fun tmp => q5550 tmp u95 u96) u95 u96 u126
    have q191563 : ¬f 31 → ¬f 48 → f 56 → ¬f 80 → f 86 → f 96 → f 126 → False := fun u31 u48 u56 u80 u86 u96 u126 => q112363 u80 u86 (fun tmp => q191562 u31 u48 u56 tmp u96 u126) u96 u126
    have q191565 : ¬f 22 → ¬f 31 → ¬f 48 → f 56 → ¬f 80 → f 96 → f 126 → False := fun u22 u31 u48 u56 u80 u96 u126 => q17240 u22 (fun tmp => q191563 u31 u48 u56 u80 tmp u96 u126)
    have q191566 : ¬f 31 → f 38 → ¬f 48 → f 54 → f 56 → ¬f 80 → f 96 → f 126 → False := fun u31 u38 u48 u54 u56 u80 u96 u126 => q191565 (fun tmp => q3340 tmp u38 u54 u56) u31 u48 u56 u80 u96 u126
    have q191567 : ¬f 31 → ¬f 48 → f 54 → f 56 → ¬f 80 → f 96 → ¬f 118 → f 126 → False := fun u31 u48 u54 u56 u80 u96 u118 u126 => q191426 (fun tmp => q191566 u31 tmp u48 u54 u56 u80 u96 u126) u118 u126
    have q191568 : ¬f 31 → ¬f 48 → f 54 → f 56 → ¬f 80 → f 96 → f 126 → False := fun u31 u48 u54 u56 u80 u96 u126 => q191567 u31 u48 u54 u56 u80 u96 (fun tmp => q191206 u54 tmp u126) u126
    have q191570 : ¬f 16 → ¬f 24 → ¬f 31 → ¬f 48 → f 56 → ¬f 80 → f 96 → ¬f 120 → f 126 → False := fun u16 u24 u31 u48 u56 u80 u96 u120 u126 => q191530 u16 u24 u48 (fun tmp => q191568 u31 u48 tmp u56 u80 u96 u126) u96 u120 u126
    have q191574 : ¬f 16 → ¬f 24 → f 32 → ¬f 48 → f 56 → f 64 → ¬f 80 → f 96 → ¬f 120 → f 126 → False := fun u16 u24 u32 u48 u56 u64 u80 u96 u120 u126 => q191570 u16 u24 (fun tmp => q1821 tmp u32 u64 u96) u48 u56 u80 u96 u120 u126
    have q191576 : ¬f 24 → f 32 → ¬f 48 → f 56 → f 64 → ¬f 80 → f 96 → ¬f 120 → f 126 → False := fun u24 u32 u48 u56 u64 u80 u96 u120 u126 => q191574 (fun tmp => q1841 tmp u32 u64 u96) u24 u32 u48 u56 u64 u80 u96 u120 u126
    have q191577 : ¬f 24 → f 32 → ¬f 48 → f 56 → ¬f 80 → f 96 → ¬f 120 → f 126 → False := fun u24 u32 u48 u56 u80 u96 u120 u126 => q191468 u32 (fun tmp => q191576 u24 u32 u48 u56 tmp u80 u96 u120 u126) u96 u120
    have q191580 : f 32 → ¬f 48 → f 56 → ¬f 80 → f 96 → ¬f 120 → f 126 → False := fun u32 u48 u56 u80 u96 u120 u126 => q191577 (fun tmp => q1358 tmp u32 u56) u32 u48 u56 u80 u96 u120 u126
    have q191582 : f 32 → ¬f 48 → f 56 → ¬f 80 → f 96 → ¬f 120 → False := fun u32 u48 u56 u80 u96 u120 => q190042 u32 u120 (fun tmp => q191580 u32 u48 u56 u80 u96 u120 tmp)
    have q191584 : f 32 → ¬f 48 → ¬f 80 → f 96 → ¬f 120 → False := fun u32 u48 u80 u96 u120 => q17318 (fun tmp => q191582 u32 u48 tmp u80 u96 u120) u120
    have q191585 : f 32 → ¬f 48 → f 96 → ¬f 120 → False := fun u32 u48 u96 u120 => q191584 u32 u48 (fun tmp => q4885 tmp u96) u96 u120
    have q191671 : f 22 → f 54 → f 56 → ¬f 118 → f 126 → False := fun u22 u54 u56 u118 u126 => q191426 (fun tmp => q3340 u22 tmp u54 u56) u118 u126
    have q191672 : f 54 → f 56 → ¬f 86 → ¬f 118 → f 126 → False := fun u54 u56 u86 u118 u126 => q17240 (fun tmp => q191671 tmp u54 u56 u118 u126) u86
    have q191673 : f 32 → f 48 → f 54 → f 56 → ¬f 86 → f 96 → f 126 → False := fun u32 u48 u54 u56 u86 u96 u126 => q191672 u54 u56 u86 (fun tmp => q14960 u32 u48 u54 u96 tmp) u126
    have q191674 : f 32 → f 48 → f 54 → f 56 → f 94 → f 96 → f 126 → False := fun u32 u48 u54 u56 u94 u96 u126 => q191673 u32 u48 u54 u56 (fun tmp => q5517 tmp u94 u96 u126) u96 u126
    have q191675 : ¬f 24 → f 32 → f 48 → f 56 → ¬f 64 → f 94 → f 96 → ¬f 120 → f 126 → False := fun u24 u32 u48 u56 u64 u94 u96 u120 u126 => q3496 u24 (fun tmp => q191674 u32 u48 tmp u56 u94 u96 u126) u56 u64 u120
    have q191676 : ¬f 24 → f 32 → f 48 → f 56 → ¬f 64 → f 96 → ¬f 120 → f 126 → False := fun u24 u32 u48 u56 u64 u96 u120 u126 => q191448 u32 u64 (fun tmp => q191675 u24 u32 u48 u56 u64 tmp u96 u120 u126) u96 u120
    have q191681 : f 32 → f 48 → f 56 → ¬f 64 → f 96 → ¬f 120 → f 126 → False := fun u32 u48 u56 u64 u96 u120 u126 => q191676 (fun tmp => q1358 tmp u32 u56) u32 u48 u56 u64 u96 u120 u126
    have q191683 : f 32 → f 48 → f 56 → ¬f 64 → f 96 → ¬f 120 → False := fun u32 u48 u56 u64 u96 u120 => q190042 u32 u120 (fun tmp => q191681 u32 u48 u56 u64 u96 u120 tmp)
    have q191685 : f 32 → f 48 → f 56 → f 96 → ¬f 120 → False := fun u32 u48 u56 u96 u120 => q191683 u32 u48 u56 (fun tmp => q4079 u32 u48 u56 tmp) u96 u120
    have q191686 : f 32 → f 48 → f 96 → ¬f 120 → False := fun u32 u48 u96 u120 => q17318 (fun tmp => q191685 u32 u48 tmp u96 u120) u120
    have q191814 : f 32 → f 96 → ¬f 120 → False := fun u32 u96 u120 => q191585 u32 (fun tmp => q191686 u32 tmp u96 u120) u96 u120
    have q192660 : ¬f 80 → f 91 → ¬f 94 → f 96 → ¬f 128 → False := fun u80 u91 u94 u96 u128 => q5624 u80 u94 (fun tmp => q5547 u91 tmp u96) u96 u128
    have q194883 : f 19 → f 83 → f 91 → False := fun u19 u83 u91 => q149838 u83 (fun tmp => q5024 u19 u83 tmp u91)
    have q194884 : f 19 → ¬f 27 → ¬f 75 → f 91 → ¬f 95 → ¬f 123 → False := fun u19 u27 u75 u91 u95 u123 => q5400 u27 u75 (fun tmp => q194883 u19 tmp u91) u91 u95 u123
    have q194885 : f 19 → ¬f 27 → f 31 → ¬f 75 → f 91 → ¬f 123 → False := fun u19 u27 u31 u75 u91 u123 => q194884 u19 u27 u75 u91 (fun tmp => q5570 u31 u91 tmp) u123
    have q194886 : f 19 → ¬f 27 → f 31 → ¬f 75 → f 91 → f 124 → False := fun u19 u27 u31 u75 u91 u124 => q194885 u19 u27 u31 u75 u91 (fun tmp => q6802 u91 tmp u124)
    have q195398 : ¬f 2 → ¬f 3 → ¬f 15 → ¬f 23 → ¬f 27 → f 30 → f 31 → ¬f 63 → ¬f 95 → False := fun u2 u3 u15 u23 u27 u30 u31 u63 u95 => q169199 u2 u3 u15 u23 u27 (fun tmp => q1628 tmp u30 u31) u31 u63 u95
    have q195399 : ¬f 2 → ¬f 3 → ¬f 15 → ¬f 23 → ¬f 27 → f 30 → f 31 → ¬f 63 → f 87 → False := fun u2 u3 u15 u23 u27 u30 u31 u63 u87 => q195398 u2 u3 u15 u23 u27 u30 u31 u63 (fun tmp => q5573 u31 u87 tmp)
    have q195400 : ¬f 3 → f 10 → ¬f 15 → ¬f 23 → ¬f 27 → f 30 → f 31 → ¬f 63 → f 87 → False := fun u3 u10 u15 u23 u27 u30 u31 u63 u87 => q195399 (fun tmp => q540 tmp u10) u3 u15 u23 u27 u30 u31 u63 u87
    have q195401 : ¬f 3 → f 10 → f 11 → ¬f 23 → ¬f 27 → f 30 → f 31 → ¬f 63 → f 87 → False := fun u3 u10 u11 u23 u27 u30 u31 u63 u87 => q195400 u3 u10 (fun tmp => q583 u11 tmp) u23 u27 u30 u31 u63 u87
    have q195402 : f 10 → f 11 → ¬f 23 → ¬f 27 → f 30 → f 31 → ¬f 63 → f 87 → False := fun u10 u11 u23 u27 u30 u31 u63 u87 => q195401 (fun tmp => q586 tmp u11) u10 u11 u23 u27 u30 u31 u63 u87
    have q195403 : f 10 → f 11 → ¬f 23 → ¬f 28 → f 30 → f 31 → f 32 → ¬f 63 → f 87 → False := fun u10 u11 u23 u28 u30 u31 u32 u63 u87 => q195402 u10 u11 u23 (fun tmp => q187930 tmp u28 u32) u30 u31 u63 u87
    have q195404 : f 10 → f 11 → ¬f 16 → ¬f 23 → ¬f 24 → ¬f 28 → f 31 → f 32 → ¬f 63 → ¬f 64 → f 87 → ¬f 96 → False := fun u10 u11 u16 u23 u24 u28 u31 u32 u63 u64 u87 u96 => q1842 u16 u24 u28 (fun tmp => q195403 u10 u11 u23 u28 tmp u31 u32 u63 u87) u32 u64 u96
    have q195405 : f 10 → f 11 → ¬f 16 → ¬f 23 → ¬f 24 → ¬f 28 → f 32 → ¬f 63 → ¬f 64 → f 87 → ¬f 96 → False := fun u10 u11 u16 u23 u24 u28 u32 u63 u64 u87 u96 => q1843 u16 u24 u28 (fun tmp => q195404 u10 u11 u16 u23 u24 u28 tmp u32 u63 u64 u87 u96) u32 u64 u96
    have q195406 : f 11 → ¬f 16 → ¬f 23 → ¬f 24 → ¬f 28 → f 32 → ¬f 63 → ¬f 64 → f 87 → ¬f 96 → False := fun u11 u16 u23 u24 u28 u32 u63 u64 u87 u96 => q668 (fun tmp => q195405 tmp u11 u16 u23 u24 u28 u32 u63 u64 u87 u96) u16 u28
    have q195407 : ¬f 16 → ¬f 23 → ¬f 24 → ¬f 28 → f 32 → ¬f 63 → ¬f 64 → f 87 → ¬f 96 → False := fun u16 u23 u24 u28 u32 u63 u64 u87 u96 => q669 (fun tmp => q195406 tmp u16 u23 u24 u28 u32 u63 u64 u87 u96) u16 u28
    have q195408 : ¬f 16 → ¬f 23 → ¬f 24 → f 32 → ¬f 63 → ¬f 64 → f 87 → ¬f 96 → False := fun u16 u23 u24 u32 u63 u64 u87 u96 => q195407 u16 u23 u24 (fun tmp => q1593 tmp u32) u32 u63 u64 u87 u96
    have q195423 : ¬f 16 → ¬f 23 → ¬f 24 → f 32 → ¬f 63 → ¬f 64 → f 87 → ¬f 120 → False := fun u16 u23 u24 u32 u63 u64 u87 u120 => q195408 u16 u23 u24 u32 u63 u64 u87 (fun tmp => q191814 u32 tmp u120)
    have q195424 : ¬f 16 → ¬f 23 → ¬f 24 → f 32 → ¬f 64 → f 87 → ¬f 120 → False := fun u16 u23 u24 u32 u64 u87 u120 => q195423 u16 u23 u24 u32 (fun tmp => q132720 u24 tmp u64 u120) u64 u87 u120
    have q195429 : ¬f 16 → ¬f 23 → ¬f 24 → f 32 → ¬f 64 → ¬f 120 → False := fun u16 u23 u24 u32 u64 u120 => q17255 u23 (fun tmp => q195424 u16 u23 u24 u32 u64 tmp u120)
    have q195430 : ¬f 16 → ¬f 24 → f 32 → f 39 → f 55 → f 56 → ¬f 64 → ¬f 120 → False := fun u16 u24 u32 u39 u55 u56 u64 u120 => q195429 u16 (fun tmp => q3401 tmp u39 u55 u56) u24 u32 u64 u120
    have q195431 : ¬f 16 → ¬f 24 → f 32 → f 39 → f 56 → ¬f 64 → ¬f 120 → False := fun u16 u24 u32 u39 u56 u64 u120 => q3497 u24 (fun tmp => q195430 u16 u24 u32 u39 tmp u56 u64 u120) u56 u64 u120
    have q195441 : ¬f 16 → ¬f 24 → f 32 → f 56 → ¬f 64 → ¬f 120 → False := fun u16 u24 u32 u56 u64 u120 => q154068 u24 (fun tmp => q195431 u16 u24 u32 tmp u56 u64 u120) u64 u120
    have q195444 : ¬f 16 → f 32 → f 56 → ¬f 64 → ¬f 120 → False := fun u16 u32 u56 u64 u120 => q195441 u16 (fun tmp => q1358 tmp u32 u56) u32 u56 u64 u120
    have q195446 : ¬f 16 → f 32 → ¬f 64 → ¬f 120 → False := fun u16 u32 u64 u120 => q17318 (fun tmp => q195444 u16 u32 tmp u64 u120) u120
    have q195709 : f 32 → ¬f 64 → ¬f 120 → False := fun u32 u64 u120 => q195446 (fun tmp => q878 tmp u32) u32 u64 u120
    have q196288 : ¬f 38 → f 54 → f 126 → False := fun u38 u54 u126 => q191426 u38 (fun tmp => q191206 u54 tmp u126) u126
    have q196289 : ¬f 38 → f 54 → ¬f 62 → False := fun u38 u54 u62 => q17322 u62 (fun tmp => q196288 u38 u54 tmp)
    have q196290 : ¬f 38 → f 54 → f 56 → False := fun u38 u54 u56 => q196289 u38 u54 (fun tmp => q189987 u54 u56 tmp)
    have q196494 : f 19 → ¬f 27 → f 31 → ¬f 75 → f 124 → False := fun u19 u27 u31 u75 u124 => q17282 u27 (fun tmp => q194886 u19 u27 u31 u75 tmp u124)
    have q196495 : f 11 → f 19 → ¬f 27 → f 31 → f 124 → False := fun u11 u19 u27 u31 u124 => q196494 u19 u27 u31 (fun tmp => q590 u11 tmp) u124
    have q196820 : ¬f 24 → ¬f 54 → ¬f 64 → ¬f 120 → False := fun u24 u54 u64 u120 => q17318 (fun tmp => q3496 u24 u54 tmp u64 u120) u120
    have q198540 : ¬f 16 → f 26 → f 32 → False := fun u16 u26 u32 => q112234 u16 u26 (fun tmp => q1584 u26 tmp u32)
    have q199092 : ¬f 60 → ¬f 120 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False := fun u60 u120 u122 u123 u124 u128 => q6877 u60 (fun tmp => q6529 tmp u120) u122 u123 u124 u128
    have q199094 : ¬f 60 → f 91 → ¬f 120 → ¬f 122 → f 124 → ¬f 128 → False := fun u60 u91 u120 u122 u124 u128 => q199092 u60 u120 u122 (fun tmp => q6802 u91 tmp u124) u124 u128
    have q199095 : ¬f 27 → ¬f 60 → ¬f 120 → ¬f 122 → f 124 → ¬f 128 → False := fun u27 u60 u120 u122 u124 u128 => q17282 u27 (fun tmp => q199094 u60 tmp u120 u122 u124 u128)
    have q199096 : f 32 → ¬f 60 → ¬f 120 → ¬f 122 → f 124 → ¬f 128 → False := fun u32 u60 u120 u122 u124 u128 => q199095 (fun tmp => q191334 tmp u32) u60 u120 u122 u124 u128
    have q199097 : f 32 → ¬f 60 → f 90 → ¬f 120 → f 124 → f 126 → ¬f 128 → False := fun u32 u60 u90 u120 u124 u126 u128 => q199096 u32 u60 u120 (fun tmp => q6769 u90 tmp u124 u126) u124 u128
    have q199098 : ¬f 26 → f 32 → ¬f 60 → ¬f 120 → f 124 → f 126 → ¬f 128 → False := fun u26 u32 u60 u120 u124 u126 u128 => q17269 u26 (fun tmp => q199097 u32 u60 tmp u120 u124 u126 u128)
    have q199099 : ¬f 16 → f 32 → ¬f 60 → ¬f 120 → f 124 → f 126 → ¬f 128 → False := fun u16 u32 u60 u120 u124 u126 u128 => q199098 (fun tmp => q198540 u16 tmp u32) u32 u60 u120 u124 u126 u128
    have q199107 : ¬f 16 → f 32 → ¬f 60 → f 64 → ¬f 120 → f 124 → f 126 → False := fun u16 u32 u60 u64 u120 u124 u126 => q199099 u16 u32 u60 u120 u124 u126 (fun tmp => q7015 u64 u124 tmp)
    have q199108 : ¬f 16 → f 32 → f 56 → f 64 → ¬f 120 → f 124 → f 126 → False := fun u16 u32 u56 u64 u120 u124 u126 => q199107 u16 u32 (fun tmp => q4074 u32 u56 tmp u64) u64 u120 u124 u126
    have q199109 : ¬f 16 → f 32 → f 56 → ¬f 62 → f 64 → ¬f 120 → f 124 → False := fun u16 u32 u56 u62 u64 u120 u124 => q17322 u62 (fun tmp => q199108 u16 u32 u56 u64 u120 u124 tmp)
    have q199110 : ¬f 16 → f 32 → f 56 → f 64 → ¬f 120 → f 124 → False := fun u16 u32 u56 u64 u120 u124 => q199109 u16 u32 u56 (fun tmp => q4068 u32 u56 tmp u64) u64 u120 u124
    have q199118 : f 32 → f 56 → f 64 → ¬f 120 → f 124 → False := fun u32 u56 u64 u120 u124 => q199110 (fun tmp => q878 tmp u32) u32 u56 u64 u120 u124
    have q199124 : f 32 → f 56 → ¬f 120 → f 124 → False := fun u32 u56 u120 u124 => q195709 u32 (fun tmp => q199118 u32 u56 tmp u120 u124) u120
    have q199125 : f 32 → ¬f 120 → f 124 → False := fun u32 u120 u124 => q17318 (fun tmp => q199124 u32 tmp u120 u124) u120
    have q202180 : f 26 → f 32 → f 60 → ¬f 64 → ¬f 124 → False := fun u26 u32 u60 u64 u124 => q112578 u26 (fun tmp => q1585 u26 tmp u32 u60) u60 u64 u124
    have q202555 : ¬f 24 → f 56 → f 62 → ¬f 64 → ¬f 120 → False := fun u24 u56 u62 u64 u120 => q196820 u24 (fun tmp => q189987 tmp u56 u62) u64 u120
    have q202557 : f 32 → f 56 → f 62 → ¬f 64 → ¬f 120 → False := fun u32 u56 u62 u64 u120 => q202555 (fun tmp => q1358 tmp u32 u56) u56 u62 u64 u120
    have q202558 : f 32 → f 56 → f 60 → f 62 → ¬f 120 → False := fun u32 u56 u60 u62 u120 => q202557 u32 u56 u62 (fun tmp => q4074 u32 u56 u60 tmp) u120
    have q202559 : f 32 → f 56 → f 62 → ¬f 120 → ¬f 124 → False := fun u32 u56 u62 u120 u124 => q17320 (fun tmp => q202558 u32 u56 tmp u62 u120) u124
    have q202560 : f 32 → f 56 → f 62 → ¬f 120 → False := fun u32 u56 u62 u120 => q202559 u32 u56 u62 u120 (fun tmp => q199125 u32 u120 tmp)
    have q202561 : f 32 → f 62 → ¬f 120 → False := fun u32 u62 u120 => q17318 (fun tmp => q202560 u32 tmp u62 u120) u120
    have q202670 : ¬f 14 → ¬f 22 → ¬f 26 → ¬f 29 → f 30 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → ¬f 62 → ¬f 94 → False := fun u14 u22 u26 u29 u30 u50 u51 u53 u57 u62 u94 => q1724 u14 u22 u26 u29 u30 u62 u94 (fun tmp => q191190 u50 u51 u53 u57 tmp)
    have q202671 : ¬f 14 → ¬f 22 → ¬f 26 → ¬f 29 → f 30 → ¬f 50 → ¬f 51 → ¬f 53 → f 58 → f 60 → ¬f 62 → ¬f 94 → False := fun u14 u22 u26 u29 u30 u50 u51 u53 u58 u60 u62 u94 => q202670 u14 u22 u26 u29 u30 u50 u51 u53 (fun tmp => q3609 tmp u58 u60) u62 u94
    have q202672 : f 10 → ¬f 22 → ¬f 26 → ¬f 29 → f 30 → ¬f 50 → ¬f 51 → ¬f 53 → f 58 → f 60 → ¬f 62 → ¬f 94 → False := fun u10 u22 u26 u29 u30 u50 u51 u53 u58 u60 u62 u94 => q202671 (fun tmp => q537 u10 tmp) u22 u26 u29 u30 u50 u51 u53 u58 u60 u62 u94
    have q202673 : f 10 → ¬f 22 → ¬f 26 → f 30 → f 31 → ¬f 50 → ¬f 51 → ¬f 53 → f 58 → f 60 → ¬f 62 → ¬f 94 → False := fun u10 u22 u26 u30 u31 u50 u51 u53 u58 u60 u62 u94 => q202672 u10 u22 u26 (fun tmp => q1628 tmp u30 u31) u30 u50 u51 u53 u58 u60 u62 u94
    have q202674 : f 10 → ¬f 22 → ¬f 26 → ¬f 28 → f 30 → f 31 → ¬f 50 → ¬f 51 → ¬f 53 → f 60 → ¬f 62 → ¬f 64 → ¬f 94 → ¬f 124 → False := fun u10 u22 u26 u28 u30 u31 u50 u51 u53 u60 u62 u64 u94 u124 => q3789 u28 (fun tmp => q202673 u10 u22 u26 u30 u31 u50 u51 u53 tmp u60 u62 u94) u60 u64 u124
    have q202675 : ¬f 16 → ¬f 22 → ¬f 26 → ¬f 28 → f 30 → f 31 → ¬f 50 → ¬f 51 → ¬f 53 → f 60 → ¬f 62 → ¬f 64 → ¬f 94 → ¬f 124 → False := fun u16 u22 u26 u28 u30 u31 u50 u51 u53 u60 u62 u64 u94 u124 => q668 (fun tmp => q202674 tmp u22 u26 u28 u30 u31 u50 u51 u53 u60 u62 u64 u94 u124) u16 u28
    have q202676 : ¬f 16 → ¬f 22 → ¬f 24 → ¬f 26 → ¬f 28 → f 30 → f 32 → ¬f 50 → ¬f 51 → ¬f 53 → f 60 → ¬f 62 → ¬f 64 → ¬f 94 → ¬f 96 → ¬f 124 → False := fun u16 u22 u24 u26 u28 u30 u32 u50 u51 u53 u60 u62 u64 u94 u96 u124 => q1843 u16 u24 u28 (fun tmp => q202675 u16 u22 u26 u28 u30 tmp u50 u51 u53 u60 u62 u64 u94 u124) u32 u64 u96
    have q202677 : ¬f 16 → ¬f 22 → ¬f 24 → ¬f 26 → ¬f 28 → f 32 → ¬f 50 → ¬f 51 → ¬f 53 → f 60 → ¬f 62 → ¬f 64 → ¬f 94 → ¬f 96 → ¬f 124 → False := fun u16 u22 u24 u26 u28 u32 u50 u51 u53 u60 u62 u64 u94 u96 u124 => q1842 u16 u24 u28 (fun tmp => q202676 u16 u22 u24 u26 u28 tmp u32 u50 u51 u53 u60 u62 u64 u94 u96 u124) u32 u64 u96
    have q202683 : ¬f 22 → ¬f 24 → ¬f 26 → ¬f 28 → f 32 → ¬f 50 → ¬f 51 → ¬f 53 → f 60 → ¬f 62 → ¬f 64 → ¬f 94 → ¬f 96 → ¬f 124 → False := fun u22 u24 u26 u28 u32 u50 u51 u53 u60 u62 u64 u94 u96 u124 => q202677 (fun tmp => q878 tmp u32) u22 u24 u26 u28 u32 u50 u51 u53 u60 u62 u64 u94 u96 u124
    have q202684 : ¬f 22 → ¬f 24 → ¬f 26 → ¬f 28 → f 32 → ¬f 50 → ¬f 51 → ¬f 53 → f 60 → ¬f 62 → ¬f 64 → f 86 → f 90 → ¬f 96 → ¬f 124 → f 126 → False := fun u22 u24 u26 u28 u32 u50 u51 u53 u60 u62 u64 u86 u90 u96 u124 u126 => q202683 u22 u24 u26 u28 u32 u50 u51 u53 u60 u62 u64 (fun tmp => q5523 u86 u90 tmp u126) u96 u124
    have q202685 : ¬f 22 → ¬f 24 → ¬f 26 → ¬f 28 → f 32 → ¬f 50 → ¬f 51 → ¬f 53 → f 60 → ¬f 62 → ¬f 64 → f 86 → ¬f 96 → ¬f 124 → f 126 → False := fun u22 u24 u26 u28 u32 u50 u51 u53 u60 u62 u64 u86 u96 u124 u126 => q17269 u26 (fun tmp => q202684 u22 u24 u26 u28 u32 u50 u51 u53 u60 u62 u64 u86 tmp u96 u124 u126)
    have q202686 : ¬f 22 → ¬f 24 → ¬f 28 → f 32 → ¬f 50 → ¬f 51 → ¬f 53 → f 60 → ¬f 62 → ¬f 64 → f 86 → ¬f 96 → ¬f 124 → f 126 → False := fun u22 u24 u28 u32 u50 u51 u53 u60 u62 u64 u86 u96 u124 u126 => q202685 u22 u24 (fun tmp => q202180 tmp u32 u60 u64 u124) u28 u32 u50 u51 u53 u60 u62 u64 u86 u96 u124 u126
    have q202688 : ¬f 22 → ¬f 24 → ¬f 28 → f 32 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 62 → ¬f 64 → f 86 → ¬f 96 → ¬f 124 → f 126 → False := fun u22 u24 u28 u32 u50 u51 u53 u62 u64 u86 u96 u124 u126 => q17320 (fun tmp => q202686 u22 u24 u28 u32 u50 u51 u53 tmp u62 u64 u86 u96 u124 u126) u124
    have q202692 : ¬f 22 → ¬f 24 → ¬f 28 → f 32 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 62 → ¬f 64 → f 86 → ¬f 96 → ¬f 124 → False := fun u22 u24 u28 u32 u50 u51 u53 u62 u64 u86 u96 u124 => q17322 u62 (fun tmp => q202688 u22 u24 u28 u32 u50 u51 u53 u62 u64 u86 u96 u124 tmp)
    have q202693 : ¬f 22 → ¬f 24 → ¬f 28 → f 32 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 62 → ¬f 64 → ¬f 96 → ¬f 124 → False := fun u22 u24 u28 u32 u50 u51 u53 u62 u64 u96 u124 => q17240 u22 (fun tmp => q202692 u22 u24 u28 u32 u50 u51 u53 u62 u64 tmp u96 u124)
    have q202707 : ¬f 22 → ¬f 24 → ¬f 28 → f 32 → f 39 → ¬f 50 → ¬f 53 → f 55 → f 56 → ¬f 62 → ¬f 64 → ¬f 96 → ¬f 124 → False := fun u22 u24 u28 u32 u39 u50 u53 u55 u56 u62 u64 u96 u124 => q202693 u22 u24 u28 u32 u50 (fun tmp => q3395 u39 tmp u55 u56) u53 u62 u64 u96 u124
    have q202708 : ¬f 22 → ¬f 24 → ¬f 28 → f 32 → f 38 → f 39 → ¬f 53 → f 54 → f 55 → f 56 → ¬f 62 → ¬f 64 → ¬f 96 → ¬f 124 → False := fun u22 u24 u28 u32 u38 u39 u53 u54 u55 u56 u62 u64 u96 u124 => q202707 u22 u24 u28 u32 u39 (fun tmp => q3334 u38 tmp u54 u56) u53 u55 u56 u62 u64 u96 u124
    have q202709 : ¬f 24 → ¬f 28 → f 32 → f 38 → f 39 → ¬f 53 → f 54 → f 55 → f 56 → ¬f 62 → ¬f 64 → ¬f 96 → ¬f 124 → False := fun u24 u28 u32 u38 u39 u53 u54 u55 u56 u62 u64 u96 u124 => q202708 (fun tmp => q3340 tmp u38 u54 u56) u24 u28 u32 u38 u39 u53 u54 u55 u56 u62 u64 u96 u124
    have q202710 : ¬f 24 → ¬f 28 → f 32 → f 39 → ¬f 53 → f 54 → f 55 → f 56 → ¬f 62 → ¬f 64 → ¬f 96 → ¬f 124 → False := fun u24 u28 u32 u39 u53 u54 u55 u56 u62 u64 u96 u124 => q196290 (fun tmp => q202709 u24 u28 u32 tmp u39 u53 u54 u55 u56 u62 u64 u96 u124) u54 u56
    have q202711 : ¬f 24 → ¬f 28 → f 32 → f 39 → f 54 → f 55 → f 56 → ¬f 62 → ¬f 64 → ¬f 96 → ¬f 120 → ¬f 124 → False := fun u24 u28 u32 u39 u54 u55 u56 u62 u64 u96 u120 u124 => q202710 u24 u28 u32 u39 (fun tmp => q112562 u24 tmp u56 u64 u120) u54 u55 u56 u62 u64 u96 u124
    have q202712 : ¬f 24 → ¬f 28 → f 32 → f 39 → f 54 → f 56 → ¬f 62 → ¬f 64 → ¬f 96 → ¬f 120 → ¬f 124 → False := fun u24 u28 u32 u39 u54 u56 u62 u64 u96 u120 u124 => q3497 u24 (fun tmp => q202711 u24 u28 u32 u39 u54 tmp u56 u62 u64 u96 u120 u124) u56 u64 u120
    have q202713 : ¬f 24 → ¬f 28 → f 32 → f 39 → f 56 → ¬f 62 → ¬f 64 → ¬f 96 → ¬f 120 → ¬f 124 → False := fun u24 u28 u32 u39 u56 u62 u64 u96 u120 u124 => q3496 u24 (fun tmp => q202712 u24 u28 u32 u39 tmp u56 u62 u64 u96 u120 u124) u56 u64 u120
    have q202714 : ¬f 24 → ¬f 28 → f 32 → f 56 → ¬f 62 → ¬f 64 → ¬f 96 → ¬f 120 → ¬f 124 → False := fun u24 u28 u32 u56 u62 u64 u96 u120 u124 => q154068 u24 (fun tmp => q202713 u24 u28 u32 tmp u56 u62 u64 u96 u120 u124) u64 u120
    have q202718 : ¬f 24 → ¬f 28 → f 32 → f 56 → ¬f 64 → ¬f 96 → ¬f 120 → ¬f 124 → False := fun u24 u28 u32 u56 u64 u96 u120 u124 => q202714 u24 u28 u32 u56 (fun tmp => q202561 u32 tmp u120) u64 u96 u120 u124
    have q202719 : ¬f 24 → f 32 → f 56 → f 60 → ¬f 64 → ¬f 96 → ¬f 120 → ¬f 124 → False := fun u24 u32 u56 u60 u64 u96 u120 u124 => q202718 u24 (fun tmp => q1594 tmp u32 u60) u32 u56 u64 u96 u120 u124
    have q202727 : f 32 → f 56 → f 60 → ¬f 64 → ¬f 96 → ¬f 120 → ¬f 124 → False := fun u32 u56 u60 u64 u96 u120 u124 => q202719 (fun tmp => q1358 tmp u32 u56) u32 u56 u60 u64 u96 u120 u124
    have q202728 : f 32 → f 56 → f 60 → ¬f 64 → ¬f 120 → ¬f 124 → False := fun u32 u56 u60 u64 u120 u124 => q202727 u32 u56 u60 u64 (fun tmp => q191814 u32 tmp u120) u120 u124
    have q202729 : f 32 → f 56 → f 60 → ¬f 120 → ¬f 124 → False := fun u32 u56 u60 u120 u124 => q202728 u32 u56 u60 (fun tmp => q4074 u32 u56 u60 tmp) u120 u124
    have q202730 : f 32 → f 56 → ¬f 120 → ¬f 124 → False := fun u32 u56 u120 u124 => q17320 (fun tmp => q202729 u32 u56 tmp u120 u124) u124
    have q202731 : f 32 → f 56 → ¬f 120 → False := fun u32 u56 u120 => q202730 u32 u56 u120 (fun tmp => q199125 u32 u120 tmp)
    have q202732 : f 32 → ¬f 120 → False := fun u32 u120 => q17318 (fun tmp => q202731 u32 tmp u120) u120
    have q206451 : c 10 5 → ¬c 13 5 → False := fun u755 u785 => q18262 u755 (fun tmp => q190553 tmp u785)
    have q206452 : ¬f 29 → ¬f 93 → c 10 5 → ¬c 15 6 → False := fun u29 u93 u755 u806 => q206451 u755 (fun tmp => q190658 u29 u93 tmp u806)
    have q223826 : f 60 → f 62 → ¬f 64 → ¬f 124 → False := fun u60 u62 u64 u124 => q108270 (fun tmp => q1599 tmp u60) u60 u62 u64 u124
    have q225333 : f 26 → f 60 → ¬f 64 → ¬f 124 → False := fun u26 u60 u64 u124 => q153854 u26 (fun tmp => q3629 u26 tmp u60) u60 u64 u124
    have q231283 : f 18 → f 82 → ¬f 86 → False := fun u18 u82 u86 => q17240 (fun tmp => q988 u18 tmp u82) u86
    have q231284 : f 18 → f 82 → f 90 → False := fun u18 u82 u90 => q231283 u18 u82 (fun tmp => q4976 u18 u82 tmp u90)
    have q245585 : ¬f 28 → f 56 → f 60 → f 62 → ¬f 124 → False := fun u28 u56 u60 u62 u124 => q108270 u28 u60 u62 (fun tmp => q4063 u56 u60 u62 tmp) u124
    have q248257 : f 27 → f 60 → ¬f 64 → ¬f 124 → False := fun u27 u60 u64 u124 => q112732 u27 (fun tmp => q1580 u27 tmp u60) u60 u64 u124
    have q260452 : ¬f 11 → f 15 → ¬f 28 → False := fun u11 u15 u28 => q669 u11 (fun tmp => q858 u15 tmp) u28
    have q260453 : f 15 → ¬f 28 → False := fun u15 u28 => q260452 (fun tmp => q583 tmp u15) u15 u28
    have q261332 : f 14 → ¬f 16 → ¬f 28 → False := fun u14 u16 u28 => q668 (fun tmp => q537 tmp u14) u16 u28
    have q261333 : f 14 → ¬f 28 → False := fun u14 u28 => q261332 u14 (fun tmp => q868 u14 tmp) u28
    have q275330 : f 23 → f 27 → False := fun u23 u27 => q116514 u23 u27 (fun tmp => q1577 u27 tmp)
    have q304229 : f 15 → ¬f 93 → c 10 5 → ¬c 15 6 → False := fun u15 u93 u755 u806 => q206452 (fun tmp => q709 u15 tmp) u93 u755 u806
    have q304230 : f 15 → ¬f 93 → c 8 4 → ¬c 15 6 → False := fun u15 u93 u734 u806 => q190532 u734 (fun tmp => q304229 u15 u93 tmp u806)
    have q304231 : ¬f 79 → ¬f 93 → c 6 4 → c 8 4 → ¬c 8 5 → ¬c 15 6 → False := fun u79 u93 u714 u734 u735 u806 => q190681 (fun tmp => q304230 tmp u93 u734 u806) u79 u714 u735
    have q304232 : ¬f 79 → ¬f 93 → c 6 4 → ¬c 8 5 → ¬c 15 6 → False := fun u79 u93 u714 u735 u806 => q190523 u714 (fun tmp => q304231 u79 u93 u714 tmp u735 u806)
    have q304233 : ¬f 79 → ¬f 93 → c 6 4 → ¬c 10 6 → ¬c 15 6 → False := fun u79 u93 u714 u756 u806 => q304232 u79 u93 u714 (fun tmp => q190535 tmp u756) u806
    have q304234 : ¬f 79 → ¬f 93 → c 6 4 → ¬c 12 6 → ¬c 15 6 → False := fun u79 u93 u714 u776 u806 => q304233 u79 u93 u714 (fun tmp => q190543 tmp u776) u806
    have q304235 : ¬f 79 → ¬f 93 → c 6 4 → ¬c 13 6 → ¬c 15 6 → False := fun u79 u93 u714 u786 u806 => q304234 u79 u93 u714 (fun tmp => q18306 tmp u786) u806
    have q304236 : ¬f 79 → ¬f 93 → c 6 4 → ¬c 15 6 → False := fun u79 u93 u714 u806 => q304235 u79 u93 u714 (fun tmp => q190566 tmp u806) u806
    have q304323 : c 10 6 → ¬c 13 6 → False := fun u756 u786 => q190543 u756 (fun tmp => q18306 tmp u786)
    have q304324 : c 8 5 → ¬c 13 6 → False := fun u735 u786 => q190535 u735 (fun tmp => q304323 tmp u786)
    have q304325 : ¬f 29 → ¬f 93 → c 8 5 → False := fun u29 u93 u735 => q304324 u735 (fun tmp => q190659 u29 u93 tmp)
    have q304326 : ¬f 15 → ¬f 29 → ¬f 79 → ¬f 93 → c 6 4 → False := fun u15 u29 u79 u93 u714 => q190681 u15 u79 u714 (fun tmp => q304325 u29 u93 tmp)
    have q304353 : f 15 → ¬f 93 → c 8 5 → False := fun u15 u93 u735 => q304325 (fun tmp => q709 u15 tmp) u93 u735
    have q304354 : ¬f 14 → f 15 → ¬f 78 → ¬f 93 → c 6 4 → False := fun u14 u15 u78 u93 u714 => q190678 u14 u78 u714 (fun tmp => q304353 u15 u93 tmp)
    have q304355 : ¬f 14 → ¬f 78 → ¬f 79 → ¬f 93 → c 6 4 → False := fun u14 u78 u79 u93 u714 => q190683 u14 (fun tmp => q304354 u14 tmp u78 u93 u714) u78 u79 u714
    have q304362 : f 14 → ¬f 29 → ¬f 79 → ¬f 93 → c 6 4 → False := fun u14 u29 u79 u93 u714 => q304326 (fun tmp => q690 u14 tmp) u29 u79 u93 u714
    have q304363 : f 14 → ¬f 79 → ¬f 93 → c 6 4 → False := fun u14 u79 u93 u714 => q304362 u14 (fun tmp => q699 u14 tmp) u79 u93 u714
    have q304364 : ¬f 78 → ¬f 79 → ¬f 93 → c 6 4 → False := fun u78 u79 u93 u714 => q304355 (fun tmp => q304363 tmp u79 u93 u714) u78 u79 u93 u714
    have q304365 : ¬f 78 → ¬f 93 → f 109 → c 6 4 → False := fun u78 u93 u109 u714 => q304364 u78 (fun tmp => q4740 tmp u109) u93 u714
    have q304366 : ¬f 93 → f 109 → c 6 4 → False := fun u93 u109 u714 => q304365 (fun tmp => q4730 tmp u109) u93 u109 u714
    have q304367 : f 109 → c 6 4 → False := fun u109 u714 => q304366 (fun tmp => q4750 tmp u109) u109 u714
    have q334399 : ¬f 56 → f 86 → f 87 → ¬f 104 → f 120 → f 126 → False := fun u56 u86 u87 u104 u120 u126 => q112377 u56 u86 u104 (fun tmp => q6632 u87 tmp u120) u120 u126
    have q337110 : ¬f 32 → ¬f 80 → f 87 → f 96 → f 120 → False := fun u32 u80 u87 u96 u120 => q100949 u32 u80 (fun tmp => q5550 u87 tmp u96) u96 u120
    have q411438 : f 51 → c 27 9 → False := fun u51 u929 => q190726 (fun tmp => q2974 u51 tmp) u929
    have q411439 : ¬f 50 → f 51 → ¬f 53 → c 24 7 → False := fun u50 u51 u53 u897 => q190718 u50 u53 u897 (fun tmp => q411438 u51 tmp)
    have q420208 : f 23 → f 27 → f 60 → False := fun u23 u27 u60 => q116514 u23 u27 (fun tmp => q1578 u27 tmp u60)
    have q506324 : ¬f 80 → f 91 → ¬f 94 → f 96 → f 126 → False := fun u80 u91 u94 u96 u126 => q192660 u80 u91 u94 u96 (fun tmp => q7010 u96 u126 tmp)
    have q509167 : ¬f 32 → ¬f 80 → f 91 → f 96 → f 120 → False := fun u32 u80 u91 u96 u120 => q115129 u32 u80 (fun tmp => q5547 u91 tmp u96) u120
    have q509168 : ¬f 32 → f 91 → f 96 → f 120 → False := fun u32 u91 u96 u120 => q509167 u32 (fun tmp => q4885 tmp u96) u91 u96 u120
    have q509169 : ¬f 32 → f 91 → f 120 → False := fun u32 u91 u120 => q17294 u32 (fun tmp => q509168 u32 u91 tmp u120)
    have q510805 : ¬f 50 → ¬f 53 → c 24 7 → False := fun u50 u53 u897 => q190721 u50 (fun tmp => q411439 u50 tmp u53 u897) u53 u897
    have q510806 : ¬f 53 → c 24 7 → c 25 7 → False := fun u53 u897 u907 => q510805 (fun tmp => q112816 tmp u907) u53 u897
    have q510807 : ¬f 53 → c 24 7 → False := fun u53 u897 => q18560 u897 (fun tmp => q510806 u53 u897 tmp)
    have q511540 : f 27 → ¬f 87 → False := fun u27 u87 => q17255 (fun tmp => q275330 tmp u27) u87
    have q511620 : ¬f 87 → ¬f 91 → False := fun u87 u91 => q17282 (fun tmp => q511540 tmp u87) u91
    have q511621 : ¬f 87 → f 95 → f 96 → False := fun u87 u95 u96 => q511620 u87 (fun tmp => q5547 tmp u95 u96)
    have q511625 : f 95 → f 96 → False := fun u95 u96 => q511621 (fun tmp => q5550 tmp u95 u96) u95 u96
    have q513991 : f 16 → ¬f 32 → ¬f 95 → f 96 → ¬f 128 → False := fun u16 u32 u95 u96 u128 => q5619 u32 (fun tmp => q452 u16 tmp) u95 u96 u128
    have q513992 : f 16 → ¬f 32 → f 96 → ¬f 128 → False := fun u16 u32 u96 u128 => q513991 u16 u32 (fun tmp => q511625 tmp u96) u96 u128
    have q514016 : f 16 → ¬f 32 → f 96 → False := fun u16 u32 u96 => q513992 u16 u32 u96 (fun tmp => q7019 u96 tmp)
    have q514026 : f 16 → f 96 → ¬f 120 → False := fun u16 u96 u120 => q514016 u16 (fun tmp => q191814 tmp u96 u120) u96
    have q514223 : f 16 → ¬f 80 → ¬f 95 → f 96 → f 120 → False := fun u16 u80 u95 u96 u120 => q100949 (fun tmp => q878 u16 tmp) u80 u95 u96 u120
    have q514228 : f 16 → ¬f 80 → ¬f 95 → f 96 → False := fun u16 u80 u95 u96 => q514026 u16 u96 (fun tmp => q514223 u16 u80 u95 u96 tmp)
    have q514232 : f 16 → ¬f 95 → f 96 → False := fun u16 u95 u96 => q514228 u16 (fun tmp => q452 u16 tmp) u95 u96
    have q514233 : f 16 → f 96 → False := fun u16 u96 => q514232 u16 (fun tmp => q511625 tmp u96) u96
    have q515257 : ¬f 32 → ¬f 80 → f 87 → f 96 → ¬f 128 → False := fun u32 u80 u87 u96 u128 => q5619 u32 u80 (fun tmp => q5550 u87 tmp u96) u96 u128
    have q520400 : f 32 → f 60 → f 62 → ¬f 64 → ¬f 124 → False := fun u32 u60 u62 u64 u124 => q108270 (fun tmp => q1596 tmp u32 u60) u60 u62 u64 u124
    have q520401 : f 32 → f 62 → ¬f 64 → ¬f 124 → False := fun u32 u62 u64 u124 => q17320 (fun tmp => q520400 u32 tmp u62 u64 u124) u124
    have q524281 : f 23 → ¬f 91 → False := fun u23 u91 => q17282 (fun tmp => q275330 u23 tmp) u91
    have q524282 : ¬f 87 → ¬f 91 → False := fun u87 u91 => q17255 (fun tmp => q524281 tmp u91) u87
    have q524283 : ¬f 87 → f 95 → f 96 → False := fun u87 u95 u96 => q524282 u87 (fun tmp => q5547 tmp u95 u96)
    have q524284 : ¬f 80 → ¬f 94 → f 95 → f 96 → f 120 → False := fun u80 u94 u95 u96 u120 => q524283 (fun tmp => q119140 u80 tmp u94 u96 u120) u95 u96
    have q524285 : ¬f 80 → ¬f 94 → f 96 → f 120 → ¬f 128 → False := fun u80 u94 u96 u120 u128 => q5624 u80 u94 (fun tmp => q524284 u80 u94 tmp u96 u120) u96 u128
    have q524287 : ¬f 80 → ¬f 94 → f 96 → f 120 → False := fun u80 u94 u96 u120 => q524285 u80 u94 u96 u120 (fun tmp => q7017 u96 u120 tmp)
    have q531088 : ¬f 14 → f 93 → c 6 4 → ¬c 8 5 → False := fun u14 u93 u714 u735 => q190678 u14 (fun tmp => q4729 tmp u93) u714 u735
    have q531089 : ¬f 14 → ¬f 79 → c 6 4 → ¬c 8 5 → ¬c 15 6 → False := fun u14 u79 u714 u735 u806 => q304236 u79 (fun tmp => q531088 u14 tmp u714 u735) u714 u806
    have q531090 : ¬f 14 → ¬f 79 → c 6 4 → ¬c 10 6 → ¬c 15 6 → False := fun u14 u79 u714 u756 u806 => q531089 u14 u79 u714 (fun tmp => q190535 tmp u756) u806
    have q531091 : ¬f 14 → ¬f 79 → c 6 4 → ¬c 12 6 → ¬c 15 6 → False := fun u14 u79 u714 u776 u806 => q531090 u14 u79 u714 (fun tmp => q190543 tmp u776) u806
    have q531092 : ¬f 14 → ¬f 79 → c 6 4 → ¬c 13 6 → ¬c 15 6 → False := fun u14 u79 u714 u786 u806 => q531091 u14 u79 u714 (fun tmp => q18306 tmp u786) u806
    have q531093 : ¬f 14 → ¬f 79 → c 6 4 → ¬c 15 6 → False := fun u14 u79 u714 u806 => q531092 u14 u79 u714 (fun tmp => q190566 tmp u806) u806
    have q550515 : ¬f 50 → ¬f 51 → ¬f 57 → c 24 7 → False := fun u50 u51 u57 u897 => q190714 u50 u51 u897 (fun tmp => q190726 u57 tmp)
    have q550516 : ¬f 50 → ¬f 51 → f 53 → c 24 7 → False := fun u50 u51 u53 u897 => q550515 u50 u51 (fun tmp => q2980 u53 tmp) u897
    have q550517 : ¬f 50 → f 53 → c 24 7 → False := fun u50 u53 u897 => q550516 u50 (fun tmp => q2971 tmp u53) u53 u897
    have q550767 : ¬f 29 → f 79 → c 10 5 → ¬c 15 6 → False := fun u29 u79 u755 u806 => q206452 u29 (fun tmp => q4739 u79 tmp) u755 u806
    have q550768 : f 14 → f 79 → c 10 5 → ¬c 15 6 → False := fun u14 u79 u755 u806 => q550767 (fun tmp => q699 u14 tmp) u79 u755 u806
    have q550769 : f 14 → f 79 → c 8 4 → ¬c 15 6 → False := fun u14 u79 u734 u806 => q190532 u734 (fun tmp => q550768 u14 u79 tmp u806)
    have q550770 : f 14 → ¬f 15 → c 6 4 → c 8 4 → ¬c 8 5 → ¬c 15 6 → False := fun u14 u15 u714 u734 u735 u806 => q190681 u15 (fun tmp => q550769 u14 tmp u734 u806) u714 u735
    have q550771 : ¬f 15 → ¬f 78 → c 6 4 → c 8 4 → ¬c 8 5 → ¬c 15 6 → False := fun u15 u78 u714 u734 u735 u806 => q190678 (fun tmp => q550770 tmp u15 u714 u734 u735 u806) u78 u714 u735
    have q550772 : ¬f 15 → ¬f 78 → c 6 4 → ¬c 8 5 → ¬c 15 6 → False := fun u15 u78 u714 u735 u806 => q190523 u714 (fun tmp => q550771 u15 u78 u714 tmp u735 u806)
    have q550773 : ¬f 15 → ¬f 78 → c 6 4 → ¬c 10 6 → ¬c 15 6 → False := fun u15 u78 u714 u756 u806 => q550772 u15 u78 u714 (fun tmp => q190535 tmp u756) u806
    have q550774 : ¬f 15 → ¬f 78 → c 6 4 → ¬c 12 6 → ¬c 15 6 → False := fun u15 u78 u714 u776 u806 => q550773 u15 u78 u714 (fun tmp => q190543 tmp u776) u806
    have q550775 : ¬f 15 → ¬f 78 → c 6 4 → ¬c 13 6 → ¬c 15 6 → False := fun u15 u78 u714 u786 u806 => q550774 u15 u78 u714 (fun tmp => q18306 tmp u786) u806
    have q550776 : ¬f 15 → ¬f 78 → c 6 4 → ¬c 15 6 → False := fun u15 u78 u714 u806 => q550775 u15 u78 u714 (fun tmp => q190566 tmp u806) u806
    have q585836 : f 60 → ¬f 64 → ¬f 91 → ¬f 124 → False := fun u60 u64 u91 u124 => q17282 (fun tmp => q248257 tmp u60 u64 u124) u91
    have q585839 : f 60 → ¬f 64 → f 95 → f 96 → ¬f 124 → False := fun u60 u64 u95 u96 u124 => q585836 u60 u64 (fun tmp => q5547 tmp u95 u96) u124
    have q585840 : ¬f 32 → f 60 → ¬f 64 → ¬f 80 → f 96 → f 120 → ¬f 124 → False := fun u32 u60 u64 u80 u96 u120 u124 => q100949 u32 u80 (fun tmp => q585839 u60 u64 tmp u96 u124) u96 u120
    have q585843 : ¬f 32 → f 60 → ¬f 64 → f 96 → f 120 → ¬f 124 → False := fun u32 u60 u64 u96 u120 u124 => q585840 u32 u60 u64 (fun tmp => q4885 tmp u96) u96 u120 u124
    have q585844 : ¬f 32 → f 60 → ¬f 64 → f 120 → ¬f 124 → False := fun u32 u60 u64 u120 u124 => q17294 u32 (fun tmp => q585843 u32 u60 u64 tmp u120 u124)
    have q585849 : ¬f 32 → ¬f 64 → f 120 → ¬f 124 → False := fun u32 u64 u120 u124 => q17320 (fun tmp => q585844 u32 tmp u64 u120 u124) u124
    have q585856 : ¬f 32 → ¬f 56 → ¬f 64 → ¬f 124 → False := fun u32 u56 u64 u124 => q17318 u56 (fun tmp => q585849 u32 u64 tmp u124)
    have q586131 : f 32 → ¬f 64 → ¬f 124 → ¬f 126 → False := fun u32 u64 u124 u126 => q17322 (fun tmp => q520401 u32 tmp u64 u124) u126
    have q586151 : ¬f 56 → ¬f 64 → ¬f 124 → ¬f 126 → False := fun u56 u64 u124 u126 => q585856 (fun tmp => q586131 tmp u64 u124 u126) u56 u64 u124
    have q586168 : f 60 → ¬f 64 → ¬f 91 → ¬f 124 → False := fun u60 u64 u91 u124 => q17282 (fun tmp => q248257 tmp u60 u64 u124) u91
    have q586170 : f 60 → ¬f 64 → ¬f 80 → ¬f 94 → f 96 → ¬f 124 → f 126 → False := fun u60 u64 u80 u94 u96 u124 u126 => q586168 u60 u64 (fun tmp => q506324 u80 tmp u94 u96 u126) u124
    have q586171 : f 60 → ¬f 64 → ¬f 80 → f 90 → f 96 → ¬f 124 → f 126 → False := fun u60 u64 u80 u90 u96 u124 u126 => q586170 u60 u64 u80 (fun tmp => q5514 u90 tmp u96 u126) u96 u124 u126
    have q586173 : f 60 → ¬f 64 → f 90 → f 96 → ¬f 124 → f 126 → False := fun u60 u64 u90 u96 u124 u126 => q586171 u60 u64 (fun tmp => q4885 tmp u96) u90 u96 u124 u126
    have q586179 : ¬f 26 → f 60 → ¬f 64 → f 96 → ¬f 124 → f 126 → False := fun u26 u60 u64 u96 u124 u126 => q17269 u26 (fun tmp => q586173 u60 u64 tmp u96 u124 u126)
    have q586180 : f 32 → f 60 → ¬f 64 → f 96 → ¬f 124 → f 126 → False := fun u32 u60 u64 u96 u124 u126 => q586179 (fun tmp => q202180 tmp u32 u60 u64 u124) u60 u64 u96 u124 u126
    have q586181 : ¬f 56 → f 60 → ¬f 64 → f 96 → ¬f 124 → f 126 → False := fun u56 u60 u64 u96 u124 u126 => q585856 (fun tmp => q586180 tmp u60 u64 u96 u124 u126) u56 u64 u124
    have q586187 : ¬f 56 → ¬f 64 → f 96 → ¬f 124 → f 126 → False := fun u56 u64 u96 u124 u126 => q17320 (fun tmp => q586181 u56 tmp u64 u96 u124 u126) u124
    have q586190 : ¬f 56 → ¬f 64 → f 96 → ¬f 124 → False := fun u56 u64 u96 u124 => q586151 u56 u64 u124 (fun tmp => q586187 u56 u64 u96 u124 tmp)
    have q586248 : ¬f 24 → ¬f 28 → f 82 → f 90 → False := fun u24 u28 u82 u90 => q1126 (fun tmp => q231284 tmp u82 u90) u24 u28
    have q586253 : ¬f 24 → ¬f 26 → ¬f 28 → ¬f 74 → f 90 → ¬f 94 → ¬f 122 → False := fun u24 u26 u28 u74 u90 u94 u122 => q5354 u26 u74 (fun tmp => q586248 u24 u28 tmp u90) u90 u94 u122
    have q586255 : f 10 → ¬f 24 → ¬f 26 → ¬f 28 → f 90 → ¬f 94 → ¬f 122 → False := fun u10 u24 u26 u28 u90 u94 u122 => q586253 u24 u26 u28 (fun tmp => q544 u10 tmp) u90 u94 u122
    have q586258 : ¬f 16 → ¬f 24 → ¬f 26 → ¬f 28 → f 90 → ¬f 94 → ¬f 122 → False := fun u16 u24 u26 u28 u90 u94 u122 => q668 (fun tmp => q586255 tmp u24 u26 u28 u90 u94 u122) u16 u28
    have q586269 : ¬f 16 → ¬f 24 → ¬f 26 → ¬f 28 → ¬f 94 → ¬f 122 → False := fun u16 u24 u26 u28 u94 u122 => q17269 u26 (fun tmp => q586258 u16 u24 u26 u28 tmp u94 u122)
    have q586309 : ¬f 16 → ¬f 24 → ¬f 26 → ¬f 28 → f 30 → f 90 → ¬f 122 → f 126 → False := fun u16 u24 u26 u28 u30 u90 u122 u126 => q586269 u16 u24 u26 u28 (fun tmp => q5527 u30 u90 tmp u126) u122
    have q586319 : ¬f 24 → ¬f 26 → ¬f 28 → f 30 → f 32 → f 90 → ¬f 122 → f 126 → False := fun u24 u26 u28 u30 u32 u90 u122 u126 => q586309 (fun tmp => q878 tmp u32) u24 u26 u28 u30 u90 u122 u126
    have q586325 : ¬f 24 → ¬f 26 → ¬f 28 → f 30 → f 32 → f 60 → ¬f 64 → f 90 → f 126 → False := fun u24 u26 u28 u30 u32 u60 u64 u90 u126 => q586319 u24 u26 u28 u30 u32 u90 (fun tmp => q100899 u28 u60 u64 u90 tmp u126) u126
    have q586326 : ¬f 24 → ¬f 26 → f 30 → f 32 → f 60 → ¬f 64 → f 90 → f 126 → False := fun u24 u26 u30 u32 u60 u64 u90 u126 => q586325 u24 u26 (fun tmp => q1596 tmp u32 u60) u30 u32 u60 u64 u90 u126
    have q586327 : ¬f 24 → ¬f 26 → f 30 → f 32 → f 60 → ¬f 64 → f 126 → False := fun u24 u26 u30 u32 u60 u64 u126 => q17269 u26 (fun tmp => q586326 u24 u26 u30 u32 u60 u64 tmp u126)
    have q586328 : ¬f 24 → f 30 → f 32 → f 60 → ¬f 64 → ¬f 124 → f 126 → False := fun u24 u30 u32 u60 u64 u124 u126 => q586327 u24 (fun tmp => q202180 tmp u32 u60 u64 u124) u30 u32 u60 u64 u126
    have q586329 : ¬f 24 → f 30 → ¬f 56 → f 60 → ¬f 64 → ¬f 124 → f 126 → False := fun u24 u30 u56 u60 u64 u124 u126 => q585856 (fun tmp => q586328 u24 u30 tmp u60 u64 u124 u126) u56 u64 u124
    have q586334 : ¬f 24 → f 30 → ¬f 56 → ¬f 64 → ¬f 124 → f 126 → False := fun u24 u30 u56 u64 u124 u126 => q17320 (fun tmp => q586329 u24 u30 u56 tmp u64 u124 u126) u124
    have q586338 : ¬f 24 → f 30 → ¬f 56 → ¬f 64 → ¬f 124 → False := fun u24 u30 u56 u64 u124 => q586151 u56 u64 u124 (fun tmp => q586334 u24 u30 u56 u64 u124 tmp)
    have q586360 : ¬f 16 → ¬f 24 → ¬f 28 → f 32 → ¬f 56 → ¬f 64 → ¬f 96 → ¬f 124 → False := fun u16 u24 u28 u32 u56 u64 u96 u124 => q1842 u16 u24 u28 (fun tmp => q586338 u24 tmp u56 u64 u124) u32 u64 u96
    have q586369 : ¬f 24 → ¬f 28 → f 32 → ¬f 56 → ¬f 64 → ¬f 96 → ¬f 124 → False := fun u24 u28 u32 u56 u64 u96 u124 => q586360 (fun tmp => q878 tmp u32) u24 u28 u32 u56 u64 u96 u124
    have q586373 : ¬f 24 → ¬f 28 → f 32 → ¬f 56 → ¬f 64 → ¬f 124 → False := fun u24 u28 u32 u56 u64 u124 => q586369 u24 u28 u32 u56 u64 (fun tmp => q586190 u56 u64 tmp u124) u124
    have q586385 : ¬f 24 → f 32 → ¬f 56 → f 60 → ¬f 64 → ¬f 124 → False := fun u24 u32 u56 u60 u64 u124 => q586373 u24 (fun tmp => q1596 tmp u32 u60) u32 u56 u64 u124
    have q586386 : ¬f 24 → ¬f 56 → f 60 → ¬f 64 → ¬f 124 → False := fun u24 u56 u60 u64 u124 => q585856 (fun tmp => q586385 u24 tmp u56 u60 u64 u124) u56 u64 u124
    have q586389 : ¬f 24 → ¬f 56 → ¬f 64 → ¬f 124 → False := fun u24 u56 u64 u124 => q17320 (fun tmp => q586386 u24 u56 tmp u64 u124) u124
    have q586423 : ¬f 23 → ¬f 56 → f 86 → ¬f 104 → f 120 → f 126 → False := fun u23 u56 u86 u104 u120 u126 => q17255 u23 (fun tmp => q334399 u56 u86 tmp u104 u120 u126)
    have q586424 : ¬f 22 → ¬f 23 → ¬f 56 → ¬f 104 → f 120 → f 126 → False := fun u22 u23 u56 u104 u120 u126 => q17240 u22 (fun tmp => q586423 u23 u56 tmp u104 u120 u126)
    have q586425 : ¬f 22 → f 24 → f 32 → ¬f 56 → ¬f 104 → f 120 → f 126 → False := fun u22 u24 u32 u56 u104 u120 u126 => q586424 u22 (fun tmp => q1336 tmp u24 u32) u56 u104 u120 u126
    have q586426 : f 24 → f 32 → ¬f 56 → ¬f 104 → f 120 → f 126 → False := fun u24 u32 u56 u104 u120 u126 => q586425 (fun tmp => q1346 tmp u24 u32) u24 u32 u56 u104 u120 u126
    have q586427 : f 32 → ¬f 56 → ¬f 64 → ¬f 104 → f 120 → ¬f 124 → f 126 → False := fun u32 u56 u64 u104 u120 u124 u126 => q586389 (fun tmp => q586426 tmp u32 u56 u104 u120 u126) u56 u64 u124
    have q586430 : f 32 → ¬f 56 → ¬f 64 → f 120 → ¬f 124 → f 126 → False := fun u32 u56 u64 u120 u124 u126 => q586427 u32 u56 u64 (fun tmp => q5987 tmp u120) u120 u124 u126
    have q586431 : f 32 → ¬f 56 → ¬f 64 → ¬f 124 → f 126 → False := fun u32 u56 u64 u124 u126 => q17318 u56 (fun tmp => q586430 u32 u56 u64 tmp u124 u126)
    have q586433 : ¬f 56 → ¬f 64 → ¬f 124 → f 126 → False := fun u56 u64 u124 u126 => q585856 (fun tmp => q586431 tmp u56 u64 u124 u126) u56 u64 u124
    have q586434 : ¬f 56 → ¬f 64 → ¬f 124 → False := fun u56 u64 u124 => q586151 u56 u64 u124 (fun tmp => q586433 u56 u64 u124 tmp)
    have q586575 : f 60 → ¬f 64 → ¬f 91 → ¬f 124 → False := fun u60 u64 u91 u124 => q17282 (fun tmp => q248257 tmp u60 u64 u124) u91
    have q586579 : f 60 → ¬f 64 → f 95 → f 96 → ¬f 124 → False := fun u60 u64 u95 u96 u124 => q586575 u60 u64 (fun tmp => q5547 tmp u95 u96) u124
    have q586581 : ¬f 32 → f 60 → ¬f 64 → ¬f 80 → f 96 → f 120 → ¬f 124 → False := fun u32 u60 u64 u80 u96 u120 u124 => q100949 u32 u80 (fun tmp => q586579 u60 u64 tmp u96 u124) u96 u120
    have q586584 : ¬f 32 → f 60 → ¬f 64 → f 96 → f 120 → ¬f 124 → False := fun u32 u60 u64 u96 u120 u124 => q586581 u32 u60 u64 (fun tmp => q4885 tmp u96) u96 u120 u124
    have q586585 : ¬f 32 → f 60 → ¬f 64 → f 120 → ¬f 124 → False := fun u32 u60 u64 u120 u124 => q17294 u32 (fun tmp => q586584 u32 u60 u64 tmp u120 u124)
    have q586592 : ¬f 32 → ¬f 64 → f 120 → ¬f 124 → False := fun u32 u64 u120 u124 => q17320 (fun tmp => q586585 u32 tmp u64 u120 u124) u124
    have q586654 : f 32 → ¬f 64 → ¬f 124 → ¬f 126 → False := fun u32 u64 u124 u126 => q17322 (fun tmp => q520401 u32 tmp u64 u124) u126
    have q586672 : ¬f 64 → f 120 → ¬f 124 → ¬f 126 → False := fun u64 u120 u124 u126 => q586592 (fun tmp => q586654 tmp u64 u124 u126) u64 u120 u124
    have q586686 : f 59 → f 60 → ¬f 80 → ¬f 94 → f 96 → ¬f 128 → False := fun u59 u60 u80 u94 u96 u128 => q5624 u80 u94 (fun tmp => q112344 u59 u60 tmp u96) u96 u128
    have q586688 : f 59 → f 60 → ¬f 80 → f 90 → f 96 → f 126 → ¬f 128 → False := fun u59 u60 u80 u90 u96 u126 u128 => q586686 u59 u60 u80 (fun tmp => q5514 u90 tmp u96 u126) u96 u128
    have q586690 : f 59 → f 60 → f 90 → f 96 → f 126 → ¬f 128 → False := fun u59 u60 u90 u96 u126 u128 => q586688 u59 u60 (fun tmp => q4885 tmp u96) u90 u96 u126 u128
    have q586696 : f 59 → f 60 → f 90 → f 96 → f 120 → f 126 → False := fun u59 u60 u90 u96 u120 u126 => q586690 u59 u60 u90 u96 u126 (fun tmp => q7016 u120 tmp)
    have q586774 : f 82 → ¬f 86 → f 90 → False := fun u82 u86 u90 => q4987 (fun tmp => q231284 tmp u82 u90) u82 u86
    have q586791 : ¬f 16 → ¬f 28 → f 74 → False := fun u16 u28 u74 => q668 (fun tmp => q544 tmp u74) u16 u28
    have q586792 : ¬f 16 → ¬f 26 → ¬f 28 → ¬f 82 → f 90 → ¬f 94 → ¬f 122 → False := fun u16 u26 u28 u82 u90 u94 u122 => q5354 u26 (fun tmp => q586791 u16 u28 tmp) u82 u90 u94 u122
    have q586793 : ¬f 16 → ¬f 26 → ¬f 28 → ¬f 86 → f 90 → ¬f 94 → ¬f 122 → False := fun u16 u26 u28 u86 u90 u94 u122 => q586792 u16 u26 u28 (fun tmp => q586774 tmp u86 u90) u90 u94 u122
    have q586805 : ¬f 26 → ¬f 28 → f 32 → ¬f 86 → f 90 → ¬f 94 → ¬f 122 → False := fun u26 u28 u32 u86 u90 u94 u122 => q586793 (fun tmp => q878 tmp u32) u26 u28 u86 u90 u94 u122
    have q586809 : ¬f 26 → ¬f 28 → f 32 → f 60 → ¬f 64 → ¬f 86 → f 90 → ¬f 94 → f 126 → False := fun u26 u28 u32 u60 u64 u86 u90 u94 u126 => q586805 u26 u28 u32 u86 u90 u94 (fun tmp => q100899 u28 u60 u64 u90 tmp u126)
    have q586810 : ¬f 26 → ¬f 28 → f 32 → f 60 → ¬f 64 → ¬f 86 → ¬f 94 → f 126 → False := fun u26 u28 u32 u60 u64 u86 u94 u126 => q17269 u26 (fun tmp => q586809 u26 u28 u32 u60 u64 u86 tmp u94 u126)
    have q586811 : ¬f 28 → f 32 → f 60 → ¬f 64 → ¬f 86 → ¬f 94 → ¬f 124 → f 126 → False := fun u28 u32 u60 u64 u86 u94 u124 u126 => q586810 (fun tmp => q202180 tmp u32 u60 u64 u124) u28 u32 u60 u64 u86 u94 u126
    have q586813 : ¬f 28 → f 32 → f 60 → ¬f 64 → ¬f 86 → ¬f 94 → f 120 → ¬f 124 → False := fun u28 u32 u60 u64 u86 u94 u120 u124 => q586672 u64 u120 u124 (fun tmp => q586811 u28 u32 u60 u64 u86 u94 u124 tmp)
    have q586820 : f 32 → f 60 → ¬f 64 → ¬f 86 → ¬f 94 → f 120 → ¬f 124 → False := fun u32 u60 u64 u86 u94 u120 u124 => q586813 (fun tmp => q1596 tmp u32 u60) u32 u60 u64 u86 u94 u120 u124
    have q586821 : f 60 → ¬f 64 → ¬f 86 → ¬f 94 → f 120 → ¬f 124 → False := fun u60 u64 u86 u94 u120 u124 => q586592 (fun tmp => q586820 tmp u60 u64 u86 u94 u120 u124) u64 u120 u124
    have q586825 : ¬f 64 → ¬f 86 → ¬f 94 → f 120 → ¬f 124 → False := fun u64 u86 u94 u120 u124 => q17320 (fun tmp => q586821 tmp u64 u86 u94 u120 u124) u124
    have q586849 : ¬f 24 → ¬f 28 → f 82 → f 90 → False := fun u24 u28 u82 u90 => q1126 (fun tmp => q231284 tmp u82 u90) u24 u28
    have q586850 : ¬f 24 → ¬f 26 → ¬f 28 → ¬f 74 → f 90 → ¬f 94 → ¬f 122 → False := fun u24 u26 u28 u74 u90 u94 u122 => q5354 u26 u74 (fun tmp => q586849 u24 u28 tmp u90) u90 u94 u122
    have q586851 : ¬f 24 → ¬f 26 → ¬f 28 → ¬f 78 → f 90 → ¬f 94 → ¬f 106 → ¬f 122 → False := fun u24 u26 u28 u78 u90 u94 u106 u122 => q586850 u24 u26 u28 (fun tmp => q94936 tmp u78 u106) u90 u94 u122
    have q586854 : ¬f 24 → ¬f 26 → ¬f 28 → ¬f 78 → f 90 → ¬f 94 → f 110 → ¬f 122 → f 126 → False := fun u24 u26 u28 u78 u90 u94 u110 u122 u126 => q586851 u24 u26 u28 u78 u90 u94 (fun tmp => q6241 tmp u110 u126) u122
    have q586855 : ¬f 24 → ¬f 26 → ¬f 28 → f 90 → ¬f 94 → f 110 → ¬f 122 → f 126 → False := fun u24 u26 u28 u90 u94 u110 u122 u126 => q586854 u24 u26 u28 (fun tmp => q6247 tmp u110 u126) u90 u94 u110 u122 u126
    have q586856 : ¬f 24 → ¬f 26 → ¬f 28 → ¬f 62 → f 90 → ¬f 94 → ¬f 118 → ¬f 122 → f 126 → ¬f 128 → False := fun u24 u26 u28 u62 u90 u94 u118 u122 u126 u128 => q6958 u62 u94 (fun tmp => q586855 u24 u26 u28 u90 u94 tmp u122 u126) u118 u122 u126 u128
    have q586858 : ¬f 24 → ¬f 26 → ¬f 28 → ¬f 62 → f 86 → f 90 → ¬f 94 → f 120 → ¬f 122 → f 126 → ¬f 128 → False := fun u24 u26 u28 u62 u86 u90 u94 u120 u122 u126 u128 => q586856 u24 u26 u28 u62 u90 u94 (fun tmp => q6599 u86 tmp u120 u126) u122 u126 u128
    have q586859 : ¬f 24 → ¬f 26 → ¬f 28 → ¬f 62 → ¬f 64 → f 90 → ¬f 94 → f 120 → ¬f 122 → ¬f 124 → f 126 → ¬f 128 → False := fun u24 u26 u28 u62 u64 u90 u94 u120 u122 u124 u126 u128 => q586825 u64 (fun tmp => q586858 u24 u26 u28 u62 tmp u90 u94 u120 u122 u126 u128) u94 u120 u124
    have q586866 : ¬f 24 → ¬f 26 → ¬f 28 → ¬f 62 → ¬f 64 → f 90 → ¬f 94 → f 120 → ¬f 122 → ¬f 124 → f 126 → False := fun u24 u26 u28 u62 u64 u90 u94 u120 u122 u124 u126 => q586859 u24 u26 u28 u62 u64 u90 u94 u120 u122 u124 u126 (fun tmp => q7016 u120 tmp)
    have q586868 : ¬f 26 → ¬f 28 → f 32 → f 56 → ¬f 62 → ¬f 64 → f 90 → ¬f 94 → f 120 → ¬f 122 → ¬f 124 → f 126 → False := fun u26 u28 u32 u56 u62 u64 u90 u94 u120 u122 u124 u126 => q586866 (fun tmp => q1358 tmp u32 u56) u26 u28 u62 u64 u90 u94 u120 u122 u124 u126
    have q586869 : ¬f 26 → ¬f 28 → f 32 → f 56 → f 60 → ¬f 64 → f 90 → ¬f 94 → f 120 → ¬f 122 → ¬f 124 → f 126 → False := fun u26 u28 u32 u56 u60 u64 u90 u94 u120 u122 u124 u126 => q586868 u26 u28 u32 u56 (fun tmp => q245585 u28 u56 u60 tmp u124) u64 u90 u94 u120 u122 u124 u126
    have q586870 : ¬f 26 → ¬f 28 → f 32 → f 56 → f 60 → ¬f 64 → f 90 → ¬f 94 → f 120 → ¬f 124 → f 126 → False := fun u26 u28 u32 u56 u60 u64 u90 u94 u120 u124 u126 => q586869 u26 u28 u32 u56 u60 u64 u90 u94 u120 (fun tmp => q100899 u28 u60 u64 u90 tmp u126) u124 u126
    have q586873 : ¬f 26 → f 32 → f 56 → f 60 → ¬f 64 → f 90 → ¬f 94 → f 120 → ¬f 124 → f 126 → False := fun u26 u32 u56 u60 u64 u90 u94 u120 u124 u126 => q586870 u26 (fun tmp => q1596 tmp u32 u60) u32 u56 u60 u64 u90 u94 u120 u124 u126
    have q586874 : ¬f 26 → f 32 → f 56 → f 60 → ¬f 64 → f 90 → ¬f 94 → f 120 → ¬f 124 → False := fun u26 u32 u56 u60 u64 u90 u94 u120 u124 => q586672 u64 u120 u124 (fun tmp => q586873 u26 u32 u56 u60 u64 u90 u94 u120 u124 tmp)
    have q586875 : ¬f 26 → f 32 → f 56 → f 60 → ¬f 64 → ¬f 94 → f 120 → ¬f 124 → False := fun u26 u32 u56 u60 u64 u94 u120 u124 => q17269 u26 (fun tmp => q586874 u26 u32 u56 u60 u64 tmp u94 u120 u124)
    have q586876 : f 32 → f 56 → f 60 → ¬f 64 → ¬f 94 → f 120 → ¬f 124 → False := fun u32 u56 u60 u64 u94 u120 u124 => q586875 (fun tmp => q202180 tmp u32 u60 u64 u124) u32 u56 u60 u64 u94 u120 u124
    have q586883 : f 56 → f 60 → ¬f 64 → ¬f 94 → f 120 → ¬f 124 → False := fun u56 u60 u64 u94 u120 u124 => q586592 (fun tmp => q586876 tmp u56 u60 u64 u94 u120 u124) u64 u120 u124
    have q586884 : f 60 → ¬f 64 → ¬f 94 → f 120 → ¬f 124 → False := fun u60 u64 u94 u120 u124 => q586434 (fun tmp => q586883 tmp u60 u64 u94 u120 u124) u64 u124
    have q586886 : ¬f 64 → ¬f 94 → f 120 → ¬f 124 → False := fun u64 u94 u120 u124 => q17320 (fun tmp => q586884 tmp u64 u94 u120 u124) u124
    have q586902 : ¬f 16 → ¬f 24 → ¬f 28 → f 32 → ¬f 64 → f 90 → f 94 → ¬f 96 → f 126 → False := fun u16 u24 u28 u32 u64 u90 u94 u96 u126 => q1842 u16 u24 u28 (fun tmp => q5527 tmp u90 u94 u126) u32 u64 u96
    have q586908 : ¬f 24 → ¬f 28 → f 32 → ¬f 64 → f 90 → f 94 → ¬f 96 → f 126 → False := fun u24 u28 u32 u64 u90 u94 u96 u126 => q586902 (fun tmp => q878 tmp u32) u24 u28 u32 u64 u90 u94 u96 u126
    have q586909 : ¬f 24 → f 32 → f 60 → ¬f 64 → f 90 → f 94 → ¬f 96 → f 126 → False := fun u24 u32 u60 u64 u90 u94 u96 u126 => q586908 u24 (fun tmp => q1596 tmp u32 u60) u32 u64 u90 u94 u96 u126
    have q586912 : f 32 → f 56 → f 60 → ¬f 64 → f 90 → f 94 → ¬f 96 → f 126 → False := fun u32 u56 u60 u64 u90 u94 u96 u126 => q586909 (fun tmp => q1358 tmp u32 u56) u32 u60 u64 u90 u94 u96 u126
    have q586915 : f 32 → f 56 → f 60 → ¬f 64 → f 90 → ¬f 96 → f 120 → ¬f 124 → f 126 → False := fun u32 u56 u60 u64 u90 u96 u120 u124 u126 => q586886 u64 (fun tmp => q586912 u32 u56 u60 u64 u90 tmp u96 u126) u120 u124
    have q586916 : f 32 → f 56 → f 59 → f 60 → ¬f 64 → f 90 → f 120 → ¬f 124 → f 126 → False := fun u32 u56 u59 u60 u64 u90 u120 u124 u126 => q586915 u32 u56 u60 u64 u90 (fun tmp => q586696 u59 u60 u90 tmp u120 u126) u120 u124 u126
    have q586918 : ¬f 28 → f 32 → f 56 → f 60 → ¬f 64 → f 90 → f 120 → ¬f 124 → f 126 → False := fun u28 u32 u56 u60 u64 u90 u120 u124 u126 => q3790 u28 (fun tmp => q586916 u32 u56 tmp u60 u64 u90 u120 u124 u126) u60 u64 u124
    have q586922 : f 32 → f 56 → f 60 → ¬f 64 → f 90 → f 120 → ¬f 124 → f 126 → False := fun u32 u56 u60 u64 u90 u120 u124 u126 => q586918 (fun tmp => q1596 tmp u32 u60) u32 u56 u60 u64 u90 u120 u124 u126
    have q586923 : ¬f 26 → f 32 → f 56 → f 60 → ¬f 64 → f 120 → ¬f 124 → f 126 → False := fun u26 u32 u56 u60 u64 u120 u124 u126 => q17269 u26 (fun tmp => q586922 u32 u56 u60 u64 tmp u120 u124 u126)
    have q586924 : f 32 → f 56 → f 60 → ¬f 64 → f 120 → ¬f 124 → f 126 → False := fun u32 u56 u60 u64 u120 u124 u126 => q586923 (fun tmp => q202180 tmp u32 u60 u64 u124) u32 u56 u60 u64 u120 u124 u126
    have q586925 : f 56 → f 60 → ¬f 64 → f 120 → ¬f 124 → f 126 → False := fun u56 u60 u64 u120 u124 u126 => q586592 (fun tmp => q586924 tmp u56 u60 u64 u120 u124 u126) u64 u120 u124
    have q586932 : f 60 → ¬f 64 → f 120 → ¬f 124 → f 126 → False := fun u60 u64 u120 u124 u126 => q586434 (fun tmp => q586925 tmp u60 u64 u120 u124 u126) u64 u124
    have q586933 : ¬f 64 → f 120 → ¬f 124 → f 126 → False := fun u64 u120 u124 u126 => q17320 (fun tmp => q586932 tmp u64 u120 u124 u126) u124
    have q586935 : ¬f 64 → f 120 → ¬f 124 → False := fun u64 u120 u124 => q586672 u64 u120 u124 (fun tmp => q586933 u64 u120 u124 tmp)
    have q586994 : f 62 → ¬f 64 → ¬f 124 → False := fun u62 u64 u124 => q17320 (fun tmp => q223826 tmp u62 u64 u124) u124
    have q587010 : ¬f 32 → f 90 → f 126 → False := fun u32 u90 u126 => q17294 u32 (fun tmp => q75819 u32 u90 tmp u126)
    have q587149 : f 90 → ¬f 120 → f 126 → False := fun u90 u120 u126 => q587010 (fun tmp => q202732 tmp u120) u90 u126
    have q587151 : ¬f 62 → f 90 → ¬f 120 → False := fun u62 u90 u120 => q17322 u62 (fun tmp => q587149 u90 u120 tmp)
    have q587152 : ¬f 64 → f 90 → ¬f 120 → ¬f 124 → False := fun u64 u90 u120 u124 => q587151 (fun tmp => q586994 tmp u64 u124) u90 u120
    have q587153 : ¬f 26 → ¬f 64 → ¬f 120 → ¬f 124 → False := fun u26 u64 u120 u124 => q17269 u26 (fun tmp => q587152 u64 tmp u120 u124)
    have q587154 : f 60 → ¬f 64 → ¬f 120 → ¬f 124 → False := fun u60 u64 u120 u124 => q587153 (fun tmp => q225333 tmp u60 u64 u124) u64 u120 u124
    have q587174 : ¬f 64 → ¬f 120 → ¬f 124 → False := fun u64 u120 u124 => q17320 (fun tmp => q587154 tmp u64 u120 u124) u124
    have q587176 : ¬f 64 → ¬f 124 → False := fun u64 u124 => q587174 u64 (fun tmp => q586935 u64 tmp u124) u124
    have q589219 : ¬f 11 → ¬f 16 → f 27 → False := fun u11 u16 u27 => q669 u11 u16 (fun tmp => q1577 u27 tmp)
    have q589227 : ¬f 16 → f 27 → False := fun u16 u27 => q589219 (fun tmp => q588 tmp u27) u16 u27
    have q589230 : ¬f 16 → ¬f 91 → False := fun u16 u91 => q17282 (fun tmp => q589227 u16 tmp) u91
    have q589232 : ¬f 16 → ¬f 32 → ¬f 80 → f 96 → f 124 → False := fun u16 u32 u80 u96 u124 => q589230 u16 (fun tmp => q148462 u32 u80 tmp u96 u124)
    have q589234 : ¬f 16 → ¬f 32 → f 96 → f 124 → False := fun u16 u32 u96 u124 => q589232 u16 u32 (fun tmp => q4885 tmp u96) u96 u124
    have q589249 : ¬f 32 → f 96 → f 124 → False := fun u32 u96 u124 => q589234 (fun tmp => q514233 tmp u96) u32 u96 u124
    have q589257 : ¬f 32 → ¬f 64 → f 96 → False := fun u32 u64 u96 => q587176 u64 (fun tmp => q589249 u32 u96 tmp)
    have q589259 : ¬f 32 → ¬f 64 → False := fun u32 u64 => q17294 u32 (fun tmp => q589257 u32 u64 tmp)
    have q589333 : f 23 → f 27 → False := fun u23 u27 => q116514 u23 u27 (fun tmp => q1577 u27 tmp)
    have q589334 : f 27 → ¬f 87 → False := fun u27 u87 => q17255 (fun tmp => q589333 tmp u27) u87
    have q589335 : ¬f 87 → ¬f 91 → False := fun u87 u91 => q17282 (fun tmp => q589334 tmp u87) u91
    have q590427 : ¬f 24 → ¬f 28 → f 83 → f 91 → False := fun u24 u28 u83 u91 => q149838 u83 (fun tmp => q150237 u24 u28 u83 tmp u91)
    have q590428 : ¬f 24 → ¬f 27 → ¬f 28 → ¬f 75 → f 91 → ¬f 95 → ¬f 123 → False := fun u24 u27 u28 u75 u91 u95 u123 => q5400 u27 u75 (fun tmp => q590427 u24 u28 tmp u91) u91 u95 u123
    have q590429 : ¬f 24 → ¬f 27 → ¬f 28 → ¬f 75 → f 91 → ¬f 95 → f 124 → False := fun u24 u27 u28 u75 u91 u95 u124 => q590428 u24 u27 u28 u75 u91 u95 (fun tmp => q6802 u91 tmp u124)
    have q590430 : ¬f 24 → ¬f 27 → ¬f 28 → f 32 → ¬f 75 → f 91 → f 94 → f 96 → f 124 → False := fun u24 u27 u28 u32 u75 u91 u94 u96 u124 => q590429 u24 u27 u28 u75 u91 (fun tmp => q5587 u32 u94 tmp u96) u124
    have q590431 : f 11 → ¬f 24 → ¬f 27 → ¬f 28 → f 32 → f 91 → f 94 → f 96 → f 124 → False := fun u11 u24 u27 u28 u32 u91 u94 u96 u124 => q590430 u24 u27 u28 u32 (fun tmp => q590 u11 tmp) u91 u94 u96 u124
    have q590432 : f 11 → ¬f 24 → ¬f 27 → ¬f 28 → f 32 → f 94 → f 96 → f 124 → False := fun u11 u24 u27 u28 u32 u94 u96 u124 => q17282 u27 (fun tmp => q590431 u11 u24 u27 u28 u32 tmp u94 u96 u124)
    have q590433 : f 11 → ¬f 24 → ¬f 27 → ¬f 28 → f 32 → ¬f 80 → f 96 → f 120 → f 124 → False := fun u11 u24 u27 u28 u32 u80 u96 u120 u124 => q524287 u80 (fun tmp => q590432 u11 u24 u27 u28 u32 tmp u96 u124) u96 u120
    have q590434 : ¬f 16 → ¬f 24 → ¬f 27 → ¬f 28 → f 32 → ¬f 80 → f 96 → f 120 → f 124 → False := fun u16 u24 u27 u28 u32 u80 u96 u120 u124 => q669 (fun tmp => q590433 tmp u24 u27 u28 u32 u80 u96 u120 u124) u16 u28
    have q590435 : ¬f 16 → ¬f 24 → ¬f 28 → f 32 → ¬f 80 → f 96 → f 120 → f 124 → False := fun u16 u24 u28 u32 u80 u96 u120 u124 => q590434 u16 u24 (fun tmp => q191334 tmp u32) u28 u32 u80 u96 u120 u124
    have q590440 : ¬f 16 → ¬f 24 → f 32 → ¬f 80 → f 96 → f 120 → f 124 → False := fun u16 u24 u32 u80 u96 u120 u124 => q590435 u16 u24 (fun tmp => q1593 tmp u32) u32 u80 u96 u120 u124
    have q590441 : ¬f 16 → f 32 → ¬f 80 → f 96 → f 120 → f 124 → False := fun u16 u32 u80 u96 u120 u124 => q590440 u16 (fun tmp => q1352 tmp u32) u32 u80 u96 u120 u124
    have q590447 : ¬f 16 → f 32 → f 96 → f 120 → f 124 → False := fun u16 u32 u96 u120 u124 => q590441 u16 u32 (fun tmp => q4885 tmp u96) u96 u120 u124
    have q590449 : f 32 → f 96 → f 120 → f 124 → False := fun u32 u96 u120 u124 => q590447 (fun tmp => q878 tmp u32) u32 u96 u120 u124
    have q590457 : f 32 → f 96 → f 124 → False := fun u32 u96 u124 => q199125 u32 (fun tmp => q590449 u32 u96 tmp u124) u124
    have q590458 : ¬f 64 → f 96 → f 124 → False := fun u64 u96 u124 => q589259 (fun tmp => q590457 tmp u96 u124) u64
    have q590459 : ¬f 64 → f 96 → False := fun u64 u96 => q587176 u64 (fun tmp => q590458 u64 u96 tmp)
    have q590638 : ¬f 16 → f 19 → ¬f 27 → ¬f 28 → f 31 → f 124 → False := fun u16 u19 u27 u28 u31 u124 => q669 (fun tmp => q196495 tmp u19 u27 u31 u124) u16 u28
    have q590639 : ¬f 16 → f 19 → ¬f 28 → f 31 → f 32 → f 124 → False := fun u16 u19 u28 u31 u32 u124 => q590638 u16 u19 (fun tmp => q191334 tmp u32) u28 u31 u124
    have q590640 : ¬f 16 → f 19 → ¬f 24 → ¬f 28 → f 32 → ¬f 64 → ¬f 96 → f 124 → False := fun u16 u19 u24 u28 u32 u64 u96 u124 => q1843 u16 u24 u28 (fun tmp => q590639 u16 u19 u28 tmp u32 u124) u32 u64 u96
    have q590644 : ¬f 16 → ¬f 24 → ¬f 28 → f 32 → ¬f 64 → ¬f 96 → f 124 → False := fun u16 u24 u28 u32 u64 u96 u124 => q1127 (fun tmp => q590640 u16 tmp u24 u28 u32 u64 u96 u124) u24 u28
    have q590647 : ¬f 16 → ¬f 24 → f 32 → ¬f 64 → ¬f 96 → f 124 → False := fun u16 u24 u32 u64 u96 u124 => q590644 u16 u24 (fun tmp => q1593 tmp u32) u32 u64 u96 u124
    have q590648 : ¬f 16 → f 32 → ¬f 64 → ¬f 96 → f 124 → False := fun u16 u32 u64 u96 u124 => q590647 u16 (fun tmp => q1352 tmp u32) u32 u64 u96 u124
    have q590654 : ¬f 16 → f 32 → ¬f 64 → f 124 → False := fun u16 u32 u64 u124 => q590648 u16 u32 u64 (fun tmp => q590459 u64 tmp) u124
    have q590661 : f 32 → ¬f 64 → f 124 → False := fun u32 u64 u124 => q590654 (fun tmp => q878 tmp u32) u32 u64 u124
    have q590662 : ¬f 64 → f 124 → False := fun u64 u124 => q589259 (fun tmp => q590661 tmp u64 u124) u64
    have q590668 : ¬f 64 → False := fun u64 => q587176 u64 (fun tmp => q590662 u64 tmp)
    have q596229 : f 53 → c 24 7 → c 25 7 → False := fun u53 u897 u907 => q550517 (fun tmp => q112816 tmp u907) u53 u897
    have q596230 : c 24 7 → c 25 7 → False := fun u897 u907 => q510807 (fun tmp => q596229 tmp u897 u907) u897
    have q596231 : c 24 7 → False := fun u897 => q18560 u897 (fun tmp => q596230 u897 tmp)
    have q596392 : f 27 → f 60 → ¬f 87 → False := fun u27 u60 u87 => q17255 (fun tmp => q420208 tmp u27 u60) u87
    have q596393 : f 60 → ¬f 87 → ¬f 91 → False := fun u60 u87 u91 => q17282 (fun tmp => q596392 tmp u60 u87) u91
    have q596395 : ¬f 32 → f 60 → ¬f 80 → ¬f 91 → f 96 → f 120 → False := fun u32 u60 u80 u91 u96 u120 => q596393 u60 (fun tmp => q337110 u32 u80 tmp u96 u120) u91
    have q596396 : ¬f 32 → f 60 → ¬f 80 → f 96 → f 120 → False := fun u32 u60 u80 u96 u120 => q596395 u32 u60 u80 (fun tmp => q509169 u32 tmp u120) u96 u120
    have q596398 : ¬f 32 → ¬f 80 → f 96 → f 120 → ¬f 124 → False := fun u32 u80 u96 u120 u124 => q17320 (fun tmp => q596396 u32 tmp u80 u96 u120) u124
    have q596408 : ¬f 32 → f 96 → f 120 → ¬f 124 → False := fun u32 u96 u120 u124 => q596398 u32 (fun tmp => q4885 tmp u96) u96 u120 u124
    have q596410 : ¬f 32 → f 120 → ¬f 124 → False := fun u32 u120 u124 => q17294 u32 (fun tmp => q596408 u32 tmp u120 u124)
    have q597007 : ¬f 2 → f 11 → ¬c 6 4 → False := fun u2 u11 u714 => q190330 u2 (fun tmp => q586 tmp u11) u714
    have q597008 : ¬f 2 → f 11 → ¬f 14 → ¬f 15 → ¬f 78 → ¬f 79 → False := fun u2 u11 u14 u15 u78 u79 => q597007 u2 u11 (fun tmp => q190683 u14 u15 u78 u79 tmp)
    have q597009 : ¬f 2 → f 11 → ¬f 14 → ¬f 28 → ¬f 78 → ¬f 79 → False := fun u2 u11 u14 u28 u78 u79 => q597008 u2 u11 u14 (fun tmp => q260453 tmp u28) u78 u79
    have q597010 : f 10 → f 11 → ¬f 14 → ¬f 28 → ¬f 78 → ¬f 79 → False := fun u10 u11 u14 u28 u78 u79 => q597009 (fun tmp => q540 tmp u10) u11 u14 u28 u78 u79
    have q597011 : f 10 → ¬f 14 → ¬f 16 → ¬f 28 → ¬f 78 → ¬f 79 → False := fun u10 u14 u16 u28 u78 u79 => q669 (fun tmp => q597010 u10 tmp u14 u28 u78 u79) u16 u28
    have q597012 : ¬f 14 → ¬f 16 → ¬f 28 → ¬f 78 → ¬f 79 → f 80 → False := fun u14 u16 u28 u78 u79 u80 => q113872 (fun tmp => q597011 tmp u14 u16 u28 u78 u79) u28 u80
    have q597013 : ¬f 16 → ¬f 28 → ¬f 78 → ¬f 79 → f 80 → False := fun u16 u28 u78 u79 u80 => q597012 (fun tmp => q261333 tmp u28) u16 u28 u78 u79 u80
    have q597035 : ¬f 16 → ¬f 28 → ¬f 78 → f 80 → False := fun u16 u28 u78 u80 => q597013 u16 u28 u78 (fun tmp => q4864 tmp u80) u80
    have q597036 : ¬f 16 → ¬f 28 → f 80 → False := fun u16 u28 u80 => q597035 u16 u28 (fun tmp => q4874 tmp u80) u80
    have q597080 : f 29 → ¬f 109 → c 21 6 → ¬c 23 7 → False := fun u29 u109 u866 u887 => q190646 (fun tmp => q720 u29 tmp) u109 u866 u887
    have q597081 : ¬f 93 → ¬f 109 → c 13 6 → c 21 6 → ¬c 23 7 → False := fun u93 u109 u786 u866 u887 => q190659 (fun tmp => q597080 tmp u109 u866 u887) u93 u786
    have q597082 : ¬f 93 → ¬f 109 → c 13 6 → c 19 6 → ¬c 23 7 → False := fun u93 u109 u786 u846 u887 => q190593 u846 (fun tmp => q597081 u93 u109 u786 tmp u887)
    have q597083 : ¬f 93 → ¬f 109 → c 12 6 → c 19 6 → ¬c 23 7 → False := fun u93 u109 u776 u846 u887 => q18306 u776 (fun tmp => q597082 u93 u109 tmp u846 u887)
    have q597084 : ¬f 93 → ¬f 109 → c 12 6 → c 17 6 → ¬c 23 7 → False := fun u93 u109 u776 u826 u887 => q190584 u826 (fun tmp => q597083 u93 u109 u776 tmp u887)
    have q597085 : ¬f 93 → ¬f 109 → c 10 6 → c 17 6 → ¬c 23 7 → False := fun u93 u109 u756 u826 u887 => q190543 u756 (fun tmp => q597084 u93 u109 tmp u826 u887)
    have q597086 : ¬f 93 → ¬f 109 → c 10 6 → c 15 6 → ¬c 23 7 → False := fun u93 u109 u756 u806 u887 => q190575 u806 (fun tmp => q597085 u93 u109 u756 tmp u887)
    have q597087 : ¬f 93 → ¬f 109 → c 8 5 → c 15 6 → ¬c 23 7 → False := fun u93 u109 u735 u806 u887 => q190535 u735 (fun tmp => q597086 u93 u109 tmp u806 u887)
    have q597088 : f 78 → ¬f 109 → c 8 5 → c 15 6 → ¬c 23 7 → False := fun u78 u109 u735 u806 u887 => q597087 (fun tmp => q4729 u78 tmp) u109 u735 u806 u887
    have q597089 : ¬f 14 → f 78 → ¬f 79 → ¬f 109 → c 6 4 → c 8 5 → ¬c 23 7 → False := fun u14 u78 u79 u109 u714 u735 u887 => q531093 u14 u79 u714 (fun tmp => q597088 u78 u109 u735 tmp u887)
    have q597090 : ¬f 14 → ¬f 15 → f 78 → ¬f 79 → ¬f 109 → c 6 4 → ¬c 23 7 → False := fun u14 u15 u78 u79 u109 u714 u887 => q190681 u15 u79 u714 (fun tmp => q597089 u14 u78 u79 u109 u714 tmp u887)
    have q597091 : ¬f 14 → ¬f 15 → ¬f 79 → ¬f 109 → c 6 4 → ¬c 23 7 → False := fun u14 u15 u79 u109 u714 u887 => q190683 u14 u15 (fun tmp => q597090 u14 u15 tmp u79 u109 u714 u887) u79 u714
    have q597100 : ¬f 14 → ¬f 15 → ¬f 79 → ¬f 109 → c 6 4 → ¬c 24 7 → False := fun u14 u15 u79 u109 u714 u897 => q597091 u14 u15 u79 u109 u714 (fun tmp => q18539 tmp u897)
    have q597101 : ¬f 14 → ¬f 15 → ¬f 79 → ¬f 109 → c 6 4 → False := fun u14 u15 u79 u109 u714 => q597100 u14 u15 u79 u109 u714 (fun tmp => q596231 tmp)
    have q597108 : ¬f 14 → ¬f 78 → ¬f 93 → ¬f 109 → c 6 4 → c 15 6 → ¬c 23 7 → False := fun u14 u78 u93 u109 u714 u806 u887 => q190678 u14 u78 u714 (fun tmp => q597087 u93 u109 tmp u806 u887)
    have q597109 : ¬f 14 → ¬f 15 → ¬f 78 → ¬f 93 → ¬f 109 → c 6 4 → ¬c 23 7 → False := fun u14 u15 u78 u93 u109 u714 u887 => q550776 u15 u78 u714 (fun tmp => q597108 u14 u78 u93 u109 u714 tmp u887)
    have q597110 : ¬f 14 → ¬f 15 → f 79 → ¬f 93 → ¬f 109 → c 6 4 → ¬c 23 7 → False := fun u14 u15 u79 u93 u109 u714 u887 => q597109 u14 u15 (fun tmp => q4720 tmp u79) u93 u109 u714 u887
    have q597111 : ¬f 14 → ¬f 15 → f 79 → ¬f 109 → c 6 4 → ¬c 23 7 → False := fun u14 u15 u79 u109 u714 u887 => q597110 u14 u15 u79 (fun tmp => q4739 u79 tmp) u109 u714 u887
    have q597112 : ¬f 14 → ¬f 15 → ¬f 109 → c 6 4 → ¬c 23 7 → False := fun u14 u15 u109 u714 u887 => q597101 u14 u15 (fun tmp => q597111 u14 u15 tmp u109 u714 u887) u109 u714
    have q597119 : ¬f 14 → ¬f 15 → ¬f 109 → c 6 4 → ¬c 24 7 → False := fun u14 u15 u109 u714 u897 => q597112 u14 u15 u109 u714 (fun tmp => q18539 tmp u897)
    have q597120 : ¬f 14 → ¬f 15 → ¬f 109 → c 6 4 → False := fun u14 u15 u109 u714 => q597119 u14 u15 u109 u714 (fun tmp => q596231 tmp)
    have q597121 : ¬f 2 → f 11 → ¬f 14 → ¬f 15 → ¬f 109 → False := fun u2 u11 u14 u15 u109 => q597007 u2 u11 (fun tmp => q597120 u14 u15 u109 tmp)
    have q597122 : f 10 → f 11 → ¬f 14 → ¬f 15 → ¬f 109 → False := fun u10 u11 u14 u15 u109 => q597121 (fun tmp => q540 tmp u10) u11 u14 u15 u109
    have q597123 : f 10 → f 11 → ¬f 14 → ¬f 28 → ¬f 109 → False := fun u10 u11 u14 u28 u109 => q597122 u10 u11 u14 (fun tmp => q260453 tmp u28) u109
    have q597124 : f 11 → ¬f 14 → ¬f 16 → ¬f 28 → ¬f 109 → False := fun u11 u14 u16 u28 u109 => q668 (fun tmp => q597123 tmp u11 u14 u28 u109) u16 u28
    have q597125 : ¬f 14 → ¬f 16 → ¬f 28 → ¬f 109 → False := fun u14 u16 u28 u109 => q669 (fun tmp => q597124 tmp u14 u16 u28 u109) u16 u28
    have q597126 : ¬f 16 → ¬f 28 → ¬f 109 → False := fun u16 u28 u109 => q597125 (fun tmp => q261333 tmp u28) u16 u28 u109
    have q597195 : ¬f 28 → f 32 → ¬f 109 → False := fun u28 u32 u109 => q597126 (fun tmp => q878 tmp u32) u28 u109
    have q597198 : f 32 → f 60 → f 64 → ¬f 109 → False := fun u32 u60 u64 u109 => q597195 (fun tmp => q1610 tmp u32 u60 u64) u32 u109
    have q597206 : f 32 → f 60 → ¬f 109 → False := fun u32 u60 u109 => q590668 (fun tmp => q597198 u32 u60 tmp u109)
    have q597207 : f 32 → ¬f 109 → ¬f 124 → False := fun u32 u109 u124 => q17320 (fun tmp => q597206 u32 tmp u109) u124
    have q597212 : ¬f 109 → f 120 → ¬f 124 → False := fun u109 u120 u124 => q596410 (fun tmp => q597207 tmp u109 u124) u120 u124
    have q597256 : ¬f 48 → ¬f 80 → ¬f 104 → f 120 → ¬f 124 → f 126 → False := fun u48 u80 u104 u120 u124 u126 => q597212 (fun tmp => q190277 u48 u80 u104 tmp u126) u120 u124
    have q597267 : ¬f 48 → ¬f 80 → f 120 → ¬f 124 → f 126 → False := fun u48 u80 u120 u124 u126 => q597256 u48 u80 (fun tmp => q5987 tmp u120) u120 u124 u126
    have q597270 : ¬f 48 → ¬f 62 → ¬f 80 → f 120 → ¬f 124 → False := fun u48 u62 u80 u120 u124 => q17322 u62 (fun tmp => q597267 u48 u80 u120 u124 tmp)
    have q597271 : f 32 → ¬f 48 → f 60 → f 64 → ¬f 80 → f 120 → ¬f 124 → False := fun u32 u48 u60 u64 u80 u120 u124 => q597270 u48 (fun tmp => q4065 u32 u60 tmp u64) u80 u120 u124
    have q597274 : f 32 → f 60 → f 64 → ¬f 80 → f 120 → ¬f 124 → False := fun u32 u60 u64 u80 u120 u124 => q597271 u32 (fun tmp => q4076 u32 tmp u60 u64) u60 u64 u80 u120 u124
    have q597275 : f 32 → f 60 → ¬f 80 → f 120 → ¬f 124 → False := fun u32 u60 u80 u120 u124 => q590668 (fun tmp => q597274 u32 u60 tmp u80 u120 u124)
    have q597276 : f 32 → ¬f 80 → f 120 → ¬f 124 → False := fun u32 u80 u120 u124 => q17320 (fun tmp => q597275 u32 tmp u80 u120 u124) u124
    have q597281 : ¬f 80 → f 120 → ¬f 124 → False := fun u80 u120 u124 => q596410 (fun tmp => q597276 tmp u80 u120 u124) u120 u124
    have q597304 : ¬f 16 → ¬f 28 → f 120 → ¬f 124 → False := fun u16 u28 u120 u124 => q597281 (fun tmp => q597036 u16 u28 tmp) u120 u124
    have q597326 : ¬f 28 → f 32 → f 120 → ¬f 124 → False := fun u28 u32 u120 u124 => q597304 (fun tmp => q878 tmp u32) u28 u120 u124
    have q597329 : f 32 → f 60 → f 64 → f 120 → ¬f 124 → False := fun u32 u60 u64 u120 u124 => q597326 (fun tmp => q1610 tmp u32 u60 u64) u32 u120 u124
    have q597336 : f 60 → f 64 → f 120 → ¬f 124 → False := fun u60 u64 u120 u124 => q596410 (fun tmp => q597329 tmp u60 u64 u120 u124) u120 u124
    have q597337 : f 60 → f 120 → ¬f 124 → False := fun u60 u120 u124 => q590668 (fun tmp => q597336 u60 tmp u120 u124)
    have q597338 : f 120 → ¬f 124 → False := fun u120 u124 => q17320 (fun tmp => q597337 tmp u120 u124) u124
    have q597403 : f 28 → ¬f 124 → False := fun u28 u124 => q17320 (fun tmp => q1599 u28 tmp) u124
    have q597405 : f 109 → ¬f 110 → ¬f 111 → f 126 → False := fun u109 u110 u111 u126 => q97579 u109 u110 u111 (fun tmp => q6882 u109 tmp u126)
    have q597406 : f 109 → ¬f 110 → f 126 → False := fun u109 u110 u126 => q597405 u109 u110 (fun tmp => q6270 u109 tmp) u126
    have q597407 : f 109 → f 126 → False := fun u109 u126 => q597406 u109 (fun tmp => q6227 u109 tmp u126) u126
    have q597410 : ¬f 62 → f 109 → False := fun u62 u109 => q17322 u62 (fun tmp => q597407 u109 tmp)
    have q597411 : f 56 → f 60 → f 64 → f 109 → False := fun u56 u60 u64 u109 => q597410 (fun tmp => q4063 u56 u60 tmp u64) u109
    have q597416 : f 60 → f 64 → f 109 → ¬f 120 → False := fun u60 u64 u109 u120 => q17318 (fun tmp => q597411 tmp u60 u64 u109) u120
    have q597417 : f 60 → f 64 → f 109 → ¬f 124 → False := fun u60 u64 u109 u124 => q597416 u60 u64 u109 (fun tmp => q597338 tmp u124)
    have q597418 : f 64 → f 109 → ¬f 124 → False := fun u64 u109 u124 => q17320 (fun tmp => q597417 tmp u64 u109 u124) u124
    have q597419 : f 109 → ¬f 124 → False := fun u109 u124 => q590668 (fun tmp => q597418 tmp u109 u124)
    have q597430 : ¬f 28 → f 96 → ¬f 109 → False := fun u28 u96 u109 => q597126 (fun tmp => q514233 tmp u96) u28 u109
    have q597431 : ¬f 28 → ¬f 32 → ¬f 109 → False := fun u28 u32 u109 => q17294 u32 (fun tmp => q597430 u28 tmp u109)
    have q597432 : ¬f 28 → f 56 → f 60 → f 64 → ¬f 109 → False := fun u28 u56 u60 u64 u109 => q597431 u28 (fun tmp => q4074 tmp u56 u60 u64) u109
    have q597435 : ¬f 28 → f 60 → f 64 → ¬f 109 → ¬f 120 → False := fun u28 u60 u64 u109 u120 => q17318 (fun tmp => q597432 u28 tmp u60 u64 u109) u120
    have q597436 : ¬f 28 → f 60 → f 64 → ¬f 109 → ¬f 124 → False := fun u28 u60 u64 u109 u124 => q597435 u28 u60 u64 u109 (fun tmp => q597338 tmp u124)
    have q597437 : ¬f 28 → f 64 → ¬f 109 → ¬f 124 → False := fun u28 u64 u109 u124 => q17320 (fun tmp => q597436 u28 tmp u64 u109 u124) u124
    have q597438 : ¬f 28 → ¬f 109 → ¬f 124 → False := fun u28 u109 u124 => q590668 (fun tmp => q597437 u28 tmp u109 u124)
    have q597440 : ¬f 109 → ¬f 124 → False := fun u109 u124 => q597438 (fun tmp => q597403 tmp u124) u109 u124
    have q597441 : ¬f 124 → False := fun u124 => q597440 (fun tmp => q597419 tmp u124) u124
    have q602693 : ¬f 32 → ¬f 80 → ¬f 91 → f 96 → ¬f 128 → False := fun u32 u80 u91 u96 u128 => q589335 (fun tmp => q515257 u32 u80 tmp u96 u128) u91
    have q602694 : ¬f 32 → ¬f 80 → f 96 → f 124 → ¬f 128 → False := fun u32 u80 u96 u124 u128 => q602693 u32 u80 (fun tmp => q148462 u32 u80 tmp u96 u124) u96 u128
    have q602695 : ¬f 32 → f 96 → f 124 → ¬f 128 → False := fun u32 u96 u124 u128 => q602694 u32 (fun tmp => q4885 tmp u96) u96 u124 u128
    have q602696 : ¬f 32 → f 124 → ¬f 128 → False := fun u32 u124 u128 => q17294 u32 (fun tmp => q602695 u32 tmp u124 u128)
    have q602699 : ¬f 32 → f 64 → f 124 → False := fun u32 u64 u124 => q602696 u32 u124 (fun tmp => q7036 u64 u124 tmp)
    have q602700 : ¬f 32 → f 124 → False := fun u32 u124 => q590668 (fun tmp => q602699 u32 tmp u124)
    have q602703 : ¬f 32 → False := fun u32 => q597441 (fun tmp => q602700 u32 tmp)
    have q602706 : ¬f 2 → ¬f 3 → f 109 → False := fun u2 u3 u109 => q190330 u2 u3 (fun tmp => q304367 u109 tmp)
    have q602707 : ¬f 2 → ¬f 3 → ¬f 16 → ¬f 28 → False := fun u2 u3 u16 u28 => q597126 u16 u28 (fun tmp => q602706 u2 u3 tmp)
    have q602708 : ¬f 2 → f 11 → ¬f 16 → ¬f 28 → False := fun u2 u11 u16 u28 => q602707 u2 (fun tmp => q586 tmp u11) u16 u28
    have q602709 : f 10 → f 11 → ¬f 16 → ¬f 28 → False := fun u10 u11 u16 u28 => q602708 (fun tmp => q540 tmp u10) u11 u16 u28
    have q602711 : f 10 → ¬f 16 → ¬f 28 → False := fun u10 u16 u28 => q669 (fun tmp => q602709 u10 tmp u16 u28) u16 u28
    have q602712 : ¬f 16 → ¬f 28 → False := fun u16 u28 => q668 (fun tmp => q602711 tmp u16 u28) u16 u28
    have q602714 : ¬f 16 → f 32 → False := fun u16 u32 => q602712 u16 (fun tmp => q1593 tmp u32)
    have q602715 : f 32 → False := fun u32 => q602714 (fun tmp => q878 tmp u32) u32
    have q602716 : False := q602703 (fun tmp => q602715 tmp)
    exact q602716
  dsimp only
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact p602719
