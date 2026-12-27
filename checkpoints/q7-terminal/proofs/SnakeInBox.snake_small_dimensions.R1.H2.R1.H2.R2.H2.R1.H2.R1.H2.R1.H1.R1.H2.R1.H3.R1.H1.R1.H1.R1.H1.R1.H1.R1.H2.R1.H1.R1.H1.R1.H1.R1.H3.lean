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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have apart (x y : Nat) (hx : x ∈ d) (hy : y ∈ d) : adjacent x y = false := by
    obtain ⟨i,j,ij,xi,xj,si⟩ := (h.2.2.2.2.2.2.2.2.1 x).mp hx
    obtain ⟨k,l,kl,yk,yl,sk⟩ := (h.2.2.2.2.2.2.2.2.1 y).mp hy
    apply Classical.byContradiction
    intro bad
    have near : adjacent x y = true := by cases e : adjacent x y; exact (bad e).elim; rfl
    have ne : x ≠ y := by intro eq; rw [eq] at near; simp [adjacent] at near
    have diff : i.val ≠ k.val := by
      intro e
      have : i = k := Fin.ext e
      subst k
      exact ne (xi.symm.trans yk)
    by_cases same : (z i).1 = (z k).1
    · have a := (edge i k).mp (.inl ⟨same,by rw [xi,yk]; exact near⟩)
      have b := (edge j l).mp (.inl ⟨by revert si sk same; cases (z i).1 <;> cases (z j).1 <;> cases (z k).1 <;> cases (z l).1 <;> decide,by rw [xj,yl]; exact near⟩)
      have dk : j.val ≠ k.val := by
        intro e
        have : j = k := Fin.ext e
        subst k
        exact ne (xj.symm.trans yk)
      have dl : i.val ≠ l.val := by
        intro e
        have : i = l := Fin.ext e
        subst l
        exact ne (xi.symm.trans yl)
      omega
    have a := (edge i l).mp (.inl ⟨by revert sk same; cases (z i).1 <;> cases (z k).1 <;> cases (z l).1 <;> decide,by rw [xi,yl]; exact near⟩)
    have b := (edge j k).mp (.inl ⟨by revert si same; cases (z i).1 <;> cases (z j).1 <;> cases (z k).1 <;> decide,by rw [xj,yk]; exact near⟩)
    omega
  have extras (m : Nat) (bound : m < 64) (none : ∀ x ∈ ([9,10,11,17,18,19,20,21,22,24,25,26,27,29,30,31,33,34,35,36,37,38,40,41,42,43,45,46,47,51,53,54,55,57,58,59,60,61,62,63] : List Nat), x ≠ m → x ∉ d) : False := by
    have inc : d ⊆ [0,12,48,7,m] := by
      intro x hx
      have lt : x < 64 := by
        obtain ⟨i,_,_,xi,_⟩ := (h.2.2.2.2.2.2.2.2.1 x).mp hx
        rw [← xi]; exact (z i).2.isLt
      have table : ∀ u : Fin 64, adjacent u.val 0 = false → adjacent u.val 12 = false → adjacent u.val 48 = false → adjacent u.val 7 = false →
          u.val ∈ [0,12,48,7] ∨ u.val ∈ [9,10,11,17,18,19,20,21,22,24,25,26,27,29,30,31,33,34,35,36,37,38,40,41,42,43,45,46,47,51,53,54,55,57,58,59,60,61,62,63] := by decide +kernel
      rcases table ⟨x,lt⟩ (apart _ _ hx (sub (by simp))) (apart _ _ hx (sub (by simp))) (apart _ _ hx (sub (by simp))) (apart _ _ hx (sub (by simp))) with old|new
      · exact List.mem_append_left [m] old
      by_cases e : x = m
      · simp [e]
      exact (none _ new e hx).elim
    have len : d.length ≤ 5 := List.Nodup.length_le_of_subset h.2.2.2.2.1 inc
    rw [h.2.2.2.2.2.2.1] at len
    exact (by decide : ¬ 6 ≤ 5) len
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
  have cross0 (x : Nat) (lt : x < 64) (m : x ∈ d) : f (x+1) := by
    obtain ⟨i,j,_,a,b,c⟩ := (h.2.2.2.2.2.2.2.2.1 x).mp m
    simp only [f,if_pos (show x+1 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · exact ⟨i,by omega,by rw [if_pos e];omega⟩
    have e' : (z j).1=(z 0).1 := by
      revert c e
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    exact ⟨j,by omega,by rw [if_pos e'];omega⟩
  have cross1 (x : Nat) (lt : x < 64) (m : x ∈ d) : f (x+65) := by
    obtain ⟨i,j,_,a,b,c⟩ := (h.2.2.2.2.2.2.2.2.1 x).mp m
    simp only [f,if_pos (show x+65 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · have ne : (z j).1 ≠ (z 0).1 := fun eq => c (e.trans eq.symm)
      exact ⟨j,by omega,by rw [if_neg ne];omega⟩
    exact ⟨i,by omega,by rw [if_neg e];omega⟩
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
  have p212 : (f 4 → f 12 → f 20 → False) := fun t4 t12 t20 => upper 4 8 12 20 (by decide) t4 (basePin 7 (by simp) (by decide)) t12 t20
  have p213 : (f 4 → f 12 → f 36 → False) := fun t4 t12 t36 => upper 4 8 12 36 (by decide) t4 (basePin 7 (by simp) (by decide)) t12 t36
  have p215 : (f 4 → f 20 → f 36 → False) := fun t4 t20 t36 => upper 4 8 20 36 (by decide) t4 (basePin 7 (by simp) (by decide)) t20 t36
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
  have p543 : (f 10 → f 12 → f 26 → f 74 → False) := fun t10 t12 t26 t74 => upper 10 12 26 74 (by decide) t10 t12 t26 t74
  have p588 : (f 11 → f 12 → f 27 → f 43 → False) := fun t11 t12 t27 t43 => upper 11 12 27 43 (by decide) t11 t12 t27 t43
  have p589 : (f 11 → f 12 → f 27 → f 75 → False) := fun t11 t12 t27 t75 => upper 11 12 27 75 (by decide) t11 t12 t27 t75
  have p590 : (f 11 → f 12 → f 43 → f 75 → False) := fun t11 t12 t43 t75 => upper 11 12 43 75 (by decide) t11 t12 t43 t75
  have p678 : (f 12 → f 28 → f 44 → f 60 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=27 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=43 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h3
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
  have p684 : (f 136 → f 140 → False) := exclude 7 11 (by decide +kernel)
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
  have p879 : (f 12 → f 16 → f 48 → False) := fun t12 t16 t48 => upper 16 8 12 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t48
  have p884 : (f 16 → f 32 → f 48 → False) := fun t16 t32 t48 => upper 16 8 32 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t32 t48
  have p985 : (f 18 → f 20 → f 22 → f 26 → False) := fun t18 t20 t22 t26 => upper 18 20 22 26 (by decide) t18 t20 t22 t26
  have p997 : (f 18 → f 22 → f 26 → f 82 → False) := fun t18 t22 t26 t82 => upper 18 22 26 82 (by decide) t18 t22 t26 t82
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
  have p1144 : (f 140 → f 148 → False) := exclude 11 19 (by decide +kernel)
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
  have p1263 : (f 140 → f 150 → False) := exclude 11 21 (by decide +kernel)
  have p1329 : (f 22 → f 23 → f 24 → False) := fun t22 t23 t24 => upper 24 8 22 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t23
  have p1333 : (f 20 → f 23 → f 24 → False) := fun t20 t23 t24 => upper 24 8 20 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t23
  have p1336 : (f 23 → f 24 → f 32 → False) := fun t23 t24 t32 => upper 24 8 23 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t32
  have p1343 : (f 20 → f 22 → f 24 → False) := fun t20 t22 t24 => upper 24 8 20 22 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t22
  have p1346 : (f 22 → f 24 → f 32 → False) := fun t22 t24 t32 => upper 24 8 22 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t32
  have p1349 : (f 22 → f 24 → f 56 → False) := fun t22 t24 t56 => upper 24 8 22 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t56
  have p1352 : (f 20 → f 24 → f 32 → False) := fun t20 t24 t32 => upper 24 8 20 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t32
  have p1355 : (f 20 → f 24 → f 56 → False) := fun t20 t24 t56 => upper 24 8 20 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t56
  have p1358 : (f 24 → f 32 → f 56 → False) := fun t24 t32 t56 => upper 24 8 32 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t32 t56
  have p1477 : (f 26 → f 30 → f 58 → f 90 → False) := fun t26 t30 t58 t90 => upper 26 30 58 90 (by decide) t26 t30 t58 t90
  have p1480 : (f 18 → f 26 → f 58 → f 90 → False) := fun t18 t26 t58 t90 => upper 26 18 58 90 (by decide) t26 t18 t58 t90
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
  have p1568 : (f 26 → f 27 → f 28 → f 32 → False) := fun t26 t27 t28 t32 => upper 28 26 27 32 (by decide) t28 t26 t27 t32
  have p1570 : (f 12 → f 26 → f 27 → f 28 → False) := fun t12 t26 t27 t28 => upper 28 12 26 27 (by decide) t28 t12 t26 t27
  have p1571 : (f 26 → f 27 → f 28 → f 60 → False) := fun t26 t27 t28 t60 => upper 28 26 27 60 (by decide) t28 t26 t27 t60
  have p1574 : (f 12 → f 27 → f 28 → f 32 → False) := fun t12 t27 t28 t32 => upper 28 12 27 32 (by decide) t28 t12 t27 t32
  have p1575 : (f 27 → f 28 → f 32 → f 60 → False) := fun t27 t28 t32 t60 => upper 28 27 32 60 (by decide) t28 t27 t32 t60
  have p1577 : (f 12 → f 20 → f 27 → f 28 → False) := fun t12 t20 t27 t28 => upper 28 12 20 27 (by decide) t28 t12 t20 t27
  have p1578 : (f 20 → f 27 → f 28 → f 60 → False) := fun t20 t27 t28 t60 => upper 28 20 27 60 (by decide) t28 t20 t27 t60
  have p1580 : (f 12 → f 27 → f 28 → f 60 → False) := fun t12 t27 t28 t60 => upper 28 12 27 60 (by decide) t28 t12 t27 t60
  have p1581 : (f 12 → f 27 → f 28 → f 92 → False) := fun t12 t27 t28 t92 => upper 28 12 27 92 (by decide) t28 t12 t27 t92
  have p1584 : (f 12 → f 26 → f 28 → f 32 → False) := fun t12 t26 t28 t32 => upper 28 12 26 32 (by decide) t28 t12 t26 t32
  have p1585 : (f 26 → f 28 → f 32 → f 60 → False) := fun t26 t28 t32 t60 => upper 28 26 32 60 (by decide) t28 t26 t32 t60
  have p1588 : (f 20 → f 26 → f 28 → f 60 → False) := fun t20 t26 t28 t60 => upper 28 20 26 60 (by decide) t28 t20 t26 t60
  have p1590 : (f 12 → f 26 → f 28 → f 60 → False) := fun t12 t26 t28 t60 => upper 28 12 26 60 (by decide) t28 t12 t26 t60
  have p1593 : (f 12 → f 20 → f 28 → f 32 → False) := fun t12 t20 t28 t32 => upper 28 12 20 32 (by decide) t28 t12 t20 t32
  have p1596 : (f 12 → f 28 → f 32 → f 60 → False) := fun t12 t28 t32 t60 => upper 28 12 32 60 (by decide) t28 t12 t32 t60
  have p1597 : (f 12 → f 28 → f 32 → f 92 → False) := fun t12 t28 t32 t92 => upper 28 12 32 92 (by decide) t28 t12 t32 t92
  have p1599 : (f 12 → f 20 → f 28 → f 60 → False) := fun t12 t20 t28 t60 => upper 28 12 20 60 (by decide) t28 t12 t20 t60
  have p1703 : (f 22 → f 26 → f 30 → f 32 → False) := fun t22 t26 t30 t32 => upper 30 22 26 32 (by decide) t30 t22 t26 t32
  have p1752 : (f 23 → f 27 → f 31 → f 32 → False) := fun t23 t27 t31 t32 => upper 31 23 27 32 (by decide) t31 t23 t27 t32
  have p1754 : (f 27 → f 31 → f 32 → f 63 → False) := fun t27 t31 t32 t63 => upper 31 27 32 63 (by decide) t31 t27 t32 t63
  have p1755 : (f 27 → f 31 → f 32 → f 95 → False) := fun t27 t31 t32 t95 => upper 31 27 32 95 (by decide) t31 t27 t32 t95
  have p1757 : (f 23 → f 31 → f 32 → f 63 → False) := fun t23 t31 t32 t63 => upper 31 23 32 63 (by decide) t31 t23 t32 t63
  have p1761 : (f 31 → f 32 → f 63 → f 95 → False) := fun t31 t32 t63 t95 => upper 31 32 63 95 (by decide) t31 t32 t63 t95
  have p1773 : (f 23 → f 27 → f 31 → f 63 → False) := fun t23 t27 t31 t63 => upper 31 23 27 63 (by decide) t31 t23 t27 t63
  have p1790 : (f 31 → f 32 → f 95 → f 96 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=30 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=30 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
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
  have p1848 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 160 → False) := by
    intro n16 n24 n28 n30 n31 n32 n64 n160
    have r := n32
    change ∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n160 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n160 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (31 : Fin 64)) := by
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
        · exact (n64 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p1855 : (f 140 → f 160 → False) := exclude 11 31 (by decide +kernel)
  have p1953 : (f 34 → f 36 → f 38 → f 42 → False) := fun t34 t36 t38 t42 => upper 34 36 38 42 (by decide) t34 t36 t38 t42
  have p1954 : (f 34 → f 36 → f 38 → f 50 → False) := fun t34 t36 t38 t50 => upper 34 36 38 50 (by decide) t34 t36 t38 t50
  have p1955 : (f 2 → f 34 → f 36 → f 38 → False) := fun t2 t34 t36 t38 => upper 34 2 36 38 (by decide) t34 t2 t36 t38
  have p2011 : (f 35 → f 36 → f 39 → f 43 → False) := fun t35 t36 t39 t43 => upper 35 36 39 43 (by decide) t35 t36 t39 t43
  have p2015 : (f 35 → f 36 → f 43 → f 51 → False) := fun t35 t36 t43 t51 => upper 35 36 43 51 (by decide) t35 t36 t43 t51
  have p2016 : (f 3 → f 35 → f 36 → f 43 → False) := fun t3 t35 t36 t43 => upper 35 3 36 43 (by decide) t35 t3 t36 t43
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
  have p2128 : (f 140 → f 164 → False) := exclude 11 35 (by decide +kernel)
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
  have p2263 : (f 140 → f 166 → False) := exclude 11 37 (by decide +kernel)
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
  have p2329 : (f 140 → f 167 → False) := exclude 11 38 (by decide +kernel)
  have p2360 : (f 36 → f 38 → f 40 → False) := fun t36 t38 t40 => upper 40 8 36 38 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t38
  have p2574 : (f 35 → f 43 → f 47 → f 107 → False) := fun t35 t43 t47 t107 => upper 43 35 47 107 (by decide) t43 t35 t47 t107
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
  have p2585 : (¬f 11 → ¬f 41 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False) := by
    intro n11 n41 n43 n44 n47 n59 n107 n171
    have r := n43
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n171 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n171 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (34 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (42 ^^^ q.val) = true →
            q.val=10 ∨ q.val=40 ∨ q.val=43 ∨ q.val=46 ∨ q.val=58 ∨ q.val=34 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n11 ⟨j,t,sj⟩).elim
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
  have p2589 : (f 43 → f 44 → f 47 → f 48 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=43 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=46 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h3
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
  have p2600 : (f 140 → f 171 → False) := exclude 11 42 (by decide +kernel)
  have p2621 : (f 36 → f 43 → f 44 → f 48 → False) := fun t36 t43 t44 t48 => upper 44 36 43 48 (by decide) t44 t36 t43 t48
  have p2622 : (f 43 → f 44 → f 48 → f 60 → False) := fun t43 t44 t48 t60 => upper 44 43 48 60 (by decide) t44 t43 t48 t60
  have p2623 : (f 12 → f 43 → f 44 → f 48 → False) := fun t12 t43 t44 t48 => upper 44 12 43 48 (by decide) t44 t12 t43 t48
  have p2625 : (f 36 → f 43 → f 44 → f 60 → False) := fun t36 t43 t44 t60 => upper 44 36 43 60 (by decide) t44 t36 t43 t60
  have p2626 : (f 12 → f 36 → f 43 → f 44 → False) := fun t12 t36 t43 t44 => upper 44 12 36 43 (by decide) t44 t12 t36 t43
  have p2641 : (f 36 → f 44 → f 48 → f 60 → False) := fun t36 t44 t48 t60 => upper 44 36 48 60 (by decide) t44 t36 t48 t60
  have p2642 : (f 12 → f 36 → f 44 → f 48 → False) := fun t12 t36 t44 t48 => upper 44 12 36 48 (by decide) t44 t12 t36 t48
  have p2644 : (f 12 → f 44 → f 48 → f 60 → False) := fun t12 t44 t48 t60 => upper 44 12 48 60 (by decide) t44 t12 t48 t60
  have p2646 : (f 12 → f 44 → f 48 → f 108 → False) := fun t12 t44 t48 t108 => upper 44 12 48 108 (by decide) t44 t12 t48 t108
  have p2647 : (f 12 → f 36 → f 44 → f 60 → False) := fun t12 t36 t44 t60 => upper 44 12 36 60 (by decide) t44 t12 t36 t60
  have p2648 : (f 36 → f 44 → f 60 → f 108 → False) := fun t36 t44 t60 t108 => upper 44 36 60 108 (by decide) t44 t36 t60 t108
  have p2658 : (f 44 → f 48 → f 60 → f 64 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=43 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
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
  have p2824 : (f 39 → f 43 → f 47 → f 48 → False) := fun t39 t43 t47 t48 => upper 47 39 43 48 (by decide) t47 t39 t43 t48
  have p2825 : (f 43 → f 47 → f 48 → f 63 → False) := fun t43 t47 t48 t63 => upper 47 43 48 63 (by decide) t47 t43 t48 t63
  have p2827 : (f 43 → f 47 → f 48 → f 111 → False) := fun t43 t47 t48 t111 => upper 47 43 48 111 (by decide) t47 t43 t48 t111
  have p2828 : (f 39 → f 47 → f 48 → f 63 → False) := fun t39 t47 t48 t63 => upper 47 39 48 63 (by decide) t47 t39 t48 t63
  have p2830 : (f 39 → f 47 → f 48 → f 111 → False) := fun t39 t47 t48 t111 => upper 47 39 48 111 (by decide) t47 t39 t48 t111
  have p2832 : (f 47 → f 48 → f 63 → f 111 → False) := fun t47 t48 t63 t111 => upper 47 48 63 111 (by decide) t47 t48 t63 t111
  have p2844 : (f 39 → f 43 → f 47 → f 63 → False) := fun t39 t43 t47 t63 => upper 47 39 43 63 (by decide) t47 t39 t43 t63
  have p2846 : (f 39 → f 43 → f 47 → f 111 → False) := fun t39 t43 t47 t111 => upper 47 39 43 111 (by decide) t47 t39 t43 t111
  have p2848 : (f 43 → f 47 → f 63 → f 111 → False) := fun t43 t47 t63 t111 => upper 47 43 63 111 (by decide) t47 t43 t63 t111
  have p2861 : (f 47 → f 48 → f 63 → f 64 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=46 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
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
  have p2923 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 47 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False) := by
    intro n16 n40 n44 n47 n48 n64 n112 n176
    have r := n48
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n176 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n176 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (45 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (47 ^^^ q.val) = true →
            q.val=15 ∨ q.val=39 ∨ q.val=43 ∨ q.val=46 ∨ q.val=63 ∨ q.val=45 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n112 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p2924 : (¬f 16 → ¬f 40 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False) := by
    intro n16 n40 n46 n47 n48 n64 n112 n176
    have r := n48
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n176 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n176 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (43 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (47 ^^^ q.val) = true →
            q.val=15 ∨ q.val=39 ∨ q.val=45 ∨ q.val=46 ∨ q.val=63 ∨ q.val=43 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n112 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p2925 : (¬f 16 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False) := by
    intro n16 n44 n46 n47 n48 n64 n112 n176
    have r := n48
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n176 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n176 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (39 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (47 ^^^ q.val) = true →
            q.val=15 ∨ q.val=43 ∨ q.val=45 ∨ q.val=46 ∨ q.val=63 ∨ q.val=39 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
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
  have p2927 : (¬f 40 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False) := by
    intro n40 n44 n46 n47 n48 n64 n112 n176
    have r := n48
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n176 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n176 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (15 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (47 ^^^ q.val) = true →
            q.val=39 ∨ q.val=43 ∨ q.val=45 ∨ q.val=46 ∨ q.val=63 ∨ q.val=15 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n112 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p2928 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 176 → False) := by
    intro n16 n40 n44 n46 n47 n48 n64 n176
    have r := n48
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n176 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n176 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (47 : Fin 64)) := by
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
        · exact (n64 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p2935 : (f 140 → f 176 → False) := exclude 11 47 (by decide +kernel)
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
  have p3199 : (f 36 → f 52 → f 56 → f 60 → False) := fun t36 t52 t56 t60 => upper 52 36 56 60 (by decide) t52 t36 t56 t60
  have p3202 : (f 20 → f 36 → f 52 → f 56 → False) := fun t20 t36 t52 t56 => upper 52 20 36 56 (by decide) t52 t20 t36 t56
  have p3203 : (f 36 → f 52 → f 56 → f 116 → False) := fun t36 t52 t56 t116 => upper 52 36 56 116 (by decide) t52 t36 t56 t116
  have p3205 : (f 20 → f 36 → f 52 → f 60 → False) := fun t20 t36 t52 t60 => upper 52 20 36 60 (by decide) t52 t20 t36 t60
  have p3206 : (f 36 → f 52 → f 60 → f 116 → False) := fun t36 t52 t60 t116 => upper 52 36 60 116 (by decide) t52 t36 t60 t116
  have p3207 : (f 20 → f 52 → f 60 → f 116 → False) := fun t20 t52 t60 t116 => upper 52 20 60 116 (by decide) t52 t20 t60 t116
  have p3208 : (f 20 → f 36 → f 52 → f 116 → False) := fun t20 t36 t52 t116 => upper 52 20 36 116 (by decide) t52 t20 t36 t116
  have p3217 : (f 52 → f 56 → f 116 → f 120 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=51 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=55 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=51 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=55 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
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
  have p3398 : (f 39 → f 55 → f 56 → f 63 → False) := fun t39 t55 t56 t63 => upper 55 39 56 63 (by decide) t55 t39 t56 t63
  have p3399 : (f 23 → f 55 → f 56 → f 63 → False) := fun t23 t55 t56 t63 => upper 55 23 56 63 (by decide) t55 t23 t56 t63
  have p3420 : (f 23 → f 39 → f 55 → f 63 → False) := fun t23 t39 t55 t63 => upper 55 23 39 63 (by decide) t55 t23 t39 t63
  have p3421 : (f 39 → f 55 → f 63 → f 119 → False) := fun t39 t55 t63 t119 => upper 55 39 63 119 (by decide) t55 t39 t63 t119
  have p3422 : (f 23 → f 55 → f 63 → f 119 → False) := fun t23 t55 t63 t119 => upper 55 23 63 119 (by decide) t55 t23 t63 t119
  have p3432 : (f 55 → f 56 → f 119 → f 120 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=54 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=55 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=54 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=55 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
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
  have p3502 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 184 → False) := by
    intro n24 n40 n52 n54 n55 n56 n64 n184
    have r := n56
    change ∃ i, (z i).2.val=55 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n184 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n184 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (55 : Fin 64)) := by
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
        · exact (n64 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p3509 : (f 140 → f 184 → False) := exclude 11 55 (by decide +kernel)
  have p3540 : (f 41 → f 57 → f 58 → False) := fun t41 t57 t58 => upper 57 41 49 58 (by decide) t57 t41 (basePin 48 (by simp) (by decide)) t58
  have p3610 : (f 26 → f 57 → f 58 → f 60 → False) := fun t26 t57 t58 t60 => upper 58 26 57 60 (by decide) t58 t26 t57 t60
  have p3631 : (f 26 → f 58 → f 60 → f 122 → False) := fun t26 t58 t60 t122 => upper 58 26 60 122 (by decide) t58 t26 t60 t122
  have p3643 : (¬f 26 → ¬f 42 → ¬f 50 → ¬f 57 → f 58 → ¬f 62 → ¬f 122 → ¬f 186 → False) := by
    intro n26 n42 n50 n57 n58 n62 n122 n186
    have r := n58
    change ∃ i, (z i).2.val=57 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n186 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n186 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (59 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (57 ^^^ q.val) = true →
            q.val=25 ∨ q.val=41 ∨ q.val=49 ∨ q.val=56 ∨ q.val=61 ∨ q.val=59 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n26 ⟨j,t,sj⟩).elim
        · exact (n42 ⟨j,t,sj⟩).elim
        · exact (n50 ⟨j,t,sj⟩).elim
        · exact (n57 ⟨j,t,sj⟩).elim
        · exact (n62 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n122 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p3649 : (f 58 → f 60 → f 62 → f 64 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=57 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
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
  have p3652 : (f 129 → f 186 → False) := exclude 0 57 (by decide +kernel)
  have p3686 : (f 43 → f 59 → f 60 → f 63 → False) := fun t43 t59 t60 t63 => upper 59 43 60 63 (by decide) t59 t43 t60 t63
  have p3687 : (f 27 → f 59 → f 60 → f 63 → False) := fun t27 t59 t60 t63 => upper 59 27 60 63 (by decide) t59 t27 t60 t63
  have p3688 : (f 59 → f 60 → f 63 → f 123 → False) := fun t59 t60 t63 t123 => upper 59 60 63 123 (by decide) t59 t60 t63 t123
  have p3692 : (f 27 → f 43 → f 59 → f 60 → False) := fun t27 t43 t59 t60 => upper 59 27 43 60 (by decide) t59 t27 t43 t60
  have p3694 : (f 27 → f 59 → f 60 → f 123 → False) := fun t27 t59 t60 t123 => upper 59 27 60 123 (by decide) t59 t27 t60 t123
  have p3708 : (f 27 → f 43 → f 59 → f 63 → False) := fun t27 t43 t59 t63 => upper 59 27 43 63 (by decide) t59 t27 t43 t63
  have p3714 : (f 27 → f 43 → f 59 → f 123 → False) := fun t27 t43 t59 t123 => upper 59 27 43 123 (by decide) t59 t27 t43 t123
  have p3781 : (f 52 → f 60 → f 64 → f 124 → False) := fun t52 t60 t64 t124 => upper 60 52 64 124 (by decide) t60 t52 t64 t124
  have p3786 : (f 44 → f 52 → f 60 → f 124 → False) := fun t44 t52 t60 t124 => upper 60 44 52 124 (by decide) t60 t44 t52 t124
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
  have p3791 : (¬f 28 → ¬f 44 → ¬f 52 → ¬f 58 → ¬f 59 → f 60 → ¬f 124 → ¬f 188 → False) := by
    intro n28 n44 n52 n58 n59 n60 n124 n188
    have r := n60
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n188 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n188 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (63 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (59 ^^^ q.val) = true →
            q.val=27 ∨ q.val=43 ∨ q.val=51 ∨ q.val=57 ∨ q.val=58 ∨ q.val=63 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n124 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p3792 : (¬f 28 → ¬f 44 → ¬f 58 → ¬f 59 → f 60 → ¬f 64 → ¬f 124 → ¬f 188 → False) := by
    intro n28 n44 n58 n59 n60 n64 n124 n188
    have r := n60
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n188 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n188 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (51 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (59 ^^^ q.val) = true →
            q.val=27 ∨ q.val=43 ∨ q.val=57 ∨ q.val=58 ∨ q.val=63 ∨ q.val=51 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n124 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p3794 : (¬f 44 → ¬f 52 → ¬f 58 → ¬f 59 → f 60 → ¬f 64 → ¬f 124 → ¬f 188 → False) := by
    intro n44 n52 n58 n59 n60 n64 n124 n188
    have r := n60
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n188 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n188 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (27 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (59 ^^^ q.val) = true →
            q.val=43 ∨ q.val=51 ∨ q.val=57 ∨ q.val=58 ∨ q.val=63 ∨ q.val=27 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n124 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p3802 : (f 140 → f 188 → False) := exclude 11 59 (by decide +kernel)
  have p3847 : (f 53 → f 61 → f 63 → f 125 → False) := fun t53 t61 t63 t125 => upper 61 53 63 125 (by decide) t61 t53 t63 t125
  have p4010 : (¬f 31 → ¬f 47 → ¬f 55 → ¬f 59 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False) := by
    intro n31 n47 n55 n59 n63 n64 n127 n191
    have r := n63
    change ∃ i, (z i).2.val=62 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩ := r
    have same : (z i).1=(z 0).1 := by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0 := by intro eq; subst i; exact n191 (.inl xi.symm)
    have r : i ≠ 51 := by intro eq; subst i; exact n191 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (60 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (62 ^^^ q.val) = true →
            q.val=30 ∨ q.val=46 ∨ q.val=54 ∨ q.val=58 ∨ q.val=63 ∨ q.val=60 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n31 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n55 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1 := fun h => side (same.trans h.symm)
      exact (n127 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p4022 : (f 140 → f 191 → False) := exclude 11 62 (by decide +kernel)
  have p4050 : (f 48 → f 62 → f 63 → f 64 → False) := fun t48 t62 t63 t64 => upper 64 48 62 63 (by decide) t64 t48 t62 t63
  have p4053 : (f 56 → f 60 → f 63 → f 64 → False) := fun t56 t60 t63 t64 => upper 64 56 60 63 (by decide) t64 t56 t60 t63
  have p4054 : (f 48 → f 60 → f 63 → f 64 → False) := fun t48 t60 t63 t64 => upper 64 48 60 63 (by decide) t64 t48 t60 t63
  have p4055 : (f 32 → f 60 → f 63 → f 64 → False) := fun t32 t60 t63 t64 => upper 64 32 60 63 (by decide) t64 t32 t60 t63
  have p4057 : (f 48 → f 56 → f 63 → f 64 → False) := fun t48 t56 t63 t64 => upper 64 48 56 63 (by decide) t64 t48 t56 t63
  have p4060 : (f 32 → f 48 → f 63 → f 64 → False) := fun t32 t48 t63 t64 => upper 64 32 48 63 (by decide) t64 t32 t48 t63
  have p4073 : (f 48 → f 56 → f 60 → f 64 → False) := fun t48 t56 t60 t64 => upper 64 48 56 60 (by decide) t64 t48 t56 t60
  have p4074 : (f 32 → f 56 → f 60 → f 64 → False) := fun t32 t56 t60 t64 => upper 64 32 56 60 (by decide) t64 t32 t56 t60
  have p4076 : (f 32 → f 48 → f 60 → f 64 → False) := fun t32 t48 t60 t64 => upper 64 32 48 60 (by decide) t64 t32 t48 t60
  have p4079 : (f 32 → f 48 → f 56 → f 64 → False) := fun t32 t48 t56 t64 => upper 64 32 48 56 (by decide) t64 t32 t48 t56
  have p4135 : (f 66 → f 97 → False) := fun t66 t97 => upper 65 1 66 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t66 t97
  have p4145 : (f 67 → f 97 → False) := fun t67 t97 => upper 65 1 67 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t97
  have p4307 : (f 68 → f 76 → f 84 → False) := fun t68 t76 t84 => upper 68 72 76 84 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t84
  have p4418 : (¬f 6 → ¬f 66 → ¬f 69 → f 70 → ¬f 78 → ¬f 86 → ¬f 102 → False) := fun n6 n66 n69 n70 n78 n86 n102 => sideFive 5 1 4 13 21 37 7 (by decide +kernel) n70 n6 n66 n69 n78 n86 n102
  have p4439 : (f 71 → f 79 → f 87 → False) := fun t71 t79 t87 => upper 71 72 79 87 (by decide) t71 (alt 7 (by simp) (by decide)) t79 t87
  have p4440 : (f 71 → f 79 → f 103 → False) := fun t71 t79 t103 => upper 71 72 79 103 (by decide) t71 (alt 7 (by simp) (by decide)) t79 t103
  have p4442 : (f 71 → f 87 → f 103 → False) := fun t71 t87 t103 => upper 71 72 87 103 (by decide) t71 (alt 7 (by simp) (by decide)) t87 t103
  have p4486 : (f 68 → f 71 → False) := fun t68 t71 => upper 72 8 68 71 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t71
  have p4489 : (f 71 → f 80 → False) := fun t71 t80 => upper 72 8 71 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t80
  have p4491 : (f 71 → f 88 → False) := fun t71 t88 => upper 72 8 71 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t88
  have p4505 : (f 68 → f 80 → False) := fun t68 t80 => upper 72 8 68 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t80
  have p4508 : (f 68 → f 104 → False) := fun t68 t104 => upper 72 8 68 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t104
  have p4511 : (f 80 → f 104 → False) := fun t80 t104 => upper 72 8 80 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t80 t104
  have p4512 : (f 88 → f 104 → False) := fun t88 t104 => upper 72 8 88 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t88 t104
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
  have p4597 : (f 74 → f 76 → f 90 → f 106 → False) := fun t74 t76 t90 t106 => upper 74 76 90 106 (by decide) t74 t76 t90 t106
  have p4603 : (f 74 → f 78 → f 90 → f 106 → False) := fun t74 t78 t90 t106 => upper 74 78 90 106 (by decide) t74 t78 t90 t106
  have p4609 : (f 10 → f 74 → f 90 → f 106 → False) := fun t10 t74 t90 t106 => upper 74 10 90 106 (by decide) t74 t10 t90 t106
  have p4615 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 76 → ¬f 78 → ¬f 90 → False) := fun n10 n66 n73 n74 n76 n78 n90 => sideFive 9 1 8 11 13 25 41 (by decide +kernel) n74 n10 n66 n73 n76 n78 n90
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
  have p4630 : (f 75 → f 76 → f 79 → f 107 → False) := fun t75 t76 t79 t107 => upper 75 76 79 107 (by decide) t75 t76 t79 t107
  have p4635 : (f 75 → f 76 → f 91 → f 107 → False) := fun t75 t76 t91 t107 => upper 75 76 91 107 (by decide) t75 t76 t91 t107
  have p4663 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 76 → ¬f 79 → ¬f 91 → False) := fun n11 n67 n73 n75 n76 n79 n91 => sideFive 10 2 8 11 14 26 42 (by decide +kernel) n75 n11 n67 n73 n76 n79 n91
  have p4666 : (f 75 → f 76 → f 91 → f 92 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=10 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=26 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=27 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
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
  have p4673 : (f 74 → f 75 → f 76 → f 92 → False) := fun t74 t75 t76 t92 => upper 76 74 75 92 (by decide) t76 t74 t75 t92
  have p4675 : (f 12 → f 74 → f 75 → f 76 → False) := fun t12 t74 t75 t76 => upper 76 12 74 75 (by decide) t76 t12 t74 t75
  have p4689 : (f 12 → f 74 → f 76 → f 80 → False) := fun t12 t74 t76 t80 => upper 76 12 74 80 (by decide) t76 t12 t74 t80
  have p4694 : (f 12 → f 74 → f 76 → f 92 → False) := fun t12 t74 t76 t92 => upper 76 12 74 92 (by decide) t76 t12 t74 t92
  have p4701 : (f 12 → f 76 → f 80 → f 108 → False) := fun t12 t76 t80 t108 => upper 76 12 80 108 (by decide) t76 t12 t80 t108
  have p4705 : (f 12 → f 76 → f 92 → f 108 → False) := fun t12 t76 t92 t108 => upper 76 12 92 108 (by decide) t76 t12 t92 t108
  have p4706 : (¬f 12 → ¬f 68 → ¬f 74 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False) := fun n12 n68 n74 n76 n80 n92 n108 => sideFive 11 3 9 15 27 43 10 (by decide +kernel) n76 n12 n68 n74 n80 n92 n108
  have p4707 : (¬f 12 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False) := fun n12 n68 n75 n76 n80 n92 n108 => sideFive 11 3 10 15 27 43 9 (by decide +kernel) n76 n12 n68 n75 n80 n92 n108
  have p4710 : (¬f 12 → ¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 108 → False) := fun n12 n68 n74 n75 n76 n80 n108 => sideFive 11 3 9 10 15 43 27 (by decide +kernel) n76 n12 n68 n74 n75 n80 n108
  have p4711 : (¬f 12 → ¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → False) := fun n12 n68 n74 n75 n76 n80 n92 => sideFive 11 3 9 10 15 27 43 (by decide +kernel) n76 n12 n68 n74 n75 n80 n92
  have p4720 : (f 78 → f 79 → False) := fun t78 t79 => upper 77 13 78 79 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t79
  have p4729 : (f 78 → f 93 → False) := fun t78 t93 => upper 77 13 78 93 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t93
  have p4730 : (f 78 → f 109 → False) := fun t78 t109 => upper 77 13 78 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t109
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
  have p4770 : (f 74 → f 78 → f 94 → False) := fun t74 t78 t94 => upper 78 74 77 94 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t94
  have p4771 : (f 74 → f 78 → f 110 → False) := fun t74 t78 t110 => upper 78 74 77 110 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t110
  have p4776 : (f 78 → f 94 → f 110 → False) := fun t78 t94 t110 => upper 78 77 94 110 (by decide) t78 (alt 12 (by simp) (by decide)) t94 t110
  have p4824 : (f 71 → f 75 → f 79 → False) := fun t71 t75 t79 => upper 79 71 75 77 (by decide) t79 t71 t75 (alt 12 (by simp) (by decide))
  have p4825 : (f 75 → f 79 → f 95 → False) := fun t75 t79 t95 => upper 79 75 77 95 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t95
  have p4826 : (f 75 → f 79 → f 111 → False) := fun t75 t79 t111 => upper 79 75 77 111 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t111
  have p4831 : (f 79 → f 95 → f 111 → False) := fun t79 t95 t111 => upper 79 77 95 111 (by decide) t79 (alt 12 (by simp) (by decide)) t95 t111
  have p4845 : (¬f 15 → ¬f 71 → ¬f 75 → f 79 → ¬f 80 → ¬f 95 → ¬f 111 → False) := fun n15 n71 n75 n79 n80 n95 n111 => sideFive 14 6 10 15 30 46 12 (by decide +kernel) n79 n15 n71 n75 n80 n95 n111
  have p4863 : (f 79 → f 80 → f 96 → False) := fun t79 t80 t96 => upper 80 72 79 96 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t96
  have p4873 : (f 78 → f 80 → f 96 → False) := fun t78 t80 t96 => upper 80 72 78 96 (by decide) t80 (alt 7 (by simp) (by decide)) t78 t96
  have p4874 : (f 78 → f 80 → f 112 → False) := fun t78 t80 t112 => upper 80 72 78 112 (by decide) t80 (alt 7 (by simp) (by decide)) t78 t112
  have p4879 : (f 76 → f 80 → f 96 → False) := fun t76 t80 t96 => upper 80 72 76 96 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t96
  have p4880 : (f 76 → f 80 → f 112 → False) := fun t76 t80 t112 => upper 80 72 76 112 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t112
  have p4885 : (f 80 → f 96 → f 112 → False) := fun t80 t96 t112 => upper 80 72 96 112 (by decide) t80 (alt 7 (by simp) (by decide)) t96 t112
  have p4985 : (¬f 18 → ¬f 66 → ¬f 81 → f 82 → ¬f 86 → ¬f 90 → ¬f 114 → False) := fun n18 n66 n81 n82 n86 n90 n114 => sideFive 17 1 16 21 25 49 19 (by decide +kernel) n82 n18 n66 n81 n86 n90 n114
  have p5002 : (f 83 → f 84 → f 87 → f 91 → False) := fun t83 t84 t87 t91 => upper 83 84 87 91 (by decide) t83 t84 t87 t91
  have p5005 : (f 19 → f 83 → f 84 → f 87 → False) := fun t19 t83 t84 t87 => upper 83 19 84 87 (by decide) t83 t19 t84 t87
  have p5032 : (¬f 19 → ¬f 67 → ¬f 81 → f 83 → ¬f 87 → ¬f 91 → ¬f 115 → False) := fun n19 n67 n81 n83 n87 n91 n115 => sideFive 18 2 16 22 26 50 19 (by decide +kernel) n83 n19 n67 n81 n87 n91 n115
  have p5077 : (f 20 → f 68 → f 84 → f 92 → False) := fun t20 t68 t84 t92 => upper 84 20 68 92 (by decide) t84 t20 t68 t92
  have p5078 : (f 20 → f 84 → f 92 → f 116 → False) := fun t20 t84 t92 t116 => upper 84 20 92 116 (by decide) t84 t20 t92 t116
  have p5080 : (¬f 20 → ¬f 68 → ¬f 82 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False) := fun n20 n68 n82 n84 n88 n92 n116 => sideFive 19 3 17 23 27 51 18 (by decide +kernel) n84 n20 n68 n82 n88 n92 n116
  have p5081 : (¬f 20 → ¬f 68 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False) := fun n20 n68 n83 n84 n88 n92 n116 => sideFive 19 3 18 23 27 51 17 (by decide +kernel) n84 n20 n68 n83 n88 n92 n116
  have p5082 : (¬f 20 → ¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 92 → ¬f 116 → False) := fun n20 n68 n82 n83 n84 n92 n116 => sideFive 19 3 17 18 27 51 23 (by decide +kernel) n84 n20 n68 n82 n83 n92 n116
  have p5083 : (¬f 20 → ¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 88 → ¬f 116 → False) := fun n20 n68 n82 n83 n84 n88 n116 => sideFive 19 3 17 18 23 51 27 (by decide +kernel) n84 n20 n68 n82 n83 n88 n116
  have p5084 : (¬f 20 → ¬f 82 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False) := fun n20 n82 n83 n84 n88 n92 n116 => sideFive 19 17 18 23 27 51 3 (by decide +kernel) n84 n20 n82 n83 n88 n92 n116
  have p5085 : (¬f 20 → ¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → False) := fun n20 n68 n82 n83 n84 n88 n92 => sideFive 19 3 17 18 23 27 51 (by decide +kernel) n84 n20 n68 n82 n83 n88 n92
  have p5234 : (f 84 → f 87 → f 88 → False) := fun t84 t87 t88 => upper 88 72 84 87 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t87
  have p5240 : (f 87 → f 88 → f 120 → False) := fun t87 t88 t120 => upper 88 72 87 120 (by decide) t88 (alt 7 (by simp) (by decide)) t87 t120
  have p5253 : (f 84 → f 88 → f 96 → False) := fun t84 t88 t96 => upper 88 72 84 96 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t96
  have p5256 : (f 84 → f 88 → f 120 → False) := fun t84 t88 t120 => upper 88 72 84 120 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t120
  have p5259 : (f 88 → f 96 → f 120 → False) := fun t88 t96 t120 => upper 88 72 96 120 (by decide) t88 (alt 7 (by simp) (by decide)) t96 t120
  have p5328 : (f 74 → f 82 → f 89 → f 90 → False) := fun t74 t82 t89 t90 => upper 90 74 82 89 (by decide) t90 t74 t82 t89
  have p5342 : (f 26 → f 74 → f 90 → f 92 → False) := fun t26 t74 t90 t92 => upper 90 26 74 92 (by decide) t90 t26 t74 t92
  have p5348 : (f 26 → f 74 → f 90 → f 94 → False) := fun t26 t74 t90 t94 => upper 90 26 74 94 (by decide) t90 t26 t74 t94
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
  have p5377 : (f 27 → f 75 → f 91 → f 92 → False) := fun t27 t75 t91 t92 => upper 91 27 75 92 (by decide) t91 t27 t75 t92
  have p5389 : (f 75 → f 83 → f 91 → f 95 → False) := fun t75 t83 t91 t95 => upper 91 75 83 95 (by decide) t91 t75 t83 t95
  have p5390 : (f 83 → f 91 → f 95 → f 123 → False) := fun t83 t91 t95 t123 => upper 91 83 95 123 (by decide) t91 t83 t95 t123
  have p5393 : (f 27 → f 75 → f 91 → f 95 → False) := fun t27 t75 t91 t95 => upper 91 27 75 95 (by decide) t91 t27 t75 t95
  have p5394 : (f 27 → f 91 → f 95 → f 123 → False) := fun t27 t91 t95 t123 => upper 91 27 95 123 (by decide) t91 t27 t95 t123
  have p5396 : (f 27 → f 75 → f 83 → f 91 → False) := fun t27 t75 t83 t91 => upper 91 27 75 83 (by decide) t91 t27 t75 t83
  have p5404 : (¬f 27 → ¬f 75 → ¬f 83 → ¬f 89 → f 91 → ¬f 92 → ¬f 95 → False) := fun n27 n75 n83 n89 n91 n92 n95 => sideFive 26 10 18 24 27 30 58 (by decide +kernel) n91 n27 n75 n83 n89 n92 n95
  have p5406 : (f 91 → f 92 → f 95 → f 96 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=26 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=27 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=30 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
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
  have p5409 : (f 90 → f 91 → f 92 → f 96 → False) := fun t90 t91 t92 t96 => upper 92 90 91 96 (by decide) t92 t90 t91 t96
  have p5410 : (f 84 → f 90 → f 91 → f 92 → False) := fun t84 t90 t91 t92 => upper 92 84 90 91 (by decide) t92 t84 t90 t91
  have p5412 : (f 90 → f 91 → f 92 → f 124 → False) := fun t90 t91 t92 t124 => upper 92 90 91 124 (by decide) t92 t90 t91 t124
  have p5414 : (f 84 → f 91 → f 92 → f 96 → False) := fun t84 t91 t92 t96 => upper 92 84 91 96 (by decide) t92 t84 t91 t96
  have p5415 : (f 76 → f 91 → f 92 → f 96 → False) := fun t76 t91 t92 t96 => upper 92 76 91 96 (by decide) t92 t76 t91 t96
  have p5416 : (f 91 → f 92 → f 96 → f 124 → False) := fun t91 t92 t96 t124 => upper 92 91 96 124 (by decide) t92 t91 t96 t124
  have p5417 : (f 28 → f 91 → f 92 → f 96 → False) := fun t28 t91 t92 t96 => upper 92 28 91 96 (by decide) t92 t28 t91 t96
  have p5418 : (f 76 → f 84 → f 91 → f 92 → False) := fun t76 t84 t91 t92 => upper 92 76 84 91 (by decide) t92 t76 t84 t91
  have p5419 : (f 84 → f 91 → f 92 → f 124 → False) := fun t84 t91 t92 t124 => upper 92 84 91 124 (by decide) t92 t84 t91 t124
  have p5421 : (f 76 → f 91 → f 92 → f 124 → False) := fun t76 t91 t92 t124 => upper 92 76 91 124 (by decide) t92 t76 t91 t124
  have p5424 : (f 84 → f 90 → f 92 → f 96 → False) := fun t84 t90 t92 t96 => upper 92 84 90 96 (by decide) t92 t84 t90 t96
  have p5425 : (f 76 → f 90 → f 92 → f 96 → False) := fun t76 t90 t92 t96 => upper 92 76 90 96 (by decide) t92 t76 t90 t96
  have p5426 : (f 90 → f 92 → f 96 → f 124 → False) := fun t90 t92 t96 t124 => upper 92 90 96 124 (by decide) t92 t90 t96 t124
  have p5428 : (f 76 → f 84 → f 90 → f 92 → False) := fun t76 t84 t90 t92 => upper 92 76 84 90 (by decide) t92 t76 t84 t90
  have p5434 : (f 76 → f 84 → f 92 → f 96 → False) := fun t76 t84 t92 t96 => upper 92 76 84 96 (by decide) t92 t76 t84 t96
  have p5435 : (f 84 → f 92 → f 96 → f 124 → False) := fun t84 t92 t96 t124 => upper 92 84 96 124 (by decide) t92 t84 t96 t124
  have p5437 : (f 76 → f 92 → f 96 → f 124 → False) := fun t76 t92 t96 t124 => upper 92 76 96 124 (by decide) t92 t76 t96 t124
  have p5438 : (f 28 → f 76 → f 92 → f 96 → False) := fun t28 t76 t92 t96 => upper 92 28 76 96 (by decide) t92 t28 t76 t96
  have p5446 : (¬f 28 → ¬f 76 → ¬f 84 → ¬f 90 → ¬f 91 → f 92 → ¬f 124 → False) := fun n28 n76 n84 n90 n91 n92 n124 => sideFive 27 11 19 25 26 59 31 (by decide +kernel) n92 n28 n76 n84 n90 n91 n124
  have p5454 : (f 93 → f 94 → f 95 → False) := fun t93 t94 t95 => upper 93 77 94 95 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t95
  have p5464 : (f 93 → f 94 → f 125 → False) := fun t93 t94 t125 => upper 93 77 94 125 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t125
  have p5468 : (f 89 → f 93 → f 95 → False) := fun t89 t93 t95 => upper 93 77 89 95 (by decide) t93 (alt 12 (by simp) (by decide)) t89 t95
  have p5471 : (f 85 → f 93 → f 95 → False) := fun t85 t93 t95 => upper 93 77 85 95 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t95
  have p5474 : (f 93 → f 95 → f 125 → False) := fun t93 t95 t125 => upper 93 77 95 125 (by decide) t93 (alt 12 (by simp) (by decide)) t95 t125
  have p5497 : (f 90 → f 93 → f 94 → f 96 → False) := fun t90 t93 t94 t96 => upper 94 90 93 96 (by decide) t94 t90 t93 t96
  have p5500 : (f 93 → f 94 → f 96 → f 126 → False) := fun t93 t94 t96 t126 => upper 94 93 96 126 (by decide) t94 t93 t96 t126
  have p5513 : (f 78 → f 90 → f 94 → f 96 → False) := fun t78 t90 t94 t96 => upper 94 78 90 96 (by decide) t94 t78 t90 t96
  have p5514 : (f 90 → f 94 → f 96 → f 126 → False) := fun t90 t94 t96 t126 => upper 94 90 96 126 (by decide) t94 t90 t96 t126
  have p5519 : (f 78 → f 94 → f 96 → f 126 → False) := fun t78 t94 t96 t126 => upper 94 78 96 126 (by decide) t94 t78 t96 t126
  have p5540 : (f 91 → f 93 → f 95 → f 96 → False) := fun t91 t93 t95 t96 => upper 95 91 93 96 (by decide) t95 t91 t93 t96
  have p5543 : (f 93 → f 95 → f 96 → f 127 → False) := fun t93 t95 t96 t127 => upper 95 93 96 127 (by decide) t95 t93 t96 t127
  have p5545 : (f 87 → f 91 → f 95 → f 96 → False) := fun t87 t91 t95 t96 => upper 95 87 91 96 (by decide) t95 t87 t91 t96
  have p5546 : (f 79 → f 91 → f 95 → f 96 → False) := fun t79 t91 t95 t96 => upper 95 79 91 96 (by decide) t95 t79 t91 t96
  have p5547 : (f 91 → f 95 → f 96 → f 127 → False) := fun t91 t95 t96 t127 => upper 95 91 96 127 (by decide) t95 t91 t96 t127
  have p5548 : (f 31 → f 91 → f 95 → f 96 → False) := fun t31 t91 t95 t96 => upper 95 31 91 96 (by decide) t95 t31 t91 t96
  have p5550 : (f 87 → f 95 → f 96 → f 127 → False) := fun t87 t95 t96 t127 => upper 95 87 96 127 (by decide) t95 t87 t96 t127
  have p5552 : (f 79 → f 95 → f 96 → f 127 → False) := fun t79 t95 t96 t127 => upper 95 79 96 127 (by decide) t95 t79 t96 t127
  have p5554 : (f 31 → f 95 → f 96 → f 127 → False) := fun t31 t95 t96 t127 => upper 95 31 96 127 (by decide) t95 t31 t96 t127
  have p5575 : (¬f 31 → ¬f 79 → ¬f 87 → ¬f 91 → ¬f 93 → f 95 → ¬f 127 → False) := fun n31 n79 n87 n91 n93 n95 n127 => sideFive 30 14 22 26 28 62 31 (by decide +kernel) n95 n31 n79 n87 n91 n93 n127
  have p5618 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → f 96 → ¬f 128 → False) := fun n32 n80 n88 n92 n94 n96 n128 => sideFive 31 15 23 27 29 63 30 (by decide +kernel) n96 n32 n80 n88 n92 n94 n128
  have p5619 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 95 → f 96 → ¬f 128 → False) := fun n32 n80 n88 n92 n95 n96 n128 => sideFive 31 15 23 27 30 63 29 (by decide +kernel) n96 n32 n80 n88 n92 n95 n128
  have p5620 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False) := fun n32 n80 n88 n94 n95 n96 n128 => sideFive 31 15 23 29 30 63 27 (by decide +kernel) n96 n32 n80 n88 n94 n95 n128
  have p5622 : (¬f 32 → ¬f 88 → ¬f 92 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False) := fun n32 n88 n92 n94 n95 n96 n128 => sideFive 31 23 27 29 30 63 15 (by decide +kernel) n96 n32 n88 n92 n94 n95 n128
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
  have p5805 : (f 36 → f 100 → f 108 → f 116 → False) := fun t36 t100 t108 t116 => upper 100 36 108 116 (by decide) t100 t36 t108 t116
  have p5942 : (f 71 → f 103 → f 111 → f 119 → False) := fun t71 t103 t111 t119 => upper 103 71 111 119 (by decide) t103 t71 t111 t119
  have p5949 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 119 → False) := fun n39 n71 n99 n101 n103 n104 n119 => sideFive 38 6 34 36 39 54 46 (by decide +kernel) n103 n39 n71 n99 n101 n104 n119
  have p5950 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → False) := fun n39 n71 n99 n101 n103 n104 n111 => sideFive 38 6 34 36 39 46 54 (by decide +kernel) n103 n39 n71 n99 n101 n104 n111
  have p5951 : (¬f 39 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False) := fun n39 n99 n101 n103 n104 n111 n119 => sideFive 38 34 36 39 46 54 6 (by decide +kernel) n103 n39 n99 n101 n104 n111 n119
  have p5952 : (¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False) := by
    intro n71 n99 n101 n103 n104 n111 n119
    have r := n103
    change ∃ i, (z i).2.val=38 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (38 : Fin 64)) := by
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
        · exact (n119 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p5968 : (f 103 → f 104 → f 120 → False) := fun t103 t104 t120 => upper 104 72 103 120 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t120
  have p5984 : (f 100 → f 104 → f 120 → False) := fun t100 t104 t120 => upper 104 72 100 120 (by decide) t104 (alt 7 (by simp) (by decide)) t100 t120
  have p5987 : (f 104 → f 112 → f 120 → False) := fun t104 t112 t120 => upper 104 72 112 120 (by decide) t104 (alt 7 (by simp) (by decide)) t112 t120
  have p6069 : (f 74 → f 106 → f 108 → f 122 → False) := fun t74 t106 t108 t122 => upper 106 74 108 122 (by decide) t106 t74 t108 t122
  have p6075 : (f 74 → f 106 → f 110 → f 122 → False) := fun t74 t106 t110 t122 => upper 106 74 110 122 (by decide) t106 t74 t110 t122
  have p6083 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 110 → ¬f 122 → False) := fun n42 n74 n98 n105 n106 n110 n122 => sideFive 41 9 33 40 45 57 43 (by decide +kernel) n106 n42 n74 n98 n105 n110 n122
  have p6084 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 122 → False) := fun n42 n74 n98 n105 n106 n108 n122 => sideFive 41 9 33 40 43 57 45 (by decide +kernel) n106 n42 n74 n98 n105 n108 n122
  have p6086 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → False) := fun n42 n74 n98 n105 n106 n108 n110 => sideFive 41 9 33 40 43 45 57 (by decide +kernel) n106 n42 n74 n98 n105 n108 n110
  have p6087 : (¬f 42 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → ¬f 122 → False) := fun n42 n98 n105 n106 n108 n110 n122 => sideFive 41 33 40 43 45 57 9 (by decide +kernel) n106 n42 n98 n105 n108 n110 n122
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
  have p6098 : (f 107 → f 108 → f 111 → f 123 → False) := fun t107 t108 t111 t123 => upper 107 108 111 123 (by decide) t107 t108 t111 t123
  have p6104 : (f 75 → f 107 → f 108 → f 123 → False) := fun t75 t107 t108 t123 => upper 107 75 108 123 (by decide) t107 t75 t108 t123
  have p6127 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 111 → ¬f 123 → False) := fun n43 n75 n99 n105 n107 n111 n123 => sideFive 42 10 34 40 46 58 43 (by decide +kernel) n107 n43 n75 n99 n105 n111 n123
  have p6129 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 123 → False) := fun n43 n75 n99 n105 n107 n108 n123 => sideFive 42 10 34 40 43 58 46 (by decide +kernel) n107 n43 n75 n99 n105 n108 n123
  have p6131 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → False) := fun n43 n75 n99 n105 n107 n108 n111 => sideFive 42 10 34 40 43 46 58 (by decide +kernel) n107 n43 n75 n99 n105 n108 n111
  have p6132 : (¬f 43 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → ¬f 123 → False) := fun n43 n99 n105 n107 n108 n111 n123 => sideFive 42 34 40 43 46 58 10 (by decide +kernel) n107 n43 n99 n105 n108 n111 n123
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
  have p6136 : (f 107 → f 111 → f 123 → f 127 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=46 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=58 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=62 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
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
  have p6137 : (f 106 → f 107 → f 108 → f 112 → False) := fun t106 t107 t108 t112 => upper 108 106 107 112 (by decide) t108 t106 t107 t112
  have p6138 : (f 100 → f 106 → f 107 → f 108 → False) := fun t100 t106 t107 t108 => upper 108 100 106 107 (by decide) t108 t100 t106 t107
  have p6139 : (f 106 → f 107 → f 108 → f 124 → False) := fun t106 t107 t108 t124 => upper 108 106 107 124 (by decide) t108 t106 t107 t124
  have p6140 : (f 76 → f 106 → f 107 → f 108 → False) := fun t76 t106 t107 t108 => upper 108 76 106 107 (by decide) t108 t76 t106 t107
  have p6152 : (f 100 → f 106 → f 108 → f 112 → False) := fun t100 t106 t108 t112 => upper 108 100 106 112 (by decide) t108 t100 t106 t112
  have p6153 : (f 106 → f 108 → f 112 → f 124 → False) := fun t106 t108 t112 t124 => upper 108 106 112 124 (by decide) t108 t106 t112 t124
  have p6154 : (f 76 → f 106 → f 108 → f 112 → False) := fun t76 t106 t108 t112 => upper 108 76 106 112 (by decide) t108 t76 t106 t112
  have p6155 : (f 44 → f 106 → f 108 → f 112 → False) := fun t44 t106 t108 t112 => upper 108 44 106 112 (by decide) t108 t44 t106 t112
  have p6156 : (f 100 → f 106 → f 108 → f 124 → False) := fun t100 t106 t108 t124 => upper 108 100 106 124 (by decide) t108 t100 t106 t124
  have p6159 : (f 76 → f 106 → f 108 → f 124 → False) := fun t76 t106 t108 t124 => upper 108 76 106 124 (by decide) t108 t76 t106 t124
  have p6160 : (f 44 → f 106 → f 108 → f 124 → False) := fun t44 t106 t108 t124 => upper 108 44 106 124 (by decide) t108 t44 t106 t124
  have p6161 : (f 44 → f 76 → f 106 → f 108 → False) := fun t44 t76 t106 t108 => upper 108 44 76 106 (by decide) t108 t44 t76 t106
  have p6173 : (¬f 44 → ¬f 76 → ¬f 100 → ¬f 107 → f 108 → ¬f 112 → ¬f 124 → False) := fun n44 n76 n100 n107 n108 n112 n124 => sideFive 43 11 35 42 47 59 41 (by decide +kernel) n108 n44 n76 n100 n107 n112 n124
  have p6202 : (f 109 → f 111 → f 125 → False) := fun t109 t111 t125 => upper 109 77 111 125 (by decide) t109 (alt 12 (by simp) (by decide)) t111 t125
  have p6220 : (¬f 45 → ¬f 101 → ¬f 105 → f 109 → ¬f 110 → ¬f 111 → ¬f 125 → False) := fun n45 n101 n105 n109 n110 n111 n125 => sideFive 44 36 40 45 46 60 12 (by decide +kernel) n109 n45 n101 n105 n110 n111 n125
  have p6225 : (f 106 → f 109 → f 110 → f 112 → False) := fun t106 t109 t110 t112 => upper 110 106 109 112 (by decide) t110 t106 t109 t112
  have p6231 : (f 106 → f 109 → f 110 → f 126 → False) := fun t106 t109 t110 t126 => upper 110 106 109 126 (by decide) t110 t106 t109 t126
  have p6241 : (f 106 → f 110 → f 112 → f 126 → False) := fun t106 t110 t112 t126 => upper 110 106 112 126 (by decide) t110 t106 t112 t126
  have p6242 : (f 78 → f 106 → f 110 → f 112 → False) := fun t78 t106 t110 t112 => upper 110 78 106 112 (by decide) t110 t78 t106 t112
  have p6253 : (f 78 → f 106 → f 110 → f 126 → False) := fun t78 t106 t110 t126 => upper 110 78 106 126 (by decide) t110 t78 t106 t126
  have p6268 : (f 107 → f 109 → f 111 → f 112 → False) := fun t107 t109 t111 t112 => upper 111 107 109 112 (by decide) t111 t107 t109 t112
  have p6269 : (f 103 → f 109 → f 111 → f 112 → False) := fun t103 t109 t111 t112 => upper 111 103 109 112 (by decide) t111 t103 t109 t112
  have p6270 : (f 109 → f 111 → f 112 → f 127 → False) := fun t109 t111 t112 t127 => upper 111 109 112 127 (by decide) t111 t109 t112 t127
  have p6274 : (f 107 → f 111 → f 112 → f 127 → False) := fun t107 t111 t112 t127 => upper 111 107 112 127 (by decide) t111 t107 t112 t127
  have p6275 : (f 79 → f 107 → f 111 → f 112 → False) := fun t79 t107 t111 t112 => upper 111 79 107 112 (by decide) t111 t79 t107 t112
  have p6277 : (f 103 → f 111 → f 112 → f 127 → False) := fun t103 t111 t112 t127 => upper 111 103 112 127 (by decide) t111 t103 t112 t127
  have p6278 : (f 79 → f 103 → f 111 → f 112 → False) := fun t79 t103 t111 t112 => upper 111 79 103 112 (by decide) t111 t79 t103 t112
  have p6279 : (f 47 → f 103 → f 111 → f 112 → False) := fun t47 t103 t111 t112 => upper 111 47 103 112 (by decide) t111 t47 t103 t112
  have p6280 : (f 79 → f 111 → f 112 → f 127 → False) := fun t79 t111 t112 t127 => upper 111 79 112 127 (by decide) t111 t79 t112 t127
  have p6281 : (f 47 → f 111 → f 112 → f 127 → False) := fun t47 t111 t112 t127 => upper 111 47 112 127 (by decide) t111 t47 t112 t127
  have p6284 : (f 107 → f 109 → f 111 → f 127 → False) := fun t107 t109 t111 t127 => upper 111 107 109 127 (by decide) t111 t107 t109 t127
  have p6286 : (f 47 → f 107 → f 109 → f 111 → False) := fun t47 t107 t109 t111 => upper 111 47 107 109 (by decide) t111 t47 t107 t109
  have p6293 : (f 103 → f 107 → f 111 → f 127 → False) := fun t103 t107 t111 t127 => upper 111 103 107 127 (by decide) t111 t103 t107 t127
  have p6296 : (f 79 → f 107 → f 111 → f 127 → False) := fun t79 t107 t111 t127 => upper 111 79 107 127 (by decide) t111 t79 t107 t127
  have p6297 : (f 47 → f 107 → f 111 → f 127 → False) := fun t47 t107 t111 t127 => upper 111 47 107 127 (by decide) t111 t47 t107 t127
  have p6315 : (f 48 → f 110 → f 111 → f 112 → False) := fun t48 t110 t111 t112 => upper 112 48 110 111 (by decide) t112 t48 t110 t111
  have p6318 : (f 80 → f 108 → f 111 → f 112 → False) := fun t80 t108 t111 t112 => upper 112 80 108 111 (by decide) t112 t80 t108 t111
  have p6319 : (f 48 → f 108 → f 111 → f 112 → False) := fun t48 t108 t111 t112 => upper 112 48 108 111 (by decide) t112 t48 t108 t111
  have p6332 : (f 48 → f 104 → f 110 → f 112 → False) := fun t48 t104 t110 t112 => upper 112 48 104 110 (by decide) t112 t48 t104 t110
  have p6335 : (f 48 → f 80 → f 110 → f 112 → False) := fun t48 t80 t110 t112 => upper 112 48 80 110 (by decide) t112 t48 t80 t110
  have p6346 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → f 112 → ¬f 128 → False) := fun n48 n80 n104 n108 n110 n112 n128 => sideFive 47 15 39 43 45 63 46 (by decide +kernel) n112 n48 n80 n104 n108 n110 n128
  have p6348 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False) := fun n48 n80 n104 n110 n111 n112 n128 => sideFive 47 15 39 45 46 63 43 (by decide +kernel) n112 n48 n80 n104 n110 n111 n128
  have p6349 : (¬f 48 → ¬f 80 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False) := fun n48 n80 n108 n110 n111 n112 n128 => sideFive 47 15 43 45 46 63 39 (by decide +kernel) n112 n48 n80 n108 n110 n111 n128
  have p6351 : (¬f 48 → ¬f 104 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False) := fun n48 n104 n108 n110 n111 n112 n128 => sideFive 47 39 43 45 46 63 15 (by decide +kernel) n112 n48 n104 n108 n110 n111 n128
  have p6352 : (¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False) := by
    intro n80 n104 n108 n110 n111 n112 n128
    have r := n112
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (47 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (47 ^^^ q.val) = true →
            q.val=15 ∨ q.val=39 ∨ q.val=43 ∨ q.val=45 ∨ q.val=46 ∨ q.val=63 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n80 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        · exact (n110 ⟨j,t,sj⟩).elim
        · exact (n111 ⟨j,t,sj⟩).elim
        · exact (n128 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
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
  have p6519 : (f 84 → f 100 → f 116 → f 120 → False) := fun t84 t100 t116 t120 => upper 116 84 100 120 (by decide) t116 t84 t100 t120
  have p6521 : (f 52 → f 84 → f 116 → f 120 → False) := fun t52 t84 t116 t120 => upper 116 52 84 120 (by decide) t116 t52 t84 t120
  have p6528 : (¬f 52 → ¬f 84 → ¬f 100 → ¬f 114 → ¬f 115 → f 116 → ¬f 124 → False) := fun n52 n84 n100 n114 n115 n116 n124 => sideFive 51 19 35 49 50 59 55 (by decide +kernel) n116 n52 n84 n100 n114 n115 n124
  have p6598 : (f 102 → f 118 → f 120 → f 126 → False) := fun t102 t118 t120 t126 => upper 118 102 120 126 (by decide) t118 t102 t120 t126
  have p6599 : (f 86 → f 118 → f 120 → f 126 → False) := fun t86 t118 t120 t126 => upper 118 86 120 126 (by decide) t118 t86 t120 t126
  have p6600 : (f 54 → f 118 → f 120 → f 126 → False) := fun t54 t118 t120 t126 => upper 118 54 120 126 (by decide) t118 t54 t120 t126
  have p6621 : (f 118 → f 120 → f 126 → f 128 → False) := by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=53 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩ := h0
    change ∃ i, (z i).2.val=55 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩ := h1
    change ∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩ := h2
    change ∃ i, (z i).2.val=63 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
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
  have p6631 : (f 103 → f 119 → f 120 → f 127 → False) := fun t103 t119 t120 t127 => upper 119 103 120 127 (by decide) t119 t103 t120 t127
  have p6632 : (f 87 → f 119 → f 120 → f 127 → False) := fun t87 t119 t120 t127 => upper 119 87 120 127 (by decide) t119 t87 t120 t127
  have p6634 : (f 87 → f 103 → f 119 → f 120 → False) := fun t87 t103 t119 t120 => upper 119 87 103 120 (by decide) t119 t87 t103 t120
  have p6635 : (f 55 → f 103 → f 119 → f 120 → False) := fun t55 t103 t119 t120 => upper 119 55 103 120 (by decide) t119 t55 t103 t120
  have p6636 : (f 55 → f 87 → f 119 → f 120 → False) := fun t55 t87 t119 t120 => upper 119 55 87 120 (by decide) t119 t55 t87 t120
  have p6669 : (f 56 → f 118 → f 119 → f 120 → False) := fun t56 t118 t119 t120 => upper 120 56 118 119 (by decide) t120 t56 t118 t119
  have p6701 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 119 → f 120 → ¬f 128 → False) := fun n56 n88 n104 n116 n119 n120 n128 => sideFive 55 23 39 51 54 63 53 (by decide +kernel) n120 n56 n88 n104 n116 n119 n128
  have p6768 : (f 106 → f 122 → f 124 → f 126 → False) := fun t106 t122 t124 t126 => upper 122 106 124 126 (by decide) t122 t106 t124 t126
  have p6774 : (f 90 → f 106 → f 122 → f 124 → False) := fun t90 t106 t122 t124 => upper 122 90 106 124 (by decide) t122 t90 t106 t124
  have p6780 : (f 90 → f 106 → f 122 → f 126 → False) := fun t90 t106 t122 t126 => upper 122 90 106 126 (by decide) t122 t90 t106 t126
  have p6781 : (f 58 → f 106 → f 122 → f 126 → False) := fun t58 t106 t122 t126 => upper 122 58 106 126 (by decide) t122 t58 t106 t126
  have p6786 : (f 58 → f 90 → f 106 → f 122 → False) := fun t58 t90 t106 t122 => upper 122 58 90 106 (by decide) t122 t58 t90 t106
  have p6801 : (f 107 → f 123 → f 124 → f 127 → False) := fun t107 t123 t124 t127 => upper 123 107 124 127 (by decide) t123 t107 t124 t127
  have p6802 : (f 91 → f 123 → f 124 → f 127 → False) := fun t91 t123 t124 t127 => upper 123 91 124 127 (by decide) t123 t91 t124 t127
  have p6807 : (f 91 → f 107 → f 123 → f 124 → False) := fun t91 t107 t123 t124 => upper 123 91 107 124 (by decide) t123 t91 t107 t124
  have p6823 : (f 91 → f 107 → f 123 → f 127 → False) := fun t91 t107 t123 t127 => upper 123 91 107 127 (by decide) t123 t91 t107 t127
  have p6824 : (f 59 → f 107 → f 123 → f 127 → False) := fun t59 t107 t123 t127 => upper 123 59 107 127 (by decide) t123 t59 t107 t127
  have p6830 : (¬f 59 → ¬f 91 → ¬f 107 → ¬f 115 → ¬f 121 → f 123 → ¬f 127 → False) := fun n59 n91 n107 n115 n121 n123 n127 => sideFive 58 26 42 50 56 62 59 (by decide +kernel) n123 n59 n91 n107 n115 n121 n127
  have p6873 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → f 124 → ¬f 128 → False) := fun n60 n92 n108 n116 n122 n124 n128 => sideFive 59 27 43 51 57 63 58 (by decide +kernel) n124 n60 n92 n108 n116 n122 n128
  have p6874 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 123 → f 124 → ¬f 128 → False) := fun n60 n92 n108 n116 n123 n124 n128 => sideFive 59 27 43 51 58 63 57 (by decide +kernel) n124 n60 n92 n108 n116 n123 n128
  have p6876 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False) := fun n60 n92 n108 n122 n123 n124 n128 => sideFive 59 27 43 57 58 63 51 (by decide +kernel) n124 n60 n92 n108 n122 n123 n128
  have p6877 : (¬f 60 → ¬f 92 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False) := fun n60 n92 n116 n122 n123 n124 n128 => sideFive 59 27 51 57 58 63 43 (by decide +kernel) n124 n60 n92 n116 n122 n123 n128
  have p6878 : (¬f 60 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False) := fun n60 n108 n116 n122 n123 n124 n128 => sideFive 59 43 51 57 58 63 27 (by decide +kernel) n124 n60 n108 n116 n122 n123 n128
  have p6879 : (¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False) := by
    intro n92 n108 n116 n122 n123 n124 n128
    have r := n124
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩ := r
    have diff : (z i).1 ≠ (z 0).1 := by intro eq; simp [eq] at si
    have l : i ≠ 0 := by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51 := by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (59 : Fin 64)) := by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1 := by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (59 ^^^ q.val) = true →
            q.val=27 ∨ q.val=43 ∨ q.val=51 ∨ q.val=57 ∨ q.val=58 ∨ q.val=63 := by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n92 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        · exact (n116 ⟨j,t,sj⟩).elim
        · exact (n122 ⟨j,t,sj⟩).elim
        · exact (n123 ⟨j,t,sj⟩).elim
        · exact (n128 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1 := by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
    have eq := h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1 := congrArg Fin.val eq
    omega
  have p6882 : (f 109 → f 125 → f 126 → f 127 → False) := fun t109 t125 t126 t127 => upper 125 109 126 127 (by decide) t125 t109 t126 t127
  have p6883 : (f 93 → f 125 → f 126 → f 127 → False) := fun t93 t125 t126 t127 => upper 125 93 126 127 (by decide) t125 t93 t126 t127
  have p6915 : (¬f 61 → ¬f 93 → ¬f 109 → ¬f 117 → ¬f 121 → f 125 → ¬f 127 → False) := fun n61 n93 n109 n117 n121 n125 n127 => sideFive 60 28 44 52 56 62 61 (by decide +kernel) n125 n61 n93 n109 n117 n121 n127
  have p6930 : (f 94 → f 122 → f 125 → f 126 → False) := fun t94 t122 t125 t126 => upper 126 94 122 125 (by decide) t126 t94 t122 t125
  have p6935 : (f 94 → f 110 → f 125 → f 126 → False) := fun t94 t110 t125 t126 => upper 126 94 110 125 (by decide) t126 t94 t110 t125
  have p6949 : (f 94 → f 118 → f 122 → f 126 → False) := fun t94 t118 t122 t126 => upper 126 94 118 122 (by decide) t126 t94 t118 t122
  have p6950 : (f 62 → f 118 → f 122 → f 126 → False) := fun t62 t118 t122 t126 => upper 126 62 118 122 (by decide) t126 t62 t118 t122
  have p6954 : (f 94 → f 110 → f 118 → f 126 → False) := fun t94 t110 t118 t126 => upper 126 94 110 118 (by decide) t126 t94 t110 t118
  have p6961 : (¬f 62 → ¬f 94 → ¬f 110 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False) := fun n62 n94 n110 n122 n125 n126 n128 => sideFive 61 29 45 57 60 63 53 (by decide +kernel) n126 n62 n94 n110 n122 n125 n128
  have p6991 : (f 95 → f 119 → f 123 → f 127 → False) := fun t95 t119 t123 t127 => upper 127 95 119 123 (by decide) t127 t95 t119 t123
  have p6996 : (f 95 → f 111 → f 119 → f 127 → False) := fun t95 t111 t119 t127 => upper 127 95 111 119 (by decide) t127 t95 t111 t119
  have p7001 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 119 → ¬f 123 → f 127 → ¬f 128 → False) := fun n63 n95 n111 n119 n123 n127 n128 => sideFive 62 30 46 54 58 63 60 (by decide +kernel) n127 n63 n95 n111 n119 n123 n128
  have p7002 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 119 → ¬f 125 → f 127 → ¬f 128 → False) := fun n63 n95 n111 n119 n125 n127 n128 => sideFive 62 30 46 54 60 63 58 (by decide +kernel) n127 n63 n95 n111 n119 n125 n128
  have p7003 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 123 → ¬f 125 → f 127 → ¬f 128 → False) := fun n63 n95 n111 n123 n125 n127 n128 => sideFive 62 30 46 58 60 63 54 (by decide +kernel) n127 n63 n95 n111 n123 n125 n128
  have p7004 : (¬f 63 → ¬f 95 → ¬f 119 → ¬f 123 → ¬f 125 → f 127 → ¬f 128 → False) := fun n63 n95 n119 n123 n125 n127 n128 => sideFive 62 30 54 58 60 63 46 (by decide +kernel) n127 n63 n95 n119 n123 n125 n128
  have p7075 : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False) := by
    intro n9 n10 n11 n17 n18 n19 n20 n21 n22 n24 n25 n26 n27 n29 n30 n31 n33 n34 n35 n36 n37 n38 n40 n41 n42 n43 n46 n47 n51 n53 n54 n55 n57 n58 n59 n60 n61 n62 n63
    apply extras 45 (by decide)
    intro x hx ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact n9
    · exact n10
    · exact n11
    · exact n17
    · exact n18
    · exact n19
    · exact n20
    · exact n21
    · exact n22
    · exact n24
    · exact n25
    · exact n26
    · exact n27
    · exact n29
    · exact n30
    · exact n31
    · exact n33
    · exact n34
    · exact n35
    · exact n36
    · exact n37
    · exact n38
    · exact n40
    · exact n41
    · exact n42
    · exact n43
    · exact (ne rfl).elim
    · exact n46
    · exact n47
    · exact n51
    · exact n53
    · exact n54
    · exact n55
    · exact n57
    · exact n58
    · exact n59
    · exact n60
    · exact n61
    · exact n62
    · exact n63
  have p7090 : (¬f 74 → f 202 → False) := by
    intro n q
    exact n (cross1 9 (by decide) q)
  have p7091 : (¬f 11 → f 203 → False) := by
    intro n q
    exact n (cross0 10 (by decide) q)
  have p7094 : (¬f 76 → f 204 → False) := by
    intro n q
    exact n (cross1 11 (by decide) q)
  have p7096 : (¬f 82 → f 210 → False) := by
    intro n q
    exact n (cross1 17 (by decide) q)
  have p7098 : (¬f 83 → f 211 → False) := by
    intro n q
    exact n (cross1 18 (by decide) q)
  have p7099 : (¬f 20 → f 212 → False) := by
    intro n q
    exact n (cross0 19 (by decide) q)
  have p7102 : (¬f 85 → f 213 → False) := by
    intro n q
    exact n (cross1 20 (by decide) q)
  have p7104 : (¬f 86 → f 214 → False) := by
    intro n q
    exact n (cross1 21 (by decide) q)
  have p7106 : (¬f 87 → f 215 → False) := by
    intro n q
    exact n (cross1 22 (by decide) q)
  have p7108 : (¬f 89 → f 217 → False) := by
    intro n q
    exact n (cross1 24 (by decide) q)
  have p7110 : (¬f 90 → f 218 → False) := by
    intro n q
    exact n (cross1 25 (by decide) q)
  have p7112 : (¬f 91 → f 219 → False) := by
    intro n q
    exact n (cross1 26 (by decide) q)
  have p7113 : (¬f 28 → f 220 → False) := by
    intro n q
    exact n (cross0 27 (by decide) q)
  have p7116 : (¬f 94 → f 222 → False) := by
    intro n q
    exact n (cross1 29 (by decide) q)
  have p7117 : (¬f 31 → f 223 → False) := by
    intro n q
    exact n (cross0 30 (by decide) q)
  have p7119 : (¬f 32 → f 224 → False) := by
    intro n q
    exact n (cross0 31 (by decide) q)
  have p7122 : (¬f 98 → f 226 → False) := by
    intro n q
    exact n (cross1 33 (by decide) q)
  have p7124 : (¬f 99 → f 227 → False) := by
    intro n q
    exact n (cross1 34 (by decide) q)
  have p7126 : (¬f 100 → f 228 → False) := by
    intro n q
    exact n (cross1 35 (by decide) q)
  have p7128 : (¬f 101 → f 229 → False) := by
    intro n q
    exact n (cross1 36 (by decide) q)
  have p7130 : (¬f 102 → f 230 → False) := by
    intro n q
    exact n (cross1 37 (by decide) q)
  have p7131 : (¬f 39 → f 231 → False) := by
    intro n q
    exact n (cross0 38 (by decide) q)
  have p7134 : (¬f 105 → f 233 → False) := by
    intro n q
    exact n (cross1 40 (by decide) q)
  have p7135 : (¬f 42 → f 234 → False) := by
    intro n q
    exact n (cross0 41 (by decide) q)
  have p7138 : (¬f 107 → f 235 → False) := by
    intro n q
    exact n (cross1 42 (by decide) q)
  have p7139 : (¬f 44 → f 236 → False) := by
    intro n q
    exact n (cross0 43 (by decide) q)
  have p7143 : (¬f 47 → f 239 → False) := by
    intro n q
    exact n (cross0 46 (by decide) q)
  have p7145 : (¬f 48 → f 240 → False) := by
    intro n q
    exact n (cross0 47 (by decide) q)
  have p7148 : (¬f 116 → f 244 → False) := by
    intro n q
    exact n (cross1 51 (by decide) q)
  have p7149 : (¬f 54 → f 246 → False) := by
    intro n q
    exact n (cross0 53 (by decide) q)
  have p7151 : (¬f 55 → f 247 → False) := by
    intro n q
    exact n (cross0 54 (by decide) q)
  have p7153 : (¬f 56 → f 248 → False) := by
    intro n q
    exact n (cross0 55 (by decide) q)
  have p7155 : (¬f 58 → f 250 → False) := by
    intro n q
    exact n (cross0 57 (by decide) q)
  have p7157 : (¬f 59 → f 251 → False) := by
    intro n q
    exact n (cross0 58 (by decide) q)
  have p7160 : (¬f 124 → f 252 → False) := by
    intro n q
    exact n (cross1 59 (by decide) q)
  have p7162 : (¬f 125 → f 253 → False) := by
    intro n q
    exact n (cross1 60 (by decide) q)
  have p7163 : (¬f 62 → f 254 → False) := by
    intro n q
    exact n (cross0 61 (by decide) q)
  have p7166 : (¬f 127 → f 255 → False) := by
    intro n q
    exact n (cross1 62 (by decide) q)
  have p7168 : (¬f 128 → f 256 → False) := by
    intro n q
    exact n (cross1 63 (by decide) q)
  have p8706 : (f 12 → f 20 → f 48 → f 76 → f 84 → f 112 → False) := triple 11 19 47 (by decide +kernel)
  have p8889 : (f 12 → f 27 → f 48 → f 76 → f 91 → f 112 → False) := triple 11 26 47 (by decide +kernel)
  have p8896 : (f 12 → f 27 → f 60 → f 76 → f 91 → f 124 → False) := triple 11 26 59 (by decide +kernel)
  have p8987 : (f 12 → f 32 → f 43 → f 76 → f 96 → f 107 → False) := triple 11 31 42 (by decide +kernel)
  have p8991 : (f 12 → f 32 → f 48 → f 76 → f 96 → f 112 → False) := triple 11 31 47 (by decide +kernel)
  have p8995 : (f 12 → f 32 → f 56 → f 76 → f 96 → f 120 → False) := triple 11 31 55 (by decide +kernel)
  have p9057 : (f 12 → f 36 → f 48 → f 76 → f 100 → f 112 → False) := triple 11 35 47 (by decide +kernel)
  have p9162 : (f 12 → f 43 → f 48 → f 76 → f 107 → f 112 → False) := triple 11 42 47 (by decide +kernel)
  have p9169 : (f 12 → f 43 → f 60 → f 76 → f 107 → f 124 → False) := triple 11 42 59 (by decide +kernel)
  have p9216 : (f 12 → f 48 → f 56 → f 76 → f 112 → f 120 → False) := triple 11 47 55 (by decide +kernel)
  have p9219 : (f 12 → f 48 → f 60 → f 76 → f 112 → f 124 → False) := triple 11 47 59 (by decide +kernel)
  have p10776 : (f 20 → f 32 → f 47 → f 84 → f 96 → f 111 → False) := triple 19 31 46 (by decide +kernel)
  have p13656 : (f 27 → f 43 → f 48 → f 91 → f 107 → f 112 → False) := triple 26 42 47 (by decide +kernel)
  have p14965 : (f 32 → f 48 → f 60 → f 96 → f 112 → f 124 → False) := triple 31 47 59 (by decide +kernel)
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
  have p17324 : (¬f 63 → f 97 → ¬f 127 → False) := by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩ := hit
    exact clash 32 62 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 62 (by decide) lo hi)
  have p601085 : (f 36 → ¬f 46 → f 97 → f 118 → f 120 → f 126 → f 140 → False) := by
    intro h36 h46 h97 h118 h120 h126 h140
    have h136 : ¬f 136 := fun tmp => p684 tmp h140
    have h148 : ¬f 148 := fun tmp => p1144 h140 tmp
    have h150 : ¬f 150 := fun tmp => p1263 h140 tmp
    have h155 : ¬f 155 := fun tmp => p1560 h140 tmp
    have h160 : ¬f 160 := fun tmp => p1855 h140 tmp
    have h164 : ¬f 164 := fun tmp => p2128 h140 tmp
    have h166 : ¬f 166 := fun tmp => p2263 h140 tmp
    have h167 : ¬f 167 := fun tmp => p2329 h140 tmp
    have h171 : ¬f 171 := fun tmp => p2600 h140 tmp
    have h176 : ¬f 176 := fun tmp => p2935 h140 tmp
    have h184 : ¬f 184 := fun tmp => p3509 h140 tmp
    have h188 : ¬f 188 := fun tmp => p3802 h140 tmp
    have h191 : ¬f 191 := fun tmp => p4022 h140 tmp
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
    have h102 : ¬f 102 := fun tmp => p6598 tmp h118 h120 h126
    have h86 : ¬f 86 := fun tmp => p6599 tmp h118 h120 h126
    have h54 : ¬f 54 := fun tmp => p6600 tmp h118 h120 h126
    have h128 : ¬f 128 := fun tmp => p6621 h118 h120 h126 tmp
    have h214 : ¬f 214 := fun tmp => p7104 h86 tmp
    have h226 : ¬f 226 := fun tmp => p7122 h98 tmp
    have h227 : ¬f 227 := fun tmp => p7124 h99 tmp
    have h229 : ¬f 229 := fun tmp => p7128 h101 tmp
    have h230 : ¬f 230 := fun tmp => p7130 h102 tmp
    have h233 : ¬f 233 := fun tmp => p7134 h105 tmp
    have h246 : ¬f 246 := fun tmp => p7149 h54 tmp
    have h256 : ¬f 256 := fun tmp => p7168 h128 tmp
    have h5 : ¬f 5 := fun tmp => p17074 tmp h97
    have h69 : ¬f 69 := fun tmp => p17076 tmp h97
    have h9 : ¬f 9 := fun tmp => p17139 tmp h97
    have h73 : ¬f 73 := fun tmp => p17141 tmp h97
    have h17 : ¬f 17 := fun tmp => p17195 tmp h97
    have h81 : ¬f 81 := fun tmp => p17197 tmp h97
    have h22 : f 22 := Classical.byContradiction (fun tmp => p17240 tmp h86 h97)
    have h38 : f 38 := Classical.byContradiction (fun tmp => p17308 tmp h97 h102)
    have h6 : ¬f 6 := fun tmp => p321 tmp h22 h38
    have h40 : ¬f 40 := fun tmp => p2360 h36 h38 tmp
    have h34 : f 34 := Classical.byContradiction (fun tmp => p2245 h6 tmp h38 h40 h46 h54 h102 h166)
    have h42 : ¬f 42 := fun tmp => p1953 h34 h36 h38 tmp
    have h50 : ¬f 50 := fun tmp => p1954 h34 h36 h38 tmp
    have h2 : ¬f 2 := fun tmp => p1955 tmp h34 h36 h38
    have h234 : ¬f 234 := fun tmp => p7135 h42 tmp
    have h106 : f 106 := Classical.byContradiction (fun tmp => p17312 h42 h97 tmp)
    have q0:= fun a b=> p50 h2 a h5 h9 h17 h33 b
    have q1:= fun a b c=> p212 a b c
    have q2:= fun a b=> p213 a b h36
    have q3:= fun a b=> p215 a b h36
    have q4:= fun a b c=> p365 a b c
    have q5:= fun a b c d=> p449 a h6 b c d h40 h136
    have q6:= fun a b=> p452 a b
    have q7:= fun a b=> p454 a b
    have q8:= fun a b c d=> p543 a b c d
    have q9:= fun a b c d=> p588 a b c d
    have q10:= fun a b c d=> p589 a b c d
    have q11:= fun a b c d=> p590 a b c d
    have q12:= fun a b c d=> p678 a b c d
    have q13:= fun a b=> p734 a b
    have q14:= fun a b=> p737 a b
    have q15:= fun a b c=> p878 a b c
    have q16:= fun a b c=> p879 a b c
    have q17:= fun a b c=> p884 a b c
    have q18:= fun a b c=> p985 a b h22 c
    have q19:= fun a b c=> p997 a h22 b c
    have q20:= fun a b c d=> p1035 a b c d
    have q21:= fun a b c d=> p1057 a b c d
    have q22:= fun a b c d e f g=> p1126 a b c d e f g h148
    have q23:= fun a b c d e f g=> p1127 a b c d e f g h148
    have q24:= fun a b c d e f g=> p1131 a b c d e f g h148
    have q25:= fun a b c=> p1245 h6 a h22 b c h54 h86 h150
    have q26:= fun a b=> p1329 h22 a b
    have q27:= fun a b c=> p1333 a b c
    have q28:= fun a b c=> p1336 a b c
    have q29:= fun a b=> p1343 a h22 b
    have q30:= fun a b=> p1346 h22 a b
    have q31:= fun a b=> p1349 h22 a b
    have q32:= fun a b c=> p1352 a b c
    have q33:= fun a b c=> p1355 a b c
    have q34:= fun a b c=> p1358 a b c
    have q35:= fun a b c d=> p1477 a b c d
    have q36:= fun a b c d=> p1480 a b c d
    have q37:= fun a b c d e f g=> p1543 a b c d e f g h155
    have q38:= fun a b c d=> p1568 a b c d
    have q39:= fun a b c d=> p1570 a b c d
    have q40:= fun a b c d=> p1571 a b c d
    have q41:= fun a b c d=> p1574 a b c d
    have q42:= fun a b c d=> p1575 a b c d
    have q43:= fun a b c d=> p1577 a b c d
    have q44:= fun a b c d=> p1578 a b c d
    have q45:= fun a b c d=> p1580 a b c d
    have q46:= fun a b c d=> p1581 a b c d
    have q47:= fun a b c d=> p1584 a b c d
    have q48:= fun a b c d=> p1585 a b c d
    have q49:= fun a b c d=> p1588 a b c d
    have q50:= fun a b c d=> p1590 a b c d
    have q51:= fun a b c d=> p1593 a b c d
    have q52:= fun a b c d=> p1596 a b c d
    have q53:= fun a b c d=> p1597 a b c d
    have q54:= fun a b c d=> p1599 a b c d
    have q55:= fun a b c=> p1703 h22 a b c
    have q56:= fun a b c d=> p1752 a b c d
    have q57:= fun a b c d=> p1754 a b c d
    have q58:= fun a b c d=> p1755 a b c d
    have q59:= fun a b c d=> p1757 a b c d
    have q60:= fun a b c d=> p1761 a b c d
    have q61:= fun a b c d=> p1773 a b c d
    have q62:= fun a b c d=> p1790 a b c d
    have q63:= fun a b c d e f g=> p1842 a b c d e f g h160
    have q64:= fun a b c d e f g=> p1843 a b c d e f g h160
    have q65:= fun a b c d e f g=> p1848 a b c d e f g h160
    have q66:= fun a b c=> p2011 a h36 b c
    have q67:= fun a b c=> p2015 a h36 b c
    have q68:= fun a b c=> p2016 a b h36 c
    have q69:= fun a b c d e=> p2111 a b h36 h40 c d e h164
    have q70:= fun a b c d e f=> p2312 a b c h40 d e f h167
    have q71:= fun a b c d=> p2574 a b c d
    have q72:= fun a b c d e f g=> p2583 a b c d e f g h171
    have q73:= fun a b c d e f g=> p2585 a b c d e f g h171
    have q74:= fun a b c d=> p2589 a b c d
    have q75:= fun a b c=> p2621 h36 a b c
    have q76:= fun a b c d=> p2622 a b c d
    have q77:= fun a b c d=> p2623 a b c d
    have q78:= fun a b c=> p2625 h36 a b c
    have q79:= fun a b c=> p2626 a h36 b c
    have q80:= fun a b c=> p2641 h36 a b c
    have q81:= fun a b c=> p2642 a h36 b c
    have q82:= fun a b c d=> p2644 a b c d
    have q83:= fun a b c d=> p2646 a b c d
    have q84:= fun a b c=> p2647 a h36 b c
    have q85:= fun a b c=> p2648 h36 a b c
    have q86:= fun a b c d=> p2658 a b c d
    have q87:= fun a b c d=> p2824 a b c d
    have q88:= fun a b c d=> p2825 a b c d
    have q89:= fun a b c d=> p2827 a b c d
    have q90:= fun a b c d=> p2828 a b c d
    have q91:= fun a b c d=> p2830 a b c d
    have q92:= fun a b c d=> p2832 a b c d
    have q93:= fun a b c d=> p2844 a b c d
    have q94:= fun a b c d=> p2846 a b c d
    have q95:= fun a b c d=> p2848 a b c d
    have q96:= fun a b c d=> p2861 a b c d
    have q97:= fun a b c d e=> p2922 a h40 b h46 c d e h176
    have q98:= fun a b c d e f=> p2923 a h40 b c d e f h176
    have q99:= fun a b c d e=> p2924 a h40 h46 b c d e h176
    have q100:= fun a b c d e f=> p2925 a b h46 c d e f h176
    have q101:= fun a b c d e=> p2926 a h40 b h46 c d e h176
    have q102:= fun a b c d e=> p2927 h40 a h46 b c d e h176
    have q103:= fun a b c d e=> p2928 a h40 b h46 c d e h176
    have q104:= fun a b c d=> p2994 h17 h33 h50 a b c d
    have q105:= fun a b=> p3005 a b
    have q106:= fun a b c=> p3199 h36 a b c
    have q107:= fun a b c=> p3202 a h36 b c
    have q108:= fun a b c=> p3203 h36 a b c
    have q109:= fun a b c=> p3205 a h36 b c
    have q110:= fun a b c=> p3206 h36 a b c
    have q111:= fun a b c d=> p3207 a b c d
    have q112:= fun a b c=> p3208 a h36 b c
    have q113:= fun a b c=> p3217 a b c h120
    have q114:= fun a b c d=> p3398 a b c d
    have q115:= fun a b c d=> p3399 a b c d
    have q116:= fun a b c d=> p3420 a b c d
    have q117:= fun a b c d=> p3421 a b c d
    have q118:= fun a b c d=> p3422 a b c d
    have q119:= fun a b c=> p3432 a b c h120
    have q120:= fun a b c d e=> p3502 a h40 b h54 c d e h184
    have q121:= fun a b c=> p3540 a b c
    have q122:= fun a b c d=> p3610 a b c d
    have q123:= fun a b c d=> p3631 a b c d
    have q124:= fun a b c d e f=> p3643 a h42 h50 b c d e f
    have q125:= fun a b c d=> p3649 a b c d
    have q126:= fun a b=> p3652 a b
    have q127:= fun a b c d=> p3686 a b c d
    have q128:= fun a b c d=> p3687 a b c d
    have q129:= fun a b c d=> p3688 a b c d
    have q130:= fun a b c d=> p3692 a b c d
    have q131:= fun a b c d=> p3694 a b c d
    have q132:= fun a b c d=> p3708 a b c d
    have q133:= fun a b c d=> p3714 a b c d
    have q134:= fun a b c d=> p3781 a b c d
    have q135:= fun a b c d=> p3786 a b c d
    have q136:= fun a b c d e f g=> p3789 a b c d e f g h188
    have q137:= fun a b c d e f g=> p3790 a b c d e f g h188
    have q138:= fun a b c d e f g=> p3791 a b c d e f g h188
    have q139:= fun a b c d e f g=> p3792 a b c d e f g h188
    have q140:= fun a b c d e f g=> p3794 a b c d e f g h188
    have q141:= fun a b c d=> p3847 a b c d
    have q142:= fun a b c d e f g=> p4010 a b c d e f g h191
    have q143:= fun a b c d=> p4050 a b c d
    have q144:= fun a b c d=> p4053 a b c d
    have q145:= fun a b c d=> p4054 a b c d
    have q146:= fun a b c d=> p4055 a b c d
    have q147:= fun a b c d=> p4057 a b c d
    have q148:= fun a b c d=> p4060 a b c d
    have q149:= fun a b c d=> p4073 a b c d
    have q150:= fun a b c d=> p4074 a b c d
    have q151:= fun a b c d=> p4076 a b c d
    have q152:= fun a b c d=> p4079 a b c d
    have q153:= fun a b c=> p4307 a b c
    have q154:= fun a b=> p4418 h6 h66 h69 a b h86 h102
    have q155:= fun a b c=> p4439 a b c
    have q156:= fun a b c=> p4440 a b c
    have q157:= fun a b c=> p4442 a b c
    have q158:= fun a b=> p4486 a b
    have q159:= fun a b=> p4489 a b
    have q160:= fun a b=> p4491 a b
    have q161:= fun a b=> p4505 a b
    have q162:= fun a b=> p4508 a b
    have q163:= fun a b=> p4511 a b
    have q164:= fun a b=> p4512 a b
    have q165:= fun a b c d e f=> p4519 a b c d e f
    have q166:= fun a b c=> p4592 a b c h106
    have q167:= fun a b c=> p4597 a b c h106
    have q168:= fun a b c=> p4603 a b c h106
    have q169:= fun a b c=> p4609 a b c h106
    have q170:= fun a b c d e=> p4615 a h66 h73 b c d e
    have q171:= fun a b c=> p4619 a b h106 c
    have q172:= fun a b c=> p4622 a b h106 c
    have q173:= fun a b c d=> p4630 a b c d
    have q174:= fun a b c d=> p4635 a b c d
    have q175:= fun a b c d e=> p4663 a h67 h73 b c d e
    have q176:= fun a b c d=> p4666 a b c d
    have q177:= fun a b c d=> p4673 a b c d
    have q178:= fun a b c d=> p4675 a b c d
    have q179:= fun a b c d=> p4689 a b c d
    have q180:= fun a b c d=> p4694 a b c d
    have q181:= fun a b c d=> p4701 a b c d
    have q182:= fun a b c d=> p4705 a b c d
    have q183:= fun a b c d e f g=> p4706 a b c d e f g
    have q184:= fun a b c d e f g=> p4707 a b c d e f g
    have q185:= fun a b c d e f g=> p4710 a b c d e f g
    have q186:= fun a b c d e f g=> p4711 a b c d e f g
    have q187:= fun a b=> p4720 a b
    have q188:= fun a b=> p4729 a b
    have q189:= fun a b=> p4730 a b
    have q190:= fun a b c d=> p4757 h69 h73 a b c d
    have q191:= fun a b c=> p4764 a b c
    have q192:= fun a b c=> p4770 a b c
    have q193:= fun a b c=> p4771 a b c
    have q194:= fun a b c=> p4776 a b c
    have q195:= fun a b c=> p4824 a b c
    have q196:= fun a b c=> p4825 a b c
    have q197:= fun a b c=> p4826 a b c
    have q198:= fun a b c=> p4831 a b c
    have q199:= fun a b c d e f g=> p4845 a b c d e f g
    have q200:= fun a b c=> p4863 a b c
    have q201:= fun a b c=> p4873 a b c
    have q202:= fun a b c=> p4874 a b c
    have q203:= fun a b c=> p4879 a b c
    have q204:= fun a b c=> p4880 a b c
    have q205:= fun a b c=> p4885 a b c
    have q206:= fun a b c=> p4985 a h66 h81 b h86 c h114
    have q207:= fun a b c d=> p5002 a b c d
    have q208:= fun a b c d=> p5005 a b c d
    have q209:= fun a b c d=> p5032 a h67 h81 b c d h115
    have q210:= fun a b c d=> p5077 a b c d
    have q211:= fun a b c d=> p5078 a b c d
    have q212:= fun a b c d e f g=> p5080 a b c d e f g
    have q213:= fun a b c d e f g=> p5081 a b c d e f g
    have q214:= fun a b c d e f g=> p5082 a b c d e f g
    have q215:= fun a b c d e f g=> p5083 a b c d e f g
    have q216:= fun a b c d e f g=> p5084 a b c d e f g
    have q217:= fun a b c d e f g=> p5085 a b c d e f g
    have q218:= fun a b c=> p5234 a b c
    have q219:= fun a b=> p5240 a b h120
    have q220:= fun a b c=> p5253 a b c
    have q221:= fun a b=> p5256 a b h120
    have q222:= fun a b=> p5259 a b h120
    have q223:= fun a b c d=> p5328 a b c d
    have q224:= fun a b c d=> p5342 a b c d
    have q225:= fun a b c d=> p5348 a b c d
    have q226:= fun a b c d=> p5361 a b c d
    have q227:= fun a b c d=> p5377 a b c d
    have q228:= fun a b c d=> p5389 a b c d
    have q229:= fun a b c d=> p5390 a b c d
    have q230:= fun a b c d=> p5393 a b c d
    have q231:= fun a b c d=> p5394 a b c d
    have q232:= fun a b c d=> p5396 a b c d
    have q233:= fun a b c d e f g=> p5404 a b c d e f g
    have q234:= fun a b c d=> p5406 a b c d
    have q235:= fun a b c d=> p5409 a b c d
    have q236:= fun a b c d=> p5410 a b c d
    have q237:= fun a b c d=> p5412 a b c d
    have q238:= fun a b c d=> p5414 a b c d
    have q239:= fun a b c d=> p5415 a b c d
    have q240:= fun a b c d=> p5416 a b c d
    have q241:= fun a b c d=> p5417 a b c d
    have q242:= fun a b c d=> p5418 a b c d
    have q243:= fun a b c d=> p5419 a b c d
    have q244:= fun a b c d=> p5421 a b c d
    have q245:= fun a b c d=> p5424 a b c d
    have q246:= fun a b c d=> p5425 a b c d
    have q247:= fun a b c d=> p5426 a b c d
    have q248:= fun a b c d=> p5428 a b c d
    have q249:= fun a b c d=> p5434 a b c d
    have q250:= fun a b c d=> p5435 a b c d
    have q251:= fun a b c d=> p5437 a b c d
    have q252:= fun a b c d=> p5438 a b c d
    have q253:= fun a b c d e f g=> p5446 a b c d e f g
    have q254:= fun a b c=> p5454 a b c
    have q255:= fun a b c=> p5464 a b c
    have q256:= fun a b c=> p5468 a b c
    have q257:= fun a b c=> p5471 a b c
    have q258:= fun a b c=> p5474 a b c
    have q259:= fun a b c d=> p5497 a b c d
    have q260:= fun a b c=> p5500 a b c h126
    have q261:= fun a b c d=> p5513 a b c d
    have q262:= fun a b c=> p5514 a b c h126
    have q263:= fun a b c=> p5519 a b c h126
    have q264:= fun a b c d=> p5540 a b c d
    have q265:= fun a b c d=> p5543 a b c d
    have q266:= fun a b c d=> p5545 a b c d
    have q267:= fun a b c d=> p5546 a b c d
    have q268:= fun a b c d=> p5547 a b c d
    have q269:= fun a b c d=> p5548 a b c d
    have q270:= fun a b c d=> p5550 a b c d
    have q271:= fun a b c d=> p5552 a b c d
    have q272:= fun a b c d=> p5554 a b c d
    have q273:= fun a b c d e f g=> p5575 a b c d e f g
    have q274:= fun a b c d e f=> p5618 a b c d e f h128
    have q275:= fun a b c d e f=> p5619 a b c d e f h128
    have q276:= fun a b c d e f=> p5620 a b c d e f h128
    have q277:= fun a b c d e f=> p5622 a b c d e f h128
    have q278:= fun a b c d e f=> p5624 a b c d e f h128
    have q279:= fun a b c=> p5805 h36 a b c
    have q280:= fun a b c d=> p5942 a b c d
    have q281:= fun a b c d e=> p5949 a b h99 h101 c d e
    have q282:= fun a b c d e=> p5950 a b h99 h101 c d e
    have q283:= fun a b c d e=> p5951 a h99 h101 b c d e
    have q284:= fun a b c d e=> p5952 a h99 h101 b c d e
    have q285:= fun a b=> p5968 a b h120
    have q286:= fun a b=> p5984 a b h120
    have q287:= fun a b=> p5987 a b h120
    have q288:= fun a b c=> p6069 a h106 b c
    have q289:= fun a b c=> p6075 a h106 b c
    have q290:= fun a b c=> p6083 h42 a h98 h105 h106 b c
    have q291:= fun a b c=> p6084 h42 a h98 h105 h106 b c
    have q292:= fun a b c=> p6086 h42 a h98 h105 h106 b c
    have q293:= fun a b c=> p6087 h42 h98 h105 h106 a b c
    have q294:= fun a b c=> p6089 h106 a b c
    have q295:= fun a b c=> p6090 h106 a b c
    have q296:= fun a b=> p6091 h106 a b h126
    have q297:= fun a b c d=> p6098 a b c d
    have q298:= fun a b c d=> p6104 a b c d
    have q299:= fun a b c d e=> p6127 a b h99 h105 c d e
    have q300:= fun a b c d e=> p6129 a b h99 h105 c d e
    have q301:= fun a b c d e=> p6131 a b h99 h105 c d e
    have q302:= fun a b c d e=> p6132 a h99 h105 b c d e
    have q303:= fun a b c d e=> p6133 a h99 h105 b c d e
    have q304:= fun a b c d=> p6136 a b c d
    have q305:= fun a b c=> p6137 h106 a b c
    have q306:= fun a b c=> p6138 a h106 b c
    have q307:= fun a b c=> p6139 h106 a b c
    have q308:= fun a b c=> p6140 a h106 b c
    have q309:= fun a b c=> p6152 a h106 b c
    have q310:= fun a b c=> p6153 h106 a b c
    have q311:= fun a b c=> p6154 a h106 b c
    have q312:= fun a b c=> p6155 a h106 b c
    have q313:= fun a b c=> p6156 a h106 b c
    have q314:= fun a b c=> p6159 a h106 b c
    have q315:= fun a b c=> p6160 a h106 b c
    have q316:= fun a b c=> p6161 a b h106 c
    have q317:= fun a b c d e f g=> p6173 a b c d e f g
    have q318:= fun a b c=> p6202 a b c
    have q319:= fun a b c d e=> p6220 a h101 h105 b c d e
    have q320:= fun a b c=> p6225 h106 a b c
    have q321:= fun a b=> p6231 h106 a b h126
    have q322:= fun a b=> p6241 h106 a b h126
    have q323:= fun a b c=> p6242 a h106 b c
    have q324:= fun a b=> p6253 a h106 b h126
    have q325:= fun a b c d=> p6268 a b c d
    have q326:= fun a b c d=> p6269 a b c d
    have q327:= fun a b c d=> p6270 a b c d
    have q328:= fun a b c d=> p6274 a b c d
    have q329:= fun a b c d=> p6275 a b c d
    have q330:= fun a b c d=> p6277 a b c d
    have q331:= fun a b c d=> p6278 a b c d
    have q332:= fun a b c d=> p6279 a b c d
    have q333:= fun a b c d=> p6280 a b c d
    have q334:= fun a b c d=> p6281 a b c d
    have q335:= fun a b c d=> p6284 a b c d
    have q336:= fun a b c d=> p6286 a b c d
    have q337:= fun a b c d=> p6293 a b c d
    have q338:= fun a b c d=> p6296 a b c d
    have q339:= fun a b c d=> p6297 a b c d
    have q340:= fun a b c d=> p6315 a b c d
    have q341:= fun a b c d=> p6318 a b c d
    have q342:= fun a b c d=> p6319 a b c d
    have q343:= fun a b c d=> p6332 a b c d
    have q344:= fun a b c d=> p6335 a b c d
    have q345:= fun a b c d e f=> p6346 a b c d e f h128
    have q346:= fun a b c d e f=> p6348 a b c d e f h128
    have q347:= fun a b c d e f=> p6349 a b c d e f h128
    have q348:= fun a b c d e f=> p6351 a b c d e f h128
    have q349:= fun a b c d e f=> p6352 a b c d e f h128
    have q350:= fun a b c=> p6516 a b h120 c
    have q351:= fun a b c=> p6517 a b h120 c
    have q352:= fun a b c=> p6518 a b h120 c
    have q353:= fun a b c=> p6519 a b c h120
    have q354:= fun a b c=> p6521 a b c h120
    have q355:= fun a b c d e=> p6528 a b c h114 h115 d e
    have q356:= fun a b c=> p6631 a b h120 c
    have q357:= fun a b c=> p6632 a b h120 c
    have q358:= fun a b c=> p6634 a b c h120
    have q359:= fun a b c=> p6635 a b c h120
    have q360:= fun a b c=> p6636 a b c h120
    have q361:= fun a b=> p6669 a h118 b h120
    have q362:= fun a b c d e=> p6701 a b c d e h120 h128
    have q363:= fun a b=> p6768 h106 a b h126
    have q364:= fun a b c=> p6774 a h106 b c
    have q365:= fun a b=> p6780 a h106 b h126
    have q366:= fun a b=> p6781 a h106 b h126
    have q367:= fun a b c=> p6786 a b h106 c
    have q368:= fun a b c d=> p6801 a b c d
    have q369:= fun a b c d=> p6802 a b c d
    have q370:= fun a b c d=> p6807 a b c d
    have q371:= fun a b c d=> p6823 a b c d
    have q372:= fun a b c d=> p6824 a b c d
    have q373:= fun a b c d e=> p6830 a b c h115 h121 d e
    have q374:= fun a b c d e f=> p6873 a b c d e f h128
    have q375:= fun a b c d e f=> p6874 a b c d e f h128
    have q376:= fun a b c d e f=> p6876 a b c d e f h128
    have q377:= fun a b c d e f=> p6877 a b c d e f h128
    have q378:= fun a b c d e f=> p6878 a b c d e f h128
    have q379:= fun a b c d e f=> p6879 a b c d e f h128
    have q380:= fun a b c=> p6882 a b h126 c
    have q381:= fun a b c=> p6883 a b h126 c
    have q382:= fun a b c d e=> p6915 a b c h117 h121 d e
    have q383:= fun a b c=> p6930 a b c h126
    have q384:= fun a b c=> p6935 a b c h126
    have q385:= fun a b=> p6949 a h118 b h126
    have q386:= fun a b=> p6950 a h118 b h126
    have q387:= fun a b=> p6954 a b h118 h126
    have q388:= fun a b c d e=> p6961 a b c d e h126 h128
    have q389:= fun a b c d=> p6991 a b c d
    have q390:= fun a b c d=> p6996 a b c d
    have q391:= fun a b c d e f=> p7001 a b c d e f h128
    have q392:= fun a b c d e f=> p7002 a b c d e f h128
    have q393:= fun a b c d e f=> p7003 a b c d e f h128
    have q394:= fun a b c d e f=> p7004 a b c d e f h128
    have q395:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E=> p7075 a b c d e f g h214 h i j k l m n o h226 h227 p h229 h230 q h233 h234 r s u v w h246 x y z A B C D E h256
    have q396:= fun a b=> p7090 a b
    have q397:= fun a b=> p7091 a b
    have q398:= fun a b=> p7094 a b
    have q399:= fun a b=> p7096 a b
    have q400:= fun a b=> p7098 a b
    have q401:= fun a b=> p7099 a b
    have q402:= fun a b=> p7102 a b
    have q403:= fun a b=> p7106 a b
    have q404:= fun a b=> p7108 a b
    have q405:= fun a b=> p7110 a b
    have q406:= fun a b=> p7112 a b
    have q407:= fun a b=> p7113 a b
    have q408:= fun a b=> p7116 a b
    have q409:= fun a b=> p7117 a b
    have q410:= fun a b=> p7119 a b
    have q411:= fun a b=> p7126 a b
    have q412:= fun a b=> p7131 a b
    have q413:= fun a b=> p7138 a b
    have q414:= fun a b=> p7139 a b
    have q415:= fun a b=> p7143 a b
    have q416:= fun a b=> p7145 a b
    have q417:= fun a b=> p7148 a b
    have q418:= fun a b=> p7151 a b
    have q419:= fun a b=> p7153 a b
    have q420:= fun a b=> p7155 a b
    have q421:= fun a b=> p7157 a b
    have q422:= fun a b=> p7160 a b
    have q423:= fun a b=> p7162 a b
    have q424:= fun a b=> p7163 a b
    have q425:= fun a b=> p7166 a b
    have q426:= fun a b c d e f=> p8706 a b c d e f
    have q427:= fun a b c d e f=> p8889 a b c d e f
    have q428:= fun a b c d e f=> p8896 a b c d e f
    have q429:= fun a b c d e f=> p8987 a b c d e f
    have q430:= fun a b c d e f=> p8991 a b c d e f
    have q431:= fun a b c d e=> p8995 a b c d e h120
    have q432:= fun a b c d e=> p9057 a h36 b c d e
    have q433:= fun a b c d e f=> p9162 a b c d e f
    have q434:= fun a b c d e f=> p9169 a b c d e f
    have q435:= fun a b c d e=> p9216 a b c d e h120
    have q436:= fun a b c d e f=> p9219 a b c d e f
    have q437:= fun a b c d e f=> p10776 a b c d e f
    have q438:= fun a b c d e f=> p13656 a b c d e f
    have q439:= fun a b c d e f=> p14965 a b c d e f
    have q440:= fun a b=> p17171 a b h97
    have q441:= fun a b=> p17224 a b h97
    have q442:= fun a b c d=> p17232 a b c d
    have q443:= fun a b=> p17255 a b h97
    have q444:= fun a b=> p17269 a b h97
    have q445:= fun a b=> p17282 a b h97
    have q446:= fun a b=> p17294 a b h97
    have q447:= fun a b=> p17310 a h97 b
    have q448:= fun a b=> p17314 a h97 b
    have q449:= fun a b=> p17316 a h97 b
    have q450:= fun a b=> p17320 a h97 b
    have q451:= fun a b=> p17324 a h97 b
    have q452:= fun a b c d e f g=> q98 b (fun t=>q82 a t d e) c d f g
    have q453:= fun a b c d e f=> q452 a (fun t=>q16 a t c) b c d e f
    have q454:= fun a b c d e f g h=> q142 a c d (fun t=>q127 b t e f) f g h
    have q455:= fun a b c d e f g h=> q454 a b (fun t=>q88 b t c f) d e f g h
    have q456:= fun a b c d e f g h=> q64 a c d (fun t=>q59 b t e f) e g h
    have q457:= fun a b c d e f=> q345 a (fun t=>q204 b t f) c d e f
    have q458:= fun a b c d e=> q319 a b c d (fun t=>q380 b t e)
    have q459:= fun a b c d=> q458 a b (fun t=>q321 b t) c d
    have q460:= fun a b c d e f=> q190 a (fun t=>q329 t c e f) b d
    have q461:= fun a b c d e=> q460 a b c (fun t=>q325 c t d e) d e
    have q462:= fun a b c d e f g h=> q184 a b c d e (fun t=>q242 d f g t) h
    have q463:= fun a b c d e f g=> q462 a (fun t=>q153 t c e) b c d e f g
    have q464:= fun a b c d e f g h=> q183 a b c d e (fun t=>q248 d f g t) h
    have q465:= fun a b c d e f g=> q464 a b (fun t=>q167 t c f) c d e f g
    have q466:= fun a b c d e f=> q362 a c d (fun t=>q351 b t f) e
    have q467:= fun a b c d e f g=> q463 a (fun t=>q174 t b e f) b c d e g
    have q468:= fun a b c d e=> q345 a b c d (fun t=>q322 t e) e
    have q469:= fun a b c d e f g h=> q23 a (fun t=>q20 t b c e) b d f g h
    have q470:= fun a b c d e f g h=> q183 a b c e f (fun t=>q176 d e g t) h
    have q471:= fun a b c d e f g=> q185 a b c (fun t=>q470 a b c t d e f g) d e g
    have q472:= fun a b c d e=> q5 a (fun t=>q4 t c e) b d
    have q473:= fun a b c d=> q293 c d (fun t=>q172 a b t)
    have q474:= fun a b c=> q292 (fun t=>q473 t a b c) b c
    have q475:= fun a b c d e f g h=> q184 a b (fun t=>q174 t c e g) c d f h
    have q476:= fun a b c d e f g h=> q183 a b c d e (fun t=>q246 d f t g) h
    have q477:= fun a b c d e f g=> q476 a b (fun t=>q167 t c e) c d e f g
    have q478:= fun a b c d e f g=> q213 a b c d e f (fun t=>q351 d t g)
    have q479:= fun a b c d e f=> q478 a b c d (fun t=>q221 d t) e f
    have q480:= fun a b c d e f g=> q275 a b c e (fun t=>q268 d t f g) f
    have q481:= fun a b c d e f g=> q100 a c (fun t=>q88 b t d e) d f g
    have q482:= fun a b c d e f=> q278 a b d (fun t=>q262 c t f) e f
    have q483:= fun a b c d e f=> q274 a (fun t=>q205 t e f) b c d e
    have q484:= fun a b c d e=> q274 a b (fun t=>q222 t e) c d e
    have q485:= fun a b c d=> q443 b (fun t=>q208 a c d t)
    have q486:= fun a b c d=> q485 a (fun t=>q21 a t b c) c d
    have q487:= fun a b c d e f g h i=> q233 a c e (fun t=>q223 b d t f) g h i
    have q488:= fun a b c d e f=> q483 a b d (fun t=>q262 c t e) e f
    have q489:= fun a b c d e=> q190 a b c (fun t=>q318 t d e)
    have q490:= fun a b c d e=> q489 a b (fun t=>q258 t c e) d e
    have q491:= fun a b c d=> q490 a (fun t=>q198 t b c) b c d
    have q492:= fun a b c d e f=> q190 a (fun t=>q271 t c d f) b e
    have q493:= fun a b c d e=> q492 a (fun t=>q265 t b c e) b c d e
    have q494:= fun a b c d e f g h=> q278 b c d e (fun t=>q493 a t f g h) f
    have q495:= fun a b c d e f g h=> q494 a b c e (fun t=>q262 d t f) f g h
    have q496:= fun a b c d e f g=> q278 c d e f (fun t=>q62 a b t g) g
    have q497:= fun a b c d e f g=> q496 a b c d f (fun t=>q262 e t g) g
    have q498:= fun a b c d=> q468 a b (fun t=>q287 t d) c d
    have q499:= fun a b c d e f g=> q98 a d (fun t=>q87 b c t e) e f g
    have q500:= fun a b c d e f g h=> q137 a (fun t=>q76 b t c f) d e f g h
    have q501:= fun a b c d e f g h=> q500 b c d e (fun t=>q130 a c t f) f g h
    have q502:= fun a b c d e f=> q492 a (fun t=>q260 t b d) c d e f
    have q503:= fun a b c d e f g h i=> q275 a c d e (fun t=>q502 b f t g h i) g
    have q504:= fun a b c d e f g h=> q274 a c d e (fun t=>q503 a b c d e t f g h) f
    have q505:= fun a b c d e f=> q301 a b c d (fun t=>q304 c t e f)
    have q506:= fun a b c d e=> q300 a b c d (fun t=>q505 a b c d t e)
    have q507:= fun a b c d e f=> q190 a (fun t=>q267 t b d e) c f
    have q508:= fun a b c d e=> q507 a b (fun t=>q264 b t c d) c d e
    have q509:= fun a b c d=> q319 (fun t=>q14 t a) a b c d
    have q510:= fun a b c d=> q190 (fun t=>q324 t d) a b c
    have q511:= fun a b c d e f g=> q24 a (fun t=>q18 t c e) b c d f g
    have q512:= fun a b c d e=> q101 (fun t=>q16 a t d) b c d e
    have q513:= fun a b c d e f g=> q274 a b c d (fun t=>q254 e t f) g
    have q514:= fun a b c d e f=> q275 a b c d (fun t=>q513 a b c d e t f) f
    have q515:= fun a b c d e f g=> q275 a c d (fun t=>q251 b t f g) e f
    have q516:= fun a b c d e f=> q515 a b (fun t=>q203 b t e) c d e f
    have q517:= fun a b c d e f=> q376 a c d (fun t=>q364 b t f) e f
    have q518:= fun a b c d e f=> q517 a b (fun t=>q247 b t c f) d e f
    have q519:= fun a b c d e f=> q69 a (fun t=>q66 t b c) d e f
    have q520:= fun a b c d e=> q275 a b (fun t=>q222 t e) c d e
    have q521:= fun a b c d e=> q190 (fun t=>q263 t c d) a b e
    have q522:= fun a b c d=> q521 a (fun t=>q260 t b c) b c d
    have q523:= fun a b c=> q444 a (fun t=>q262 t b c)
    have q524:= fun a b c d e f g h i=> q137 a b c (fun t=>q372 t f g i) d e h
    have q525:= fun a b c d e f g h=> q524 a b c d e f g (fun t=>q368 f g t h) h
    have q526:= fun a b c d e f g=> q186 a b (fun t=>q171 t d g) c d e f
    have q527:= fun a b c d e=> q378 a b c (fun t=>q363 t e) d e
    have q528:= fun a b c d e f g=> q22 a b c d e (fun t=>q107 c t f) g
    have q529:= fun a b c d e f=> q528 a b c (fun t=>q33 c t e) d e f
    have q530:= fun a b c d e=> q190 (fun t=>q201 t b d) a c e
    have q531:= fun a b c d=> q530 (fun t=>q200 t a c) a b c d
    have q532:= fun a b c d e=> q442 a (fun t=>q110 b t d) c e
    have q533:= fun a b c d=> q532 (fun t=>q112 t a c) a b c d
    have q534:= fun a b c=> q206 (fun t=>q19 t a b) b c
    have q535:= fun a b=> q444 (fun t=>q534 t a b) b
    have q536:= fun a b c d e f=> q98 (fun t=>q17 t a d) b c d e f
    have q537:= fun a b c d=> q451 a (fun t=>q268 b c d t)
    have q538:= fun a b c d=> q445 a (fun t=>q537 b t c d)
    have q539:= fun a b c d e f=> q538 a (fun t=>q127 b c d t) e f
    have q540:= fun a b c d e=> q539 (fun t=>q130 t a b c) a b c d e
    have q541:= fun a b c d e f=> q190 (fun t=>q261 t b d e) a c f
    have q542:= fun a b c d e=> q541 a b (fun t=>q259 b t c d) c d e
    have q543:= fun a b c d=> q5 a b c (fun t=>q26 d t)
    have q544:= fun a b c d=> q543 a (fun t=>q4 t c d) b c
    have q545:= fun a b c d e=> q362 a b (fun t=>q287 t c) d e
    have q546:= fun a b c d e f g=> q375 a c (fun t=>q288 b t e) d f g
    have q547:= fun a b c d e f=> q377 a c d (fun t=>q546 a b c d t e f) e f
    have q548:= fun a b c d e f=> q527 a c d (fun t=>q368 b t e f) e
    have q549:= fun a b c d e=> q548 a b (fun t=>q307 b t d) c d e
    have q550:= fun a b c d e f g h=> q23 a c d e (fun t=>q43 b d f t) g h
    have q551:= fun a b c d e f g=> q550 (fun t=>q1 t a c) a b c d e f g
    have q552:= fun a b c d e f g=> q98 a b c d (fun t=>q147 d e f t) g
    have q553:= fun a b c d e f g=> q552 a c (fun t=>q88 b t d f) d e f g
    have q554:= fun a b c d e f g=> q137 a (fun t=>q78 b t e) c d e f g
    have q555:= fun a b c d e f g=> q554 a b c (fun t=>q127 b t d e) d f g
    have q556:= fun a b c d e f=> q301 a b e f (fun t=>q198 c d t)
    have q557:= fun a b c d e=> q556 a (fun t=>q196 t b c) b c d e
    have q558:= fun a b c d e f g h=> q542 (fun t=>q557 a t d f g) b c e h
    have q559:= fun a b c d e f g h i j k=> q275 a c d f (fun t=>q558 b e g t h i j k) h
    have q560:= fun a b c d e f g h i j=> q274 a c d f (fun t=>q559 a b c d e f t g h i j) g
    have q561:= fun a b c d e f g h i j k=> q560 a b c d e f g h i (fun t=>q320 t j k)
    have q562:= fun a b c d e f g h i j=> q561 a b (fun t=>q205 t f j) c d e f g h i j
    have q563:= fun a b c d e f g h i j=> q449 c (fun t=>q562 a b d e f g h i j t)
    have q564:= fun a b c d e f g h i j k=> q563 b (fun t=>q79 a t c) d e f g h i j k
    have q565:= fun a b c d e f g h i j=> q564 a b c (fun t=>q81 a c t) d e f g h i j
    have q566:= fun a b c d e f g h i=> q446 b (fun t=>q565 a b c d e f t g h i)
    have q567:= fun a b c d e f g h i=> q566 a b c d e f g (fun t=>q307 g t i) h
    have q568:= fun a b c d=> q451 a (fun t=>q368 b c d t)
    have q569:= fun a b c d e f g=> q518 a c d f (fun t=>q568 b e t g) g
    have q570:= fun a b c d e f g h i=> q569 c (fun t=>q96 a b t d) e f g h i
    have q571:= fun a b c d e f g h i j k=> q101 a b (fun t=>q570 t c d e f g h i k) c j
    have q572:= fun a b c d e f g h i j=> q97 a b c (fun t=>q571 a b c d t e f g h i j) i
    have q573:= fun a b c d e f g h i=> q572 a b c d e f g (fun t=>q307 g t i) h i
    have q574:= fun a b c d e f g h=> q450 d (fun t=>q573 a b c d e f g h t)
    have q575:= fun a b c d e f g=> q449 (fun t=>q574 a b t c d e f g) g
    have q576:= fun a b c d e f g h i=> q575 a c d f h i (fun t=>q488 b e f g h t)
    have q577:= fun a b c d e f g h i j=> q576 (fun t=>q16 a t d) b c e f g h i j
    have q578:= fun a b c d e f g h i j k=> q577 a b (fun t=>q567 a b t e f g i j k) c d e f g h i
    have q579:= fun a b c d e f g h i j k=> q578 a b c d (fun t=>q220 e t h) f g h i j k
    have q580:= fun a b c d e f g h i j=> q446 b (fun t=>q579 a b c d e f g t h i j)
    have q581:= fun a b c d e f g h i=> q450 d (fun t=>q580 a b c d e f g h i t)
    have q582:= fun a b c d e f=> q449 b (fun t=>q488 a c d e f t)
    have q583:= fun a b c d e f g h i j=> q582 b (fun t=>q581 a b t c d f g i j) e f g h
    have q584:= fun a b c d e f g h i=> q583 a b c d (fun t=>q220 d t g) e f g h i
    have q585:= fun a b c d e f g h=> q446 b (fun t=>q584 a b c d e f t g h)
    have q586:= fun a b c d e f g h i j=> q460 b (fun t=>q514 a c d e t f) g h i j
    have q587:= fun a b c d e f g h=> q474 e h (fun t=>q585 a b c d e f g t)
    have q588:= fun a b c d e f g h=> q587 a b c d e f g (fun t=>q307 g t h)
    have q589:= fun a b c d e f g h=> q444 b (fun t=>q588 a c d e t f g h)
    have q590:= fun a b c d e f g h=> q441 b (fun t=>q589 a c d e t f g h)
    have q591:= fun a b c d e f g=> q450 e (fun t=>q590 a b c d e f g t)
    have q592:= fun a b c d e f g h=> q591 a b (fun t=>q39 a t c d) e f g h
    have q593:= fun a b c d e f g=> q592 a (fun t=>q43 a t b c) b c d e f g
    have q594:= fun a b c d e f=> q593 a b c d e (fun t=>q46 a b c t) f
    have q595:= fun a b c d e=> q594 a b c (fun t=>q41 a b c t) d e
    have q596:= fun a b c d=> q595 a b c (fun t=>q45 a b c t) d
    have q597:= fun a b c=> q474 a b (fun t=>q322 t c)
    have q598:= fun a b c=> q597 a (fun t=>q305 b t c) c
    have q599:= fun a b c d e f=> q302 a b c (fun t=>q328 b t d f) e
    have q600:= fun a b c d e f=> q175 (fun t=>q10 t a b c) c d e f
    have q601:= fun a b c=> q449 a (fun t=>q598 b c t)
    have q602:= fun a b c d e f=> q451 b (fun t=>q599 a c d e f t)
    have q603:= fun a b c d e f g h=> q602 b e f g h (fun t=>q131 a c d t)
    have q604:= fun a b c d e f g=> q603 a (fun t=>q130 a t b c) b c d e f g
    have q605:= fun a b c d e f=> q604 a b c (fun t=>q128 a b c t) d e f
    have q606:= fun a b=> q449 a (fun t=>q322 b t)
    have q607:= fun a b c=> q292 a b (fun t=>q322 t c)
    have q608:= fun a b c d e f g=> q212 a b (fun t=>q535 t e) c d f g
    have q609:= fun a b c d e f=> q170 a b (fun t=>q204 t d f) c e
    have q610:= fun a b c d e=> q609 a b (fun t=>q202 t c e) c d e
    have q611:= fun a b c=> q293 a b (fun t=>q363 t c)
    have q612:= fun a b c d=> q498 a b (fun t=>q305 c t d) d
    have q613:= fun a b c=> q449 a (fun t=>q612 a b c t)
    have q614:= fun a b c d e f=> q613 b (fun t=>q610 a c t d f) e
    have q615:= fun a b c d e f g=> q614 (fun t=>q8 t a b d) c d e f g
    have q616:= fun a b c d e f=> q449 c (fun t=>q615 a b c d e f t)
    have q617:= fun a b c d e=> q444 (fun t=>q616 a t b c d e) d
    have q618:= fun a b c d=> q617 a b c (fun t=>q601 b t d) d
    have q619:= fun a b c d e=> q607 (fun t=>q618 a b t c) d e
    have q620:= fun a b c d=> q619 a b c (fun t=>q305 c t d) d
    have q621:= fun a b c=> q449 b (fun t=>q620 a b c t)
    have q622:= fun a b c d e f=> q170 a c (fun t=>q178 b c d t) e f
    have q623:= fun a b c d e f=> q622 (fun t=>q8 t a b c) a c d e f
    have q624:= fun a b c d e=> q444 (fun t=>q623 a t b c d e) e
    have q625:= fun a b=> q450 a (fun t=>q363 b t)
    have q626:= fun a b c d e f=> q347 a (fun t=>q163 t b) c d e f
    have q627:= fun a b c d e=> q348 a (fun t=>q626 a t b c d e) b c d e
    have q628:= fun a b c d e f=> q461 (fun t=>q192 a t c) b d e f
    have q629:= fun a b c d e f g h=> q627 a f g (fun t=>q628 b c d e t h) h
    have q630:= fun a b c d e f g=> q292 (fun t=>q629 a t b c d e f g) e f
    have q631:= fun a b c d e f=> q630 a b c d (fun t=>q305 d t f) e f
    have q632:= fun a b c d e=> q449 a (fun t=>q631 a b c d e t)
    have q633:= fun a b c d=> q444 (fun t=>q8 a b t c) d
    have q634:= fun a b c=> q633 a b c (fun t=>q169 a c t)
    have q635:= fun a b c d e=> q446 a (fun t=>q275 a b c d e t)
    have q636:= fun a b c d e=> q362 a (fun t=>q219 b t) c d e
    have q637:= fun a b c d e=> q443 a (fun t=>q636 b t c d e)
    have q638:= fun a b c d e f g=> q637 a d f g (fun t=>q117 b c e t)
    have q639:= fun a b c d e f=> q638 (fun t=>q116 t a b d) a b c d e f
    have q640:= fun a b c d e=> q170 (fun t=>q634 t a b) b c d e
    have q641:= fun a b c d e f=> q292 (fun t=>q640 a t b c d) e f
    have q642:= fun a b c d e=> q641 a b c (fun t=>q474 t d e) d e
    have q643:= fun a b c d e f g=> q469 a b c (fun t=>q27 b c t) d e f g
    have q644:= fun a b c d e f=> q441 (fun t=>q643 a t b c d e f) f
    have q645:= fun a b c d e f=> q101 a d (fun t=>q87 b c t e) e f
    have q646:= fun a b c d e=> q101 b (fun t=>q81 a t d) c d e
    have q647:= fun a b c d e f=> q646 a b (fun t=>q96 t c d e) c f
    have q648:= fun a b c d e f=> q451 (fun t=>q647 a b c t d e) f
    have q649:= fun a b c d e f g h=> q648 a b c d f (fun t=>q368 e g h t)
    have q650:= fun a b c d e f g h i j k=> q376 d f h j (fun t=>q649 a b c e g i t k) k
    have q651:= fun a b c d e f g h i j=> q650 a (fun t=>q16 a t b) b c d e f g h i j
    have q652:= fun a b c d e=> q451 b (fun t=>q506 a c d e t)
    have q653:= fun a b c d e f g h=> q652 (fun t=>q434 a t b e f h) c d f g
    have q654:= fun a b c d e f g h i=> q653 a c (fun t=>q145 b c t d) e f g h i
    have q655:= fun a b c d e f g h i j k=> q651 a b (fun t=>q654 a b t c d e g h k) c f g h i j k
    have q656:= fun a b c d e f g h i j k=> q655 a b c e f (fun t=>q180 a d f t) g h i j k
    have q657:= fun a b c d e f g h i j k l=> q656 a b c d (fun t=>q624 a d t f g) e h i j k l
    have q658:= fun a b c d e f g h i j k=> q640 a d (fun t=>q657 a b c d t e f g h i j k) e f
    have q659:= fun a b c d e f g h i j k=> q658 a b c d (fun t=>q193 d t h) e f g i j k
    have q660:= fun a b c d e f g h i j=> q659 a b c d e f g h (fun t=>q322 h t) i j
    have q661:= fun a b c d e f g h i=> q293 g (fun t=>q660 a b c d e f g t h i) h
    have q662:= fun a b c d e f g h=> q291 (fun t=>q661 a b c t d e f g h) f g
    have q663:= fun a b c d e f g=> q662 a b c d e f (fun t=>q363 t g) g
    have q664:= fun a b c d e f=> q621 a (fun t=>q663 a t b c d e f) d
    have q665:= fun a b c d e=> q664 a b c d (fun t=>q307 d t e) e
    have q666:= fun a b c d e f=> q302 a c d (fun t=>q339 b c t f) e
    have q667:= fun a b c d e f=> q666 (fun t=>q71 a t b c) b c d e f
    have q668:= fun a b c d e f g h i=> q101 a c (fun t=>q667 b t e f h i) d g
    have q669:= fun a b c d e f g h i j k=> q69 a (fun t=>q668 b t c d g h i j k) c e f
    have q670:= fun a b c d e f g h i j k=> q669 a c (fun t=>q81 b t d) d e f g h i j k
    have q671:= fun a b c d e f g h i j k l=> q670 a b c d (fun t=>q352 t i k) e f g h j l
    have q672:= fun a b c d e f g h i j k=> q671 a b c d (fun t=>q350 t h j) e f g h i j k
    have q673:= fun a b c d e f g h i j k=> q672 a b c d e f (fun t=>q322 g t) h i j k
    have q674:= fun a b c d e f g h i j k=> q549 e f (fun t=>q673 a b c d f g h t i j k) j k
    have q675:= fun a b c d e f g h i j=> q674 a b c d e f g h (fun t=>q368 f t i j) i j
    have q676:= fun a b c d e f g h i j=> q451 f (fun t=>q675 a b c d e g h i j t)
    have q677:= fun a b c d e f g h i j k=> q676 a b c e (fun t=>q151 d e t g) f h i j k
    have q678:= fun a b c d e f g h i j=> q677 a b c d e (fun t=>q148 d e t f) f g h i j
    have q679:= fun a b c d e f g h i=> q678 a b (fun t=>q16 b t d) c d e f g h i
    have q680:= fun a b c d e f g h=> q679 a b c d e f (fun t=>q307 f t h) g h
    have q681:= fun a b c d e f=> q647 a b c d e (fun t=>q322 f t)
    have q682:= fun a b c d e f=> q451 (fun t=>q681 a b c t d e) f
    have q683:= fun a b c d e f g h=> q682 a b c d f (fun t=>q368 e g h t)
    have q684:= fun a b c d e f g h i j k=> q518 d f g i (fun t=>q683 a b c e h j t k) k
    have q685:= fun a b c d e f g h i j=> q684 a (fun t=>q16 a t b) b c d e f g h i j
    have q686:= fun a b c d e f g h i=> q685 a b c d e f g (fun t=>q307 g t i) h i
    have q687:= fun a b c d e f g h i=> q446 b (fun t=>q686 a c d e f t g h i)
    have q688:= fun a b c d e f g h i=> q687 b (fun t=>q680 a b t c e g h i) c d e f g h i
    have q689:= fun a b c d e f g h=> q277 a c d e (fun t=>q493 b t f g h) f
    have q690:= fun a b c d e f g=> q689 a b (fun t=>q222 t e) c d e f g
    have q691:= fun a b c d e f g=> q690 a b c d e (fun t=>q321 t f) g
    have q692:= fun a b c d e f g=> q691 a b d (fun t=>q262 c t e) e f g
    have q693:= fun a b c d e f g=> q451 b (fun t=>q692 a c d e f g t)
    have q694:= fun a b c d e f g h i=> q693 a (fun t=>q145 b c t d) e f g h i
    have q695:= fun a b c d e f g h i j k l=> q688 a b d (fun t=>q694 c d t e f g h i k) e g j k l
    have q696:= fun a b c d e f g h i j k=> q695 a b c d e f g (fun t=>q247 g t h k) h i j k
    have q697:= fun a b c d e f g h i j=> q446 c (fun t=>q696 a b c d e f g t h i j)
    have q698:= fun a b c d e f g h i=> q697 a b (fun t=>q680 a b t c d g h i) c d e f g h i
    have q699:= fun a b c d e f g h i=> q698 a b c d (fun t=>q168 e t f) f g h i
    have q700:= fun a b c d e f g h i j=> q291 (fun t=>q699 a b c d t e f h j) g i
    have q701:= fun a b c d e f g h i=> q700 a b c d e f g h (fun t=>q364 e t i) i
    have q702:= fun a b c d e f g h=> q474 e g (fun t=>q701 a b c d e f g t h)
    have q703:= fun a b c d e f g=> q665 b d (fun t=>q702 a b c d t e f g) e g
    have q704:= fun a b c d e f=> q621 b (fun t=>q703 a b t c d e f) d
    have q705:= fun a b c d e=> q704 a b c d (fun t=>q307 d t e) e
    have q706:= fun a b c d e=> q97 a b c d (fun t=>q322 e t)
    have q707:= fun a b c d e=> q97 (fun t=>q16 a t c) b c d e
    have q708:= fun a b c d e=> q707 a (fun t=>q82 a t b c) b d e
    have q709:= fun a b c d e=> q175 a c d (fun t=>q195 b c t) e
    have q710:= fun a b c d e f g h=> q282 b (fun t=>q709 a t c d e) f g h
    have q711:= fun a b c d e f g h i=> q710 (fun t=>q10 t a b d) c d e f g h i
    have q712:= fun a b c d e f g h=> q447 c (fun t=>q711 a b c d e f t g h)
    have q713:= fun a b c=> q441 (fun t=>q109 t a b) c
    have q714:= fun a b c d e=> q190 a (fun t=>q198 t c e) b d
    have q715:= fun a b c d e f g=> q481 b c (fun t=>q77 a c t d) d e f g
    have q716:= fun a b c d e f g h=> q715 a b c d e f (fun t=>q433 a c d g h t)
    have q717:= fun a b c d e f g=> q716 a (fun t=>q16 a t c) b c d e f g
    have q718:= fun a b c d e f g h i=> q586 a b c d e f g (fun t=>q325 g t h i) h i
    have q719:= fun a b c d e f g h i j k=> q718 (fun t=>q430 a t b c h k) d e f g h i j k
    have q720:= fun a b c d e f g h i j=> q719 a b c d (fun t=>q203 c t g) e f g h i j
    have q721:= fun a b c d e f=> q441 a (fun t=>q212 a b c t d e f)
    have q722:= fun a b c d e f g=> q301 (fun t=>q88 t a b c) d e f g
    have q723:= fun a b c d e f=> q722 a b c d e f (fun t=>q92 a b c t)
    have q724:= fun a b c d e f g h i j=> q723 c d e (fun t=>q600 a b t f g h) i j
    have q725:= fun a b c d e f g h i j=> q451 (fun t=>q724 a b c d t e f g h i) j
    have q726:= fun a b c d e f g h i j k=> q725 a b c d e f (fun t=>q370 t g i j) g h k
    have q727:= fun a b c d e f g h i j=> q726 a b c d e f g h i j (fun t=>q368 g i j t)
    have q728:= fun a b c d=> q451 b (fun t=>q339 a c d t)
    have q729:= fun a b c d=> q728 a (fun t=>q92 a b t d) c d
    have q730:= fun a b c d e=> q103 (fun t=>q16 a t d) b c d e
    have q731:= fun a b c d e f=> q600 a b c d e (fun t=>q230 b c t f)
    have q732:= fun a b c=> q611 (fun t=>q307 a t c) b c
    have q733:= fun a b c d e=> q640 a b c (fun t=>q193 b t e) d
    have q734:= fun a b c=> q291 a b (fun t=>q363 t c)
    have q735:= fun a b c d e f g h=> q142 b c (fun t=>q115 a t d f) e f g h
    have q736:= fun a b c d=> q447 a (fun t=>q282 a b t c d)
    have q737:= fun a b c d e f=> q529 a (fun t=>q18 t b c) b d e f
    have q738:= fun a b c d e=> q441 (fun t=>q737 a t b c d e) e
    have q739:= fun a b c d e f=> q738 a b c d (fun t=>q220 t e f)
    have q740:= fun a b c d e f g h i=> q301 (fun t=>q717 a t b c d f g) e g h i
    have q741:= fun a b c d e f g h i=> q740 a b c d (fun t=>q178 a e t f) f g h i
    have q742:= fun a b c d e=> q714 a (fun t=>q254 t b c) c d e
    have q743:= fun a b c d e f g h i j k=> q727 a b c d f (fun t=>q156 e t g) h i j k
    have q744:= fun a b c d e f g h i j k l=> q302 c i j k (fun t=>q743 a b d e f g h i j t l)
    have q745:= fun a b c d e f g h i j k l m=> q282 c (fun t=>q744 a b d e f t g h j k l m) h i l
    have q746:= fun a b c d e f g h i j k l=> q447 c (fun t=>q745 a b c d e f g t h i j k l)
    have q747:= fun a b c d e f g h i j k l m=> q746 a b c d e f g (fun t=>q343 f t j l) h i k m
    have q748:= fun a b c d e f g h i j k l m=> q747 a b c (fun t=>q88 t d e f) d e g h i j k l m
    have q749:= fun a b c d e f g h i j k l=> q748 a b c d e f g h i j (fun t=>q92 d e f t) k l
    have q750:= fun a b c d e f g h i j k=> q749 a b (fun t=>q90 t c d e) c d e f g h i j k
    have q751:= fun a b c d e f g h i j k l m=> q97 b d f h (fun t=>q750 a c e f g i j k l t m)
    have q752:= fun a b c d e f g h i j k l=> q103 b d (fun t=>q751 a b c d t e f g h i j k l) e g
    have q753:= fun a b c d e f g h i j k=> q752 a (fun t=>q16 a t d) b c d e f g h i j k
    have q754:= fun a b c d e f g h i j=> q303 (fun t=>q712 a b c t d e f i) g h i j
    have q755:= fun a b c d e f g h i j k l=> q754 a b c f (fun t=>q438 b d e t h k) g h i j l
    have q756:= fun a b c d e f g h i j k=> q755 a b c d e (fun t=>q433 a d e t g j) f g h i j k
    have q757:= fun a b c d e f g h i j k=> q756 a b c d e (fun t=>q343 e t h j) f g i j k
    have q758:= fun a b c d e f g h i j k=> q757 a b (fun t=>q87 t c d e) c e f g h i j k
    have q759:= fun a b c d e=> q281 a (fun t=>q157 t b c) c d e
    have q760:= fun a b c d e f=> q99 a (fun t=>q729 t b d e) b c f
    have q761:= fun a b c d e f=> q760 a b c d f (fun t=>q340 b e f t)
    have q762:= fun a b c d e f g h i j k l m=> q97 b e g h (fun t=>q758 a c d f g i j k l t m)
    have q763:= fun a b c d e f g h i j k l=> q103 b e (fun t=>q762 a b c d e t f g h i j k l) f g
    have q764:= fun a b c d e f g h i j k=> q763 a b c d (fun t=>q77 a d t e) e f g h i j k
    have q765:= fun a b c d e f g h i j=> q302 (fun t=>q764 a b c t d e f g h i j) f g i j
    have q766:= fun a b c d e f g h i=> q765 a b c d e f g h (fun t=>q761 b d e f h t) i
    have q767:= fun a b c d e f g h=> q766 a (fun t=>q16 a t c) b c d e f g h
    have q768:= fun a b c d e f g h=> q611 f (fun t=>q767 a b c d e f t g) h
    have q769:= fun a b c d e f g h=> q768 b c d (fun t=>q705 a b t e h) e f g h
    have q770:= fun a b c d e f g=> q769 a b c d e (fun t=>q307 e t g) f g
    have q771:= fun a b c d e f=> q621 b (fun t=>q770 a b c t d e f) d
    have q772:= fun a b c d e f g h i j=> q753 a b (fun t=>q81 a t c) c d e f g h i j
    have q773:= fun a b c d e f g h i j k=> q772 a b c d e (fun t=>q741 a c d e f t g h j) g h i k
    have q774:= fun a b c d e f g h i j k=> q773 a c d e f g h i j (fun t=>q761 b d f h j t) k
    have q775:= fun a b c d e f g h i j=> q732 h (fun t=>q774 a b c d e f g h i t j) j
    have q776:= fun a b c d e f g h i=> q775 a (fun t=>q16 a t c) b c d e f g h i
    have q777:= fun a b c d e f g h i=> q776 b c d e (fun t=>q705 a b t g i) f g h i
    have q778:= fun a b c d e f g h=> q777 a b c d e f g (fun t=>q307 g t h) h
    have q779:= fun a b c d e f g=> q621 b (fun t=>q778 a b c t d e f g) f
    have q780:= fun a b c d e f g=> q451 (fun t=>q779 a b c t d e f) g
    have q781:= fun a b c d e f g=> q780 a b c d e g (fun t=>q368 e f g t)
    have q782:= fun a b c d e f=> q771 a b c e (fun t=>q781 a b c d e t f) f
    have q783:= fun a b c d e f=> q734 (fun t=>q782 a b c t d f) e f
    have q784:= fun a b c d e=> q783 a b c d (fun t=>q307 d t e) e
    have q785:= fun a b c d e f g h=> q64 a c e (fun t=>q56 b d t f) f g h
    have q786:= fun a b c d e f g=> q785 a b (fun t=>q28 b t e) c d e f g
    have q787:= fun a b c d e f=> q63 a (fun t=>q30 t d) b c d e f
    have q788:= fun a b c=> q291 a b (fun t=>q296 c t)
    have q789:= fun a b=> q292 a b (fun t=>q788 a b t)
    have q790:= fun a b c d e f=> q451 c (fun t=>q666 a b d e f t)
    have q791:= fun a b c d e f g h i j=> q453 a (fun t=>q790 b t e g h j) c d f i
    have q792:= fun a b c d e f g h i j k=> q791 a c d f g h i j k (fun t=>q131 b e f t)
    have q793:= fun a b c d e f g h i j=> q792 a b (fun t=>q130 b t d e) c d e f g h i j
    have q794:= fun a b c d e f g h i=> q793 a b c d e (fun t=>q128 b d e t) f g h i
    have q795:= fun a b c d e f g h=> q794 a b c d e f g h (fun t=>q605 b d e g h t)
    have q796:= fun a b c=> q293 b c (fun t=>q366 a t)
    have q797:= fun a b c d e f=> q446 (fun t=>q786 a b c d t e f) f
    have q798:= fun a b c d e f=> q796 d f (fun t=>q706 a b c e t)
    have q799:= fun a b c d e f g h i=> q139 b c (fun t=>q798 a c d t g h) e f g i
    have q800:= fun a b c d e f g h i j k=> q799 b d e f (fun t=>q795 a c f t g h i j) g h j k
    have q801:= fun a b c d e f g h i j=> q800 a b c (fun t=>q596 a c t h) d e f g h i j
    have q802:= fun a b c d e f g h i=> q801 a (fun t=>q16 a t d) b c d e f g h i
    have q803:= fun a b c d e f g h=> q802 a b (fun t=>q82 a t c d) c d e f g h
    have q804:= fun a b c d e f g=> q450 (fun t=>q803 a b c t d e f g) g
    have q805:= fun a b c d e f g=> q804 b c d e f g (fun t=>q784 a b c f t)
    have q806:= fun a b c d e f=> q621 b (fun t=>q805 a b c t d e f) e
    have q807:= fun a b c d=> q459 a c (fun t=>q335 b c t d) d
    have q808:= fun a b c=> q807 (fun t=>q14 t b) a b c
    have q809:= fun a b c d e f g h i j=> q504 b e (fun t=>q179 a c d t) f g h i j
    have q810:= fun a b c d e f g h i j k=> q642 a (fun t=>q809 a b c t d e f g i k) d h j
    have q811:= fun a b c d e f g h i j=> q446 b (fun t=>q810 a b c d e f t g h i j)
    have q812:= fun a b c d e f g h i=> q292 (fun t=>q811 a b t c d e f g h i) f h
    have q813:= fun a b c d e f g=> q274 a d e f (fun t=>q192 b c t) g
    have q814:= fun a b c d e f=> q813 a b c (fun t=>q191 b c t) d e f
    have q815:= fun a b c d e f g h i j=> q812 a b (fun t=>q814 b c t d e f) d e g h i j
    have q816:= fun a b c d e f g h i=> q446 b (fun t=>q815 a b c d e t f g h i)
    have q817:= fun a b c d e f g h=> q292 (fun t=>q816 a b t c d e f g h) e g
    have q818:= fun a b c d e f g=> q215 a b (fun t=>q535 t f) c d e g
    have q819:= fun a b c d e f g=> q818 a (fun t=>q162 t f) b c d e g
    have q820:= fun a b c d e f g h=> q362 b e (fun t=>q819 a c d e f t g) g h
    have q821:= fun a b c d e f g=> q441 a (fun t=>q820 a b c t d e f g)
    have q822:= fun a b c d e f g=> q303 a c d e (fun t=>q389 b f t g)
    have q823:= fun a b c d e f=> q822 a b c d (fun t=>q390 b t e f) e f
    have q824:= fun a b c d e f g h i=> q821 b d (fun t=>q486 a c t e) f g h i
    have q825:= fun a b c d e f g h i=> q824 a (fun t=>q20 a t b c) c d e f g h i
    have q826:= fun a b c d e f g h i j k l m=> q37 a (fun t=>q825 t b c f h i j l m) c d e g k
    have q827:= fun a b c d e f g h i j k l m n=> q826 a b c d e g (fun t=>q130 c f t h) i j k l m n
    have q828:= fun a b c d e f g h i j k l m n o p=> q253 d i (fun t=>q827 a b c d e f g h t j k l n o) k l m p
    have q829:= fun a b c d e f g h i j k l m n o p q r s u=> q828 a b c d e f g h j k l m n r (fun t=>q823 i o p q t u) s
    have q830:= fun a b c d e f g h i j k l m n o p q r s u=> q829 (fun t=>q9 t a c f) b c d e f g h i j k l m n o p q r s u
    have q831:= fun a b c d e f g h i j k l m n o p q r s=> q506 (fun t=>q830 a b c d e t f g h i j k l m n o p q r s) h o p s
    have q832:= fun a b c d e f g h i j k l m n o p q r s=> q443 (fun t=>q831 a t b c d e f g h j k l m n o p q r s) i
    have q833:= fun a b c d e f g h i j k l m n o p q r s=> q832 a b c d e f (fun t=>q731 a b t g h n) g i j k l m n o p q r s
    have q834:= fun a b c d e f g h i j k l m n o p q r s=> q833 a b c (fun t=>q272 t m n s) d e f g h i j k l m o p q r s
    have q835:= fun a b c d e f g h i j k l m n o p q r=> q834 a b c d e f g (fun t=>q270 t l m r) h i j k l m n o p q r
    have q836:= fun a b c d e f g h i j k l m n o p q=> q835 a b c d e f g h i (fun t=>q234 t j k l) j k l m n o p q
    have q837:= fun a b c d e f g h i j k l m n o p q r s=> q276 d i j m (fun t=>q836 a b c e f g h j k l t n o p q r s) n
    have q838:= fun a b c d e f g h i j k l m n o p q r s u=> q837 a b c d e f h j k l m n (fun t=>q192 g i t) o p q r s u
    have q839:= fun a b c d e f g h i j k l m n o p q r s=> q838 a b c d e f g h i j (fun t=>q191 g i t) k l m n o p q r s
    have q840:= fun a b c d e f g h i j k l m n o p q r=> q839 a b c d e f g h i (fun t=>q187 i t) j k l m n o p q r
    have q841:= fun a b c d e f g h i j k l m n o p q r=> q642 a h (fun t=>q840 a b c d e f g h t i j k l m n p q r) n o
    have q842:= fun a b c d e f g h i j k l m n o p q=> q841 a b c d e f g (fun t=>q180 a g t j) h i j k l m n o p q
    have q843:= fun a b c d e f g h i j k l m n o p q=> q817 a d h (fun t=>q842 a b c d e f g h i t j k l n o p q) l m n q
    have q844:= fun a b c d e f g h i j k l m n o p=> q292 (fun t=>q843 a b c d e f t g h i j k l m n o p) k m
    have q845:= fun a b c d e f g h i j k l m n o=> q844 a b c d e f g (fun t=>q474 t j l) h i j k l m n o
    have q846:= fun a b c d e f g h i j k l m n=> q845 a b (fun t=>q596 a b t h) c d e f g h i j k l m n
    have q847:= fun a b c d e f g h i j k l m=> q846 a b c d e (fun t=>q222 t f) f g h i j k l m
    have q848:= fun a b c d e f g h i j k l m n=> q847 a b c (fun t=>q149 d t e f) e g h i j k l m n
    have q849:= fun a b c d e f g h i j k l m=> q446 c (fun t=>q848 a b c d e f t g h i j k l m)
    have q850:= fun a b c d e f g h i j k l=> q849 a b (fun t=>q151 t c d e) c d e f g h i j k l
    have q851:= fun a b c d e f g h i j k=> q850 a b c d e f g (fun t=>q808 f t k) h i j k
    have q852:= fun a b c d e f g h i j k=> q451 e (fun t=>q851 a b c d f g h i j k t)
    have q853:= fun a b c d e f g h i j=> q852 a b c d (fun t=>q145 c d t e) e f g h i j
    have q854:= fun a b c d e f g h i j=> q806 a b c (fun t=>q853 b c d e t f g h i j) f g
    have q855:= fun a b c d e f g h i=> q450 (fun t=>q854 a b c d t e f g h i) i
    have q856:= fun a b c d e f g h=> q855 a b c d e f g h (fun t=>q784 a b c e t)
    have q857:= fun a b c d e f g=> q621 b (fun t=>q856 a b c t d e f g) d
    have q858:= fun a b c d e f g=> q520 b e (fun t=>q180 a c d t) f g
    have q859:= fun a b c d e f=> q858 a b c d (fun t=>q179 a c d t) e f
    have q860:= fun a b c d=> q447 (fun t=>q87 t a b c) d
    have q861:= fun a b c d e f g=> q506 (fun t=>q860 t a b d) c e f g
    have q862:= fun a b c d e f g=> q861 a b c (fun t=>q356 t f g) d e g
    have q863:= fun a b c d e f g h i j k=> q862 c d (fun t=>q600 a b t e f g) h i j k
    have q864:= fun a b c d e f g h i j k l m n=> q362 e h j m (fun t=>q863 a b c d f g i k l t n)
    have q865:= fun a b c d e f g h i j k l m n o p=> q864 a b c d e f g h (fun t=>q235 i t j k) l m n o p
    have q866:= fun a b c d e f g h i j k l m n o p=> q865 a b c d e f (fun t=>q200 t g k) h i j k l m n o p
    have q867:= fun a b c d e f g h i j k l m n o=> q866 a b c d e f g h i j k (fun t=>q163 g t) l m n o
    have q868:= fun a b c d e f g h i j k l m n o p q=> q277 c i (fun t=>q867 a b d e f g h i j t m n o p q) k l m
    have q869:= fun a b c d e f g h i j k l m n o p=> q276 c (fun t=>q868 a b c d e f g t h i j k l m n o p) h j k l
    have q870:= fun a b c d e f g h i j k l m n o p q r=> q101 b e (fun t=>q869 a c d t f g h i j k l m n o q r) f p
    have q871:= fun a b c d e f g h i j k l m n o p q=> q870 a b c d e f g h i j (fun t=>q262 j t l) k l m n o p q
    have q872:= fun a b c d e f g h i j k l m n o p q r=> q640 a h i j (fun t=>q871 a b c d e f g i k t l m n o p q r)
    have q873:= fun a b c d e f g h i j k l m n o p q=> q872 a b c d e f g h (fun t=>q859 a d h t k l) i j k l m n o p q
    have q874:= fun a b c d e f g h i j k l m n o p q=> q873 a b c d e f g h i j (fun t=>q493 i t k n q) k l m o p q
    have q875:= fun a b c d e f g h i j k l m n o p q=> q291 (fun t=>q874 a b c d e f g t h i j k l m n o q) l p
    have q876:= fun a b c d e f g h i j k l m n o p q=> q875 a b c d e f g h i j k l m (fun t=>q322 n t) o p q
    have q877:= fun a b c d e f g h i j k l m n o p=> q876 a b c d e f g (fun t=>q324 t m) h i j k l m n o p
    have q878:= fun a b c d e f g h i j k l m n o=> q877 a b c d e f g h i j k l m n (fun t=>q296 m t) o
    have q879:= fun a b c d e f g h i j k l m n o=> q857 a b d k l (fun t=>q878 b c d e f g h i j k l m t n o) n
    have q880:= fun a b c d e f g h i j k l m n=> q879 a b c d e f g h i j k l (fun t=>q808 k t n) m n
    have q881:= fun a b c d e f g h i j k l m=> q880 a b c d e f g h (fun t=>q222 t i) i j k l m
    have q882:= fun a b c d e f g h i j k l m=> q451 i (fun t=>q881 a b c d e f g h j k l m t)
    have q883:= fun a b c d e f g h i j k l=> q446 e (fun t=>q882 a b c d e f g h i t j k l)
    have q884:= fun a b c d e f g h i j k l m=> q883 a b c d e f g h (fun t=>q145 g i t j) k l m
    have q885:= fun a b c d e f g h i j k l=> q884 a b c d (fun t=>q151 t f h i) e f g h i j k l
    have q886:= fun a b c d e f g h i j k=> q885 a b c d e f (fun t=>q149 f t g h) g h i j k
    have q887:= fun a b c d e f g h i j=> q806 a b d (fun t=>q886 a b c d e f g t h i j) h i
    have q888:= fun a b c d e f g h i=> q887 a b (fun t=>q16 b t e) c d e f g h i
    have q889:= fun a b c d e f g h=> q888 a b c (fun t=>q82 b t d e) d e f g h
    have q890:= fun a b c d e f g h=> q450 (fun t=>q889 a b c d t e f g) h
    have q891:= fun a b c d e f g=> q890 a b c d e f g (fun t=>q784 a b c e t)
    have q892:= fun a b c d e f=> q621 b (fun t=>q891 a b c t d e f) d
    have q893:= fun a b c d e f=> q736 (fun t=>q87 t a b c) d e f
    have q894:= fun a b c d e f g=> q893 a b c d e (fun t=>q339 b f t g)
    have q895:= fun a b c d e f g h i=> q101 a c (fun t=>q894 b t d e f g i) d h
    have q896:= fun a b c d e f g h i j=> q506 (fun t=>q895 a t b c d f g i j) e g h j
    have q897:= fun a b c d e f g h i j k l m n=> q896 b d e f (fun t=>q600 a c t g h i) j k l m n
    have q898:= fun a b c d e f g h i j k l m n o p=> q897 a b c d e f g h (fun t=>q235 i t j k) l m n o p
    have q899:= fun a b c d e f g h i j k l m n o=> q898 a (fun t=>q16 a t d) b c d e f g h i j k l m n o
    have q900:= fun a b c d e f g h i j k l m n o=> q899 a b (fun t=>q82 a t c d) c e f g h i j k l m n o
    have q901:= fun a b c d e f g h i j k l m n o=> q450 (fun t=>q900 a b c t d e f g h i j k l m o) n
    have q902:= fun a b c d e f=> q97 a c d (fun t=>q151 b d e t) f
    have q903:= fun a b c d e f g h i j=> q277 (fun t=>q902 a t b c d j) e f g h i
    have q904:= fun a b c d e f g h i j=> q903 a b c d e g (fun t=>q262 f t i) h i j
    have q905:= fun a b c d e f g h i j k l m n o p q r s=> q904 b d e f j k (fun t=>q901 a c e g h i k t m n o p q r s) l m q
    have q906:= fun a b c d e f g h i j k l m n o p q r s=> q905 a b c d e f g h (fun t=>q200 t i m) j k l m n o p q r s
    have q907:= fun a b c d e f g h i j k l m n o p q r=> q906 a b c d e f g (fun t=>q203 t h l) h i j k l m n o p q r
    have q908:= fun a b c d e f g h i j k l m n o p q r=> q907 a b c d e f g h i j k l m n o (fun t=>q344 e h p t) q r
    have q909:= fun a b c d e f g h i j k l m n o p q=> q908 a b c d e f g h i j k l (fun t=>q163 h t) m n o p q
    have q910:= fun a b c d e f g h i j k l m n o p=> q909 a b c d e f (fun t=>q159 t g) g h i j k l m n o p
    have q911:= fun a b c d e f g h i j k l m n o=> q910 a (fun t=>q16 a t d) b c d e f g h i j k l m n o
    have q912:= fun a b c d e f g h i j k l m n=> q911 a b (fun t=>q82 a t c d) c d e f g h i j k l m n
    have q913:= fun a b c d e f g h i j k l m=> q450 (fun t=>q912 a b c t d e f g h i j k l m) l
    have q914:= fun a b c d e f g h i j k l m=> q913 b c d e f g h i j k l (fun t=>q784 a b c j t) m
    have q915:= fun a b c d e f g h i j k l=> q474 g k (fun t=>q914 a b c d e f g h i j k t l)
    have q916:= fun a b c d e f g h i j k=> q621 b (fun t=>q915 a b c t d e f g h i j k) i
    have q917:= fun a b c d e f g h i j=> q916 a b c d (fun t=>q222 t g) e f g h i j
    have q918:= fun a b c d e=> q482 a (fun t=>q222 t e) b c d e
    have q919:= fun a b c d e f=> q600 a b c d (fun t=>q197 c t f) e
    have q920:= fun a b c d e f g h i=> q302 c g h (fun t=>q919 a b d e f t) i
    have q921:= fun a b c d e f g h i=> q506 c (fun t=>q920 a b c t d e f g h) f g i
    have q922:= fun a b c d e f g h i j k l m=> q921 a b d i j k l (fun t=>q525 c e f g h k t m) m
    have q923:= fun a b c d e f g h i j k l m n=> q922 a b c (fun t=>q501 b c t e f g h m) d f g h i j k l n
    have q924:= fun a b c d e f g h i j k l m n o=> q923 a c d e f (fun t=>q111 b t g m) g h i j k l n o
    have q925:= fun a b c d e f g h i j k l m n o=> q924 a b c d f g h (fun t=>q151 e g h t) i j k l m n o
    have q926:= fun a b c d e f g h i j k l m n o=> q441 (fun t=>q925 a t b c d e f g h j k l m n o) i
    have q927:= fun a b c d e f g h i j k l m n o p q r s=> q276 (fun t=>q926 a b c t d e f g i k o p q r s) h j l m n
    have q928:= fun a b c d e f g h i j k l m n o p q r s u=> q927 a b c d e f g h (fun t=>q245 t j l o) i k m n o p q r s u
    have q929:= fun a b c d e f g h i j k l m n o p q r s=> q928 a b c d e f g h i j k l (fun t=>q226 j l t n) m n o p q r s
    have q930:= fun a b c d e f g h i j k l m n o p q r=> q929 a b c d e f g h i j (fun t=>q235 j t k m) k l m n o p q r
    have q931:= fun a b c d e f g h i j k l m n o p q=> q918 h j (fun t=>q930 a b c d e f g h i j t k l m n o p q) k l
    have q932:= fun a b c d e f g h i j k l m n o p=> q931 a b c (fun t=>q82 a t d e) d e f g h i j k l m n o p
    have q933:= fun a b c d e f g h i j k l m n o=> q450 (fun t=>q932 a b c d t e f g h i j k l m n o) n
    have q934:= fun a b c d e f g h i j k l m n=> q933 a b c d e f (fun t=>q222 t i) g h i j k l m n
    have q935:= fun a b c d e=> q918 b c (fun t=>q246 a c t e) d e
    have q936:= fun a b c d e f g h i j k l m=> q934 a b c d (fun t=>q935 t e f g h) e f g h i j k l m
    have q937:= fun a b c d e f g h i j k l m=> q936 b c d e (fun t=>q917 a b c t f g h i j m) f g h i j k l m
    have q938:= fun a b c d e f g h i j k l=> q937 a b c (fun t=>q596 b c t h) d e f g h i j k l
    have q939:= fun a b c d e f g h i j k=> q938 a b c d e f g h i j (fun t=>q784 a b c h t) k
    have q940:= fun a b c d e f g h i j=> q621 b (fun t=>q939 a b c t d e f g h i j) g
    have q941:= fun a b c d e f g h i=> q892 a b c g h (fun t=>q940 a b c d e f g h t i)
    have q942:= fun a b c=> q533 a (fun t=>q354 a t b) b c
    have q943:= fun a b c d e=> q510 a b (fun t=>q808 c t e) d
    have q944:= fun a b c d e f=> q943 (fun t=>q271 t b c f) a d e f
    have q945:= fun a b c d e=> q944 (fun t=>q265 t a b e) a b c d e
    have q946:= fun a b c d e f g h i=> q941 a b c d (fun t=>q945 t e f h i) e f g i
    have q947:= fun a b c d e f g h=> q474 d g (fun t=>q946 a b c d e f g t h)
    have q948:= fun a b c d e f g h i j k=> q137 c d f (fun t=>q795 a b e t g h i j) g h k
    have q949:= fun a b c d e f g=> q520 a c d (fun t=>q493 b t e f g) e
    have q950:= fun a b c d e f g=> q949 a b c d e (fun t=>q808 f t g) g
    have q951:= fun a b c d e f g h i=> q950 (fun t=>q429 a t b c g h) d e f g h i
    have q952:= fun a b c d e f g h i j=> q506 (fun t=>q951 a t c d e f g h j) b h i j
    have q953:= fun a b c d e f g h i j=> q952 a c d (fun t=>q166 b d t) e f g h i j
    have q954:= fun a b c d e f g h i=> q953 a b c d e (fun t=>q180 a b d t) f g h i
    have q955:= fun a b c d e f g h=> q954 a b (fun t=>q178 a b t c) c d e f g h
    have q956:= fun a b c d e f g=> q955 a b c (fun t=>q203 c t d) d e f g
    have q957:= fun a b c d e f=> q600 a b c d e (fun t=>q227 b c t f)
    have q958:= fun a b c d e f g h i=> q484 c g (fun t=>q957 a b d e f t) h i
    have q959:= fun a b c d e f g h i j k l=> q506 d (fun t=>q958 a b c t e f g h i) j k l
    have q960:= fun a b c d e f g h i j k l m=> q959 a b c (fun t=>q130 b t d e) f g h i j k l m
    have q961:= fun a b c d e f g h i j k l m n=> q960 a b (fun t=>q151 t c e f) d e g h i j k l m n
    have q962:= fun a b c d e f g h i j k l m n o p q r=> q138 c d f g (fun t=>q961 a b e t h i j k l m n o p r) h q
    have q963:= fun a b c d e f g h i j k l m n o p q=> q136 c d f g h (fun t=>q962 a b c d e f g h t i j k l m n o p q) p
    have q964:= fun a b c d e f g h i j k l m n o p q=> q963 a b c d e f (fun t=>q796 t n o) g h i j k l m n p q
    have q965:= fun a b c d e f g h i j k l m n o p q r=> q964 a b c d e f g i k l (fun t=>q192 h j t) m n o p q r
    have q966:= fun a b c d e f g h i j k l m n o p q=> q965 a b c d e f g h i j k (fun t=>q191 h j t) l m n o p q
    have q967:= fun a b c d e f g h i j k l m n o p=> q966 a b c d e f g h i j k l m n (fun t=>q193 h j t) o p
    have q968:= fun a b c d e f g h i j k l m n o=> q967 a b c d e f g h i j (fun t=>q187 j t) k l m n o
    have q969:= fun a b c d e f g h i j k l m n o=> q640 a h i (fun t=>q968 a b c d e f g h i t k l m n o) j
    have q970:= fun a b c d e f g h i j k l m n=> q969 a b c d e f g h (fun t=>q956 a h t j k l n) i j k l m n
    have q971:= fun a b c d e f g h i j k l m=> q789 (fun t=>q970 a b c d e f g t h i j k l m) k
    have q972:= fun a b c d e f g h i j k l m=> q971 b c d e f g h (fun t=>q947 a b c t i j k m) i j k l m
    have q973:= fun a b c d e f g h i j k l=> q972 a b c (fun t=>q596 b c t i) d e f g h i j k l
    have q974:= fun a b c d e f g h i j k=> q973 a b c (fun t=>q82 b t d f) d e f g h i j k
    have q975:= fun a b c d e f g h i j=> q450 (fun t=>q974 a b c d e t f g h i j) i
    have q976:= fun a b c d e f g h i=> q621 b (fun t=>q975 a b c t d e f g h i) f
    have q977:= fun a b c d e f g h i=> q976 a b c (fun t=>q942 t g h) d e f h i
    have q978:= fun a b c d e f g h=> q892 a b c e f (fun t=>q977 a b c d e f t g h)
    have q979:= fun a b c d e f g=> q978 a b c d e f (fun t=>q784 a b c e t) g
    have q980:= fun a b c d e f g h i j k=> q948 a b c e f g h (fun t=>q151 d f h t) i j k
    have q981:= fun a b c d e f g h i j k=> q446 (fun t=>q980 a b c t d e f g i j k) h
    have q982:= fun a b c d e f g h i j k l=> q981 b c d e f g h (fun t=>q979 a b c t i j l) i j k
    have q983:= fun a b c d e f g h i j k=> q982 a b c (fun t=>q596 b c t h) d e f g h i j k
    have q984:= fun a b c d e f g h i j=> q983 a b c (fun t=>q82 b t d f) d e f g h i j
    have q985:= fun a b c d e f g h i=> q450 (fun t=>q984 a b c d e t f g h i) h
    have q986:= fun a b c d e f g h=> q621 b (fun t=>q985 a b c t d e f g h) e
    have q987:= fun a b c d e f g h=> q986 a b c (fun t=>q942 t f g) d e g h
    have q988:= fun a b c d e f g=> q892 a b c d e (fun t=>q987 a b c d e t f g)
    have q989:= fun a b c d e f=> q988 a b c d e (fun t=>q784 a b c d t) f
    have q990:= fun a b c d e f g h=> q137 b c d (fun t=>q128 a t e f) e g h
    have q991:= fun a b c d e f g h=> q990 a b c e f g (fun t=>q145 d f g t) h
    have q992:= fun a b c d e f g h=> q451 (fun t=>q991 a b c d e f t g) h
    have q993:= fun a b c d e f g h i j k=> q992 c d e f g h k (fun t=>q989 a b c i j t)
    have q994:= fun a b c d e f g h i j k=> q993 a b c d e f (fun t=>q942 t j k) g h i k
    have q995:= fun a b c d e f g h i j=> q892 a b c h i (fun t=>q994 a b c d e f g h i t j)
    have q996:= fun a b c d e f g h i=> q995 a b c (fun t=>q596 b c t g) d e f g h i
    have q997:= fun a b c d e f g h=> q996 a b c (fun t=>q82 b t d e) d e f g h
    have q998:= fun a b c d e f g=> q450 (fun t=>q997 a b c d t e f g) g
    have q999:= fun a b c d e f=> q998 a b c d e f (fun t=>q784 a b c e t)
    have q1000:= fun a b c d e=> q621 b (fun t=>q999 a b c t d e) d
    have q1001:= fun a b c d=> q444 (fun t=>q123 t a b d) c
    have q1002:= fun a b c=> q1001 a b (fun t=>q367 a t c) c
    have q1003:= fun a b c d=> q759 a b c (fun t=>q285 c t) d
    have q1004:= fun a b c=> q447 a (fun t=>q1003 a b t c)
    have q1005:= fun a b c d e f=> q707 a b c d (fun t=>q305 e f t)
    have q1006:= fun a b c d e f g=> q1000 a b c g (fun t=>q1005 b d e f g t)
    have q1007:= fun a b c d e f g h=> q1006 a b c d e (fun t=>q145 e f g t) h
    have q1008:= fun a b c d e f g=> q1007 a b c (fun t=>q82 b t d e) d e f g
    have q1009:= fun a b c d e f=> q621 b (fun t=>q1008 a b c t d e f) f
    have q1010:= fun a b c d e f=> q451 (fun t=>q1009 a b c d t e) f
    have q1011:= fun a b c d e f=> q450 (fun t=>q1010 a b c t d f) e
    have q1012:= fun a b c d e=> q1011 a b c d (fun t=>q784 a b c d t) e
    have q1013:= fun a b c d=> q283 a b (fun t=>q285 b t) c d
    have q1014:= fun a b c d=> q1013 a b c (fun t=>q356 b t d)
    have q1015:= fun a b c=> q447 a (fun t=>q1014 a t b c)
    have q1016:= fun a b c d=> q1014 a b (fun t=>q337 b c t d) d
    have q1017:= fun a b c=> q447 a (fun t=>q1016 a t b c)
    have q1018:= fun a b c d e f=> q708 a b c d (fun t=>q305 e f t)
    have q1019:= fun a b c d e=> q621 a (fun t=>q1018 a t b c d e) d
    have q1020:= fun a b c d e=> q450 (fun t=>q1019 a t b c d) e
    have q1021:= fun a b c d e f=> q1020 b d e f (fun t=>q784 a b c e t)
    have q1022:= fun a b c d e=> q1000 a b c e (fun t=>q1021 a b c d e t)
    have q1023:= fun a b c d e f=> q97 b (fun t=>q82 a t c d) c e f
    have q1024:= fun a b c d e f=> q450 (fun t=>q1023 a b c t d e) f
    have q1025:= fun a b c=> q290 a c (fun t=>q365 b t)
    have q1026:= fun a b c d e=> q731 a b c d (fun t=>q196 c t e) e
    have q1027:= fun a b c d e f g h i=> q495 c d e f (fun t=>q224 a b f t) g h i
    have q1028:= fun a b c d e f g h i j=> q640 a c d e (fun t=>q1027 b c e f g t h i j)
    have q1029:= fun a b c d e f g h i j k=> q290 (fun t=>q1028 a b t c d e f g h k) i j
    have q1030:= fun a b c d e f g h i j k l=> q1029 a b e f g h i j k (fun t=>q1002 c d t) l
    have q1031:= fun a b c d e f=> q290 (fun t=>q640 a t b c d) e f
    have q1032:= fun a b c d e f g=> q1031 a b c d f (fun t=>q383 e t g)
    have q1033:= fun a b c d e f=> q1032 a b c d e (fun t=>q384 e t f) f
    have q1034:= fun a b c d e f=> q1033 a b (fun t=>q263 t d e) c d f
    have q1035:= fun a b c d e f=> q1034 a b (fun t=>q226 t c d e) d e f
    have q1036:= fun a b c d e f g h i=> q276 b d e (fun t=>q1035 a c f t h i) g h
    have q1037:= fun a b c d e f g h=> q520 b d (fun t=>q1036 a b c d e t f g h) f g
    have q1038:= fun a b c d e f g h i=> q1037 a b c (fun t=>q531 t e g h) d f g i
    have q1039:= fun a b c d e f g h i=> q1038 a b c d (fun t=>q381 t h i) e f g h
    have q1040:= fun a b c d e f g h i j k=> q393 c f i j (fun t=>q1039 a b d e f g h t k) k
    have q1041:= fun a b c d e f g h i j=> q1040 a b c d (fun t=>q222 t f) e f g h i j
    have q1042:= fun a b c d e f g h i=> q446 b (fun t=>q1041 a b c d e t f g h i)
    have q1043:= fun a b c d e f g h i=> q299 (fun t=>q645 a b t c d h) e f g i
    have q1044:= fun a b c d e f g h i j k l=> q1043 b d e f (fun t=>q1026 a c t g h) i j k l
    have q1045:= fun a b c d e f g h i j k l m n o=> q1042 a d h i (fun t=>q1044 a b c e f g i t j l m n) k l n o
    have q1046:= fun a b c d e f g h i j k l m n=> q1045 a (fun t=>q16 a t f) b c d e f g h i j k l m n
    have q1047:= fun a b c d e f g h i j k l m n=> q1046 a b c d (fun t=>q82 a t e f) e g h i j k l m n
    have q1048:= fun a b c d e f g h i j k l m n=> q1047 a b c d e f g h i k l (fun t=>q305 i j t) m n
    have q1049:= fun a b c d e f g h i j k l m=> q1048 a b c d e f g (fun t=>q308 t h i) h i j k l m
    have q1050:= fun a b c d e f g h i j k l m=> q1000 a b c i (fun t=>q1049 b c d e f g h i t j k l m)
    have q1051:= fun a b c d e f g h i j k l m=> q1050 a b c d e f g (fun t=>q145 f g t h) i j k l m
    have q1052:= fun a b c d e f g h i j k l=> q1051 a b c d e f g h i (fun t=>q808 i t l) j k l
    have q1053:= fun a b c d e f g h i j k=> q1017 (fun t=>q1052 a b c d t e f g h i j k) h k
    have q1054:= fun a b c d e f g h i j=> q1012 a b c h (fun t=>q1053 a b c d e f g h i j t)
    have q1055:= fun a b c d e f g h i=> q1054 a b c (fun t=>q151 t d e f) d e f g h i
    have q1056:= fun a b c d e f g h=> q1022 a b c (fun t=>q1055 a b c d e t f g h) f
    have q1057:= fun a b c d e f g h=> q450 (fun t=>q1056 a b c d t e f g) h
    have q1058:= fun a b c d e f g=> q1057 a b c d e f g (fun t=>q784 a b c e t)
    have q1059:= fun a b c d e f=> q621 b (fun t=>q1058 a b c t d e f) d
    have q1060:= fun a b c d=> q443 (fun t=>q544 a b t c) d
    have q1061:= fun a b c d e f=> q1060 a b c (fun t=>q270 t d e f)
    have q1062:= fun a b c d e f g h i=> q276 c e f g (fun t=>q1061 a b d t h i) h
    have q1063:= fun a b c d e f g h i=> q1062 a b c d f g (fun t=>q263 e t h) h i
    have q1064:= fun a b c d e f g h=> q1063 a b c d e f (fun t=>q222 t g) g h
    have q1065:= fun a b c d e f g=> q446 c (fun t=>q1064 a b c d e f t g)
    have q1066:= fun a b c d e f g h i j k l m n o p=> q138 c d e (fun t=>q1030 a b t g h i j k l m n p) f g o
    have q1067:= fun a b c d e f g h i j k l m n o p=> q1066 a b c (fun t=>q82 a t d g) e f g h i j k l m n o p
    have q1068:= fun a b c d e f g h i j k l m n o=> q450 (fun t=>q1067 a b c d e f t g h i j k l m n o) n
    have q1069:= fun a b c d e f g h i j k l m n o=> q1068 a b c d e f g h i j l m (fun t=>q387 k t) n o
    have q1070:= fun a b c d e f g h i j k l m n o=> q444 (fun t=>q1069 a t b c d e f g h i k l m n o) j
    have q1071:= fun a b c d e f g h i j k l m n o p=> q276 c i j (fun t=>q1070 a b d e f g h i j k t m n o p) l m
    have q1072:= fun a b c d e f g h i j k l m n o=> q1071 a b c d e f g h i j k (fun t=>q493 h t l m o) l m n o
    have q1073:= fun a b c d e f g h i j k l m n=> q1072 a b c d e f g h i (fun t=>q222 t k) j k l m n
    have q1074:= fun a b c d e f g h i j k l m=> q446 c (fun t=>q1073 a b c d e f g h i j t k l m)
    have q1075:= fun a b c d e f g h i j k l m n=> q1074 a b (fun t=>q151 t c f g) c d e h i j k l m n
    have q1076:= fun a b c d e f g h i j k l m=> q450 (fun t=>q1075 a b c d e t f g h i j k l m) l
    have q1077:= fun a b c d e=> q209 (fun t=>q21 t a b c) c d e
    have q1078:= fun a b c d e f g h i j=> q215 a d e (fun t=>q1077 b c t g i) f h j
    have q1079:= fun a b c d e f g h i j k=> q1078 (fun t=>q109 t c d) a b e f g h i j k
    have q1080:= fun a b c d e f g h i j=> q1079 a b c d e f g h i j (fun t=>q110 c d t)
    have q1081:= fun a b c d e f g h i j k l m n o p q r s u v=> q1076 a d e (fun t=>q1080 b c t g i m n o p r) f h j k l q s u v
    have q1082:= fun a b c d e f g h i j k l m n o p q r s u=> q443 (fun t=>q1081 a t b c d e f g h i j k l m n o p q r s u) n
    have q1083:= fun a b c d e f g h i j k l m n o p q r s u v=> q1082 a b c d e f g h j k m n o (fun t=>q155 i l t) p q r s u v
    have q1084:= fun a b c d e f g h i j k l m n o p q r s u=> q1083 a b c d e f g (fun t=>q158 t h) h i j k l m n o p q r s u
    have q1085:= fun a b c d e f g h i j k l m n o p q r s u v w x=> q199 b (fun t=>q1084 a c d e f g h t j k l m n o p q r u w x) i l m s v
    have q1086:= fun a b c d e f g h i j k l m n o p q r s u v w=> q1085 a (fun t=>q13 t k) b c d e f g h i j k l m n o p q r s u v w
    have q1087:= fun a b c d e f g h i j k l m n o p q r s u v=> q1086 a b c d e f g h i j k l (fun t=>q535 t o) m n o p q r s u v
    have q1088:= fun a b c d e f g h i j k l m n o p q r s u v=> q190 j (fun t=>q1087 a b c d e f g h i j t k l m n o q r s u v) p r
    have q1089:= fun a b c d e f g h i j k l m n o p q r s u v w=> q1088 a b c d e f g h i j k l m n o (fun t=>q260 t p r) q s u v w
    have q1090:= fun a b c d e f g h i j k l m n o p q r s u v w=> q253 c i (fun t=>q1089 a b c d e f g h i j k t l m n p q r s u v w) m n o v
    have q1091:= fun a b c d e f g h i j k l m n o p q r s u v w=> q276 d l m (fun t=>q1090 a b c e f g h i j k l m n o p t q r s u v w) q r
    have q1092:= fun a b c d e f g h i j k l m n o p q r s u v=> q504 d k l m (fun t=>q1091 a b c d e f g h i j k l m n o t p q r s u v) q r v
    have q1093:= fun a b c d e f g h i j k l m n o p q r s u=> q1092 a b c d e f g h i j k l m n o (fun t=>q493 k t p q u) p q r s u
    have q1094:= fun a b c d e f g h i j k l m n o p q r s u v w=> q1093 b d e f h i j k l m (fun t=>q1065 a c f g t n w) n o p q r s u v w
    have q1095:= fun a b c d e f g h i j k l m n o p q r s u v=> q1094 a b (fun t=>q16 b t g) c d e f g h i j k l m n o p q r s u v
    have q1096:= fun a b c d e f g h i j k l m n o p q r s u=> q1095 a b c d e f g h i j k l m (fun t=>q222 t p) n o p q r s u
    have q1097:= fun a b c d e f g h i j k l m n o p q r s=> q446 e (fun t=>q1096 a b c d e f g h i j k l m n o t p q r s)
    have q1098:= fun a b c d e f g h i j k l m n o p q r=> q1097 a b c d (fun t=>q151 t f h i) e f g h i j k l m n o p q r
    have q1099:= fun a b c d e f g h i j k l m n o p q r=> q1098 a b c d e f (fun t=>q131 c t g p) g h i j k l m n o q r
    have q1100:= fun a b c d e f g h i j k l m n o p q=> q450 (fun t=>q1099 a b c d e f t g h i j k l m n o p q) p
    have q1101:= fun a b c d=> q443 (fun t=>q1077 t a b c d) c
    have q1102:= fun a b c d e=> q1060 a b c (fun t=>q357 t d e)
    have q1103:= fun a b c d e f g h=> q392 d e f (fun t=>q1102 a b c t h) g h
    have q1104:= fun a b c d e f g h=> q1103 a b c d f g (fun t=>q381 e t h) h
    have q1105:= fun a b c d e f g h i j=> q1104 a b c d f (fun t=>q493 e t g h j) i j
    have q1106:= fun a b c d e f g h i j=> q531 f (fun t=>q1105 a b c d e t g h i j) g h
    have q1107:= fun a b c d e f g h i=> q1106 a b c d (fun t=>q201 t e f) e f g h i
    have q1108:= fun a b c d e f g h i j k l m n o p q r s=> q1100 a b d e f g i j k (fun t=>q1107 a c f h t n o p s) l m o p q r s
    have q1109:= fun a b c d e f g h i j k l m n o p q r=> q1108 a b (fun t=>q16 b t f) c d e f g h i j k l m n o p q r
    have q1110:= fun a b c d e f g h i j k l m n o p q r=> q1109 a b c d e f (fun t=>q145 f g t h) h i j k l m n o p q r
    have q1111:= fun a b c d e f g h i j k l m n o p q r=> q446 e (fun t=>q1110 a b c d f g h i j k l m t n o p q r)
    have q1112:= fun a b c d e f g h i j k l m n o p q=> q1111 a b c d (fun t=>q151 t f g h) e f g h i j k l m n o p q
    have q1113:= fun a b c d e f g h i j k l m n o p=> q450 (fun t=>q1112 a b c d e f t g h i j k l m n o p) o
    have q1114:= fun a b c d e=> q493 (fun t=>q201 t a c) b c d e
    have q1115:= fun a b c d e f g h=> q274 a (fun t=>q1114 t e f g h) b c d f
    have q1116:= fun a b c d e f g=> q277 a b c d (fun t=>q1115 a b c d t e f g) e
    have q1117:= fun a b c d e f=> q446 a (fun t=>q1116 a b c d t e f)
    have q1118:= fun a b c d e f g=> q643 a b c d e (fun t=>q109 b t f) g
    have q1119:= fun a b c d e f=> q441 (fun t=>q1118 a t b c d e f) f
    have q1120:= fun a b c d e f=> q450 (fun t=>q1119 a b c d t e) f
    have q1121:= fun a b c d e f=> q276 a (fun t=>q163 t f) b c d e
    have q1122:= fun a b c d e f g h=> q362 b c (fun t=>q1121 a c d e f t) g h
    have q1123:= fun a b c d e f g h i=> q1122 a b d e (fun t=>q270 c t f i) f g h
    have q1124:= fun a b c d e f g h=> q1123 a b c d e f g (fun t=>q357 c t h) h
    have q1125:= fun a b c d e f g h=> q443 a (fun t=>q1124 b c t d e f g h)
    have q1126:= fun a b c d e f g h i j k l=> q1125 (fun t=>q1120 a t b c f k) d e g h i j l
    have q1127:= fun a b c d e f g h i j k l m=> q1126 a b c d f g h i j (fun t=>q355 e g k t l) l m
    have q1128:= fun a b c d e f g h i j k l m n=> q1127 a c d e (fun t=>q109 b t g) f h i j k l m n
    have q1129:= fun a b c d e f g h i j k l m=> q441 (fun t=>q1128 a t b c d e f g h i j k l m) g
    have q1130:= fun a b c d e f g h i j k l m n=> q1129 a b c d e f (fun t=>q245 t h i k) g j k l m n
    have q1131:= fun a b c d e f g h i j k l m n=> q1117 d g (fun t=>q1130 a b c d e f g h t i j k m n) i l n
    have q1132:= fun a b c d e f g h i j k l m=> q1131 a b c d e f g h (fun t=>q262 h t i) i j k l m
    have q1133:= fun a b c d e f g h i j k l m n o p q r s u v=> q1113 a b c d f g j k l (fun t=>q1132 a c d e h i m t o p q u v) n q r s u v
    have q1134:= fun a b c d e f g h i j k l m n o p q r s u v=> q1133 a b c d e f g h i j k l m (fun t=>q371 t p s v) n o q r s u v
    have q1135:= fun a b c d e f g h i j k l m n o p q r s u v=> q1134 a b c d e f g h i j (fun t=>q298 t o p s) k l m n o q r s u v
    have q1136:= fun a b c d e f g h i j k l m n o p q r s u=> q1059 a b c o r (fun t=>q1135 a b c d e f g h i j k l m n o p q r t s u)
    have q1137:= fun a b c d e f g h i j k l m n o p q r s=> q1136 a b c (fun t=>q596 b c t n) d e f g h i j k l m n o p q r s
    have q1138:= fun a b c d e f g h i j k l m n o p q r=> q1137 a b c d e f g h i (fun t=>q308 t m n) j k l m n o p q r
    have q1139:= fun a b c d e f g h i j k l m n o p q=> q1138 a b c d e f g h i j k (fun t=>q306 t l m) l m n o p q
    have q1140:= fun a b c d e f g h i j k l m n o p=> q1000 a b c l (fun t=>q1139 a b c d e f g h i j k l t m n o p)
    have q1141:= fun a b c d e f g h i j k l m n o=> q1140 a b c d e f g h i j k l (fun t=>q808 l t o) m n o
    have q1142:= fun a b c d e f g h i j k l m n=> q1017 (fun t=>q1141 a b c d t e f g h i j k l m n) k n
    have q1143:= fun a b c d e f g h i j k l m=> q1012 a b c k (fun t=>q1142 a b c d e f g h i j k l m t)
    have q1144:= fun a b c d e f g h i j k l=> q1143 a b c d e f g h (fun t=>q222 t i) i j k l
    have q1145:= fun a b c d e f g h i j k=> q446 d (fun t=>q1144 a b c d e f g h t i j k)
    have q1146:= fun a b c d e f g h i j=> q1145 a b c (fun t=>q151 t d f g) d e f g h i j
    have q1147:= fun a b c d e f g h i=> q1146 a b c d (fun t=>q149 d t e f) e f g h i
    have q1148:= fun a b c d e f g h=> q1022 a b c (fun t=>q1147 a b c d e t f g h) f
    have q1149:= fun a b c d e f g=> q450 (fun t=>q1148 a b c d t e f g) g
    have q1150:= fun a b c d e f=> q1149 a b c d e f (fun t=>q784 a b c e t)
    have q1151:= fun a b c d e=> q621 b (fun t=>q1150 a b c t d e) d
    have q1152:= fun a b c d e f=> q276 a c d (fun t=>q263 b t f) e f
    have q1153:= fun a b c d e f g h=> q190 (fun t=>q1152 a t c d f g) b e h
    have q1154:= fun a b c d e f g=> q1153 a b (fun t=>q531 t d f g) c d e f g
    have q1155:= fun a b c d e f g h=> q1154 a b c (fun t=>q381 t g h) d e f
    have q1156:= fun a b c d e f g h i j=> q394 b e h i (fun t=>q1155 a c d e f g t j) j
    have q1157:= fun a b c d e f g h i j=> q1156 a b c e (fun t=>q270 d t f j) f g h i j
    have q1158:= fun a b c d e f g h i=> q1157 a b c d e f g (fun t=>q357 d t i) h i
    have q1159:= fun a b c d e f g h=> q1158 a b c d (fun t=>q222 t e) e f g h
    have q1160:= fun a b c d e f g=> q446 a (fun t=>q1159 a b c d t e f g)
    have q1161:= fun a b c d e f g h i=> q1060 a b d (fun t=>q1160 c e f t g h i)
    have q1162:= fun a b c d e f g h i j k=> q1161 a b c d (fun t=>q145 e f t g) h i j k
    have q1163:= fun a b c d e f g h i j=> q1162 a b (fun t=>q151 t d e f) c d e f g h i j
    have q1164:= fun a b c d e f g h i j k=> q1163 a b c d e f (fun t=>q338 t g i k) h j k
    have q1165:= fun a b c d e f g h i j k=> q1164 a b c d e f g i j (fun t=>q297 g h j t) k
    have q1166:= fun a b c d e f g h i j k l=> q1151 a b d i (fun t=>q1165 a c e f g h i j k t l)
    have q1167:= fun a b c d e f g h i j k=> q1017 (fun t=>q1166 a b c d t e f g h i j k) h k
    have q1168:= fun a b c d e f g h i j=> q1167 a b c d e f g h i (fun t=>q808 h t j) j
    have q1169:= fun a b c d e f g h i=> q1022 a b d (fun t=>q1168 a b c d e f t g h i) g
    have q1170:= fun a b c d e f g h=> q1012 a b d g (fun t=>q1169 a b c d e f g h t)
    have q1171:= fun a b c d e f g=> q1000 a b d g (fun t=>q1170 a b c d e f g t)
    have q1172:= fun a b c d e f g=> q450 (fun t=>q1171 a b c d e t f) g
    have q1173:= fun a b c d e f=> q1172 a b c d e f (fun t=>q784 a b d f t)
    have q1174:= fun a b c d e=> q1173 a b (fun t=>q16 b t d) c d e
    have q1175:= fun a b c d=> q621 b (fun t=>q1174 a b c t d) d
    have q1176:= fun a b c=> q1175 (fun t=>q2 t a) a b c
    have q1177:= fun a b c d e f g h i=> q275 a c d e (fun t=>q742 b f t h i) g
    have q1178:= fun a b c d e f g h=> q274 a c d e (fun t=>q1177 a b c d e t f g h) f
    have q1179:= fun a b c d e f g h=> q138 a b c (fun t=>q125 t e f g) d e h
    have q1180:= fun a b c d e f g=> q137 a b c d e (fun t=>q1179 a b c d e f t g) g
    have q1181:= fun a b c d e=> q640 a b c (fun t=>q192 b t e) d
    have q1182:= fun a b c d e f g h i=> q1181 a c d (fun t=>q488 b e t f h i) g
    have q1183:= fun a b c d e f g h=> q483 b e f (fun t=>q1182 a b c d e f t g h) g h
    have q1184:= fun a b c d=> q447 a (fun t=>q330 t b c d)
    have q1185:= fun a b c d e=> q1184 (fun t=>q66 a t b) c d e
    have q1186:= fun a b c d e=> q451 c (fun t=>q1185 a b d e t)
    have q1187:= fun a b c d e f g h i=> q72 a (fun t=>q1186 t b f h i) b c d e g
    have q1188:= fun a b c d e f g h i j k=> q1187 a c d e f (fun t=>q146 b g t h) i j k
    have q1189:= fun a b c d e f g h i j k l m=> q1188 a c d e (fun t=>q437 b c t i j l) f g h k l m
    have q1190:= fun a b c d e f g h i j k l m n o p q=> q1183 b (fun t=>q1189 a c t d e f g h k n o p q) i j l m n q
    have q1191:= fun a b c d e f g h i j k l m n o p=> q1190 a b c d (fun t=>q79 b d t) e f g h i j k l m n o p
    have q1192:= fun a b c d e f g h i j k l m n o=> q448 (fun t=>q1191 a b c t d e f g h i j k l m n o) m
    have q1193:= fun a b c=> q447 (fun t=>q66 a t b) c
    have q1194:= fun a b c d e f g=> q72 a (fun t=>q1193 t b f) b c d e g
    have q1195:= fun a b c d e f g h i=> q1194 a b c d e (fun t=>q330 t g h i) f
    have q1196:= fun a b c d e f g h=> q1195 a b c (fun t=>q334 t f g h) d e f g h
    have q1197:= fun a b c d e f g h=> q451 e (fun t=>q1196 a b c d f g h t)
    have q1198:= fun a b c d e f g h i j=> q1197 a c d e (fun t=>q146 b f t g) h i j
    have q1199:= fun a b c d e f g h i j=> q446 (fun t=>q1198 a t b c d e f h i j) g
    have q1200:= fun a b c d e f g h i j k l m n o p=> q1199 a d e f g h (fun t=>q1192 a b c f g h i j k l m t n o p) n o p
    have q1201:= fun a b c d e f g h i j k l m n o=> q1200 a b c d (fun t=>q79 b d t) e f g h i j k l m n o
    have q1202:= fun a b c d e f g h i j k l m n=> q448 (fun t=>q1201 a b c t d e f g h i j k l m n) l
    have q1203:= fun a b c d e=> q736 (fun t=>q66 a t b) c d e
    have q1204:= fun a b c d e f g h=> q69 a (fun t=>q1203 t b e g h) c d f
    have q1205:= fun a b c d e f g h=> q1204 a b c d (fun t=>q159 t e) f g h
    have q1206:= fun a b c d e f g h i j=> q346 d (fun t=>q1205 a b c e t f g i) g h i j
    have q1207:= fun a b c d e f g h i j k l m n o p q r s u v=> q1206 a e f g h q r u (fun t=>q1202 b c d i j k l m n o p s t v) v
    have q1208:= fun a b c d e f g h i j k l m n o p q r s u v=> q290 (fun t=>q1207 a b c d e f g h i j k t l m n o p q r s u) s v
    have q1209:= fun a b c d e f g h i j k l m n o p q r s u v=> q1208 a b c d e f g h j k l m n o p q r s u v (fun t=>q1002 i k t)
    have q1210:= fun a b c d e f g h i j k l m n o p q r s u v w=> q138 e g i (fun t=>q1209 a b c d f g h i t j k l m n o p q r s u v) j k w
    have q1211:= fun a b c d e f g h i j k l m n o p q r s u v=> q137 e g i j k (fun t=>q1210 a b c d e f g h i j k t l m n o p q r s u v) v
    have q1212:= fun a b c d e f g h i j k l m n o p q r s u=> q1211 a b c d e f g h i j k l m (fun t=>q221 m t) n o p q r s u
    have q1213:= fun a b c d e f g h i j k l m n o p q r s u=> q1212 a b c d e f g h i j k l m (fun t=>q211 d m t s) n o p q r u
    have q1214:= fun a b c d e f g h i j k l m n o p q r s=> q355 i (fun t=>q1213 a b c d e f g h i j k l t m n o p q r s) m r s
    have q1215:= fun a b c d e f g h i j k l m n o p q r s=> q1214 a b c d e f g h i j k (fun t=>q311 t o q) l m n p q r s
    have q1216:= fun a b c d e f g h i j k l m n o p q r=> q1215 a b c d e f g h i j k (fun t=>q279 t n q) l m n o p q r
    have q1217:= fun a b c d e f g h i j k l m n o p q=> q1216 a b c d e f (fun t=>q79 c f t) g h i j k l m n o p q
    have q1218:= fun a b c d e f g h i j k l m n o p=> q448 (fun t=>q1217 a b c d e t f g h i j k l m n o p) k
    have q1219:= fun a b c d e f g h i j k l m n o=> q1218 a b c d e f (fun t=>q110 t h n) g h i j k l m n o
    have q1220:= fun a b c d e f g h i j k l m n=> q450 (fun t=>q1219 a b c d e f g t h i j k l m n) n
    have q1221:= fun a b c d e f g h i j k l m=> q1220 a b c d e f g (fun t=>q287 t k) h i j k l m
    have q1222:= fun a b c d e f g h i j k l=> q1221 a b c d e f g h i (fun t=>q322 t j) j k l
    have q1223:= fun a b c d e f g h i j k=> q449 f (fun t=>q1222 a b c d e f g h i t j k)
    have q1224:= fun a b c d e f=> q640 a b (fun t=>q204 t d f) c e
    have q1225:= fun a b c d e=> q1224 a b (fun t=>q191 b t c) c d e
    have q1226:= fun a b c d e f=> q1225 a b c (fun t=>q474 t d e) f
    have q1227:= fun a b c d e=> q292 (fun t=>q1226 a t b c d e) c d
    have q1228:= fun a b c d e=> q498 b (fun t=>q1227 a t c d e) c e
    have q1229:= fun a b c d e f g h i j k l=> q1228 c f (fun t=>q1223 a b c d e f g h t k l) i j
    have q1230:= fun a b c d e f g h i j k=> q1229 a b c d e f g h (fun t=>q322 t i) i j k
    have q1231:= fun a b c d e f g h i j k l=> q1230 a (fun t=>q9 t b d f) b c e g h i j k l
    have q1232:= fun a b c d e f g h i j k=> q1231 (fun t=>q2 t a) a b c d e f g h i j k
    have q1233:= fun a b c d e f g h i j=> q449 f (fun t=>q1232 a b c d e f g h t i j)
    have q1234:= fun a b c d e f g h i j=> q1233 a b c (fun t=>q45 a c t g) d e f h i j
    have q1235:= fun a b c d e f g h i=> q1234 a b c d e (fun t=>q130 c d t f) f g h i
    have q1236:= fun a b c d e f g h=> q450 (fun t=>q1235 a b c d e t f g h) h
    have q1237:= fun a b c d e f g=> q448 (fun t=>q1236 a b c t d e f g) e
    have q1238:= fun a b c d e f=> q1237 a b c d (fun t=>q1176 a c t) e f
    have q1239:= fun a b c d=> q449 b (fun t=>q1228 a b c d t)
    have q1240:= fun a b c d=> q1239 a b c (fun t=>q322 t d)
    have q1241:= fun a b c=> q449 b (fun t=>q1240 a b c t)
    have q1242:= fun a b c d e f=> q382 (fun t=>q141 a t b e) c d e f
    have q1243:= fun a b c d e=> q451 (fun t=>q1242 a t b c d e) e
    have q1244:= fun a b c d e f g=> q104 a (fun t=>q1243 t c d e f) b g
    have q1245:= fun a b c d e f g h i=> q1244 a b c e h (fun t=>q330 d f g t) i
    have q1246:= fun a b c d e f g h i=> q1245 a b c d e f g h (fun t=>q105 i t)
    have q1247:= fun a b c d e f g h i=> q447 a (fun t=>q1246 b c d t e f g h i)
    have q1248:= fun a b c d e f g h i=> q0 a (fun t=>q1247 b c d e f g h i t)
    have q1249:= fun a b c d e f g h i j=> q1248 a (fun t=>q66 b t c) d e f g h i j
    have q1250:= fun a b c d e f g h i=> q1249 a b c (fun t=>q67 b c t) d e f g h i
    have q1251:= fun a b c d e f g h=> q1250 (fun t=>q68 t a b) a b c d e f g h
    have q1252:= fun a b c d e f g h i j k=> q69 a (fun t=>q1251 t b e f h i j k) c d g
    have q1253:= fun a b c d e f g h i j k l m n=> q388 f h k n (fun t=>q1252 a b c d e g i j l m t)
    have q1254:= fun a b c d e f g h i j k l m n o=> q1253 a b c d e f i (fun t=>q192 g h t) j k l m n o
    have q1255:= fun a b c d e f g h i j k l m n=> q1254 a b c d e f g h i j (fun t=>q189 h t) k l m n
    have q1256:= fun a b c d e f g h i j k l m=> q1255 a b c d e f g h (fun t=>q188 h t) i j k l m
    have q1257:= fun a b c d e f g h i j k l m n o=> q640 b h i (fun t=>q1256 a c d e f g h t k l m n o) j
    have q1258:= fun a b c d e f g h i j k l m n=> q290 (fun t=>q1257 a b c d e f g t h i j k l m n) k n
    have q1259:= fun a b c d e f g h i j k l m n o p=> q1258 a b d e f (fun t=>q122 c t g h) i j k l m n o p
    have q1260:= fun a b c d e f g h i j k l m n o=> q1259 a b c d e f g h i j k l m n o (fun t=>q1002 g h t)
    have q1261:= fun a b c d e f g h i j k l m n o p q=> q1260 a b c e f g h j (fun t=>q1180 d f g i j t q) k l m n o p
    have q1262:= fun a b c d e f g h i j k l m n o p=> q138 d f g (fun t=>q1261 a b c d e f g t h i j k l m n o p) h i p
    have q1263:= fun a b c d e f g h i j k l m n o=> q450 (fun t=>q1262 a b c d e f g h t i j k l m n o) o
    have q1264:= fun a b c d e f g h i j k l m n=> q444 (fun t=>q1263 a b t c d e f g h i j k l m n) i
    have q1265:= fun a b c d e f g h i j k l m=> q1264 a b c d (fun t=>q79 b d t) e f g h i j k l m
    have q1266:= fun a b c d e f g h i j k l m n o=> q346 e i l m (fun t=>q1265 a b c d f g h j k m t n o) n
    have q1267:= fun a b c d e f g h i j k l m n=> q1266 (fun t=>q2 t a) a b c d e f g h i j k l m n
    have q1268:= fun a b c d e f g h i j k l m n o=> q1267 a (fun t=>q45 a b t g) c d e f h i j k l m n o
    have q1269:= fun a b c d e f g h i j k l m n=> q1268 a b c d e (fun t=>q130 b c t f) f g h i j k l m n
    have q1270:= fun a b c d e f g h i j k l m n=> q448 (fun t=>q1269 a b t c d e f g h i j l m n) k
    have q1271:= fun a b c d e f g h i j k l m=> q1270 a b c d e f g h i j (fun t=>q1176 a b t) k l m
    have q1272:= fun a b c d e f g h i j k l m=> q1271 a b c (fun t=>q110 t d l) d e f g h i j k m
    have q1273:= fun a b c d e f g h i j k l=> q450 (fun t=>q1272 a b c t d e f g h i j k l) l
    have q1274:= fun a b c d e f g h i j k=> q1273 a b c d e f g (fun t=>q287 t i) h i j k
    have q1275:= fun a b c d e f g h i j k=> q1274 a b c d e g (fun t=>q353 f t j) h i j k
    have q1276:= fun a b c d e f g h i j k=> q441 b (fun t=>q1275 a c d e f t g h i j k)
    have q1277:= fun a b c d e f g h i j=> q1276 a (fun t=>q1238 a t b c i j) b c d e f g h i j
    have q1278:= fun a b c d e f g h i j=> q1277 a b c (fun t=>q311 t f h) d e g h i j
    have q1279:= fun a b c d e f g h i=> q1278 a b c d e f (fun t=>q294 f t g) g h i
    have q1280:= fun a b c d e f g h=> q1241 a c (fun t=>q1279 a b c d e t f g h)
    have q1281:= fun a b c d e f g=> q449 c (fun t=>q1280 a b c d e t f g)
    have q1282:= fun a b c=> q25 a (fun t=>q30 t c) b
    have q1283:= fun a b c d e f=> q635 (fun t=>q1282 a b t) c d e f
    have q1284:= fun a b c d e f g h=> q1283 a b d e f (fun t=>q491 c t g h)
    have q1285:= fun a b c d e f g h i j k=> q388 c h i k (fun t=>q1284 a b d e f g j t)
    have q1286:= fun a b c d e f g h i j k l m=> q1285 a (fun t=>q35 b t c h) d e f g i j k l m
    have q1287:= fun a b c d e f g h i j k l=> q1286 (fun t=>q36 t a b g) a b c d e f g h i j k l
    have q1288:= fun a b c d e f g h i j k l=> q1287 a b c e f g h i (fun t=>q225 a d h t) j k l
    have q1289:= fun a b c d e f g h i j k=> q1288 a b c d e f g h (fun t=>q224 a d h t) i j k
    have q1290:= fun a b c d e f g h=> q73 a (fun t=>q121 t e f) b c d g h
    have q1291:= fun a b c d e f g h i j k=> q124 b (fun t=>q1290 a c d e t f g i) f h j k
    have q1292:= fun a b c d e f g h i j k l m=> q1291 a b c d (fun t=>q332 t h j k) e f g i l m
    have q1293:= fun a b c d e f g h i j k l m=> q1292 a b c d e f g h i j k l (fun t=>q126 m t)
    have q1294:= fun a b c d e f g h i j k l m=> q447 c (fun t=>q1293 a b d e f g h t i j k l m)
    have q1295:= fun a b c d e f g h i j k l m=> q0 a (fun t=>q1294 b c d e f g h i j k l m t)
    have q1296:= fun a b c d e f g h i j k l m=> q1295 a b c (fun t=>q66 d t e) e f g h i j k l m
    have q1297:= fun a b c d e f g h i j k l=> q1296 (fun t=>q68 t c d) a b c d e f g h i j k l
    have q1298:= fun a b c d e f g h i j k l m n=> q69 a (fun t=>q1297 b c t d e g h i k l m n) e f j
    have q1299:= fun a b c d e f g h i j k l m=> q448 (fun t=>q1298 a b c t d e f g h i j k l m) j
    have q1300:= fun a b c d e f g h i j k l m n o p q r=> q1299 a b (fun t=>q1289 t e g h i j k l o p r) c d e f g m n p q r
    have q1301:= fun a b c d e f g h i j k l m n o p q r s u=> q1300 a b d e f g (fun t=>q1180 c d e g h t u) i j k l m n o p q r s
    have q1302:= fun a b c d e f g h i j k l m n o p q r s=> q138 c d e (fun t=>q1301 a b c d e t f g h i j k l m n o p q r s) f g s
    have q1303:= fun a b c d e f g h i j k l m n o p q r=> q1302 a b c d e f g h (fun t=>q168 h t k) i j k l m n o p q r
    have q1304:= fun a b c d e f g h i j k l m n o p q=> q290 (fun t=>q1303 a b c d e f g t h i j k l m n o p q) m p
    have q1305:= fun a b c d e f g h i j k l m n o p q r=> q346 e i m o (fun t=>q1304 a b c d f g h i j k l n o t p q r) p
    have q1306:= fun a b c d e f g h i j k l m n o p q=> q1305 a b c d e f g h i j k l m n o p (fun t=>q365 k t) q
    have q1307:= fun a b c d e f g h i j k l m n o p q r=> q1306 a b d (fun t=>q79 c e t) f g h i j k l m n o p q r
    have q1308:= fun a b c d e f g h i j k l m n o p q=> q448 (fun t=>q1307 a b c d t e f g h i j k l m n o p q) n
    have q1309:= fun a b c d e f g h i j k l m n o p=> q450 (fun t=>q1308 a b c d e f g t h i j k l m n o p) p
    have q1310:= fun a b c d e f g h i j k l m n o=> q1309 a b c d e f g h i j k (fun t=>q287 t n) l m n o
    have q1311:= fun a b c d e f g h i j k l m n=> q449 e (fun t=>q1310 a b c d e f g h i j k l m t n)
    have q1312:= fun a b c d e f g h i j k l m n o=> q1281 c d f i (fun t=>q1311 a b c e f g h i j t k l m o) n o
    have q1313:= fun a b c d e f g h i j k l m n o=> q1312 a (fun t=>q9 t b c e) b c d f g h i j k l m n o
    have q1314:= fun a b c d e f g h i j k l m n=> q1313 (fun t=>q2 t a) a b c d e f g h i j k l m n
    have q1315:= fun a b c d e f g h i j k l m n=> q1314 a b (fun t=>q45 a b t g) c d e f h i j k l m n
    have q1316:= fun a b c d e f g h i j k l m=> q1315 a b c d e (fun t=>q130 b c t f) f g h i j k l m
    have q1317:= fun a b c d e f g h i j k l=> q448 (fun t=>q1316 a b t c d e f g h i j k l) i
    have q1318:= fun a b c d e f g h i j k=> q1317 a b c d e f g h (fun t=>q1176 a b t) i j k
    have q1319:= fun a b c d e f g h i j=> q1318 a b c (fun t=>q110 t d i) d e f g h i j
    have q1320:= fun a b c d e f g h i=> q450 (fun t=>q1319 a b c t d e f g h i) i
    have q1321:= fun a b c d e f g h i=> q1320 a b c d f (fun t=>q353 e t h) g h i
    have q1322:= fun a b c d e f g h=> q1321 a b c d e (fun t=>q221 e t) f g h
    have q1323:= fun a b c d e f g h=> q441 b (fun t=>q1322 a c d e t f g h)
    have q1324:= fun a b c d e f g=> q1323 a (fun t=>q1238 a t b c f g) b c d e f g
    have q1325:= fun a b c d e f g h=> q1324 a b c d (fun t=>q294 e t f) g h
    have q1326:= fun a b c d e f g=> q1241 a c (fun t=>q1325 a b c d t e f g)
    have q1327:= fun a b c d e f=> q449 c (fun t=>q1326 a b c d t e f)
    have q1328:= fun a b c d e f g h i j=> q1204 a b c d e g h (fun t=>q341 f i t j)
    have q1329:= fun a b c d e f g h i=> q1328 a b c d (fun t=>q159 t e) e f g h i
    have q1330:= fun a b c d e f g h i j k l m=> q1327 b c f (fun t=>q1329 a d e g t h i j k) l m
    have q1331:= fun a b c d e f g h i j k l=> q1241 b f (fun t=>q1330 a b c d e f g h i t j k l)
    have q1332:= fun a b c d e f g h i j k l=> q1331 a b c d e f g (fun t=>q353 h t k) i j k l
    have q1333:= fun a b c d e f g h i j k l=> q441 c (fun t=>q1332 a b d e f g h t i j k l)
    have q1334:= fun a b c d e f g h i j k=> q1333 a b (fun t=>q1238 b t c f j k) c d e f g h i j k
    have q1335:= fun a b c d e f g h i j=> q1334 a b c d e f g (fun t=>q287 t h) h i j
    have q1336:= fun a b c d e f g h i=> q1335 (fun t=>q2 t a) a b c d e f g h i
    have q1337:= fun a b c d e f g h=> q449 e (fun t=>q1336 a b c d e f t g h)
    have q1338:= fun a b c d e f g=> q1337 a b c (fun t=>q79 a c t) d e f g
    have q1339:= fun a b c d e f g=> q448 (fun t=>q1338 a b t c d f g) e
    have q1340:= fun a b c d e f=> q1339 a b c d (fun t=>q1176 a b t) e f
    have q1341:= fun a b c d e f=> q1340 a b c (fun t=>q110 t d e) e f
    have q1342:= fun a b c d e=> q450 (fun t=>q1341 a b c t d e) e
    have q1343:= fun a b c=> q1004 a b (fun t=>q358 b c t)
    have q1344:= fun a b c d e=> q789 (fun t=>q640 a t b c d) e
    have q1345:= fun a b c d e f g h=> q72 a b d e (fun t=>q94 c d t h) f g
    have q1346:= fun a b c d e f g=> q1345 a (fun t=>q66 t b c) b c d e f g
    have q1347:= fun a b c d e f g=> q447 (fun t=>q1346 a t b c d f g) e
    have q1348:= fun a b c d e f g h=> q1347 a b c d (fun t=>q358 e t h) f g
    have q1349:= fun a b c d e f g h i j k=> q362 d g h k (fun t=>q1348 a b c e f i j t)
    have q1350:= fun a b c d e f g h i j k l m n=> q346 d g j l (fun t=>q1349 a b c e f h i j k t n) m
    have q1351:= fun a b c d e f g h i j k l m=> q448 (fun t=>q1350 a t b c d e f g h i j k l m) j
    have q1352:= fun a b c d e f g h i j k l=> q1351 a b c d e f g h (fun t=>q287 t k) i j k l
    have q1353:= fun a b c d e f g h i j k=> q449 c (fun t=>q1352 a b c d e f g h i j t k)
    have q1354:= fun a b c d e f g h=> q142 a c d e g (fun t=>q146 b f g t) h
    have q1355:= fun a b c d e f g=> q451 (fun t=>q1354 a b c d e f t g) g
    have q1356:= fun a b c d e f g h=> q1355 a b c (fun t=>q359 t f g) d e h
    have q1357:= fun a b c d e f g h i=> q1356 a b c d e f i (fun t=>q330 f g h t)
    have q1358:= fun a b c d e f g h=> q1357 a b (fun t=>q332 t e f g) c d e f g h
    have q1359:= fun a b c d e f g h=> q447 c (fun t=>q1358 a b d e t f g h)
    have q1360:= fun a b c d e f g h i=> q1359 c d (fun t=>q4 a b t) e f g h i
    have q1361:= fun a b c d e f g h i j k=> q5 a (fun t=>q1360 t c e f g h i j k) b d
    have q1362:= fun a b c d e f g h i j=> q1361 a b c (fun t=>q28 c t e) d e f g h i j
    have q1363:= fun a b c d e f g h i j=> q1362 a b c (fun t=>q56 c d t e) e f g h i j
    have q1364:= fun a b c d e f g h i j=> q443 (fun t=>q1363 a b t c d e f h i j) g
    have q1365:= fun a b c d e f g h i j k l m n o p q r=> q1364 a c d e i j (fun t=>q1353 b f g h i k t l m n q) o p r
    have q1366:= fun a b c d e f g h i j k l m n o p q r=> q362 h l m r (fun t=>q1365 a b c d e f g h i j k l n o p q r t)
    have q1367:= fun a b c d e f g h i j k l m n o p q r=> q1366 a b c d e f g (fun t=>q106 h t j) i j k l m n o p q r
    have q1368:= fun a b c d e f g h i j k l m n o p q=> q346 g k m o (fun t=>q1367 a b c d e f g h i j k l m n o t p q) p
    have q1369:= fun a b c d e f g h i j k l m n o p q r s u v=> q1311 a b c f i (fun t=>q1368 a b d e g h i t j k l m p q r s u) j l m n o q r v
    have q1370:= fun a b c d e f g h i j k l m n o p q r s u v=> q1369 a b c d e f g i j (fun t=>q130 e h t k) k l m n o p q r s u v
    have q1371:= fun a b c d e f g h i j k l m n o p q r s u=> q1370 a b c d e f g h i j k l m n o p q r s (fun t=>q1342 c e j t u) u
    have q1372:= fun a b c d e f g h i j k l m n o p q r s=> q1371 a b c d e f g h i j k l m n o (fun t=>q287 t r) p q r s
    have q1373:= fun a b c d e f g h i j k l m n o p q r s=> q1372 a b c d e f g h i j k l m n (fun t=>q309 t p r) o q r s
    have q1374:= fun a b c d e f g h i j k l m n o p q r=> q1373 a b c (fun t=>q15 c t f) d e f g h i j k l m n o p q r
    have q1375:= fun a b c d e f g h i j k l m n o p q=> q1374 a b c d (fun t=>q45 c d t i) e f g h i j k l m n o p q
    have q1376:= fun a b c d e f g h i j k l m n o p=> q450 (fun t=>q1375 a b c d e f g h t i j k l m n o p) p
    have q1377:= fun a b c d e f g h i j k l m n o=> q1376 a b c d e f (fun t=>q79 c f t) g h i j k l m n o
    have q1378:= fun a b c d e f g h i j k l m n=> q1377 a (fun t=>q9 t b c e) b c d e f g h i j k l m n
    have q1379:= fun a b c d e f g h i j k l m=> q448 (fun t=>q1378 a b c d t e f g h i j k l m) i
    have q1380:= fun a b c d e f g h i j k l=> q1379 a b c d e f g h (fun t=>q1176 b c t) i j k l
    have q1381:= fun a b c d e f g h i j k=> q1380 (fun t=>q2 t a) a b c d e f g h i j k
    have q1382:= fun a b c d e f g h i j=> q1239 a d (fun t=>q1381 a b c d e f g t h i j) h
    have q1383:= fun a b c d e f g h i=> q1382 a b c d e f g (fun t=>q606 d t) h i
    have q1384:= fun a b c d e f g h=> q449 d (fun t=>q1383 a b c d e f g t h)
    have q1385:= fun a b c d e=> q472 a b c (fun t=>q28 c t d) e
    have q1386:= fun a b c d e=> q443 (fun t=>q1385 a b t c d) e
    have q1387:= fun a b c d e f=> q1386 a b c d (fun t=>q357 t e f)
    have q1388:= fun a b c d e f g h i=> q545 e f g h (fun t=>q1387 a b c d t i)
    have q1389:= fun a b c d e f g h i j=> q1388 a b c d (fun t=>q106 e t f) g h i j
    have q1390:= fun a b c d e f g h i j k l=> q69 a d f (fun t=>q1389 a b c e t g h j k l) i
    have q1391:= fun a b c d e f g h i j k l=> q451 h (fun t=>q1390 a b c d e f g i j k l t)
    have q1392:= fun a b c d e f g h i j k l m=> q1391 a b c d e g i (fun t=>q93 e f h t) j k l m
    have q1393:= fun a b c d e f g h i j k l m n o=> q72 b e g h (fun t=>q1392 a c d e f g h t j k l n o) i m
    have q1394:= fun a b c d e f g h i j k l m n=> q1393 a b c d (fun t=>q66 t e f) e f g h i j k l m n
    have q1395:= fun a b c d e f g h i j k l m n o p=> q736 (fun t=>q1394 a b c d t e f g h j k m o p) i l n
    have q1396:= fun a b c d e f g h i j k l m n o p q=> q1395 a b c d e f g h i k l m n (fun t=>q341 j o t p) p q
    have q1397:= fun a b c d e f g h i j k l m n o p=> q1396 a b c d e f g h (fun t=>q159 t i) i j k l m n o p
    have q1398:= fun a b c d e f g h i j k l m n o=> q448 (fun t=>q1397 a b c d t e f g h i j k l m n o) l
    have q1399:= fun a b c d e f g h i j k l m n=> q1398 a b c d e f g h i j (fun t=>q287 t m) k l m n
    have q1400:= fun a b c d=> q451 a (fun t=>q330 b c d t)
    have q1401:= fun a b c d=> q447 a (fun t=>q1400 b t c d)
    have q1402:= fun a b c d e f=> q1401 b (fun t=>q146 a c t d) e f
    have q1403:= fun a b c d e f g=> q1402 c (fun t=>q4 a b t) d e f g
    have q1404:= fun a b c d e f g h i j k=> q65 b d e f g h (fun t=>q1403 a c h i t j k)
    have q1405:= fun a b c d e f g h i j k=> q5 a (fun t=>q1404 t b c d e f g h i j k) b d
    have q1406:= fun a b c d e f g h i j k=> q1405 a b c d f (fun t=>q55 e t h) g h i j k
    have q1407:= fun a b c d e f g h i j=> q1406 a b c (fun t=>q28 c t g) d e f g h i j
    have q1408:= fun a b c d e f g h i j=> q1407 a b c d f (fun t=>q56 c e t g) g h i j
    have q1409:= fun a b c d e f g h i j=> q443 (fun t=>q1408 a b t c d e f g i j) h
    have q1410:= fun a b c d e f g h i j k l m n o p q r s=> q1409 a c d e f g l (fun t=>q1353 b h i j k m t n o p s) q r
    have q1411:= fun a b c d e f g h i j k l m n o p q r s=> q1410 a b c d e f g h i (fun t=>q106 j t l) k l m n o p q r s
    have q1412:= fun a b c d e f g h i j k l m n o p q r s u v w x y=> q1265 a c g i (fun t=>q1411 a b d e f g h j k t l m o p s u v w x) l n q r u v w y
    have q1413:= fun a b c d e f g h i j k l m n o p q r s u v w x=> q444 (fun t=>q1412 a b c d t e f g h i j k l m n o p q r s u v w x) p
    have q1414:= fun a b c d e f g h i j k l m n o p q r s u v w=> q1413 a b c d e f g h i j k l m n o (fun t=>q1384 c e g j n o t w) p q r s u v w
    have q1415:= fun a b c d e f g h i j k l m n o p q r s u v w=> q346 j n q s (fun t=>q1414 a b c d e f g h i j k l m n o p r s t u v w) u
    have q1416:= fun a b c d e f g h i j k l m n o p q r s u v w=> q1415 a b c d e f g h i j k l m (fun t=>q1399 a b d g i k l t n o q r u v) n o p q s u v w
    have q1417:= fun a b c d e f g h i j k l m n o p q r s u v=> q1416 a b c (fun t=>q15 c t f) d e f g h i j k l m n o p q r s u v
    have q1418:= fun a b c d e f g h i j k l m n o p q r s u=> q1417 a (fun t=>q9 t b c f) b c d e f g h i j k l m n o p q r s u
    have q1419:= fun a b c d e f g h i j k l m n o p q r s=> q1418 (fun t=>q2 t a) a b c d e f g h i j k l m n o p q r s
    have q1420:= fun a b c d e f g h i j k l m n o p q r=> q1419 a b c d e (fun t=>q79 a e t) f g h i j k l m n o p q r
    have q1421:= fun a b c d e f g h i j k l m n o p q=> q1420 a b (fun t=>q45 a b t g) c d e f g h i j k l m n o p q
    have q1422:= fun a b c d e f g h i j k l m n o p=> q1421 a b c d e (fun t=>q130 b d t f) f g h i j k l m n o p
    have q1423:= fun a b c d e f g h i j k l m n o=> q450 (fun t=>q1422 a b c d e t f g h i j k l m n o) o
    have q1424:= fun a b c d e f g h i j k l m n=> q448 (fun t=>q1423 a b c t d e f g h i j k l m n) i
    have q1425:= fun a b c d e f g h i j k l m=> q1424 a b c d e f g h (fun t=>q1176 a b t) i j k l m
    have q1426:= fun a b c d e f g h i j k l=> q1425 a b c d e f g h i j k (fun t=>q1342 a b d t l) l
    have q1427:= fun a b c d e f g h i j k=> q1426 a b c d e f g (fun t=>q287 t j) h i j k
    have q1428:= fun a b c d e f g h i j=> q1427 a b c d e f (fun t=>q309 t g i) g h i j
    have q1429:= fun a b c d e f g h i=> q1428 a b c d (fun t=>q311 t f h) e f g h i
    have q1430:= fun a b c d e f g h=> q1239 a d (fun t=>q1429 a b c d e t f g h) f
    have q1431:= fun a b c d e f g=> q1430 a b c d e (fun t=>q606 d t) f g
    have q1432:= fun a b c d e f=> q449 d (fun t=>q1431 a b c d e t f)
    have q1433:= fun a b c d e f=> q1432 a b c d (fun t=>q221 e t) f
    have q1434:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E=> q395 b c d e f (fun t=>q401 a t) g h i j k l m n o p q r s u v w x y z A B C D E
    have q1435:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E=> q1434 a c d e f g h i j k l m n o p q r s u v w x y z A B C D (fun t=>q424 b t) E
    have q1436:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E=> q1435 a c d e f g h i j k l m n o p q r s u v w x y z A (fun t=>q420 b t) B C D E
    have q1437:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G=> q1436 (fun t=>q210 t c d e) a b f g h i j k l m n o p q r s u v w x y z A B C D E F G
    have q1438:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G=> q1437 a (fun t=>q386 t e) b c d f g h i j k l m n o p q r s u v w x y z A B C D E F G
    have q1439:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G=> q1438 (fun t=>q1002 t a e) b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G
    have q1440:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K=> q165 (fun t=>q1439 a t e g i j k l m n o p q r s u v w x y z A B C D E F G H I J K) b c d f h
    have q1441:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K L=> q290 d j (fun t=>q1440 a b c e f g h i t k l m n o p q r s u v w x y z A B C D E F G H I J K L)
    have q1442:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K=> q1441 a b c d e f g h i j (fun t=>q396 d t) k l m n o p q r s u v w x y z A B C D E F G H I J K
    have q1443:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K=> q1442 a b c d e f h i j k l m n o (fun t=>q402 g t) p q r s u v w x y z A B C D E F G H I J K
    have q1444:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K=> q1443 a b c d e f g h j k l m n o p q (fun t=>q404 i t) r s u v w x y z A B C D E F G H I J K
    have q1445:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K=> q1444 a b c d e f g h i j k l n o p q r s u v w x y z A B C D E F G H I J (fun t=>q423 m t) K
    have q1446:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K=> q1445 a (fun t=>q154 t d) b c e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K
    have q1447:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K L M=> q1446 b c (fun t=>q640 a t d e k) e f g h i j l m n o p q r s u v w x y z A B C D E F G H I J K L M
    have q1448:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K L M N=> q1447 a b c d e f g (fun t=>q257 t l m) h i j k n o p q r s u v w x y z A B C D E F G H I J K L M N
    have q1449:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K L M=> q1448 a b c d e f g h (fun t=>q256 t k l) i j k l m n o p q r s u v w x y z A B C D E F G H I J K L M
    have q1450:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K L=> q1449 a b c d e f g h i j k l m n (fun t=>q258 k l t) o p q r s u v w x y z A B C D E F G H I J K L
    have q1451:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K=> q1450 a b c d (fun t=>q188 t j) e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K
    have q1452:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K=> q1451 a b c d e g h i j k l m n o p q (fun t=>q400 f t) r s u v w x y z A B C D E F G H I J K
    have q1453:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K=> q1452 a b c d e g h i j k l m n o p q (fun t=>q399 f t) r s u v w x y z A B C D E F G H I J K
    have q1454:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K L M N O=> q273 b f k n (fun t=>q1453 a c d e g h i j l m o t p q r u v w x y z A B C D E F G H I J K L M N O) p s
    have q1455:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K L M N O=> q1454 a c d e f g h i (fun t=>q1101 b t k n) j k l m n o p q r s u v w x y z A B C D E F G H I J K L M N O
    have q1456:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K L M N=> q1455 a b c d e f g h i j k l m n o p q r s u v w x (fun t=>q406 n t) y z A B C D E F G H I J K L M N
    have q1457:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K L M=> q1456 a b c d e f g h (fun t=>q535 t l) i j k l m n o p q r s u v w x y z A B C D E F G H I J K L M
    have q1458:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K L=> q1457 a b c d e f g h i j k l m n o p q r s u v (fun t=>q405 l t) w x y z A B C D E F G H I J K L
    have q1459:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K L=> q1458 a b c d e f g h i j k l (fun t=>q238 i t m o) m n p q r s u v w x y z A B C D E F G H I J K L
    have q1460:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K=> q1459 a b c d e f g h i j k (fun t=>q245 i t l n) l m n o p q r s u v w x y z A B C D E F G H I J K
    have q1461:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K L=> q276 d i l n (fun t=>q1460 a b c e f g h i j k l m t o p q r s u v w x y z A B C D E F G H I J K L) o
    have q1462:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J K=> q484 d i (fun t=>q1461 a b c d e f g h i j k l t m n o p q r s u v w x y z A B C D E F G H I J K) m n
    have q1463:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J=> q1462 a b c d e f g h i j k l m n o p q r s u v (fun t=>q408 m t) w x y z A B C D E F G H I J
    have q1464:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J=> q1463 a b c d e f g h i j k l (fun t=>q522 h t m o) m n p q r s u v w x y z A B C D E F G H I J
    have q1465:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J=> q1464 a b c d e f g h i j k l m n p q r s u v w x y z A (fun t=>q413 o t) B C D E F G H I J
    have q1466:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J=> q1465 b c d e f g h i j k l m n o p q r s (fun t=>q397 a t) u v w x y z A B C D E F G H I J
    have q1467:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J=> q1466 (fun t=>q9 t a b e) a b c d f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J
    have q1468:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J=> q1467 a b c d e g h i j k l m n o p q r s u v w x y z A B C D (fun t=>q416 f t) E F G H I J
    have q1469:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I J=> q1468 a b c d e g h i j k l m n o p q r s u v w x y z A B C (fun t=>q414 f t) D E F G H I J
    have q1470:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I=> q1469 a b c d e (fun t=>q79 a e t) f g h i j k l m n o p q r s u v w x y z A B C D E F G H I
    have q1471:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I=> q1470 a b c d e f g h i j k l m n o p q r s v w x y z A B C D E F G H (fun t=>q422 u t) I
    have q1472:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H I=> q1471 a b d e f g h i j k l m n o p q r s u v w x y (fun t=>q407 c t) z A B C D E F G H I
    have q1473:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H=> q1472 a b (fun t=>q45 a b t g) c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H
    have q1474:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G H=> q1473 a b c d e f h i j k l m n o p q r s u v w x y z A B C D E F G (fun t=>q421 g t) H
    have q1475:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F G=> q1474 a b c d e f (fun t=>q130 b e t g) g h i j k l m n o p q r s u v w x y z A B C D E F G
    have q1476:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E F=> q450 (fun t=>q1475 a b c d e f t g h i j k l m n o p q r s u v w x y z A B C D E F) s
    have q1477:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D E=> q448 (fun t=>q1476 a b c d t e f g h i j k l m n o p q r s u v w x y z A B C D E) o
    have q1478:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D=> q1477 a b c d e f g h i j k l m n (fun t=>q1176 a b t) o p q r s u v w x y z A B C D
    have q1479:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C D=> q1478 a b c d e f g h i j k l m n o p r s u v w x y z A (fun t=>q417 q t) B C D
    have q1480:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C=> q1479 a b c d e f g h i j k l m n o p (fun t=>q1342 a b e t q) q r s u v w x y z A B C
    have q1481:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C=> q1480 a b c d e f g h i j k l m (fun t=>q287 t p) n o q r s u v w x y z A B C
    have q1482:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C=> q1481 a b c d e f g h i j k l m o p q r s u v w x (fun t=>q411 n t) y z A B C
    have q1483:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B C=> q1482 a b c d e f g h i j k l m (fun t=>q309 t n q) o p q r s u v w x y z A B C
    have q1484:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A B=> q1483 a b c d e f g h i j k l m n o p q r s (fun t=>q398 g t) u v w x y z A B
    have q1485:= fun a b c d e f g h i j k l m n o p q r s u v w x y z A=> q1484 a b c d e f (fun t=>q311 t m p) g h i j k l m n o p q r s u v w x y z A
    have q1486:= fun a b c d e f g h i j k l m n o p q r s u v w x y z=> q1239 a e (fun t=>q1485 a b c d e f g h i j k l t m n o p q r s u v w x y z) n
    have q1487:= fun a b c d e f g h i j k l m n o p q r s u v w x y=> q1486 a b c d e f g h i j k l m (fun t=>q606 e t) n o p q r s u v w x y
    have q1488:= fun a b c d e f g h i j k l m n o p q r s u v w x=> q1487 a b c d e f g h i j (fun t=>q221 i t) k l m n o p q r s u v w x
    have q1489:= fun a b c d e f g h i j k l m n o p q r s u v w=> q1488 a b c d e f g h i j k l m n o p q (fun t=>q410 d t) r s u v w
    have q1490:= fun a b c d e f g h i j k l m n o p q r s u v=> q1489 a b c d e f g (fun t=>q205 t j l) h i j k l m n o p q r s u v
    have q1491:= fun a b c d e f g h i j k l m n o p q r s u=> q446 d (fun t=>q1490 a b c d e f g h i t j k l m n o p q r s u)
    have q1492:= fun a b c d e f g h i j k l m n o p q r s=> q1491 a b c (fun t=>q1433 a b t d g k) d e f g h i j k l m n o p q r s
    have q1493:= fun a b c d e f g h i j k l m n o p q r=> q449 d (fun t=>q1492 a b c d e f g h i t j k l m n o p q r)
    have q1494:= fun a b c d e f g h i j k l m n o p q=> q1493 a b c d e f g h i j k l m n o p q (fun t=>q425 k t)
    have q1495:= fun a b c d e f g h i j k l m n o p=> q1494 a b c d e f g h i j k l (fun t=>q409 c t) m n o p
    have q1496:= fun a b c d e f g h i j k l m n o=> q1495 a b c d e f g h i j k (fun t=>q403 h t) l m n o
    have q1497:= fun a b c d e f g h i j k l m n o=> q1496 a b c d f g h i j k l m n (fun t=>q418 e t) o
    have q1498:= fun a b c d e f g h i j k l m n o p=> q1497 a b c d e f g h (fun t=>q358 t i k) j l m n o p
    have q1499:= fun a b c d e f g h i j k l m n o=> q1498 a b c d (fun t=>q359 t h j) e f g h i j k l m n o
    have q1500:= fun a b c d e f g h i j k l m n o=> q1499 a b c d (fun t=>q280 t g i j) e f g h j k l m n o
    have q1501:= fun a b c d e f g h i j k l m n o p q r=> q362 e h j m (fun t=>q1500 a b c d f g i k l t n o p q r)
    have q1502:= fun a b c d e f g h i j k l m n o p q=> q1501 a b c d e f g h i j k l m n o p q (fun t=>q419 e t)
    have q1503:= fun a b c d e f g h i j k l m n o p=> q1502 a b c d e f g h i j k l (fun t=>q1342 a b d t m) m n o p
    have q1504:= fun a b c d e f g h i j k l m n o=> q1503 a b c d e f g (fun t=>q221 g t) h i j k l m n o
    have q1505:= fun a b c d e f g h i j k l m n o=> q1504 a b c d e f g h i (fun t=>q326 h t j k) j l m n o
    have q1506:= fun a b c d e f g h i j k l m n=> q1505 a b c d e (fun t=>q331 t g i j) f g h i j k l m n
    have q1507:= fun a b c d e f g h i j k l m n=> q1506 a b c e f g h i j k l m n (fun t=>q415 d t)
    have q1508:= fun a b c d e f g h i j k l m=> q1507 a b c (fun t=>q332 t g i j) d e f g h i j k l m
    have q1509:= fun a b c d e f g h i j k l=> q1508 a b c d e f g h i j k (fun t=>q330 g i j t) l
    have q1510:= fun a b c d e f g h i j k l m=> q346 d f i j (fun t=>q1509 a b c d e g h i t k l m) k
    have q1511:= fun a b c d e f g h i j k l m=> q1510 a b c d e (fun t=>q205 t g k) f h i j k l m
    have q1512:= fun a b c d e f g h i j k l=> q1511 a b c d e f g h i (fun t=>q606 d t) j k l
    have q1513:= fun a b c d e f g h i j k l=> q446 d (fun t=>q1512 a b c e f g t h i j k l)
    have q1514:= fun a b c d e f g h i j k=> q1513 a b c (fun t=>q1433 a b t d f j) d e f g h i j k
    have q1515:= fun a b c d e f g h i j=> q1514 a b c d e f g (fun t=>q287 t h) h i j
    have q1516:= fun a b c d e f g h i=> q449 d (fun t=>q1515 a b c d e f g t h i)
    have q1517:= fun a b c d e f g h=> q735 a b c d e g (fun t=>q144 d f g t) h
    have q1518:= fun a b c d e f g h i j k l m n=> q1516 a c d f (fun t=>q1517 b d e t g h i m) j k l n
    have q1519:= fun a b c d e f g h i j k l m=> q1518 a b c (fun t=>q61 b c t h) d e f g h i j k l m
    have q1520:= fun a b c d e f g h i j k l=> q451 (fun t=>q1519 a b c d e f g t h i j k l) k
    have q1521:= fun a b c d e f g h i j k l m=> q1520 a b c d e f g h i l (fun t=>q330 i j k t) m
    have q1522:= fun a b c d e f g h i j k l=> q1521 a b c (fun t=>q332 t h i j) d e f g h i j k l
    have q1523:= fun a b c d e f g h i j k l=> q447 d (fun t=>q1522 a b c e f g h t i j k l)
    have q1524:= fun a b c d e f g h i j k=> q1523 a b c d e f g h i j k (fun t=>q412 d t)
    have q1525:= fun a b c d e f g h i j k=> q1524 a b c d f (fun t=>q130 c e t g) g h i j k
    have q1526:= fun a b c d e f g h i j=> q450 (fun t=>q1525 a b c d e f t g h i j) j
    have q1527:= fun a b c d e f g h i j=> q448 (fun t=>q1526 a b c d t e f h i j) g
    have q1528:= fun a b c d e f g h i=> q1527 a b c d e f (fun t=>q1176 a c t) g h i
    have q1529:= fun a b c d e f g h i j k=> q346 e f h i (fun t=>q1528 a b c d e g t j k) j
    have q1530:= fun a b c d e f g h i j k=> q1529 a b c d e (fun t=>q205 t g j) f h i j k
    have q1531:= fun a b c d e f g h i j=> q1530 a b c d e f g h (fun t=>q606 e t) i j
    have q1532:= fun a b c d e f g h i j=> q446 d (fun t=>q1531 a b c e f g t h i j)
    have q1533:= fun a b c d e f g h i=> q1532 a b c (fun t=>q1433 a c t e f i) d e f g h i
    have q1534:= fun a b c d e f g h=> q1533 a b c d e f (fun t=>q287 t g) g h
    have q1535:= fun a b c d e f g=> q449 e (fun t=>q1534 a b c d e f t g)
    have q1536:= fun a b c d e f g h i j k l=> q1535 b c d (fun t=>q1346 a t e f h j k) g i l
    have q1537:= fun a b c d e f g h i j k=> q1536 (fun t=>q9 t a c d) a b c d e f g h i j k
    have q1538:= fun a b c d e f g h i j=> q1537 a b c d (fun t=>q79 a d t) e f g h i j
    have q1539:= fun a b c d e f g h i j=> q1538 a b c d e (fun t=>q130 c d t f) g h i j
    have q1540:= fun a b c d e f g h i=> q450 (fun t=>q1539 a b c d e t f g h i) i
    have q1541:= fun a b c d e f g h=> q448 (fun t=>q1540 a b c t d e f g h) f
    have q1542:= fun a b c d e f g=> q1541 a b c d e (fun t=>q1176 a c t) f g
    have q1543:= fun a b c d e f g h i j=> q346 d e g h (fun t=>q1542 a b c d f t j) i
    have q1544:= fun a b c d e f g h i j=> q1543 a b c d (fun t=>q205 t f i) e g h i j
    have q1545:= fun a b c d e f g h i=> q1544 a b c d e f g (fun t=>q606 d t) h i
    have q1546:= fun a b c d e f g h i=> q446 d (fun t=>q1545 a b c e f t g h i)
    have q1547:= fun a b c d e f g h=> q1546 a b c (fun t=>q1433 a c t d e h) d e f g h
    have q1548:= fun a b c d e f g=> q1547 a b c d e (fun t=>q287 t f) f g
    have q1549:= fun a b c d e f=> q449 d (fun t=>q1548 a b c d e t f)
    have q1550:= fun a b c d e f g=> q1347 a c (fun t=>q79 b c t) d e f g
    have q1551:= fun a b c d e f=> q448 (fun t=>q1550 a b t c d e f) e
    have q1552:= fun a b c d e f g=> q519 a b c d (fun t=>q106 t e f) g
    have q1553:= fun a b c d e f g h=> q1004 (fun t=>q1552 a t b c d e g) f h
    have q1554:= fun a b c d e f g h i j=> q545 (fun t=>q1553 a b c t d e g j) f h i j
    have q1555:= fun a b c d e f g h i j=> q1554 a b c d e f g i j (fun t=>q358 e h t)
    have q1556:= fun a b c d e f g h i j k l m n=> q1551 b c f (fun t=>q1555 a d e g h i j t m n) k l
    have q1557:= fun a b c d e f g h i j k l m n=> q443 d (fun t=>q1556 a b c e f g h t i j k l m n)
    have q1558:= fun a b c d e f g h i j k l m n o p q=> q1557 a b c (fun t=>q1549 c t d g j q) e f h i k l m n o p
    have q1559:= fun a b c d e f g h i j k l m n o p q r s=> q346 g j n p (fun t=>q1558 a b c d e f g h i k l m o t q r s) q
    have q1560:= fun a b c d e f g h i j k l m n o p q r s=> q1559 a b c d e f g h i (fun t=>q205 t l q) j k m n o p q r s
    have q1561:= fun a b c d e f g h i j k l m n o p q r s=> q446 e (fun t=>q1560 a b c d f g h i j k l t m n o p q r s)
    have q1562:= fun a b c d e f g h i j k l m n o p q r=> q1561 a b c d (fun t=>q1433 c d t g j r) e f g h i j k l m n o p q r
    have q1563:= fun a b c d e f g h i j k l m n o p q=> q1562 a b c d e f g h i j (fun t=>q221 j t) k l m n o p q
    have q1564:= fun a b c d e f g h i j k l m n o p=> q1563 a (fun t=>q9 t b c d) b c d e f g h i j k l m n o p
    have q1565:= fun a b c d e f g h i j k l m n o=> q1564 (fun t=>q2 t a) a b c d e f g h i j k l m n o
    have q1566:= fun a b c d e f g h i j k l m n=> q1565 a b c (fun t=>q79 a c t) d e f g h i j k l m n
    have q1567:= fun a b c d e f g h i j k l m=> q1566 a b c d (fun t=>q130 b c t e) e f g h i j k l m
    have q1568:= fun a b c d e f g h i j k l=> q450 (fun t=>q1567 a b c d t e f g h i j k l) l
    have q1569:= fun a b c d e f g h i j k=> q448 (fun t=>q1568 a b t c d e f g h i j k) g
    have q1570:= fun a b c d e f g h i j=> q1569 a b c d e f (fun t=>q1176 a b t) g h i j
    have q1571:= fun a b c d e f g h i=> q1570 a b c d e f g h (fun t=>q1342 a b c t i) i
    have q1572:= fun a b c d e f g h=> q1571 a b c d e (fun t=>q287 t g) f g h
    have q1573:= fun a b c d e f g h=> q1572 a b c d (fun t=>q309 t e g) f g h
    have q1574:= fun a b c d e f g=> q1239 a c (fun t=>q1573 a b c d t e f g) e
    have q1575:= fun a b c d e f=> q1574 a b c d (fun t=>q606 c t) e f
    have q1576:= fun a b c d e=> q449 c (fun t=>q1575 a b c d t e)
    have q1577:= fun a b c d e f g h=> q137 a b c e f (fun t=>q144 d f g t) h
    have q1578:= fun a b c d e f g h i j k=> q362 (fun t=>q1577 a b c t d e f k) g h i j
    have q1579:= fun a b c d e f g h i j k=> q451 (fun t=>q1578 a b c d e t f g h i j) k
    have q1580:= fun a b c d e f g h i j k l=> q1579 a b c d e g i j (fun t=>q358 f h t) k l
    have q1581:= fun a b c d e f g h i j k l m=> q1580 a b c d e f g h i l m (fun t=>q330 h j k t)
    have q1582:= fun a b c d e f g h i j k l m n o=> q1551 a b f (fun t=>q1581 c d e f g h i t j l m n o) k l
    have q1583:= fun a b c d e f g h i j k l m n o=> q1582 a b c (fun t=>q79 b d t) e f g h i j k l m n o
    have q1584:= fun a b c d e f g h i j k l m n=> q448 (fun t=>q1583 a b c t d e f g h i j k l m n) j
    have q1585:= fun a b c d e f g h i j k l m=> q1584 a b c d e f g h (fun t=>q287 t k) i j k l m
    have q1586:= fun a b c d e f g h i j k l m=> q1585 a b d (fun t=>q109 c t f) e f g h i j k l m
    have q1587:= fun a b c d e f g h i j k l=> q450 (fun t=>q1586 a b c d e t f g h i j k l) l
    have q1588:= fun a b c d e f g h i j k=> q1587 a b c d e f (fun t=>q219 f t) g h i j k
    have q1589:= fun a b c d e=> q284 (fun t=>q157 t a b) b c d e
    have q1590:= fun a b c d=> q1589 a b c d (fun t=>q358 a b t)
    have q1591:= fun a b c d e f=> q447 (fun t=>q519 a t b c d e) f
    have q1592:= fun a b c d e f g h=> q1591 a b c d f (fun t=>q1590 e t g h)
    have q1593:= fun a b c d e f g h i j k l m n o p=> q1592 a f g h j k l (fun t=>q1588 b c d e i j m t n o p)
    have q1594:= fun a b c d e f g h i j k l m n o=> q1593 a b c d e f (fun t=>q79 c f t) g h i j k l m n o
    have q1595:= fun a b c d e f g h i j k l m n=> q448 (fun t=>q1594 a b c d e t f g h i j k l m n) k
    have q1596:= fun a b c d e f g h i j k l m=> q1595 a b c d e f g h i (fun t=>q287 t k) j k l m
    have q1597:= fun a b c d e f g h i j k l m=> q449 f (fun t=>q1596 a b c d e g h i j k t l m)
    have q1598:= fun a b c d e f g h i j k l m=> q1597 a b c d e f (fun t=>q109 d t h) g i j k l m
    have q1599:= fun a b c d e f g h i j k l=> q450 (fun t=>q1598 a b c d e f g t h i j k l) l
    have q1600:= fun a b c d e f g=> q443 (fun t=>q643 a b t c d e f) g
    have q1601:= fun a b c d e f g h i j k l m n=> q1600 a d e f h j (fun t=>q1599 a b c d f g i t k l m n)
    have q1602:= fun a b c d e f g h i j k l m n=> q1601 a b c d e f g (fun t=>q109 d t i) h j k l m n
    have q1603:= fun a b c d e f g h i j k l m=> q441 (fun t=>q1602 a b c t d e f g h i j k l m) i
    have q1604:= fun a b c d e f g h i j k l=> q1603 a b c d e f g h (fun t=>q1576 c d f t l) i j k l
    have q1605:= fun a b c d e f g h i j k l m=> q1604 a b c d e f g h (fun t=>q309 t j k) i l m
    have q1606:= fun a b c d e f g h i j k l m=> q1239 c f (fun t=>q1605 a b c d e f g h i t k l m) j
    have q1607:= fun a b c d e f g h i j k l m=> q1606 a (fun t=>q9 t b c e) b c d f g h i j k l m
    have q1608:= fun a b c d e f g h i j k l=> q1607 (fun t=>q2 t a) a b c d e f g h i j k l
    have q1609:= fun a b c d e f g h i j k=> q449 e (fun t=>q1608 a b c d e f g h i t j k)
    have q1610:= fun a b c d e f g h i j=> q1609 a b (fun t=>q45 a b t f) c d e f g h i j
    have q1611:= fun a b c d e f g h i=> q1610 a b c d (fun t=>q130 b c t e) e f g h i
    have q1612:= fun a b c d e f g h=> q450 (fun t=>q1611 a b c d t e f g h) h
    have q1613:= fun a b c d e f g=> q448 (fun t=>q1612 a b t c d e f g) d
    have q1614:= fun a b c d e f=> q1613 a b c (fun t=>q1176 a b t) d e f
    have q1615:= fun a b c d e=> q1614 a b c d (fun t=>q1342 a b c t e) e
    have q1616:= fun a b c d=> q1615 a b c (fun t=>q606 c t) d
    have q1617:= fun a b c=> q611 (fun t=>q310 t b c) a c
    have q1618:= fun a b c d e=> q1616 a b c (fun t=>q1617 d e t)
    have q1619:= fun a b c d=> q449 c (fun t=>q1618 a b c d t)
    have q1620:= fun a b c d=> q1619 a b c (fun t=>q322 t d)
    have q1621:= fun a b c=> q449 c (fun t=>q1620 a b c t)
    have q1622:= fun a b c d e f=> q70 (fun t=>q4 t a c) b c d e f
    have q1623:= fun a b c d e f g=> q72 a (fun t=>q66 t b c) c d e f g
    have q1624:= fun a b c=> q443 a (fun t=>q357 t b c)
    have q1625:= fun a b c=> q451 b (fun t=>q1624 a c t)
    have q1626:= fun a b c d e=> q1625 (fun t=>q56 t a b c) d e
    have q1627:= fun a b c d=> q1626 a b c (fun t=>q57 a b c t) d
    have q1628:= fun a b c d e f g h=> q373 a c f h (fun t=>q493 b d e g t)
    have q1629:= fun a b c d e f g h=> q1628 b c (fun t=>q231 a t d h) d e f g h
    have q1630:= fun a b c d e f g h i=> q1629 a b (fun t=>q323 t g h) c d e f i
    have q1631:= fun a b c d e f g h=> q1630 a b c d e (fun t=>q320 t f g) f g h
    have q1632:= fun a b c d e f g h=> q1631 a (fun t=>q133 a b t h) c d e f g h
    have q1633:= fun a b c d e f g h i j k l=> q376 c d h k (fun t=>q1632 a b e f g i j t) l
    have q1634:= fun a b c d e f g h i j k l m n=> q275 b e f g (fun t=>q1633 a c d g t h i j k l m n) h
    have q1635:= fun a b c d e f g h i j k l m n=> q474 g k (fun t=>q1634 a b c d e f h i j k t l m n)
    have q1636:= fun a b c d e f g h i j k l m=> q1635 a b c d (fun t=>q205 t h k) e f g h i j k l m
    have q1637:= fun a b c d e f g h i j k l=> q1636 a b c d e f g h i (fun t=>q310 t j l) j k l
    have q1638:= fun a b c d e f g h i j k=> q448 (fun t=>q1637 a b t c d e f g h i j k) h
    have q1639:= fun a b c d e f g h i j=> q446 b (fun t=>q1638 a b c d e f t g h i j)
    have q1640:= fun a b c d e f g h i=> q1639 a b c d e f g h (fun t=>q364 e t i) i
    have q1641:= fun a b c d e f g h=> q450 c (fun t=>q1640 a b c d e f g h t)
    have q1642:= fun a b c d e=> q531 a (fun t=>q259 b t c d) d e
    have q1643:= fun a b c d e f g h=> q277 a c e (fun t=>q1642 b d t g h) f g
    have q1644:= fun a b c d e f g=> q275 a (fun t=>q1643 a t b c d e f g) b d e f
    have q1645:= fun a b c d e f=> q446 a (fun t=>q1644 a b c d e t f)
    have q1646:= fun a b c d e=> q512 a (fun t=>q77 a b t d) c d e
    have q1647:= fun a b c d e=> q1646 a b (fun t=>q88 b t c d) c e
    have q1648:= fun a b c d e=> q451 (fun t=>q1647 a b c t d) e
    have q1649:= fun a b c d e=> q1621 a b (fun t=>q1648 a c t d e)
    have q1650:= fun a b c d e=> q448 (fun t=>q1649 a b t d e) c
    have q1651:= fun a b c d e f g h i=> q1650 a b h (fun t=>q1641 b c d e f g h t) i
    have q1652:= fun a b c d e f g h i j=> q1651 a b c d (fun t=>q220 e t h) f g i j
    have q1653:= fun a b c d e f g h i j=> q441 b (fun t=>q1652 a c d e t f g h i j)
    have q1654:= fun a b c d e f g h i j=> q1653 a (fun t=>q43 a t b c) b d e f g h i j
    have q1655:= fun a b c d e f g h i j=> q444 b (fun t=>q1654 a c d e f t g h i j)
    have q1656:= fun a b c d e f g h i=> q1655 a (fun t=>q39 a t b c) b c d e f g h i
    have q1657:= fun a b c d e f g h=> q1656 a b c d e (fun t=>q46 a b c t) f g h
    have q1658:= fun a b c d e f g=> q1657 a b c d (fun t=>q45 a b c t) e f g
    have q1659:= fun a b c d e f=> q446 d (fun t=>q1658 a b c d t e f)
    have q1660:= fun a b c d e=> q1659 a b c (fun t=>q41 a b c t) d e
    have q1661:= fun a b c d=> q1660 a b c (fun t=>q1176 a b t) d
    have q1662:= fun a b c d e f=> q493 (fun t=>q261 t a b d) c d e f
    have q1663:= fun a b c d e f g h=> q1645 a b c d (fun t=>q1662 c e t f g h) g
    have q1664:= fun a b c d e f g=> q1117 a b d (fun t=>q1663 a b c d t e f g) f g
    have q1665:= fun a b c d e f g=> q1664 a b c d e (fun t=>q321 t f) g
    have q1666:= fun a b c d e f g h i=> q1661 a b c (fun t=>q1665 d e f g h i t)
    have q1667:= fun a b c d e f g h=> q1666 a b c d e f (fun t=>q46 a b c t) g h
    have q1668:= fun a b c d e f g h=> q444 b (fun t=>q1667 a c d e f t g h)
    have q1669:= fun a b c d e f g=> q1668 a (fun t=>q39 a t b c) b c d e f g
    have q1670:= fun a b c d e f g=> q1669 a b c d (fun t=>q220 e t f) f g
    have q1671:= fun a b c d e f g=> q441 b (fun t=>q1670 a c d e t f g)
    have q1672:= fun a b c d e f=> q1671 a (fun t=>q43 a t b c) b c d e f
    have q1673:= fun a b c d e=> q446 d (fun t=>q1672 a b c d t e)
    have q1674:= fun a b c d=> q1673 a b c (fun t=>q41 a b c t) d
    have q1675:= fun a b c d e f g h=> q1645 a c d e (fun t=>q493 b t f g h) g
    have q1676:= fun a b c d e f g=> q446 a (fun t=>q1675 a b c d e t f g)
    have q1677:= fun a b c d e f=> q479 a (fun t=>q161 t b) c d e f
    have q1678:= fun a b c d e f g h i=> q274 b (fun t=>q1677 a t c d f i) e f g h
    have q1679:= fun a b c d e f g h i=> q1678 a b c d e g (fun t=>q262 f t h) h i
    have q1680:= fun a b c d e f g h i j k=> q1679 a c (fun t=>q1101 b t e h) d f g i j k
    have q1681:= fun a b c d e f g h i j k l=> q1680 a b c d (fun t=>q270 t i j l) e f g h j k
    have q1682:= fun a b c d e f g h i j k=> q1681 a b c d e f (fun t=>q268 t h i k) g h i j k
    have q1683:= fun a b c d e f g h i j=> q1682 a b c d (fun t=>q220 d t h) e f g h i j
    have q1684:= fun a b c d e f g h i=> q441 a (fun t=>q1683 a b c t d e f g h i)
    have q1685:= fun a b c d e f g h=> q446 c (fun t=>q1684 a b c d e f t g h)
    have q1686:= fun a b c d e f=> q277 a b d (fun t=>q262 c t f) e f
    have q1687:= fun a b c d e f g h i=> q1686 c d e f (fun t=>q1685 a b c e f t h i) g
    have q1688:= fun a b c d e f g h i=> q1687 a b c (fun t=>q220 d t g) e f g h i
    have q1689:= fun a b c d e f g h=> q441 a (fun t=>q1688 a b c t d e f g h)
    have q1690:= fun a b c d e f g=> q446 c (fun t=>q1689 a b c d e t f g)
    have q1691:= fun a b c d e f g h=> q277 b c e f (fun t=>q231 a d t h) g
    have q1692:= fun a b c d e f g h i j=> q373 c (fun t=>q1691 a b d t e f g i) h i j
    have q1693:= fun a b c d e f g h i j=> q1692 a b c d f (fun t=>q262 e t g) g h i j
    have q1694:= fun a b c d e f g h i j k l m=> q547 d e h k (fun t=>q1693 a b c f g h i j t m) l
    have q1695:= fun a b c d e f g h i j k l m=> q1694 a b c d e g h i j k (fun t=>q351 f t l) l m
    have q1696:= fun a b c d e f g h i j k l m n=> q1695 a b (fun t=>q132 a c t e) d f g h i j k l m n
    have q1697:= fun a b c d e f g h i j k l m=> q451 (fun t=>q1696 a b c d t e f g h i j k l m) m
    have q1698:= fun a b c d e f g h i j k l m=> q1697 b c d e f g h i j k l m (fun t=>q1690 a b c i j m t)
    have q1699:= fun a b c d e f g h i j k l m n=> q290 (fun t=>q1698 a b c d e t f g h i j k n) l m
    have q1700:= fun a b c d e f g h i j k l m n o=> q1699 b c e f g h i j k l m (fun t=>q1674 a c d t) n o
    have q1701:= fun a b c d e f g h i j k l m n=> q1700 a b c d e f g h i j k l m (fun t=>q364 j t n) n
    have q1702:= fun a b c d e f g h i j k l m=> q1701 a b c d e f g h (fun t=>q220 h t k) i j k l m
    have q1703:= fun a b c d e f g h i j k l m=> q444 c (fun t=>q1702 a b d e f g h i t j k l m)
    have q1704:= fun a b c d e f g h i j k l=> q441 b (fun t=>q1703 a b c d e f g h t i j k l)
    have q1705:= fun a b c d e f g h i j k=> q446 f (fun t=>q1704 a b c d e f g h i t j k)
    have q1706:= fun a b c d e f g h i j=> q450 h (fun t=>q1705 a b c d e f g h i j t)
    have q1707:= fun a b c d e f g h i=> q1706 a b (fun t=>q39 a t c d) c d e f g h i
    have q1708:= fun a b c d e f g h=> q1707 a (fun t=>q43 a t b c) b c d e f g h
    have q1709:= fun a b c d e f g=> q1708 a b c d e f (fun t=>q46 a b c t) g
    have q1710:= fun a b c d e f=> q1709 a b c (fun t=>q41 a b c t) d e f
    have q1711:= fun a b c d e=> q1710 a b c d (fun t=>q45 a b c t) e
    have q1712:= fun a b c d=> q448 (fun t=>q1711 a b c t d) d
    have q1713:= fun a b c=> q1712 a b c (fun t=>q1176 a b t)
    have q1714:= fun a b c d e f=> q373 a b d f (fun t=>q389 c e f t)
    have q1715:= fun a b c d e f=> q1714 b (fun t=>q231 a t c f) c d e f
    have q1716:= fun a b c d e f=> q1715 a (fun t=>q133 a b t f) c d e f
    have q1717:= fun a b c d e=> q448 (fun t=>q1716 a t b c d e) c
    have q1718:= fun a b c d e f g=> q481 a b c d f (fun t=>q145 d e f t) g
    have q1719:= fun a b c d e f g h i j=> q1641 a b (fun t=>q145 c t d e) f g h i j
    have q1720:= fun a b c d e f g h i j k l=> q103 a d e f (fun t=>q1719 b c f g t h i j k l)
    have q1721:= fun a b c d e f g h i j k=> q101 a d e f (fun t=>q1720 a b c d e f g h i j k t)
    have q1722:= fun a b c d e f g h i j k=> q1721 a b c e (fun t=>q88 d t f g) f g h i j k
    have q1723:= fun a b c d e f g h i j k=> q1722 (fun t=>q16 a t f) b c d e f g h i j k
    have q1724:= fun a b c d e f g h i j=> q1723 a b c d (fun t=>q77 a d t e) e f g h i j
    have q1725:= fun a b c d e f g h i=> q1621 a b (fun t=>q1724 a b c d t e f g h i)
    have q1726:= fun a b c d e f g h=> q448 (fun t=>q1725 a b c t d e f g h) h
    have q1727:= fun a b c d e f g=> q1726 a b c d e f g (fun t=>q1176 a b t)
    have q1728:= fun a b c d=> q509 a b c (fun t=>q380 a t d)
    have q1729:= fun a b c d e f=> q1728 d e (fun t=>q89 a b c t) f
    have q1730:= fun a b c d e f g h=> q101 a c (fun t=>q1729 b t d e f h) d g
    have q1731:= fun a b c d e f g=> q1730 a b c d e (fun t=>q321 e t) f g
    have q1732:= fun a b c d=> q474 a b (fun t=>q320 c t d)
    have q1733:= fun a b c d=> q1732 a (fun t=>q310 t c d) b c
    have q1734:= fun a b c d e f g h=> q1731 a b c d f (fun t=>q1733 e f t g) h
    have q1735:= fun a b c d e f g h i j k=> q1676 b f g h i (fun t=>q1734 a c d e h t j k) k
    have q1736:= fun a b c d e f g=> q451 (fun t=>q1727 a b c t d e f) g
    have q1737:= fun a b c d e f g h i j k l=> q1736 a c d i j k (fun t=>q1735 b d e f g h i j k l t)
    have q1738:= fun a b c d e f g h i j k l=> q1737 a b c d e f g (fun t=>q168 h t j) i j k l
    have q1739:= fun a b c d e f g h i j k=> q1738 a (fun t=>q16 a t f) b c d e f g h i j k
    have q1740:= fun a b c d e f g h i j=> q1739 a b c d (fun t=>q77 a d t e) e f g h i j
    have q1741:= fun a b c d e f g h i j=> q448 (fun t=>q1740 a b c t d e f g h j) i
    have q1742:= fun a b c d e f g h i=> q1741 a b c d e f g h (fun t=>q1176 a b t) i
    have q1743:= fun a b c d e f g h=> q1621 a b (fun t=>q1742 a b c t d e f g h)
    have q1744:= fun a b c d e f g=> q1117 a c d (fun t=>q194 b t f) e g
    have q1745:= fun a b c d e f=> q1744 a b c d (fun t=>q321 t e) e f
    have q1746:= fun a b c d e f g h i j k=> q1735 a b c d e (fun t=>q1745 b t f h i k) f g h j k
    have q1747:= fun a b c d e f g h i j k=> q451 f (fun t=>q1746 a b c d e g h i j k t)
    have q1748:= fun a b c d e f g h i j k l=> q1747 b d e f g (fun t=>q1727 a c d t h i j) h i j k l
    have q1749:= fun a b c d e f g h i j k l m=> q290 h (fun t=>q1748 a b c d e f g i j k t m) l
    have q1750:= fun a b c d e f g h i j k l=> q1749 a b c d e f g (fun t=>q1743 a c d t h i j l) h i j k l
    have q1751:= fun a b c d e f g h i j k=> q1750 a (fun t=>q16 a t f) b c d e f g h i j k
    have q1752:= fun a b c d e f g h i j=> q1751 a b c d (fun t=>q77 a d t e) e f g h i j
    have q1753:= fun a b c d e f g h i j=> q448 (fun t=>q1752 a b c t d e f g i j) h
    have q1754:= fun a b c d e f g h i=> q1753 a b c d e f g (fun t=>q1176 a b t) h i
    have q1755:= fun a b c d e f g h=> q1621 a b (fun t=>q1754 a b c t d e f g h)
    have q1756:= fun a b c d e f g=> q1755 a b c d e f (fun t=>q364 e t g) g
    have q1757:= fun a b c d=> q291 (fun t=>q167 t a b) c d
    have q1758:= fun a b c d=> q1757 a b (fun t=>q314 a t d) c
    have q1759:= fun a b c=> q1758 a b (fun t=>q364 b t c) c
    have q1760:= fun a b=> q447 a (fun t=>q1343 a b t)
    have q1761:= fun a b c=> q1760 (fun t=>q66 a t b) c
    have q1762:= fun a b c d e f=> q69 a (fun t=>q1761 t b e) c d f
    have q1763:= fun a b c d e f g=> q1762 a b c d e (fun t=>q313 t f g)
    have q1764:= fun a b c d e=> q101 a b c d (fun t=>q322 e t)
    have q1765:= fun a b c d e f=> q1764 a d (fun t=>q87 b c t e) e f
    have q1766:= fun a b c d e f=> q1760 (fun t=>q1765 a t b c d f) e
    have q1767:= fun a b c d e f g=> q474 f g (fun t=>q1766 a b c d e t)
    have q1768:= fun a b c d e f g h i=> q1767 b c d e g h (fun t=>q1763 a c d f g t i)
    have q1769:= fun a b c d e f g h i=> q443 c (fun t=>q1768 a b d e f g t h i)
    have q1770:= fun a b c d e f g h i j k=> q1769 a b (fun t=>q20 c d t e) f g h i j k
    have q1771:= fun a b c d e f g h i j k l m=> q23 a (fun t=>q1770 a b t c e g h i j l m) c d f j k
    have q1772:= fun a b c d e f g h i j k l m=> q1771 a c d e f (fun t=>q1713 b f t) g h i j k l m
    have q1773:= fun a b c d e f g h i j k l=> q1772 a b c d e f g (fun t=>q77 b g t h) h i j k l
    have q1774:= fun a b c d e f g h i j k l=> q448 (fun t=>q1773 a b c d e f t g h i j l) k
    have q1775:= fun a b c d e f g h i j k=> q1774 a b c d e f g h i j (fun t=>q1176 b f t) k
    have q1776:= fun a b c d e f g h i j=> q1775 (fun t=>q2 t a) a b c d e f g h i j
    have q1777:= fun a b c d e f g h i=> q1776 a (fun t=>q16 a t e) b c d e f g h i
    have q1778:= fun a b c d e f g h=> q1621 a d (fun t=>q1777 a b c d t e f g h)
    have q1779:= fun a b c d e f g=> q441 (fun t=>q1778 a t b c d e f g) e
    have q1780:= fun a b c d e f g h=> q1756 a d (fun t=>q32 b c t) e f g h
    have q1781:= fun a b c d e f g=> q1780 a b c d (fun t=>q7 c t) e f g
    have q1782:= fun a b c d e f g=> q374 (fun t=>q109 a b t) c d e f g
    have q1783:= fun a b c=> q451 b (fun t=>q1015 a c t)
    have q1784:= fun a b c d e=> q1783 a e (fun t=>q89 b c d t)
    have q1785:= fun a b c d=> q1784 (fun t=>q87 t a b c) a b c d
    have q1786:= fun a b c d e=> q1785 b c d (fun t=>q148 a d t e)
    have q1787:= fun a b c d e f g=> q101 a d (fun t=>q1786 b c t e f) e g
    have q1788:= fun a b c d e f=> q97 a d e (fun t=>q1787 a b c d e t f) f
    have q1789:= fun a b c d=> q1784 a b c d (fun t=>q88 b c d t)
    have q1790:= fun a b c d e f g=> q1789 (fun t=>q499 a t b c e f g) b d e
    have q1791:= fun a b c d e f=> q98 a c (fun t=>q1790 a b c t d e f) d e f
    have q1792:= fun a b c d e f g=> q1788 a b c d e (fun t=>q310 f t g)
    have q1793:= fun a b c d e f g h i j k=> q1782 b g h (fun t=>q1792 a c d e f t k) i j k
    have q1794:= fun a b c d e f g h i j=> q1793 a b c d e f g h (fun t=>q352 g t j) i j
    have q1795:= fun a b c d e f g h i j=> q1794 a b c d e f g i (fun t=>q364 h t j) j
    have q1796:= fun a b c d e f g h i j=> q1795 b c d e (fun t=>q77 a e t f) f g h i j
    have q1797:= fun a b c d e f g h i j=> q448 (fun t=>q1796 a b c d t e f g h j) i
    have q1798:= fun a b c d e f g h i j=> q1797 a b c e f g h i (fun t=>q1176 a d t) j
    have q1799:= fun a b c d e f g h i=> q1798 a (fun t=>q16 a t e) b c d e f g h i
    have q1800:= fun a b c d e f g h=> q1621 a c (fun t=>q1799 a b c d t e f g h)
    have q1801:= fun a b c d e f g h=> q1756 a c (fun t=>q1800 a b c t d f g h) e f g h
    have q1802:= fun a b c d e f g h=> q1801 a b c d (fun t=>q222 t g) e f h
    have q1803:= fun a b c d e f g h i=> q1779 a c d (fun t=>q1802 a b d t f g h i) e f i
    have q1804:= fun a b c d e f g h=> q1803 a b (fun t=>q1781 a b t c e f h) c d e f g h
    have q1805:= fun a b c d e f g=> q441 (fun t=>q1804 a t b c d e f g) c
    have q1806:= fun a b c d e f g=> q902 a b c d e (fun t=>q439 b d e f t g)
    have q1807:= fun a b c d e f g h i j=> q374 (fun t=>q1806 a b c d t f j) e g h i j
    have q1808:= fun a b c d e f g h i j=> q1807 a b c d f g h i (fun t=>q364 e t j) j
    have q1809:= fun a b c d e f g h i j=> q1808 a b d e f g h (fun t=>q1792 a b c d e t j) i j
    have q1810:= fun a b c d e f g h i j=> q1809 a b c d e g h i (fun t=>q351 f t j) j
    have q1811:= fun a b c d e f g h i j k l=> q1756 a c (fun t=>q1810 b t d e f g i j k l) h i j l
    have q1812:= fun a b c d e f g h i j k=> q1811 a b c d e f g (fun t=>q220 g t j) h i j k
    have q1813:= fun a b c d e f g h i j=> q1805 a c (fun t=>q1812 a b c d e f t g h i j) g h i j
    have q1814:= fun a b c d e f g h i=> q1813 a b c d (fun t=>q77 a d t e) e f g h i
    have q1815:= fun a b c d e f g h i=> q448 (fun t=>q1814 a b c t d e f g i) h
    have q1816:= fun a b c d e f g h=> q1815 a b c d e f g (fun t=>q1176 a c t) h
    have q1817:= fun a b c d e f g=> q1816 a (fun t=>q16 a t c) b c d e f g
    have q1818:= fun a b c d e f=> q1621 a b (fun t=>q1817 a b t c d e f)
    have q1819:= fun a b=> q443 a (fun t=>q1760 b t)
    have q1820:= fun a b c d e f=> q377 b c (fun t=>q352 a t f) d e f
    have q1821:= fun a b c d e f g h=> q1820 c e f g (fun t=>q133 a b d t) h
    have q1822:= fun a b c d e f g=> q1792 b c d (fun t=>q77 a d t e) e f g
    have q1823:= fun a b c d e f g=> q448 (fun t=>q1822 a b c t d f g) e
    have q1824:= fun a b c d e f g=> q1823 a b d e (fun t=>q1176 a c t) f g
    have q1825:= fun a b c d e f=> q1824 a (fun t=>q16 a t d) b c d e f
    have q1826:= fun a b c d e=> q1621 a b (fun t=>q1825 a b c t d e)
    have q1827:= fun a b c d e=> q446 (fun t=>q1826 a b t d e) c
    have q1828:= fun a b c d e f=> q1827 a b (fun t=>q1818 a b c d t f) e f
    have q1829:= fun a b c d=> q1760 (fun t=>q87 t a b c) d
    have q1830:= fun a b c d=> q443 a (fun t=>q1829 b c d t)
    have q1831:= fun a b c d e f=> q1788 a b c d e (fun t=>q322 f t)
    have q1832:= fun a b c d e f g=> q474 f g (fun t=>q1831 a b c d e t)
    have q1833:= fun a b c d e f g h i j=> q1832 b d e f g h (fun t=>q1828 a c h i t j)
    have q1834:= fun a b c d e f g h i=> q1833 a b c d e (fun t=>q77 a e t f) f g h i
    have q1835:= fun a b c d e f g h i=> q448 (fun t=>q1834 a b c d t e f g i) h
    have q1836:= fun a b c d e f g h=> q1835 a b c d e f g (fun t=>q1176 a c t) h
    have q1837:= fun a b c d e f g=> q1836 a (fun t=>q16 a t d) b c d e f g
    have q1838:= fun a b c d e f=> q1621 a b (fun t=>q1837 a b c t d e f)
    have q1839:= fun a b c d e f=> q446 (fun t=>q1838 a b t c d f) e
    have q1840:= fun a b c d e=> q1839 a b c d (fun t=>q1818 a b c d t e) e
    have q1841:= fun a b c d e=> q707 a (fun t=>q77 a b t c) c d e
    have q1842:= fun a b c d e f g=> q707 a b c e (fun t=>q436 a c d f t g)
    have q1843:= fun a b c d e f g=> q1842 a (fun t=>q77 a b t c) c d e f g
    have q1844:= fun a b c d e f g=> q448 (fun t=>q1843 a t b c d e g) f
    have q1845:= fun a b c d e f g=> q1844 a c d e f (fun t=>q1176 a b t) g
    have q1846:= fun a b c d e f=> q1621 a b (fun t=>q1845 a b t c d e f)
    have q1847:= fun a b c d e f=> q373 a c d f (fun t=>q357 b e t)
    have q1848:= fun a b c d e f g=> q1847 (fun t=>q133 a b t g) c d e f g
    have q1849:= fun a b c d e f g h i j=> q362 c e g i (fun t=>q1848 a b d f h t j)
    have q1850:= fun a b c d e f g h i j k l m=> q375 d h k l (fun t=>q1849 a b c e f g i j l t) m
    have q1851:= fun a b c d e f g h i j k l m=> q1850 a b d e f g h i j k l (fun t=>q352 c t m) m
    have q1852:= fun a b c d e f g h i j k l m n o p=> q69 a c e (fun t=>q1851 b d t f g h i j k m n o p) l
    have q1853:= fun a b c d e f g h i j k l m n o p=> q1852 a b (fun t=>q66 t c d) d e f g h i j k l m n o p
    have q1854:= fun a b c d e f g h i j k l m n o=> q1853 a b c d e f g h (fun t=>q219 h t) i j k l m n o
    have q1855:= fun a b c d e f g h i j k l m n=> q1760 (fun t=>q1854 a b t c d e f g h i j k l m n) g
    have q1856:= fun a b c d e f g h i j k l m n=> q1855 a b c d e f g h i j (fun t=>q287 t m) k l n
    have q1857:= fun a b c d e f g h i j k l m n o p=> q1856 a c d e (fun t=>q435 b f t h o) g i j k l m n o p
    have q1858:= fun a b c d e f g h i j k l m n o=> q1857 (fun t=>q2 t a) a b c d e f g h i j k l m n o
    have q1859:= fun a b c d e f g h i j k l m n=> q1858 a b c (fun t=>q77 a c t d) d e f g h i j k l m n
    have q1860:= fun a b c d e f g h i j k l m=> q448 (fun t=>q1859 a b t c d e f g h i j k l m) j
    have q1861:= fun a b c d e f g h i j k l=> q1860 a b c d e f g h i (fun t=>q1176 a b t) j k l
    have q1862:= fun a b c d e f g h i j k l=> q1861 a b c (fun t=>q1846 a b t d e l) e f g h i j k l
    have q1863:= fun a b c d e f g h i j k=> q1862 a b c d e f (fun t=>q427 a b c e t j) g h i j k
    have q1864:= fun a b c d e f g h i j=> q1863 a b c d e f g (fun t=>q432 a c e t i) h i j
    have q1865:= fun a b c d e f g h i=> q1864 a b c d e f g (fun t=>q314 e t i) h i
    have q1866:= fun a b c d e f g h=> q1621 a b (fun t=>q1865 a b t c d e f g h)
    have q1867:= fun a b c d e f=> q441 (fun t=>q551 a b t c d e f) f
    have q1868:= fun a b c d e f g h=> q520 b c d (fun t=>q1717 a t f g h) e
    have q1869:= fun a b c d e f g h i j k=> q545 c e i j (fun t=>q1868 a b d f g h t k)
    have q1870:= fun a b c d e f g h i j=> q1869 a b c d (fun t=>q222 t f) e f g h i j
    have q1871:= fun a b c d e f g h i=> q446 b (fun t=>q1870 a b c d e t f g h i)
    have q1872:= fun a b c d e f g h i j=> q797 b c d e h (fun t=>q430 a f g i t j)
    have q1873:= fun a b c d e f g h i j k l m n o=> q1871 d (fun t=>q1872 a b c d e t f h i m) g j k l m n o
    have q1874:= fun a b c d e f g h i j k l m n o p q=> q375 h l n p (fun t=>q1873 a b c d e f g i j k l m o p t) q
    have q1875:= fun a b c d e f g h i j k l m n o p q r=> q1874 a b d e f g i j k l m n o p q (fun t=>q112 c h t) r
    have q1876:= fun a b c d e f g h i j k l m n o p q=> q1875 a b c d e f g h (fun t=>q107 c h t) i j k l m n o p q
    have q1877:= fun a b c d e f g h i j k l m n o p q r s=> q1867 a c f g (fun t=>q1876 a b d e g h i t j k l m o p q r s) n
    have q1878:= fun a b c d e f g h i j k l m n o p q r=> q1877 a b (fun t=>q20 t c d f) c d e f g h i j k l m n o p q r
    have q1879:= fun a b c d e f g h i j k l m n o p q=> q1878 a b c d (fun t=>q27 c d t) e f g h i j k l m n o p q
    have q1880:= fun a b c d e f g h i j k l m n o p q=> q443 (fun t=>q1879 a b c t d e f g h i j k m n o p q) l
    have q1881:= fun a b c d e f g h i j k l m n o p=> q1880 a b c d e f g h i j k (fun t=>q1866 a d h i t l o p) l m n o p
    have q1882:= fun a b c d e f g h i j k l m n o=> q1881 a b c d e f g h i (fun t=>q204 i t n) j k l m n o
    have q1883:= fun a b c d e f g h i j k l m n=> q1882 a b c d e f g h i j k (fun t=>q1176 a d t) l m n
    have q1884:= fun a b c d e f g h i j k l m=> q1883 a (fun t=>q16 a t e) b c d e f g h i j k l m
    have q1885:= fun a b c d e f g h i j k l=> q1621 a c (fun t=>q1884 a b c d t e f g h i j k l)
    have q1886:= fun a b c d e f g h i j k=> q1885 a b c (fun t=>q1713 a c t) d e f g h i j k
    have q1887:= fun a b c d e f g h i j=> q1886 a b c d e f g h (fun t=>q314 f t j) i j
    have q1888:= fun a b c d e f g h i=> q1887 a b c (fun t=>q1846 a c t d e i) d e f g h i
    have q1889:= fun a b c d e f g h=> q441 (fun t=>q1888 a t b c d e f g h) e
    have q1890:= fun a b c d e f g=> q1623 a b c d (fun t=>q87 b c t e) f g
    have q1891:= fun a b c d e f g h i=> q707 a c d e (fun t=>q1889 a b e f g h t i)
    have q1892:= fun a b c d e f g h i=> q1891 a b (fun t=>q77 a c t d) d e f g h i
    have q1893:= fun a b c d e f g h i=> q448 (fun t=>q1892 a b t c d e f g i) h
    have q1894:= fun a b c d e f g h=> q1893 a b c d e f g (fun t=>q1176 a b t) h
    have q1895:= fun a b c d e f g=> q1621 a b (fun t=>q1894 a b t c d e f g)
    have q1896:= fun a b c=> q293 a (fun t=>q322 t b) c
    have q1897:= fun a b c=> q1896 a b (fun t=>q363 t c)
    have q1898:= fun a b c=> q1897 (fun t=>q314 a t c) b c
    have q1899:= fun a b c d e f g=> q1101 a c (fun t=>q1848 a b t d e f g) d
    have q1900:= fun a b c d e f g h i j k=> q375 c f h i (fun t=>q1899 a b d e g j t) k
    have q1901:= fun a b c d e f g h i j k l m n=> q466 c f g j (fun t=>q1900 a b d e h i k l m t n) n
    have q1902:= fun a b c d e f g h i j k l m n o=> q479 a f (fun t=>q1901 b c d e t g h i j k l m n o) g j o
    have q1903:= fun a b c d e f g h i j k l m n o=> q1902 a b c d e f g h i j (fun t=>q287 t m) k l n o
    have q1904:= fun a b c d e f g h i j k l m n o p q=> q1903 b c d (fun t=>q435 a e t h o) f g i j k l m n o p q
    have q1905:= fun a b c d e f g h i j k l m n o p=> q1904 a b c d e f g h i j k l m n o (fun t=>q351 i t p) p
    have q1906:= fun a b c d e f g h i j k l m n o=> q1905 a b c d e f g h i (fun t=>q221 i t) j k l m n o
    have q1907:= fun a b c d e f g h i j k l m n=> q1906 a (fun t=>q426 a t d g h m) b c d e f g h i j k l m n
    have q1908:= fun a b c d e f g h i j k l m=> q1907 a b c d e f g h (fun t=>q427 a b d g t l) i j k l m
    have q1909:= fun a b c d e f g h i j k l=> q448 (fun t=>q1908 a b t c d e f g h i j k l) i
    have q1910:= fun a b c d e f g h i j k=> q1909 a b c d e f g h (fun t=>q1176 a b t) i j k
    have q1911:= fun a b c d e f g h i j=> q1621 a b (fun t=>q1910 a b t c d e f g h i j)
    have q1912:= fun a b c d e f g h i=> q1911 a b c d e f g (fun t=>q314 e t i) h i
    have q1913:= fun a b c d e f g h i=> q1912 a b (fun t=>q1846 a b t c e i) d e f g h i
    have q1914:= fun a b c d e f g h=> q1913 a b c (fun t=>q153 t d e) d e f g h
    have q1915:= fun a b c d e f g=> q1895 a b c d (fun t=>q1914 a b c d t e f g) e g
    have q1916:= fun a b c d e f g h=> q707 a c d e (fun t=>q1915 a b e f g t h)
    have q1917:= fun a b c d e f g h=> q1916 a b (fun t=>q77 a c t d) d e f g h
    have q1918:= fun a b c d e f g h=> q448 (fun t=>q1917 a b t c d e f h) g
    have q1919:= fun a b c d e f g=> q1918 a b c d e f (fun t=>q1176 a b t) g
    have q1920:= fun a b c d e f=> q1621 a b (fun t=>q1919 a b t c d e f)
    have q1921:= fun a b c d=> q1015 a (fun t=>q330 b t c d) d
    have q1922:= fun a b c=> q447 a (fun t=>q1921 a t b c)
    have q1923:= fun a b c d e f=> q101 a d (fun t=>q1830 b c t e) e f
    have q1924:= fun a b c d e f g h i j k=> q1923 b (fun t=>q643 a c t d e i j) f g h k
    have q1925:= fun a b c d e f g h i j k=> q1924 (fun t=>q2 t a) b c d e f g h i j k
    have q1926:= fun a b c d e f g h i j=> q1925 a (fun t=>q16 a t g) b c d e f g h i j
    have q1927:= fun a b c d e f g h i=> q1926 a b c d e (fun t=>q77 a e t f) f g h i
    have q1928:= fun a b c d e f g h i=> q448 (fun t=>q1927 a b c d t e f g i) h
    have q1929:= fun a b c d e f g h=> q1928 a b c d e f g (fun t=>q1176 a c t) h
    have q1930:= fun a b c d e f g=> q1929 a b c (fun t=>q1713 a c t) d e f g
    have q1931:= fun a b c d e f=> q1621 a c (fun t=>q1930 a b c t d e f)
    have q1932:= fun a b c d e f g=> q1931 a b c d f (fun t=>q1898 e t g)
    have q1933:= fun a b c d e f=> q441 (fun t=>q1932 a t b c d e f) e
    have q1934:= fun a b c d e=> q374 a b c d (fun t=>q363 t e) e
    have q1935:= fun a b c d e=> q1934 b c d (fun t=>q352 a t e) e
    have q1936:= fun a b c d e=> q1935 a (fun t=>q134 a t b e) c d e
    have q1937:= fun a b c d e f g h=> q1933 a b (fun t=>q1936 t c f g h) d e h
    have q1938:= fun a b c d e f g=> q1937 a b c d e f (fun t=>q314 d t g) g
    have q1939:= fun a b c d e f=> q1920 a b (fun t=>q1938 a b t c d e f) c e f
    have q1940:= fun a b c d e f g=> q446 a (fun t=>q504 a b c d e t f g)
    have q1941:= fun a b c d e f g h i j=> q373 b f h j (fun t=>q1940 a c d e g i t)
    have q1942:= fun a b c d e f g h i j k l=> q1941 (fun t=>q151 t a c d) b e f g h i j k l
    have q1943:= fun a b c d e f g h i j k l m n o=> q1942 c d e f h i j (fun t=>q428 a b e g t o) k l m n
    have q1944:= fun a b c d e f g h i j k l m n o=> q1943 a b d (fun t=>q130 b c t e) e f g h i j k l m n o
    have q1945:= fun a b c d e f g h i j k l m n o=> q1944 a b c d e f g h i j k l (fun t=>q321 t m) n o
    have q1946:= fun a b c d e f g h i j k l m n o=> q1945 a b c d e f h i (fun t=>q179 a g h t) j k l m n o
    have q1947:= fun a b c d e f g h i j k l m n=> q1946 a b c d e f g h (fun t=>q166 g h t) i j k l m n
    have q1948:= fun a b c d e f g h i j k l m n o p=> q379 j l n o (fun t=>q1947 a b c d e f g h i j k m t p) p
    have q1949:= fun a b c d e f g h i j k l m n o=> q374 (fun t=>q1948 a b c d t e f g h i j k l m n o) i k m n o
    have q1950:= fun a b c d e f g h i j k l m n=> q293 k (fun t=>q1949 a b c d e f g h i j k t l m n) m
    have q1951:= fun a b c d e f g h i j k l m=> q291 (fun t=>q1950 a b c d e t f g h i j k l m) j l
    have q1952:= fun a b c d e f g h i j k l=> q1951 a b c d e f g h i j k (fun t=>q363 t l) l
    have q1953:= fun a b c d e f g h i j k l=> q1952 a b c d e f h i j k (fun t=>q351 g t l) l
    have q1954:= fun a b c d e f g h i j k=> q1953 a b c d e f g (fun t=>q221 g t) h i j k
    have q1955:= fun a b c d e f g h i j=> q1939 a b f (fun t=>q1954 a b c d e f t g h i j) g j
    have q1956:= fun a b c d e f g h i=> q1920 a b (fun t=>q1955 a b c d t e f g h i) e f i
    have q1957:= fun a b c d e f g h=> q1956 a b c d e f g (fun t=>q314 e t h) h
    have q1958:= fun a b c d e f g=> q448 (fun t=>q1957 a b t c d e f g) f
    have q1959:= fun a b c d e f=> q1958 a b c d e (fun t=>q1176 a b t) f
    have q1960:= fun a b c d e=> q1621 a b (fun t=>q1959 a b t c d e)
    have q1961:= fun a b c d e f=> q293 e (fun t=>q706 a b c d t) f
    have q1962:= fun a b c d e f=> q1961 a b c d e (fun t=>q363 t f)
    have q1963:= fun a b c d e f g=> q1962 b (fun t=>q77 a c t d) d e f g
    have q1964:= fun a b c d e f g=> q448 (fun t=>q1963 a b t c d f g) e
    have q1965:= fun a b c d e f g=> q1964 a b d e (fun t=>q1176 a c t) f g
    have q1966:= fun a b c d e f=> q1965 a (fun t=>q16 a t c) b c d e f
    have q1967:= fun a b c d e=> q1621 a b (fun t=>q1966 a b t c d e)
    have q1968:= fun a b c d e f g=> q1791 a b c d e (fun t=>q310 f t g)
    have q1969:= fun a b c d e f g h=> q1967 a c g (fun t=>q1968 b d e f g t h) h
    have q1970:= fun a b c d e f g=> q1969 a b c d (fun t=>q77 a d t e) e f g
    have q1971:= fun a b c d e f g=> q448 (fun t=>q1970 a b c t d e g) f
    have q1972:= fun a b c d e f=> q1971 a b c d e (fun t=>q1176 a c t) f
    have q1973:= fun a b c d e=> q1972 a (fun t=>q16 a t c) b c d e
    have q1974:= fun a b c d=> q1621 a b (fun t=>q1973 a b t c d)
    have q1975:= fun a b c d e f g h=> q142 (fun t=>q61 a b t f) c d e f g h
    have q1976:= fun a b c d e f=> q293 e (fun t=>q733 a b c d t) f
    have q1977:= fun a b c d e=> q291 (fun t=>q1976 a t b c d e) d e
    have q1978:= fun a b c=> q290 a (fun t=>q321 b t) c
    have q1979:= fun a b c d e=> q522 b c d (fun t=>q1978 a t e)
    have q1980:= fun a b c d e f g h=> q1979 (fun t=>q640 a t b c e) d f g h
    have q1981:= fun a b c d e f g h=> q1980 a b c (fun t=>q200 t d g) e f g h
    have q1982:= fun a b c d e f g=> q1981 a b (fun t=>q201 t c f) c d e f g
    have q1983:= fun a b c d e f g h i j=> q277 b e g (fun t=>q1982 a c d f t i j) h i
    have q1984:= fun a b c d e f g h i=> q275 b (fun t=>q1983 a b c t d e f g h i) d f g h
    have q1985:= fun a b c d e f g h=> q446 b (fun t=>q1984 a b c d e f g t h)
    have q1986:= fun a b c d e=> q493 (fun t=>q324 t d) a b c e
    have q1987:= fun a b c d=> q1986 a b (fun t=>q321 t c) c d
    have q1988:= fun a b c d e f g=> q1117 a c d (fun t=>q263 b t e) f g
    have q1989:= fun a b c d e f=> q1988 a b c d e (fun t=>q189 b t) f
    have q1990:= fun a b c d e f g h i=> q640 a c d (fun t=>q1989 b t e g h i) f
    have q1991:= fun a b c d e f g h i j=> q290 (fun t=>q1990 a b t c d e f g j) h i
    have q1992:= fun a b c d e f g h i j=> q1991 a b c d e f h (fun t=>q1987 g h t j) i j
    have q1993:= fun a b c d e f g h i=> q1985 a b c d e f (fun t=>q1992 a b c d e f t g h i) h
    have q1994:= fun a b c d e f g h i j k l=> q1993 b e g (fun t=>q739 a c d f t j) h i j k l
    have q1995:= fun a b c d e f g h i j k l=> q1994 a b c d e f g h i j (fun t=>q363 t k) l
    have q1996:= fun a b c d e f g h i j k l=> q451 g (fun t=>q1995 a b c d e f h i j k l t)
    have q1997:= fun a b c d e f g h i j k=> q446 e (fun t=>q1996 a b c d e f g h i j t k)
    have q1998:= fun a b c d e f g h i j k l=> q1997 a b c d e g (fun t=>q147 f g t h) i j k l
    have q1999:= fun a b c d e f g h i j k=> q1998 a b c d (fun t=>q152 t e f g) e f g h i j k
    have q2000:= fun a b c d e f g h i j=> q444 (fun t=>q1999 a b t c d e f g h i j) h
    have q2001:= fun a b c d e f g h=> q1821 a b c d (fun t=>q134 c t e h) f g h
    have q2002:= fun a b c d e f g h i j k l=> q1890 a c d e f (fun t=>q2001 b d g t h i k l) j
    have q2003:= fun a b c d e f g h i j k l m=> q519 a d e f (fun t=>q2002 b c d e f g t h i k l m) j
    have q2004:= fun a b c d e f g h i j k l=> q448 (fun t=>q2003 a b c d t e f g h i j k l) j
    have q2005:= fun a b c d e f g=> q644 a b c d (fun t=>q352 t f g) e
    have q2006:= fun a b c d e f g h i j=> q362 e g h (fun t=>q2005 a b c d f t j) i
    have q2007:= fun a b c d e f g h i=> q2006 a b c d e (fun t=>q466 e t f g h i) f g h i
    have q2008:= fun a b c d e f g h i=> q2007 a b c d e (fun t=>q160 f t) g h i
    have q2009:= fun a b c d e f g h i=> q443 (fun t=>q2008 a t b c d e g h i) f
    have q2010:= fun a b c d e f g h i j=> q281 d (fun t=>q2009 a b c e t f h i j) g h i
    have q2011:= fun a b c d e f g h i j=> q2010 a b c d e f g h (fun t=>q356 g t j) i
    have q2012:= fun a b c d e f g h i=> q2011 a b c d e f g (fun t=>q285 g t) h i
    have q2013:= fun a b c d e f g h=> q2012 a b c d e (fun t=>q1760 d t) f g h
    have q2014:= fun a b c d e f g=> q447 d (fun t=>q2013 a b c d e t f g)
    have q2015:= fun a b c d e f g h i j k l m n=> q2014 a c d (fun t=>q2004 a b c t e f h i j k l m) g m n
    have q2016:= fun a b c d e f g h i j k l m n=> q451 h (fun t=>q2015 a b c d e f g i j k l m n t)
    have q2017:= fun a b c d e f g h i j k l m n o p=> q2016 a b d e g h i (fun t=>q1647 c f h t n) j k l m o p
    have q2018:= fun a b c d e f g h i j k l m n o p=> q2017 a b c d e f g h i j k (fun t=>q313 t m p) l n o p
    have q2019:= fun a b c d e f g h i j k l m n o=> q2018 a b c d e f g h i j k l m (fun t=>q310 m t o) n o
    have q2020:= fun a b c d e f g h i j k l m n o p=> q1977 c k l (fun t=>q2019 a b c d e f g h i j m n t o p) o
    have q2021:= fun a b c d e f g h i j k l m n o=> q2020 a b c d e f g h i j k l m n (fun t=>q363 t o) o
    have q2022:= fun a b c d e f g h i j k l m n=> q2021 a b c d e f g h (fun t=>q2000 a c e h t i j k l n) i j k l m n
    have q2023:= fun a b c d e f g h i j k l m=> q1974 c d (fun t=>q2022 a b c d e f g h t i j k l m) m
    have q2024:= fun a b c d e f g h i j k l=> q2023 a b c d e f g h (fun t=>q1960 c d t j l) i j k l
    have q2025:= fun a b c d e f g h i j k=> q2024 a b c d e f g h (fun t=>q1840 c d t i k) i j k
    have q2026:= fun a b c d e f g h i j=> q2025 a (fun t=>q9 t b c e) b c d e f g h i j
    have q2027:= fun a b c d e f g h i=> q2026 (fun t=>q2 t a) a b c d e f g h i
    have q2028:= fun a b c d e f g h=> q2027 a b c d (fun t=>q77 a d t e) e f g h
    have q2029:= fun a b c d e f g=> q448 (fun t=>q2028 a b c t d e f g) f
    have q2030:= fun a b c d e f=> q2029 a b c d e (fun t=>q1176 a b t) f
    have q2031:= fun a b c d e=> q2030 a b (fun t=>q1713 a b t) c d e
    have q2032:= fun a b c d=> q1621 a b (fun t=>q2031 a b t c d)
    have q2033:= fun a b c=> q1785 a b c (fun t=>q88 a b c t)
    have q2034:= fun a b c d e=> q103 a c (fun t=>q2033 b t d) d e
    have q2035:= fun a b c d e f g h=> q443 (fun t=>q1975 t a b c d e f h) g
    have q2036:= fun a b c d e f g h i=> q2035 a b (fun t=>q359 t g h) c d e f i
    have q2037:= fun a b c d e f g h i=> q2036 a c d e f (fun t=>q1760 b t) g h i
    have q2038:= fun a b c d e f g h=> q447 b (fun t=>q2037 a b c d e f t g h)
    have q2039:= fun a b c d e f g h i j k l=> q2038 b (fun t=>q1890 a t c d f g j) e g h i k l
    have q2040:= fun a b c d e f g h i j k=> q2039 a b c d (fun t=>q88 c t e g) e f g h i j k
    have q2041:= fun a b c d e f g h i j=> q2040 a b c d e (fun t=>q132 b c t f) f g h i j
    have q2042:= fun a b c d e f g h i=> q451 (fun t=>q2041 a b c d e t f g h i) i
    have q2043:= fun a b c d e f g h=> q448 (fun t=>q2042 a b t c d e f g h) f
    have q2044:= fun a b c d e f=> q446 (fun t=>q1788 a t b c d f) e
    have q2045:= fun a b c d e f g h=> q2044 a b c d (fun t=>q247 e f t h) g
    have q2046:= fun a b c d e f g h i j k=> q640 a f g h (fun t=>q2045 b c d e t i j k)
    have q2047:= fun a b c d e f g h i j=> q2046 a b c d e f (fun t=>q180 a f t h) g h i j
    have q2048:= fun a b c d e f g h i j=> q2047 a b c d e f (fun t=>q193 f t h) g i j
    have q2049:= fun a b c d e f g h i j k=> q293 h (fun t=>q2048 a b c d e f g t i k) j
    have q2050:= fun a b c d e f g h i j=> q291 (fun t=>q2049 a b c d e t f g h i j) g i
    have q2051:= fun a b c d e f g h i=> q2050 a b c d e f g (fun t=>q1897 g t i) h i
    have q2052:= fun a b c d e f g h=> q2051 a (fun t=>q16 a t d) b c d e f g h
    have q2053:= fun a b c d e f g=> q2052 a b (fun t=>q77 a b t c) c d e f g
    have q2054:= fun a b c d e f=> q2053 a b c d e (fun t=>q363 t f) f
    have q2055:= fun a b c d e f=> q1760 (fun t=>q645 a t b c d f) e
    have q2056:= fun a b c d e f g=> q2055 a b c d e (fun t=>q310 f t g)
    have q2057:= fun a b c d e f g=> q2056 b c (fun t=>q77 a c t d) d e f g
    have q2058:= fun a b c d e f=> q2057 a (fun t=>q16 a t c) b c d e f
    have q2059:= fun a b c d e f=> q2054 a b c e (fun t=>q2058 a b c d t f) f
    have q2060:= fun a b c d e f=> q1621 a b (fun t=>q2059 a c t d e f)
    have q2061:= fun a b c d e f=> q448 (fun t=>q2060 a b t c d f) e
    have q2062:= fun a b c d e=> q2061 a b c d (fun t=>q1176 a b t) e
    have q2063:= fun a b c d=> q2032 a b (fun t=>q2062 a b c t d) d
    have q2064:= fun a b c d e f g h=> q511 a (fun t=>q20 t b c f) b d e g h
    have q2065:= fun a b c d e f g=> q2064 a b c (fun t=>q27 b c t) d e f g
    have q2066:= fun a b c d e f g=> q443 (fun t=>q2065 a b t c d e f) g
    have q2067:= fun a b c d e f g h=> q2066 a c d e f g (fun t=>q2063 b e t h)
    have q2068:= fun a b c d e f g h=> q444 (fun t=>q2067 a b c t d e f h) g
    have q2069:= fun a b c d e f g=> q441 (fun t=>q2068 a b t c d e f g) e
    have q2070:= fun a b c d e f g h=> q2069 a b c d e (fun t=>q247 t f g h) h
    have q2071:= fun a b c d e f g=> q2070 a b c d (fun t=>q250 t e f g) e f g
    have q2072:= fun a b c d e f=> q2032 b c (fun t=>q2071 a b c d t e f) f
    have q2073:= fun a b c d e=> q2072 a b c (fun t=>q1713 b c t) d e
    have q2074:= fun a b c d=> q2073 (fun t=>q2 t a) a b c d
    have q2075:= fun a b c d e f g h=> q2044 b d e f (fun t=>q2074 a c t h) g
    have q2076:= fun a b c d e f g h=> q2075 a b c d e f (fun t=>q310 g t h) h
    have q2077:= fun a b c d e f g h=> q2054 a d f g (fun t=>q2076 a b c d e f t h) h
    have q2078:= fun a b c d e f g=> q2032 a c (fun t=>q2077 a b c d e f t g) g
    have q2079:= fun a b c d e f=> q2078 a b c d (fun t=>q77 a d t e) e f
    have q2080:= fun a b c d e=> q2079 a (fun t=>q16 a t d) b c d e
    have q2081:= fun a b c d e=> q448 (fun t=>q2080 a b t c e) d
    have q2082:= fun a b c d=> q2081 a b c (fun t=>q1176 a b t) d
    have q2083:= fun a b c=> q1621 a b (fun t=>q2082 a b t c)
    have q2084:= fun a b c=> q450 (fun t=>q106 a b t) c
    have q2085:= fun a b c d e f g=> q447 (fun t=>q1890 a t b c d e g) f
    have q2086:= fun a b c d e f g h i=> q2085 a b c d e (fun t=>q330 t g h i) f
    have q2087:= fun a b c d e f g h i j k l=> q349 f g i j (fun t=>q2086 a b c d e h t k l) k
    have q2088:= fun a b c d e f g h i j k l=> q2087 a b c d e (fun t=>q205 t f k) g h i j k l
    have q2089:= fun a b c d e f g h i j k=> q2088 a b c d e f g h i (fun t=>q322 t j) j k
    have q2090:= fun a b c d e f g h i j=> q2089 a b c d e f (fun t=>q287 t i) g h i j
    have q2091:= fun a b c d e f g h i j=> q451 f (fun t=>q2090 a b c d e g h i j t)
    have q2092:= fun a b c d e f g h i j k=> q2091 a b c d e (fun t=>q145 d f t g) h i j k
    have q2093:= fun a b c d e f g h i j k=> q446 b (fun t=>q2092 a c d e f g h t i j k)
    have q2094:= fun a b c d e f g h i j=> q2093 a (fun t=>q151 t d f g) b c d e f g h i j
    have q2095:= fun a b c d e f g h i j k=> q730 b d e f (fun t=>q2094 a c d f g h t i j k)
    have q2096:= fun a b c d e f g h i j=> q2095 a b c d (fun t=>q2033 c t e) e f g h i j
    have q2097:= fun a b c d e f g h i=> q2096 a b c (fun t=>q77 b c t d) d e f g h i
    have q2098:= fun a b c d e f g h=> q448 (fun t=>q2097 a b t c d e f g h) f
    have q2099:= fun a b c d e f g h=> q450 (fun t=>q2098 a b c d t e f g) h
    have q2100:= fun a b c d e f g h i j=> q101 c d e f (fun t=>q2099 a b f g h i t j)
    have q2101:= fun a b c d e f g h i j k=> q2100 (fun t=>q9 t a c d) a b e f g h i j k
    have q2102:= fun a b c d e f g h i j=> q2101 a (fun t=>q16 a t f) b c d e f g h i j
    have q2103:= fun a b c d e f g h i=> q2102 a b c (fun t=>q77 a c t e) d e f g h i
    have q2104:= fun a b c d e f g h i=> q2103 a b c d e (fun t=>q130 b c t f) g h i
    have q2105:= fun a b c d e f g h=> q450 (fun t=>q2104 a b c d e t f g h) h
    have q2106:= fun a b c d e f g=> q2105 a b c d e f g (fun t=>q2083 a b t)
    have q2107:= fun a b c d e f=> q2106 a b c (fun t=>q2033 c t d) d e f
    have q2108:= fun a b c d e=> q1621 a b (fun t=>q2107 a b c t d e)
    have q2109:= fun a b c d=> q448 (fun t=>q2108 a b t c d) c
    have q2110:= fun a b c=> q2109 a b (fun t=>q1176 a b t) c
    have q2111:= fun a b c d e f g h i=> q2043 a b c d (fun t=>q145 d e f t) g h i
    have q2112:= fun a b c d e f g h=> q451 (fun t=>q2111 a b c d e t f g h) h
    have q2113:= fun a b c d e f g h=> q2112 a b c d e g h (fun t=>q356 f h t)
    have q2114:= fun a b c d e f g h i=> q1013 c g i (fun t=>q2113 a b d e f g h t)
    have q2115:= fun a b c d e f g h=> q447 c (fun t=>q2114 a b c d e f t g h)
    have q2116:= fun a b c d e f g h i=> q2115 a b (fun t=>q1890 a t c d e f h) d e g h i
    have q2117:= fun a b c d e f g h i j=> q2116 a b c d e f g h (fun t=>q342 e i t j)
    have q2118:= fun a b c d e f g h i j=> q2117 (fun t=>q9 t a b c) b c d e f g h i j
    have q2119:= fun a b c d e f g h i=> q2118 a b c (fun t=>q77 a c t d) d e f g h i
    have q2120:= fun a b c d e f g h=> q2119 a b c d (fun t=>q130 b c t e) e f g h
    have q2121:= fun a b c d e f g=> q448 (fun t=>q2120 a b t c d e f g) e
    have q2122:= fun a b c d e=> q448 (fun t=>q1841 a t b c e) d
    have q2123:= fun a b c d e f g=> q2122 a c e f (fun t=>q2121 a b c d f g t)
    have q2124:= fun a b c d e f=> q2110 a b (fun t=>q2123 a b c d e f t)
    have q2125:= fun a b c d e f=> q450 (fun t=>q2124 a b c t d e) f
    have q2126:= fun a b c d e=> q2125 a b c d e (fun t=>q2083 a b t)
    have q2127:= fun a b c d=> q1621 a b (fun t=>q2126 a b t c d)
    have q2128:= fun a b c=> q2127 a b c (fun t=>q1176 a b t)
    have q2129:= fun a b c=> q290 a c (fun t=>q385 b t)
    have q2130:= fun a b c d e=> q2129 a b (fun t=>q1987 c d t e)
    have q2131:= fun a b c d e f g h=> q274 a c d e (fun t=>q2130 b t f g h) g
    have q2132:= fun a b c d e f g=> q275 a c d e (fun t=>q2131 a b c d e t f g) f
    have q2133:= fun a b c d e f g h i=> q2132 b c (fun t=>q181 a d t h) e f g i
    have q2134:= fun a b c d e f g h=> q2133 a b c d e (fun t=>q182 a d t g) f g h
    have q2135:= fun a b c d e f g=> q2134 a b (fun t=>q171 t c f) c d e f g
    have q2136:= fun a b c d e f=> q2135 a b c (fun t=>q222 t d) d e f
    have q2137:= fun a b c d e=> q446 b (fun t=>q2136 a b c t d e)
    have q2138:= fun a b c=> q447 a (fun t=>q356 t b c)
    have q2139:= fun a b c d e f=> q362 b c d e (fun t=>q2138 a t f)
    have q2140:= fun a b c d e f g h i j k=> q2139 (fun t=>q1890 a t b c d f i) e g h j k
    have q2141:= fun a b c d e f g h i j k l=> q2140 a b c d e f g i j (fun t=>q279 h k t) l
    have q2142:= fun a b c d e f g h i j k=> q448 (fun t=>q2141 a t b c d e f g h i j k) i
    have q2143:= fun a b c d e f g h i j=> q2142 a b c d e f g (fun t=>q286 g t) h i j
    have q2144:= fun a b c d e f=> q22 a b c (fun t=>q29 c t) d e f
    have q2145:= fun a b c d e f g h i j k l=> q317 b f (fun t=>q2143 a b c d e g t h i l) h i j k
    have q2146:= fun a b c d e f g h i j k l m n=> q2145 a d e f g i j k l (fun t=>q2121 b c e h k l t) m n
    have q2147:= fun a b c d e f g h i j k l m n=> q2146 a b c d e f g h i (fun t=>q222 t j) k l m n
    have q2148:= fun a b c d e f g h i j k l m n=> q446 d (fun t=>q2147 a b c e f g h i j t k l m n)
    have q2149:= fun a b c d e f g h i j k l m=> q2148 a b c d e f g h i (fun t=>q2137 b d t k m) j k l m
    have q2150:= fun a b c d e f g h i j k l m=> q451 j (fun t=>q2149 a b c d e f g h i k l m t)
    have q2151:= fun a b c d e f g h i j k l m=> q2150 a b c d e f g h i (fun t=>q145 f i t j) k l m
    have q2152:= fun a b c d e f g h i j k l=> q2151 a b c (fun t=>q151 t e h i) d e f g h i j k l
    have q2153:= fun a b c d e f g h i j k=> q2152 a b c d e (fun t=>q149 e t g h) f g h i j k
    have q2154:= fun a b c d e f g h i j=> q2128 b c (fun t=>q2153 a b c d e f g t h i j)
    have q2155:= fun a b c d e f g h i=> q2110 b c (fun t=>q2154 a b c d e f g h t i)
    have q2156:= fun a b c d e f g h i=> q2155 a b c (fun t=>q77 b d t e) e f g h i
    have q2157:= fun a b c d e f g h=> q1621 b c (fun t=>q2156 a b c d t e f g h)
    have q2158:= fun a b c d e f g=> q2157 (fun t=>q9 t a b c) a b c d e f g
    have q2159:= fun a b c d e f=> q2158 a b c (fun t=>q130 b c t d) d e f
    have q2160:= fun a b c d e=> q450 (fun t=>q2159 a b c t d e) e
    have q2161:= fun a b c d=> q2160 a b c d (fun t=>q2083 a b t)
    have q2162:= fun a b c=> q448 (fun t=>q2161 a b t c) c
    have q2163:= fun a b=> q2162 a b (fun t=>q1176 a b t)
    have q2164:= fun a b c d e f g=> q477 a (fun t=>q153 t b d) b c e f g
    have q2165:= fun a b c d e f g=> q441 b (fun t=>q2164 a c d t e f g)
    have q2166:= fun a b c d e f g=> q446 c (fun t=>q2165 a b d e f t g)
    have q2167:= fun a b c d e f g=> q444 c (fun t=>q2166 a b d e f t g)
    have q2168:= fun a b c d e f g h i=> q2167 a (fun t=>q44 t c d f) b e g h i
    have q2169:= fun a b c d e f g h=> q2168 a b c d (fun t=>q42 c d t e) e f g h
    have q2170:= fun a b c d e f g=> q2169 a (fun t=>q40 t b c d) b c d e f g
    have q2171:= fun a b c=> q449 a (fun t=>q1898 b t c)
    have q2172:= fun a b c=> q447 a (fun t=>q1013 a t b c)
    have q2173:= fun a b c d e=> q1101 a b (fun t=>q218 c t d) e
    have q2174:= fun a b c d e=> q2173 a c d e (fun t=>q232 a b c t)
    have q2175:= fun a b c d e f g h i=> q212 a c e g (fun t=>q2174 b d f g t) h i
    have q2176:= fun a b c d e f g h=> q214 a c e (fun t=>q2175 a b c d e t f g h) f g h
    have q2177:= fun a b c d e f g=> q441 a (fun t=>q2176 a b c d e t f g)
    have q2178:= fun a b c=> q440 a (fun t=>q2171 b t c)
    have q2179:= fun a b c=> q2178 (fun t=>q2163 t a) b c
    have q2180:= fun a b c d e f g=> q2177 a b c d (fun t=>q535 t e) f g
    have q2181:= fun a b c=> q440 a (fun t=>q1898 t b c)
    have q2182:= fun a b c=> q2181 (fun t=>q2163 t a) b c
    have q2183:= fun a b c d e f=> q440 a (fun t=>q2170 a b c d t e f)
    have q2184:= fun a b c d e f g h=> q183 a b (fun t=>q289 t g h) c d e f
    have q2185:= fun a b c d e f g h=> q2184 a (fun t=>q153 t b d) b c e f g h
    have q2186:= fun a b c d e f g h i j=> q374 b f g i (fun t=>q2185 a c d e f g h t) j
    have q2187:= fun a b c d e f g h i j=> q441 b (fun t=>q2186 a c d e t f g h i j)
    have q2188:= fun a b c d e f g h i j k=> q2187 a b e f g h i j (fun t=>q108 c d t) k
    have q2189:= fun a b c d e f g h i j=> q2188 a b c d (fun t=>q106 c d t) e f g h i j
    have q2190:= fun a b c d e f g h i=> q2189 a (fun t=>q107 t b c) b c d e f g h i
    have q2191:= fun a b c d e f g=> q608 a (fun t=>q153 t b c) c d e f g
    have q2192:= fun a b c d e f=> q441 a (fun t=>q2191 a b t c d e f)
    have q2193:= fun a b c d e f g h=> q2190 a b c d e f (fun t=>q314 d t h) g h
    have q2194:= fun a b c d e f g=> q440 a (fun t=>q2193 a b c t d e f g)
    have q2195:= fun a b c d e f g h=> q302 b e f (fun t=>q761 a c d e g t) h
    have q2196:= fun a b c d e f g h i=> q2195 a b c d e f g (fun t=>q368 e t h i)
    have q2197:= fun a b c d e f g h=> q448 b (fun t=>q2196 a b c d t e f g h)
    have q2198:= fun a b c d e f g h i=> q2197 a (fun t=>q74 t b c d) d e f g h i
    have q2199:= fun a b c d e f g h i=> q99 a (fun t=>q2198 a b t c d e f h i) c d g
    have q2200:= fun a b c d e f g h=> q97 a (fun t=>q2199 a t b c d e f g h) b c f
    have q2201:= fun a b c d e f=> q506 a (fun t=>q173 t b c d) d e f
    have q2202:= fun a b c d e=> q448 a (fun t=>q2201 a b c t d e)
    have q2203:= fun a b c d e f g=> q63 a b d (fun t=>q55 c t e) e f g
    have q2204:= fun a b c d e f=> q302 a b c (fun t=>q335 b d t f) e
    have q2205:= fun a b c d e f g h=> q190 b c d (fun t=>q2204 a e f t g h)
    have q2206:= fun a b c d e f g h=> q2205 a b c d e f (fun t=>q368 e t g h) h
    have q2207:= fun a b c d e f g h=> q2206 a c (fun t=>q2202 a b t f h) d e f g h
    have q2208:= fun a b c d e f g=> q448 a (fun t=>q2207 a b c d t e f g)
    have q2209:= fun a b c d e f=> q102 b (fun t=>q88 a t c d) c e f
    have q2210:= fun a b c d e=> q2209 a (fun t=>q75 a t b) b c d e
    have q2211:= fun a b c d e f g=> q136 a (fun t=>q80 t b e) c d e f g
    have q2212:= fun a b c d e=> q451 (fun t=>q2210 a b t c d) e
    have q2213:= fun a b c d e f=> q450 (fun t=>q2211 a b c d t e f) f
    have q2214:= fun a b c d e=> q97 a (fun t=>q80 t b c) b d e
    have q2215:= fun a b c d e=> q2214 (fun t=>q17 t a b) b c d e
    have q2216:= fun a b c d=> q1819 (fun t=>q115 t b c d) a
    have q2217:= fun a b c=> q2216 (fun t=>q114 t a b c) a b c
    have q2218:= fun a b c d e f g h=> q65 a b d e (fun t=>q1627 c t f h) f g
    have q2219:= fun a b c d e f g h=> q2218 (fun t=>q17 t e f) a b c d e g h
    have q2220:= fun a b c d e f g h=> q2219 a c (fun t=>q38 b c t e) d e f g h
    have q2221:= fun a b c d e f g=> q394 a d e f (fun t=>q255 b c t) g
    have q2222:= fun a b c d e f g h i j k=> q2208 a c d (fun t=>q2221 b t e f h i k) g j k
    have q2223:= fun a b c d e f g h i j k=> q2222 a b c (fun t=>q194 t d g) d e f h i j k
    have q2224:= fun a b c d e f g h i j k l m n=> q278 d e f (fun t=>q2223 a b c t g i j k l m n) g h
    have q2225:= fun a b c d e f g h i j k l m n o p=> q2224 d e f g h i (fun t=>q58 a b c t) j k l m n o p
    have q2226:= fun a b c d e f g h i j k l m n o p q r s u=> q65 a b d e (fun t=>q2225 c t f g h j k l m n o p q r s u) f i
    have q2227:= fun a b c d e f g h i j k l m n o p q r s u v=> q2226 a b d e f g h j k l m n o p q r (fun t=>q2220 b c d f g i k t) s u v
    have q2228:= fun a b c d e f g h i j k l m n o p q r s u=> q2227 a b c d e f g h i j k l m (fun t=>q222 t o) n o p q r s u
    have q2229:= fun a b c d e f g h i j k l m n o p q r s=> q2228 a b c d e f g h i j k l (fun t=>q203 l t n) m n o p q r s
    have q2230:= fun a b c d e f g h i j k l m n o p q r=> q2229 a b c d e f g h i j k l (fun t=>q251 l t m q) m n o p q r
    have q2231:= fun a b c d e f g h i j k l m n o p q=> q2230 (fun t=>q17 t f h) a b c d e f g h i j k l m n o p q
    have q2232:= fun a b c d e f g h i j k l m n o p=> q2231 a b c (fun t=>q38 b c t e) d e f g h i j k l m n o p
    have q2233:= fun a b c d e f g h i j k l m n o p=> q2232 a b c d e f g h i j k m n (fun t=>q368 l t o p) o p
    have q2234:= fun a b c d e f g h i j k l m n o=> q448 f (fun t=>q2233 a b c d e f g h i j k t l m n o)
    have q2235:= fun a b c d e f g h i j k l m n=> q451 h (fun t=>q2234 a b c d e f g h i j k l m n t)
    have q2236:= fun a b c d e f g h i j k l m n=> q2235 a b c d f g h (fun t=>q57 c e f t) i j k l m n
    have q2237:= fun a b c d e f g h i j k l m n o=> q65 a b e f (fun t=>q2236 b c d f t g h i j k l m n o) g j
    have q2238:= fun a b c d e f g h i j k l m n=> q2237 (fun t=>q17 t f h) a b c d e f g h i j k l m n
    have q2239:= fun a b c d e f g h i j k l m=> q2238 a b c (fun t=>q38 b c t e) d e f g h i j k l m
    have q2240:= fun a b c d e f=> q736 (fun t=>q90 t a b c) d e f
    have q2241:= fun a b c d e=> q706 a (fun t=>q75 b t c) c d e
    have q2242:= fun a b c d e f g h i j k l m=> q2239 b c d e f (fun t=>q2241 a t g h l) g h i j k l m
    have q2243:= fun a b c d e f g h i j k l=> q2242 a b c d e f g h i j (fun t=>q314 i t l) k l
    have q2244:= fun a b c d e f g h i j k l=> q440 a (fun t=>q2243 b c d e f g h i t j k l)
    have q2245:= fun a b c d e f g h i j k=> q2244 a (fun t=>q17 t f g) b c d e f g h i j k
    have q2246:= fun a b c d e f g h i j=> q2245 a b c d (fun t=>q55 c t e) e f g h i j
    have q2247:= fun a b c d e=> q706 a (fun t=>q80 t b c) b d e
    have q2248:= fun a b c d e f g h i=> q2246 a (fun t=>q30 t d) b c d e f g h i
    have q2249:= fun a b c d e f g h i=> q444 (fun t=>q2248 a t b c d e g h i) f
    have q2250:= fun a b c d e f g h i=> q611 h (fun t=>q2249 a b c d e f g t i) i
    have q2251:= fun a b c d e f g h i=> q2250 a b c d e g h (fun t=>q314 f t i) i
    have q2252:= fun a b c d e f g h=> q2251 a b c d e f (fun t=>q1759 f t h) g h
    have q2253:= fun a b c d e f g=> q2179 b (fun t=>q2252 a b c t d e f g) g
    have q2254:= fun a b c d e f=> q440 a (fun t=>q2253 a b c d t e f)
    have q2255:= fun a b c d e=> q2254 (fun t=>q2163 t a) a b c d e
    have q2256:= fun a b c d e=> q102 b (fun t=>q2033 a t c) c d e
    have q2257:= fun a b c d=> q2256 a (fun t=>q75 a t b) b c d
    have q2258:= fun a b c d=> q443 (fun t=>q118 t a b d) c
    have q2259:= fun a b c=> q2258 a b (fun t=>q360 a t c) c
    have q2260:= fun a b c d=> q448 a (fun t=>q557 a b c t d)
    have q2261:= fun a b c d e f g=> q2260 (fun t=>q2212 t a b f g) c d e
    have q2262:= fun a b c d e f g h i=> q522 (fun t=>q2261 a b t d f h i) c e g
    have q2263:= fun a b c d e f g h i j k l m=> q2262 b c h i j k l m (fun t=>q504 a d e f g j l t)
    have q2264:= fun a b c d e f g h i j k l m=> q2263 a b c d e f g h i j k (fun t=>q321 t l) m
    have q2265:= fun a b c d e f g h i j k l=> q2264 a b c (fun t=>q194 t g k) d e f g h i j k l
    have q2266:= fun a b c d e f g h i j k l m=> q2265 a b c e f g h i j (fun t=>q314 d t m) k l
    have q2267:= fun a b c d e f g h i j k l m=> q2179 a (fun t=>q2266 b t c d e f g h i j k l m) m
    have q2268:= fun a b c d e f g h i j k l=> q2267 a b c d e f g h i j k (fun t=>q2182 a t l) l
    have q2269:= fun a b c d e f g h i j k=> q516 b d f (fun t=>q2268 a b c d e f g h t i j k) i k
    have q2270:= fun a b c d e f g h i j=> q274 b e f g (fun t=>q2269 a b c d e f g t h i j) h
    have q2271:= fun a b c d e f g h i=> q2270 a (fun t=>q2255 a t b g i) b c d e f g h i
    have q2272:= fun a b c d e f g h=> q2271 a b c (fun t=>q203 c t f) d e f g h
    have q2273:= fun a b c d e f g=> q2272 a b c d (fun t=>q251 c t e g) e f g
    have q2274:= fun a b c d e f g=> q440 a (fun t=>q2273 b c t d e f g)
    have q2275:= fun a b c d e f=> q2274 (fun t=>q2163 t a) a b c d e f
    have q2276:= fun a b c d e=> q2275 a b (fun t=>q222 t c) c d e
    have q2277:= fun a b c d e=> q611 d (fun t=>q2276 a b c t e) e
    have q2278:= fun a b c d e=> q2277 a b d (fun t=>q314 c t e) e
    have q2279:= fun a b c d e=> q440 a (fun t=>q2278 b c t d e)
    have q2280:= fun a b c d=> q2279 (fun t=>q2163 t a) a b c d
    have q2281:= fun a b c d e f g=> q2203 a (fun t=>q32 b t e) c d e f g
    have q2282:= fun a b c d e f g=> q441 (fun t=>q2281 a t b c d e g) f
    have q2283:= fun a b c d e f g h=> q2282 a b c d e (fun t=>q351 t g h) f
    have q2284:= fun a b c d e f g h=> q2283 (fun t=>q17 t c d) a b c e f g h
    have q2285:= fun a b c d e f g h=> q2284 a (fun t=>q38 a b t c) c d e f g h
    have q2286:= fun a b c d e f g=> q446 (fun t=>q2285 a b t c d e f g) e
    have q2287:= fun a b c d e f g=> q301 a (fun t=>q177 b t c d) e f g
    have q2288:= fun a b c d e f g h i j=> q374 b (fun t=>q2287 a c d t e f g) f h i j
    have q2289:= fun a b c d e f g h i j k l=> q2288 a d f g h i (fun t=>q92 b c e t) j k l
    have q2290:= fun a b c d e f g h i j k=> q448 a (fun t=>q2289 a b c d e f g t h i j k)
    have q2291:= fun a b c d e f g h i j k=> q2290 a c d (fun t=>q80 b d t) e f g h i j k
    have q2292:= fun a b c d e f g h i j k=> q451 (fun t=>q2291 a b c d t e f g h i j) k
    have q2293:= fun a b c d e f g h i j k l m=> q99 a (fun t=>q2292 b c t d f g h j k l m) d e i
    have q2294:= fun a b c d e f g h i j k l=> q2293 a (fun t=>q2257 t c d h) b c d e f g h i j k l
    have q2295:= fun a b c d e f g h i j k l=> q706 a (fun t=>q2294 a t b c d e f h i j k l) b c g
    have q2296:= fun a b c d e f g h i j k=> q2295 a b c d e f g h i j k (fun t=>q2200 a b c f g h k t)
    have q2297:= fun a b c d e f g h i j=> q2296 a b c d e f g h i (fun t=>q363 t j) j
    have q2298:= fun a b c d e f g h i=> q2297 a b c d e (fun t=>q314 e t i) f g h i
    have q2299:= fun a b c d e f g h i j k=> q2298 a d e f g i j (fun t=>q2286 b c d e h t k) k
    have q2300:= fun a b c d e f g h i j k=> q444 (fun t=>q2299 a t b c d e f h i j k) g
    have q2301:= fun a b c d e f g h i j=> q2300 a b c d e f (fun t=>q1759 f t j) g h i j
    have q2302:= fun a b c d e f g h i j k=> q291 (fun t=>q2301 a b c d t e f h i k) g j
    have q2303:= fun a b c d e f g h i j=> q293 g (fun t=>q2302 a b c d e f g t h i j) i
    have q2304:= fun a b c d e f g h i=> q2303 a b c d e f g h (fun t=>q363 t i) i
    have q2305:= fun a b c d e f g h=> q2304 a b c d e f (fun t=>q314 e t h) g h
    have q2306:= fun a b c d e f g h=> q2305 (fun t=>q17 t b c) a c d e f g h
    have q2307:= fun a b c d e f g=> q446 (fun t=>q2306 a t b c d e f g) e
    have q2308:= fun a b c d e f=> q2307 a b c d (fun t=>q2280 a c t f) e f
    have q2309:= fun a b c d e=> q2308 a b c d (fun t=>q2182 a t e) e
    have q2310:= fun a b c d=> q2179 a (fun t=>q2309 a t b c d) d
    have q2311:= fun a b c d=> q440 a (fun t=>q2310 b c t d)
    have q2312:= fun a b c=> q2311 (fun t=>q2163 t a) a b c
    have q2313:= fun a b c d e=> q446 (fun t=>q787 a b c t d e) e
    have q2314:= fun a b c d e f=> q2313 a c (fun t=>q55 b t d) e f
    have q2315:= fun a b c d e f g h i j=> q608 b c f g (fun t=>q465 a c d e f t i) h j
    have q2316:= fun a b c d e f g h i j=> q2315 a b c d e f g (fun t=>q249 d f t h) i j
    have q2317:= fun a b c d e f g h i=> q2316 a b (fun t=>q153 t c e) c d e f g h i
    have q2318:= fun a b c d e f g h=> q441 b (fun t=>q2317 a b c d t e f g h)
    have q2319:= fun a b c d e f g=> q2318 a b c (fun t=>q203 c t e) d e f g
    have q2320:= fun a b c d e f=> q440 a (fun t=>q2319 a b t c d e f)
    have q2321:= fun a b c d e f g=> q2320 a (fun t=>q109 t b c) d e f g
    have q2322:= fun a b c d e=> q450 (fun t=>q2214 a b t c d) e
    have q2323:= fun a b c d=> q448 a (fun t=>q506 a b t c d)
    have q2324:= fun a b c d e f=> q301 a (fun t=>q174 t b c d) d e f
    have q2325:= fun a b c d e=> q448 a (fun t=>q2324 a b c t d e)
    have q2326:= fun a b c d e f g=> q2325 a e f g (fun t=>q92 b c d t)
    have q2327:= fun a b c d e=> q97 (fun t=>q17 t a c) b c d e
    have q2328:= fun a b c d=> q449 (fun t=>q2327 a b t c d) d
    have q2329:= fun a b c d e=> q450 (fun t=>q2215 a b t c d) e
    have q2330:= fun a b c d=> q449 (fun t=>q2329 a t b c d) c
    have q2331:= fun a b c d=> q2330 a b (fun t=>q322 c t) d
    have q2332:= fun a b c d e=> q484 a b c (fun t=>q387 t e) d
    have q2333:= fun a b c d e=> q2332 a (fun t=>q203 b t d) c d e
    have q2334:= fun a b c d e=> q440 a (fun t=>q2333 b t c d e)
    have q2335:= fun a b c d=> q448 a (fun t=>q300 a b t c d)
    have q2336:= fun a b c d e f=> q2335 b e f (fun t=>q131 a c d t)
    have q2337:= fun a b c d e f g h i j=> q2336 a (fun t=>q501 a b t c d f g j) e f h i
    have q2338:= fun a b c d e f g h i j=> q137 b c e (fun t=>q2337 a b d e t f g h i j) f g j
    have q2339:= fun a b c d e f g h i=> q450 (fun t=>q2338 a b c d e t f g h i) i
    have q2340:= fun a b c d e f g h i j=> q2339 b c d e (fun t=>q109 a t f) g h i j
    have q2341:= fun a b c d e f g h i j=> q441 (fun t=>q2340 t a b c d e f g i j) h
    have q2342:= fun a b c d e f g h i j k l=> q2341 a b c d e f (fun t=>q177 g t h j) i k l
    have q2343:= fun a b c d e f g h i j k l=> q2342 a b c d e f g h (fun t=>q249 h t i j) i k l
    have q2344:= fun a b c d e f g h i j k l m n=> q2334 a d (fun t=>q2343 b c e f g h i j t k l n) k m
    have q2345:= fun a b c d e f g h i j k l m=> q2344 a b c (fun t=>q2331 t g l m) d e f g h i j k l m
    have q2346:= fun a b c d e f g h i j k l=> q2345 a b c (fun t=>q80 t d e) d e f g h i j k l
    have q2347:= fun a b c d e f g h i j k l=> q291 (fun t=>q2346 a b c d e f t g h i j l) i k
    have q2348:= fun a b c d e f g h i j k l=> q2347 a b (fun t=>q2183 a b t d g i) c d e f h i j k l
    have q2349:= fun a b c d e f g h i j k=> q450 (fun t=>q2348 a b c t d e f g h i j k) k
    have q2350:= fun a b c d e f g h i j=> q2349 a b c d e f g h i j (fun t=>q2312 b d t)
    have q2351:= fun a b c d e f g h i=> q2350 a b c d e (fun t=>q203 e t f) f g h i
    have q2352:= fun a b c d e f g h=> q440 a (fun t=>q2351 a b c d t e f g h)
    have q2353:= fun a b c d e f g=> q2352 (fun t=>q2163 t a) a b c d e f g
    have q2354:= fun a b c d e f=> q2353 a b c d e f (fun t=>q296 f t)
    have q2355:= fun a b c d e f=> q449 (fun t=>q2354 a t b c d e) f
    have q2356:= fun a b c d e=> q2355 a b c d e (fun t=>q322 e t)
    have q2357:= fun a b c d=> q448 (fun t=>q2257 t a b d) c
    have q2358:= fun a b c d e=> q2357 a b (fun t=>q308 c t d) e
    have q2359:= fun a b c d e f g=> q2356 a c e (fun t=>q2358 b c d t g) f
    have q2360:= fun a b c d e f=> q449 (fun t=>q2359 a t b c d e f) f
    have q2361:= fun a b c d e=> q2360 a b c d e (fun t=>q322 e t)
    have q2362:= fun a b c d e=> q440 a (fun t=>q2361 b c t d e)
    have q2363:= fun a b c d=> q2362 (fun t=>q2163 t a) a b c d
    have q2364:= fun a b c d=> q448 a (fun t=>q302 a t b c d)
    have q2365:= fun a b c d e=> q2247 (fun t=>q17 t a b) b c d e
    have q2366:= fun a b c d e=> q449 (fun t=>q2365 a t b c d) e
    have q2367:= fun a b c d=> q2366 a b c d (fun t=>q322 d t)
    have q2368:= fun a b c d=> q446 (fun t=>q2367 t a b d) c
    have q2369:= fun a b c d=> q2368 b c (fun t=>q2363 a c t d) d
    have q2370:= fun a b c d=> q450 (fun t=>q2369 a t b c) d
    have q2371:= fun a b c=> q2370 a b c (fun t=>q2312 a b t)
    have q2372:= fun a b c=> q449 a (fun t=>q498 a b c t)
    have q2373:= fun a b c d e f g=> q2321 a b c d e f (fun t=>q942 b t g)
    have q2374:= fun a b c d e f g h i j=> q2213 b c (fun t=>q2373 a t e g h i j) d f j
    have q2375:= fun a b c d e f g h i=> q450 (fun t=>q2374 a b c d t e f g h i) i
    have q2376:= fun a b c d e f=> q536 a c (fun t=>q2033 b t d) d e f
    have q2377:= fun a b c d e=> q449 (fun t=>q2376 a b c t d e) e
    have q2378:= fun a b c d e=> q448 (fun t=>q2377 a t b c e) d
    have q2379:= fun a b c d e f=> q2378 a b c e (fun t=>q311 d f t)
    have q2380:= fun a b c d e=> q2379 a b c d (fun t=>q308 d t e) e
    have q2381:= fun a b c d=> q2380 a (fun t=>q316 t c d) b c d
    have q2382:= fun a b c d=> q440 a (fun t=>q2381 b c t d)
    have q2383:= fun a b c d=> q2382 (fun t=>q2163 t a) b c d
    have q2384:= fun a b c d=> q2372 a (fun t=>q204 b t d) c
    have q2385:= fun a b c=> q449 a (fun t=>q2384 a b c t)
    have q2386:= fun a b c d e f g h=> q2180 a b c e g (fun t=>q177 d e f t) h
    have q2387:= fun a b c d e f g h=> q2386 a b (fun t=>q153 t e f) c d e g h
    have q2388:= fun a b c d e f g h i j k=> q300 c (fun t=>q2387 a b d t e f g j) h i k
    have q2389:= fun a b c d e f g h i j=> q441 a (fun t=>q2388 a b c d e t f g h i j)
    have q2390:= fun a b c d e f g h i=> q448 c (fun t=>q2389 a b c d e f t g h i)
    have q2391:= fun a b c d e f g h i j=> q2390 (fun t=>q109 t c d) a b e f g h i j
    have q2392:= fun a b c d e f g h i j=> q2391 a b c d e f g h (fun t=>q942 c t j) i
    have q2393:= fun a b c d e f g h i j=> q2392 a b c e f g h i (fun t=>q131 a d e t) j
    have q2394:= fun a b c d e f g h i=> q2393 a (fun t=>q130 a t c d) b c d e f g h i
    have q2395:= fun a b c d e f g h i j k l=> q136 b c (fun t=>q2394 a t e f h i j k l) d f g l
    have q2396:= fun a b c d e f g h i j k=> q139 b c d (fun t=>q2395 a b c d t e f g h i j k) e f k
    have q2397:= fun a b c d e f g h i j=> q450 (fun t=>q2396 a b c d t e f g h i j) j
    have q2398:= fun a b c d e f g h i j k=> q2397 a b (fun t=>q80 t c e) d f g h i j k
    have q2399:= fun a b c d e f g h i j=> q2385 (fun t=>q2398 a b t c d e f g h i j) g i
    have q2400:= fun a b c d e f g h i j=> q292 (fun t=>q2399 a b c d e t f g h j) h i
    have q2401:= fun a b c d e f g h i=> q2400 a b (fun t=>q796 t g h) c d e f g h i
    have q2402:= fun a b c d e f g h=> q2401 a b c d e (fun t=>q474 t f g) f g h
    have q2403:= fun a b c d e f g h=> q2402 a b d e f (fun t=>q2383 a c e t) g h
    have q2404:= fun a b c d e f g=> q2403 a (fun t=>q42 a t b c) b c d e f g
    have q2405:= fun a b c d e f g=> q440 a (fun t=>q2404 b c d e t f g)
    have q2406:= fun a b c d e f=> q2405 (fun t=>q2163 t a) a b c d e f
    have q2407:= fun a b c d e=> q450 (fun t=>q2406 a b t c d e) e
    have q2408:= fun a b c d=> q2407 a b c d (fun t=>q2312 a c t)
    have q2409:= fun a b c=> q2408 a b c (fun t=>q2371 a c t)
    have q2410:= fun a b c d e f=> q2144 a (fun t=>q18 t b c) b d e f
    have q2411:= fun a b c d e=> q2410 (fun t=>q3 t a) a b c d e
    have q2412:= fun a b c d e=> q441 (fun t=>q2410 a t b c d e) e
    have q2413:= fun a b c d e f=> q2412 a c d (fun t=>q109 b t e) f
    have q2414:= fun a b c d e=> q484 a b c (fun t=>q385 t e) d
    have q2415:= fun a b c d e f g h i=> q2385 (fun t=>q2375 a b t c d f g h i) e h
    have q2416:= fun a b c d e f g h i=> q2415 a b (fun t=>q796 t g h) c d e f g i
    have q2417:= fun a b c d e f g h i j k=> q2416 a (fun t=>q2183 a b t c f i) d e g h i j k
    have q2418:= fun a b c d e f g h i j=> q450 (fun t=>q2417 a b t c d e f g h i j) j
    have q2419:= fun a b c d e f g h i=> q2418 a b c d e f g h i (fun t=>q2312 b c t)
    have q2420:= fun a b c d e f g h=> q2419 a b c d e f g h (fun t=>q2371 b c t)
    have q2421:= fun a b c d e f g=> q2420 a b c d e (fun t=>q222 t f) f g
    have q2422:= fun a b c d e f=> q2421 a b c d (fun t=>q203 d t e) e f
    have q2423:= fun a b c d e f=> q446 c (fun t=>q2422 a b d e t f)
    have q2424:= fun a b c d e=> q2423 a b (fun t=>q2409 b t c) c d e
    have q2425:= fun a b c d=> q440 a (fun t=>q2424 a b c t d)
    have q2426:= fun a b c=> q2425 (fun t=>q2163 t a) a b c
    have q2427:= fun a b c d e f g h=> q139 (fun t=>q40 a b t f) c d e f g h
    have q2428:= fun a b c d e f g h=> q444 (fun t=>q2427 t a b c d e f h) g
    have q2429:= fun a b c d e f g h=> q2428 a b c d e f (fun t=>q365 t g) h
    have q2430:= fun a b c d e f g=> q2429 a b (fun t=>q1002 t d f) c d e f g
    have q2431:= fun a b c d e f g=> q2430 a c (fun t=>q130 a b t d) d e f g
    have q2432:= fun a b c d e f g h=> q290 f g (fun t=>q2431 a b c d e t h)
    have q2433:= fun a b c d e f g h=> q448 (fun t=>q2432 a t b c d e g h) f
    have q2434:= fun a b c d e f g h i=> q2433 a b c d (fun t=>q171 t e g) f h i
    have q2435:= fun a b c d e f g h=> q2434 a b c d e (fun t=>q308 e t f) f g h
    have q2436:= fun a b c d e f g=> q2435 a (fun t=>q316 t d e) b c d e f g
    have q2437:= fun a b c d e f=> q2426 a c (fun t=>q2436 a b c d t e f)
    have q2438:= fun a b c d e=> q2437 a b c d (fun t=>q2371 a c t) e
    have q2439:= fun a b c d=> q450 (fun t=>q2438 a t b c d) d
    have q2440:= fun a b c=> q2439 a b c (fun t=>q2312 a b t)
    have q2441:= fun a b c=> q440 a (fun t=>q2440 b c t)
    have q2442:= fun a b=> q2441 (fun t=>q2163 t a) a b
    have q2443:= fun a b c d e=> q1788 a b c (fun t=>q75 c t d) d e
    have q2444:= fun a b c d e=> q448 (fun t=>q2443 a b t c e) d
    have q2445:= fun a b c d e f g=> q2444 a b c (fun t=>q368 t e f g) d
    have q2446:= fun a b c d e f g h i j=> q376 d e f h (fun t=>q2445 a b c g t i j) i
    have q2447:= fun a b c d e f g h i=> q2446 (fun t=>q17 t a b) a b c d e f g h i
    have q2448:= fun a b c d e f g=> q2323 (fun t=>q2443 a b t c f) d e g
    have q2449:= fun a b c d e f g h i=> q2448 a b c (fun t=>q177 d t e f) g h i
    have q2450:= fun a b c d e f g h i j k=> q2447 b c d (fun t=>q2449 a b c e f t g h k) g h i j k
    have q2451:= fun a b c d e f g h i j k=> q451 e (fun t=>q2450 a b c d f g h i j k t)
    have q2452:= fun a b c d e f g h i j k=> q2451 a b c d (fun t=>q148 b c t e) f g h i j k
    have q2453:= fun a b c d e f g h i j=> q2452 a b c (fun t=>q151 b c t d) d e f g h i j
    have q2454:= fun a b c d e f g h i=> q2453 (fun t=>q17 t a b) a b c d e f g h i
    have q2455:= fun a b c d e f g h=> q291 (fun t=>q2454 a b c t d e f g h) e g
    have q2456:= fun a b c d e f g=> q2385 (fun t=>q2455 a t b c d e f g) c d
    have q2457:= fun a b c d e f=> q2456 a b c d (fun t=>q1897 d t f) e f
    have q2458:= fun a b c d e=> q2457 a b c d (fun t=>q363 t e) e
    have q2459:= fun a b c d e=> q2442 a (fun t=>q2458 b t c d e)
    have q2460:= fun a b c d e=> q440 a (fun t=>q2459 b c t d e)
    have q2461:= fun a b c d=> q2460 (fun t=>q2163 t a) a b c d
    have q2462:= fun a b c d e f=> q274 a b c d (fun t=>q387 t f) e
    have q2463:= fun a b c d e f g=> q2462 a c d (fun t=>q251 b t e g) e f
    have q2464:= fun a b c d e f=> q2463 a b (fun t=>q203 b t d) c d e f
    have q2465:= fun a b c d e=> q2464 a b (fun t=>q222 t c) c d e
    have q2466:= fun a b c d=> q446 a (fun t=>q2465 a b t c d)
    have q2467:= fun a b c d e=> q2466 (fun t=>q2461 a t c e) b d e
    have q2468:= fun a b c d e=> q440 a (fun t=>q2467 b t c d e)
    have q2469:= fun a b c d=> q2468 (fun t=>q2163 t a) a b c d
    have q2470:= fun a b c d e=> q2385 (fun t=>q151 a t b c) d e
    have q2471:= fun a b c d e=> q2413 (fun t=>q3 t a) a b c d e
    have q2472:= fun a b c d=> q441 (fun t=>q2471 t a b c d) d
    have q2473:= fun a b c d e f=> q2472 a b c (fun t=>q249 d t e f)
    have q2474:= fun a b c d e f g h i j k=> q504 c f g h (fun t=>q2473 a b d e t i) i j k
    have q2475:= fun a b c d e f g h i j k=> q444 (fun t=>q2474 t a b c d e f g i j k) h
    have q2476:= fun a b c d e f g h i j k=> q451 d (fun t=>q2475 a b c e f g h i j k t)
    have q2477:= fun a b c d e f g h i j k=> q2476 a b c d f g h i (fun t=>q167 e f t) j k
    have q2478:= fun a b c d e f g h i j k l=> q2477 a b d (fun t=>q145 c d t e) f g h i j k l
    have q2479:= fun a b c d e f g h i j k l m=> q291 (fun t=>q2478 a b c d e t f g h i j l) k m
    have q2480:= fun a b c d e f g h i j k l=> q2385 (fun t=>q2479 a b t c d e f g h i j k l) e j
    have q2481:= fun a b c d e f g h i j k l=> q2480 a b c d e (fun t=>q324 t k) f g h i j l
    have q2482:= fun a b c d e f g h i j k=> q2481 a b c d e f g h i (fun t=>q321 t j) j k
    have q2483:= fun a b c d e f g h i j=> q2482 a b c d e f g h i j (fun t=>q296 j t)
    have q2484:= fun a b c d e f g h i j k=> q2483 (fun t=>q2183 a b t d g j) c d e f g h i j k
    have q2485:= fun a b c d e f g h i j=> q2484 a b c d e f (fun t=>q203 f t h) g h i j
    have q2486:= fun a b c d e f g h i=> q2485 a b c d e f (fun t=>q222 t g) g h i
    have q2487:= fun a b c d e f g h=> q446 c (fun t=>q2486 a b c d e f t g h)
    have q2488:= fun a b c d e f g=> q2487 a b (fun t=>q2470 t c d e f) c d e f g
    have q2489:= fun a b c d e f g=> q450 (fun t=>q2488 a b t c d e f) g
    have q2490:= fun a b c d e f=> q2489 a b c d e f (fun t=>q2469 b e f t)
    have q2491:= fun a b c d e=> q2442 b (fun t=>q2490 a b t c d e)
    have q2492:= fun a b c d=> q440 a (fun t=>q2491 a b t c d)
    have q2493:= fun a b c=> q2492 (fun t=>q2163 t a) a b c
    have q2494:= fun a b c d e=> q457 a b (fun t=>q287 t e) c d e
    have q2495:= fun a b c d=> q449 a (fun t=>q2494 a b c d t)
    have q2496:= fun a b c d e f g=> q349 a b c e (fun t=>q327 d t f g) f
    have q2497:= fun a b c d e f=> q2496 a (fun t=>q287 t e) b c d e f
    have q2498:= fun a b c d e=> q2414 a (fun t=>q203 b t d) c d e
    have q2499:= fun a b c d=> q446 a (fun t=>q2498 a b c t d)
    have q2500:= fun a b c d=> q440 a (fun t=>q2499 b t c d)
    have q2501:= fun a b c d e f g h=> q138 b d e f (fun t=>q130 a c t g) g h
    have q2502:= fun a b c d e f g h=> q2501 b c d e (fun t=>q109 a t g) f g h
    have q2503:= fun a b c d e f g h i j=> q2323 (fun t=>q2502 a b c t d e f i) g h j
    have q2504:= fun a b c d e f g h i j=> q441 (fun t=>q2503 t a b c d e f h i j) g
    have q2505:= fun a b c d e f g h i j k l=> q2504 a b c d e (fun t=>q177 f t g i) h j k l
    have q2506:= fun a b c d e f g h i j k l=> q2505 a b c d e f g (fun t=>q249 g t h i) h j k l
    have q2507:= fun a b c d e f g h i j k l m n=> q2500 a d (fun t=>q2506 b c e f g h i t j k m n) l
    have q2508:= fun a b c d e f g h i j k l m n=> q451 h (fun t=>q2507 a b c d e f g i j k l m n t)
    have q2509:= fun a b c d e f g h i j k l m n o=> q2508 a b c d e g h (fun t=>q145 f h t i) j k l m n o
    have q2510:= fun a b c d e f g h i j k l m n=> q2509 a b c d (fun t=>q86 t e g h) e f g h i j k l m n
    have q2511:= fun a b c d e f g h i j k l m=> q446 d (fun t=>q2510 a b c d e f g h i j t k l m)
    have q2512:= fun a b c d e f g h i j k l=> q2385 (fun t=>q2511 a b c d t e f g h i j k l) i j
    have q2513:= fun a b c d e f g h i j k l=> q2512 a c (fun t=>q40 b c t f) d e f g h i j k l
    have q2514:= fun a b c d e f g h i j k=> q2513 a b c (fun t=>q2470 t e f h i) d e f g h i j k
    have q2515:= fun a b c d e f g h i j k=> q2514 a b c (fun t=>q796 t h i) d e f g h j k
    have q2516:= fun a b c d e f g h i j=> q450 (fun t=>q2515 a b c t d e f g h i j) j
    have q2517:= fun a b c d e f g h i=> q2516 a b c d e f g h i (fun t=>q363 i t)
    have q2518:= fun a b c d e f g h i=> q444 (fun t=>q2517 a t b c d e g h i) f
    have q2519:= fun a b c d e f g h=> q292 (fun t=>q2518 a b c t d e f g h) f g
    have q2520:= fun a b c d e f g=> q293 f g (fun t=>q2519 a b c d e f g t)
    have q2521:= fun a b c d e f=> q2520 a b c d (fun t=>q474 t e f) e f
    have q2522:= fun a b c d e=> q2521 a b c d e (fun t=>q2493 b e t)
    have q2523:= fun a b c d=> q440 a (fun t=>q2522 a b c t d)
    have q2524:= fun a b c=> q2523 (fun t=>q2163 t a) a b c
    have q2525:= fun a b=> q2442 a (fun t=>q2524 a t b)
    have q2526:= fun a b c d=> q444 (fun t=>q2472 t a b c) d
    have q2527:= fun a b c d e f=> q2526 a b (fun t=>q249 c t e f) d
    have q2528:= fun a b c d e=> q2527 a b c (fun t=>q246 c t d e) d e
    have q2529:= fun a b c d=> q2528 (fun t=>q252 t b c d) a b c d
    have q2530:= fun a b c d e f g h i=> q504 a d e f (fun t=>q2529 b c t g) g h i
    have q2531:= fun a b c d e f g h i=> q2530 a b c (fun t=>q324 t h) d e f g i
    have q2532:= fun a b c d e f g h=> q2531 a b c d e f (fun t=>q321 t g) g h
    have q2533:= fun a b c d e f g h=> q450 (fun t=>q2532 a t b c d e f h) g
    have q2534:= fun a b c d e f g h=> q451 b (fun t=>q2533 a c d e f g h t)
    have q2535:= fun a b c d e f g=> q2534 a b c (fun t=>q203 c t e) d e f g
    have q2536:= fun a b c d e f=> q446 a (fun t=>q2535 a b c d t e f)
    have q2537:= fun a b c d e f g=> q138 b c (fun t=>q109 a t f) d e f g
    have q2538:= fun a b c d e f g=> q441 (fun t=>q2537 t a b c d e g) f
    have q2539:= fun a b c d e f g h i=> q2538 a b c d e (fun t=>q249 f t g h) i
    have q2540:= fun a b c d e f g h i j k=> q2500 a c (fun t=>q2539 b d e f g h t i k) j
    have q2541:= fun a b c d e f g h i j k l=> q2540 a (fun t=>q40 b c t h) d e f g h i j k l
    have q2542:= fun a b c d e f g h i j k l=> q444 (fun t=>q2541 a t b c d e f g h j k l) i
    have q2543:= fun a b c d e f g h i j k=> q2542 a b c d e f g h (fun t=>q365 t j) i j k
    have q2544:= fun a b c d e f g h i j=> q2543 a b c d (fun t=>q1002 t f i) e f g h i j
    have q2545:= fun a b c d e f g h i j k=> q290 g j (fun t=>q2544 a b c d e f h i t k)
    have q2546:= fun a b c d e f g h i j k l=> q2545 a b c d e f h i k (fun t=>q2536 c g i j t l) l
    have q2547:= fun a b c d e f g h i j k=> q2546 a b c d e f g h i (fun t=>q222 t j) j k
    have q2548:= fun a b c d e f g h i j=> q446 c (fun t=>q2547 a b c d e f g h i t j)
    have q2549:= fun a b c d e f g h i j k=> q2548 a b c d f g (fun t=>q145 e g t h) i j k
    have q2550:= fun a b c d e f g h i j=> q2549 a b (fun t=>q151 t d f g) c d e f g h i j
    have q2551:= fun a b c d e f g h i j=> q2550 a b d e (fun t=>q130 b c t f) f g h i j
    have q2552:= fun a b c d e f g h i j=> q449 (fun t=>q2551 a b c d t e f g h j) i
    have q2553:= fun a b c d e f g h i j=> q448 (fun t=>q2552 a b t c d e f g i j) h
    have q2554:= fun a b c d e f g h i=> q450 (fun t=>q2553 a b c t d e f g h i) i
    have q2555:= fun a b c d e f g h i=> q2554 a b c d (fun t=>q171 t e g) e f h i
    have q2556:= fun a b c d e f g h=> q2555 a b c d e f g (fun t=>q311 e g t) h
    have q2557:= fun a b c d e f g=> q2556 a b c d e (fun t=>q308 e t f) f g
    have q2558:= fun a b c d e f=> q2557 a b (fun t=>q316 t d e) c d e f
    have q2559:= fun a b c d e=> q2558 a b c d e (fun t=>q314 d e t)
    have q2560:= fun a b c d=> q2525 b (fun t=>q2559 a b c d t)
    have q2561:= fun a b c=> q2442 b (fun t=>q2560 a b t c)
    have q2562:= fun a b=> q440 a (fun t=>q2561 a b t)
    have q2563:= fun a=> q2562 (fun t=>q2163 t a) a
    have q2564:= fun a b c d e f=> q2323 a (fun t=>q174 t b c d) e f
    have q2565:= fun a b c d e=> q448 a (fun t=>q2564 a b c t d e)
    have q2566:= fun a b c d e f=> q300 a (fun t=>q174 t b c d) d e f
    have q2567:= fun a b c d e f=> q2566 a b c d e (fun t=>q370 c d t f)
    have q2568:= fun a b c d e=> q448 a (fun t=>q2567 a b c t d e)
    have q2569:= fun a b c d e f g h=> q275 a b d f (fun t=>q229 c e t h) g
    have q2570:= fun a b c d e f g h i j k=> q375 b g i j (fun t=>q2569 a c d e f g h t) k
    have q2571:= fun a b c d e=> q522 (fun t=>q267 t a c d) b d e
    have q2572:= fun a b c d e=> q2571 a b c d (fun t=>q321 t e)
    have q2573:= fun a b c d e f g h=> q274 a b c e (fun t=>q2572 d t f g h) g
    have q2574:= fun a b c d e f g=> q275 a b c e (fun t=>q2573 a b c d e t f g) f
    have q2575:= fun a b c d e f g=> q376 a c d e (fun t=>q369 b t f g) f
    have q2576:= fun a b c d e f=> q2575 a b c d (fun t=>q363 t e) e f
    have q2577:= fun a b c d e f g h=> q448 b (fun t=>q475 a c d e f g t h)
    have q2578:= fun a b c d e f g h i=> q2577 (fun t=>q84 t b c) a d e f g h i
    have q2579:= fun a b c d e f g h=> q2578 (fun t=>q78 t a b) a b c d e f g h
    have q2580:= fun a b c d e=> q448 a (fun t=>q2566 a b c t d e)
    have q2581:= fun a b c d e f g=> q2580 a e f g (fun t=>q129 b c d t)
    have q2582:= fun a b c d e=> q448 (fun t=>q540 t a b c d) e
    have q2583:= fun a b c d e f g h=> q2582 b c f g (fun t=>q632 a d e t h)
    have q2584:= fun a b c d e f g h i j k l=> q140 a c d (fun t=>q2583 b t e g h i j k) e f l
    have q2585:= fun a b c d e f g h i j k l m n o=> q275 a h i j (fun t=>q2584 b c d e f g k l t m n o) m
    have q2586:= fun a b c d e f g h i j k l m n=> q2585 a b c d e f g h i j (fun t=>q514 a h i j t l) k l m n
    have q2587:= fun a b c d e f g h i j k l m=> q274 a h i j (fun t=>q2586 a b c d e f g h i j t k l m) k
    have q2588:= fun a b c d e f g h i j k l m n o p=> q2587 a (fun t=>q2579 t e g h i k l n) b c d e f i j l m o p
    have q2589:= fun a b c d e f g h i j k l m n o p=> q2588 a b c d e f g h i (fun t=>q164 t m) j k l n o p
    have q2590:= fun a b c d e f g h i j k l m n o=> q2589 a b c d e f (fun t=>q162 t l) g h i j k l m n o
    have q2591:= fun a b c d e f g h i j k l m n o=> q345 b h (fun t=>q2590 a b c d e f g h i j k t l m o) l m n
    have q2592:= fun a b c d e f g h i j k l m n=> q450 (fun t=>q2591 a b c d t e f g h i j k l m n) n
    have q2593:= fun a b c d e f g h i j k l m=> q2592 a b c d e f (fun t=>q204 f t l) g h i j k l m
    have q2594:= fun a b c d e f g h i j k l=> q2593 a b c d e f g (fun t=>q239 f g t h) h i j k l
    have q2595:= fun a b c d e f g h i j k=> q446 a (fun t=>q2594 a b c d e f g t h i j k)
    have q2596:= fun a b c d e f g h i j k=> q445 a (fun t=>q2595 b c d e f g t h i j k)
    have q2597:= fun a b c d e f g h i j=> q2596 (fun t=>q2563 t) a b c d e f g h i j
    have q2598:= fun a b c d e f g h i=> q2597 a b c (fun t=>q796 t f g) d e f g h i
    have q2599:= fun a b c d e f g h=> q275 a d e f (fun t=>q2582 b c t g h) g
    have q2600:= fun a b c d e f g h i j k l=> q2599 b c d f h j k (fun t=>q467 a e f g i t l)
    have q2601:= fun a b c d e f g h i j k=> q2600 a b c d e f g (fun t=>q220 g t j) h i j k
    have q2602:= fun a b c d e f g h i j k=> q441 b (fun t=>q2601 a c d e f g t h i j k)
    have q2603:= fun a b c d e f g h i j k l=> q2602 (fun t=>q50 t b c f) a d e f g h i j k l
    have q2604:= fun a b c d e f g h i j k=> q2603 (fun t=>q49 t a b e) a b c d e f g h i j k
    have q2605:= fun a b c d e f g h i j k l m n o=> q140 d e f (fun t=>q2604 a b c t g i j k l m n) g h o
    have q2606:= fun a b c d e f g h i j k l m n=> q136 (fun t=>q2605 a t b c d e f g h i j k l m n) c d e f g n
    have q2607:= fun a b c d e f g h i j k l m n=> q2606 a b (fun t=>q80 t c f) d e f g h i j k l m n
    have q2608:= fun a b c d e f g h i j k l m n o=> q2598 b (fun t=>q2607 a b t c d e f g h i j k l o) c f g l m n o
    have q2609:= fun a b c d e f g h i j k l m n=> q450 (fun t=>q2608 a b c d t e f g h i j k l m n) n
    have q2610:= fun a b c d e f g h i j k l m=> q2609 a b c d e f (fun t=>q204 f t l) g h i j k l m
    have q2611:= fun a b c d e f g h i j k l=> q2610 a b c d e f g (fun t=>q239 f g t h) h i j k l
    have q2612:= fun a b c d e f g h i j k=> q446 b (fun t=>q2611 a b c d e f g t h i j k)
    have q2613:= fun a b c d e f g h i j k=> q445 b (fun t=>q2612 a c d e f g t h i j k)
    have q2614:= fun a b c d e f g h i j=> q2613 a (fun t=>q2563 t) b c d e f g h i j
    have q2615:= fun a b c d e f g h i=> q2614 a b c (fun t=>q796 t f g) d e f g h i
    have q2616:= fun a b c d e f g h i=> q444 (fun t=>q2615 t a b c d f g h i) e
    have q2617:= fun a b c d e f g h=> q2616 a b c d (fun t=>q474 t e f) e f g h
    have q2618:= fun a b c d e f g=> q375 a c e f (fun t=>q370 b d t g) g
    have q2619:= fun a b c d e f g=> q448 a (fun t=>q2618 b c d t e f g)
    have q2620:= fun a b c d=> q440 (fun t=>q1344 t a b c d) a
    have q2621:= fun a b c d e f g h i=> q2195 a b c d f g h (fun t=>q370 e f t i)
    have q2622:= fun a b c d e f g h=> q448 b (fun t=>q2621 a b c d e t f g h)
    have q2623:= fun a b c d e f g h i=> q2622 b (fun t=>q77 a t c d) d e f g h i
    have q2624:= fun a b c d e f g h i=> q97 b (fun t=>q2623 a b t c d e f g i) c d h
    have q2625:= fun a b c d e f g h=> q2624 a (fun t=>q16 a t b) b c d e f g h
    have q2626:= fun a b c d e f g=> q449 (fun t=>q2625 a t b c d e f g) f
    have q2627:= fun a b c d e f g=> q445 b (fun t=>q2626 a c t d e f g)
    have q2628:= fun a b c d e f=> q2627 a (fun t=>q2563 t) b c d e f
    have q2629:= fun a b c d e f g=> q440 (fun t=>q2626 t a c d e f g) b
    have q2630:= fun a b c d e f g h i j k l=> q216 a (fun t=>q487 b c d t e h i j k) e f g j l
    have q2631:= fun a b c d e f=> q440 (fun t=>q2628 t a c d e f) b
    have q2632:= fun a b c d e=> q2620 b (fun t=>q193 a t e) c d
    have q2633:= fun a b c d=> q789 (fun t=>q2632 t a b c d) c
    have q2634:= fun a b c d=> q449 (fun t=>q707 a b t c d) d
    have q2635:= fun a b c d e=> q2634 a b c (fun t=>q310 d t e)
    have q2636:= fun a b c d e=> q440 (fun t=>q2635 t a b d e) c
    have q2637:= fun a b c d=> q2636 a b (fun t=>q314 t c d) c d
    have q2638:= fun a b c=> q2637 (fun t=>q315 t b c) a b c
    have q2639:= fun a b c d e f g=> q377 a c d e (fun t=>q369 b t f g) f
    have q2640:= fun a b c d e f g h=> q1985 a b c d (fun t=>q1645 b d t e f g) e f h
    have q2641:= fun a b c d e f g=> q440 (fun t=>q2640 t a b c d e f g) b
    have q2642:= fun a b c d e f=> q97 a (fun t=>q315 t d f) b c e
    have q2643:= fun a b c d e f g=> q451 (fun t=>q553 a b c d e t f) g
    have q2644:= fun a b c d e f g=> q136 a b c (fun t=>q1002 t d f) d e g
    have q2645:= fun a b c d e=> q2634 a b c (fun t=>q294 d e t)
    have q2646:= fun a b c d e f=> q488 a (fun t=>q220 b t e) c d e f
    have q2647:= fun a b c d e f=> q441 a (fun t=>q2646 b t c d e f)
    have q2648:= fun a b c d e f=> q444 b (fun t=>q2647 a c t d e f)
    have q2649:= fun a b c d e f g h=> q2648 (fun t=>q54 a t c e) b d f g h
    have q2650:= fun a b c d e f g=> q2649 a (fun t=>q50 a t b d) b c d e f g
    have q2651:= fun a b c d e f g=> q2650 a b c d (fun t=>q241 b e t f) f g
    have q2652:= fun a b c d e f=> q446 c (fun t=>q2651 a b c d e t f)
    have q2653:= fun a b c d e f g h i=> q1985 a b c d (fun t=>q262 t f h) e g i
    have q2654:= fun a b=> q1897 (fun t=>q310 t a b) a b
    have q2655:= fun a b c d e f=> q508 a b c d (fun t=>q320 t e f)
    have q2656:= fun a b c d e=> q2655 (fun t=>q323 t d e) a b c d e
    have q2657:= fun a b c d e=> q445 a (fun t=>q2656 t b c d e)
    have q2658:= fun a b c d=> q2657 (fun t=>q2563 t) a b c d
    have q2659:= fun a b c d e f g h i=> q2495 (fun t=>q2211 a t b c d e i) f g h
    have q2660:= fun a b c d e f g h=> q2659 a b (fun t=>q796 t f g) c d e f g h
    have q2661:= fun a b c d e f g h i=> q2660 (fun t=>q48 a t b d) c d e f g h i
    have q2662:= fun a b c d e f g h i=> q444 (fun t=>q2661 t a b c d e g h i) f
    have q2663:= fun a b c d e f g h=> q2662 a b c d e (fun t=>q474 t f g) f g h
    have q2664:= fun a b c d e f g h=> q2663 a b c d e f (fun t=>q322 t g) h
    have q2665:= fun a b c d e f g=> q450 (fun t=>q2664 a b t c d e f g) g
    have q2666:= fun a b c d e f=> q2665 a b c d e f (fun t=>q2654 f t)
    have q2667:= fun a b c d e f g h=> q136 b (fun t=>q82 a t c f) d e f g h
    have q2668:= fun a b c d e f g h i=> q1239 a (fun t=>q2667 a b t c d e f i) g h
    have q2669:= fun a b c d e f g h i=> q440 (fun t=>q2668 t a b c d e g h i) f
    have q2670:= fun a b c d e f g h i j=> q2669 a c d e f (fun t=>q2666 b c f t g i) g h j
    have q2671:= fun a b c d e f g h i j=> q2670 (fun t=>q48 a t b e) b c d e f g h i j
    have q2672:= fun a b c d e f g h i j=> q444 (fun t=>q2671 t a b c d e g h i j) f
    have q2673:= fun a b c d e f g h i=> q2672 a b (fun t=>q796 t f g) c d e f g h i
    have q2674:= fun a b c d e f g h=> q2673 a b c d (fun t=>q474 t e f) e f g h
    have q2675:= fun a b c d e f g=> q450 (fun t=>q2674 a b t c d e f g) g
    have q2676:= fun a b c d e f=> q2675 a b c d e f (fun t=>q2654 f t)
    have q2677:= fun a b c d e=> q2676 a b c d (fun t=>q322 t e) e
    have q2678:= fun a b c d e=> q1013 a c (fun t=>q1400 b c t d) e
    have q2679:= fun a b c d e f=> q2678 a (fun t=>q2217 b c t) d e f
    have q2680:= fun a b c d e=> q2679 a b c d e (fun t=>q119 b c t)
    have q2681:= fun a b c d=> q447 a (fun t=>q2680 a b c t d)
    have q2682:= fun a b c d e f=> q120 a c (fun t=>q2681 b t d f) d e
    have q2683:= fun a b c d e f g h i=> q2682 b (fun t=>q519 a t c d e h) e f g i
    have q2684:= fun a b c d e f g h i=> q2683 (fun t=>q2 t a) b c d e f g h i
    have q2685:= fun a b c d e f g h i=> q448 (fun t=>q2684 a b t c d e f g i) h
    have q2686:= fun a b c d e f g h i=> q440 (fun t=>q2685 t a b c d e g h i) f
    have q2687:= fun a b c d e f g h i=> q2686 a b c d e f (fun t=>q309 t h i) g i
    have q2688:= fun a b c d e f g h=> q2687 a (fun t=>q312 t g h) b c d e f g h
    have q2689:= fun a b c d e f g=> q2688 a b c d e (fun t=>q305 t f g) f g
    have q2690:= fun a b c d e f=> q2689 a b c d (fun t=>q311 t e f) e f
    have q2691:= fun a b c d e f=> q2677 b c e (fun t=>q2690 a c d e t f) f
    have q2692:= fun a b c d e=> q2691 (fun t=>q34 t a c) a b c d e
    have q2693:= fun a b c=> q2385 a b (fun t=>q311 b t c)
    have q2694:= fun a b c d e f g=> q2617 a b c d (fun t=>q311 d t f) e f g
    have q2695:= fun a b c d e f=> q2694 a b c d e f (fun t=>q2654 f t)
    have q2696:= fun a b c d e f g=> q2695 a b c d (fun t=>q2658 e f t g) g
    have q2697:= fun a b c d e f g h i=> q635 a e f g (fun t=>q2696 a b c d t h i)
    have q2698:= fun a b c d e f g h=> q2697 a b c d e (fun t=>q222 t g) f g h
    have q2699:= fun a b c d e f g=> q2698 a b c d (fun t=>q205 t f g) e f g
    have q2700:= fun a b c d e f=> q446 a (fun t=>q2699 a b c d e t f)
    have q2701:= fun a b c d e f=> q2700 (fun t=>q2692 t a b c f) a c d e f
    have q2702:= fun a b c d e f=> q642 a c (fun t=>q192 b t d) e f
    have q2703:= fun a b c d e=> q292 (fun t=>q2702 a t b c d e) d e
    have q2704:= fun a b c d=> q440 (fun t=>q2703 t a b c d) a
    have q2705:= fun a b c d e f g h=> q346 c e f g (fun t=>q95 a b d t) h
    have q2706:= fun a b c d e f g h i j k l=> q142 a (fun t=>q2705 b t c f h i j k) d e f g l
    have q2707:= fun a b c d e f g h i j k l=> q2706 a b (fun t=>q455 a b t c e f g l) c d f g h i j k l
    have q2708:= fun a b c d e f g h i j k l m=> q2707 a b c (fun t=>q540 b t d h i) d e f g j k l m
    have q2709:= fun a b c d e f g h i j k l m=> q448 (fun t=>q2708 a t b c d e f g h i k l m) j
    have q2710:= fun a b c d e f g h i j k l m=> q2709 a b c d e f g h i (fun t=>q305 t j l) k l m
    have q2711:= fun a b c d e f g h i j k l m n=> q2704 f h (fun t=>q2710 a b c d e g i j k t l m n) l
    have q2712:= fun a b c d e f g h i j k l m n o p=> q2711 a c e f g (fun t=>q2701 b d g t i o) h j k l m n o p
    have q2713:= fun a b c d e f g h i j k l m n o=> q2712 a b (fun t=>q2217 t c e) c d e f g h i j k l m n o
    have q2714:= fun a b c d e f g h i j k l m n=> q451 (fun t=>q2713 a b c d t e f g h i j k l m n) n
    have q2715:= fun a b c d e f g h i j k l m=> q2714 a b c d e f g h i j k (fun t=>q2658 i j t l) l m
    have q2716:= fun a b c d e f g h i j k l m=> q2715 (fun t=>q269 t f i j) a b c d e g h i j k l m
    have q2717:= fun a b c d e f g h i j k l=> q2716 a b c d e f g h i j k l (fun t=>q268 f i j t)
    have q2718:= fun a b c d e f g h i j k l m=> q274 a f g i (fun t=>q2717 b c d e f h i t j k l m) k
    have q2719:= fun a b c d e f g h i j k l=> q635 a f g i (fun t=>q2718 a b c d e f g h i t j k l)
    have q2720:= fun a b c d e f g h i j k=> q2719 a b c d e (fun t=>q205 t i k) f g h i j k
    have q2721:= fun a b c d e f g h i j=> q2720 a b c d e (fun t=>q222 t h) f g h i j
    have q2722:= fun a b c d e f g h i=> q446 a (fun t=>q2721 a b c d e f g t h i)
    have q2723:= fun a b c d e f g h=> q2722 (fun t=>q2692 t a b d h) a b c d e f g h
    have q2724:= fun a b c d e f g h=> q445 a (fun t=>q2723 b c d e t f g h)
    have q2725:= fun a b c d e f g=> q2724 (fun t=>q2563 t) a b c d e f g
    have q2726:= fun a b c d e f=> q2725 a b c d e (fun t=>q287 t f) f
    have q2727:= fun a b c d e f=> q450 (fun t=>q2726 a b t c d e) f
    have q2728:= fun a b c d e=> q2727 a b c d e (fun t=>q2654 e t)
    have q2729:= fun a b c d e f g h=> q2211 a b c (fun t=>q796 t f g) d e h
    have q2730:= fun a b c d=> q2704 a c d (fun t=>q2633 a b d t)
    have q2731:= fun a b c d e f g h i=> q2683 a (fun t=>q33 b t f) c d e f g h i
    have q2732:= fun a b c d e f g h i=> q2731 (fun t=>q1 t a b) b c d e f g h i
    have q2733:= fun a b c d e f g h i=> q441 (fun t=>q2732 a t b c d e f h i) g
    have q2734:= fun a b c d e f g h i j k=> q2733 a b c d e f (fun t=>q238 t g h i) j k
    have q2735:= fun a b c d e f g h i j k=> q440 (fun t=>q2734 t a b c d e g h i j k) f
    have q2736:= fun a b c d e f g h i j k=> q2735 a (fun t=>q312 t j k) b c d e f g h i k
    have q2737:= fun a b c d e f g h i j=> q2736 a b c d e f g h (fun t=>q309 t i j) i j
    have q2738:= fun a b c d e f g h i j=> q448 (fun t=>q2737 t a b c d e f g i j) h
    have q2739:= fun a b c d e f g h i=> q2738 a b c d e f g (fun t=>q305 t h i) h i
    have q2740:= fun a b c d e f g h i j=> q2730 d e h (fun t=>q2739 a b c d f g i t j)
    have q2741:= fun a b c d e f g h i=> q2740 a b c d (fun t=>q235 t e f h) e f g h i
    have q2742:= fun a b c d e f g h=> q2741 a b c (fun t=>q239 t d e g) d e f g h
    have q2743:= fun a b c d e f g h i j k=> q276 a e f (fun t=>q2742 b c d g h t j k) i j
    have q2744:= fun a b c d e f g h i j=> q2743 a b c d e f g h (fun t=>q234 g h t i) i j
    have q2745:= fun a b c d e f g h i j=> q445 a (fun t=>q2744 b c d e f g t h i j)
    have q2746:= fun a b c d e f g h i=> q2745 (fun t=>q2563 t) a b c d e f g h i
    have q2747:= fun a b c d e f g h=> q2728 b c d (fun t=>q2746 a b c d e f t g h) h
    have q2748:= fun a b c d e f g=> q2747 a b c d (fun t=>q205 t f g) e f g
    have q2749:= fun a b c d e f=> q2748 a b c d (fun t=>q222 t e) e f
    have q2750:= fun a b c d e=> q446 a (fun t=>q2749 a b c d t e)
    have q2751:= fun a b c d=> q2750 (fun t=>q2692 t a b c d) a b c d
    have q2752:= fun a b c=> q449 (fun t=>q2257 a t b c) c
    have q2753:= fun a b c d=> q2752 a d (fun t=>q2751 b c d t)
    have q2754:= fun a b c d e f g=> q2568 (fun t=>q2257 t a b f) c d e g
    have q2755:= fun a b c d e f g=> q445 a (fun t=>q2754 b c d t e f g)
    have q2756:= fun a b c d e f=> q2755 (fun t=>q2563 t) a b c d e f
    have q2757:= fun a b c d e=> q449 (fun t=>q2756 t a b c d e) d
    have q2758:= fun a b c d e f=> q2757 c d e (fun t=>q2751 a b c t) f
    have q2759:= fun a b c d e f g h=> q471 a b (fun t=>q289 t g h) c d e f
    have q2760:= fun a b c d e f g h i j k=> q374 b g h j (fun t=>q2759 a c d e f h i t) k
    have q2761:= fun a b c d e f g h i j k=> q2760 a b c d (fun t=>q203 d t g) e f h i j k
    have q2762:= fun a b c d e f g h i j=> q2761 a b c d e (fun t=>q244 d e t j) f g h i j
    have q2763:= fun a b c d e f=> q2581 (fun t=>q127 t a b c) a b c d e f
    have q2764:= fun a b c d e f g h=> q2322 a b e h (fun t=>q2758 c d e f g t)
    have q2765:= fun a b c d e f g h=> q2764 (fun t=>q17 t a b) b c d e f g h
    have q2766:= fun a b c d e f g=> q449 (fun t=>q2765 a t b c d e f g) g
    have q2767:= fun a b c d e f=> q2766 a b c d e f (fun t=>q2751 b c d t)
    have q2768:= fun a b c d e f g=> q2628 a d e f (fun t=>q2751 b c d t) g
    have q2769:= fun a b c d e f g=> q440 (fun t=>q2768 t a b c e f g) d
    have q2770:= fun a b c d e f g=> q2769 b c d (fun t=>q2767 a b c d t e) e f g
    have q2771:= fun a b c d e f g h i j=> q1024 a b d g j (fun t=>q2770 c e f g h i t)
    have q2772:= fun a b c d e f g h i j=> q440 (fun t=>q2771 t a b c d e f h i j) g
    have q2773:= fun a b c d e f g h i=> q2772 a b c d e f (fun t=>q2767 b d e f t g) g h i
    have q2774:= fun a b c d e f g h=> q2773 (fun t=>q17 t a b) a b c d e f g h
    have q2775:= fun a b c d e f g=> q449 (fun t=>q2774 a t b c d e f g) g
    have q2776:= fun a b c d e f=> q2775 a b c d e f (fun t=>q2751 b c d t)
    have q2777:= fun a b c d e=> q2328 a b e (fun t=>q2751 c d e t)
    have q2778:= fun a b c d e f=> q2777 a (fun t=>q316 t e f) b c d
    have q2779:= fun a b c d e f=> q2776 a b c d (fun t=>q2778 a b c d e t) f
    have q2780:= fun a b c d e f=> q97 a (fun t=>q316 t d e) b c f
    have q2781:= fun a b c d e f=> q97 b (fun t=>q83 a t c e) c d f
    have q2782:= fun a b c d e f=> q440 (fun t=>q2781 t a b c e f) d
    have q2783:= fun a b c d e f g h i=> q2782 a c f (fun t=>q2779 b d e f t h) g i
    have q2784:= fun a b c d e f g h=> q2783 (fun t=>q17 t a b) a b c d e f g h
    have q2785:= fun a b c d e f g=> q449 (fun t=>q2784 a t b c d e f g) g
    have q2786:= fun a b c d e f=> q2785 a b c d e f (fun t=>q2751 b c d t)
    have q2787:= fun a b c d e=> q2776 a b c d (fun t=>q2786 a b c d t e) e
    have q2788:= fun a b c d e f=> q2327 b (fun t=>q83 a t c e) c d f
    have q2789:= fun a b c d e f=> q440 (fun t=>q2788 t a b c e f) d
    have q2790:= fun a b c d e f=> q611 e (fun t=>q2787 a b c d t) f
    have q2791:= fun a b c d=> q451 (fun t=>q92 a b t c) d
    have q2792:= fun a b c d e f g=> q2325 a d e f (fun t=>q2791 b c t g)
    have q2793:= fun a b c d e f=> q2792 a b c d e f (fun t=>q2565 a d e f t)
    have q2794:= fun a b c d e f g=> q450 (fun t=>q2729 a b c t d e f g) g
    have q2795:= fun a b c d e f g h=> q2794 a c d f g h (fun t=>q2790 b d e f g t)
    have q2796:= fun a b c d e f g h=> q449 (fun t=>q2795 a b t c d e f g) h
    have q2797:= fun a b c d e f g=> q2796 a b c d e f g (fun t=>q2751 c d e t)
    have q2798:= fun a b c d e f=> q2797 a b c d e f (fun t=>q2787 b c d e t)
    have q2799:= fun a b c d e f g h=> q290 f g (fun t=>q2644 a b c d e t h)
    have q2800:= fun a b c d e f g=> q450 (fun t=>q2799 a b c t d e f g) g
    have q2801:= fun a b c d e f g h=> q2800 a (fun t=>q316 t e f) b c d g h
    have q2802:= fun a b c d e f g=> q2801 a b c (fun t=>q171 t d e) d e f g
    have q2803:= fun a b c d e f=> q2802 a b c d e f (fun t=>q314 d e t)
    have q2804:= fun a b c d e f g=> q2798 a b c d e (fun t=>q2803 a c e f t g)
    have q2805:= fun a b c d e f=> q2804 a b c d e f (fun t=>q2787 b c d e t)
    have q2806:= fun a b c d e f=> q448 (fun t=>q1791 a t b c d f) e
    have q2807:= fun a b c d e f g=> q2806 a b c d (fun t=>q307 t e g) f
    have q2808:= fun a b c d e f g=> q2807 b (fun t=>q83 a t c e) c d e f g
    have q2809:= fun a b c d e f g=> q440 (fun t=>q2808 t a b c e f g) d
    have q2810:= fun a b c d e f=> q449 (fun t=>q2809 a t b c d e f) e
    have q2811:= fun a b c d e=> q449 (fun t=>q2789 a t b c d e) e
    have q2812:= fun a b c d e f g=> q2798 a b c d e (fun t=>q2811 b e f t g)
    have q2813:= fun a b c d e f=> q2812 a b c d e f (fun t=>q2751 c d e t)
    have q2814:= fun a b c d e=> q2813 a b c d e (fun t=>q2805 a b c d e t)
    have q2815:= fun a b c d e f=> q391 b c d (fun t=>q361 a t) e f
    have q2816:= fun a b c d=> q625 (fun t=>q48 a b c t) d
    have q2817:= fun a b c d=> q444 (fun t=>q2816 t a b d) c
    have q2818:= fun a b c d e=> q293 d e (fun t=>q2817 a b c t)
    have q2819:= fun a b c d=> q2818 a b (fun t=>q474 t c d) c d
    have q2820:= fun a b c d e f g h=> q2819 b c (fun t=>q2780 a d e f t h) g
    have q2821:= fun a b c d e f g=> q2820 (fun t=>q17 t b c) a b c d e f g
    have q2822:= fun a b c d e f=> q449 (fun t=>q2821 a b t c d e f) f
    have q2823:= fun a b c d e f g=> q2822 a b e f g (fun t=>q2751 c d e t)
    have q2824:= fun a b c d e f=> q2823 a b c d e f (fun t=>q2787 b c d e t)
    have q2825:= fun a b c d e=> q2814 (fun t=>q2824 t a b c d e) a b c d
    have q2826:= fun a b c d e f g=> q448 (fun t=>q2643 a t b c d f g) e
    have q2827:= fun a b c d e f g h i j k l=> q2826 a b c d h i (fun t=>q2639 e f g j k l t)
    have q2828:= fun a b c d e f g h i j k l=> q2827 a b c d e f g (fun t=>q307 t h l) i j k l
    have q2829:= fun a b c d e f g h i j k l=> q2828 b (fun t=>q83 a t c h) c d e f g h i j k l
    have q2830:= fun a b c d e f g h i j k l=> q2829 a b c d e g h i j (fun t=>q351 f t l) k l
    have q2831:= fun a b c d e f g h i j k l m=> q474 g (fun t=>q2830 a b c d e f h i t k l m) j
    have q2832:= fun a b c d e f g h i j k l=> q2831 a b c d e f g h i j k (fun t=>q364 g t l) l
    have q2833:= fun a b c d e f g h i j k l=> q441 c (fun t=>q2832 a b d e f t g h i j k l)
    have q2834:= fun a b c d e f g h i j k l=> q444 d (fun t=>q2833 a b c e f g t h i j k l)
    have q2835:= fun a b c d e f g h i j k=> q450 g (fun t=>q2834 a b c d e f g h i j k t)
    have q2836:= fun a b c d e f g h i j k l=> q2835 a b (fun t=>q51 a t d e) c f g h i j k l
    have q2837:= fun a b c d e f g h i j k=> q2836 a b (fun t=>q47 a t c d) c d e f g h i j k
    have q2838:= fun a b c d e f g h i j=> q2837 a b c d e f (fun t=>q52 a c d t) g h i j
    have q2839:= fun a b c d e f g h i=> q2838 a b c d e f g (fun t=>q53 a c d t) h i
    have q2840:= fun a b c d e f g h i=> q440 (fun t=>q2839 t a b c d e g h i) f
    have q2841:= fun a b c d e f g h i j=> q2840 a b c d f (fun t=>q2825 c e f g t) h i j
    have q2842:= fun a b c d e f g h i=> q2814 (fun t=>q2841 a t b c d e f g h i) b d e f
    have q2843:= fun a b c d e f g h=> q2842 a b c d e f g (fun t=>q2787 b d e f t) h
    have q2844:= fun a b c d e f g=> q2843 (fun t=>q17 t a b) a b c d e f g
    have q2845:= fun a b c d e f g=> q445 a (fun t=>q2844 b c d e f t g)
    have q2846:= fun a b c d e f=> q2845 (fun t=>q2563 t) a b c d e f
    have q2847:= fun a b c d e=> q449 (fun t=>q2846 a t b c d e) e
    have q2848:= fun a b c d=> q2847 a b c d (fun t=>q2751 b c d t)
    have q2849:= fun a b c d e=> q450 b (fun t=>q2568 a c d e t)
    have q2850:= fun a b c d e f=> q2849 (fun t=>q75 t a b) c d e f
    have q2851:= fun a b c d e=> q2850 a b (fun t=>q80 a b t) c d e
    have q2852:= fun a b c d=> q2851 a b c d (fun t=>q316 a c t)
    have q2853:= fun a b c d=> q445 a (fun t=>q2852 b c d t)
    have q2854:= fun a b c=> q2853 (fun t=>q2563 t) a b c
    have q2855:= fun a b c d e f=> q520 a b d (fun t=>q268 c t e f) e
    have q2856:= fun a b c d e f=> q2855 a c d (fun t=>q239 b d t e) e f
    have q2857:= fun a b c d e=> q2856 a b (fun t=>q203 b t d) c d e
    have q2858:= fun a b c d e f g h i=> q102 b (fun t=>q2326 a t c d f g h) c e i
    have q2859:= fun a b c d e f g h=> q2858 (fun t=>q2210 t b c d h) a b c d e f g h
    have q2860:= fun a b c d e f g=> q449 (fun t=>q2859 a t b c d e f g) g
    have q2861:= fun a b c d e f g=> q445 a (fun t=>q2860 b c d e t f g)
    have q2862:= fun a b c d e f=> q2861 (fun t=>q2563 t) a b c d e f
    have q2863:= fun a b c d e f=> q2862 (fun t=>q2854 t a d) b c d e f
    have q2864:= fun a b c d e=> q449 (fun t=>q2863 t a b c d e) e
    have q2865:= fun a b c d e=> q2864 b c d (fun t=>q2358 a c d t e) e
    have q2866:= fun a b c d e=> q451 (fun t=>q2865 a t b c d) e
    have q2867:= fun a b c d e f g=> q2866 b c d g (fun t=>q2857 a d e f t)
    have q2868:= fun a b c d e f g=> q445 a (fun t=>q2867 b c d e t f g)
    have q2869:= fun a b c d e f=> q2868 (fun t=>q2563 t) a b c d e f
    have q2870:= fun a b c d e=> q446 a (fun t=>q2869 a b c d t e)
    have q2871:= fun a b c d e f=> q2870 (fun t=>q2848 t b c d) a d e f
    have q2872:= fun a b c d e=> q449 (fun t=>q2871 t a b c d e) e
    have q2873:= fun a b c d=> q2872 a b c d (fun t=>q2751 a b c t)
    have q2874:= fun a b c d e f=> q2769 a b c (fun t=>q2873 a b c t) d e f
    have q2875:= fun a b c d=> q449 (fun t=>q708 a t b c d) d
    have q2876:= fun a b c d e=> q2875 a d e (fun t=>q2751 b c e t)
    have q2877:= fun a b c d e=> q440 (fun t=>q2876 t a b c d) e
    have q2878:= fun a b c d=> q2877 a b c d (fun t=>q2873 a b d t)
    have q2879:= fun a b c d=> q450 (fun t=>q2878 a b t c) d
    have q2880:= fun a b c d e=> q2879 a b c (fun t=>q2874 a b c d e t)
    have q2881:= fun a b c d e f g h=> q2880 d e f (fun t=>q2781 a b c f t h) g
    have q2882:= fun a b c d e f g=> q2881 a (fun t=>q16 a t b) b c d e f g
    have q2883:= fun a b c d e f g=> q440 (fun t=>q2882 t a b c d f g) e
    have q2884:= fun a b c d e f=> q2883 a b c d (fun t=>q2873 b c d t) e f
    have q2885:= fun a b c d e=> q449 (fun t=>q2884 t a b c d e) e
    have q2886:= fun a b c d=> q2885 a b c d (fun t=>q2751 a b c t)
    have q2887:= fun a b c d=> q120 (fun t=>q31 t c) a b c d
    have q2888:= fun a b c d e=> q611 d (fun t=>q2886 a b c t) e
    have q2889:= fun a b c d e=> q281 a (fun t=>q159 t b) c d e
    have q2890:= fun a b c d e=> q2889 a b c d (fun t=>q356 c t e)
    have q2891:= fun a b c d e f g h i=> q480 a (fun t=>q2890 b t g h i) c d e f i
    have q2892:= fun a b c d e f g h=> q2891 a b (fun t=>q222 t e) c d e f g h
    have q2893:= fun a b c d e f g h=> q2892 a b c (fun t=>q240 c t d g) d e f h
    have q2894:= fun a b c d e f g=> q446 a (fun t=>q2893 a b c t d e f g)
    have q2895:= fun a b c d e f g=> q445 a (fun t=>q2894 b c t d e f g)
    have q2896:= fun a b c d e f=> q2895 (fun t=>q2563 t) a b c d e f
    have q2897:= fun a b c d e=> q2896 a b c (fun t=>q285 c t) d e
    have q2898:= fun a b c d=> q447 b (fun t=>q2897 a b t c d)
    have q2899:= fun a b c d e f=> q1791 (fun t=>q16 a t d) b c d e f
    have q2900:= fun a b c d e f=> q448 (fun t=>q2899 a t b c d f) e
    have q2901:= fun a b c d e f=> q440 (fun t=>q2900 t a b c e f) d
    have q2902:= fun a b c d e f g=> q2901 a b c d (fun t=>q307 t e g) f
    have q2903:= fun a b c d e f=> q2902 (fun t=>q315 t d f) a b c d e f
    have q2904:= fun a b c d e=> q2903 a b (fun t=>q314 t c e) c d e
    have q2905:= fun a b c d e f=> q2888 b c d (fun t=>q2904 a d t e f) f
    have q2906:= fun a b c d e=> q449 (fun t=>q2905 t a b c d e) d
    have q2907:= fun a b c d=> q2906 a b c (fun t=>q2751 a b c t) d
    have q2908:= fun a b c d=> q2887 a (fun t=>q2217 t b c) b d
    have q2909:= fun a b c d e f g h=> q2815 d e f (fun t=>q91 a b c t) g h
    have q2910:= fun a b c d e f g h i j k=> q453 a (fun t=>q2909 b t c d f h j k) c e g i
    have q2911:= fun a b c d e f g h i j k=> q450 (fun t=>q2910 a b c d t e f g h i k) j
    have q2912:= fun a b c d e f g h i j k=> q2911 a b c e f g h i j (fun t=>q2907 d e g t) k
    have q2913:= fun a b c d e f g h i j k=> q440 (fun t=>q2912 t a b c d e f h i j k) g
    have q2914:= fun a b c d e f g h i j=> q2913 a b c d e f (fun t=>q2873 c d f t) g h i j
    have q2915:= fun a b c d e f g h i=> q449 (fun t=>q2914 a t b c d e f g h i) g
    have q2916:= fun a b c d e f g h=> q2915 a b c d e f (fun t=>q2751 b c e t) g h
    have q2917:= fun a b c d e f g h i=> q2916 a b c d e (fun t=>q268 f t g i) h i
    have q2918:= fun a b c d e f g h i=> q446 a (fun t=>q2917 b c d e f g t h i)
    have q2919:= fun a b c d e f g h=> q2918 (fun t=>q2848 t b c e) a b c d e f g h
    have q2920:= fun a b c d e f g h=> q2919 a b c d e f (fun t=>q371 f g t h) h
    have q2921:= fun a b c d e f g h=> q445 a (fun t=>q2920 b c d e f t g h)
    have q2922:= fun a b c d e f g=> q2921 (fun t=>q2563 t) a b c d e f g
    have q2923:= fun a b c d e f=> q1017 (fun t=>q2922 t a b c d e f) e f
    have q2924:= fun a b c d e=> q451 c (fun t=>q2923 a b c d e t)
    have q2925:= fun a b c d e=> q448 a (fun t=>q2924 b c d e t)
    have q2926:= fun a b c d=> q2925 (fun t=>q2753 t a b d) a b c d
    have q2927:= fun a b c=> q2926 a b (fun t=>q2908 a b t c) c
    have q2928:= fun a b c d e f g h=> q2194 a b c (fun t=>q204 d t g) e f h
    have q2929:= fun a b c d e f g h i=> q2928 (fun t=>q79 t a b) c d e f g h i
    have q2930:= fun a b c d e f g h i=> q449 c (fun t=>q2929 a b d e f g h t i)
    have q2931:= fun a b c d e f g h i j=> q2568 (fun t=>q2930 t a b c d e g i j) e f h j
    have q2932:= fun a b c d e f g h i=> q2931 a (fun t=>q2854 a t d) b c d e f g h i
    have q2933:= fun a b c d e f g h i=> q2932 a b c d f (fun t=>q243 e f t i) g h i
    have q2934:= fun a b c d e f g h i=> q441 a (fun t=>q2933 b c d e t f g h i)
    have q2935:= fun a b c d e f g h=> q2934 (fun t=>q107 t b c) a b c d e f g h
    have q2936:= fun a b c d e f g=> q2935 a b c d e (fun t=>q315 a t g) f g
    have q2937:= fun a b c d e f g=> q445 a (fun t=>q2936 b c d e t f g)
    have q2938:= fun a b c d e f=> q2937 (fun t=>q2563 t) a b c d e f
    have q2939:= fun a b c d e f g h=> q2619 (fun t=>q79 a t b) c d e f g h
    have q2940:= fun a b c d e f g h=> q440 (fun t=>q2939 t a b d e f g h) c
    have q2941:= fun a b c d e f g h i j=> q2940 a d (fun t=>q2938 a b c t h j) e f g i j
    have q2942:= fun a b c d e f g h i j=> q2941 a b c d f (fun t=>q243 e f t j) g h i j
    have q2943:= fun a b c d e f g h i j=> q441 a (fun t=>q2942 b c d e t f g h i j)
    have q2944:= fun a b c d e f g h i=> q2943 (fun t=>q107 t b c) a b c d e f g h i
    have q2945:= fun a b c d e f g h=> q2944 a b c d e (fun t=>q315 a t h) f g h
    have q2946:= fun a b c d e f g=> q2945 a b c (fun t=>q135 a b t g) d e f g
    have q2947:= fun a b c d e f g=> q445 a (fun t=>q2946 b c d t e f g)
    have q2948:= fun a b c d e f=> q2947 (fun t=>q2563 t) a b c d e f
    have q2949:= fun a b c d e=> q2948 a b c d (fun t=>q113 b c t) e
    have q2950:= fun a b c d=> q2084 b c (fun t=>q2949 a b c d t)
    have q2951:= fun a b c d e f g h i j k l m=> q2570 (fun t=>q431 a t b d j) c e f g h i j k l m
    have q2952:= fun a b c d e f g h i j k l m n=> q2762 (fun t=>q2951 t a b d e f g h i j k m n) b c d h j k l m n
    have q2953:= fun a b c d e f g h i j k l m=> q2952 a b c d (fun t=>q203 d t i) e f g h i j k l m
    have q2954:= fun a b c d e f g h i j k l=> q2953 a b c d e f g (fun t=>q244 d g t l) h i j k l
    have q2955:= fun a b c d e f g h i j k=> q2954 a b c d e f g h (fun t=>q314 d t k) i j k
    have q2956:= fun a b c d e f g=> q2377 a b (fun t=>q2950 t c d f) e g
    have q2957:= fun a b c d e f g h i j=> q2568 (fun t=>q2956 a t b c d h i) e f g j
    have q2958:= fun a b c d e f g h i j=> q446 (fun t=>q2957 t a b c d e g h i j) f
    have q2959:= fun a b c d e f g h i j k l m n=> q2958 a b d f i (fun t=>q2955 b c e f g h i t k m n) j k l n
    have q2960:= fun a b c d e f g h i j k l m n o p=> q479 a f (fun t=>q2959 b c d e f g t i j l m n o p) h k p
    have q2961:= fun a b c d e f g h i j k l m n o=> q2960 a b c d e f g h i j (fun t=>q244 g j t o) k l m n o
    have q2962:= fun a b c d e f g h i j k l m n=> q2961 a b c d e (fun t=>q153 t f g) f g h i j k l m n
    have q2963:= fun a b c d e f g h i j k l m=> q2962 a b c d e f g (fun t=>q221 g t) h i j k l m
    have q2964:= fun a b c d e f g h i j k l=> q441 a (fun t=>q2963 a b c d e f t g h i j k l)
    have q2965:= fun a b c d e f g h i j k=> q2964 (fun t=>q107 t a b) a b c d e f g h i j k
    have q2966:= fun a b c d e f g h i j=> q2965 a b (fun t=>q106 a b t) c d e f g h i j
    have q2967:= fun a b c d e f g h i=> q2966 a b c d e (fun t=>q314 d t i) f g h i
    have q2968:= fun a b c d e f g h=> q2967 a b c d e f g (fun t=>q113 a b t) h
    have q2969:= fun a b c d e f g=> q2927 (fun t=>q2968 t a b c d e f g) a b
    have q2970:= fun a b c d e f g=> q445 a (fun t=>q2969 b c d t e f g)
    have q2971:= fun a b c d e f=> q2970 (fun t=>q2563 t) a b c d e f
    have q2972:= fun a b c d e=> q2971 a b c d (fun t=>q322 d t) e
    have q2973:= fun a b c d e=> q2631 a b c d (fun t=>q322 d t) e
    have q2974:= fun a b c d e=> q2973 b (fun t=>q2972 a b t d e) c d e
    have q2975:= fun a b c d e f g=> q635 a b c d (fun t=>q2658 t e f g)
    have q2976:= fun a b c d e f=> q2975 a (fun t=>q205 t d f) b c d e f
    have q2977:= fun a b c d e=> q446 a (fun t=>q2976 a b c t d e)
    have q2978:= fun a b c d e f=> q2974 c d (fun t=>q2645 a b d t e) e f
    have q2979:= fun a b c d e f=> q2978 a (fun t=>q2950 t b c e) c d e f
    have q2980:= fun a b c d e=> q2927 (fun t=>q2979 a t b c d e) b c
    have q2981:= fun a b c d e=> q440 (fun t=>q2980 t a b d e) c
    have q2982:= fun a b c d=> q2981 a b (fun t=>q2972 a b t c d) c d
    have q2983:= fun a b c d=> q611 c (fun t=>q2982 a b t d) d
    have q2984:= fun a b c d=> q450 b (fun t=>q2983 a c d t)
    have q2985:= fun a b c d=> q2984 b (fun t=>q106 a b t) c d
    have q2986:= fun a b c=> q2927 (fun t=>q2985 t a b c) a b
    have q2987:= fun a b c=> q2986 a b (fun t=>q2638 b t c)
    have q2988:= fun a b c=> q450 b (fun t=>q2987 a c t)
    have q2989:= fun a b c=> q2988 b (fun t=>q106 a b t) c
    have q2990:= fun a b=> q2927 (fun t=>q2989 t a b) a b
    have q2991:= fun a b c d e f g h=> q2568 (fun t=>q2034 a t b c d) e f g h
    have q2992:= fun a b c d e f g h=> q445 b (fun t=>q2991 a c d e f t g h)
    have q2993:= fun a b c d e f g=> q2992 a (fun t=>q2563 t) b c d e f g
    have q2994:= fun a b c d e f=> q2993 a (fun t=>q2854 t b d) b c d e f
    have q2995:= fun a b c d e f=> q2994 (fun t=>q17 t a b) b c d e f
    have q2996:= fun a b c d e=> q2385 (fun t=>q2995 a t b c d e) c d
    have q2997:= fun a b c d e f=> q1622 a b c d (fun t=>q116 a c t e) f
    have q2998:= fun a b c d e f=> q2626 a b c d e (fun t=>q322 e t) f
    have q2999:= fun a b c d e f=> q440 (fun t=>q2998 t a c d e f) b
    have q3000:= fun a b c d e f=> q2999 b (fun t=>q2996 a b t d f) c d e f
    have q3001:= fun a b c d e f=> q445 a (fun t=>q3000 b c t d e f)
    have q3002:= fun a b c d e=> q3001 (fun t=>q2563 t) a b c d e
    have q3003:= fun a b c d e=> q2172 (fun t=>q116 a t b c) d e
    have q3004:= fun a b c d=> q3003 a b c d (fun t=>q2259 b c t)
    have q3005:= fun a b c d e f g h=> q2757 b c f (fun t=>q2977 a d e g t) h
    have q3006:= fun a b c d e f g h=> q3005 a b c (fun t=>q222 t e) d f g h
    have q3007:= fun a b c d e f g=> q446 a (fun t=>q3006 a b c d t e f g)
    have q3008:= fun a b c d e f=> q3007 (fun t=>q3002 t a d e f) a b c d e f
    have q3009:= fun a b c d e f g=> q2629 a (fun t=>q3008 a t c d e g) b d e f g
    have q3010:= fun a b c d e f g=> q445 a (fun t=>q3009 b t c d e f g)
    have q3011:= fun a b c d e f=> q3010 (fun t=>q2563 t) a b c d e f
    have q3012:= fun a b c d e f g=> q3011 b d e f (fun t=>q2977 a c d f t) g
    have q3013:= fun a b c d e f g=> q3012 a b (fun t=>q222 t d) c e f g
    have q3014:= fun a b c d e f=> q446 a (fun t=>q3013 a b c t d e f)
    have q3015:= fun a b c d e=> q3014 (fun t=>q3002 t a c d e) a b c d e
    have q3016:= fun a b c d e f g h i j k l=> q2630 a b c d (fun t=>q207 t e f i) e g h i j k l
    have q3017:= fun a b c d e f g h i j k l=> q443 b (fun t=>q3016 a c d e f t g h i j k l)
    have q3018:= fun a b c d e f g h i j k l m n=> q3017 a (fun t=>q59 t c d e) b f g h i j k l m n
    have q3019:= fun a b c d e f g h i j k l m=> q3018 a b c d e f g h i j k l (fun t=>q60 c d e t) m
    have q3020:= fun a b c d e f g h i j k l=> q445 b (fun t=>q3019 a b c d e f g h i j t k l)
    have q3021:= fun a b c d e f g h i j k=> q441 a (fun t=>q3020 a b c d e f g t h i j k)
    have q3022:= fun a b c d=> q2752 a b (fun t=>q294 c d t)
    have q3023:= fun a b c d=> q448 (fun t=>q3022 t a c d) b
    have q3024:= fun a b c d=> q3023 a (fun t=>q307 t b d) b c
    have q3025:= fun a b c d=> q3015 a b (fun t=>q3024 a t c d) c d
    have q3026:= fun a b c d e f g h i=> q2641 a b d f (fun t=>q508 c e t g h) h i
    have q3027:= fun a b c d e f g h i=> q3026 a b (fun t=>q324 t h) c d e f g i
    have q3028:= fun a b c d e f g h=> q3027 a b c d e f (fun t=>q321 t g) g h
    have q3029:= fun a b c d e f g h=> q445 a (fun t=>q3028 b c d t e f g h)
    have q3030:= fun a b c d e f g=> q3029 (fun t=>q2563 t) a b c d e f g
    have q3031:= fun a b c d e f=> q3030 a b (fun t=>q222 t d) c d e f
    have q3032:= fun a b c d e=> q446 a (fun t=>q3031 a b c t d e)
    have q3033:= fun a b c d e=> q1977 a b c d (fun t=>q296 e t)
    have q3034:= fun a b c d e f g=> q3033 a b (fun t=>q237 t c d g) e f
    have q3035:= fun a b c d e f=> q440 (fun t=>q3034 t a b c d e f) a
    have q3036:= fun a b c d e=> q3035 (fun t=>q244 t a b e) a b c d e
    have q3037:= fun a b c d e=> q3025 a (fun t=>q3036 b t c d e) d e
    have q3038:= fun a b c d e=> q445 a (fun t=>q3037 b t c d e)
    have q3039:= fun a b c d=> q3038 (fun t=>q2563 t) a b c d
    have q3040:= fun a b c=> q3039 a (fun t=>q3024 a t b c) b c
    have q3041:= fun a b c=> q2752 a b (fun t=>q322 c t)
    have q3042:= fun a b c d e=> q449 (fun t=>q1788 a b c d t e) e
    have q3043:= fun a b c d e=> q713 a b (fun t=>q242 c t d e)
    have q3044:= fun a b c d e=> q445 a (fun t=>q3043 b c d t e)
    have q3045:= fun a b c d=> q3044 (fun t=>q2563 t) a b c d
    have q3046:= fun a b c d e=> q2864 a b c d (fun t=>q322 e t)
    have q3047:= fun a b c d e=> q451 (fun t=>q3046 t a b c d) e
    have q3048:= fun a b c d e f=> q3047 b c e f (fun t=>q2565 a c d e t)
    have q3049:= fun a b c d e f g=> q65 a b d (fun t=>q55 c t f) e f g
    have q3050:= fun a b c d e f g h i j=> q139 a b c (fun t=>q2763 t d e g h i) d f j
    have q3051:= fun a b c d e=> q449 (fun t=>q706 a b t c d) e
    have q3052:= fun a b c d=> q3051 a b c d (fun t=>q322 d t)
    have q3053:= fun a b c d e f g=> q456 a b (fun t=>q28 b t d) c d e f g
    have q3054:= fun a b c d e f=> q3048 a b c d (fun t=>q308 c e t) f
    have q3055:= fun a b c d e f=> q440 a (fun t=>q3054 b c t d e f)
    have q3056:= fun a b c d e f=> q445 b (fun t=>q3055 a c d t e f)
    have q3057:= fun a b c d e=> q3056 a (fun t=>q2563 t) b c d e
    have q3058:= fun a b c d=> q448 b (fun t=>q3057 a b c t d)
    have q3059:= fun a b c=> q3058 a (fun t=>q3041 t b c) b c
    have q3060:= fun a b c d e=> q449 (fun t=>q1023 a b t c d e) e
    have q3061:= fun a b c d e=> q3052 b (fun t=>q84 a t c) d e
    have q3062:= fun a b c d=> q3059 (fun t=>q3061 t a b c d) c d
    have q3063:= fun a b c d=> q450 (fun t=>q3062 a t b c) d
    have q3064:= fun a b c=> q3063 a b c (fun t=>q3040 b c t)
    have q3065:= fun a b c d e f=> q2730 a (fun t=>q235 t b c e) d f
    have q3066:= fun a b c d e=> q3065 (fun t=>q239 t a b d) a b c d e
    have q3067:= fun a b c d e f g h=> q276 a b c (fun t=>q3066 d e t g h) f g
    have q3068:= fun a b c d e f g h i=> q2977 a c (fun t=>q3067 a b c d t e f g) h i
    have q3069:= fun a b c d e f g h=> q3068 a b c d (fun t=>q2658 t e g h) e f g h
    have q3070:= fun a b c d e f g=> q3069 a b c d e (fun t=>q294 t f g) f g
    have q3071:= fun a b c d e f g=> q449 b (fun t=>q3070 a c d e f g t)
    have q3072:= fun a b c d e f g h=> q3071 c (fun t=>q16 a b t) d e f g h
    have q3073:= fun a b c d e f g=> q3072 a b (fun t=>q15 a b t) c d e f g
    have q3074:= fun a b c d e f=> q3073 a b (fun t=>q6 b t) c d e f
    have q3075:= fun a b c d e f=> q3064 (fun t=>q3074 a t c d e f) b f
    have q3076:= fun a b c d e=> q3059 (fun t=>q3075 t a b c d e) a e
    have q3077:= fun a b c d=> q3076 a (fun t=>q222 t c) b c d
    have q3078:= fun a b c d=> q445 a (fun t=>q3077 b t c d)
    have q3079:= fun a b c=> q3078 (fun t=>q2563 t) a b c
    have q3080:= fun a b c d e=> q450 (fun t=>q3061 a b t c d) e
    have q3081:= fun a b c d=> q3080 a b c d (fun t=>q3040 c d t)
    have q3082:= fun a b c d=> q3081 a (fun t=>q15 a t b) c d
    have q3083:= fun a b c=> q3059 (fun t=>q3082 t a b c) b c
    have q3084:= fun a b c=> q446 (fun t=>q3083 t a c) b
    have q3085:= fun a b=> q3084 a (fun t=>q3079 a t b) b
    have q3086:= fun a b c d e f g=> q278 b c d (fun t=>q522 a t f g) e f
    have q3087:= fun a b c d e f g h i j=> q3086 a b c d e f (fun t=>q2497 b g t h i j)
    have q3088:= fun a b c d e f g h i j=> q3087 (fun t=>q333 t h i j) a b c d e f g i j
    have q3089:= fun a b c d e f g h i j=> q3088 a b d (fun t=>q268 c t e j) e f g h i j
    have q3090:= fun a b c d e f g h i j=> q445 a (fun t=>q3089 b c t d e f g h i j)
    have q3091:= fun a b c d e f g h i=> q3090 (fun t=>q2563 t) a b c d e f g h i
    have q3092:= fun a b c d e f g h=> q3091 a (fun t=>q222 t c) b c d e f g h
    have q3093:= fun a b c d e f g h=> q349 a d e f (fun t=>q3092 a b c e f t g h) g
    have q3094:= fun a b c d e f g=> q3093 (fun t=>q205 t b f) a b c d e f g
    have q3095:= fun a b c d e f=> q3094 a b (fun t=>q287 t e) c d e f
    have q3096:= fun a b c d e f g h i j=> q451 (fun t=>q3050 a b c d t e f g h i) j
    have q3097:= fun a b c d e f g h i j k l m=> q3096 a b c d e f g j m (fun t=>q3095 h i j k l t)
    have q3098:= fun a b c d e f g h i j k l=> q450 (fun t=>q3097 a b c t d e f g h i j k l) l
    have q3099:= fun a b c d e f g h i j k l=> q3098 a b (fun t=>q366 t k) c d e f g h i j l
    have q3100:= fun a b c d e f g h i j k=> q3099 a b c d e f g h i j k (fun t=>q363 k t)
    have q3101:= fun a b c d e f g h i j k=> q3100 a (fun t=>q2854 t b d) c d e f g h i j k
    have q3102:= fun a b c d e f g h i j k l=> q345 (fun t=>q3101 a t b c e f g i j k l) d h i j k
    have q3103:= fun a b c d e f g h i j k=> q293 i j (fun t=>q3102 a b c d e f g h i j k t)
    have q3104:= fun a b c d e f g h i j=> q3103 a b c d e f g h (fun t=>q311 c t j) i j
    have q3105:= fun a b c d e f g h i=> q3104 a b c d e (fun t=>q239 c e t f) f g h i
    have q3106:= fun a b c d e f g h i=> q440 a (fun t=>q3105 b c t d e f g h i)
    have q3107:= fun a b c d e f g h i=> q445 b (fun t=>q3106 a c d e t f g h i)
    have q3108:= fun a b c d e f g h=> q3107 a (fun t=>q2563 t) b c d e f g h
    have q3109:= fun a b c d e f g=> q3108 a b c d e f (fun t=>q3085 c t) g
    have q3110:= fun a b c d e f=> q3109 a b c d e (fun t=>q287 t f) f
    have q3111:= fun a b c d e=> q3110 a b c (fun t=>q205 t d e) d e
    have q3112:= fun a b c d e f=> q2997 a (fun t=>q66 t b c) b d e f
    have q3113:= fun a b c d e=> q447 (fun t=>q3112 a t b c d e) e
    have q3114:= fun a b c d e f g=> q3113 a b c d (fun t=>q326 t e f g)
    have q3115:= fun a b c d e f=> q3114 a b (fun t=>q95 b t c e) c d e f
    have q3116:= fun a b c d e f=> q451 (fun t=>q3115 a b t c d e) f
    have q3117:= fun a b c d e f=> q443 (fun t=>q3116 t a c d e f) b
    have q3118:= fun a b c d e f=> q448 (fun t=>q3117 t a c d e f) b
    have q3119:= fun a b c d e f g h=> q3118 (fun t=>q266 t a b c) d e f g h
    have q3120:= fun a b c d e f g h i j k l m=> q3119 f h i (fun t=>q720 a b c d e g i t k l) j k l m
    have q3121:= fun a b c d e f g h i j k l m n=> q275 b f g i (fun t=>q3120 a c d e g h i t j k l m n) j
    have q3122:= fun a b c d e f g h i j k l m=> q1178 b e f g i j (fun t=>q3121 a b c d e f g h i j t k l m) k
    have q3123:= fun a b c d e f g h i j k l m=> q3122 a b c e (fun t=>q166 d e t) f g h i j k l m
    have q3124:= fun a b c d e f g h i j k l=> q3123 a (fun t=>q430 a t b d i k) b c d e f g h i j k l
    have q3125:= fun a b c d e f g h i j k l m=> q3124 a b c d e f g h i l m (fun t=>q3095 h i j k m t)
    have q3126:= fun a b c d e f g h i j k l m=> q349 e j k l (fun t=>q3125 a b c d e f g h i k l t m) m
    have q3127:= fun a b c d e f g h i j k l=> q292 (fun t=>q3126 a b t c d e f g h i j k l) j k
    have q3128:= fun a b c d e f g h i j k=> q2385 (fun t=>q3127 a t b c d e f g h i j k) b i
    have q3129:= fun a b c d e f g h i j=> q3128 a b c d e f g h (fun t=>q311 b t j) i j
    have q3130:= fun a b c d e f g h i=> q3129 a b c d e (fun t=>q239 b e t f) f g h i
    have q3131:= fun a b c d e f g h i=> q445 b (fun t=>q3130 a c d e t f g h i)
    have q3132:= fun a b c d e f g h=> q3131 a (fun t=>q2563 t) b c d e f g h
    have q3133:= fun a b c d e f g h=> q3132 a c d e f g (fun t=>q3085 b t) h
    have q3134:= fun a b c d e f g=> q3133 a b c d (fun t=>q222 t e) e f g
    have q3135:= fun a b c d e f=> q3134 a b c d e (fun t=>q287 t f) f
    have q3136:= fun a b c d e=> q3135 a b c (fun t=>q205 t d e) d e
    have q3137:= fun a b c d e f g=> q3049 a (fun t=>q28 b t f) c d e f g
    have q3138:= fun a b c d e f g=> q443 (fun t=>q3137 a t b c d e f) g
    have q3139:= fun a b c d e f g h i=> q3138 a b c d e f (fun t=>q266 t g h i)
    have q3140:= fun a b c d e f g h=> q3139 a b c (fun t=>q62 t d g h) d e f g h
    have q3141:= fun a b c d e f g h i j k=> q278 f g i j (fun t=>q3140 a b c d e h t k) k
    have q3142:= fun a b c d e f g h i j k l m n=> q1183 a (fun t=>q3141 b c d t e h i j k l m) f g i k m n
    have q3143:= fun a b c d e f g h i j k l m n=> q444 (fun t=>q3142 a b t c d e f g h j k l m n) i
    have q3144:= fun a b c d e f g h i j k l m n o=> q3143 a b c d e f g h i j k (fun t=>q2704 f t m n) l o
    have q3145:= fun a b c d e f g h i j k l m n=> q292 (fun t=>q3144 a b c d t e f g h i j k l m n) l m
    have q3146:= fun a b c d e f g h i j k l m=> q3145 a b c d e f g (fun t=>q474 t k l) h i j k l m
    have q3147:= fun a b c d e f g h i j k l m=> q445 c (fun t=>q3146 a b d e f g h t i j k l m)
    have q3148:= fun a b c d e f g h i j k l=> q3147 a b (fun t=>q2563 t) c d e f g h i j k l
    have q3149:= fun a b c d e f g h i j k=> q3148 a b c d e f g h i j (fun t=>q3085 d t) k
    have q3150:= fun a b c d e f g h i j=> q3149 a b c d e f (fun t=>q222 t h) g h i j
    have q3151:= fun a b c d e f g h i=> q3150 a b c d e (fun t=>q205 t g i) f g h i
    have q3152:= fun a b c d e f g h=> q3151 a b c d (fun t=>q3136 a d t f h) e f g h
    have q3153:= fun a b c d e f g=> q3111 (fun t=>q3152 t a b c d e f g) b c e g
    have q3154:= fun a b c d e f=> q2129 (fun t=>q640 a t b c d) e f
    have q3155:= fun a b c d e f=> q3154 a b (fun t=>q263 t d e) c d f
    have q3156:= fun a b c d e f=> q3155 a c d e f (fun t=>q3085 b t)
    have q3157:= fun a b c d e f=> q3156 a b (fun t=>q3136 a b t e f) c d e
    have q3158:= fun a b c d e f=> q3111 (fun t=>q3157 t b c d e f) a b e f
    have q3159:= fun a b c d e f g h i j k l=> q3141 a b c d e f g i j (fun t=>q3158 c e h t k l) k
    have q3160:= fun a b c d e f g h i j k=> q444 (fun t=>q3159 a t b c d e f g h i j k) g
    have q3161:= fun a b c d e f g h i j k=> q445 b (fun t=>q3160 a c d e f g h t i j k)
    have q3162:= fun a b c d e f g h i j=> q3161 a (fun t=>q2563 t) b c d e f g h i j
    have q3163:= fun a b c d e f g h i=> q3162 a b c d e (fun t=>q222 t h) f g h i
    have q3164:= fun a b c d e f g h=> q3163 a b c d (fun t=>q205 t g h) e f g h
    have q3165:= fun a b c d e f g h i j k l m=> q2707 b c (fun t=>q3004 a t f k) d e f g h i j l m
    have q3166:= fun a b c d e f g h i j k l m=> q3165 a b c d e f g h i k (fun t=>q3116 a c j t l m) l m
    have q3167:= fun a b c d e f g h i j k l m=> q443 (fun t=>q3166 t a b c d e f g i j k l m) h
    have q3168:= fun a b c d e f g h i j k l=> q451 (fun t=>q3167 a b c d t e f g h i j k l) l
    have q3169:= fun a b c d e f g h i j k l m n o=> q508 f i j k (fun t=>q3168 a b c d e g h l t m n o)
    have q3170:= fun a b c d e f g h i j k l m n=> q3169 a b (fun t=>q540 b t c i j) c d e f g h i j k l m n
    have q3171:= fun a b c d e f g h i j k l m=> q3170 a b c d e f (fun t=>q266 t g h i) g h i j k l m
    have q3172:= fun a b c d e f g h i j k l=> q3171 a b c d e f g h i j k l (fun t=>q268 g h i t)
    have q3173:= fun a b c d e f g h i j k l m=> q3172 a b c d (fun t=>q168 e t g) f h i j k l m
    have q3174:= fun a b c d e f g h i j k l m n o=> q278 f g j k (fun t=>q3173 a b c d e f h i t l m n o) l
    have q3175:= fun a b c d e f g h i j k l m n o=> q290 (fun t=>q3174 a b c d t e f g h i j k l m n) m o
    have q3176:= fun a b c d e f g h i j k l m n=> q3175 a b c d e f g h i (fun t=>q262 g t j) j k l m n
    have q3177:= fun a b c d e f g h i j k l m=> q3176 a b c d e f g h i j k l m (fun t=>q365 g t)
    have q3178:= fun a b c d e f g h i j k l m=> q3177 (fun t=>q497 t a e f g i j) b c d e f g h i j k l m
    have q3179:= fun a b c d e f g h i j k l m n=> q3164 a b c f (fun t=>q3178 c d e f g h t i j k l m n) j k n
    have q3180:= fun a b c d e f g h i j k l m n=> q445 b (fun t=>q3179 a c d e f g h i t j k l m n)
    have q3181:= fun a b c d e f g h i j k l m=> q3180 a (fun t=>q2563 t) b c d e f g h i j k l m
    have q3182:= fun a b c d e f g h i j k l=> q3181 a b c d e f g h i j k (fun t=>q3085 f t) l
    have q3183:= fun a b c d e f g h i j k=> q3182 a b c d e f g (fun t=>q222 t i) h i j k
    have q3184:= fun a b c d e f g h i j=> q3183 a b c d e f g h i (fun t=>q287 t j) j
    have q3185:= fun a b c d e f g h i=> q3184 a b c d e f (fun t=>q205 t h i) g h i
    have q3186:= fun a b c d e f g h i=> q450 (fun t=>q3185 a b c d t e f g h) i
    have q3187:= fun a b c d e f g h=> q3186 a b c d e f g h (fun t=>q2654 h t)
    have q3188:= fun a b c d e f g h=> q448 (fun t=>q3187 a b c t d e f h) g
    have q3189:= fun a b c d e f g h=> q3188 a b c d e f (fun t=>q305 t g h) h
    have q3190:= fun a b c d e f g=> q3153 a b d e f (fun t=>q3189 a b c d e f t g) g
    have q3191:= fun a b c d e f g=> q509 c d (fun t=>q3116 a b c t e g) f
    have q3192:= fun a b c d e f g h=> q3191 a b d e f (fun t=>q383 c g t) h
    have q3193:= fun a b c d e f g h i=> q522 c d e (fun t=>q3192 a b d t f g h i)
    have q3194:= fun a b c d e f g h i=> q443 (fun t=>q3193 t a b d e f g h i) c
    have q3195:= fun a b c d e f g h i=> q290 b g (fun t=>q3194 a c d e f g h t i)
    have q3196:= fun a b c d e f g h i j=> q3195 a b (fun t=>q267 t d f g) c e g h i j
    have q3197:= fun a b c d e f g h i=> q3196 a b (fun t=>q266 t c e f) c d e f g h i
    have q3198:= fun a b c d e f g h=> q3197 a b c d e f g h (fun t=>q268 c e f t)
    have q3199:= fun a b c d e f g h i j k l=> q3198 c (fun t=>q1183 a b t d e g j l) f h i j k l
    have q3200:= fun a b c d e f g h i j k l=> q274 b e f h (fun t=>q3199 a b c d f g h t i j k l) j
    have q3201:= fun a b c d e f g h i j k=> q275 b e f h (fun t=>q3200 a b c d e f g h t i j k) i
    have q3202:= fun a b c d e f g h i j k l m=> q3201 a (fun t=>q3190 b c t e j k m) d f g h i j k l m
    have q3203:= fun a b c d e f g h i j k l m=> q448 (fun t=>q3202 a b c t d e f g h i j l m) k
    have q3204:= fun a b c d e f g h i j k l m=> q3203 a b c d e f g h i j (fun t=>q305 t k m) l m
    have q3205:= fun a b c d e f g h i j k l=> q3153 b c d i j (fun t=>q3204 a b c d e f g h i j t k l) l
    have q3206:= fun a b c d e f g h i j k l=> q445 c (fun t=>q3205 a b d e f g h t i j k l)
    have q3207:= fun a b c d e f g h i j k=> q3206 a b (fun t=>q2563 t) c d e f g h i j k
    have q3208:= fun a b c d e f g h i j=> q3207 a b c d e f g h i (fun t=>q3085 d t) j
    have q3209:= fun a b c d e f g h i=> q3208 a b c d e f (fun t=>q222 t h) g h i
    have q3210:= fun a b c d e f g h=> q3209 a b c d e (fun t=>q205 t g h) f g h
    have q3211:= fun a b c d e f g=> q3210 a b c d (fun t=>q3136 a d t f g) e f g
    have q3212:= fun a b c d e f=> q3111 (fun t=>q3211 t a b c d e f) b c e f
    have q3213:= fun a b c d e f=> q2413 (fun t=>q2 t a) b c d e f
    have q3214:= fun a b c d e f=> q450 (fun t=>q3213 a b c d t e) f
    have q3215:= fun a b c d e=> q441 (fun t=>q3214 a t b c d e) d
    have q3216:= fun a b c d e=> q444 (fun t=>q3215 a t b c e) d
    have q3217:= fun a b c d e f g=> q3216 a b (fun t=>q238 t d e f) c g
    have q3218:= fun a b c d e f=> q3217 a b (fun t=>q235 t c d e) c d e f
    have q3219:= fun a b c d e f g h=> q3212 b c d (fun t=>q3218 a c e t f h) f g
    have q3220:= fun a b c d e f g=> q3219 a b c d e f g (fun t=>q2654 g t)
    have q3221:= fun a b c d e f=> q3111 (fun t=>q3220 t a b c d e f) b c e f
    have q3222:= fun a b c d e f=> q445 b (fun t=>q3221 a c d t e f)
    have q3223:= fun a b c d e=> q3222 a (fun t=>q2563 t) b c d e
    have q3224:= fun a b c d e=> q97 a (fun t=>q2854 t b d) b c e
    have q3225:= fun a b c d=> q449 (fun t=>q3224 a t b c d) d
    have q3226:= fun a b c d e=> q3225 a c d (fun t=>q3223 a b c e t)
    have q3227:= fun a b c=> q611 (fun t=>q314 a t c) b c
    have q3228:= fun a b c d e f=> q2793 a b c d e (fun t=>q308 d f t)
    have q3229:= fun a b c d e=> q448 a (fun t=>q3228 a b c d e t)
    have q3230:= fun a b c d=> q3229 (fun t=>q2033 t a b) a b c d
    have q3231:= fun a b c d=> q445 a (fun t=>q3230 b c d t)
    have q3232:= fun a b c=> q3231 (fun t=>q2563 t) a b c
    have q3233:= fun a b c d e f g=> q2192 (fun t=>q109 t a b) c d e f g
    have q3234:= fun a b c d e f g=> q3233 a b c d e f (fun t=>q942 a t g)
    have q3235:= fun a b c d e f g h i j=> q136 a b (fun t=>q3234 t d f g h i j) c d e j
    have q3236:= fun a b c d e f g h i j k=> q3235 a b (fun t=>q796 t i j) c d e f g h k
    have q3237:= fun a b c d e f g h i j k=> q3236 a b c d e (fun t=>q222 t h) f g i j k
    have q3238:= fun a b c d e f g h i j k=> q3237 a b c d e f (fun t=>q239 e g t h) h i j k
    have q3239:= fun a b c d e f g h i j k=> q445 a (fun t=>q3238 b c d e f g t h i j k)
    have q3240:= fun a b c d e f g h i j=> q3239 (fun t=>q2563 t) a b c d e f g h i j
    have q3241:= fun a b c d e f g h i=> q450 (fun t=>q3240 a b t c d e f g h i) i
    have q3242:= fun a b c d e f g h=> q3241 a b c d e f g h (fun t=>q3227 d h t)
    have q3243:= fun a b c d e f g=> q3242 a b c d e f g (fun t=>q3085 c t)
    have q3244:= fun a b c=> q1025 (fun t=>q167 t a b) b c
    have q3245:= fun a b c d e f g=> q293 (fun t=>q2810 a b c t e g) d f
    have q3246:= fun a b c d e f=> q3245 a b c d e (fun t=>q363 t f) f
    have q3247:= fun a b c d e=> q3246 a b c (fun t=>q3085 b t) d e
    have q3248:= fun a b c d e=> q450 (fun t=>q3060 a b t c d) e
    have q3249:= fun a b c d e=> q3248 a b c e (fun t=>q3247 b c d e t)
    have q3250:= fun a b c d=> q440 (fun t=>q3249 t a b c d) c
    have q3251:= fun a b c d e=> q3250 a c (fun t=>q3226 a b c t d) e
    have q3252:= fun a b c d=> q3251 a b c d (fun t=>q3223 a b c d t)
    have q3253:= fun a b c d e f=> q736 (fun t=>q544 a b c t) d e f
    have q3254:= fun a b c d e f=> q640 a b c (fun t=>q263 t e f) d
    have q3255:= fun a b c d e=> q3254 a b c (fun t=>q262 t d e) d e
    have q3256:= fun a b c d=> q440 (fun t=>q3255 t a b c d) b
    have q3257:= fun a b c d e f g=> q293 (fun t=>q2642 a b c t e g) d f
    have q3258:= fun a b c d e f=> q449 (fun t=>q3257 a t b c d e f) d
    have q3259:= fun a b c d e=> q3258 a b c (fun t=>q2654 t e) d e
    have q3260:= fun a b c d=> q3259 a b c (fun t=>q363 t d) d
    have q3261:= fun a b c d=> q450 b (fun t=>q3260 a c d t)
    have q3262:= fun a b c=> q3261 a b c (fun t=>q3085 c t)
    have q3263:= fun a b c d e=> q523 (fun t=>q48 t a b c) d e
    have q3264:= fun a b c d e f g h=> q278 d e f (fun t=>q3263 a b c t h) g h
    have q3265:= fun a b c d e f g=> q275 (fun t=>q3264 a t b c d e f g) c d e f g
    have q3266:= fun a b c d e f=> q444 a (fun t=>q1686 b c t d e f)
    have q3267:= fun a b c d e f g h=> q3266 b (fun t=>q52 a c t d) e f g h
    have q3268:= fun a b c d e f g=> q3267 a (fun t=>q50 a t b c) b c d e f g
    have q3269:= fun a b c d e f g=> q440 (fun t=>q3268 t a b d e f g) c
    have q3270:= fun a b c d e f g=> q3269 a b (fun t=>q203 t c g) d e f g
    have q3271:= fun a b c d e f=> q3265 a b (fun t=>q3270 a b t c d e f) c d e f
    have q3272:= fun a b c d e f g h=> q463 a c d e f g (fun t=>q526 a b c d e h t)
    have q3273:= fun a b c d e f g h i=> q3272 a b (fun t=>q228 t e g i) c d f g h
    have q3274:= fun a b c d e f g h i j k=> q217 b c f (fun t=>q3273 a c d e t g i j k) g h j
    have q3275:= fun a b c d e f g h i j=> q3274 a b (fun t=>q153 t c f) c d e f g h i j
    have q3276:= fun a b c d e f g h i=> q441 b (fun t=>q3275 a b c d e t f g h i)
    have q3277:= fun a b c d e f g h i j k=> q3276 a (fun t=>q49 t b c d) e f g h i j k
    have q3278:= fun a b c d e f g h i j k=> q3277 a b c d e f (fun t=>q535 t h) g i j k
    have q3279:= fun a b c d e f g h i j=> q444 (fun t=>q3278 a t b c d e f g h i j) g
    have q3280:= fun a b c d e f g h i j k=> q3279 a b c d e f (fun t=>q262 t i k) g h j
    have q3281:= fun a b c d e f g h i j=> q3271 b c f h (fun t=>q3280 a b c d e f g h i t j) j
    have q3282:= fun a b c d e f g h i=> q3281 a b c d e f g (fun t=>q241 b g t i) h i
    have q3283:= fun a b c d e f g h i=> q445 b (fun t=>q3282 a c d e f g t h i)
    have q3284:= fun a b c d e f g h=> q3283 a (fun t=>q2563 t) b c d e f g h
    have q3285:= fun a b c d e f g=> q3284 a b c d e (fun t=>q222 t g) f g
    have q3286:= fun a b c d e f=> q3285 a b c d (fun t=>q203 d t f) e f
    have q3287:= fun a b c d e=> q440 a (fun t=>q3286 a b c t d e)
    have q3288:= fun a b c=> q444 a (fun t=>q3244 b t c)
    have q3289:= fun a b c d e=> q3288 (fun t=>q48 t a b c) d e
    have q3290:= fun a b c d e f g h i=> q274 (fun t=>q3289 a t b c i) d e f g h
    have q3291:= fun a b c d e f g h i=> q3290 b c d e f g (fun t=>q3287 a b c t h) h i
    have q3292:= fun a b c d e f g h=> q3291 a b c d (fun t=>q203 d t g) e f g h
    have q3293:= fun a b c d e f g=> q440 a (fun t=>q3292 a b c t d e f g)
    have q3294:= fun a b c d e f=> q3293 a b c (fun t=>q222 t e) d e f
    have q3295:= fun a b c d e f=> q3294 a b c (fun t=>q241 b d t e) e f
    have q3296:= fun a b c d e f=> q445 b (fun t=>q3295 a c d t e f)
    have q3297:= fun a b c d e=> q3296 a (fun t=>q2563 t) b c d e
    have q3298:= fun a b c d e f g=> q2240 a b c d e (fun t=>q336 a f g t)
    have q3299:= fun a b c d e f g h i j=> q98 a b (fun t=>q3298 t c d f g h i) c e j
    have q3300:= fun a b c d e f g h i j=> q451 (fun t=>q3299 a b c t d e f g h i) j
    have q3301:= fun a b c d e f g h i=> q449 (fun t=>q3300 a b t c d e f g h i) h
    have q3302:= fun a b c d e f g=> q448 (fun t=>q1718 a t b c d e g) f
    have q3303:= fun a b c d e f g h i j k=> q3302 a b c d e (fun t=>q3301 a b f g h t i j k) j
    have q3304:= fun a b c d e f g h i j k l m=> q531 h i j (fun t=>q3303 a b c d e f g k t l m)
    have q3305:= fun a b c d e f g h i j k l=> q3304 a b c d e f g h i j (fun t=>q163 h t) k l
    have q3306:= fun a b c d e f g h i j k=> q3305 a b c d e f (fun t=>q159 t g) g h i j k
    have q3307:= fun a b c d e f g h i j k l m n=> q274 b (fun t=>q3306 a c d e f g t j l m n) h i k l
    have q3308:= fun a b c d e f g h i j k l m=> q449 (fun t=>q3307 a b c t d e f g h i j k l m) l
    have q3309:= fun a b c d e f g h i j k l m=> q3308 a b c d e f g i j (fun t=>q262 h t k) k l m
    have q3310:= fun a b c d e f g h i j k l m n o=> q3309 b d e f g h i j l m n (fun t=>q2652 a c d f k t) o
    have q3311:= fun a b c d e f g h i j k l m n o=> q444 c (fun t=>q3310 a b d e f g h i j t k l m n o)
    have q3312:= fun a b c d e f g h i j k l m n=> q3311 a b c d (fun t=>q52 a d t f) e f g h i j k l m n
    have q3313:= fun a b c d e f g h i j k l m=> q3312 a b (fun t=>q50 a t c e) c d e f g h i j k l m
    have q3314:= fun a b c d e f g h i j k l=> q3313 a b c (fun t=>q12 a c t d) d e f g h i j k l
    have q3315:= fun a b c d e f g h i j k l=> q3297 (fun t=>q3314 t a b c d e f g h i j l) b c j k
    have q3316:= fun a b c d e f g h i j k=> q451 (fun t=>q3315 a b c t d e f g h i j k) k
    have q3317:= fun a b c d e f g h i j k=> q3316 a b c d e f g h j k (fun t=>q268 f i j t)
    have q3318:= fun a b c d e f g h i j=> q3317 a b c d e f g (fun t=>q264 f t h i) h i j
    have q3319:= fun a b c d e f g h i=> q3271 b c e g (fun t=>q3318 a b c d e f g t h i) h
    have q3320:= fun a b c d e f g h=> q3262 a (fun t=>q3319 a b t c d e f g h) c
    have q3321:= fun a b c d e f g=> q3320 a b c d e (fun t=>q241 b e t f) f g
    have q3322:= fun a b c d e f=> q3252 a (fun t=>q3321 a t b c d e f) b e
    have q3323:= fun a b c d e f=> q445 b (fun t=>q3322 a c d t e f)
    have q3324:= fun a b c d e=> q3323 a (fun t=>q2563 t) b c d e
    have q3325:= fun a b c d=> q3324 a b c d (fun t=>q3085 b t)
    have q3326:= fun a b c=> q3325 a b (fun t=>q222 t c) c
    have q3327:= fun a b c d=> q2495 a b (fun t=>q314 b t d) c
    have q3328:= fun a b c d=> q440 a (fun t=>q3327 b t c d)
    have q3329:= fun a b c d e=> q3328 a (fun t=>q17 b c t) d e
    have q3330:= fun a b c d=> q3329 (fun t=>q15 t a b) a b c d
    have q3331:= fun a b c d e=> q290 (fun t=>q3256 t a b c) d e
    have q3332:= fun a b c d e f g h=> q274 a c d e (fun t=>q3331 b t f g h) f
    have q3333:= fun a b c d e f g h i=> q3332 (fun t=>q3330 a t g i) b c d e f g h
    have q3334:= fun a b c d e f g h=> q3333 a (fun t=>q3227 t f h) b c d e f g h
    have q3335:= fun a b c d e f g=> q3334 a b c d e f (fun t=>q363 t g) g
    have q3336:= fun a b c d e f g=> q3335 a b c (fun t=>q240 d t e g) e f g
    have q3337:= fun a b c d e f g=> q445 b (fun t=>q3336 a c d t e f g)
    have q3338:= fun a b c d e f=> q3337 a (fun t=>q2563 t) b c d e f
    have q3339:= fun a b c d e=> q3338 a b (fun t=>q222 t c) c d e
    have q3340:= fun a b c d=> q3339 a (fun t=>q6 a t) b c d
    have q3341:= fun a b=> q449 a (fun t=>q2693 a b t)
    have q3342:= fun a b c d e f g=> q3243 a (fun t=>q2854 t b d) c d e f g
    have q3343:= fun a b c d e f g=> q3342 a b c d (fun t=>q262 t e f) f g
    have q3344:= fun a b c d e f g h i=> q484 b f g (fun t=>q3343 a c d e t h i) h
    have q3345:= fun a b c d e f g h i=> q3344 b (fun t=>q17 a t c) c d e f g h i
    have q3346:= fun a b c d e f g h=> q3341 (fun t=>q3345 a b t c d e f g h) d
    have q3347:= fun a b c d e f g h=> q3346 a b c d e (fun t=>q239 d f t g) g h
    have q3348:= fun a b c d e f g=> q3347 a b c d (fun t=>q6 a t) e f g
    have q3349:= fun a b c d e f=> q3326 (fun t=>q3348 t a b c d e f) b e
    have q3350:= fun a b c d e f=> q445 a (fun t=>q3349 b c d t e f)
    have q3351:= fun a b c d e=> q3350 (fun t=>q2563 t) a b c d e
    have q3352:= fun a b c d=> q2129 (fun t=>q171 t a c) b d
    have q3353:= fun a b c d e f=> q3351 a b c e (fun t=>q3352 c d t f)
    have q3354:= fun a b c d e=> q3353 a b c d e (fun t=>q3085 b t)
    have q3355:= fun a b c d e f g=> q484 b e f (fun t=>q3354 a c d t g) g
    have q3356:= fun a b c d e f g h=> q3355 b (fun t=>q17 a t c) d e f g h
    have q3357:= fun a b c d e f g=> q3341 (fun t=>q3356 a b t c d e f g) d
    have q3358:= fun a b c d e f g=> q3357 a b c d e (fun t=>q239 d f t g) g
    have q3359:= fun a b c d e f=> q3358 a b c d (fun t=>q6 a t) e f
    have q3360:= fun a b c d e=> q3326 (fun t=>q3359 t a b c d e) b e
    have q3361:= fun a b c d e=> q445 a (fun t=>q3360 b c d t e)
    have q3362:= fun a b c d=> q3361 (fun t=>q2563 t) a b c d
    have q3363:= fun a b c d e f=> q3287 (fun t=>q16 t a c) b d e f
    have q3364:= fun a b c d e f g=> q3362 (fun t=>q3363 a t b c f g) d e g
    have q3365:= fun a b c d e f g h i=> q484 b g h (fun t=>q3364 a c d e f t i) i
    have q3366:= fun a b c d e f g h=> q3365 a (fun t=>q17 a t b) b c d e f g h
    have q3367:= fun a b c d e f g=> q3341 (fun t=>q3366 a t b c d e f g) d
    have q3368:= fun a b c d e f g=> q3367 a b c d e (fun t=>q239 d f t g) g
    have q3369:= fun a b c d e f g=> q445 b (fun t=>q3368 a c d e f t g)
    have q3370:= fun a b c d e f=> q3369 a (fun t=>q2563 t) b c d e f
    have q3371:= fun a b c d e=> q3370 a b c d (fun t=>q6 a t) e
    have q3372:= fun a b c d e=> q450 (fun t=>q3371 a t b c d) e
    have q3373:= fun a b c d e=> q3372 a b c d (fun t=>q3340 a d e t)
    have q3374:= fun a b c d=> q3326 (fun t=>q3373 t a b c d) a c
    have q3375:= fun a b c=> q3374 a b c (fun t=>q3085 a t)
    have q3376:= fun a b c d e f g h=> q3117 a (fun t=>q266 t b c d) e f g h
    have q3377:= fun a b c d e f g=> q3376 a b c d e f g (fun t=>q268 b c d t)
    have q3378:= fun a b c d e f g h=> q742 b d e (fun t=>q3377 a c e f t g h) g
    have q3379:= fun a b c d e f g=> q3378 a (fun t=>q263 t c e) b c d e f g
    have q3380:= fun a b c d e f g h i j=> q275 a c d f (fun t=>q3379 b e g t h i j) h
    have q3381:= fun a b c d e f g h i=> q484 a c f (fun t=>q3380 a b c d e f t g h i) g
    have q3382:= fun a b c d e f g h i=> q445 a (fun t=>q3381 b c d e t f g h i)
    have q3383:= fun a b c d e f g h=> q3382 (fun t=>q2563 t) a b c d e f g h
    have q3384:= fun a b c d e f g=> q3383 a b c (fun t=>q222 t e) d e f g
    have q3385:= fun a b c d e f g h=> q3384 (fun t=>q15 a b t) c d e f g h
    have q3386:= fun a b c d e f g h i j=> q346 d e h i (fun t=>q3385 a b c e f g t j) j
    have q3387:= fun a b c d e f g h i=> q3386 a b c d e f g (fun t=>q287 t i) h i
    have q3388:= fun a b c d e f g h=> q3387 a b c d (fun t=>q6 b t) e f g h
    have q3389:= fun a b c d e f g h=> q448 (fun t=>q3388 a b t c d e g h) f
    have q3390:= fun a b c d e f g h=> q3389 a b c d e (fun t=>q305 t f h) g h
    have q3391:= fun a b c d e f g=> q449 c (fun t=>q3390 a b c d e f g t)
    have q3392:= fun a b c d e f=> q1239 a c (fun t=>q3391 a b c d e t f) f
    have q3393:= fun a b c d e=> q3392 a b (fun t=>q16 a b t) c d e
    have q3394:= fun a b c d e=> q440 (fun t=>q3393 t a c d e) b
    have q3395:= fun a b c d e=> q3394 a (fun t=>q3375 b t d) c d e
    have q3396:= fun a b c d=> q3326 (fun t=>q3395 t a b c d) a c
    have q3397:= fun a b c=> q3396 a b c (fun t=>q3085 a t)
    have q3398:= fun a b c d=> q2129 (fun t=>q3256 t a b c) b d
    have q3399:= fun a b c d e f g=> q276 a c d (fun t=>q3398 b t f g) e f
    have q3400:= fun a b c d e f g h=> q3399 a b c d (fun t=>q234 e f t g) g h
    have q3401:= fun a b c d e f g h=> q3397 b (fun t=>q3400 a c d e f t g h) g
    have q3402:= fun a b c d e f g h i=> q3401 (fun t=>q15 a b t) c d e f g h i
    have q3403:= fun a b c d e f g h=> q440 (fun t=>q3402 t a b c d e f g h) c
    have q3404:= fun a b c d e f g=> q3403 a b (fun t=>q3375 b t f) c d e f g
    have q3405:= fun a b c d e f=> q3404 a b (fun t=>q6 a t) c d e f
    have q3406:= fun a b c d e=> q3326 (fun t=>q3405 t a b c d e) a d
    have q3407:= fun a b c d=> q3406 a (fun t=>q222 t c) b c d
    have q3408:= fun a b c d=> q445 a (fun t=>q3407 b t c d)
    have q3409:= fun a b c=> q3408 (fun t=>q2563 t) a b c
    have q3410:= fun a b=> q3409 a b (fun t=>q3085 a t)
    have q3411:= fun a b c d e f=> q519 (fun t=>q2 t a) b c d e f
    have q3412:= fun a b c d e f=> q440 (fun t=>q3411 t a b c d f) e
    have q3413:= fun a b c d e f=> q3247 (fun t=>q3330 t a d f) b c e f
    have q3414:= fun a b c d e=> q3413 a b (fun t=>q3227 t c e) c d e
    have q3415:= fun a b c d=> q3414 a b c (fun t=>q2654 t d) d
    have q3416:= fun a b c=> q3415 a b (fun t=>q3085 b t) c
    have q3417:= fun a b c=> q446 (fun t=>q3416 t a c) b
    have q3418:= fun a b=> q3417 a (fun t=>q3410 a t) b
    have q3419:= fun a b c d e f g h=> q2211 (fun t=>q48 a t b f) c d e f g h
    have q3420:= fun a b c d e f g=> q450 (fun t=>q3419 a b c d e t f g) g
    have q3421:= fun a b c d e f g=> q446 (fun t=>q3420 a t b c d e g) f
    have q3422:= fun a b c d e f g h=> q721 a d f g (fun t=>q3045 b c e t) h
    have q3423:= fun a b c d e f g h=> q3422 a b c d e (fun t=>q535 t g) f h
    have q3424:= fun a b c d e f g h=> q3423 a b c (fun t=>q153 t d e) d f g h
    have q3425:= fun a b c d e f g=> q3424 a b c d e (fun t=>q221 e t) f g
    have q3426:= fun a b c d e f=> q441 a (fun t=>q3425 a b c d t e f)
    have q3427:= fun a b c d e=> q3426 (fun t=>q109 t a b) a b c d e
    have q3428:= fun a b c d e=> q3427 a b c d (fun t=>q942 a t e)
    have q3429:= fun a b c d e f g h i=> q3421 a b (fun t=>q3428 t d f g i) c e h i
    have q3430:= fun a b c d e f g h=> q3429 a b c d e f g (fun t=>q3410 e t) h
    have q3431:= fun a b c d e f g=> q450 (fun t=>q3430 a b c t d e f g) g
    have q3432:= fun a b c d e f=> q3341 (fun t=>q3431 a t b c d e f) d
    have q3433:= fun a b c d e f g=> q3432 a (fun t=>q796 t e f) b c d g
    have q3434:= fun a b c d e f=> q3433 a b c d e f (fun t=>q3418 b t)
    have q3435:= fun a b c d e=> q444 (fun t=>q3434 t a b c d e) c
    have q3436:= fun a b c d=> q3435 a b (fun t=>q474 t c d) c d
    have q3437:= fun a b c d=> q3436 a b (fun t=>q311 b t d) c
    have q3438:= fun a b c=> q3437 a b (fun t=>q3085 a t) c
    have q3439:= fun a b c d e f=> q444 (fun t=>q2314 a t b c d f) e
    have q3440:= fun a b c d e f g=> q3439 a b c d (fun t=>q474 t f g) e
    have q3441:= fun a b c d e f=> q98 a b c d e (fun t=>q3438 e f t)
    have q3442:= fun a b c d e f=> q3441 (fun t=>q17 t a d) b c d e f
    have q3443:= fun a b c d e f=> q446 (fun t=>q3442 t a b c d e) f
    have q3444:= fun a b c d e=> q3443 a b c d e (fun t=>q3410 d t)
    have q3445:= fun a b c d e=> q3444 (fun t=>q80 t b c) a b d e
    have q3446:= fun a b c d e=> q450 (fun t=>q3445 a b t c d) e
    have q3447:= fun a b c d=> q3446 a b c d (fun t=>q3418 c t)
    have q3448:= fun a b c=> q3447 (fun t=>q3232 t a c) a b c
    have q3449:= fun a b=> q3341 (fun t=>q3448 t a b) b
    have q3450:= fun a b c d e f=> q3440 a b c d e f (fun t=>q3085 d t)
    have q3451:= fun a b c d e f=> q3450 (fun t=>q15 a t c) b c d e f
    have q3452:= fun a b c d e f=> q3451 a (fun t=>q52 a t b c) b d e f
    have q3453:= fun a b c d e f=> q440 (fun t=>q3452 t a b c e f) d
    have q3454:= fun a b c d e=> q3453 a b c (fun t=>q3449 c t) d e
    have q3455:= fun a b c d=> q446 (fun t=>q3454 t a b c d) c
    have q3456:= fun a b c=> q3455 a b (fun t=>q3410 b t) c
    have q3457:= fun a b c=> q450 (fun t=>q3456 t a b) c
    have q3458:= fun a b=> q3457 a b (fun t=>q3418 a t)
    have q3459:= fun a b c d e f=> q2314 (fun t=>q15 a t d) b c d e f
    have q3460:= fun a b c d e f=> q3459 a b (fun t=>q52 a t c d) c e f
    have q3461:= fun a b c d e f=> q440 (fun t=>q3460 t a b c d f) e
    have q3462:= fun a b c d e=> q3461 a b c d (fun t=>q3449 d t) e
    have q3463:= fun a b c d=> q446 (fun t=>q3462 a t b c d) d
    have q3464:= fun a b c=> q3463 a b c (fun t=>q3410 c t)
    have q3465:= fun a b c=> q450 (fun t=>q3464 a t b) c
    have q3466:= fun a b=> q3465 a b (fun t=>q3418 b t)
    have q3467:= fun a b c d e f g h i=> q1388 a b c d e (fun t=>q221 f t) g h i
    have q3468:= fun a b c d e f g h i=> q441 c (fun t=>q3467 a b d e f t g h i)
    have q3469:= fun a b c d e f g h i j=> q3468 a b (fun t=>q109 t e g) c d f h i j
    have q3470:= fun a b c d e f g h i j=> q3469 a b c d e f g h (fun t=>q942 e t i) j
    have q3471:= fun a b c d e f g h i j k l m=> q3412 d e f (fun t=>q3470 a b c d t g h k l m) i j
    have q3472:= fun a b c d e f g h i j k l=> q1922 (fun t=>q3471 a b c t d e f g h i j k l) j l
    have q3473:= fun a b c d e f g h i j k l=> q3472 a b c d e (fun t=>q2990 t g) f h i j k l
    have q3474:= fun a b c d e f g h i j k l=> q3473 a b c d e f g h (fun t=>q309 t i j) j k l
    have q3475:= fun a b c d e f g h i j k=> q3458 g (fun t=>q3474 a b c d e f g h t i j k)
    have q3476:= fun a b c d e f g h i j k=> q3475 (fun t=>q2 t a) b c d e f g h i j k
    have q3477:= fun a b c d e f g h i j=> q3476 a b c d (fun t=>q78 d t e) e f g h i j
    have q3478:= fun a b c d e f g h i=> q3477 a (fun t=>q15 a t b) b c d e f g h i
    have q3479:= fun a b c d e f g h=> q440 (fun t=>q3478 t a b c d e f g h) e
    have q3480:= fun a b c d e f g=> q3479 a b c d (fun t=>q3449 d t) e f g
    have q3481:= fun a b c d e f g=> q446 (fun t=>q3480 t a b c e f g) d
    have q3482:= fun a b c d e f=> q3481 a b c (fun t=>q3410 c t) d e f
    have q3483:= fun a b c d e=> q450 (fun t=>q3482 a t b c d e) d
    have q3484:= fun a b c d=> q3483 a b c (fun t=>q3418 b t) d
    have q3485:= fun a b c d e f g h i j k l m=> q3021 c d e f h i (fun t=>q11 a b g t) j k l m
    have q3486:= fun a b c d e f g h i j k l m n o p q=> q72 (fun t=>q3485 t a b c d e g k l m n o q) f g h i j p
    have q3487:= fun a b c d e f g h i j k l m n o p q r=> q3486 a b c d e f g h i j k l n o (fun t=>q236 m o p t) q r
    have q3488:= fun a b c d e f g h i j k l m n o p q r s u=> q142 (fun t=>q3487 a b c t d e f g h j k m n o p q r s) h i j k l u
    have q3489:= fun a b c d e f g h i j k l m n o p q r s u=> q3488 a b c d e g h (fun t=>q93 f g t k) i j k l m n o p q r s u
    have q3490:= fun a b c d e f g h i j k l m n o p q r s=> q3489 a b c d (fun t=>q66 t e f) e f g h i j k l m n o p q r s
    have q3491:= fun a b c d e f g h i j k l m n o p q r=> q441 b (fun t=>q3490 a b c d e f g h i j k l t m n o p q r)
    have q3492:= fun a b c d e f g h i j k l m n o p q r s=> q3491 a b c d e f g (fun t=>q639 e t h j p r) i j k l m n o q r s
    have q3493:= fun a b c d e f g h i j k l m n o p q r s=> q3492 a b c d e f g h i j k l (fun t=>q219 m t) n o p q r s
    have q3494:= fun a b c d e f g h i j k l m n o p q r=> q1760 (fun t=>q3493 a b c d t e f g h i j k l m n o p q r) l
    have q3495:= fun a b c d e f g h i j k l m n o p q r s=> q3494 a (fun t=>q109 t f i) b c d e g h j k l m n o p q r s
    have q3496:= fun a b c d e f g h i j k l m n o p q r s=> q3495 a b c d e f g h i j k l m n o p q (fun t=>q942 f t r) s
    have q3497:= fun a b c d e f g h i j k l m n o p q r s=> q443 b (fun t=>q3496 a c d e f g h i j k l m t n o p q r s)
    have q3498:= fun a b c d e f g h i j k l m n o p q r s=> q555 d f (fun t=>q3497 a b c e f g t h i j k l m n o p q r s) j k l r
    have q3499:= fun a b c d e f g h i j k l m n o p q r s u=> q3498 a (fun t=>q3053 b t d e k l p) c d e f g h i j k l m n o q r s u
    have q3500:= fun a b c d e f g h i j k l m n o p q r s=> q3499 a b c d e f g h (fun t=>q127 f t i j) i j k l m n o p q r s
    have q3501:= fun a b c d e f g h i j k l m n o p q r=> q451 (fun t=>q3500 a b c d e f g h i t j k l m n o p q r) r
    have q3502:= fun a b c d e f g h i j k l m n o p q r=> q3501 a b c d e f g h i j k l m n o p r (fun t=>q3484 f j q t)
    have q3503:= fun a b c d e f g h i j k l m n o p q r s=> q290 (fun t=>q3502 a b c d e f g h i j t k l m n o q s) p r
    have q3504:= fun a b c d e f g h i j k l m n o p q r=> q3503 a b c d e f g h i j k l m n o p q (fun t=>q365 k t) r
    have q3505:= fun a b c d e f g h i j k l m n o p q r=> q444 c (fun t=>q3504 a b d e f g h i j k t l m n o p q r)
    have q3506:= fun a b c d e f g h i j k l m n o p q=> q3505 a b (fun t=>q3466 t j) c d e f g h i j k l m n o p q
    have q3507:= fun a b c d e f g h i j k l m n o p q=> q3506 a b c d e f g h i j k l m (fun t=>q305 t n p) o p q
    have q3508:= fun a b c d e f g h i j k l m n o p=> q3458 j (fun t=>q3507 a b c d e f g h i j k l m t n o p)
    have q3509:= fun a b c d e f g h i j k l m n o=> q3508 a b c d e f g h i j k l (fun t=>q287 t n) m n o
    have q3510:= fun a b c d e f g h i j k l m n=> q445 c (fun t=>q3509 a b c d e f g h i j t k l m n)
    have q3511:= fun a b c d e f g h i j k l m=> q3510 a b (fun t=>q2563 t) c d e f g h i j k l m
    have q3512:= fun a b c d e f g h i j k l=> q3511 a b c d e f (fun t=>q2990 t h) g h i j k l
    have q3513:= fun a b c d e f g h i j k=> q3512 a (fun t=>q15 a t c) b c d e f g h i j k
    have q3514:= fun a b c d e f g h i j=> q3513 a (fun t=>q52 a t b e) b c d e f g h i j
    have q3515:= fun a b c d e f g h i j=> q440 (fun t=>q3514 t a b c d e g h i j) f
    have q3516:= fun a b c d e f g h i=> q3515 a b c d e (fun t=>q3449 e t) f g h i
    have q3517:= fun a b c d e f g h=> q446 (fun t=>q3516 t a b c d e f g h) e
    have q3518:= fun a b c d e f g=> q3517 a b c d (fun t=>q3410 d t) e f g
    have q3519:= fun a b c d e f=> q3518 a b c d (fun t=>q3085 d t) e f
    have q3520:= fun a b c d e=> q3519 a (fun t=>q78 a t b) b c d e
    have q3521:= fun a b c d=> q450 (fun t=>q3520 a t b c d) d
    have q3522:= fun a b c=> q3521 a b c (fun t=>q3418 b t)
    have q3523:= fun a b c d e=> q449 (fun t=>q1791 a b c t d e) e
    have q3524:= fun a b c d=> q3523 a b c d (fun t=>q3522 b d t)
    have q3525:= fun a b c d=> q3524 a b (fun t=>q78 b t c) d
    have q3526:= fun a b c d e=> q3525 (fun t=>q15 a t b) c d e
    have q3527:= fun a b c d e=> q440 (fun t=>q3526 t a b c d) e
    have q3528:= fun a b c d=> q3527 a b c d (fun t=>q3449 d t)
    have q3529:= fun a b c d=> q446 (fun t=>q3528 t a b c) d
    have q3530:= fun a b c=> q3529 a b c (fun t=>q3410 c t)
    have q3531:= fun a b c=> q450 (fun t=>q3530 a t b) c
    have q3532:= fun a b=> q3531 a b (fun t=>q3418 b t)
    have q3533:= fun a b c=> q3458 a (fun t=>q305 b t c)
    have q3534:= fun a b c=> q448 a (fun t=>q3533 b t c)
    have q3535:= fun a b=> q3534 (fun t=>q3532 t a) a b
    have q3536:= fun a b c d e=> q446 (fun t=>q2811 t a b d e) c
    have q3537:= fun a b c d=> q3536 a b (fun t=>q3410 a t) c d
    have q3538:= fun a b c=> q3537 a b c (fun t=>q3535 a t)
    have q3539:= fun a b=> q3538 a (fun t=>q3449 a t) b
    have q3540:= fun a=> q3458 a (fun t=>q3539 a t)
    have q3541:= fun a b c d=> q446 a (fun t=>q2857 a b c t d)
    have q3542:= fun a b=> q450 a (fun t=>q2654 b t)
    have q3543:= fun a b c d e f=> q2495 (fun t=>q145 t a b c) d e f
    have q3544:= fun a b c d e f=> q451 (fun t=>q3543 a t b c d e) f
    have q3545:= fun a b c d e f g h i=> q3544 b c d g (fun t=>q2977 a e f t h) i
    have q3546:= fun a b c d e f g h i j=> q3545 a b c d e g i j (fun t=>q2857 a d f h t)
    have q3547:= fun a b c d e f g h i=> q3546 a b c d e f (fun t=>q239 d f t g) g h i
    have q3548:= fun a b c d e f g h=> q3547 a b c d (fun t=>q222 t f) e f g h
    have q3549:= fun a b c d e f g=> q446 a (fun t=>q3548 a b c d e t f g)
    have q3550:= fun a b c d e f=> q3549 (fun t=>q2470 t a b c e) a b c d e f
    have q3551:= fun a b c d e=> q3542 (fun t=>q3550 t a b c d e) e
    have q3552:= fun a b c d=> q3551 a b c (fun t=>q311 b t d) d
    have q3553:= fun a b c d=> q445 a (fun t=>q3552 b c t d)
    have q3554:= fun a b c=> q3553 (fun t=>q2563 t) a b c
    have q3555:= fun a b=> q3540 (fun t=>q3554 t a b)
    have q3556:= fun a b c d e f=> q2576 a c (fun t=>q244 b c t e) d e f
    have q3557:= fun a b c d e f=> q445 a (fun t=>q3556 b c t d e f)
    have q3558:= fun a b c d e=> q3557 (fun t=>q2563 t) a b c d e
    have q3559:= fun a b c d=> q3558 a b (fun t=>q314 b t c) c d
    have q3560:= fun a b c=> q450 a (fun t=>q3559 a b t c)
    have q3561:= fun a b c d e f g h=> q3227 b (fun t=>q2574 a c d e f g t) h
    have q3562:= fun a b c d e f g=> q3561 a b (fun t=>q203 b t f) c d e f g
    have q3563:= fun a b c d e f=> q3562 a b (fun t=>q222 t e) c d e f
    have q3564:= fun a b c d e=> q446 a (fun t=>q3563 a b c d t e)
    have q3565:= fun a b c d e f g=> q3564 (fun t=>q148 t a b c) d e f g
    have q3566:= fun a b c d e f g=> q451 (fun t=>q3565 a t b c d e f) g
    have q3567:= fun a b c d e f g=> q3566 a c d e f g (fun t=>q3560 b d t)
    have q3568:= fun a b c d e f=> q3567 a b c d e (fun t=>q244 d e t f) f
    have q3569:= fun a b c d e=> q450 b (fun t=>q3568 a b c d e t)
    have q3570:= fun a b c d e=> q445 a (fun t=>q3569 b c d e t)
    have q3571:= fun a b c d=> q3570 (fun t=>q2563 t) a b c d
    have q3572:= fun a b c=> q3540 (fun t=>q3571 a b t c)
    have q3573:= fun a b c=> q449 (fun t=>q3572 t a b) c
    have q3574:= fun a b=> q3573 a b (fun t=>q3555 b t)
    have q3575:= fun a b c d=> q451 b (fun t=>q3541 a c d t)
    have q3576:= fun a b c d e f=> q3575 (fun t=>q151 t a b d) c e f
    have q3577:= fun a b c d e=> q3576 a b (fun t=>q145 a b t c) c d e
    have q3578:= fun a b c d=> q3574 (fun t=>q3577 a t b c d) c
    have q3579:= fun a b c d=> q449 (fun t=>q3578 t a b c) d
    have q3580:= fun a b c=> q3579 a b c (fun t=>q3555 b t)
    have q3581:= fun a b c=> q445 a (fun t=>q3580 b c t)
    have q3582:= fun a b=> q3581 (fun t=>q2563 t) a b
    have q3583:= fun a=> q3540 (fun t=>q3582 t a)
    have q3584:= fun a b c d e f=> q642 a b (fun t=>q202 t c f) d e
    have q3585:= fun a b c d e f g=> q345 b (fun t=>q3584 a c t e f g) d e f g
    have q3586:= fun a b c d e f=> q440 (fun t=>q3585 t a b c d e f) b
    have q3587:= fun a b c d e=> q3586 a (fun t=>q3583 t) b c d e
    have q3588:= fun a b c d=> q3587 a (fun t=>q287 t d) b c d
    have q3589:= fun a b c d e f g=> q1977 a b (fun t=>q237 t c d g) e f
    have q3590:= fun a b c d e f g h=> q376 b (fun t=>q3589 a c d t e f h) e f g h
    have q3591:= fun a b c d e f g h=> q445 b (fun t=>q3590 a c d t e f g h)
    have q3592:= fun a b c d e f g=> q3591 a (fun t=>q2563 t) b c d e f g
    have q3593:= fun a b c d e f=> q440 (fun t=>q3592 t a b c d e f) b
    have q3594:= fun a b c d e=> q3593 a (fun t=>q3583 t) b c d e
    have q3595:= fun a b c d=> q450 a (fun t=>q3594 a b c d t)
    have q3596:= fun a b c d e=> q3042 (fun t=>q15 a t b) b c d e
    have q3597:= fun a b c d e=> q440 (fun t=>q3596 t a b c e) d
    have q3598:= fun a b c d=> q3597 a b c (fun t=>q3583 t) d
    have q3599:= fun a b c d e=> q3598 a b (fun t=>q315 t c e) d
    have q3600:= fun a b c d e=> q448 (fun t=>q3599 a t c d e) b
    have q3601:= fun a b c d=> q3600 a (fun t=>q307 t b d) b c d
    have q3602:= fun a b c d e f=> q3595 b (fun t=>q3601 a t c f) d e
    have q3603:= fun a b c d e=> q3602 a b c (fun t=>q363 t e) d e
    have q3604:= fun a b c d=> q3603 a b (fun t=>q3542 b t) c d
    have q3605:= fun a b c d e=> q3604 a b (fun t=>q369 c t d e) d
    have q3606:= fun a b c d e=> q445 a (fun t=>q3605 b c t d e)
    have q3607:= fun a b c d=> q3606 (fun t=>q2563 t) a b c d
    have q3608:= fun a b c=> q450 b (fun t=>q3607 a b t c)
    have q3609:= fun a b c d e f=> q3411 a b c (fun t=>q81 a t d) e f
    have q3610:= fun a b c d e f=> q449 (fun t=>q3609 a b c t d e) f
    have q3611:= fun a b c d e f=> q440 (fun t=>q3610 t a b c e f) d
    have q3612:= fun a b c d e=> q3611 a b c (fun t=>q3583 t) d e
    have q3613:= fun a b c d e f=> q101 a b (fun t=>q729 t c d e) c f
    have q3614:= fun a b c d e f g h=> q2364 b f (fun t=>q3613 a c d e t g) h
    have q3615:= fun a b c d e f g=> q449 (fun t=>q3614 a b c t d e f g) f
    have q3616:= fun a b c d e f=> q448 b (fun t=>q3615 a b c t d e f)
    have q3617:= fun a b c d e f g=> q3616 a b c (fun t=>q307 d t g) e f
    have q3618:= fun a b c d e f=> q448 b (fun t=>q3617 a b c t d e f)
    have q3619:= fun a b c d e f g h=> q3618 a (fun t=>q3612 b t d e f) c f g h
    have q3620:= fun a b c d e f g h i=> q3619 b c (fun t=>q81 a t d) e f g h i
    have q3621:= fun a b c d e f g h i=> q3620 a b c d (fun t=>q352 t g i) e f h i
    have q3622:= fun a b c d e f g h=> q3621 a b c d (fun t=>q350 t f h) e f g h
    have q3623:= fun a b c d e f g h=> q440 (fun t=>q3622 t a b c e f g h) d
    have q3624:= fun a b c d e f g=> q3623 a b c (fun t=>q3583 t) d e f g
    have q3625:= fun a b c d e f g h=> q3624 a b c e f (fun t=>q369 d t g h) g
    have q3626:= fun a b c d e f g h=> q445 b (fun t=>q3625 a c d t e f g h)
    have q3627:= fun a b c d e f g=> q3626 a (fun t=>q2563 t) b c d e f g
    have q3628:= fun a b c d e f=> q449 (fun t=>q3627 a b t c d e f) c
    have q3629:= fun a b c d e f g=> q2639 a b c e (fun t=>q295 d t f) f g
    have q3630:= fun a b c d e f g=> q375 a c (fun t=>q3629 a b c t d f g) d e f
    have q3631:= fun a b c d e f=> q3630 a b c d (fun t=>q369 b t e f) e f
    have q3632:= fun a b c d e f=> q2898 b (fun t=>q3628 a t c d e f) e f
    have q3633:= fun a b c d e f=> q3632 (fun t=>q6 t b) a c d e f
    have q3634:= fun a b c d e f=> q3633 a b (fun t=>q205 b c t) d e f
    have q3635:= fun a b c d e f g h=> q480 a (fun t=>q3634 a t e f g h) b c d e h
    have q3636:= fun a b c d e f g=> q3635 a (fun t=>q222 t d) b c d e f g
    have q3637:= fun a b c d e f g=> q3631 b c d (fun t=>q3636 a c d e t f g) f g
    have q3638:= fun a b c d e f=> q3637 a b c (fun t=>q240 c t d e) d e f
    have q3639:= fun a b c d e=> q446 a (fun t=>q3638 a b c t d e)
    have q3640:= fun a b c d=> q3639 (fun t=>q3608 t a d) a b c d
    have q3641:= fun a b c d=> q445 a (fun t=>q3640 b t c d)
    have q3642:= fun a b c=> q3641 (fun t=>q2563 t) a b c
    have q3643:= fun a b=> q450 a (fun t=>q3642 a t b)
    have q3644:= fun a b c d e f g h i=> q2653 a b c d e f g h (fun t=>q363 t i)
    have q3645:= fun a b c d e f g h=> q277 b d e (fun t=>q3644 a b c d e t f g h) f g
    have q3646:= fun a b c d e f g h i=> q3645 a b c d f (fun t=>q268 e t g i) g h
    have q3647:= fun a b c d e f g h=> q3646 a b c d e (fun t=>q240 e t f g) f g h
    have q3648:= fun a b c d e f g=> q3647 a b c (fun t=>q222 t e) d e f g
    have q3649:= fun a b c d e f=> q446 b (fun t=>q3648 a b c d t e f)
    have q3650:= fun a b=> q449 a (fun t=>q2654 t b)
    have q3651:= fun a b c d=> q3650 (fun t=>q148 a t b c) d
    have q3652:= fun a b c=> q3540 (fun t=>q3651 a b t c)
    have q3653:= fun a b c=> q450 b (fun t=>q3652 a c t)
    have q3654:= fun a b c=> q451 (fun t=>q3653 a b t) c
    have q3655:= fun a b=> q3654 a b (fun t=>q3643 b t)
    have q3656:= fun a b c d e f g h=> q3253 a b c d g (fun t=>q491 e f t h)
    have q3657:= fun a b c d e f g h=> q443 (fun t=>q3656 a b t c d f g h) e
    have q3658:= fun a b c d e f g h i=> q3657 a b c (fun t=>q201 t d g) e f h i
    have q3659:= fun a b c d e f g h=> q3658 a b c d e f g (fun t=>q163 d t) h
    have q3660:= fun a b c d e f g=> q3659 a b (fun t=>q159 t c) c d e f g
    have q3661:= fun a b c d e f g=> q3660 a b c (fun t=>q266 t d e f) e f g
    have q3662:= fun a b c d e f g h i j=> q388 c f i j (fun t=>q3661 a b d e g h t)
    have q3663:= fun a b c d e f g h i j k l=> q274 c (fun t=>q3662 a b d t f h i j k l) e g h j
    have q3664:= fun a b c d e f g h i j k=> q277 c e g h (fun t=>q3663 a b c d e f g h t i j k) i
    have q3665:= fun a b c d e f g h i j k l=> q3664 a b c d g h i (fun t=>q3256 e f t j) j k l
    have q3666:= fun a b c d e f g h i j k=> q290 (fun t=>q3665 a b c d t e f g h i j k) j k
    have q3667:= fun a b c d e f g h i j=> q3666 a b c d e f g h i (fun t=>q3032 c e h t j) j
    have q3668:= fun a b c d e f g h i j=> q3667 a b c d e f g h i (fun t=>q363 t j)
    have q3669:= fun a b c d e f g h i j k l=> q3668 a b c (fun t=>q143 d t e f) g h i j k l
    have q3670:= fun a b c d e f g h i j k l=> q3669 a (fun t=>q16 b t d) c d e f g h i j k l
    have q3671:= fun a b c d e f g h i j k l=> q449 (fun t=>q3670 a b c t d e f g h i j l) k
    have q3672:= fun a b c d e f g h i j k l=> q3671 a b c e f g h i j k (fun t=>q3542 d t) l
    have q3673:= fun a b c d e f g h i j k=> q3672 a b c d e f g h i (fun t=>q240 i t j k) j k
    have q3674:= fun a b c d e f g h i j=> q3673 a b c d e f g (fun t=>q222 t i) h i j
    have q3675:= fun a b c d e f g h i=> q446 c (fun t=>q3674 a b c d e f g h t i)
    have q3676:= fun a b c d e f g h=> q3675 a b (fun t=>q3655 t c) c d e f g h
    have q3677:= fun a b c d e f g h=> q451 (fun t=>q3676 a b c t d e f g) h
    have q3678:= fun a b c d e f g=> q3677 a b c d e f g (fun t=>q3643 c t)
    have q3679:= fun a b c d e f=> q450 c (fun t=>q3678 a b c d e f t)
    have q3680:= fun a b c d e f=> q445 c (fun t=>q3679 a b d e f t)
    have q3681:= fun a b c d e=> q3680 a b (fun t=>q2563 t) c d e
    have q3682:= fun a b c d=> q3540 (fun t=>q3681 a b c t d)
    have q3683:= fun a b c=> q3682 (fun t=>q2 t a) a b c
    have q3684:= fun a b=> q440 (fun t=>q3683 t a b) b
    have q3685:= fun a=> q3684 a (fun t=>q3583 t)
    have q3686:= fun a b c d e f=> q451 c (fun t=>q3649 a b d e f t)
    have q3687:= fun a b c d e f g h=> q3686 a (fun t=>q151 t b c e) d f g h
    have q3688:= fun a b c d e f g=> q3687 a b c (fun t=>q145 b c t d) d e f g
    have q3689:= fun a b c d e f g=> q449 (fun t=>q3688 a t b c d e g) f
    have q3690:= fun a b c d e f=> q3689 a b c d e (fun t=>q2654 t f) f
    have q3691:= fun a b c d e f=> q445 b (fun t=>q3690 a c d e t f)
    have q3692:= fun a b c d e=> q3691 a (fun t=>q2563 t) b c d e
    have q3693:= fun a b c d=> q3540 (fun t=>q3692 a b t c d)
    have q3694:= fun a b c=> q440 (fun t=>q3693 t a b c) b
    have q3695:= fun a b=> q3694 a (fun t=>q3583 t) b
    have q3696:= fun a=> q3685 (fun t=>q3695 t a)
    have q3697:= fun a b c d e f g=> q519 a b c (fun t=>q85 t e g) d f
    have q3698:= fun a b c d e f g h=> q1922 (fun t=>q3697 a t b c d e f) g h
    have q3699:= fun a b c d e f g h=> q3698 (fun t=>q2 t a) b c d e f g h
    have q3700:= fun a b c d e f g h=> q440 (fun t=>q3699 t a b c e f g h) d
    have q3701:= fun a b c d e f g=> q3700 a b c (fun t=>q3583 t) d e f g
    have q3702:= fun a b c d e f=> q3701 a b c (fun t=>q309 t d e) d e f
    have q3703:= fun a b c d e f=> q448 (fun t=>q3702 t a b d e f) c
    have q3704:= fun a b c d e=> q3703 a b (fun t=>q305 t c d) c d e
    have q3705:= fun a b c d e f=> q3588 a (fun t=>q3704 b c t e f) d e
    have q3706:= fun a b c d e=> q3705 a b c (fun t=>q322 t d) d e
    have q3707:= fun a b c d e f=> q3706 (fun t=>q151 a t c d) b c e f
    have q3708:= fun a b c d e=> q3685 (fun t=>q3707 a b t c d e)
    have q3709:= fun a b c d=> q3540 (fun t=>q3708 a b t c d)
    have q3710:= fun a b c d e f g h i=> q362 e f g h (fun t=>q1387 a b c d t i)
    have q3711:= fun a b c d e f g h i j=> q3710 a b c d f g h (fun t=>q942 e t i) j
    have q3712:= fun a b c d e f g h i j=> q3709 c (fun t=>q3711 a b c d t e f g i j) h j
    have q3713:= fun a b c d e f g h i j=> q3712 (fun t=>q2 t a) b c d e f g h i j
    have q3714:= fun a b c d e f g h i=> q3713 a b c d e f g h (fun t=>q3696 t) i
    have q3715:= fun a b c d e f g h=> q3714 a b c d e f (fun t=>q287 t g) g h
    have q3716:= fun a b c d e f g h i=> q3715 a b c d (fun t=>q150 c t e f) g h i
    have q3717:= fun a b c d e f g h=> q3716 a (fun t=>q15 a t b) b c d e f g h
    have q3718:= fun a b c d e f g h=> q440 (fun t=>q3717 t a b c d f g h) e
    have q3719:= fun a b c d e f g=> q3718 a b c d (fun t=>q3583 t) e f g
    have q3720:= fun a b c d e f=> q1922 (fun t=>q3719 a t b c d e f) e f
    have q3721:= fun a b c d e=> q3685 (fun t=>q3720 a t b c d e)
    have q3722:= fun a b c d=> q3540 (fun t=>q3721 a t b c d)
    have q3723:= fun a b c d e f g=> q519 a c d e (fun t=>q109 b t f) g
    have q3724:= fun a b c d e f g=> q441 (fun t=>q3723 a t b c d e g) f
    have q3725:= fun a b c d e f g=> q3724 a b c d e (fun t=>q221 t f) g
    have q3726:= fun a b c d e f g=> q3725 (fun t=>q2 t a) b c d e f g
    have q3727:= fun a b c d e f g=> q440 (fun t=>q3726 t a b c d f g) e
    have q3728:= fun a b c d e f=> q3727 a b c d (fun t=>q3583 t) e f
    have q3729:= fun a b c d e=> q3685 (fun t=>q3728 a b c t d e)
    have q3730:= fun a b c d e f g=> q3722 a (fun t=>q3729 b c d t e) f g
    have q3731:= fun a b c d e f g=> q448 (fun t=>q3730 a b t c d f g) e
    have q3732:= fun a b c d e f g=> q3731 a b c d (fun t=>q305 t e f) f g
    have q3733:= fun a b c d e f=> q3732 a b c (fun t=>q309 t d e) d e f
    have q3734:= fun a b c d e f=> q3733 a b (fun t=>q85 t c d) d e f
    have q3735:= fun a b c d e f g=> q3588 c (fun t=>q3734 a b d t f g) e f
    have q3736:= fun a b c d e f g=> q3735 a b (fun t=>q151 a t c d) c e f g
    have q3737:= fun a b c d e f=> q3736 a b c d (fun t=>q322 t e) e f
    have q3738:= fun a b c d e=> q3685 (fun t=>q3737 a b t c d e)
    have q3739:= fun a b c d=> q3540 (fun t=>q3738 a b t c d)
    have q3740:= fun a b c=> q1922 (fun t=>q3739 a t b c) b c
    have q3741:= fun a b c d e f g=> q448 (fun t=>q3723 a b c t d e f) g
    have q3742:= fun a b c d e f g h=> q3741 a b c d e f (fun t=>q305 t g h)
    have q3743:= fun a b c d e f g=> q3742 a b c d e (fun t=>q309 t f g) f g
    have q3744:= fun a b c d e f=> q3743 a b c (fun t=>q85 t d e) d e f
    have q3745:= fun a b c d e f=> q441 (fun t=>q3744 a t b c e f) d
    have q3746:= fun a b c d e f g h=> q2730 d f g (fun t=>q3745 a b c e t h)
    have q3747:= fun a b c d e f g h i j=> q3746 a b c d (fun t=>q238 t f g i) e h j
    have q3748:= fun a b c d e f g h i=> q3747 a b c d (fun t=>q226 t f g h) e f g h i
    have q3749:= fun a b c d e f g h i j k=> q520 b f (fun t=>q3748 a c d e g t h j k) i j
    have q3750:= fun a b c d e f g h i j k=> q276 b f g (fun t=>q3749 a b c d e f h t i j k) i j
    have q3751:= fun a b c d e f g h i j=> q3750 a b c d e (fun t=>q205 t i j) f g h i j
    have q3752:= fun a b c d e f g h i j=> q3751 a b c d e f g (fun t=>q268 g t h j) h i
    have q3753:= fun a b c d e f g h i=> q3752 a b c d e (fun t=>q222 t g) f g h i
    have q3754:= fun a b c d e f g h=> q446 b (fun t=>q3753 a b c d e f t g h)
    have q3755:= fun a b c d e f g=> q3754 a (fun t=>q3740 t f g) b c d e f g
    have q3756:= fun a b c d e f=> q1922 (fun t=>q3755 a t b c d e f) e f
    have q3757:= fun a b c d e f=> q445 b (fun t=>q3756 a c d t e f)
    have q3758:= fun a b c d e=> q3757 a (fun t=>q2563 t) b c d e
    have q3759:= fun a b c d e=> q3758 (fun t=>q2 t a) b c d e
    have q3760:= fun a b c d=> q440 (fun t=>q3759 t a b c d) b
    have q3761:= fun a b c=> q3760 a (fun t=>q3583 t) b c
    have q3762:= fun a b=> q3685 (fun t=>q3761 t a b)
    have q3763:= fun a b c d e f g=> q483 a c d (fun t=>q2129 b t f) e g
    have q3764:= fun a b c d e f g h=> q3763 b (fun t=>q1183 a b t c d e f h) d e f g h
    have q3765:= fun a b c d e f g=> q440 (fun t=>q3764 t a b c d e f g) b
    have q3766:= fun a b c d e f=> q3765 a (fun t=>q3583 t) b c d e f
    have q3767:= fun a b c d e=> q3766 a (fun t=>q222 t c) b c d e
    have q3768:= fun a b c d=> q446 a (fun t=>q3767 a b t c d)
    have q3769:= fun a b c d e f=> q3768 (fun t=>q146 t a b c) d e f
    have q3770:= fun a b c d e=> q3769 a b c d (fun t=>q322 t e) e
    have q3771:= fun a b c d e=> q451 (fun t=>q3770 a t b c d) e
    have q3772:= fun a b c d=> q3771 a b c d (fun t=>q3762 d t)
    have q3773:= fun a b c=> q3540 (fun t=>q3772 a t b c)
    have q3774:= fun a b=> q3685 (fun t=>q3773 t a b)
    have q3775:= fun a b c d e f g h=> q3774 (fun t=>q3400 a b c d e t f g) h
    have q3776:= fun a b c d e f g=> q3775 a b c d e f (fun t=>q322 t g) g
    have q3777:= fun a b c d e f=> q3776 a b (fun t=>q205 t e f) c d e f
    have q3778:= fun a b c d e=> q3777 a b (fun t=>q222 t d) c d e
    have q3779:= fun a b c d=> q446 a (fun t=>q3778 a b c t d)
    have q3780:= fun a b c d e f=> q3779 (fun t=>q146 t a b c) d e f
    have q3781:= fun a b c d e f=> q451 (fun t=>q3780 a t b c d e) f
    have q3782:= fun a b c d e=> q3781 a b c d e (fun t=>q3762 e t)
    have q3783:= fun a b c d e=> q445 a (fun t=>q3782 b c d t e)
    have q3784:= fun a b c d=> q3783 (fun t=>q2563 t) a b c d
    have q3785:= fun a b c=> q3540 (fun t=>q3784 a t b c)
    have q3786:= fun a b=> q3785 a (fun t=>q3583 t) b
    have q3787:= fun a=> q3685 (fun t=>q3786 t a)
    have q3788:= fun a b c d e f g h=> q1985 a b c d e f h (fun t=>q385 g t)
    have q3789:= fun a b c d e f g h=> q3788 a b c d (fun t=>q262 t f h) e f g
    have q3790:= fun a b c d e f g=> q277 b d e (fun t=>q3789 a b c d e t f g) f g
    have q3791:= fun a b c d e f=> q440 (fun t=>q3790 t a b c d e f) b
    have q3792:= fun a b c d e=> q3791 a (fun t=>q3583 t) b c d e
    have q3793:= fun a b c d=> q3792 a (fun t=>q222 t d) b c d
    have q3794:= fun a b c d e=> q3793 a c (fun t=>q268 b t d e) d
    have q3795:= fun a b c d=> q446 a (fun t=>q3794 a b c t d)
    have q3796:= fun a b c d e f=> q3795 (fun t=>q151 t a b c) d e f
    have q3797:= fun a b c d e f=> q451 c (fun t=>q3796 a b d e f t)
    have q3798:= fun a b c d e=> q3797 a b (fun t=>q145 a b t c) c d e
    have q3799:= fun a b c d e=> q449 (fun t=>q3798 t a b c d) e
    have q3800:= fun a b c d=> q3799 a b c d (fun t=>q3787 t)
    have q3801:= fun a b c=> q3540 (fun t=>q3800 a t b c)
    have q3802:= fun a b=> q3685 (fun t=>q3801 t a b)
    have q3803:= fun a b=> q445 a (fun t=>q3802 t b)
    have q3804:= fun a=> q3803 (fun t=>q2563 t) a
    have q3805:= fun a b c d e f g=> q2411 a b (fun t=>q241 t e f g) c d
    have q3806:= fun a b c d e f g=> q444 (fun t=>q3805 a t b c e f g) d
    have q3807:= fun a b c d e f=> q3806 a b c (fun t=>q235 t d e f) d e f
    have q3808:= fun a b c d e=> q441 (fun t=>q3807 t a b c d e) b
    have q3809:= fun a b c d=> q3808 a (fun t=>q238 t b c d) b c d
    have q3810:= fun a b c=> q3804 (fun t=>q3809 a b t c)
    have q3811:= fun a b c=> q446 a (fun t=>q3810 b c t)
    have q3812:= fun a b c d e=> q3811 (fun t=>q151 t a c d) b e
    have q3813:= fun a b c d e=> q449 (fun t=>q3812 t a b c d) e
    have q3814:= fun a b c d=> q3813 a b c d (fun t=>q3787 t)
    have q3815:= fun a b c=> q3685 (fun t=>q3814 a t b c)
    have q3816:= fun a b=> q3540 (fun t=>q3815 a t b)
    have q3817:= fun a b=> q445 a (fun t=>q3816 b t)
    have q3818:= fun a=> q3817 (fun t=>q2563 t) a
    have q3819:= fun a b=> q3818 (fun t=>q109 a t b)
    have q3820:= fun a b=> q441 (fun t=>q3819 t a) b
    have q3821:= fun a b c d=> q3820 a (fun t=>q238 t b c d)
    have q3822:= fun a b c=> q3804 (fun t=>q3821 a b t c)
    have q3823:= fun a b c=> q446 a (fun t=>q3822 b c t)
    have q3824:= fun a b c d=> q3823 (fun t=>q151 t a b c) b d
    have q3825:= fun a b c d=> q449 (fun t=>q3824 t a b c) d
    have q3826:= fun a b c=> q3825 a b c (fun t=>q3787 t)
    have q3827:= fun a b=> q3685 (fun t=>q3826 t a b)
    have q3828:= fun a=> q3540 (fun t=>q3827 t a)
    have q3829:= fun a=> q445 a (fun t=>q3828 t)
    have q3830:= q3829 (fun t=>q2563 t)
    exact q3830
  dsimp only
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact p601085
