import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace LeafLink
def Sat (f : Nat → Bool) (m : Nat):= ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat):= (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k):= by
  obtain ⟨i,h,e⟩:= a
  obtain ⟨j,g,d⟩:= b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
theorem refute {f : Nat → Bool} (h : Sat f 0) : False:= by
  obtain ⟨i,a,_⟩:= h
  simp at a
def Reject (f : Nat → Prop) (x : Nat) : Prop:= if x%2 == 0 then ¬f (x/2) else f (x/2)
def Holds (f : Nat → Prop) (m : Nat) : Prop:= Sat (fun n => @decide (f n) (Classical.propDecidable _)) m
theorem grow {f : Nat → Prop} (x : Nat) {m : Nat} (h : Reject f x → Holds f m) : Holds f (2^x ||| m):= by
  by_cases a : Reject f x
  · obtain ⟨i,t,b⟩:= h a
    exact ⟨i,by simp [Nat.testBit_or,t],b⟩
  refine ⟨x,by simp [Nat.testBit_or],?_⟩
  unfold Reject at a
  split at a
  · rename_i e
    rw [e]
    exact @decide_eq_true (f (x/2)) (Classical.propDecidable _) (Classical.byContradiction a)
  · rename_i e
    have eq:= Bool.eq_false_iff.mpr e
    rw [eq]
    exact @decide_eq_false (f (x/2)) (Classical.propDecidable _) a
theorem R {f : Nat → Prop} {x y : Nat} (a : Holds f x) (b : Holds f y) (k : Nat) : Holds f (merge x y k):= correct a b k
theorem finish {f : Nat → Prop} (h : Holds f 0) : False:= refute h
theorem L2 (f : Nat → Prop) (a0 a1 : Nat) (h : Reject f a0 → Reject f a1 → False) : Holds f (2^a0 ||| (2^a1 ||| (0))) :=
  grow a0 (fun u0 => grow a1 (fun u1 => False.elim (h u0 u1)))
theorem L3 (f : Nat → Prop) (a0 a1 a2 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (0)))) :=
  grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => False.elim (h u0 u1 u2))))
theorem L4 (f : Nat → Prop) (a0 a1 a2 a3 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → Reject f a3 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (2^a3 ||| (0))))) :=
  grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => grow a3 (fun u3 => False.elim (h u0 u1 u2 u3)))))
theorem L5 (f : Nat → Prop) (a0 a1 a2 a3 a4 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → Reject f a3 → Reject f a4 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (2^a3 ||| (2^a4 ||| (0)))))) :=
  grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => grow a3 (fun u3 => grow a4 (fun u4 => False.elim (h u0 u1 u2 u3 u4))))))
theorem L6 (f : Nat → Prop) (a0 a1 a2 a3 a4 a5 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → Reject f a3 → Reject f a4 → Reject f a5 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (2^a3 ||| (2^a4 ||| (2^a5 ||| (0))))))) :=
  grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => grow a3 (fun u3 => grow a4 (fun u4 => grow a5 (fun u5 => False.elim (h u0 u1 u2 u3 u4 u5)))))))
theorem L7 (f : Nat → Prop) (a0 a1 a2 a3 a4 a5 a6 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → Reject f a3 → Reject f a4 → Reject f a5 → Reject f a6 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (2^a3 ||| (2^a4 ||| (2^a5 ||| (2^a6 ||| (0)))))))) :=
  grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => grow a3 (fun u3 => grow a4 (fun u4 => grow a5 (fun u5 => grow a6 (fun u6 => False.elim (h u0 u1 u2 u3 u4 u5 u6))))))))
theorem L8 (f : Nat → Prop) (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → Reject f a3 → Reject f a4 → Reject f a5 → Reject f a6 → Reject f a7 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (2^a3 ||| (2^a4 ||| (2^a5 ||| (2^a6 ||| (2^a7 ||| (0))))))))) :=
  grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => grow a3 (fun u3 => grow a4 (fun u4 => grow a5 (fun u5 => grow a6 (fun u6 => grow a7 (fun u7 => False.elim (h u0 u1 u2 u3 u4 u5 u6 u7)))))))))
set_option maxHeartbeats 4000000 in
theorem budget (adjacent : Nat → Nat → Bool) (odd : Nat → Bool)
    (pool : Nat → Nat → Nat → Bool)
    (ident : ∀ i j u, pool i j u = (adjacent 0 u || adjacent 12 u || adjacent 48 u || u == i || u == j)) (w : List Nat) (x y : Nat)
    (bal : ((List.range 64).filter fun u => !w.contains u).countP (fun u => odd u == true) = 9)
    (a : w.countP (adjacent 0) ≤ 2) (b : w.countP (adjacent 12) ≤ 2)
    (c : w.countP (adjacent 48) ≤ 2) (hx : x ∉ w) (hy : y ∉ w) :
    ((List.range 64).filter odd).countP (pool x y) ≤ 15:= by
  have cover (l : List Nat) :
      l.countP (pool x y) ≤ (l.filter fun u => !w.contains u).length +
      (l.filter w.contains).countP (adjacent 0) + (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48):= by
    induction l with
    | nil => simp
    | cons u l ih =>
      have step : (if pool x y u then 1 else 0) ≤ (if w.contains u then
          (if adjacent 0 u then 1 else 0)+(if adjacent 12 u then 1 else 0)+(if adjacent 48 u then 1 else 0) else 1):= by
        split
        · rename_i ok
          split
          · rename_i mem
            have m:= List.contains_iff_mem.mp mem
            simp [ident,show u ≠ x by intro e; exact hx (e ▸ m),show u ≠ y by intro e; exact hy (e ▸ m)] at ok
            split <;> split <;> split <;> simp_all
          · omega
        · omega
      cases e : w.contains u <;> simp only [List.filter_cons,List.countP_cons,List.length_cons,e,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true] at * <;> omega
  let l:= (List.range 64).filter odd
  have sub (p : Nat → Bool) : (l.filter w.contains).countP p ≤ w.countP p:= by
    have nd : l.Nodup:= List.nodup_range.sublist List.filter_sublist
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
    intro u hu
    obtain ⟨mem,ok⟩:= List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp (List.mem_filter.mp mem).2,ok⟩
  have bound : (l.filter fun u => !w.contains u).length = 9:= by
    simpa [l,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
  exact Nat.le_trans (cover l) (by have:= sub (adjacent 0); have x1:= sub (adjacent 12); have x2:= sub (adjacent 48); omega)

set_option maxHeartbeats 4000000 in
theorem tight (adjacent : Nat → Nat → Bool) (odd : Nat → Bool)
    (pool : Nat → Nat → Nat → Bool)
    (ident : ∀ i j u, pool i j u = (adjacent 0 u || adjacent 12 u || adjacent 48 u || u == i || u == j)) (w : List Nat) (x y : Nat)
    (bal : ((List.range 64).filter fun u => !w.contains u).countP (fun u => odd u == true) = 9)
    (a : w.countP (adjacent 0) ≤ 1) (b : w.countP (adjacent 12) ≤ 2)
    (c : w.countP (adjacent 48) ≤ 2) (hx : x ∉ w) (hy : y ∉ w) :
    ((List.range 64).filter odd).countP (pool x y) ≤ 14:= by
  have cover (l : List Nat) :
      l.countP (pool x y) ≤ (l.filter fun u => !w.contains u).length +
      (l.filter w.contains).countP (adjacent 0) + (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48):= by
    induction l with
    | nil => simp
    | cons u l ih =>
      have step : (if pool x y u then 1 else 0) ≤ (if w.contains u then
          (if adjacent 0 u then 1 else 0)+(if adjacent 12 u then 1 else 0)+(if adjacent 48 u then 1 else 0) else 1):= by
        split
        · rename_i ok
          split
          · rename_i mem
            have m:= List.contains_iff_mem.mp mem
            simp [ident,show u ≠ x by intro e; exact hx (e ▸ m),show u ≠ y by intro e; exact hy (e ▸ m)] at ok
            split <;> split <;> split <;> simp_all
          · omega
        · omega
      cases e : w.contains u <;> simp only [List.filter_cons,List.countP_cons,List.length_cons,e,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true] at * <;> omega
  let l:= (List.range 64).filter odd
  have sub (p : Nat → Bool) : (l.filter w.contains).countP p ≤ w.countP p:= by
    have nd : l.Nodup:= List.nodup_range.sublist List.filter_sublist
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
    intro u hu
    obtain ⟨mem,ok⟩:= List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp (List.mem_filter.mp mem).2,ok⟩
  have bound : (l.filter fun u => !w.contains u).length = 9:= by
    simpa [l,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
  exact Nat.le_trans (cover l) (by have:= sub (adjacent 0); have x1:= sub (adjacent 12); have x2:= sub (adjacent 48); omega)

set_option maxHeartbeats 4000000 in
theorem strictBound (adjacent : Nat → Nat → Bool) (odd : Nat → Bool)
    (pool : Nat → Nat → Nat → Bool)
    (ident : ∀ i j u, pool i j u = (adjacent 0 u || adjacent 12 u || adjacent 48 u || u == i || u == j)) (w : List Nat) (x y : Nat)
    (bal : ((List.range 64).filter fun u => !w.contains u).countP (fun u => odd u == true) = 9)
    (a : w.countP (adjacent 0) ≤ 0) (b : w.countP (adjacent 12) ≤ 2)
    (c : w.countP (adjacent 48) ≤ 2) (hx : x ∉ w) (hy : y ∉ w) :
    ((List.range 64).filter odd).countP (pool x y) ≤ 13:= by
  have cover (l : List Nat) :
      l.countP (pool x y) ≤ (l.filter fun u => !w.contains u).length +
      (l.filter w.contains).countP (adjacent 0) + (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48):= by
    induction l with
    | nil => simp
    | cons u l ih =>
      have step : (if pool x y u then 1 else 0) ≤ (if w.contains u then
          (if adjacent 0 u then 1 else 0)+(if adjacent 12 u then 1 else 0)+(if adjacent 48 u then 1 else 0) else 1):= by
        split
        · rename_i ok
          split
          · rename_i mem
            have m:= List.contains_iff_mem.mp mem
            simp [ident,show u ≠ x by intro e; exact hx (e ▸ m),show u ≠ y by intro e; exact hy (e ▸ m)] at ok
            split <;> split <;> split <;> simp_all
          · omega
        · omega
      cases e : w.contains u <;> simp only [List.filter_cons,List.countP_cons,List.length_cons,e,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true] at * <;> omega
  let l:= (List.range 64).filter odd
  have sub (p : Nat → Bool) : (l.filter w.contains).countP p ≤ w.countP p:= by
    have nd : l.Nodup:= List.nodup_range.sublist List.filter_sublist
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
    intro u hu
    obtain ⟨mem,ok⟩:= List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp (List.mem_filter.mp mem).2,ok⟩
  have bound : (l.filter fun u => !w.contains u).length = 9:= by
    simpa [l,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
  exact Nat.le_trans (cover l) (by have:= sub (adjacent 0); have x1:= sub (adjacent 12); have x2:= sub (adjacent 48); omega)


end LeafLink
open LeafLink
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3:= by
  intro z w d h
  dsimp only
  intro h27
  let f:= fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
  have edge:= h.2.1
  have sub : ([0,12,48,7] : List Nat) ⊆ d:= h.2.2.2.2.2.2.2.2.2.2.2
  have basePin (x : Nat) (m : x ∈ [0,12,48,7]) (lt : x < 64) : f (x+1):= by
    obtain ⟨i,j,_,a,b,c⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp (sub m)
    simp only [f,if_pos (show x+1 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · exact ⟨i,by omega,by rw [if_pos e];omega⟩
    have e' : (z j).1=(z 0).1:= by
      revert c e
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    exact ⟨j,by omega,by rw [if_pos e'];omega⟩
  have alt (x : Nat) (m : x ∈ [0,12,48,7]) (lt : x < 64) : f (x+65):= by
    obtain ⟨i,j,_,a,b,c⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp (sub m)
    simp only [f,if_pos (show x+65 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · have ne : (z j).1 ≠ (z 0).1:= fun eq => c (e.trans eq.symm)
      exact ⟨j,by omega,by rw [if_neg ne];omega⟩
    exact ⟨i,by omega,by rw [if_neg e];omega⟩
  have upper (x a b c : Nat) (ok : x ≤ 128 ∧ a ≤ 128 ∧ b ≤ 128 ∧ c ≤ 128 ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      (∀ y ∈ [a,b,c], ((x-1)/64≠(y-1)/64 ∧ (x-1)%64=(y-1)%64) ∨ (x-1)/64=(y-1)/64 ∧ [1,2,4,8,16,32].contains (((x-1)%64) ^^^ ((y-1)%64)) = true))
      (hx : f x) (ha : f a) (hb : f b) (hc : f c) : False:= by
    obtain ⟨bx,ba,bb,bc,ab,ac,bd,pa,pb,pc,near⟩:= ok
    simp only [f, if_pos bx, if_pos ba, if_pos bb, if_pos bc] at hx ha hb hc
    obtain ⟨i,xi,si⟩:= hx
    have next (y : Nat) (hy : y ∈ [a,b,c]) (j : Fin 52) (yj : (z j).2.val=(y-1)%64)
        (sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=(y-1)/64) :
        i.val+1=j.val ∨ j.val+1=i.val:= by
      apply (edge i j).mp
      rcases near y hy with ⟨ne,eq⟩|⟨e,r⟩
      · right; refine ⟨?_,Fin.ext (xi.trans (eq.trans yj.symm))⟩
        intro t; rw [t] at si; exact ne (si.symm.trans sj)
      left
      refine ⟨?_,by rw [xi,yj]; exact r⟩
      have eq:= si.trans (e.trans sj.symm)
      revert eq
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    obtain ⟨u,au,su⟩:= ha
    obtain ⟨v,bv,sv⟩:= hb
    obtain ⟨t,ct,st⟩:= hc
    have u1:= next a (by simp) u au su
    have Zaa:= next b (by simp) v bv sv
    have t1:= next c (by simp) t ct st
    have uv : u ≠ v:= by intro e; subst v; omega
    have ut : u ≠ t:= by intro e; subst t; omega
    have vt : v ≠ t:= by intro e; subst t; omega
    omega
  have absent (x : Nat) (b : x < 64) (a : ¬ f (x+1)) (c : ¬ f (x+65)) : x ∉ w:= by
    intro mem
    obtain ⟨i,t⟩:= (h.2.2.2.2.2.2.2.1 x).mp mem
    have eq : (x+65-1)%64=x:= by omega
    simp only [f,if_pos (show x+1 ≤ 128 by omega),if_pos (show x+65 ≤ 128 by omega)] at a c
    by_cases r : (z i).1=(z 0).1
    · exact a ⟨i,by omega,by rw [if_pos r];omega⟩
    exact c ⟨i,by omega,by rw [if_neg r];omega⟩
  have deg:= h.2.2.2.2.2.2.2.2.2.1
  let adjacent (x y : Nat):= [1,2,4,8,16,32].contains (x ^^^ y)
  let odd (x : Nat):= (List.range 6).countP x.testBit % 2 == 1
  let pool (x y : Nat) (u : Nat):= adjacent 0 u || adjacent 12 u || adjacent 48 u || u == x || u == y
  have pay:= budget adjacent odd pool (fun _ _ _ => rfl) w
  have pair (x y : Nat) (ok : x < 64 ∧ y < 64 ∧ ((List.range 64).filter odd).countP (pool x y) = 16)
      (a : ¬f (x+1)) (b : ¬f (y+1)) (c : ¬f (x+65)) (e : ¬f (y+65)) : False:= by
    have q:= pay x y (h.2.2.2.2.2.2.2.2.2.2.1 true) (deg 0 (sub (by simp))) (deg 12 (sub (by simp)))
      (deg 48 (sub (by simp))) (absent x ok.1 a c) (absent y ok.2.1 b e)
    rw [ok.2.2] at q
    omega

  have clash (x y : Nat) (ok : adjacent 0 x = true ∧
      ((List.range 64).filter odd).countP (fun u => (adjacent 0 u && u != x) || adjacent 12 u || adjacent 48 u || u == y || u == y) = 15)
      (mx : x ∈ w) (my : y ∉ w) : False:= by
    let trim:= fun v u => adjacent v u && (v != 0 || u != x)
    have cut (l : List Nat) : l.countP (trim 0) + (if x ∈ l then 1 else 0) ≤ l.countP (adjacent 0):= by
      induction l with
      | nil => simp
      | cons u l ih =>
        by_cases e : u = x
        · subst u
          simp [List.countP_cons,trim,ok.1] at *
          omega
        have ne:= Ne.symm e
        simp [List.countP_cons,trim,e,ne] at *
        omega
    have bound : w.countP (trim 0) ≤ 1:= by
      have t:= cut w
      rw [if_pos mx] at t
      have d0 : w.countP (adjacent 0) ≤ 2:= deg 0 (sub (by simp))
      omega
    have q:= tight trim odd (fun a b u => trim 0 u || trim 12 u || trim 48 u || u == a || u == b)
      (fun _ _ _ => rfl) w y y (h.2.2.2.2.2.2.2.2.2.2.1 true) bound
      (by simpa [trim,adjacent] using deg 12 (sub (by simp)))
      (by simpa [trim,adjacent] using deg 48 (sub (by simp))) my my
    have e:= ok.2
    simp only [trim,ne_eq,beq_self_eq_true,bne_iff_ne] at q
    simp [trim] at q
    simp at e
    omega
  let track : List Nat:= [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31,32,35,37,38,41,42,44,47,49,50,52,55,56,59,61,62]
  let c:= fun i j : Nat => j ≤ (track.take i).countP (fun x => !w.contains x)
  have stay (i j : Nat) (b : i < track.length) (t : c i j) : c (i+1) j:= by
    unfold c at *
    rw [List.take_succ_eq_append_getElem b, List.countP_append]
    omega
  have twice (x : Nat) (ok : adjacent 0 x = true ∧ x ≠ 32 ∧
      ((List.range 64).filter odd).countP (fun u => (adjacent 0 u && (u != x && u != 32)) || adjacent 12 u || adjacent 48 u || u == 64 || u == 64) = 14)
      (mx : x ∈ w) (my : 32 ∈ w) : False:= by
    let trim:= fun v u => adjacent v u && (v != 0 || (u != x && u != 32))
    have cut (l : List Nat) : l.countP (trim 0) + (if x ∈ l then 1 else 0) + (if 32 ∈ l then 1 else 0) ≤ l.countP (adjacent 0):= by
      induction l with
      | nil => simp
      | cons u l ih =>
        have ne:= ok.2.1
        have nx:= ne.symm
        by_cases e : u = x
        · subst u; simp [List.countP_cons,trim,ok.1,ne,nx] at *; omega
        by_cases b : u = 32
        · subst u; simp [List.countP_cons,trim,show adjacent 0 32 = true by decide,ne,nx] at *; omega
        simp [List.countP_cons,trim,e,b,Ne.symm e,Ne.symm b] at *
        omega
    have bound : w.countP (trim 0) ≤ 0:= by
      have t:= cut w
      rw [if_pos mx, if_pos my] at t
      have d0 : w.countP (adjacent 0) ≤ 2:= deg 0 (sub (by simp))
      omega
    have no : 64 ∉ w:= by
      intro m
      obtain ⟨j,e⟩:= (h.2.2.2.2.2.2.2.1 64).mp m
      omega
    have q:= strictBound trim odd (fun a b u => trim 0 u || trim 12 u || trim 48 u || u == a || u == b)
      (fun _ _ _ => rfl) w 64 64 (h.2.2.2.2.2.2.2.2.2.2.1 true) bound
      (by simpa [trim,adjacent] using deg 12 (sub (by simp)))
      (by simpa [trim,adjacent] using deg 48 (sub (by simp))) no no
    have e:= ok.2.2
    simp [trim] at q
    simp at e
    omega
  have advance (i j : Nat) (b : i < track.length) (hx : track[i] ∉ w) (t : c i j) : c (i+1) (j+1):= by
    unfold c at *
    rw [List.take_succ_eq_append_getElem b, List.countP_append]
    have miss : w.contains track[i] = false:= by simpa using hx
    simp only [List.countP_cons, miss, Bool.not_false, if_true, List.countP_nil]
    omega
  have tooMany : c 32 10 → False:= by
    intro bad
    have large:= bad
    have bound : (track.take 32).countP (fun x => !w.contains x) = 9:= by
      have table : track.take 32 = (List.range 64).filter odd:= by decide +kernel
      rw [table]
      have bal : ((List.range 64).filter fun x => !w.contains x).countP (fun x => odd x == true) = 9 :=
        h.2.2.2.2.2.2.2.2.2.2.1 true
      simpa [List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
    change 10 ≤ (track.take 32).countP (fun x => !w.contains x) at large
    rw [bound] at large
    omega
  have ends : odd (z 0).2.val ≠ odd (z 51).2.val:= by
    have flip : ∀ a b : Fin 64, adjacent a.val b.val = true → odd a.val ≠ odd b.val:= by decide +kernel
    let col:= fun i => ((z i).1 != odd (z i).2.val)
    have step (i j : Fin 52) (s : i.val+1=j.val) : col j = !(col i):= by
      rcases (edge i j).mpr (.inl s) with ⟨side,ad⟩|⟨side,same⟩
      · have v:= flip _ _ ad
        unfold col
        rw [side]
        revert v
        cases (z j).1 <;> cases odd (z i).2.val <;> cases odd (z j).2.val <;> decide
      unfold col
      rw [same]
      revert side
      cases (z i).1 <;> cases (z j).1 <;> cases odd (z j).2.val <;> decide
    have run (n : Nat) (b : n < 52) : col ⟨n,b⟩ = (if n%2=0 then col 0 else !(col 0)):= by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [step ⟨n,by omega⟩ ⟨n+1,b⟩ rfl, ih]
        split <;> split <;> first | rfl | omega | simp
    have eq : col 51 = !(col 0):= run 51 (by decide)
    intro same
    unfold col at eq
    rw [h.2.2.1,same] at eq
    revert eq
    cases (z 51).1 <;> cases odd (z 51).2.val <;> decide
  have exclude (x y : Nat) (ok : x < 64 ∧ y < 64 ∧ x ≠ y ∧ odd x = odd y)
      (a : f (x+129)) (b : f (y+129)) : False:= by
    simp only [f,if_neg (show ¬ x+129 ≤ 128 by omega),if_neg (show ¬ y+129 ≤ 128 by omega),
      if_pos (show x+129 ≤ 192 by omega),if_pos (show y+129 ≤ 192 by omega),Nat.add_sub_cancel] at a b
    obtain ⟨_,_,ne,same⟩:= ok
    rcases a with a|a <;> rcases b with b|b
    · exact ne (a.trans b.symm)
    · exact ends (a ▸ b ▸ same)
    · exact ends (b ▸ a ▸ same.symm)
    · exact ne (a.trans b.symm)
  have doubleAt (x : Nat) (lt : x < 64) (a : f (x+1)) (b : f (x+65)) : x ∈ d:= by
    simp only [f,if_pos (show x+1 ≤ 128 by omega),if_pos (show x+65 ≤ 128 by omega)] at a b
    obtain ⟨i,xi,si⟩:= a
    obtain ⟨j,xj,sj⟩:= b
    have ei : (z i).2.val = x:= by omega
    have ej : (z j).2.val = x:= by omega
    have ne : (z i).1 ≠ (z j).1:= by
      intro e
      rw [e] at si
      omega
    apply (h.2.2.2.2.2.2.2.2.1 x).mpr
    rcases (edge i j).mp (.inr ⟨ne, Fin.ext (ei.trans ej.symm)⟩) with r|r
    · exact ⟨i,j,r,ei,ej,ne⟩
    exact ⟨j,i,r,ej,ei,Ne.symm ne⟩
  have triple (x y r : Nat) (ok : x < 64 ∧ y < 64 ∧ r < 64 ∧ [0,12,48,7,x,y,r].Nodup)
      (a : f (x+1)) (b : f (y+1)) (e : f (r+1)) (u : f (x+65)) (v : f (y+65)) (q : f (r+65)) : False:= by
    have inc : [0,12,48,7,x,y,r] ⊆ d:= by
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
    have len : 7 ≤ d.length:= List.Nodup.length_le_of_subset ok.2.2.2 inc
    rw [h.2.2.2.2.2.2.1] at len
    exact (by decide : ¬ 7 ≤ 6) len
  have apart (x y : Nat) (hx : x ∈ d) (hy : y ∈ d) : adjacent x y = false:= by
    obtain ⟨i,j,ij,xi,xj,si⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp hx
    obtain ⟨k,l,kl,yk,yl,sk⟩:= (h.2.2.2.2.2.2.2.2.1 y).mp hy
    apply Classical.byContradiction
    intro bad
    have near : adjacent x y = true:= by cases e : adjacent x y; exact (bad e).elim; rfl
    have ne : x ≠ y:= by intro eq; rw [eq] at near; simp [adjacent] at near
    have diff : i.val ≠ k.val:= by
      intro e
      have : i = k:= Fin.ext e
      subst k
      exact ne (xi.symm.trans yk)
    by_cases same : (z i).1 = (z k).1
    · have a:= (edge i k).mp (.inl ⟨same,by rw [xi,yk]; exact near⟩)
      have b:= (edge j l).mp (.inl ⟨by revert si sk same; cases (z i).1 <;> cases (z j).1 <;> cases (z k).1 <;> cases (z l).1 <;> decide,by rw [xj,yl]; exact near⟩)
      have dk : j.val ≠ k.val:= by
        intro e
        have : j = k:= Fin.ext e
        subst k
        exact ne (xj.symm.trans yk)
      have dl : i.val ≠ l.val:= by
        intro e
        have : i = l:= Fin.ext e
        subst l
        exact ne (xi.symm.trans yl)
      omega
    have a:= (edge i l).mp (.inl ⟨by revert sk same; cases (z i).1 <;> cases (z k).1 <;> cases (z l).1 <;> decide,by rw [xi,yl]; exact near⟩)
    have b:= (edge j k).mp (.inl ⟨by revert si same; cases (z i).1 <;> cases (z j).1 <;> cases (z k).1 <;> decide,by rw [xj,yk]; exact near⟩)
    omega
  have extras (m : Nat) (bound : m < 64) (none : ∀ x ∈ ([9,10,11,17,18,19,20,21,22,24,25,26,27,29,30,31,33,34,35,36,37,38,40,41,42,43,45,46,47,51,53,54,55,57,58,59,60,61,62,63] : List Nat), x ≠ m → x ∉ d) : False:= by
    have inc : d ⊆ [0,12,48,7,m]:= by
      intro x hx
      have lt : x < 64:= by
        obtain ⟨i,_,_,xi,_⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp hx
        rw [← xi]; exact (z i).2.isLt
      have table : ∀ u : Fin 64, adjacent u.val 0 = false → adjacent u.val 12 = false → adjacent u.val 48 = false → adjacent u.val 7 = false →
          u.val ∈ [0,12,48,7] ∨ u.val ∈ [9,10,11,17,18,19,20,21,22,24,25,26,27,29,30,31,33,34,35,36,37,38,40,41,42,43,45,46,47,51,53,54,55,57,58,59,60,61,62,63]:= by decide +kernel
      rcases table ⟨x,lt⟩ (apart _ _ hx (sub (by simp))) (apart _ _ hx (sub (by simp))) (apart _ _ hx (sub (by simp))) (apart _ _ hx (sub (by simp))) with old|new
      · exact List.mem_append_left [m] old
      by_cases e : x = m
      · simp [e]
      exact (none _ new e hx).elim
    have len : d.length ≤ 5:= List.Nodup.length_le_of_subset h.2.2.2.2.1 inc
    rw [h.2.2.2.2.2.2.1] at len
    exact (by decide : ¬ 6 ≤ 5) len
  have sideFive (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+65)) (off : ¬ f (x.val+1)) (na : ¬f (a.val+65)) (nb : ¬f (b.val+65))
      (nc : ¬f (c.val+65)) (ne : ¬f (e.val+65)) (ng : ¬f (g.val+65)) : False:= by
    simp only [f, if_pos (show x.val+65 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩:= hit
    have xi' : (z i).2.val=x.val:= by omega
    have diff : (z i).1 ≠ (z 0).1:= by intro eq; rw [if_pos eq] at si; omega
    have l : i ≠ 0:= by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51:= by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1,m):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+65):= by
          simp only [f, if_pos (show u.val+65 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_neg diff];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1:= by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      apply False.elim
      apply off
      simp only [f, if_pos (show x.val+1 ≤ 128 by omega)]
      exact ⟨j,by rw [←same];omega,by rw [if_pos sj];omega⟩
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have cross0 (x : Nat) (lt : x < 64) (m : x ∈ d) : f (x+1):= by
    obtain ⟨i,j,_,a,b,c⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp m
    simp only [f,if_pos (show x+1 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · exact ⟨i,by omega,by rw [if_pos e];omega⟩
    have e' : (z j).1=(z 0).1:= by
      revert c e
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    exact ⟨j,by omega,by rw [if_pos e'];omega⟩
  have cross1 (x : Nat) (lt : x < 64) (m : x ∈ d) : f (x+65):= by
    obtain ⟨i,j,_,a,b,c⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp m
    simp only [f,if_pos (show x+65 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · have ne : (z j).1 ≠ (z 0).1:= fun eq => c (e.trans eq.symm)
      exact ⟨j,by omega,by rw [if_neg ne];omega⟩
    exact ⟨i,by omega,by rw [if_neg e];omega⟩
  have lowFive (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+1)) (off : ¬ f (x.val+65)) (bound : ¬f (x.val+129)) (na : ¬f (a.val+1)) (nb : ¬f (b.val+1))
      (nc : ¬f (c.val+1)) (ne : ¬f (e.val+1)) (ng : ¬f (g.val+1)) : False:= by
    simp only [f, if_pos (show x.val+1 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩:= hit
    have xi' : (z i).2.val=x.val:= by omega
    have mainSide : (z i).1=(z 0).1:= by
      by_cases e : (z i).1=(z 0).1
      · exact e
      rw [if_neg e] at si
      omega
    simp only [f,if_neg (show ¬ x.val+129 ≤ 128 by omega),if_pos (show x.val+129 ≤ 192 by omega),Nat.add_sub_cancel] at bound
    have l : i ≠ 0:= by intro eq; subst i; exact bound (.inl xi'.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact bound (.inr xi'.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1,m):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+1):= by
          simp only [f, if_pos (show u.val+1 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_pos mainSide];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1 ≠ (z 0).1:= fun e => side (mainSide.trans e.symm)
      apply False.elim
      apply off
      simp only [f, if_pos (show x.val+65 ≤ 128 by omega)]
      exact ⟨j,by rw [←same];omega,by rw [if_neg sj];omega⟩
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have lowSix (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+1)) (bound : ¬f (x.val+129)) (na : ¬f (a.val+1)) (nb : ¬f (b.val+1))
      (nc : ¬f (c.val+1)) (ne : ¬f (e.val+1)) (ng : ¬f (g.val+1)) (nm : ¬f (m.val+1)) : False:= by
    simp only [f, if_pos (show x.val+1 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩:= hit
    have xi' : (z i).2.val=x.val:= by omega
    have mainSide : (z i).1=(z 0).1:= by
      by_cases e : (z i).1=(z 0).1
      · exact e
      rw [if_neg e] at si
      omega
    simp only [f,if_neg (show ¬ x.val+129 ≤ 128 by omega),if_pos (show x.val+129 ≤ 192 by omega),Nat.add_sub_cancel] at bound
    have l : i ≠ 0:= by intro eq; subst i; exact bound (.inl xi'.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact bound (.inr xi'.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1,x):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+1):= by
          simp only [f, if_pos (show u.val+1 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_pos mainSide];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact (nm (there _ t)).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←same]; exact xi'))
      change (z j).1 = !(z i).1
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have sideSix (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+65)) (na : ¬f (a.val+65)) (nb : ¬f (b.val+65))
      (nc : ¬f (c.val+65)) (ne : ¬f (e.val+65)) (ng : ¬f (g.val+65)) (nm : ¬f (m.val+65)) : False:= by
    simp only [f, if_pos (show x.val+65 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩:= hit
    have xi' : (z i).2.val=x.val:= by omega
    have diff : (z i).1 ≠ (z 0).1:= by intro eq; rw [if_pos eq] at si; omega
    have l : i ≠ 0:= by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51:= by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1,x):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+65):= by
          simp only [f, if_pos (show u.val+65 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_neg diff];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact (nm (there _ t)).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←same]; exact xi'))
      change (z j).1 = !(z i).1
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  let near:= fun x y : Nat => ((x-1)/64 ≠ (y-1)/64 ∧ (x-1)%64=(y-1)%64) ∨ ((x-1)/64=(y-1)/64 ∧ [1,2,4,8,16,32].contains (((x-1)%64) ^^^ ((y-1)%64)) = true)
  have square (a b c e : Nat) (ok : a ≤ 128 ∧ b ≤ 128 ∧ c ≤ 128 ∧ e ≤ 128 ∧
      (a-1)%64 ≠ (e-1)%64 ∧ (b-1)%64 ≠ (c-1)%64 ∧ near a b ∧ near a c ∧ near b e ∧ near c e)
      (ha : f a) (hb : f b) (hc : f c) (he : f e) : False:= by
    obtain ⟨ba,bb,bc,be,ae,bd,ab,ac,bt,ct⟩:= ok
    simp only [f,if_pos ba,if_pos bb,if_pos bc,if_pos be] at ha hb hc he
    obtain ⟨i,ei,si⟩:= ha
    obtain ⟨j,ej,sj⟩:= hb
    obtain ⟨k,ek,sk⟩:= hc
    obtain ⟨l,el,sl⟩:= he
    have step (x y : Nat) (i j : Fin 52) (q : near x y) (xi : (z i).2.val=(x-1)%64) (xj : (z j).2.val=(y-1)%64)
        (ui : (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(x-1)/64)
        (uj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=(y-1)/64) :
        i.val+1=j.val ∨ j.val+1=i.val:= by
      apply (edge i j).mp
      rcases q with ⟨ne,eq⟩|⟨e,r⟩
      · right; refine ⟨?_,Fin.ext (xi.trans (eq.trans xj.symm))⟩
        intro t; rw [t] at ui; exact ne (ui.symm.trans uj)
      left
      refine ⟨?_,by rw [xi,xj]; exact r⟩
      have eq:= ui.trans (e.trans uj.symm)
      revert eq
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    have t1:= step a b i j ab ei ej si sj
    have t2:= step a c i k ac ei ek si sk
    have t3:= step b e j l bt ej el sj sl
    have t4:= step c e k l ct ek el sk sl
    have d1 : i ≠ l:= by intro eq; subst l; omega
    have d2 : j ≠ k:= by intro eq; subst k; omega
    omega
  let trackE : List Nat:= [0, 3, 5, 6, 9, 10, 12, 15, 17, 18, 20, 23, 24, 27, 29, 30, 33, 34, 36, 39, 40, 43, 45, 46, 48, 51, 53, 54, 57, 58, 60, 63]
  let ce:= fun i j : Nat => j ≤ (trackE.take i).countP (fun x => !w.contains x)
  have stayE (i j : Nat) (b : i < trackE.length) (t : ce i j) : ce (i+1) j:= by
    unfold ce at *
    rw [List.take_succ_eq_append_getElem b, List.countP_append]
    omega
  have advanceE (i j : Nat) (b : i < trackE.length) (hx : trackE[i] ∉ w) (t : ce i j) : ce (i+1) (j+1):= by
    unfold ce at *
    rw [List.take_succ_eq_append_getElem b, List.countP_append]
    have miss : w.contains trackE[i] = false:= by simpa using hx
    simp only [List.countP_cons, miss, Bool.not_false, if_true, List.countP_nil]
    omega
  have tooManyE : ce 32 10 → False:= by
    intro bad
    have large:= bad
    have bound : (trackE.take 32).countP (fun x => !w.contains x) = 9:= by
      have table : trackE.take 32 = (List.range 64).filter (fun x => odd x == false):= by decide +kernel
      rw [table]
      have bal : ((List.range 64).filter fun x => !w.contains x).countP (fun x => odd x == false) = 9 :=
        h.2.2.2.2.2.2.2.2.2.2.1 false
      simpa [List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
    change 10 ≤ (trackE.take 32).countP (fun x => !w.contains x) at large
    rw [bound] at large
    omega
  have Zba : (¬f 2 → ¬f 3 → ¬f 5 → ¬f 9 → ¬f 17 → ¬f 33 → ¬f 129 → False):= by
    intro n2 n3 n5 n9 n17 n33 n129
    have n1:= basePin 0 (by simp) (by decide)
    have r:= n1
    change ∃ i, (z i).2.val=0 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n129 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n129 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (0 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (0 ^^^ q.val) = true →
            q.val=1 ∨ q.val=2 ∨ q.val=4 ∨ q.val=8 ∨ q.val=16 ∨ q.val=32:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n2 ⟨j,t,sj⟩).elim
        · exact (n3 ⟨j,t,sj⟩).elim
        · exact (n5 ⟨j,t,sj⟩).elim
        · exact (n9 ⟨j,t,sj⟩).elim
        · exact (n17 ⟨j,t,sj⟩).elim
        · exact (n33 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have Zca:= fun t3 t7 t35 => upper 3 1 7 35 (by decide) t3 (basePin 0 (by simp) (by decide)) t7 t35
  have Zda:= fun t3 t11 t19 => upper 3 1 11 19 (by decide) t3 (basePin 0 (by simp) (by decide)) t11 t19
  have Zea:= fun t3 t11 t35 => upper 3 1 11 35 (by decide) t3 (basePin 0 (by simp) (by decide)) t11 t35
  have Zfa:= fun t3 t19 t35 => upper 3 1 19 35 (by decide) t3 (basePin 0 (by simp) (by decide)) t19 t35
  have Zga:= fun t6 t14 t38 => upper 6 8 14 38 (by decide) t6 (basePin 7 (by simp) (by decide)) t14 t38
  have Zha:= fun t6 t22 t38 => upper 6 8 22 38 (by decide) t6 (basePin 7 (by simp) (by decide)) t22 t38
  have Zia:= fun n6 n70 => square 6 8 70 72 (by unfold near; decide) n6 (basePin 7 (by simp) (by decide)) n70 (alt 7 (by simp) (by decide))
  have Zja:= fun t3 t7 t23 => upper 7 3 8 23 (by decide) t7 t3 (basePin 7 (by simp) (by decide)) t23
  have Zka:= fun t3 t7 t39 => upper 7 3 8 39 (by decide) t7 t3 (basePin 7 (by simp) (by decide)) t39
  have Zla:= fun t7 t15 t23 => upper 7 8 15 23 (by decide) t7 (basePin 7 (by simp) (by decide)) t15 t23
  have Zma:= fun t7 t23 t39 => upper 7 8 23 39 (by decide) t7 (basePin 7 (by simp) (by decide)) t23 t39
  have Zna:= fun n3 n5 n7 n15 n23 n39 n71 n135 => lowFive 6 2 4 14 22 38 7 (by decide +kernel) n7 n71 n135 n3 n5 n15 n23 n39
  have Zoa:= fun n7 n71 => square 7 8 71 72 (by unfold near; decide) n7 (basePin 7 (by simp) (by decide)) n71 (alt 7 (by simp) (by decide))
  have Zpa:= exclude 0 6 (by decide +kernel)
  have Zqa:= fun t6 t7 => upper 8 6 7 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t7 (alt 7 (by simp) (by decide))
  have Zra:= fun t7 t16 => upper 8 7 16 72 (by decide) (basePin 7 (by simp) (by decide)) t7 t16 (alt 7 (by simp) (by decide))
  have Zsa:= fun t6 t16 => upper 8 6 16 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t16 (alt 7 (by simp) (by decide))
  have Zta:= fun t6 t24 => upper 8 6 24 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t24 (alt 7 (by simp) (by decide))
  have Zua:= fun t16 t24 => upper 8 16 24 72 (by decide) (basePin 7 (by simp) (by decide)) t16 t24 (alt 7 (by simp) (by decide))
  have Zva : (¬f 4 → ¬f 6 → ¬f 7 → ¬f 16 → ¬f 24 → ¬f 40 → ¬f 136 → False):= by
    intro n4 n6 n7 n16 n24 n40 n136
    have n8:= basePin 7 (by simp) (by decide)
    have r:= n8
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n136 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n136 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (7 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (7 ^^^ q.val) = true →
            q.val=3 ∨ q.val=5 ∨ q.val=6 ∨ q.val=15 ∨ q.val=23 ∨ q.val=39:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n6 ⟨j,t,sj⟩).elim
        · exact (n7 ⟨j,t,sj⟩).elim
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have Zwa:= fun n16 n80 => square 8 16 72 80 (by unfold near; decide) (basePin 7 (by simp) (by decide)) n16 (alt 7 (by simp) (by decide)) n80
  have Zxa:= fun n24 n88 => square 8 24 72 88 (by unfold near; decide) (basePin 7 (by simp) (by decide)) n24 (alt 7 (by simp) (by decide)) n88
  have Zya:= fun t10 t12 t14 t26 => upper 10 12 14 26 (by decide) t10 t12 t14 t26
  have Zza:= fun t10 t12 t26 t74 => upper 10 12 26 74 (by decide) t10 t12 t26 t74
  have ZAa:= fun n2 n9 n10 n14 n26 n42 n74 n138 => lowFive 9 1 8 13 25 41 11 (by decide +kernel) n10 n74 n138 n2 n9 n14 n26 n42
  have ZBa:= square 10 12 26 28 (by unfold near; decide)
  have ZCa:= exclude 0 9 (by decide +kernel)
  have ZDa:= fun t11 t12 t15 t43 => upper 11 12 15 43 (by decide) t11 t12 t15 t43
  have ZEa:= fun t3 t11 t12 t43 => upper 11 3 12 43 (by decide) t11 t3 t12 t43
  have ZFa:= fun t11 t12 t43 t75 => upper 11 12 43 75 (by decide) t11 t12 t43 t75
  have ZGa:= fun n3 n9 n11 n15 n27 n43 n75 n139 => lowFive 10 2 8 14 26 42 11 (by decide +kernel) n11 n75 n139 n3 n9 n15 n27 n43
  have ZHa:= exclude 0 10 (by decide +kernel)
  have ZIa:= fun t10 t11 t12 t28 => upper 12 10 11 28 (by decide) t12 t10 t11 t28
  have ZJa:= fun n4 n10 n12 n16 n28 n44 n76 n140 => lowFive 11 3 9 15 27 43 10 (by decide +kernel) n12 n76 n140 n4 n10 n16 n28 n44
  have ZKa:= fun n4 n11 n12 n16 n28 n44 n76 n140 => lowFive 11 3 10 15 27 43 9 (by decide +kernel) n12 n76 n140 n4 n11 n16 n28 n44
  have ZLa:= fun n4 n10 n11 n12 n28 n44 n76 n140 => lowFive 11 3 9 10 27 43 15 (by decide +kernel) n12 n76 n140 n4 n10 n11 n28 n44
  have ZMa:= fun n10 n11 n12 n16 n28 n44 n76 n140 => lowFive 11 9 10 15 27 43 3 (by decide +kernel) n12 n76 n140 n10 n11 n16 n28 n44
  have ZNa:= fun n4 n10 n11 n12 n16 n44 n76 n140 => lowFive 11 3 9 10 15 43 27 (by decide +kernel) n12 n76 n140 n4 n10 n11 n16 n44
  have ZOa:= fun n4 n10 n11 n12 n16 n28 n44 n140 => lowSix 11 3 9 10 15 27 43 (by decide +kernel) n12 n140 n4 n10 n11 n16 n28 n44
  have ZPa:= exclude 7 11 (by decide +kernel)
  have ZQa:= fun t14 t15 => upper 13 14 15 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t15 (alt 12 (by simp) (by decide))
  have ZRa:= fun t29 t45 => upper 13 29 45 77 (by decide) (basePin 12 (by simp) (by decide)) t29 t45 (alt 12 (by simp) (by decide))
  have ZSa : (¬f 5 → ¬f 9 → ¬f 14 → ¬f 15 → ¬f 29 → ¬f 45 → ¬f 141 → False):= by
    intro n5 n9 n14 n15 n29 n45 n141
    have n13:= basePin 12 (by simp) (by decide)
    have r:= n13
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n141 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n141 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (12 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (12 ^^^ q.val) = true →
            q.val=4 ∨ q.val=8 ∨ q.val=13 ∨ q.val=14 ∨ q.val=28 ∨ q.val=44:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n5 ⟨j,t,sj⟩).elim
        · exact (n9 ⟨j,t,sj⟩).elim
        · exact (n14 ⟨j,t,sj⟩).elim
        · exact (n15 ⟨j,t,sj⟩).elim
        · exact (n29 ⟨j,t,sj⟩).elim
        · exact (n45 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have ZTa:= fun n14 n78 => square 13 14 77 78 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n14 (alt 12 (by simp) (by decide)) n78
  have ZUa:= fun n15 n79 => square 13 15 77 79 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n15 (alt 12 (by simp) (by decide)) n79
  have ZVa:= fun n29 n93 => square 13 29 77 93 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n29 (alt 12 (by simp) (by decide)) n93
  have ZWa:= fun n45 n109 => square 13 45 77 109 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n45 (alt 12 (by simp) (by decide)) n109
  have ZXa:= exclude 0 12 (by decide +kernel)
  have ZYa:= exclude 9 12 (by decide +kernel)
  have ZZa:= fun t6 t10 t14 => upper 14 6 10 13 (by decide) t14 t6 t10 (basePin 12 (by simp) (by decide))
  have Zab:= fun t10 t14 t30 => upper 14 10 13 30 (by decide) t14 t10 (basePin 12 (by simp) (by decide)) t30
  have Zbb:= fun t14 t30 t46 => upper 14 13 30 46 (by decide) t14 (basePin 12 (by simp) (by decide)) t30 t46
  have Zcb:= fun n6 n10 n14 n16 n30 n46 n78 n142 => lowFive 13 5 9 15 29 45 12 (by decide +kernel) n14 n78 n142 n6 n10 n16 n30 n46
  have Zdb:= fun t7 t11 t15 => upper 15 7 11 13 (by decide) t15 t7 t11 (basePin 12 (by simp) (by decide))
  have Zeb:= fun t11 t15 t31 => upper 15 11 13 31 (by decide) t15 t11 (basePin 12 (by simp) (by decide)) t31
  have Zfb:= fun t11 t15 t47 => upper 15 11 13 47 (by decide) t15 t11 (basePin 12 (by simp) (by decide)) t47
  have Zgb:= fun t15 t31 t47 => upper 15 13 31 47 (by decide) t15 (basePin 12 (by simp) (by decide)) t31 t47
  have Zhb:= fun n7 n11 n15 n16 n31 n47 n79 n143 => lowFive 14 6 10 15 30 46 12 (by decide +kernel) n15 n79 n143 n7 n11 n16 n31 n47
  have Zib:= fun t12 t15 t16 => upper 16 8 12 15 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t15
  have Zjb:= fun t15 t16 t32 => upper 16 8 15 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t15 t32
  have Zkb:= fun t15 t16 t48 => upper 16 8 15 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t15 t48
  have Zlb:= fun t12 t14 t16 => upper 16 8 12 14 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t14
  have Zmb:= fun t14 t16 t32 => upper 16 8 14 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t14 t32
  have Znb:= fun t14 t16 t48 => upper 16 8 14 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t14 t48
  have Zob:= fun t12 t16 t32 => upper 16 8 12 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t32
  have Zpb:= fun t12 t16 t48 => upper 16 8 12 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t48
  have Zqb:= fun t16 t32 t48 => upper 16 8 32 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t32 t48
  have Zrb:= fun t18 t20 t22 t26 => upper 18 20 22 26 (by decide) t18 t20 t22 t26
  have Zsb:= fun t18 t20 t26 t82 => upper 18 20 26 82 (by decide) t18 t20 t26 t82
  have Ztb:= fun t18 t22 t26 t82 => upper 18 22 26 82 (by decide) t18 t22 t26 t82
  have Zub:= fun n2 n17 n18 n20 n26 n50 n82 n146 => lowFive 17 1 16 19 25 49 21 (by decide +kernel) n18 n82 n146 n2 n17 n20 n26 n50
  have Zvb:= fun n2 n17 n18 n20 n22 n26 n50 n146 => lowSix 17 1 16 19 21 25 49 (by decide +kernel) n18 n146 n2 n17 n20 n22 n26 n50
  have Zwb:= exclude 0 17 (by decide +kernel)
  have Zxb:= fun t3 t19 t20 t23 => upper 19 3 20 23 (by decide) t19 t3 t20 t23
  have Zyb:= fun t19 t20 t23 t51 => upper 19 20 23 51 (by decide) t19 t20 t23 t51
  have Zzb:= fun t19 t20 t23 t83 => upper 19 20 23 83 (by decide) t19 t20 t23 t83
  have ZAb:= fun t3 t19 t20 t51 => upper 19 3 20 51 (by decide) t19 t3 t20 t51
  have ZBb:= fun t18 t20 t28 t84 => upper 20 18 28 84 (by decide) t20 t18 t28 t84
  have ZCb:= fun n4 n18 n20 n24 n28 n52 n84 n148 => lowFive 19 3 17 23 27 51 18 (by decide +kernel) n20 n84 n148 n4 n18 n24 n28 n52
  have ZDb:= fun n4 n19 n20 n24 n28 n52 n84 n148 => lowFive 19 3 18 23 27 51 17 (by decide +kernel) n20 n84 n148 n4 n19 n24 n28 n52
  have ZEb:= fun n4 n18 n19 n20 n24 n52 n84 n148 => lowFive 19 3 17 18 23 51 27 (by decide +kernel) n20 n84 n148 n4 n18 n19 n24 n52
  have ZFb:= exclude 7 19 (by decide +kernel)
  have ZGb:= exclude 11 19 (by decide +kernel)
  have ZHb:= fun t21 t22 t23 t85 => upper 21 22 23 85 (by decide) t21 t22 t23 t85
  have ZIb:= fun t21 t23 t29 t53 => upper 21 23 29 53 (by decide) t21 t23 t29 t53
  have ZJb:= fun n6 n18 n22 n24 n30 n54 n86 n150 => lowFive 21 5 17 23 29 53 20 (by decide +kernel) n22 n86 n150 n6 n18 n24 n30 n54
  have ZKb:= fun n6 n18 n21 n22 n30 n54 n86 n150 => lowFive 21 5 17 20 29 53 23 (by decide +kernel) n22 n86 n150 n6 n18 n21 n30 n54
  have ZLb:= fun n6 n21 n22 n24 n30 n54 n86 n150 => lowFive 21 5 20 23 29 53 17 (by decide +kernel) n22 n86 n150 n6 n21 n24 n30 n54
  have ZMb:= fun n18 n21 n22 n24 n30 n54 n86 n150 => lowFive 21 17 20 23 29 53 5 (by decide +kernel) n22 n86 n150 n18 n21 n24 n30 n54
  have ZNb:= fun n6 n18 n21 n22 n24 n30 n86 n150 => lowFive 21 5 17 20 23 29 53 (by decide +kernel) n22 n86 n150 n6 n18 n21 n24 n30
  have ZOb:= square 22 30 54 62 (by unfold near; decide)
  have ZPb:= exclude 19 21 (by decide +kernel)
  have ZQb:= fun t7 t21 t23 t31 => upper 23 7 21 31 (by decide) t23 t7 t21 t31
  have ZRb:= fun t21 t23 t31 t55 => upper 23 21 31 55 (by decide) t23 t21 t31 t55
  have ZSb:= fun t7 t19 t23 t31 => upper 23 7 19 31 (by decide) t23 t7 t19 t31
  have ZTb:= fun t19 t23 t31 t55 => upper 23 19 31 55 (by decide) t23 t19 t31 t55
  have ZUb:= fun t7 t23 t31 t55 => upper 23 7 31 55 (by decide) t23 t7 t31 t55
  have ZVb:= fun n7 n19 n23 n24 n31 n55 n87 n151 => lowFive 22 6 18 23 30 54 20 (by decide +kernel) n23 n87 n151 n7 n19 n24 n31 n55
  have ZWb:= fun n7 n21 n23 n24 n31 n55 n87 n151 => lowFive 22 6 20 23 30 54 18 (by decide +kernel) n23 n87 n151 n7 n21 n24 n31 n55
  have ZXb:= square 23 31 55 63 (by unfold near; decide)
  have ZYb:= exclude 11 22 (by decide +kernel)
  have ZZb:= fun t22 t23 t24 => upper 24 8 22 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t23
  have Zac:= fun t20 t23 t24 => upper 24 8 20 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t23
  have Zbc:= fun t23 t24 t32 => upper 24 8 23 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t32
  have Zcc:= fun t23 t24 t56 => upper 24 8 23 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t56
  have Zdc:= fun t20 t22 t24 => upper 24 8 20 22 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t22
  have Zec:= fun t22 t24 t32 => upper 24 8 22 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t32
  have Zfc:= fun t22 t24 t56 => upper 24 8 22 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t56
  have Zgc:= fun t20 t24 t32 => upper 24 8 20 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t32
  have Zhc:= fun t20 t24 t56 => upper 24 8 20 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t56
  have Zic:= fun t24 t32 t56 => upper 24 8 32 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t32 t56
  have Zjc:= fun n9 n17 n25 n27 n29 n57 n89 n153 => lowFive 24 8 16 26 28 56 25 (by decide +kernel) n25 n89 n153 n9 n17 n27 n29 n57
  have Zkc:= fun n9 n17 n25 n26 n27 n29 n57 n153 => lowSix 24 8 16 25 26 28 56 (by decide +kernel) n25 n153 n9 n17 n26 n27 n29 n57
  have Zlc:= exclude 12 24 (by decide +kernel)
  have Zmc:= fun t18 t25 t26 t30 => upper 26 18 25 30 (by decide) t26 t18 t25 t30
  have Znc:= fun t10 t25 t26 t30 => upper 26 10 25 30 (by decide) t26 t10 t25 t30
  have Zoc:= fun t25 t26 t30 t58 => upper 26 25 30 58 (by decide) t26 t25 t30 t58
  have Zpc:= fun t10 t18 t25 t26 => upper 26 10 18 25 (by decide) t26 t10 t18 t25
  have Zqc:= fun t18 t25 t26 t58 => upper 26 18 25 58 (by decide) t26 t18 t25 t58
  have Zrc:= fun t10 t18 t26 t30 => upper 26 10 18 30 (by decide) t26 t10 t18 t30
  have Zsc:= fun t18 t26 t30 t58 => upper 26 18 30 58 (by decide) t26 t18 t30 t58
  have Ztc:= fun t10 t26 t30 t58 => upper 26 10 30 58 (by decide) t26 t10 t30 t58
  have Zuc:= fun t10 t26 t30 t90 => upper 26 10 30 90 (by decide) t26 t10 t30 t90
  have Zvc:= fun t26 t30 t58 t90 => upper 26 30 58 90 (by decide) t26 t30 t58 t90
  have Zwc:= fun t10 t18 t26 t58 => upper 26 10 18 58 (by decide) t26 t10 t18 t58
  have Zxc:= fun t10 t26 t58 t90 => upper 26 10 58 90 (by decide) t26 t10 t58 t90
  have Zyc:= fun n10 n18 n26 n28 n30 n58 n90 n154 => lowFive 25 9 17 27 29 57 24 (by decide +kernel) n26 n90 n154 n10 n18 n28 n30 n58
  have Zzc:= fun n10 n18 n25 n26 n30 n58 n90 n154 => lowFive 25 9 17 24 29 57 27 (by decide +kernel) n26 n90 n154 n10 n18 n25 n30 n58
  have ZAc:= fun n10 n25 n26 n28 n30 n58 n90 n154 => lowFive 25 9 24 27 29 57 17 (by decide +kernel) n26 n90 n154 n10 n25 n28 n30 n58
  have ZBc:= square 26 28 30 32 (by unfold near; decide)
  have ZCc:= square 26 28 58 60 (by unfold near; decide)
  have ZDc:= fun t20 t26 t28 t32 => upper 28 20 26 32 (by decide) t28 t20 t26 t32
  have ZEc:= fun t12 t26 t28 t32 => upper 28 12 26 32 (by decide) t28 t12 t26 t32
  have ZFc:= fun t26 t28 t32 t60 => upper 28 26 32 60 (by decide) t28 t26 t32 t60
  have ZGc:= fun t12 t20 t26 t28 => upper 28 12 20 26 (by decide) t28 t12 t20 t26
  have ZHc:= fun t20 t26 t28 t60 => upper 28 20 26 60 (by decide) t28 t20 t26 t60
  have ZIc:= fun t12 t26 t28 t60 => upper 28 12 26 60 (by decide) t28 t12 t26 t60
  have ZJc:= fun t12 t20 t28 t32 => upper 28 12 20 32 (by decide) t28 t12 t20 t32
  have ZKc:= fun t20 t28 t32 t60 => upper 28 20 32 60 (by decide) t28 t20 t32 t60
  have ZLc:= fun t12 t28 t32 t60 => upper 28 12 32 60 (by decide) t28 t12 t32 t60
  have ZMc:= fun t12 t28 t32 t92 => upper 28 12 32 92 (by decide) t28 t12 t32 t92
  have ZNc:= fun t28 t32 t60 t92 => upper 28 32 60 92 (by decide) t28 t32 t60 t92
  have ZOc:= fun t12 t20 t28 t60 => upper 28 12 20 60 (by decide) t28 t12 t20 t60
  have ZPc:= fun t12 t28 t60 t92 => upper 28 12 60 92 (by decide) t28 t12 t60 t92
  have ZQc:= fun t29 t30 t31 => upper 29 13 30 31 (by decide) t29 (basePin 12 (by simp) (by decide)) t30 t31
  have ZRc:= fun t29 t31 t61 => upper 29 13 31 61 (by decide) t29 (basePin 12 (by simp) (by decide)) t31 t61
  have ZSc:= fun t25 t29 t61 => upper 29 13 25 61 (by decide) t29 (basePin 12 (by simp) (by decide)) t25 t61
  have ZTc:= fun t26 t29 t30 t32 => upper 30 26 29 32 (by decide) t30 t26 t29 t32
  have ZUc:= fun t22 t26 t30 t32 => upper 30 22 26 32 (by decide) t30 t22 t26 t32
  have ZVc:= fun t14 t26 t30 t32 => upper 30 14 26 32 (by decide) t30 t14 t26 t32
  have ZWc:= fun t26 t30 t32 t62 => upper 30 26 32 62 (by decide) t30 t26 t32 t62
  have ZXc:= fun t26 t30 t32 t94 => upper 30 26 32 94 (by decide) t30 t26 t32 t94
  have ZYc:= fun t14 t22 t30 t32 => upper 30 14 22 32 (by decide) t30 t14 t22 t32
  have ZZc:= fun t22 t30 t32 t62 => upper 30 22 32 62 (by decide) t30 t22 t32 t62
  have Zad:= fun t14 t30 t32 t62 => upper 30 14 32 62 (by decide) t30 t14 t32 t62
  have Zbd:= fun t30 t32 t62 t94 => upper 30 32 62 94 (by decide) t30 t32 t62 t94
  have Zcd:= fun t22 t26 t30 t62 => upper 30 22 26 62 (by decide) t30 t22 t26 t62
  have Zdd:= fun t26 t30 t62 t94 => upper 30 26 62 94 (by decide) t30 t26 t62 t94
  have Zed:= fun t14 t22 t30 t62 => upper 30 14 22 62 (by decide) t30 t14 t22 t62
  have Zfd:= fun t22 t30 t62 t94 => upper 30 22 62 94 (by decide) t30 t22 t62 t94
  have Zgd:= square 30 32 94 96 (by unfold near; decide)
  have Zhd:= fun t23 t29 t31 t32 => upper 31 23 29 32 (by decide) t31 t23 t29 t32
  have Zid:= fun t29 t31 t32 t63 => upper 31 29 32 63 (by decide) t31 t29 t32 t63
  have Zjd:= fun t15 t23 t31 t32 => upper 31 15 23 32 (by decide) t31 t15 t23 t32
  have Zkd:= fun t23 t31 t32 t63 => upper 31 23 32 63 (by decide) t31 t23 t32 t63
  have Zld:= fun t15 t31 t32 t63 => upper 31 15 32 63 (by decide) t31 t15 t32 t63
  have Zmd:= fun t31 t32 t63 t95 => upper 31 32 63 95 (by decide) t31 t32 t63 t95
  have Znd:= fun t15 t23 t31 t63 => upper 31 15 23 63 (by decide) t31 t15 t23 t63
  have Zod:= square 31 32 95 96 (by unfold near; decide)
  have Zpd:= fun t28 t31 t32 t96 => upper 32 28 31 96 (by decide) t32 t28 t31 t96
  have Zqd:= fun t28 t30 t32 t96 => upper 32 28 30 96 (by decide) t32 t28 t30 t96
  have Zrd:= fun t24 t28 t32 t96 => upper 32 24 28 96 (by decide) t32 t24 t28 t96
  have Zsd:= fun n16 n24 n28 n30 n32 n64 n96 n160 => lowFive 31 15 23 27 29 63 30 (by decide +kernel) n32 n96 n160 n16 n24 n28 n30 n64
  have Ztd:= fun n16 n24 n28 n31 n32 n64 n96 n160 => lowFive 31 15 23 27 30 63 29 (by decide +kernel) n32 n96 n160 n16 n24 n28 n31 n64
  have Zud:= fun n16 n24 n30 n31 n32 n64 n96 n160 => lowFive 31 15 23 29 30 63 27 (by decide +kernel) n32 n96 n160 n16 n24 n30 n31 n64
  have Zvd:= fun n16 n28 n30 n31 n32 n64 n96 n160 => lowFive 31 15 27 29 30 63 23 (by decide +kernel) n32 n96 n160 n16 n28 n30 n31 n64
  have Zwd:= fun n24 n28 n30 n31 n32 n64 n96 n160 => lowFive 31 23 27 29 30 63 15 (by decide +kernel) n32 n96 n160 n24 n28 n30 n31 n64
  have Zxd:= fun n16 n24 n28 n30 n31 n32 n96 n160 => lowFive 31 15 23 27 29 30 63 (by decide +kernel) n32 n96 n160 n16 n24 n28 n30 n31
  have Zyd:= fun n16 n24 n28 n30 n31 n32 n64 n160 => lowSix 31 15 23 27 29 30 63 (by decide +kernel) n32 n160 n16 n24 n28 n30 n31 n64
  have Zzd:= exclude 7 31 (by decide +kernel)
  have ZAd:= exclude 11 31 (by decide +kernel)
  have ZBd:= exclude 13 31 (by decide +kernel)
  have ZCd:= exclude 19 31 (by decide +kernel)
  have ZDd:= exclude 25 31 (by decide +kernel)
  have ZEd:= fun t34 t36 t38 t42 => upper 34 36 38 42 (by decide) t34 t36 t38 t42
  have ZFd:= fun t34 t36 t38 t50 => upper 34 36 38 50 (by decide) t34 t36 t38 t50
  have ZGd:= fun t2 t34 t36 t38 => upper 34 2 36 38 (by decide) t34 t2 t36 t38
  have ZHd:= fun t35 t36 t39 t43 => upper 35 36 39 43 (by decide) t35 t36 t39 t43
  have ZId:= fun t35 t36 t39 t51 => upper 35 36 39 51 (by decide) t35 t36 t39 t51
  have ZJd:= fun t3 t35 t36 t39 => upper 35 3 36 39 (by decide) t35 t3 t36 t39
  have ZKd:= fun t35 t36 t43 t51 => upper 35 36 43 51 (by decide) t35 t36 t43 t51
  have ZLd:= fun t3 t35 t36 t43 => upper 35 3 36 43 (by decide) t35 t3 t36 t43
  have ZMd:= fun t3 t35 t36 t51 => upper 35 3 36 51 (by decide) t35 t3 t36 t51
  have ZNd:= fun n3 n33 n35 n39 n43 n51 n99 n163 => lowFive 34 2 32 38 42 50 35 (by decide +kernel) n35 n99 n163 n3 n33 n39 n43 n51
  have ZOd:= exclude 0 34 (by decide +kernel)
  have ZPd:= fun n4 n34 n36 n40 n44 n52 n100 n164 => lowFive 35 3 33 39 43 51 34 (by decide +kernel) n36 n100 n164 n4 n34 n40 n44 n52
  have ZQd:= fun n4 n35 n36 n40 n44 n52 n100 n164 => lowFive 35 3 34 39 43 51 33 (by decide +kernel) n36 n100 n164 n4 n35 n40 n44 n52
  have ZRd:= fun t37 t38 t39 t53 => upper 37 38 39 53 (by decide) t37 t38 t39 t53
  have ZSd:= fun n5 n33 n37 n39 n45 n53 n101 n165 => lowFive 36 4 32 38 44 52 37 (by decide +kernel) n37 n101 n165 n5 n33 n39 n45 n53
  have ZTd:= exclude 0 36 (by decide +kernel)
  have ZUd:= exclude 12 36 (by decide +kernel)
  have ZVd:= fun t34 t38 t46 t54 => upper 38 34 46 54 (by decide) t38 t34 t46 t54
  have ZWd:= fun t6 t34 t38 t46 => upper 38 6 34 46 (by decide) t38 t6 t34 t46
  have ZXd:= fun t6 t34 t38 t54 => upper 38 6 34 54 (by decide) t38 t6 t34 t54
  have ZYd:= fun t34 t38 t54 t102 => upper 38 34 54 102 (by decide) t38 t34 t54 t102
  have ZZd:= fun n6 n37 n38 n40 n46 n54 n102 n166 => lowFive 37 5 36 39 45 53 33 (by decide +kernel) n38 n102 n166 n6 n37 n40 n46 n54
  have Zae:= square 38 46 54 62 (by unfold near; decide)
  have Zbe:= fun t7 t35 t37 t39 => upper 39 7 35 37 (by decide) t39 t7 t35 t37
  have Zce:= fun t35 t39 t47 t55 => upper 39 35 47 55 (by decide) t39 t35 t47 t55
  have Zde:= fun t7 t35 t39 t47 => upper 39 7 35 47 (by decide) t39 t7 t35 t47
  have Zee:= fun t7 t35 t39 t55 => upper 39 7 35 55 (by decide) t39 t7 t35 t55
  have Zfe:= fun n7 n37 n39 n40 n47 n55 n103 n167 => lowFive 38 6 36 39 46 54 34 (by decide +kernel) n39 n103 n167 n7 n37 n40 n47 n55
  have Zge:= fun t36 t38 t40 => upper 40 8 36 38 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t38
  have Zhe:= fun n9 n33 n41 n42 n45 n57 n105 n169 => lowFive 40 8 32 41 44 56 42 (by decide +kernel) n41 n105 n169 n9 n33 n42 n45 n57
  have Zie:= fun t11 t35 t41 t43 => upper 43 11 35 41 (by decide) t43 t11 t35 t41
  have Zje:= fun t35 t43 t47 t59 => upper 43 35 47 59 (by decide) t43 t35 t47 t59
  have Zke:= fun t11 t35 t43 t47 => upper 43 11 35 47 (by decide) t43 t11 t35 t47
  have Zle:= fun t35 t43 t47 t107 => upper 43 35 47 107 (by decide) t43 t35 t47 t107
  have Zme:= fun t11 t43 t47 t59 => upper 43 11 47 59 (by decide) t43 t11 t47 t59
  have Zne:= fun t11 t35 t43 t59 => upper 43 11 35 59 (by decide) t43 t11 t35 t59
  have Zoe:= fun t11 t35 t43 t107 => upper 43 11 35 107 (by decide) t43 t11 t35 t107
  have Zpe:= fun t11 t43 t59 t107 => upper 43 11 59 107 (by decide) t43 t11 t59 t107
  have Zqe:= fun n11 n41 n43 n44 n47 n59 n107 n171 => lowFive 42 10 40 43 46 58 34 (by decide +kernel) n43 n107 n171 n11 n41 n44 n47 n59
  have Zre:= fun t45 t46 t47 => upper 45 13 46 47 (by decide) t45 (basePin 12 (by simp) (by decide)) t46 t47
  have Zse:= fun t45 t46 t61 => upper 45 13 46 61 (by decide) t45 (basePin 12 (by simp) (by decide)) t46 t61
  have Zte:= fun t41 t45 t61 => upper 45 13 41 61 (by decide) t45 (basePin 12 (by simp) (by decide)) t41 t61
  have Zue:= fun t37 t45 t61 => upper 45 13 37 61 (by decide) t45 (basePin 12 (by simp) (by decide)) t37 t61
  have Zve:= fun t38 t45 t46 t48 => upper 46 38 45 48 (by decide) t46 t38 t45 t48
  have Zwe:= fun t45 t46 t48 t62 => upper 46 45 48 62 (by decide) t46 t45 t48 t62
  have Zxe:= fun t38 t46 t48 t62 => upper 46 38 48 62 (by decide) t46 t38 t48 t62
  have Zye:= fun t38 t46 t48 t110 => upper 46 38 48 110 (by decide) t46 t38 t48 t110
  have Zze:= fun t14 t38 t46 t62 => upper 46 14 38 62 (by decide) t46 t14 t38 t62
  have ZAe:= fun t38 t46 t62 t110 => upper 46 38 62 110 (by decide) t46 t38 t62 t110
  have ZBe:= square 46 48 62 64 (by unfold near; decide)
  have ZCe:= fun t43 t45 t47 t48 => upper 47 43 45 48 (by decide) t47 t43 t45 t48
  have ZDe:= fun t39 t43 t47 t48 => upper 47 39 43 48 (by decide) t47 t39 t43 t48
  have ZEe:= fun t43 t47 t48 t63 => upper 47 43 48 63 (by decide) t47 t43 t48 t63
  have ZFe:= fun t15 t43 t47 t48 => upper 47 15 43 48 (by decide) t47 t15 t43 t48
  have ZGe:= fun t43 t47 t48 t111 => upper 47 43 48 111 (by decide) t47 t43 t48 t111
  have ZHe:= fun t39 t47 t48 t63 => upper 47 39 48 63 (by decide) t47 t39 t48 t63
  have ZIe:= fun t39 t47 t48 t111 => upper 47 39 48 111 (by decide) t47 t39 t48 t111
  have ZJe:= fun t15 t47 t48 t63 => upper 47 15 48 63 (by decide) t47 t15 t48 t63
  have ZKe:= fun t47 t48 t63 t111 => upper 47 48 63 111 (by decide) t47 t48 t63 t111
  have ZLe:= fun t39 t43 t47 t63 => upper 47 39 43 63 (by decide) t47 t39 t43 t63
  have ZMe:= fun t43 t47 t63 t111 => upper 47 43 63 111 (by decide) t47 t43 t63 t111
  have ZNe:= square 47 48 111 112 (by unfold near; decide)
  have ZOe:= fun t16 t46 t48 t112 => upper 48 16 46 112 (by decide) t48 t16 t46 t112
  have ZPe:= fun n16 n40 n44 n46 n48 n64 n112 n176 => lowFive 47 15 39 43 45 63 46 (by decide +kernel) n48 n112 n176 n16 n40 n44 n46 n64
  have ZQe:= fun n16 n40 n44 n47 n48 n64 n112 n176 => lowFive 47 15 39 43 46 63 45 (by decide +kernel) n48 n112 n176 n16 n40 n44 n47 n64
  have ZRe:= fun n16 n40 n46 n47 n48 n64 n112 n176 => lowFive 47 15 39 45 46 63 43 (by decide +kernel) n48 n112 n176 n16 n40 n46 n47 n64
  have ZSe:= fun n16 n44 n46 n47 n48 n64 n112 n176 => lowFive 47 15 43 45 46 63 39 (by decide +kernel) n48 n112 n176 n16 n44 n46 n47 n64
  have ZTe:= fun n16 n40 n44 n46 n47 n48 n112 n176 => lowFive 47 15 39 43 45 46 63 (by decide +kernel) n48 n112 n176 n16 n40 n44 n46 n47
  have ZUe:= fun n40 n44 n46 n47 n48 n64 n112 n176 => lowFive 47 39 43 45 46 63 15 (by decide +kernel) n48 n112 n176 n40 n44 n46 n47 n64
  have ZVe:= fun n16 n40 n44 n46 n47 n48 n64 n176 => lowSix 47 15 39 43 45 46 63 (by decide +kernel) n48 n176 n16 n40 n44 n46 n47 n64
  have ZWe:= exclude 7 47 (by decide +kernel)
  have ZXe:= exclude 11 47 (by decide +kernel)
  have ZYe:= exclude 13 47 (by decide +kernel)
  have ZZe:= exclude 14 47 (by decide +kernel)
  have Zaf:= exclude 19 47 (by decide +kernel)
  have Zbf:= exclude 21 47 (by decide +kernel)
  have Zcf:= exclude 22 47 (by decide +kernel)
  have Zdf:= exclude 25 47 (by decide +kernel)
  have Zef:= exclude 31 47 (by decide +kernel)
  have Zff:= exclude 37 47 (by decide +kernel)
  have Zgf:= exclude 38 47 (by decide +kernel)
  have Zhf:= exclude 42 47 (by decide +kernel)
  have Zif:= fun t53 t57 => upper 49 53 57 113 (by decide) (basePin 48 (by simp) (by decide)) t53 t57 (alt 48 (by simp) (by decide))
  have Zjf : (¬f 17 → ¬f 33 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → ¬f 177 → False):= by
    intro n17 n33 n50 n51 n53 n57 n177
    have n49:= basePin 48 (by simp) (by decide)
    have r:= n49
    change ∃ i, (z i).2.val=48 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n177 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n177 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (48 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (48 ^^^ q.val) = true →
            q.val=16 ∨ q.val=32 ∨ q.val=49 ∨ q.val=50 ∨ q.val=52 ∨ q.val=56:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n17 ⟨j,t,sj⟩).elim
        · exact (n33 ⟨j,t,sj⟩).elim
        · exact (n50 ⟨j,t,sj⟩).elim
        · exact (n51 ⟨j,t,sj⟩).elim
        · exact (n53 ⟨j,t,sj⟩).elim
        · exact (n57 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have Zkf:= exclude 0 48 (by decide +kernel)
  have Zlf:= exclude 9 48 (by decide +kernel)
  have Zmf:= exclude 10 48 (by decide +kernel)
  have Znf:= exclude 12 48 (by decide +kernel)
  have Zof:= exclude 17 48 (by decide +kernel)
  have Zpf:= exclude 24 48 (by decide +kernel)
  have Zqf:= exclude 34 48 (by decide +kernel)
  have Zrf:= exclude 40 48 (by decide +kernel)
  have Zsf:= fun t51 t55 t59 => upper 51 49 55 59 (by decide) t51 (basePin 48 (by simp) (by decide)) t55 t59
  have Ztf:= fun t35 t51 t55 => upper 51 35 49 55 (by decide) t51 t35 (basePin 48 (by simp) (by decide)) t55
  have Zuf:= fun t35 t51 t59 => upper 51 35 49 59 (by decide) t51 t35 (basePin 48 (by simp) (by decide)) t59
  have Zvf:= fun t53 t54 t55 => upper 53 49 54 55 (by decide) t53 (basePin 48 (by simp) (by decide)) t54 t55
  have Zwf:= fun t53 t54 t61 => upper 53 49 54 61 (by decide) t53 (basePin 48 (by simp) (by decide)) t54 t61
  have Zxf:= fun t53 t55 t61 => upper 53 49 55 61 (by decide) t53 (basePin 48 (by simp) (by decide)) t55 t61
  have Zyf:= fun t21 t53 t61 => upper 53 21 49 61 (by decide) t53 t21 (basePin 48 (by simp) (by decide)) t61
  have Zzf:= fun t38 t53 t54 t56 => upper 54 38 53 56 (by decide) t54 t38 t53 t56
  have ZAf:= fun t38 t53 t54 t62 => upper 54 38 53 62 (by decide) t54 t38 t53 t62
  have ZBf:= fun t22 t53 t54 t62 => upper 54 22 53 62 (by decide) t54 t22 t53 t62
  have ZCf:= fun t38 t54 t56 t62 => upper 54 38 56 62 (by decide) t54 t38 t56 t62
  have ZDf:= fun t22 t54 t56 t62 => upper 54 22 56 62 (by decide) t54 t22 t56 t62
  have ZEf:= fun t22 t38 t54 t56 => upper 54 22 38 56 (by decide) t54 t22 t38 t56
  have ZFf:= fun t38 t54 t56 t118 => upper 54 38 56 118 (by decide) t54 t38 t56 t118
  have ZGf:= fun t22 t38 t54 t62 => upper 54 22 38 62 (by decide) t54 t22 t38 t62
  have ZHf:= fun t38 t54 t62 t118 => upper 54 38 62 118 (by decide) t54 t38 t62 t118
  have ZIf:= fun t22 t38 t54 t118 => upper 54 22 38 118 (by decide) t54 t22 t38 t118
  have ZJf:= square 54 56 62 64 (by unfold near; decide)
  have ZKf:= square 54 56 118 120 (by unfold near; decide)
  have ZLf:= fun t53 t55 t56 t63 => upper 55 53 56 63 (by decide) t55 t53 t56 t63
  have ZMf:= fun t23 t53 t55 t56 => upper 55 23 53 56 (by decide) t55 t23 t53 t56
  have ZNf:= fun t23 t51 t55 t56 => upper 55 23 51 56 (by decide) t55 t23 t51 t56
  have ZOf:= fun t39 t55 t56 t63 => upper 55 39 56 63 (by decide) t55 t39 t56 t63
  have ZPf:= fun t23 t55 t56 t63 => upper 55 23 56 63 (by decide) t55 t23 t56 t63
  have ZQf:= fun t55 t56 t63 t119 => upper 55 56 63 119 (by decide) t55 t56 t63 t119
  have ZRf:= fun t23 t39 t55 t56 => upper 55 23 39 56 (by decide) t55 t23 t39 t56
  have ZSf:= fun t39 t55 t56 t119 => upper 55 39 56 119 (by decide) t55 t39 t56 t119
  have ZTf:= fun t23 t55 t56 t119 => upper 55 23 56 119 (by decide) t55 t23 t56 t119
  have ZUf:= fun t39 t53 t55 t63 => upper 55 39 53 63 (by decide) t55 t39 t53 t63
  have ZVf:= fun t23 t51 t55 t63 => upper 55 23 51 63 (by decide) t55 t23 t51 t63
  have ZWf:= fun t23 t39 t55 t63 => upper 55 23 39 63 (by decide) t55 t23 t39 t63
  have ZXf:= fun t23 t55 t63 t119 => upper 55 23 63 119 (by decide) t55 t23 t63 t119
  have ZYf:= square 55 56 63 64 (by unfold near; decide)
  have ZZf:= square 55 56 119 120 (by unfold near; decide)
  have Zag:= fun n24 n40 n52 n54 n56 n64 n120 n184 => lowFive 55 23 39 51 53 63 54 (by decide +kernel) n56 n120 n184 n24 n40 n52 n54 n64
  have Zbg:= fun n24 n40 n52 n55 n56 n64 n120 n184 => lowFive 55 23 39 51 54 63 53 (by decide +kernel) n56 n120 n184 n24 n40 n52 n55 n64
  have Zcg:= fun n24 n40 n54 n55 n56 n64 n120 n184 => lowFive 55 23 39 53 54 63 51 (by decide +kernel) n56 n120 n184 n24 n40 n54 n55 n64
  have Zdg:= fun n24 n40 n52 n54 n55 n56 n120 n184 => lowFive 55 23 39 51 53 54 63 (by decide +kernel) n56 n120 n184 n24 n40 n52 n54 n55
  have Zeg:= fun n40 n52 n54 n55 n56 n64 n120 n184 => lowFive 55 39 51 53 54 63 23 (by decide +kernel) n56 n120 n184 n40 n52 n54 n55 n64
  have Zfg:= fun n24 n40 n52 n54 n55 n56 n64 n184 => lowSix 55 23 39 51 53 54 63 (by decide +kernel) n56 n184 n24 n40 n52 n54 n55 n64
  have Zgg:= exclude 7 55 (by decide +kernel)
  have Zhg:= exclude 11 55 (by decide +kernel)
  have Zig:= exclude 13 55 (by decide +kernel)
  have Zjg:= exclude 19 55 (by decide +kernel)
  have Zkg:= exclude 21 55 (by decide +kernel)
  have Zlg:= exclude 22 55 (by decide +kernel)
  have Zmg:= exclude 25 55 (by decide +kernel)
  have Zng:= exclude 31 55 (by decide +kernel)
  have Zog:= exclude 37 55 (by decide +kernel)
  have Zpg:= exclude 42 55 (by decide +kernel)
  have Zqg:= exclude 47 55 (by decide +kernel)
  have Zrg:= fun t57 t58 t59 => upper 57 49 58 59 (by decide) t57 (basePin 48 (by simp) (by decide)) t58 t59
  have Zsg:= fun t57 t58 t61 => upper 57 49 58 61 (by decide) t57 (basePin 48 (by simp) (by decide)) t58 t61
  have Ztg:= fun t25 t57 t61 => upper 57 25 49 61 (by decide) t57 t25 (basePin 48 (by simp) (by decide)) t61
  have Zug:= fun n25 n41 n57 n58 n59 n61 n121 n185 => lowFive 56 24 40 57 58 60 48 (by decide +kernel) n57 n121 n185 n25 n41 n58 n59 n61
  have Zvg:= square 57 58 59 60 (by unfold near; decide)
  have Zwg:= fun t57 t58 t60 t62 => upper 58 57 60 62 (by decide) t58 t57 t60 t62
  have Zxg:= fun t26 t57 t58 t60 => upper 58 26 57 60 (by decide) t58 t26 t57 t60
  have Zyg:= fun t26 t57 t58 t62 => upper 58 26 57 62 (by decide) t58 t26 t57 t62
  have Zzg:= fun t26 t58 t60 t62 => upper 58 26 60 62 (by decide) t58 t26 t60 t62
  have ZAg:= fun t58 t60 t62 t122 => upper 58 60 62 122 (by decide) t58 t60 t62 t122
  have ZBg:= fun t26 t58 t60 t122 => upper 58 26 60 122 (by decide) t58 t26 t60 t122
  have ZCg:= fun t26 t58 t62 t122 => upper 58 26 62 122 (by decide) t58 t26 t62 t122
  have ZDg:= fun n26 n42 n50 n57 n58 n62 n122 n186 => lowFive 57 25 41 49 56 61 59 (by decide +kernel) n58 n122 n186 n26 n42 n50 n57 n62
  have ZEg:= fun n26 n42 n50 n57 n58 n60 n122 n186 => lowFive 57 25 41 49 56 59 61 (by decide +kernel) n58 n122 n186 n26 n42 n50 n57 n60
  have ZFg:= square 58 60 62 64 (by unfold near; decide)
  have ZGg:= exclude 0 57 (by decide +kernel)
  have ZHg:= exclude 48 57 (by decide +kernel)
  have ZIg:= fun t57 t59 t60 t63 => upper 59 57 60 63 (by decide) t59 t57 t60 t63
  have ZJg:= fun t43 t57 t59 t60 => upper 59 43 57 60 (by decide) t59 t43 t57 t60
  have ZKg:= fun t51 t59 t60 t63 => upper 59 51 60 63 (by decide) t59 t51 t60 t63
  have ZLg:= fun t43 t59 t60 t63 => upper 59 43 60 63 (by decide) t59 t43 t60 t63
  have ZMg:= fun t59 t60 t63 t123 => upper 59 60 63 123 (by decide) t59 t60 t63 t123
  have ZNg:= fun t43 t51 t59 t60 => upper 59 43 51 60 (by decide) t59 t43 t51 t60
  have ZOg:= fun t43 t59 t60 t123 => upper 59 43 60 123 (by decide) t59 t43 t60 t123
  have ZPg:= fun t43 t51 t59 t63 => upper 59 43 51 63 (by decide) t59 t43 t51 t63
  have ZQg:= fun n27 n43 n51 n57 n59 n63 n123 n187 => lowFive 58 26 42 50 56 62 59 (by decide +kernel) n59 n123 n187 n27 n43 n51 n57 n63
  have ZRg:= square 59 60 123 124 (by unfold near; decide)
  have ZSg:= exclude 0 58 (by decide +kernel)
  have ZTg:= exclude 12 58 (by decide +kernel)
  have ZUg:= exclude 57 58 (by decide +kernel)
  have ZVg:= fun t28 t58 t59 t60 => upper 60 28 58 59 (by decide) t60 t28 t58 t59
  have ZWg:= fun t28 t58 t60 t124 => upper 60 28 58 124 (by decide) t60 t28 t58 t124
  have ZXg:= fun n28 n44 n52 n58 n60 n64 n124 n188 => lowFive 59 27 43 51 57 63 58 (by decide +kernel) n60 n124 n188 n28 n44 n52 n58 n64
  have ZYg:= fun n28 n44 n52 n59 n60 n64 n124 n188 => lowFive 59 27 43 51 58 63 57 (by decide +kernel) n60 n124 n188 n28 n44 n52 n59 n64
  have ZZg:= fun n28 n44 n52 n58 n59 n60 n124 n188 => lowFive 59 27 43 51 57 58 63 (by decide +kernel) n60 n124 n188 n28 n44 n52 n58 n59
  have Zah:= fun n28 n44 n58 n59 n60 n64 n124 n188 => lowFive 59 27 43 57 58 63 51 (by decide +kernel) n60 n124 n188 n28 n44 n58 n59 n64
  have Zbh:= fun n28 n52 n58 n59 n60 n64 n124 n188 => lowFive 59 27 51 57 58 63 43 (by decide +kernel) n60 n124 n188 n28 n52 n58 n59 n64
  have Zch:= fun n44 n52 n58 n59 n60 n64 n124 n188 => lowFive 59 43 51 57 58 63 27 (by decide +kernel) n60 n124 n188 n44 n52 n58 n59 n64
  have Zdh:= fun n28 n44 n52 n58 n59 n60 n64 n188 => lowSix 59 27 43 51 57 58 63 (by decide +kernel) n60 n188 n28 n44 n52 n58 n59 n64
  have Zeh:= exclude 7 59 (by decide +kernel)
  have Zfh:= exclude 11 59 (by decide +kernel)
  have Zgh:= exclude 13 59 (by decide +kernel)
  have Zhh:= exclude 19 59 (by decide +kernel)
  have Zih:= exclude 22 59 (by decide +kernel)
  have Zjh:= exclude 25 59 (by decide +kernel)
  have Zkh:= exclude 31 59 (by decide +kernel)
  have Zlh:= exclude 47 59 (by decide +kernel)
  have Zmh:= exclude 55 59 (by decide +kernel)
  have Znh:= exclude 56 59 (by decide +kernel)
  have Zoh:= fun t57 t61 t62 t63 => upper 61 57 62 63 (by decide) t61 t57 t62 t63
  have Zph:= fun t53 t61 t62 t63 => upper 61 53 62 63 (by decide) t61 t53 t62 t63
  have Zqh:= fun t45 t61 t62 t63 => upper 61 45 62 63 (by decide) t61 t45 t62 t63
  have Zrh:= fun t29 t61 t62 t63 => upper 61 29 62 63 (by decide) t61 t29 t62 t63
  have Zsh:= fun t61 t62 t63 t125 => upper 61 62 63 125 (by decide) t61 t62 t63 t125
  have Zth:= fun t29 t53 t61 t62 => upper 61 29 53 62 (by decide) t61 t29 t53 t62
  have Zuh:= fun t53 t61 t63 t125 => upper 61 53 63 125 (by decide) t61 t53 t63 t125
  have Zvh:= fun n29 n45 n53 n57 n61 n63 n125 n189 => lowFive 60 28 44 52 56 62 61 (by decide +kernel) n61 n125 n189 n29 n45 n53 n57 n63
  have Zwh:= fun n29 n45 n53 n57 n61 n62 n125 n189 => lowFive 60 28 44 52 56 61 62 (by decide +kernel) n61 n125 n189 n29 n45 n53 n57 n62
  have Zxh:= exclude 12 60 (by decide +kernel)
  have Zyh:= exclude 24 60 (by decide +kernel)
  have Zzh:= exclude 48 60 (by decide +kernel)
  have ZAh:= fun t54 t58 t61 t62 => upper 62 54 58 61 (by decide) t62 t54 t58 t61
  have ZBh:= fun t30 t58 t61 t62 => upper 62 30 58 61 (by decide) t62 t30 t58 t61
  have ZCh:= fun t30 t46 t58 t62 => upper 62 30 46 58 (by decide) t62 t30 t46 t58
  have ZDh:= fun t46 t58 t62 t126 => upper 62 46 58 126 (by decide) t62 t46 t58 t126
  have ZEh:= fun n30 n46 n54 n58 n62 n64 n126 n190 => lowFive 61 29 45 53 57 63 60 (by decide +kernel) n62 n126 n190 n30 n46 n54 n58 n64
  have ZFh:= fun n30 n46 n54 n61 n62 n64 n126 n190 => lowFive 61 29 45 53 60 63 57 (by decide +kernel) n62 n126 n190 n30 n46 n54 n61 n64
  have ZGh:= fun n30 n46 n58 n61 n62 n64 n126 n190 => lowFive 61 29 45 57 60 63 53 (by decide +kernel) n62 n126 n190 n30 n46 n58 n61 n64
  have ZHh:= fun n30 n54 n58 n61 n62 n64 n126 n190 => lowFive 61 29 53 57 60 63 45 (by decide +kernel) n62 n126 n190 n30 n54 n58 n61 n64
  have ZIh:= fun n46 n54 n58 n61 n62 n64 n126 n190 => lowFive 61 45 53 57 60 63 29 (by decide +kernel) n62 n126 n190 n46 n54 n58 n61 n64
  have ZJh:= exclude 11 61 (by decide +kernel)
  have ZKh:= exclude 19 61 (by decide +kernel)
  have ZLh:= exclude 21 61 (by decide +kernel)
  have ZMh:= exclude 25 61 (by decide +kernel)
  have ZNh:= exclude 31 61 (by decide +kernel)
  have ZOh:= exclude 47 61 (by decide +kernel)
  have ZPh:= exclude 55 61 (by decide +kernel)
  have ZQh:= exclude 59 61 (by decide +kernel)
  have ZRh:= fun t55 t59 t61 t63 => upper 63 55 59 61 (by decide) t63 t55 t59 t61
  have ZSh:= fun t47 t59 t61 t63 => upper 63 47 59 61 (by decide) t63 t47 t59 t61
  have ZTh:= fun t31 t59 t61 t63 => upper 63 31 59 61 (by decide) t63 t31 t59 t61
  have ZUh:= fun t31 t47 t61 t63 => upper 63 31 47 61 (by decide) t63 t31 t47 t61
  have ZVh:= fun t55 t59 t63 t127 => upper 63 55 59 127 (by decide) t63 t55 t59 t127
  have ZWh:= fun t31 t47 t59 t63 => upper 63 31 47 59 (by decide) t63 t31 t47 t59
  have ZXh:= fun t31 t59 t63 t127 => upper 63 31 59 127 (by decide) t63 t31 t59 t127
  have ZYh:= fun n31 n47 n55 n59 n63 n64 n127 n191 => lowFive 62 30 46 54 58 63 60 (by decide +kernel) n63 n127 n191 n31 n47 n55 n59 n64
  have ZZh:= fun n31 n47 n55 n61 n63 n64 n127 n191 => lowFive 62 30 46 54 60 63 58 (by decide +kernel) n63 n127 n191 n31 n47 n55 n61 n64
  have Zai:= fun n31 n47 n59 n61 n63 n64 n127 n191 => lowFive 62 30 46 58 60 63 54 (by decide +kernel) n63 n127 n191 n31 n47 n59 n61 n64
  have Zbi:= fun n31 n55 n59 n61 n63 n64 n127 n191 => lowFive 62 30 54 58 60 63 46 (by decide +kernel) n63 n127 n191 n31 n55 n59 n61 n64
  have Zci:= fun n47 n55 n59 n61 n63 n64 n127 n191 => lowFive 62 46 54 58 60 63 30 (by decide +kernel) n63 n127 n191 n47 n55 n59 n61 n64
  have Zdi:= exclude 11 62 (by decide +kernel)
  have Zei:= exclude 31 62 (by decide +kernel)
  have Zfi:= exclude 47 62 (by decide +kernel)
  have Zgi:= exclude 55 62 (by decide +kernel)
  have Zhi:= exclude 59 62 (by decide +kernel)
  have Zii:= fun t60 t62 t63 t64 => upper 64 60 62 63 (by decide) t64 t60 t62 t63
  have Zji:= fun t56 t62 t63 t64 => upper 64 56 62 63 (by decide) t64 t56 t62 t63
  have Zki:= fun t48 t62 t63 t64 => upper 64 48 62 63 (by decide) t64 t48 t62 t63
  have Zli:= fun t32 t62 t63 t64 => upper 64 32 62 63 (by decide) t64 t32 t62 t63
  have Zmi:= fun t56 t60 t63 t64 => upper 64 56 60 63 (by decide) t64 t56 t60 t63
  have Zni:= fun t48 t60 t63 t64 => upper 64 48 60 63 (by decide) t64 t48 t60 t63
  have Zoi:= fun t32 t60 t63 t64 => upper 64 32 60 63 (by decide) t64 t32 t60 t63
  have Zpi:= fun t48 t56 t63 t64 => upper 64 48 56 63 (by decide) t64 t48 t56 t63
  have Zqi:= fun t32 t56 t63 t64 => upper 64 32 56 63 (by decide) t64 t32 t56 t63
  have Zri:= fun t32 t48 t63 t64 => upper 64 32 48 63 (by decide) t64 t32 t48 t63
  have Zsi:= fun t56 t60 t62 t64 => upper 64 56 60 62 (by decide) t64 t56 t60 t62
  have Zti:= fun t48 t60 t62 t64 => upper 64 48 60 62 (by decide) t64 t48 t60 t62
  have Zui:= fun t32 t60 t62 t64 => upper 64 32 60 62 (by decide) t64 t32 t60 t62
  have Zvi:= fun t48 t56 t62 t64 => upper 64 48 56 62 (by decide) t64 t48 t56 t62
  have Zwi:= fun t32 t56 t62 t64 => upper 64 32 56 62 (by decide) t64 t32 t56 t62
  have Zxi:= fun t32 t48 t62 t64 => upper 64 32 48 62 (by decide) t64 t32 t48 t62
  have Zyi:= fun t48 t56 t60 t64 => upper 64 48 56 60 (by decide) t64 t48 t56 t60
  have Zzi:= fun t32 t56 t60 t64 => upper 64 32 56 60 (by decide) t64 t32 t56 t60
  have ZAi:= fun t56 t60 t64 t128 => upper 64 56 60 128 (by decide) t64 t56 t60 t128
  have ZBi:= fun t32 t48 t60 t64 => upper 64 32 48 60 (by decide) t64 t32 t48 t60
  have ZCi:= fun t48 t60 t64 t128 => upper 64 48 60 128 (by decide) t64 t48 t60 t128
  have ZDi:= fun t32 t48 t56 t64 => upper 64 32 48 56 (by decide) t64 t32 t48 t56
  have ZEi:= fun t48 t56 t64 t128 => upper 64 48 56 128 (by decide) t64 t48 t56 t128
  have ZFi:= fun t66 t97 => upper 65 1 66 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t66 t97
  have ZGi:= fun t67 t97 => upper 65 1 67 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t97
  have ZHi:= fun t68 t76 t84 => upper 68 72 76 84 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t84
  have ZIi:= fun n4 n66 n67 n68 n76 n84 n100 => sideFive 3 1 2 11 19 35 7 (by decide +kernel) n68 n4 n66 n67 n76 n84 n100
  have ZJi:= fun t70 t78 t86 => upper 70 72 78 86 (by decide) t70 (alt 7 (by simp) (by decide)) t78 t86
  have ZKi:= fun n6 n66 n69 n70 n78 n86 n102 => sideFive 5 1 4 13 21 37 7 (by decide +kernel) n70 n6 n66 n69 n78 n86 n102
  have ZLi:= fun t71 t79 t87 => upper 71 72 79 87 (by decide) t71 (alt 7 (by simp) (by decide)) t79 t87
  have ZMi:= fun t71 t79 t103 => upper 71 72 79 103 (by decide) t71 (alt 7 (by simp) (by decide)) t79 t103
  have ZNi:= fun t71 t87 t103 => upper 71 72 87 103 (by decide) t71 (alt 7 (by simp) (by decide)) t87 t103
  have ZOi:= fun n7 n67 n69 n71 n79 n87 n103 => sideFive 6 2 4 14 22 38 7 (by decide +kernel) n71 n7 n67 n69 n79 n87 n103
  have ZPi:= fun t70 t71 => upper 72 8 70 71 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t71
  have ZQi:= fun t68 t71 => upper 72 8 68 71 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t71
  have ZRi:= fun t71 t80 => upper 72 8 71 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t80
  have ZSi:= fun t71 t88 => upper 72 8 71 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t88
  have ZTi:= fun t71 t104 => upper 72 8 71 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t104
  have ZUi:= fun t68 t70 => upper 72 8 68 70 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t70
  have ZVi:= fun t70 t80 => upper 72 8 70 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t80
  have ZWi:= fun t70 t104 => upper 72 8 70 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t104
  have ZXi:= fun t68 t80 => upper 72 8 68 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t80
  have ZYi:= fun t68 t88 => upper 72 8 68 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t88
  have ZZi:= fun t68 t104 => upper 72 8 68 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t104
  have Zaj:= fun t80 t88 => upper 72 8 80 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t80 t88
  have Zbj:= fun t80 t104 => upper 72 8 80 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t80 t104
  have Zcj:= fun t88 t104 => upper 72 8 88 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t88 t104
  have Zdj : (¬f 68 → ¬f 70 → ¬f 71 → ¬f 80 → ¬f 88 → ¬f 104 → False):= by
    intro n68 n70 n71 n80 n88 n104
    have n72:= alt 7 (by simp) (by decide)
    have r:= n72
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩:= r
    have diff : (z i).1 ≠ (z 0).1:= by intro eq; simp [eq] at si
    have l : i ≠ 0:= by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51:= by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (7 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (7 ^^^ q.val) = true →
            q.val=3 ∨ q.val=5 ∨ q.val=6 ∨ q.val=15 ∨ q.val=23 ∨ q.val=39:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n68 ⟨j,t,sj⟩).elim
        · exact (n70 ⟨j,t,sj⟩).elim
        · exact (n71 ⟨j,t,sj⟩).elim
        · exact (n80 ⟨j,t,sj⟩).elim
        · exact (n88 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1:= by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have Zej:= fun t74 t76 t78 t106 => upper 74 76 78 106 (by decide) t74 t76 t78 t106
  have Zfj:= fun t74 t76 t90 t106 => upper 74 76 90 106 (by decide) t74 t76 t90 t106
  have Zgj:= fun t10 t74 t76 t106 => upper 74 10 76 106 (by decide) t74 t10 t76 t106
  have Zhj:= fun t74 t78 t90 t106 => upper 74 78 90 106 (by decide) t74 t78 t90 t106
  have Zij:= fun t10 t74 t90 t106 => upper 74 10 90 106 (by decide) t74 t10 t90 t106
  have Zjj:= fun n10 n66 n73 n74 n76 n78 n90 => sideFive 9 1 8 11 13 25 41 (by decide +kernel) n74 n10 n66 n73 n76 n78 n90
  have Zkj:= square 74 76 106 108 (by unfold near; decide)
  have Zlj:= square 74 90 106 122 (by unfold near; decide)
  have Zmj:= fun t75 t76 t79 t91 => upper 75 76 79 91 (by decide) t75 t76 t79 t91
  have Znj:= fun t75 t76 t79 t107 => upper 75 76 79 107 (by decide) t75 t76 t79 t107
  have Zoj:= fun t75 t76 t91 t107 => upper 75 76 91 107 (by decide) t75 t76 t91 t107
  have Zpj:= fun t11 t75 t76 t91 => upper 75 11 76 91 (by decide) t75 t11 t76 t91
  have Zqj:= fun t75 t79 t91 t107 => upper 75 79 91 107 (by decide) t75 t79 t91 t107
  have Zrj:= fun t11 t75 t79 t91 => upper 75 11 79 91 (by decide) t75 t11 t79 t91
  have Zsj:= fun t11 t75 t91 t107 => upper 75 11 91 107 (by decide) t75 t11 t91 t107
  have Ztj:= fun n11 n67 n73 n75 n76 n79 n107 => sideFive 10 2 8 11 14 42 26 (by decide +kernel) n75 n11 n67 n73 n76 n79 n107
  have Zuj:= square 75 76 91 92 (by unfold near; decide)
  have Zvj:= fun t74 t75 t76 t92 => upper 76 74 75 92 (by decide) t76 t74 t75 t92
  have Zwj:= fun t12 t74 t75 t76 => upper 76 12 74 75 (by decide) t76 t12 t74 t75
  have Zxj:= fun t75 t76 t80 t108 => upper 76 75 80 108 (by decide) t76 t75 t80 t108
  have Zyj:= fun t12 t75 t76 t108 => upper 76 12 75 108 (by decide) t76 t12 t75 t108
  have Zzj:= fun t12 t74 t76 t92 => upper 76 12 74 92 (by decide) t76 t12 t74 t92
  have ZAj:= fun n12 n68 n74 n76 n80 n92 n108 => sideFive 11 3 9 15 27 43 10 (by decide +kernel) n76 n12 n68 n74 n80 n92 n108
  have ZBj:= fun n12 n68 n75 n76 n80 n92 n108 => sideFive 11 3 10 15 27 43 9 (by decide +kernel) n76 n12 n68 n75 n80 n92 n108
  have ZCj:= fun n12 n68 n74 n75 n76 n92 n108 => sideFive 11 3 9 10 27 43 15 (by decide +kernel) n76 n12 n68 n74 n75 n92 n108
  have ZDj:= fun n12 n74 n75 n76 n80 n92 n108 => sideFive 11 9 10 15 27 43 3 (by decide +kernel) n76 n12 n74 n75 n80 n92 n108
  have ZEj:= fun n12 n68 n74 n75 n76 n80 n108 => sideFive 11 3 9 10 15 43 27 (by decide +kernel) n76 n12 n68 n74 n75 n80 n108
  have ZFj:= fun n12 n68 n74 n75 n76 n80 n92 => sideFive 11 3 9 10 15 27 43 (by decide +kernel) n76 n12 n68 n74 n75 n80 n92
  have ZGj:= fun n68 n74 n75 n76 n80 n92 n108 => sideSix 11 3 9 10 15 27 43 (by decide +kernel) n76 n68 n74 n75 n80 n92 n108
  have ZHj:= fun t78 t93 => upper 77 13 78 93 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t93
  have ZIj:= fun t78 t109 => upper 77 13 78 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t109
  have ZJj:= fun t79 t93 => upper 77 13 79 93 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t79 t93
  have ZKj:= fun t93 t109 => upper 77 13 93 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t93 t109
  have ZLj : (¬f 69 → ¬f 73 → ¬f 78 → ¬f 79 → ¬f 93 → ¬f 109 → False):= by
    intro n69 n73 n78 n79 n93 n109
    have n77:= alt 12 (by simp) (by decide)
    have r:= n77
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩:= r
    have diff : (z i).1 ≠ (z 0).1:= by intro eq; simp [eq] at si
    have l : i ≠ 0:= by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51:= by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (12 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (12 ^^^ q.val) = true →
            q.val=4 ∨ q.val=8 ∨ q.val=13 ∨ q.val=14 ∨ q.val=28 ∨ q.val=44:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n69 ⟨j,t,sj⟩).elim
        · exact (n73 ⟨j,t,sj⟩).elim
        · exact (n78 ⟨j,t,sj⟩).elim
        · exact (n79 ⟨j,t,sj⟩).elim
        · exact (n93 ⟨j,t,sj⟩).elim
        · exact (n109 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1:= by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have ZMj:= fun t74 t78 t80 => upper 78 74 77 80 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t80
  have ZNj:= fun t70 t74 t78 => upper 78 70 74 77 (by decide) t78 t70 t74 (alt 12 (by simp) (by decide))
  have ZOj:= fun t74 t78 t94 => upper 78 74 77 94 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t94
  have ZPj:= fun t74 t78 t110 => upper 78 74 77 110 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t110
  have ZQj:= fun t78 t94 t110 => upper 78 77 94 110 (by decide) t78 (alt 12 (by simp) (by decide)) t94 t110
  have ZRj:= fun n14 n70 n74 n78 n80 n94 n110 => sideFive 13 5 9 15 29 45 12 (by decide +kernel) n78 n14 n70 n74 n80 n94 n110
  have ZSj:= fun t75 t79 t111 => upper 79 75 77 111 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t111
  have ZTj:= fun t71 t79 t95 => upper 79 71 77 95 (by decide) t79 t71 (alt 12 (by simp) (by decide)) t95
  have ZUj:= fun t71 t79 t111 => upper 79 71 77 111 (by decide) t79 t71 (alt 12 (by simp) (by decide)) t111
  have ZVj:= fun t79 t95 t111 => upper 79 77 95 111 (by decide) t79 (alt 12 (by simp) (by decide)) t95 t111
  have ZWj:= fun n15 n71 n75 n79 n80 n95 n111 => sideFive 14 6 10 15 30 46 12 (by decide +kernel) n79 n15 n71 n75 n80 n95 n111
  have ZXj:= fun t76 t79 t80 => upper 80 72 76 79 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t79
  have ZYj:= fun t79 t80 t96 => upper 80 72 79 96 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t96
  have ZZj:= fun t79 t80 t112 => upper 80 72 79 112 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t112
  have Zak:= fun t76 t78 t80 => upper 80 72 76 78 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t78
  have Zbk:= fun t78 t80 t96 => upper 80 72 78 96 (by decide) t80 (alt 7 (by simp) (by decide)) t78 t96
  have Zck:= fun t78 t80 t112 => upper 80 72 78 112 (by decide) t80 (alt 7 (by simp) (by decide)) t78 t112
  have Zdk:= fun t76 t80 t96 => upper 80 72 76 96 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t96
  have Zek:= fun t76 t80 t112 => upper 80 72 76 112 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t112
  have Zfk:= fun t80 t96 t112 => upper 80 72 96 112 (by decide) t80 (alt 7 (by simp) (by decide)) t96 t112
  have Zgk:= fun t82 t84 t86 t90 => upper 82 84 86 90 (by decide) t82 t84 t86 t90
  have Zhk:= fun t18 t82 t84 t86 => upper 82 18 84 86 (by decide) t82 t18 t84 t86
  have Zik:= fun t18 t82 t84 t90 => upper 82 18 84 90 (by decide) t82 t18 t84 t90
  have Zjk:= fun t18 t82 t86 t90 => upper 82 18 86 90 (by decide) t82 t18 t86 t90
  have Zkk:= fun n18 n66 n81 n82 n86 n90 n114 => sideFive 17 1 16 21 25 49 19 (by decide +kernel) n82 n18 n66 n81 n86 n90 n114
  have Zlk:= fun n18 n66 n81 n82 n84 n90 n114 => sideFive 17 1 16 19 25 49 21 (by decide +kernel) n82 n18 n66 n81 n84 n90 n114
  have Zmk:= fun t83 t84 t87 t91 => upper 83 84 87 91 (by decide) t83 t84 t87 t91
  have Znk:= fun t19 t83 t84 t91 => upper 83 19 84 91 (by decide) t83 t19 t84 t91
  have Zok:= fun t19 t83 t87 t91 => upper 83 19 87 91 (by decide) t83 t19 t87 t91
  have Zpk:= fun n19 n67 n81 n83 n84 n87 n115 => sideFive 18 2 16 19 22 50 26 (by decide +kernel) n83 n19 n67 n81 n84 n87 n115
  have Zqk:= fun t82 t83 t84 t116 => upper 84 82 83 116 (by decide) t84 t82 t83 t116
  have Zrk:= fun t20 t82 t83 t84 => upper 84 20 82 83 (by decide) t84 t20 t82 t83
  have Zsk:= fun n20 n68 n82 n84 n88 n92 n116 => sideFive 19 3 17 23 27 51 18 (by decide +kernel) n84 n20 n68 n82 n88 n92 n116
  have Ztk:= fun n20 n68 n83 n84 n88 n92 n116 => sideFive 19 3 18 23 27 51 17 (by decide +kernel) n84 n20 n68 n83 n88 n92 n116
  have Zuk:= fun n20 n82 n83 n84 n88 n92 n116 => sideFive 19 17 18 23 27 51 3 (by decide +kernel) n84 n20 n82 n83 n88 n92 n116
  have Zvk:= fun n20 n68 n82 n83 n84 n88 n92 => sideFive 19 3 17 18 23 27 51 (by decide +kernel) n84 n20 n68 n82 n83 n88 n92
  have Zwk:= fun n68 n82 n83 n84 n88 n92 n116 => sideSix 19 3 17 18 23 27 51 (by decide +kernel) n84 n68 n82 n83 n88 n92 n116
  have Zxk:= fun t85 t86 t87 t93 => upper 85 86 87 93 (by decide) t85 t86 t87 t93
  have Zyk:= fun t21 t85 t86 t93 => upper 85 21 86 93 (by decide) t85 t21 t86 t93
  have Zzk:= fun n21 n69 n81 n85 n87 n93 n117 => sideFive 20 4 16 22 28 52 21 (by decide +kernel) n85 n21 n69 n81 n87 n93 n117
  have ZAk:= fun n69 n81 n85 n86 n87 n93 n117 => sideSix 20 4 16 21 22 28 52 (by decide +kernel) n85 n69 n81 n86 n87 n93 n117
  have ZBk:= fun t82 t85 t86 t94 => upper 86 82 85 94 (by decide) t86 t82 t85 t94
  have ZCk:= fun n22 n70 n82 n86 n88 n94 n118 => sideFive 21 5 17 23 29 53 20 (by decide +kernel) n86 n22 n70 n82 n88 n94 n118
  have ZDk:= fun n22 n70 n85 n86 n88 n94 n118 => sideFive 21 5 20 23 29 53 17 (by decide +kernel) n86 n22 n70 n85 n88 n94 n118
  have ZEk:= fun n22 n70 n82 n85 n86 n88 n118 => sideFive 21 5 17 20 23 53 29 (by decide +kernel) n86 n22 n70 n82 n85 n88 n118
  have ZFk:= fun n70 n82 n85 n86 n88 n94 n118 => sideSix 21 5 17 20 23 29 53 (by decide +kernel) n86 n70 n82 n85 n88 n94 n118
  have ZGk:= fun n23 n71 n83 n87 n88 n95 n119 => sideFive 22 6 18 23 30 54 20 (by decide +kernel) n87 n23 n71 n83 n88 n95 n119
  have ZHk:= fun n23 n71 n85 n87 n88 n95 n119 => sideFive 22 6 20 23 30 54 18 (by decide +kernel) n87 n23 n71 n85 n88 n95 n119
  have ZIk:= fun n23 n71 n83 n85 n87 n88 n95 => sideFive 22 6 18 20 23 30 54 (by decide +kernel) n87 n23 n71 n83 n85 n88 n95
  have ZJk:= fun t84 t87 t88 => upper 88 72 84 87 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t87
  have ZKk:= fun t87 t88 t96 => upper 88 72 87 96 (by decide) t88 (alt 7 (by simp) (by decide)) t87 t96
  have ZLk:= fun t87 t88 t120 => upper 88 72 87 120 (by decide) t88 (alt 7 (by simp) (by decide)) t87 t120
  have ZMk:= fun t84 t86 t88 => upper 88 72 84 86 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t86
  have ZNk:= fun t86 t88 t96 => upper 88 72 86 96 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t96
  have ZOk:= fun t86 t88 t120 => upper 88 72 86 120 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t120
  have ZPk:= fun t84 t88 t96 => upper 88 72 84 96 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t96
  have ZQk:= fun t84 t88 t120 => upper 88 72 84 120 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t120
  have ZRk:= fun t88 t96 t120 => upper 88 72 96 120 (by decide) t88 (alt 7 (by simp) (by decide)) t96 t120
  have ZSk:= fun t89 t90 t91 t93 => upper 89 90 91 93 (by decide) t89 t90 t91 t93
  have ZTk:= fun t25 t89 t90 t91 => upper 89 25 90 91 (by decide) t89 t25 t90 t91
  have ZUk:= fun t25 t89 t91 t93 => upper 89 25 91 93 (by decide) t89 t25 t91 t93
  have ZVk:= fun n25 n73 n81 n89 n90 n93 n121 => sideFive 24 8 16 25 28 56 26 (by decide +kernel) n89 n25 n73 n81 n90 n93 n121
  have ZWk:= square 89 90 91 92 (by unfold near; decide)
  have ZXk:= square 89 90 93 94 (by unfold near; decide)
  have ZYk:= fun t74 t89 t90 t94 => upper 90 74 89 94 (by decide) t90 t74 t89 t94
  have ZZk:= fun t89 t90 t94 t122 => upper 90 89 94 122 (by decide) t90 t89 t94 t122
  have Zal:= fun t74 t82 t89 t90 => upper 90 74 82 89 (by decide) t90 t74 t82 t89
  have Zbl:= fun t82 t89 t90 t122 => upper 90 82 89 122 (by decide) t90 t82 t89 t122
  have Zcl:= fun t26 t74 t90 t92 => upper 90 26 74 92 (by decide) t90 t26 t74 t92
  have Zdl:= fun t26 t90 t92 t122 => upper 90 26 92 122 (by decide) t90 t26 t92 t122
  have Zel:= fun t74 t82 t90 t94 => upper 90 74 82 94 (by decide) t90 t74 t82 t94
  have Zfl:= fun t82 t90 t94 t122 => upper 90 82 94 122 (by decide) t90 t82 t94 t122
  have Zgl:= fun t26 t90 t94 t122 => upper 90 26 94 122 (by decide) t90 t26 t94 t122
  have Zhl:= fun n26 n74 n82 n90 n92 n94 n122 => sideFive 25 9 17 27 29 57 24 (by decide +kernel) n90 n26 n74 n82 n92 n94 n122
  have Zil:= fun n26 n74 n82 n89 n90 n92 n122 => sideFive 25 9 17 24 27 57 29 (by decide +kernel) n90 n26 n74 n82 n89 n92 n122
  have Zjl:= fun n26 n74 n89 n90 n92 n94 n122 => sideFive 25 9 24 27 29 57 17 (by decide +kernel) n90 n26 n74 n89 n92 n94 n122
  have Zkl:= fun n26 n82 n89 n90 n92 n94 n122 => sideFive 25 17 24 27 29 57 9 (by decide +kernel) n90 n26 n82 n89 n92 n94 n122
  have Zll:= fun n26 n74 n82 n89 n90 n92 n94 => sideFive 25 9 17 24 27 29 57 (by decide +kernel) n90 n26 n74 n82 n89 n92 n94
  have Zml:= square 90 92 94 96 (by unfold near; decide)
  have Znl:= fun t83 t91 t92 t123 => upper 91 83 92 123 (by decide) t91 t83 t92 t123
  have Zol:= fun t83 t89 t91 t95 => upper 91 83 89 95 (by decide) t91 t83 t89 t95
  have Zpl:= fun t75 t89 t91 t95 => upper 91 75 89 95 (by decide) t91 t75 t89 t95
  have Zql:= fun t75 t83 t89 t91 => upper 91 75 83 89 (by decide) t91 t75 t83 t89
  have Zrl:= fun t83 t89 t91 t123 => upper 91 83 89 123 (by decide) t91 t83 t89 t123
  have Zsl:= fun t75 t83 t91 t95 => upper 91 75 83 95 (by decide) t91 t75 t83 t95
  have Ztl:= fun t83 t91 t95 t123 => upper 91 83 95 123 (by decide) t91 t83 t95 t123
  have Zul:= fun t75 t91 t95 t123 => upper 91 75 95 123 (by decide) t91 t75 t95 t123
  have Zvl:= fun t75 t83 t91 t123 => upper 91 75 83 123 (by decide) t91 t75 t83 t123
  have Zwl:= fun n27 n75 n83 n89 n91 n95 n123 => sideFive 26 10 18 24 30 58 27 (by decide +kernel) n91 n27 n75 n83 n89 n95 n123
  have Zxl:= fun n27 n75 n83 n91 n92 n95 n123 => sideFive 26 10 18 27 30 58 24 (by decide +kernel) n91 n27 n75 n83 n92 n95 n123
  have Zyl:= fun n27 n75 n83 n89 n91 n92 n123 => sideFive 26 10 18 24 27 58 30 (by decide +kernel) n91 n27 n75 n83 n89 n92 n123
  have Zzl:= fun n27 n75 n89 n91 n92 n95 n123 => sideFive 26 10 24 27 30 58 18 (by decide +kernel) n91 n27 n75 n89 n92 n95 n123
  have ZAl:= fun n27 n83 n89 n91 n92 n95 n123 => sideFive 26 18 24 27 30 58 10 (by decide +kernel) n91 n27 n83 n89 n92 n95 n123
  have ZBl:= fun n27 n75 n83 n89 n91 n92 n95 => sideFive 26 10 18 24 27 30 58 (by decide +kernel) n91 n27 n75 n83 n89 n92 n95
  have ZCl:= square 91 92 95 96 (by unfold near; decide)
  have ZDl:= fun t90 t91 t92 t96 => upper 92 90 91 96 (by decide) t92 t90 t91 t96
  have ZEl:= fun t84 t90 t91 t92 => upper 92 84 90 91 (by decide) t92 t84 t90 t91
  have ZFl:= fun t76 t90 t91 t92 => upper 92 76 90 91 (by decide) t92 t76 t90 t91
  have ZGl:= fun t90 t91 t92 t124 => upper 92 90 91 124 (by decide) t92 t90 t91 t124
  have ZHl:= fun t84 t91 t92 t96 => upper 92 84 91 96 (by decide) t92 t84 t91 t96
  have ZIl:= fun t76 t91 t92 t96 => upper 92 76 91 96 (by decide) t92 t76 t91 t96
  have ZJl:= fun t91 t92 t96 t124 => upper 92 91 96 124 (by decide) t92 t91 t96 t124
  have ZKl:= fun t28 t91 t92 t96 => upper 92 28 91 96 (by decide) t92 t28 t91 t96
  have ZLl:= fun t76 t84 t91 t92 => upper 92 76 84 91 (by decide) t92 t76 t84 t91
  have ZMl:= fun t84 t91 t92 t124 => upper 92 84 91 124 (by decide) t92 t84 t91 t124
  have ZNl:= fun t28 t84 t91 t92 => upper 92 28 84 91 (by decide) t92 t28 t84 t91
  have ZOl:= fun t76 t91 t92 t124 => upper 92 76 91 124 (by decide) t92 t76 t91 t124
  have ZPl:= fun t28 t76 t91 t92 => upper 92 28 76 91 (by decide) t92 t28 t76 t91
  have ZQl:= fun t28 t91 t92 t124 => upper 92 28 91 124 (by decide) t92 t28 t91 t124
  have ZRl:= fun t84 t90 t92 t96 => upper 92 84 90 96 (by decide) t92 t84 t90 t96
  have ZSl:= fun t76 t90 t92 t96 => upper 92 76 90 96 (by decide) t92 t76 t90 t96
  have ZTl:= fun t90 t92 t96 t124 => upper 92 90 96 124 (by decide) t92 t90 t96 t124
  have ZUl:= fun t76 t84 t90 t92 => upper 92 76 84 90 (by decide) t92 t76 t84 t90
  have ZVl:= fun t84 t90 t92 t124 => upper 92 84 90 124 (by decide) t92 t84 t90 t124
  have ZWl:= fun t76 t84 t92 t96 => upper 92 76 84 96 (by decide) t92 t76 t84 t96
  have ZXl:= fun t76 t92 t96 t124 => upper 92 76 96 124 (by decide) t92 t76 t96 t124
  have ZYl:= fun t93 t94 t95 => upper 93 77 94 95 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t95
  have ZZl:= fun t89 t93 t94 => upper 93 77 89 94 (by decide) t93 (alt 12 (by simp) (by decide)) t89 t94
  have Zam:= fun t85 t93 t94 => upper 93 77 85 94 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t94
  have Zbm:= fun t93 t94 t125 => upper 93 77 94 125 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t125
  have Zcm:= fun t93 t95 t125 => upper 93 77 95 125 (by decide) t93 (alt 12 (by simp) (by decide)) t95 t125
  have Zdm:= fun t85 t89 t93 => upper 93 77 85 89 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t89
  have Zem:= fun t85 t93 t125 => upper 93 77 85 125 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t125
  have Zfm:= fun n29 n85 n89 n93 n94 n95 n125 => sideFive 28 20 24 29 30 60 12 (by decide +kernel) n93 n29 n85 n89 n94 n95 n125
  have Zgm:= fun t90 t93 t94 t96 => upper 94 90 93 96 (by decide) t94 t90 t93 t96
  have Zhm:= fun t86 t93 t94 t96 => upper 94 86 93 96 (by decide) t94 t86 t93 t96
  have Zim:= fun t93 t94 t96 t126 => upper 94 93 96 126 (by decide) t94 t93 t96 t126
  have Zjm:= fun t86 t90 t93 t94 => upper 94 86 90 93 (by decide) t94 t86 t90 t93
  have Zkm:= fun t90 t93 t94 t126 => upper 94 90 93 126 (by decide) t94 t90 t93 t126
  have Zlm:= fun t86 t93 t94 t126 => upper 94 86 93 126 (by decide) t94 t86 t93 t126
  have Zmm:= fun t86 t90 t94 t96 => upper 94 86 90 96 (by decide) t94 t86 t90 t96
  have Znm:= fun t78 t90 t94 t96 => upper 94 78 90 96 (by decide) t94 t78 t90 t96
  have Zom:= fun t90 t94 t96 t126 => upper 94 90 96 126 (by decide) t94 t90 t96 t126
  have Zpm:= fun t30 t90 t94 t96 => upper 94 30 90 96 (by decide) t94 t30 t90 t96
  have Zqm:= fun t78 t86 t94 t96 => upper 94 78 86 96 (by decide) t94 t78 t86 t96
  have Zrm:= fun t86 t94 t96 t126 => upper 94 86 96 126 (by decide) t94 t86 t96 t126
  have Zsm:= fun t30 t86 t94 t96 => upper 94 30 86 96 (by decide) t94 t30 t86 t96
  have Ztm:= fun t78 t94 t96 t126 => upper 94 78 96 126 (by decide) t94 t78 t96 t126
  have Zum:= fun t30 t94 t96 t126 => upper 94 30 96 126 (by decide) t94 t30 t96 t126
  have Zvm:= fun t78 t86 t90 t94 => upper 94 78 86 90 (by decide) t94 t78 t86 t90
  have Zwm:= fun t86 t90 t94 t126 => upper 94 86 90 126 (by decide) t94 t86 t90 t126
  have Zxm:= fun t30 t90 t94 t126 => upper 94 30 90 126 (by decide) t94 t30 t90 t126
  have Zym:= fun t78 t86 t94 t126 => upper 94 78 86 126 (by decide) t94 t78 t86 t126
  have Zzm:= fun n30 n78 n86 n90 n93 n94 n126 => sideFive 29 13 21 25 28 61 31 (by decide +kernel) n94 n30 n78 n86 n90 n93 n126
  have ZAm:= fun n30 n78 n86 n93 n94 n96 n126 => sideFive 29 13 21 28 31 61 25 (by decide +kernel) n94 n30 n78 n86 n93 n96 n126
  have ZBm:= fun n30 n78 n90 n93 n94 n96 n126 => sideFive 29 13 25 28 31 61 21 (by decide +kernel) n94 n30 n78 n90 n93 n96 n126
  have ZCm:= fun t91 t93 t95 t96 => upper 95 91 93 96 (by decide) t95 t91 t93 t96
  have ZDm:= fun t87 t93 t95 t96 => upper 95 87 93 96 (by decide) t95 t87 t93 t96
  have ZEm:= fun t93 t95 t96 t127 => upper 95 93 96 127 (by decide) t95 t93 t96 t127
  have ZFm:= fun t87 t91 t95 t96 => upper 95 87 91 96 (by decide) t95 t87 t91 t96
  have ZGm:= fun t79 t91 t95 t96 => upper 95 79 91 96 (by decide) t95 t79 t91 t96
  have ZHm:= fun t91 t95 t96 t127 => upper 95 91 96 127 (by decide) t95 t91 t96 t127
  have ZIm:= fun t31 t91 t95 t96 => upper 95 31 91 96 (by decide) t95 t31 t91 t96
  have ZJm:= fun t79 t87 t95 t96 => upper 95 79 87 96 (by decide) t95 t79 t87 t96
  have ZKm:= fun t87 t95 t96 t127 => upper 95 87 96 127 (by decide) t95 t87 t96 t127
  have ZLm:= fun t79 t95 t96 t127 => upper 95 79 96 127 (by decide) t95 t79 t96 t127
  have ZMm:= fun t87 t91 t93 t95 => upper 95 87 91 93 (by decide) t95 t87 t91 t93
  have ZNm:= fun t91 t93 t95 t127 => upper 95 91 93 127 (by decide) t95 t91 t93 t127
  have ZOm:= fun t87 t91 t95 t127 => upper 95 87 91 127 (by decide) t95 t87 t91 t127
  have ZPm:= fun t31 t87 t91 t95 => upper 95 31 87 91 (by decide) t95 t31 t87 t91
  have ZQm:= fun t79 t91 t95 t127 => upper 95 79 91 127 (by decide) t95 t79 t91 t127
  have ZRm:= fun t31 t91 t95 t127 => upper 95 31 91 127 (by decide) t95 t31 t91 t127
  have ZSm:= square 95 96 127 128 (by unfold near; decide)
  have ZTm:= fun t80 t94 t95 t96 => upper 96 80 94 95 (by decide) t96 t80 t94 t95
  have ZUm:= fun t94 t95 t96 t128 => upper 96 94 95 128 (by decide) t96 t94 t95 t128
  have ZVm:= fun t32 t94 t95 t96 => upper 96 32 94 95 (by decide) t96 t32 t94 t95
  have ZWm:= fun t80 t95 t96 t128 => upper 96 80 95 128 (by decide) t96 t80 t95 t128
  have ZXm:= fun t32 t92 t94 t96 => upper 96 32 92 94 (by decide) t96 t32 t92 t94
  have ZYm:= fun t80 t94 t96 t128 => upper 96 80 94 128 (by decide) t96 t80 t94 t128
  have ZZm:= fun t32 t92 t96 t128 => upper 96 32 92 128 (by decide) t96 t32 t92 t128
  have Zan:= fun n32 n80 n88 n92 n94 n96 n128 => sideFive 31 15 23 27 29 63 30 (by decide +kernel) n96 n32 n80 n88 n92 n94 n128
  have Zbn:= fun n32 n80 n88 n92 n95 n96 n128 => sideFive 31 15 23 27 30 63 29 (by decide +kernel) n96 n32 n80 n88 n92 n95 n128
  have Zcn:= fun n32 n80 n88 n94 n95 n96 n128 => sideFive 31 15 23 29 30 63 27 (by decide +kernel) n96 n32 n80 n88 n94 n95 n128
  have Zdn:= fun n32 n80 n92 n94 n95 n96 n128 => sideFive 31 15 27 29 30 63 23 (by decide +kernel) n96 n32 n80 n92 n94 n95 n128
  have Zen:= fun n32 n88 n92 n94 n95 n96 n128 => sideFive 31 23 27 29 30 63 15 (by decide +kernel) n96 n32 n88 n92 n94 n95 n128
  have Zfn:= fun n32 n80 n88 n92 n94 n95 n96 => sideFive 31 15 23 27 29 30 63 (by decide +kernel) n96 n32 n80 n88 n92 n94 n95
  have Zgn:= fun n80 n88 n92 n94 n95 n96 n128 => sideSix 31 15 23 27 29 30 63 (by decide +kernel) n96 n80 n88 n92 n94 n95 n128
  have Zhn:= fun t97 t98 => upper 97 65 98 113 (by decide) t97 (alt 0 (by simp) (by decide)) t98 (alt 48 (by simp) (by decide))
  have Zin:= fun t97 t99 => upper 97 65 99 113 (by decide) t97 (alt 0 (by simp) (by decide)) t99 (alt 48 (by simp) (by decide))
  have Zjn:= fun t97 t101 => upper 97 65 101 113 (by decide) t97 (alt 0 (by simp) (by decide)) t101 (alt 48 (by simp) (by decide))
  have Zkn:= fun t97 t105 => upper 97 65 105 113 (by decide) t97 (alt 0 (by simp) (by decide)) t105 (alt 48 (by simp) (by decide))
  have Zln:= fun t33 t97 => upper 97 33 65 113 (by decide) t97 t33 (alt 0 (by simp) (by decide)) (alt 48 (by simp) (by decide))
  have Zmn:= fun t70 t102 t110 t118 => upper 102 70 110 118 (by decide) t102 t70 t110 t118
  have Znn:= fun n39 n71 n99 n101 n103 n111 n119 => sideFive 38 6 34 36 46 54 39 (by decide +kernel) n103 n39 n71 n99 n101 n111 n119
  have Zon:= fun n39 n71 n99 n103 n104 n111 n119 => sideFive 38 6 34 39 46 54 36 (by decide +kernel) n103 n39 n71 n99 n104 n111 n119
  have Zpn:= fun n39 n71 n101 n103 n104 n111 n119 => sideFive 38 6 36 39 46 54 34 (by decide +kernel) n103 n39 n71 n101 n104 n111 n119
  have Zqn:= fun n39 n71 n99 n101 n103 n104 n119 => sideFive 38 6 34 36 39 54 46 (by decide +kernel) n103 n39 n71 n99 n101 n104 n119
  have Zrn:= fun n39 n71 n99 n101 n103 n104 n111 => sideFive 38 6 34 36 39 46 54 (by decide +kernel) n103 n39 n71 n99 n101 n104 n111
  have Zsn:= fun n39 n99 n101 n103 n104 n111 n119 => sideFive 38 34 36 39 46 54 6 (by decide +kernel) n103 n39 n99 n101 n104 n111 n119
  have Ztn:= square 103 104 119 120 (by unfold near; decide)
  have Zun:= square 103 111 119 127 (by unfold near; decide)
  have Zvn:= fun t102 t103 t104 => upper 104 72 102 103 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t103
  have Zwn:= fun t103 t104 t112 => upper 104 72 103 112 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t112
  have Zxn:= fun t103 t104 t120 => upper 104 72 103 120 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t120
  have Zyn:= fun t102 t104 t120 => upper 104 72 102 120 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t120
  have Zzn:= fun t104 t112 t120 => upper 104 72 112 120 (by decide) t104 (alt 7 (by simp) (by decide)) t112 t120
  have ZAn:= fun t106 t108 t110 t122 => upper 106 108 110 122 (by decide) t106 t108 t110 t122
  have ZBn:= fun t74 t106 t108 t110 => upper 106 74 108 110 (by decide) t106 t74 t108 t110
  have ZCn:= fun t74 t106 t108 t122 => upper 106 74 108 122 (by decide) t106 t74 t108 t122
  have ZDn:= fun t74 t106 t110 t122 => upper 106 74 110 122 (by decide) t106 t74 t110 t122
  have ZEn:= fun n42 n74 n98 n105 n106 n110 n122 => sideFive 41 9 33 40 45 57 43 (by decide +kernel) n106 n42 n74 n98 n105 n110 n122
  have ZFn:= fun n42 n74 n98 n105 n106 n108 n122 => sideFive 41 9 33 40 43 57 45 (by decide +kernel) n106 n42 n74 n98 n105 n108 n122
  have ZGn:= fun n42 n74 n98 n105 n106 n108 n110 => sideFive 41 9 33 40 43 45 57 (by decide +kernel) n106 n42 n74 n98 n105 n108 n110
  have ZHn:= fun n42 n98 n105 n106 n108 n110 n122 => sideFive 41 33 40 43 45 57 9 (by decide +kernel) n106 n42 n98 n105 n108 n110 n122
  have ZIn:= square 106 108 110 112 (by unfold near; decide)
  have ZJn:= square 106 108 122 124 (by unfold near; decide)
  have ZKn:= square 106 110 122 126 (by unfold near; decide)
  have ZLn:= fun t107 t108 t111 t123 => upper 107 108 111 123 (by decide) t107 t108 t111 t123
  have ZMn:= fun t75 t107 t108 t111 => upper 107 75 108 111 (by decide) t107 t75 t108 t111
  have ZNn:= fun t43 t107 t108 t111 => upper 107 43 108 111 (by decide) t107 t43 t108 t111
  have ZOn:= fun t43 t107 t108 t123 => upper 107 43 108 123 (by decide) t107 t43 t108 t123
  have ZPn:= fun t43 t75 t107 t108 => upper 107 43 75 108 (by decide) t107 t43 t75 t108
  have ZQn:= fun n43 n75 n99 n105 n107 n111 n123 => sideFive 42 10 34 40 46 58 43 (by decide +kernel) n107 n43 n75 n99 n105 n111 n123
  have ZRn:= fun n43 n75 n99 n105 n107 n108 n123 => sideFive 42 10 34 40 43 58 46 (by decide +kernel) n107 n43 n75 n99 n105 n108 n123
  have ZSn:= fun n43 n75 n99 n105 n107 n108 n111 => sideFive 42 10 34 40 43 46 58 (by decide +kernel) n107 n43 n75 n99 n105 n108 n111
  have ZTn:= fun n43 n99 n105 n107 n108 n111 n123 => sideFive 42 34 40 43 46 58 10 (by decide +kernel) n107 n43 n99 n105 n108 n111 n123
  have ZUn:= square 107 111 123 127 (by unfold near; decide)
  have ZVn:= fun t106 t107 t108 t112 => upper 108 106 107 112 (by decide) t108 t106 t107 t112
  have ZWn:= fun t106 t107 t108 t124 => upper 108 106 107 124 (by decide) t108 t106 t107 t124
  have ZXn:= fun t76 t106 t107 t108 => upper 108 76 106 107 (by decide) t108 t76 t106 t107
  have ZYn:= fun t106 t108 t112 t124 => upper 108 106 112 124 (by decide) t108 t106 t112 t124
  have ZZn:= fun t76 t106 t108 t112 => upper 108 76 106 112 (by decide) t108 t76 t106 t112
  have Zao:= fun t76 t106 t108 t124 => upper 108 76 106 124 (by decide) t108 t76 t106 t124
  have Zbo:= fun t76 t108 t112 t124 => upper 108 76 112 124 (by decide) t108 t76 t112 t124
  have Zco:= fun n44 n76 n100 n107 n108 n112 n124 => sideFive 43 11 35 42 47 59 41 (by decide +kernel) n108 n44 n76 n100 n107 n112 n124
  have Zdo:= fun t109 t110 t111 => upper 109 77 110 111 (by decide) t109 (alt 12 (by simp) (by decide)) t110 t111
  have Zeo:= fun t109 t110 t125 => upper 109 77 110 125 (by decide) t109 (alt 12 (by simp) (by decide)) t110 t125
  have Zfo:= fun t109 t111 t125 => upper 109 77 111 125 (by decide) t109 (alt 12 (by simp) (by decide)) t111 t125
  have Zgo:= fun n45 n101 n105 n109 n110 n111 n125 => sideFive 44 36 40 45 46 60 12 (by decide +kernel) n109 n45 n101 n105 n110 n111 n125
  have Zho:= fun t106 t109 t110 t112 => upper 110 106 109 112 (by decide) t110 t106 t109 t112
  have Zio:= fun t102 t106 t109 t110 => upper 110 102 106 109 (by decide) t110 t102 t106 t109
  have Zjo:= fun t106 t109 t110 t126 => upper 110 106 109 126 (by decide) t110 t106 t109 t126
  have Zko:= fun t102 t106 t110 t112 => upper 110 102 106 112 (by decide) t110 t102 t106 t112
  have Zlo:= fun t106 t110 t112 t126 => upper 110 106 112 126 (by decide) t110 t106 t112 t126
  have Zmo:= fun t78 t106 t110 t112 => upper 110 78 106 112 (by decide) t110 t78 t106 t112
  have Zno:= fun t46 t106 t110 t112 => upper 110 46 106 112 (by decide) t110 t46 t106 t112
  have Zoo:= fun t102 t106 t110 t126 => upper 110 102 106 126 (by decide) t110 t102 t106 t126
  have Zpo:= fun t78 t102 t106 t110 => upper 110 78 102 106 (by decide) t110 t78 t102 t106
  have Zqo:= fun t78 t106 t110 t126 => upper 110 78 106 126 (by decide) t110 t78 t106 t126
  have Zro:= fun n46 n78 n102 n109 n110 n112 n126 => sideFive 45 13 37 44 47 61 41 (by decide +kernel) n110 n46 n78 n102 n109 n112 n126
  have Zso:= fun t107 t109 t111 t112 => upper 111 107 109 112 (by decide) t111 t107 t109 t112
  have Zto:= fun t103 t109 t111 t112 => upper 111 103 109 112 (by decide) t111 t103 t109 t112
  have Zuo:= fun t109 t111 t112 t127 => upper 111 109 112 127 (by decide) t111 t109 t112 t127
  have Zvo:= fun t103 t107 t111 t112 => upper 111 103 107 112 (by decide) t111 t103 t107 t112
  have Zwo:= fun t107 t111 t112 t127 => upper 111 107 112 127 (by decide) t111 t107 t112 t127
  have Zxo:= fun t79 t107 t111 t112 => upper 111 79 107 112 (by decide) t111 t79 t107 t112
  have Zyo:= fun t103 t111 t112 t127 => upper 111 103 112 127 (by decide) t111 t103 t112 t127
  have Zzo:= fun t79 t103 t111 t112 => upper 111 79 103 112 (by decide) t111 t79 t103 t112
  have ZAo:= fun t47 t103 t111 t112 => upper 111 47 103 112 (by decide) t111 t47 t103 t112
  have ZBo:= fun t79 t111 t112 t127 => upper 111 79 112 127 (by decide) t111 t79 t112 t127
  have ZCo:= fun t47 t111 t112 t127 => upper 111 47 112 127 (by decide) t111 t47 t112 t127
  have ZDo:= fun t103 t107 t109 t111 => upper 111 103 107 109 (by decide) t111 t103 t107 t109
  have ZEo:= fun t107 t109 t111 t127 => upper 111 107 109 127 (by decide) t111 t107 t109 t127
  have ZFo:= fun t47 t107 t109 t111 => upper 111 47 107 109 (by decide) t111 t47 t107 t109
  have ZGo:= fun t103 t109 t111 t127 => upper 111 103 109 127 (by decide) t111 t103 t109 t127
  have ZHo:= fun t103 t107 t111 t127 => upper 111 103 107 127 (by decide) t111 t103 t107 t127
  have ZIo:= fun t79 t107 t111 t127 => upper 111 79 107 127 (by decide) t111 t79 t107 t127
  have ZJo:= fun t47 t107 t111 t127 => upper 111 47 107 127 (by decide) t111 t47 t107 t127
  have ZKo:= fun t79 t103 t111 t127 => upper 111 79 103 127 (by decide) t111 t79 t103 t127
  have ZLo:= fun t47 t103 t111 t127 => upper 111 47 103 127 (by decide) t111 t47 t103 t127
  have ZMo:= fun n47 n79 n103 n107 n109 n111 n127 => sideFive 46 14 38 42 44 62 47 (by decide +kernel) n111 n47 n79 n103 n107 n109 n127
  have ZNo:= fun n47 n79 n103 n107 n111 n112 n127 => sideFive 46 14 38 42 47 62 44 (by decide +kernel) n111 n47 n79 n103 n107 n112 n127
  have ZOo:= fun n47 n79 n107 n109 n111 n112 n127 => sideFive 46 14 42 44 47 62 38 (by decide +kernel) n111 n47 n79 n107 n109 n112 n127
  have ZPo:= fun n47 n79 n103 n107 n109 n111 n112 => sideFive 46 14 38 42 44 47 62 (by decide +kernel) n111 n47 n79 n103 n107 n109 n112
  have ZQo:= fun t110 t111 t112 t128 => upper 112 110 111 128 (by decide) t112 t110 t111 t128
  have ZRo:= fun t80 t110 t111 t112 => upper 112 80 110 111 (by decide) t112 t80 t110 t111
  have ZSo:= fun t48 t110 t111 t112 => upper 112 48 110 111 (by decide) t112 t48 t110 t111
  have ZTo:= fun t48 t108 t111 t112 => upper 112 48 108 111 (by decide) t112 t48 t108 t111
  have ZUo:= fun t80 t110 t112 t128 => upper 112 80 110 128 (by decide) t112 t80 t110 t128
  have ZVo:= fun t48 t110 t112 t128 => upper 112 48 110 128 (by decide) t112 t48 t110 t128
  have ZWo:= fun t48 t80 t110 t112 => upper 112 48 80 110 (by decide) t112 t48 t80 t110
  have ZXo:= fun n48 n80 n104 n108 n110 n112 n128 => sideFive 47 15 39 43 45 63 46 (by decide +kernel) n112 n48 n80 n104 n108 n110 n128
  have ZYo:= fun n48 n80 n104 n108 n111 n112 n128 => sideFive 47 15 39 43 46 63 45 (by decide +kernel) n112 n48 n80 n104 n108 n111 n128
  have ZZo:= fun n48 n80 n104 n110 n111 n112 n128 => sideFive 47 15 39 45 46 63 43 (by decide +kernel) n112 n48 n80 n104 n110 n111 n128
  have Zap:= fun n48 n80 n108 n110 n111 n112 n128 => sideFive 47 15 43 45 46 63 39 (by decide +kernel) n112 n48 n80 n108 n110 n111 n128
  have Zbp:= fun n48 n80 n104 n108 n110 n111 n112 => sideFive 47 15 39 43 45 46 63 (by decide +kernel) n112 n48 n80 n104 n108 n110 n111
  have Zcp:= fun n48 n104 n108 n110 n111 n112 n128 => sideFive 47 39 43 45 46 63 15 (by decide +kernel) n112 n48 n104 n108 n110 n111 n128
  have Zdp:= fun n80 n104 n108 n110 n111 n112 n128 => sideSix 47 15 39 43 45 46 63 (by decide +kernel) n112 n80 n104 n108 n110 n111 n128
  have Zep:= fun t97 t114 => upper 113 49 97 114 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t114
  have Zfp:= fun t97 t115 => upper 113 49 97 115 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t115
  have Zgp:= fun t97 t117 => upper 113 49 97 117 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t117
  have Zhp:= fun t97 t121 => upper 113 49 97 121 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t121
  have Zip:= fun t84 t116 t120 t124 => upper 116 84 120 124 (by decide) t116 t84 t120 t124
  have Zjp:= fun n52 n84 n100 n114 n115 n116 n124 => sideFive 51 19 35 49 50 59 55 (by decide +kernel) n116 n52 n84 n100 n114 n115 n124
  have Zkp:= fun n52 n84 n100 n114 n115 n116 n120 => sideFive 51 19 35 49 50 55 59 (by decide +kernel) n116 n52 n84 n100 n114 n115 n120
  have Zlp:= fun n52 n100 n114 n115 n116 n120 n124 => sideFive 51 35 49 50 55 59 19 (by decide +kernel) n116 n52 n100 n114 n115 n120 n124
  have Zmp:= square 116 120 124 128 (by unfold near; decide)
  have Znp:= fun t86 t118 t120 t126 => upper 118 86 120 126 (by decide) t118 t86 t120 t126
  have Zop:= fun t54 t118 t120 t126 => upper 118 54 120 126 (by decide) t118 t54 t120 t126
  have Zpp:= fun t86 t102 t118 t120 => upper 118 86 102 120 (by decide) t118 t86 t102 t120
  have Zqp:= fun t54 t86 t118 t126 => upper 118 54 86 126 (by decide) t118 t54 t86 t126
  have Zrp:= fun n54 n86 n102 n114 n117 n118 n126 => sideFive 53 21 37 49 52 61 55 (by decide +kernel) n118 n54 n86 n102 n114 n117 n126
  have Zsp:= fun n54 n102 n114 n117 n118 n120 n126 => sideFive 53 37 49 52 55 61 21 (by decide +kernel) n118 n54 n102 n114 n117 n120 n126
  have Ztp:= square 118 120 126 128 (by unfold near; decide)
  have Zup:= fun t103 t119 t120 t127 => upper 119 103 120 127 (by decide) t119 t103 t120 t127
  have Zvp:= fun t87 t119 t120 t127 => upper 119 87 120 127 (by decide) t119 t87 t120 t127
  have Zwp:= fun t55 t119 t120 t127 => upper 119 55 120 127 (by decide) t119 t55 t120 t127
  have Zxp:= fun t87 t103 t119 t120 => upper 119 87 103 120 (by decide) t119 t87 t103 t120
  have Zyp:= fun t55 t103 t119 t120 => upper 119 55 103 120 (by decide) t119 t55 t103 t120
  have Zzp:= fun t55 t87 t119 t120 => upper 119 55 87 120 (by decide) t119 t55 t87 t120
  have ZAp:= fun t87 t103 t119 t127 => upper 119 87 103 127 (by decide) t119 t87 t103 t127
  have ZBp:= fun t55 t103 t119 t127 => upper 119 55 103 127 (by decide) t119 t55 t103 t127
  have ZCp:= fun t55 t87 t103 t119 => upper 119 55 87 103 (by decide) t119 t55 t87 t103
  have ZDp:= fun n55 n87 n103 n115 n117 n119 n127 => sideFive 54 22 38 50 52 62 55 (by decide +kernel) n119 n55 n87 n103 n115 n117 n127
  have ZEp:= fun n55 n87 n115 n117 n119 n120 n127 => sideFive 54 22 50 52 55 62 38 (by decide +kernel) n119 n55 n87 n115 n117 n120 n127
  have ZFp:= square 119 120 127 128 (by unfold near; decide)
  have ZGp:= fun t116 t118 t119 t120 => upper 120 116 118 119 (by decide) t120 t116 t118 t119
  have ZHp:= fun t118 t119 t120 t128 => upper 120 118 119 128 (by decide) t120 t118 t119 t128
  have ZIp:= fun t116 t119 t120 t128 => upper 120 116 119 128 (by decide) t120 t116 t119 t128
  have ZJp:= fun t56 t116 t119 t120 => upper 120 56 116 119 (by decide) t120 t56 t116 t119
  have ZKp:= fun t56 t119 t120 t128 => upper 120 56 119 128 (by decide) t120 t56 t119 t128
  have ZLp:= fun t116 t118 t120 t128 => upper 120 116 118 128 (by decide) t120 t116 t118 t128
  have ZMp:= fun t56 t116 t118 t120 => upper 120 56 116 118 (by decide) t120 t56 t116 t118
  have ZNp:= fun t104 t116 t120 t128 => upper 120 104 116 128 (by decide) t120 t104 t116 t128
  have ZOp:= fun t56 t116 t120 t128 => upper 120 56 116 128 (by decide) t120 t56 t116 t128
  have ZPp:= fun t56 t88 t116 t120 => upper 120 56 88 116 (by decide) t120 t56 t88 t116
  have ZQp:= fun n56 n88 n104 n116 n118 n120 n128 => sideFive 55 23 39 51 53 63 54 (by decide +kernel) n120 n56 n88 n104 n116 n118 n128
  have ZRp:= fun n56 n88 n104 n116 n119 n120 n128 => sideFive 55 23 39 51 54 63 53 (by decide +kernel) n120 n56 n88 n104 n116 n119 n128
  have ZSp:= fun n56 n88 n104 n118 n119 n120 n128 => sideFive 55 23 39 53 54 63 51 (by decide +kernel) n120 n56 n88 n104 n118 n119 n128
  have ZTp:= fun n56 n88 n104 n116 n118 n119 n120 => sideFive 55 23 39 51 53 54 63 (by decide +kernel) n120 n56 n88 n104 n116 n118 n119
  have ZUp:= fun n56 n88 n116 n118 n119 n120 n128 => sideFive 55 23 51 53 54 63 39 (by decide +kernel) n120 n56 n88 n116 n118 n119 n128
  have ZVp:= fun n88 n104 n116 n118 n119 n120 n128 => sideSix 55 23 39 51 53 54 63 (by decide +kernel) n120 n88 n104 n116 n118 n119 n128
  have ZWp:= fun t106 t122 t124 t126 => upper 122 106 124 126 (by decide) t122 t106 t124 t126
  have ZXp:= fun t90 t122 t124 t126 => upper 122 90 124 126 (by decide) t122 t90 t124 t126
  have ZYp:= fun t90 t106 t122 t124 => upper 122 90 106 124 (by decide) t122 t90 t106 t124
  have ZZp:= fun t58 t106 t122 t124 => upper 122 58 106 124 (by decide) t122 t58 t106 t124
  have Zaq:= fun t90 t106 t122 t126 => upper 122 90 106 126 (by decide) t122 t90 t106 t126
  have Zbq:= fun t58 t106 t122 t126 => upper 122 58 106 126 (by decide) t122 t58 t106 t126
  have Zcq:= fun t58 t90 t106 t122 => upper 122 58 90 106 (by decide) t122 t58 t90 t106
  have Zdq:= fun n58 n90 n114 n121 n122 n124 n126 => sideFive 57 25 49 56 59 61 41 (by decide +kernel) n122 n58 n90 n114 n121 n124 n126
  have Zeq:= fun t107 t123 t124 t127 => upper 123 107 124 127 (by decide) t123 t107 t124 t127
  have Zfq:= fun t91 t123 t124 t127 => upper 123 91 124 127 (by decide) t123 t91 t124 t127
  have Zgq:= fun t91 t107 t123 t124 => upper 123 91 107 124 (by decide) t123 t91 t107 t124
  have Zhq:= fun t59 t91 t123 t124 => upper 123 59 91 124 (by decide) t123 t59 t91 t124
  have Ziq:= fun t91 t107 t123 t127 => upper 123 91 107 127 (by decide) t123 t91 t107 t127
  have Zjq:= fun t59 t91 t123 t127 => upper 123 59 91 127 (by decide) t123 t59 t91 t127
  have Zkq:= fun t59 t91 t107 t123 => upper 123 59 91 107 (by decide) t123 t59 t91 t107
  have Zlq:= fun n59 n107 n115 n121 n123 n124 n127 => sideFive 58 42 50 56 59 62 26 (by decide +kernel) n123 n59 n107 n115 n121 n124 n127
  have Zmq:= fun t116 t122 t123 t124 => upper 124 116 122 123 (by decide) t124 t116 t122 t123
  have Znq:= fun t60 t122 t123 t124 => upper 124 60 122 123 (by decide) t124 t60 t122 t123
  have Zoq:= fun t108 t123 t124 t128 => upper 124 108 123 128 (by decide) t124 t108 t123 t128
  have Zpq:= fun t108 t116 t123 t124 => upper 124 108 116 123 (by decide) t124 t108 t116 t123
  have Zqq:= fun t60 t116 t123 t124 => upper 124 60 116 123 (by decide) t124 t60 t116 t123
  have Zrq:= fun t116 t122 t124 t128 => upper 124 116 122 128 (by decide) t124 t116 t122 t128
  have Zsq:= fun t92 t122 t124 t128 => upper 124 92 122 128 (by decide) t124 t92 t122 t128
  have Ztq:= fun t60 t122 t124 t128 => upper 124 60 122 128 (by decide) t124 t60 t122 t128
  have Zuq:= fun t92 t116 t122 t124 => upper 124 92 116 122 (by decide) t124 t92 t116 t122
  have Zvq:= fun t60 t116 t122 t124 => upper 124 60 116 122 (by decide) t124 t60 t116 t122
  have Zwq:= fun t108 t116 t124 t128 => upper 124 108 116 128 (by decide) t124 t108 t116 t128
  have Zxq:= fun t92 t108 t124 t128 => upper 124 92 108 128 (by decide) t124 t92 t108 t128
  have Zyq:= fun t60 t108 t124 t128 => upper 124 60 108 128 (by decide) t124 t60 t108 t128
  have Zzq:= fun t92 t108 t116 t124 => upper 124 92 108 116 (by decide) t124 t92 t108 t116
  have ZAq:= fun t60 t108 t116 t124 => upper 124 60 108 116 (by decide) t124 t60 t108 t116
  have ZBq:= fun n60 n92 n108 n116 n122 n124 n128 => sideFive 59 27 43 51 57 63 58 (by decide +kernel) n124 n60 n92 n108 n116 n122 n128
  have ZCq:= fun n60 n92 n108 n116 n123 n124 n128 => sideFive 59 27 43 51 58 63 57 (by decide +kernel) n124 n60 n92 n108 n116 n123 n128
  have ZDq:= fun n60 n92 n108 n116 n122 n123 n124 => sideFive 59 27 43 51 57 58 63 (by decide +kernel) n124 n60 n92 n108 n116 n122 n123
  have ZEq:= fun n60 n92 n108 n122 n123 n124 n128 => sideFive 59 27 43 57 58 63 51 (by decide +kernel) n124 n60 n92 n108 n122 n123 n128
  have ZFq:= fun n60 n92 n116 n122 n123 n124 n128 => sideFive 59 27 51 57 58 63 43 (by decide +kernel) n124 n60 n92 n116 n122 n123 n128
  have ZGq:= fun n92 n108 n116 n122 n123 n124 n128 => sideSix 59 27 43 51 57 58 63 (by decide +kernel) n124 n92 n108 n116 n122 n123 n128
  have ZHq:= fun t109 t125 t126 t127 => upper 125 109 126 127 (by decide) t125 t109 t126 t127
  have ZIq:= fun t93 t125 t126 t127 => upper 125 93 126 127 (by decide) t125 t93 t126 t127
  have ZJq:= fun t61 t125 t126 t127 => upper 125 61 126 127 (by decide) t125 t61 t126 t127
  have ZKq:= fun t61 t109 t125 t126 => upper 125 61 109 126 (by decide) t125 t61 t109 t126
  have ZLq:= fun t61 t93 t125 t126 => upper 125 61 93 126 (by decide) t125 t61 t93 t126
  have ZMq:= fun t61 t109 t125 t127 => upper 125 61 109 127 (by decide) t125 t61 t109 t127
  have ZNq:= fun n61 n93 n109 n117 n121 n125 n127 => sideFive 60 28 44 52 56 62 61 (by decide +kernel) n125 n61 n93 n109 n117 n121 n127
  have ZOq:= fun n61 n93 n109 n117 n121 n125 n126 => sideFive 60 28 44 52 56 61 62 (by decide +kernel) n125 n61 n93 n109 n117 n121 n126
  have ZPq:= fun n61 n93 n117 n121 n125 n126 n127 => sideFive 60 28 52 56 61 62 44 (by decide +kernel) n125 n61 n93 n117 n121 n126 n127
  have ZQq:= fun n61 n109 n117 n121 n125 n126 n127 => sideFive 60 44 52 56 61 62 28 (by decide +kernel) n125 n61 n109 n117 n121 n126 n127
  have ZRq:= square 125 126 127 128 (by unfold near; decide)
  have ZSq:= fun t94 t122 t125 t126 => upper 126 94 122 125 (by decide) t126 t94 t122 t125
  have ZTq:= fun t94 t110 t125 t126 => upper 126 94 110 125 (by decide) t126 t94 t110 t125
  have ZUq:= fun t94 t110 t126 t128 => upper 126 94 110 128 (by decide) t126 t94 t110 t128
  have ZVq:= fun t62 t110 t126 t128 => upper 126 62 110 128 (by decide) t126 t62 t110 t128
  have ZWq:= fun t94 t118 t122 t126 => upper 126 94 118 122 (by decide) t126 t94 t118 t122
  have ZXq:= fun t62 t110 t122 t126 => upper 126 62 110 122 (by decide) t126 t62 t110 t122
  have ZYq:= fun t62 t94 t122 t126 => upper 126 62 94 122 (by decide) t126 t62 t94 t122
  have ZZq:= fun t94 t110 t118 t126 => upper 126 94 110 118 (by decide) t126 t94 t110 t118
  have Zar:= fun t62 t94 t110 t126 => upper 126 62 94 110 (by decide) t126 t62 t94 t110
  have Zbr:= fun n62 n94 n110 n118 n122 n126 n128 => sideFive 61 29 45 53 57 63 60 (by decide +kernel) n126 n62 n94 n110 n118 n122 n128
  have Zcr:= fun n62 n94 n110 n118 n125 n126 n128 => sideFive 61 29 45 53 60 63 57 (by decide +kernel) n126 n62 n94 n110 n118 n125 n128
  have Zdr:= fun n62 n94 n110 n122 n125 n126 n128 => sideFive 61 29 45 57 60 63 53 (by decide +kernel) n126 n62 n94 n110 n122 n125 n128
  have Zer:= fun n62 n94 n118 n122 n125 n126 n128 => sideFive 61 29 53 57 60 63 45 (by decide +kernel) n126 n62 n94 n118 n122 n125 n128
  have Zfr:= fun t63 t111 t123 t127 => upper 127 63 111 123 (by decide) t127 t63 t111 t123
  have Zgr:= fun n63 n95 n111 n119 n123 n127 n128 => sideFive 62 30 46 54 58 63 60 (by decide +kernel) n127 n63 n95 n111 n119 n123 n128
  have Zhr:= fun n63 n95 n111 n119 n125 n127 n128 => sideFive 62 30 46 54 60 63 58 (by decide +kernel) n127 n63 n95 n111 n119 n125 n128
  have Zir:= fun n63 n95 n111 n123 n125 n127 n128 => sideFive 62 30 46 58 60 63 54 (by decide +kernel) n127 n63 n95 n111 n123 n125 n128
  have Zjr:= fun n63 n95 n119 n123 n125 n127 n128 => sideFive 62 30 54 58 60 63 46 (by decide +kernel) n127 n63 n95 n119 n123 n125 n128
  have Zkr:= fun n95 n111 n119 n123 n125 n127 n128 => sideSix 62 30 46 54 58 60 63 (by decide +kernel) n127 n95 n111 n119 n123 n125 n128
  have Zlr:= fun t124 t126 t127 t128 => upper 128 124 126 127 (by decide) t128 t124 t126 t127
  have Zmr:= fun t120 t126 t127 t128 => upper 128 120 126 127 (by decide) t128 t120 t126 t127
  have Znr:= fun t112 t126 t127 t128 => upper 128 112 126 127 (by decide) t128 t112 t126 t127
  have Zor:= fun t96 t126 t127 t128 => upper 128 96 126 127 (by decide) t128 t96 t126 t127
  have Zpr:= fun t120 t124 t127 t128 => upper 128 120 124 127 (by decide) t128 t120 t124 t127
  have Zqr:= fun t112 t124 t127 t128 => upper 128 112 124 127 (by decide) t128 t112 t124 t127
  have Zrr:= fun t96 t124 t127 t128 => upper 128 96 124 127 (by decide) t128 t96 t124 t127
  have Zsr:= fun t112 t120 t127 t128 => upper 128 112 120 127 (by decide) t128 t112 t120 t127
  have Ztr:= fun t96 t120 t127 t128 => upper 128 96 120 127 (by decide) t128 t96 t120 t127
  have Zur:= fun t96 t112 t127 t128 => upper 128 96 112 127 (by decide) t128 t96 t112 t127
  have Zvr:= fun t120 t124 t126 t128 => upper 128 120 124 126 (by decide) t128 t120 t124 t126
  have Zwr:= fun t96 t124 t126 t128 => upper 128 96 124 126 (by decide) t128 t96 t124 t126
  have Zxr:= fun t112 t120 t126 t128 => upper 128 112 120 126 (by decide) t128 t112 t120 t126
  have Zyr:= fun t96 t120 t126 t128 => upper 128 96 120 126 (by decide) t128 t96 t120 t126
  have Zzr:= fun t64 t120 t126 t128 => upper 128 64 120 126 (by decide) t128 t64 t120 t126
  have ZAr:= fun t96 t112 t126 t128 => upper 128 96 112 126 (by decide) t128 t96 t112 t126
  have ZBr:= fun t112 t120 t124 t128 => upper 128 112 120 124 (by decide) t128 t112 t120 t124
  have ZCr:= fun t96 t120 t124 t128 => upper 128 96 120 124 (by decide) t128 t96 t120 t124
  have ZDr:= fun t64 t120 t124 t128 => upper 128 64 120 124 (by decide) t128 t64 t120 t124
  have ZEr:= fun t96 t112 t124 t128 => upper 128 96 112 124 (by decide) t128 t96 t112 t124
  have ZFr:= fun t64 t96 t124 t128 => upper 128 64 96 124 (by decide) t128 t64 t96 t124
  have ZGr:= fun t96 t112 t120 t128 => upper 128 96 112 120 (by decide) t128 t96 t112 t120
  have ZHr:= fun t64 t112 t120 t128 => upper 128 64 112 120 (by decide) t128 t64 t112 t120
  have ZIr:= fun n64 n96 n112 n124 n126 n127 n128 => sideFive 63 31 47 59 61 62 55 (by decide +kernel) n128 n64 n96 n112 n124 n126 n127
  have ZJr:= fun n64 n112 n120 n124 n126 n127 n128 => sideFive 63 47 55 59 61 62 31 (by decide +kernel) n128 n64 n112 n120 n124 n126 n127
  have ZKr : (¬f 202 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
    intro n9 n11 n17 n18 n19 n20 n21 n22 n24 n25 n26 n27 n29 n30 n31 n33 n34 n35 n36 n37 n38 n40 n41 n42 n43 n45 n46 n47 n51 n53 n54 n55 n57 n58 n59 n60 n61 n62 n63
    apply extras 10 (by decide)
    intro x hx ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact n9
    · exact (ne rfl).elim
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
    · exact n45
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
  have ZLr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
    intro n9 n10 n11 n17 n18 n19 n21 n22 n24 n25 n26 n27 n29 n30 n31 n33 n34 n35 n36 n37 n38 n40 n41 n42 n43 n45 n46 n47 n51 n53 n54 n55 n57 n58 n59 n60 n61 n62 n63
    apply extras 20 (by decide)
    intro x hx ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact n9
    · exact n10
    · exact n11
    · exact n17
    · exact n18
    · exact n19
    · exact (ne rfl).elim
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
    · exact n45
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
  have ZMr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
    intro n9 n10 n11 n17 n18 n19 n20 n21 n22 n24 n25 n26 n27 n29 n30 n31 n33 n34 n36 n37 n38 n40 n41 n42 n43 n45 n46 n47 n51 n53 n54 n55 n57 n58 n59 n60 n61 n62 n63
    apply extras 35 (by decide)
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
    · exact (ne rfl).elim
    · exact n36
    · exact n37
    · exact n38
    · exact n40
    · exact n41
    · exact n42
    · exact n43
    · exact n45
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
  have ZNr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
    intro n9 n10 n11 n17 n18 n19 n20 n21 n22 n24 n25 n26 n27 n29 n30 n31 n33 n34 n35 n36 n38 n40 n41 n42 n43 n45 n46 n47 n51 n53 n54 n55 n57 n58 n59 n60 n61 n62 n63
    apply extras 37 (by decide)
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
    · exact (ne rfl).elim
    · exact n38
    · exact n40
    · exact n41
    · exact n42
    · exact n43
    · exact n45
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
  have ZOr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
    intro n9 n10 n11 n17 n18 n19 n20 n21 n22 n24 n25 n26 n27 n29 n30 n31 n33 n34 n35 n36 n37 n40 n41 n42 n43 n45 n46 n47 n51 n53 n54 n55 n57 n58 n59 n60 n61 n62 n63
    apply extras 38 (by decide)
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
    · exact (ne rfl).elim
    · exact n40
    · exact n41
    · exact n42
    · exact n43
    · exact n45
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
  have ZPr : (¬f 10 → f 202 → False):= by
    intro n q
    exact n (cross0 9 (by decide) q)
  have ZQr : (¬f 74 → f 202 → False):= by
    intro n q
    exact n (cross1 9 (by decide) q)
  have ZRr : (¬f 11 → f 203 → False):= by
    intro n q
    exact n (cross0 10 (by decide) q)
  have ZSr : (¬f 75 → f 203 → False):= by
    intro n q
    exact n (cross1 10 (by decide) q)
  have ZTr : (¬f 12 → f 204 → False):= by
    intro n q
    exact n (cross0 11 (by decide) q)
  have ZUr : (¬f 76 → f 204 → False):= by
    intro n q
    exact n (cross1 11 (by decide) q)
  have ZVr : (¬f 18 → f 210 → False):= by
    intro n q
    exact n (cross0 17 (by decide) q)
  have ZWr : (¬f 82 → f 210 → False):= by
    intro n q
    exact n (cross1 17 (by decide) q)
  have ZXr : (¬f 19 → f 211 → False):= by
    intro n q
    exact n (cross0 18 (by decide) q)
  have ZYr : (¬f 83 → f 211 → False):= by
    intro n q
    exact n (cross1 18 (by decide) q)
  have ZZr : (¬f 20 → f 212 → False):= by
    intro n q
    exact n (cross0 19 (by decide) q)
  have Zas : (¬f 21 → f 213 → False):= by
    intro n q
    exact n (cross0 20 (by decide) q)
  have Zbs : (¬f 85 → f 213 → False):= by
    intro n q
    exact n (cross1 20 (by decide) q)
  have Zcs : (¬f 22 → f 214 → False):= by
    intro n q
    exact n (cross0 21 (by decide) q)
  have Zds : (¬f 86 → f 214 → False):= by
    intro n q
    exact n (cross1 21 (by decide) q)
  have Zes : (¬f 87 → f 215 → False):= by
    intro n q
    exact n (cross1 22 (by decide) q)
  have Zfs : (¬f 25 → f 217 → False):= by
    intro n q
    exact n (cross0 24 (by decide) q)
  have Zgs : (¬f 89 → f 217 → False):= by
    intro n q
    exact n (cross1 24 (by decide) q)
  have Zhs : (¬f 26 → f 218 → False):= by
    intro n q
    exact n (cross0 25 (by decide) q)
  have Zis : (¬f 90 → f 218 → False):= by
    intro n q
    exact n (cross1 25 (by decide) q)
  have Zjs : (¬f 27 → f 219 → False):= by
    intro n q
    exact n (cross0 26 (by decide) q)
  have Zks : (¬f 28 → f 220 → False):= by
    intro n q
    exact n (cross0 27 (by decide) q)
  have Zls : (¬f 92 → f 220 → False):= by
    intro n q
    exact n (cross1 27 (by decide) q)
  have Zms : (¬f 30 → f 222 → False):= by
    intro n q
    exact n (cross0 29 (by decide) q)
  have Zns : (¬f 94 → f 222 → False):= by
    intro n q
    exact n (cross1 29 (by decide) q)
  have Zos : (¬f 31 → f 223 → False):= by
    intro n q
    exact n (cross0 30 (by decide) q)
  have Zps : (¬f 95 → f 223 → False):= by
    intro n q
    exact n (cross1 30 (by decide) q)
  have Zqs : (¬f 32 → f 224 → False):= by
    intro n q
    exact n (cross0 31 (by decide) q)
  have Zrs : (¬f 96 → f 224 → False):= by
    intro n q
    exact n (cross1 31 (by decide) q)
  have Zss : (¬f 98 → f 226 → False):= by
    intro n q
    exact n (cross1 33 (by decide) q)
  have Zts : (¬f 99 → f 227 → False):= by
    intro n q
    exact n (cross1 34 (by decide) q)
  have Zus : (¬f 100 → f 228 → False):= by
    intro n q
    exact n (cross1 35 (by decide) q)
  have Zvs : (¬f 101 → f 229 → False):= by
    intro n q
    exact n (cross1 36 (by decide) q)
  have Zws : (¬f 102 → f 230 → False):= by
    intro n q
    exact n (cross1 37 (by decide) q)
  have Zxs : (¬f 39 → f 231 → False):= by
    intro n q
    exact n (cross0 38 (by decide) q)
  have Zys : (¬f 105 → f 233 → False):= by
    intro n q
    exact n (cross1 40 (by decide) q)
  have Zzs : (¬f 42 → f 234 → False):= by
    intro n q
    exact n (cross0 41 (by decide) q)
  have ZAs : (¬f 43 → f 235 → False):= by
    intro n q
    exact n (cross0 42 (by decide) q)
  have ZBs : (¬f 107 → f 235 → False):= by
    intro n q
    exact n (cross1 42 (by decide) q)
  have ZCs : (¬f 44 → f 236 → False):= by
    intro n q
    exact n (cross0 43 (by decide) q)
  have ZDs : (¬f 46 → f 238 → False):= by
    intro n q
    exact n (cross0 45 (by decide) q)
  have ZEs : (¬f 110 → f 238 → False):= by
    intro n q
    exact n (cross1 45 (by decide) q)
  have ZFs : (¬f 47 → f 239 → False):= by
    intro n q
    exact n (cross0 46 (by decide) q)
  have ZGs : (¬f 112 → f 240 → False):= by
    intro n q
    exact n (cross1 47 (by decide) q)
  have ZHs : (¬f 52 → f 244 → False):= by
    intro n q
    exact n (cross0 51 (by decide) q)
  have ZIs : (¬f 54 → f 246 → False):= by
    intro n q
    exact n (cross0 53 (by decide) q)
  have ZJs : (¬f 118 → f 246 → False):= by
    intro n q
    exact n (cross1 53 (by decide) q)
  have ZKs : (¬f 55 → f 247 → False):= by
    intro n q
    exact n (cross0 54 (by decide) q)
  have ZLs : (¬f 119 → f 247 → False):= by
    intro n q
    exact n (cross1 54 (by decide) q)
  have ZMs : (¬f 56 → f 248 → False):= by
    intro n q
    exact n (cross0 55 (by decide) q)
  have ZNs : (¬f 120 → f 248 → False):= by
    intro n q
    exact n (cross1 55 (by decide) q)
  have ZOs : (¬f 58 → f 250 → False):= by
    intro n q
    exact n (cross0 57 (by decide) q)
  have ZPs : (¬f 122 → f 250 → False):= by
    intro n q
    exact n (cross1 57 (by decide) q)
  have ZQs : (¬f 59 → f 251 → False):= by
    intro n q
    exact n (cross0 58 (by decide) q)
  have ZRs : (¬f 123 → f 251 → False):= by
    intro n q
    exact n (cross1 58 (by decide) q)
  have ZSs : (¬f 60 → f 252 → False):= by
    intro n q
    exact n (cross0 59 (by decide) q)
  have ZTs : (¬f 124 → f 252 → False):= by
    intro n q
    exact n (cross1 59 (by decide) q)
  have ZUs : (¬f 61 → f 253 → False):= by
    intro n q
    exact n (cross0 60 (by decide) q)
  have ZVs : (¬f 125 → f 253 → False):= by
    intro n q
    exact n (cross1 60 (by decide) q)
  have ZWs : (¬f 62 → f 254 → False):= by
    intro n q
    exact n (cross0 61 (by decide) q)
  have ZXs : (¬f 126 → f 254 → False):= by
    intro n q
    exact n (cross1 61 (by decide) q)
  have ZYs : (¬f 63 → f 255 → False):= by
    intro n q
    exact n (cross0 62 (by decide) q)
  have ZZs : (¬f 127 → f 255 → False):= by
    intro n q
    exact n (cross1 62 (by decide) q)
  have Zat : (¬f 64 → f 256 → False):= by
    intro n q
    exact n (cross0 63 (by decide) q)
  have Zbt:= triple 9 47 55 (by decide +kernel)
  have Zct:= triple 9 55 59 (by decide +kernel)
  have Zdt:= triple 10 31 55 (by decide +kernel)
  have Zet:= triple 11 19 31 (by decide +kernel)
  have Zft:= triple 11 31 42 (by decide +kernel)
  have Zgt:= triple 11 31 47 (by decide +kernel)
  have Zht:= triple 11 31 53 (by decide +kernel)
  have Zit:= triple 11 31 55 (by decide +kernel)
  have Zjt:= triple 11 31 57 (by decide +kernel)
  have Zkt:= triple 11 31 59 (by decide +kernel)
  have Zlt:= triple 11 31 60 (by decide +kernel)
  have Zmt:= triple 11 47 55 (by decide +kernel)
  have Znt:= triple 11 55 59 (by decide +kernel)
  have Zot:= triple 18 31 55 (by decide +kernel)
  have Zpt:= triple 18 31 59 (by decide +kernel)
  have Zqt:= triple 18 46 57 (by decide +kernel)
  have Zrt:= triple 19 31 47 (by decide +kernel)
  have Zst:= triple 19 31 55 (by decide +kernel)
  have Ztt:= triple 20 31 60 (by decide +kernel)
  have Zut:= triple 24 31 55 (by decide +kernel)
  have Zvt:= triple 24 31 59 (by decide +kernel)
  have Zwt:= triple 25 31 55 (by decide +kernel)
  have Zxt:= triple 25 31 59 (by decide +kernel)
  have Zyt:= triple 29 31 55 (by decide +kernel)
  have Zzt:= triple 29 47 55 (by decide +kernel)
  have ZAt:= triple 29 55 59 (by decide +kernel)
  have ZBt:= triple 30 31 55 (by decide +kernel)
  have ZCt:= triple 30 55 59 (by decide +kernel)
  have ZDt:= triple 31 42 55 (by decide +kernel)
  have ZEt:= triple 31 45 55 (by decide +kernel)
  have ZFt:= triple 31 46 55 (by decide +kernel)
  have ZGt:= triple 31 47 54 (by decide +kernel)
  have ZHt:= triple 31 47 55 (by decide +kernel)
  have ZIt:= triple 31 47 59 (by decide +kernel)
  have ZJt:= triple 31 53 59 (by decide +kernel)
  have ZKt:= triple 31 54 59 (by decide +kernel)
  have ZLt:= triple 31 55 58 (by decide +kernel)
  have ZMt:= triple 31 55 59 (by decide +kernel)
  have ZNt:= triple 31 55 60 (by decide +kernel)
  have ZOt:= triple 31 59 60 (by decide +kernel)
  have ZPt:= triple 37 38 55 (by decide +kernel)
  have ZQt:= triple 46 47 55 (by decide +kernel)
  have ZRt:= triple 47 54 55 (by decide +kernel)
  have ZSt:= triple 47 55 57 (by decide +kernel)
  have ZTt:= triple 47 55 59 (by decide +kernel)
  have ZUt:= triple 47 55 60 (by decide +kernel)
  have ZVt:= triple 47 55 61 (by decide +kernel)
  have ZWt:= triple 55 59 60 (by decide +kernel)
  have ZXt:= triple 55 59 62 (by decide +kernel)
  have ZYt : (f 5 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 4 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have ZZt : (f 69 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 4 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have Zau : (f 9 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 8 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have Zbu : (f 73 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 8 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have Zcu : (¬f 12 → ¬f 76 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 11 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 11 (by decide) lo hi)
  have Zdu : (f 17 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 16 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have Zeu : (f 81 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 16 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have Zfu : (¬f 20 → ¬f 84 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 19 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 19 (by decide) lo hi)
  have Zgu : (¬f 22 → ¬f 86 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 21 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 21 (by decide) lo hi)
  have Zhu:= pair 21 55 (by decide +kernel)
  have Ziu : (¬f 23 → ¬f 87 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 22 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 22 (by decide) lo hi)
  have Zju : (¬f 26 → ¬f 90 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have Zku : (¬f 27 → ¬f 91 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 26 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 26 (by decide) lo hi)
  have Zlu : (¬f 32 → ¬f 96 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 31 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 31 (by decide) lo hi)
  have Zmu : (¬f 36 → f 97 → ¬f 100 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 35 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 35 (by decide) lo hi)
  have Znu : (¬f 39 → f 97 → ¬f 103 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 38 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 38 (by decide) lo hi)
  have Zou : (¬f 42 → f 97 → ¬f 106 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have Zpu : (¬f 43 → f 97 → ¬f 107 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 42 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 42 (by decide) lo hi)
  have Zqu : (¬f 48 → f 97 → ¬f 112 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 47 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 47 (by decide) lo hi)
  have Zru : (¬f 56 → f 97 → ¬f 120 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 55 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 55 (by decide) lo hi)
  have Zsu : (¬f 60 → f 97 → ¬f 124 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 59 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 59 (by decide) lo hi)
  have Ztu : (¬f 62 → f 97 → ¬f 126 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 61 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 61 (by decide) lo hi)
  have Zuu : (¬f 63 → f 97 → ¬f 127 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 62 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 62 (by decide) lo hi)
  have Zvu:= pair 38 62 (by decide +kernel)
  have Zwu : (¬f 2 → ¬f 66 → ¬(1 ∉ w) → False):= fun a b n => n (absent 1 (by decide) a b)
  have Zxu : (1 ∉ w) → ¬c 1 1 → False:= fun u h => h (advance 0 0 (by decide) u (Nat.zero_le _))
  have Zyu : (¬f 3 → ¬f 67 → ¬(2 ∉ w) → False):= fun a b n => n (absent 2 (by decide) a b)
  have Zzu : (c 1 1 → ¬c 2 1 → False):= fun u h => h (stay 1 1 (by decide) u)
  have ZAu : ((2 ∉ w) → c 1 1 → ¬c 2 2 → False):= fun m u h => h (advance 1 1 (by decide) m u)
  have ZBu : (¬f 5 → ¬f 69 → ¬(4 ∉ w) → False):= fun a b n => n (absent 4 (by decide) a b)
  have ZCu : ((4 ∉ w) → c 2 1 → ¬c 3 2 → False):= fun m u h => h (advance 2 1 (by decide) m u)
  have ZDu : ((4 ∉ w) → c 2 2 → ¬c 3 3 → False):= fun m u h => h (advance 2 2 (by decide) m u)
  have ZEu : (c 3 2 → ¬c 4 2 → False):= fun u h => h (stay 3 2 (by decide) u)
  have ZFu : (c 3 3 → ¬c 4 3 → False):= fun u h => h (stay 3 3 (by decide) u)
  have ZGu : (¬f 9 → ¬f 73 → ¬(8 ∉ w) → False):= fun a b n => n (absent 8 (by decide) a b)
  have ZHu : ((8 ∉ w) → c 4 2 → ¬c 5 3 → False):= fun m u h => h (advance 4 2 (by decide) m u)
  have ZIu : ((8 ∉ w) → c 4 3 → ¬c 5 4 → False):= fun m u h => h (advance 4 3 (by decide) m u)
  have ZJu : (c 5 3 → ¬c 6 3 → False):= fun u h => h (stay 5 3 (by decide) u)
  have ZKu : (c 5 4 → ¬c 6 4 → False):= fun u h => h (stay 5 4 (by decide) u)
  have ZLu : (¬f 14 → ¬f 78 → ¬(13 ∉ w) → False):= fun a b n => n (absent 13 (by decide) a b)
  have ZMu : ((13 ∉ w) → c 6 3 → ¬c 7 4 → False):= fun m u h => h (advance 6 3 (by decide) m u)
  have ZNu : ((13 ∉ w) → c 6 4 → ¬c 7 5 → False):= fun m u h => h (advance 6 4 (by decide) m u)
  have ZOu : (¬f 15 → ¬f 79 → ¬(14 ∉ w) → False):= fun a b n => n (absent 14 (by decide) a b)
  have ZPu : (c 7 4 → ¬c 8 4 → False):= fun u h => h (stay 7 4 (by decide) u)
  have ZQu : (c 7 5 → ¬c 8 5 → False):= fun u h => h (stay 7 5 (by decide) u)
  have ZRu : ((14 ∉ w) → c 7 5 → ¬c 8 6 → False):= fun m u h => h (advance 7 5 (by decide) m u)
  have ZSu : (¬f 17 → ¬f 81 → ¬(16 ∉ w) → False):= fun a b n => n (absent 16 (by decide) a b)
  have ZTu : ((16 ∉ w) → c 8 4 → ¬c 9 5 → False):= fun m u h => h (advance 8 4 (by decide) m u)
  have ZUu : ((16 ∉ w) → c 8 5 → ¬c 9 6 → False):= fun m u h => h (advance 8 5 (by decide) m u)
  have ZVu : ((16 ∉ w) → c 8 6 → ¬c 9 7 → False):= fun m u h => h (advance 8 6 (by decide) m u)
  have ZWu : (c 9 5 → ¬c 10 5 → False):= fun u h => h (stay 9 5 (by decide) u)
  have ZXu : (c 9 6 → ¬c 10 6 → False):= fun u h => h (stay 9 6 (by decide) u)
  have ZYu : (c 9 7 → ¬c 10 7 → False):= fun u h => h (stay 9 7 (by decide) u)
  have ZZu : (c 10 5 → ¬c 11 5 → False):= fun u h => h (stay 10 5 (by decide) u)
  have Zav : (c 10 6 → ¬c 11 6 → False):= fun u h => h (stay 10 6 (by decide) u)
  have Zbv : (c 10 7 → ¬c 11 7 → False):= fun u h => h (stay 10 7 (by decide) u)
  have Zcv : (c 11 5 → ¬c 12 5 → False):= fun u h => h (stay 11 5 (by decide) u)
  have Zdv : (c 11 6 → ¬c 12 6 → False):= fun u h => h (stay 11 6 (by decide) u)
  have Zev : (c 11 7 → ¬c 12 7 → False):= fun u h => h (stay 11 7 (by decide) u)
  have Zfv : (c 12 5 → ¬c 13 5 → False):= fun u h => h (stay 12 5 (by decide) u)
  have Zgv : (c 12 6 → ¬c 13 6 → False):= fun u h => h (stay 12 6 (by decide) u)
  have Zhv : (c 12 7 → ¬c 13 7 → False):= fun u h => h (stay 12 7 (by decide) u)
  have Ziv : (c 13 5 → ¬c 14 5 → False):= fun u h => h (stay 13 5 (by decide) u)
  have Zjv : (c 13 6 → ¬c 14 6 → False):= fun u h => h (stay 13 6 (by decide) u)
  have Zkv : (c 13 7 → ¬c 14 7 → False):= fun u h => h (stay 13 7 (by decide) u)
  have Zlv : (¬f 29 → ¬f 93 → ¬(28 ∉ w) → False):= fun a b n => n (absent 28 (by decide) a b)
  have Zmv : (c 14 6 → ¬c 15 6 → False):= fun u h => h (stay 14 6 (by decide) u)
  have Znv : ((28 ∉ w) → c 14 5 → ¬c 15 6 → False):= fun m u h => h (advance 14 5 (by decide) m u)
  have Zov : (c 14 7 → ¬c 15 7 → False):= fun u h => h (stay 14 7 (by decide) u)
  have Zpv : ((28 ∉ w) → c 14 6 → ¬c 15 7 → False):= fun m u h => h (advance 14 6 (by decide) m u)
  have Zqv : (c 15 6 → ¬c 16 6 → False):= fun u h => h (stay 15 6 (by decide) u)
  have Zrv : (c 15 7 → ¬c 16 7 → False):= fun u h => h (stay 15 7 (by decide) u)
  have Zsv : (c 16 6 → ¬c 17 6 → False):= fun u h => h (stay 16 6 (by decide) u)
  have Ztv : (c 16 7 → ¬c 17 7 → False):= fun u h => h (stay 16 7 (by decide) u)
  have Zuv : (c 17 6 → ¬c 18 6 → False):= fun u h => h (stay 17 6 (by decide) u)
  have Zvv : (c 17 7 → ¬c 18 7 → False):= fun u h => h (stay 17 7 (by decide) u)
  have Zwv : (c 18 6 → ¬c 19 6 → False):= fun u h => h (stay 18 6 (by decide) u)
  have Zxv : (c 18 7 → ¬c 19 7 → False):= fun u h => h (stay 18 7 (by decide) u)
  have Zyv : (c 19 6 → ¬c 20 6 → False):= fun u h => h (stay 19 6 (by decide) u)
  have Zzv : (c 19 7 → ¬c 20 7 → False):= fun u h => h (stay 19 7 (by decide) u)
  have ZAv : (c 20 6 → ¬c 21 6 → False):= fun u h => h (stay 20 6 (by decide) u)
  have ZBv : (c 20 7 → ¬c 21 7 → False):= fun u h => h (stay 20 7 (by decide) u)
  have ZCv : (c 21 6 → ¬c 22 6 → False):= fun u h => h (stay 21 6 (by decide) u)
  have ZDv : (c 21 7 → ¬c 22 7 → False):= fun u h => h (stay 21 7 (by decide) u)
  have ZEv : (¬f 45 → ¬f 109 → ¬(44 ∉ w) → False):= fun a b n => n (absent 44 (by decide) a b)
  have ZFv : (c 22 7 → ¬c 23 7 → False):= fun u h => h (stay 22 7 (by decide) u)
  have ZGv : ((44 ∉ w) → c 22 6 → ¬c 23 7 → False):= fun m u h => h (advance 22 6 (by decide) m u)
  have ZHv : (c 23 7 → ¬c 24 7 → False):= fun u h => h (stay 23 7 (by decide) u)
  have ZIv : (¬f 50 → ¬f 114 → ¬(49 ∉ w) → False):= fun a b n => n (absent 49 (by decide) a b)
  have ZJv : ((49 ∉ w) → c 24 7 → ¬c 25 8 → False):= fun m u h => h (advance 24 7 (by decide) m u)
  have ZKv : (¬f 51 → ¬f 115 → ¬(50 ∉ w) → False):= fun a b n => n (absent 50 (by decide) a b)
  have ZLv : (c 25 8 → ¬c 26 8 → False):= fun u h => h (stay 25 8 (by decide) u)
  have ZMv : ((50 ∉ w) → c 25 8 → ¬c 26 9 → False):= fun m u h => h (advance 25 8 (by decide) m u)
  have ZNv : (¬f 53 → ¬f 117 → ¬(52 ∉ w) → False):= fun a b n => n (absent 52 (by decide) a b)
  have ZOv : (c 26 9 → ¬c 27 9 → False):= fun u h => h (stay 26 9 (by decide) u)
  have ZPv : ((52 ∉ w) → c 26 8 → ¬c 27 9 → False):= fun m u h => h (advance 26 8 (by decide) m u)
  have ZQv : ((52 ∉ w) → c 26 9 → ¬c 27 10 → False):= fun m u h => h (advance 26 9 (by decide) m u)
  have ZRv : (c 27 9 → ¬c 28 9 → False):= fun u h => h (stay 27 9 (by decide) u)
  have ZSv : (c 27 10 → ¬c 28 10 → False):= fun u h => h (stay 27 10 (by decide) u)
  have ZTv : (¬f 57 → ¬f 121 → ¬(56 ∉ w) → False):= fun a b n => n (absent 56 (by decide) a b)
  have ZUv : (c 28 10 → ¬c 29 10 → False):= fun u h => h (stay 28 10 (by decide) u)
  have ZVv : ((56 ∉ w) → c 28 9 → ¬c 29 10 → False):= fun m u h => h (advance 28 9 (by decide) m u)
  have ZWv : (c 29 10 → ¬c 30 10 → False):= fun u h => h (stay 29 10 (by decide) u)
  have ZXv : (c 30 10 → ¬c 31 10 → False):= fun u h => h (stay 30 10 (by decide) u)
  have ZYv : (c 31 10 → ¬c 32 10 → False):= fun u h => h (stay 31 10 (by decide) u)
  have ZZv : c 32 10 → False:= tooMany
  have Zaw : (¬f 4 → f 38 → ¬f 44 → ¬f 52 → f 97 → ¬f 100 → ¬f 164 → False):= by
    intro h4 h38 h44 h52 h97 h100 h164
    have h66 : ¬f 66:= fun tmp => ZFi tmp h97
    have h67 : ¬f 67:= fun tmp => ZGi tmp h97
    have h98 : ¬f 98:= fun tmp => Zhn h97 tmp
    have h99 : ¬f 99:= fun tmp => Zin h97 tmp
    have h101 : ¬f 101:= fun tmp => Zjn h97 tmp
    have h105 : ¬f 105:= fun tmp => Zkn h97 tmp
    have h33 : ¬f 33:= fun tmp => Zln tmp h97
    have h114 : ¬f 114:= fun tmp => Zep h97 tmp
    have h115 : ¬f 115:= fun tmp => Zfp h97 tmp
    have h117 : ¬f 117:= fun tmp => Zgp h97 tmp
    have h121 : ¬f 121:= fun tmp => Zhp h97 tmp
    have h219 : ¬f 219:= fun tmp => Zjs h27 tmp
    have h226 : ¬f 226:= fun tmp => Zss h98 tmp
    have h227 : ¬f 227:= fun tmp => Zts h99 tmp
    have h228 : ¬f 228:= fun tmp => Zus h100 tmp
    have h229 : ¬f 229:= fun tmp => Zvs h101 tmp
    have h233 : ¬f 233:= fun tmp => Zys h105 tmp
    have h236 : ¬f 236:= fun tmp => ZCs h44 tmp
    have h244 : ¬f 244:= fun tmp => ZHs h52 tmp
    have h5 : ¬f 5:= fun tmp => ZYt tmp h97
    have h69 : ¬f 69:= fun tmp => ZZt tmp h97
    have h9 : ¬f 9:= fun tmp => Zau tmp h97
    have h73 : ¬f 73:= fun tmp => Zbu tmp h97
    have h17 : ¬f 17:= fun tmp => Zdu tmp h97
    have h81 : ¬f 81:= fun tmp => Zeu tmp h97
    have h91 : f 91:= Classical.byContradiction (fun tmp => Zku h27 tmp h97)
    have h36 : f 36:= Classical.byContradiction (fun tmp => Zmu tmp h97 h100)
    have h261 : (4 ∉ w):= Classical.byContradiction (fun tmp => ZBu h5 h69 tmp)
    have h265 : (8 ∉ w):= Classical.byContradiction (fun tmp => ZGu h9 h73 tmp)
    have h273 : (16 ∉ w):= Classical.byContradiction (fun tmp => ZSu h17 h81 tmp)
    have h980 : ¬c 32 10:= fun tmp => ZZv tmp
    have h40 : ¬f 40:= fun tmp => Zge h36 h38 tmp
    have h970 : ¬c 31 10:= fun tmp => ZYv tmp h980
    have h34 : f 34:= Classical.byContradiction (fun tmp => ZPd h4 tmp h36 h40 h44 h52 h100 h164)
    have h35 : f 35:= Classical.byContradiction (fun tmp => ZQd h4 tmp h36 h40 h44 h52 h100 h164)
    have h960 : ¬c 30 10:= fun tmp => ZXv tmp h970
    have h42 : ¬f 42:= fun tmp => ZEd h34 h36 h38 tmp
    have h50 : ¬f 50:= fun tmp => ZFd h34 h36 h38 tmp
    have h2 : ¬f 2:= fun tmp => ZGd tmp h34 h36 h38
    have h234 : ¬f 234:= fun tmp => Zzs h42 tmp
    have h106 : f 106:= Classical.byContradiction (fun tmp => Zou h42 h97 tmp)
    have h258 : (1 ∉ w):= Classical.byContradiction (fun tmp => Zwu h2 h66 tmp)
    have h661 : c 1 1:= Classical.byContradiction (fun tmp => Zxu h258 tmp)
    have h671 : c 2 1:= Classical.byContradiction (fun tmp => Zzu h661 tmp)
    have h682 : c 3 2:= Classical.byContradiction (fun tmp => ZCu h261 h671 tmp)
    have h692 : c 4 2:= Classical.byContradiction (fun tmp => ZEu h682 tmp)
    have h703 : c 5 3:= Classical.byContradiction (fun tmp => ZHu h265 h692 tmp)
    have h713 : c 6 3:= Classical.byContradiction (fun tmp => ZJu h703 tmp)
    have h306 : (49 ∉ w):= Classical.byContradiction (fun tmp => ZIv h50 h114 tmp)
    have h950 : ¬c 29 10:= fun tmp => ZWv tmp h960
    have h940 : ¬c 28 10:= fun tmp => ZUv tmp h950
    have h930 : ¬c 27 10:= fun tmp => ZSv tmp h940
    let F:= fun n : Nat => if n < 257 then f n else if n < 321 then n-257 ∉ w else if n < 651 then ce ((n-321)/10) ((n-321)%10+1) else c ((n-651)/10) ((n-651)%10+1)
    have Zbw:= L2 F 6 258 (fun u0 u1 => Zba h2 u0 h5 h9 h17 h33 u1)
    have Zcw:= L2 F 7 15 (fun u0 u1 => Zca u0 u1 h35)
    have Zdw:= L3 F 7 23 39 Zda
    have Zew:= L2 F 7 23 (fun u0 u1 => Zea u0 u1 h35)
    have Zfw:= L2 F 7 39 (fun u0 u1 => Zfa u0 u1 h35)
    have Zgw:= L2 F 13 29 (fun u0 u1 => Zga u0 u1 h38)
    have Zhw:= L2 F 13 45 (fun u0 u1 => Zha u0 u1 h38)
    have Ziw:= L2 F 13 141 Zia
    have Zjw:= L3 F 7 15 47 Zja
    have Zkw:= L3 F 7 15 79 Zka
    have Zlw:= L3 F 15 31 47 Zla
    have Zmw:= L3 F 15 47 79 Zma
    have Znw:= L7 F 6 15 30 46 78 142 270 (fun u0 u1 u2 u3 u4 u5 u6 => Zna u0 h5 u1 u2 u3 u4 u5 u6)
    have Zow:= L2 F 15 143 Zoa
    have Zpw:= L2 F 259 271 Zpa
    have Zqw:= L2 F 13 15 Zqa
    have Zrw:= L2 F 15 33 Zra
    have Zsw:= L2 F 13 33 Zsa
    have Ztw:= L2 F 13 49 Zta
    have Zuw:= L2 F 33 49 Zua
    have Zvw:= L5 F 12 14 32 48 272 (fun u0 u1 u2 u3 u4 => Zva h4 u0 u1 u2 u3 h40 u4)
    have Zww:= L2 F 33 161 Zwa
    have Zxw:= L2 F 49 177 Zxa
    have Zyw:= L4 F 21 25 29 53 Zya
    have Zzw:= L4 F 21 25 53 149 Zza
    have ZAw:= L5 F 21 28 52 148 276 (fun u0 u1 u2 u3 u4 => ZAa h2 h9 u0 u1 u2 h42 u3 u4)
    have ZBw:= L4 F 21 25 53 57 ZBa
    have ZCw:= L2 F 259 277 ZCa
    have ZDw:= L4 F 23 25 31 87 ZDa
    have ZEw:= L4 F 7 23 25 87 ZEa
    have ZFw:= L4 F 23 25 87 151 ZFa
    have ZGw:= L6 F 6 23 30 86 150 278 (fun u0 u1 u2 u3 u4 u5 => ZGa u0 h9 u1 u2 h27 u3 u4 u5)
    have ZHw:= L2 F 259 279 ZHa
    have ZIw:= L4 F 21 23 25 57 ZIa
    have ZJw:= L6 F 20 25 32 56 152 280 (fun u0 u1 u2 u3 u4 u5 => ZJa h4 u0 u1 u2 u3 h44 u4 u5)
    have ZKw:= L6 F 22 25 32 56 152 280 (fun u0 u1 u2 u3 u4 u5 => ZKa h4 u0 u1 u2 u3 h44 u4 u5)
    have ZLw:= L6 F 20 22 25 56 152 280 (fun u0 u1 u2 u3 u4 u5 => ZLa h4 u0 u1 u2 u3 h44 u4 u5)
    have ZMw:= L7 F 20 22 25 32 56 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => ZMa u0 u1 u2 u3 u4 h44 u5 u6)
    have ZNw:= L6 F 20 22 25 32 152 280 (fun u0 u1 u2 u3 u4 u5 => ZNa h4 u0 u1 u2 u3 h44 u4 u5)
    have ZOw:= L6 F 20 22 25 32 56 280 (fun u0 u1 u2 u3 u4 u5 => ZOa h4 u0 u1 u2 u3 u4 h44 u5)
    have ZPw:= L2 F 273 281 ZPa
    have ZQw:= L2 F 29 31 ZQa
    have ZRw:= L2 F 59 91 ZRa
    have ZSw:= L5 F 28 30 58 90 282 (fun u0 u1 u2 u3 u4 => ZSa h5 h9 u0 u1 u2 u3 u4)
    have ZTw:= L2 F 29 157 ZTa
    have ZUw:= L2 F 31 159 ZUa
    have ZVw:= L2 F 59 187 ZVa
    have ZWw:= L2 F 91 219 ZWa
    have ZXw:= L2 F 259 283 ZXa
    have ZYw:= L2 F 277 283 ZYa
    have ZZw:= L3 F 13 21 29 ZZa
    have Zax:= L3 F 21 29 61 Zab
    have Zbx:= L3 F 29 61 93 Zbb
    have Zcx:= L8 F 12 20 29 32 60 92 156 284 Zcb
    have Zdx:= L3 F 15 23 31 Zdb
    have Zex:= L3 F 23 31 63 Zeb
    have Zfx:= L3 F 23 31 95 Zfb
    have Zgx:= L3 F 31 63 95 Zgb
    have Zhx:= L8 F 14 22 31 32 62 94 158 286 Zhb
    have Zix:= L3 F 25 31 33 Zib
    have Zjx:= L3 F 31 33 65 Zjb
    have Zkx:= L3 F 31 33 97 Zkb
    have Zlx:= L3 F 25 29 33 Zlb
    have Zmx:= L3 F 29 33 65 Zmb
    have Znx:= L3 F 29 33 97 Znb
    have Zox:= L3 F 25 33 65 Zob
    have Zpx:= L3 F 25 33 97 Zpb
    have Zqx:= L3 F 33 65 97 Zqb
    have Zrx:= L4 F 37 41 45 53 Zrb
    have Zsx:= L4 F 37 41 53 165 Zsb
    have Ztx:= L4 F 37 45 53 165 Ztb
    have Zux:= L5 F 37 40 52 164 292 (fun u0 u1 u2 u3 u4 => Zub h2 h17 u0 u1 u2 h50 u3 u4)
    have Zvx:= L5 F 37 40 44 52 292 (fun u0 u1 u2 u3 u4 => Zvb h2 h17 u0 u1 u2 u3 h50 u4)
    have Zwx:= L2 F 259 293 Zwb
    have Zxx:= L4 F 7 39 41 47 Zxb
    have Zyx:= L4 F 39 41 47 103 Zyb
    have Zzx:= L4 F 39 41 47 167 Zzb
    have ZAx:= L4 F 7 39 41 103 ZAb
    have ZBx:= L4 F 37 41 57 169 ZBb
    have ZCx:= L6 F 36 41 48 56 168 296 (fun u0 u1 u2 u3 u4 u5 => ZCb h4 u0 u1 u2 u3 h52 u4 u5)
    have ZDx:= L6 F 38 41 48 56 168 296 (fun u0 u1 u2 u3 u4 u5 => ZDb h4 u0 u1 u2 u3 h52 u4 u5)
    have ZEx:= L6 F 36 38 41 48 168 296 (fun u0 u1 u2 u3 u4 u5 => ZEb h4 u0 u1 u2 u3 h52 u4 u5)
    have ZFx:= L2 F 273 297 ZFb
    have ZGx:= L2 F 281 297 ZGb
    have ZHx:= L4 F 43 45 47 171 ZHb
    have ZIx:= L4 F 43 47 59 107 ZIb
    have ZJx:= L8 F 12 36 45 48 60 108 172 300 ZJb
    have ZKx:= L8 F 12 36 42 45 60 108 172 300 ZKb
    have ZLx:= L8 F 12 42 45 48 60 108 172 300 ZLb
    have ZMx:= L8 F 36 42 45 48 60 108 172 300 ZMb
    have ZNx:= L8 F 12 36 42 45 48 60 172 300 ZNb
    have ZOx:= L4 F 45 61 109 125 ZOb
    have ZPx:= L2 F 297 301 ZPb
    have ZQx:= L4 F 15 43 47 63 ZQb
    have ZRx:= L4 F 43 47 63 111 ZRb
    have ZSx:= L4 F 15 39 47 63 ZSb
    have ZTx:= L4 F 39 47 63 111 ZTb
    have ZUx:= L4 F 15 47 63 111 ZUb
    have ZVx:= L8 F 14 38 47 48 62 110 174 302 ZVb
    have ZWx:= L8 F 14 42 47 48 62 110 174 302 ZWb
    have ZXx:= L4 F 47 63 111 127 ZXb
    have ZYx:= L2 F 281 303 ZYb
    have ZZx:= L3 F 45 47 49 ZZb
    have Zay:= L3 F 41 47 49 Zac
    have Zby:= L3 F 47 49 65 Zbc
    have Zcy:= L3 F 47 49 113 Zcc
    have Zdy:= L3 F 41 45 49 Zdc
    have Zey:= L3 F 45 49 65 Zec
    have Zfy:= L3 F 45 49 113 Zfc
    have Zgy:= L3 F 41 49 65 Zgc
    have Zhy:= L3 F 41 49 113 Zhc
    have Ziy:= L3 F 49 65 113 Zic
    have Zjy:= L5 F 51 58 114 178 306 (fun u0 u1 u2 u3 u4 => Zjc h9 h17 u0 h27 u1 u2 u3 u4)
    have Zky:= L5 F 51 52 58 114 306 (fun u0 u1 u2 u3 u4 => Zkc h9 h17 u0 u1 h27 u2 u3 u4)
    have Zly:= L2 F 283 307 Zlc
    have Zmy:= L4 F 37 51 53 61 Zmc
    have Zny:= L4 F 21 51 53 61 Znc
    have Zoy:= L4 F 51 53 61 117 Zoc
    have Zpy:= L4 F 21 37 51 53 Zpc
    have Zqy:= L4 F 37 51 53 117 Zqc
    have Zry:= L4 F 21 37 53 61 Zrc
    have Zsy:= L4 F 37 53 61 117 Zsc
    have Zty:= L4 F 21 53 61 117 Ztc
    have Zuy:= L4 F 21 53 61 181 Zuc
    have Zvy:= L4 F 53 61 117 181 Zvc
    have Zwy:= L4 F 21 37 53 117 Zwc
    have Zxy:= L4 F 21 53 117 181 Zxc
    have Zyy:= L8 F 20 36 53 56 60 116 180 308 Zyc
    have Zzy:= L8 F 20 36 50 53 60 116 180 308 Zzc
    have ZAy:= L8 F 20 50 53 56 60 116 180 308 ZAc
    have ZBy:= L4 F 53 57 61 65 ZBc
    have ZCy:= L4 F 53 57 117 121 ZCc
    have ZDy:= L4 F 41 53 57 65 ZDc
    have ZEy:= L4 F 25 53 57 65 ZEc
    have ZFy:= L4 F 53 57 65 121 ZFc
    have ZGy:= L4 F 25 41 53 57 ZGc
    have ZHy:= L4 F 41 53 57 121 ZHc
    have ZIy:= L4 F 25 53 57 121 ZIc
    have ZJy:= L4 F 25 41 57 65 ZJc
    have ZKy:= L4 F 41 57 65 121 ZKc
    have ZLy:= L4 F 25 57 65 121 ZLc
    have ZMy:= L4 F 25 57 65 185 ZMc
    have ZNy:= L4 F 57 65 121 185 ZNc
    have ZOy:= L4 F 25 41 57 121 ZOc
    have ZPy:= L4 F 25 57 121 185 ZPc
    have ZQy:= L3 F 59 61 63 ZQc
    have ZRy:= L3 F 59 63 123 ZRc
    have ZSy:= L3 F 51 59 123 ZSc
    have ZTy:= L4 F 53 59 61 65 ZTc
    have ZUy:= L4 F 45 53 61 65 ZUc
    have ZVy:= L4 F 29 53 61 65 ZVc
    have ZWy:= L4 F 53 61 65 125 ZWc
    have ZXy:= L4 F 53 61 65 189 ZXc
    have ZYy:= L4 F 29 45 61 65 ZYc
    have ZZy:= L4 F 45 61 65 125 ZZc
    have Zaz:= L4 F 29 61 65 125 Zad
    have Zbz:= L4 F 61 65 125 189 Zbd
    have Zcz:= L4 F 45 53 61 125 Zcd
    have Zdz:= L4 F 53 61 125 189 Zdd
    have Zez:= L4 F 29 45 61 125 Zed
    have Zfz:= L4 F 45 61 125 189 Zfd
    have Zgz:= L4 F 61 65 189 193 Zgd
    have Zhz:= L4 F 47 59 63 65 Zhd
    have Ziz:= L4 F 59 63 65 127 Zid
    have Zjz:= L4 F 31 47 63 65 Zjd
    have Zkz:= L4 F 47 63 65 127 Zkd
    have Zlz:= L4 F 31 63 65 127 Zld
    have Zmz:= L4 F 63 65 127 191 Zmd
    have Znz:= L4 F 31 47 63 127 Znd
    have Zoz:= L4 F 63 65 191 193 Zod
    have Zpz:= L4 F 57 63 65 193 Zpd
    have Zqz:= L4 F 57 61 65 193 Zqd
    have Zrz:= L4 F 49 57 65 193 Zrd
    have Zsz:= L8 F 32 48 56 60 65 128 192 320 Zsd
    have Ztz:= L8 F 32 48 56 62 65 128 192 320 Ztd
    have Zuz:= L8 F 32 48 60 62 65 128 192 320 Zud
    have Zvz:= L8 F 32 56 60 62 65 128 192 320 Zvd
    have Zwz:= L8 F 48 56 60 62 65 128 192 320 Zwd
    have Zxz:= L8 F 32 48 56 60 62 65 192 320 Zxd
    have Zyz:= L8 F 32 48 56 60 62 65 128 320 Zyd
    have Zzz:= L2 F 273 321 Zzd
    have ZAz:= L2 F 281 321 ZAd
    have ZBz:= L2 F 285 321 ZBd
    have ZCz:= L2 F 297 321 ZCd
    have ZDz:= L2 F 309 321 ZDd
    have ZEz:= L2 F 79 87 (fun u0 u1 => ZHd h35 h36 u0 u1)
    have ZFz:= L2 F 79 103 (fun u0 u1 => ZId h35 h36 u0 u1)
    have ZGz:= L2 F 7 79 (fun u0 u1 => ZJd u0 h35 h36 u1)
    have ZHz:= L2 F 87 103 (fun u0 u1 => ZKd h35 h36 u0 u1)
    have ZIz:= L2 F 7 87 (fun u0 u1 => ZLd u0 h35 h36 u1)
    have ZJz:= L2 F 7 103 (fun u0 u1 => ZMd u0 h35 h36 u1)
    have ZKz:= L5 F 6 78 86 102 326 (fun u0 u1 u2 u3 u4 => ZNd u0 h33 h35 u1 u2 u3 h99 u4)
    have ZLz:= L2 F 259 327 ZOd
    have ZMz:= L3 F 75 79 107 (fun u0 u1 u2 => ZRd u0 h38 u1 u2)
    have ZNz:= L5 F 75 78 90 106 330 (fun u0 u1 u2 u3 u4 => ZSd h5 h33 u0 u1 u2 u3 h101 u4)
    have ZOz:= L2 F 259 331 ZTd
    have ZPz:= L2 F 283 331 ZUd
    have ZQz:= L2 F 93 109 (fun u0 u1 => ZVd h34 h38 u0 u1)
    have ZRz:= L2 F 13 93 (fun u0 u1 => ZWd u0 h34 h38 u1)
    have ZSz:= L2 F 13 109 (fun u0 u1 => ZXd u0 h34 h38 u1)
    have ZTz:= L2 F 109 205 (fun u0 u1 => ZYd h34 h38 u0 u1)
    have ZUz:= L6 F 12 74 92 108 204 332 (fun u0 u1 u2 u3 u4 u5 => ZZd u0 u1 h38 h40 u2 u3 u4 u5)
    have ZVz:= L3 F 93 109 125 (fun u0 u1 u2 => Zae h38 u0 u1 u2)
    have ZWz:= L3 F 15 75 79 (fun u0 u1 u2 => Zbe u0 h35 u1 u2)
    have ZXz:= L3 F 79 95 111 (fun u0 u1 u2 => Zce h35 u0 u1 u2)
    have ZYz:= L3 F 15 79 95 (fun u0 u1 u2 => Zde u0 h35 u1 u2)
    have ZZz:= L3 F 15 79 111 (fun u0 u1 u2 => Zee u0 h35 u1 u2)
    have ZaA:= L7 F 14 74 79 94 110 206 334 (fun u0 u1 u2 u3 u4 u5 u6 => Zfe u0 u1 u2 h40 u3 u4 u5 u6)
    have ZbA:= L4 F 83 90 114 338 (fun u0 u1 u2 u3 => Zhe h9 h33 u0 h42 u1 u2 h105 u3)
    have ZcA:= L3 F 23 83 87 (fun u0 u1 u2 => Zie u0 h35 u1 u2)
    have ZdA:= L3 F 87 95 119 (fun u0 u1 u2 => Zje h35 u0 u1 u2)
    have ZeA:= L3 F 23 87 95 (fun u0 u1 u2 => Zke u0 h35 u1 u2)
    have ZfA:= L3 F 87 95 215 (fun u0 u1 u2 => Zle h35 u0 u1 u2)
    have ZgA:= L4 F 23 87 95 119 Zme
    have ZhA:= L3 F 23 87 119 (fun u0 u1 u2 => Zne u0 h35 u1 u2)
    have ZiA:= L3 F 23 87 215 (fun u0 u1 u2 => Zoe u0 h35 u1 u2)
    have ZjA:= L4 F 23 87 119 215 Zpe
    have ZkA:= L7 F 22 82 87 94 118 214 342 (fun u0 u1 u2 u3 u4 u5 u6 => Zqe u0 u1 u2 h44 u3 u4 u5 u6)
    have ZlA:= L3 F 91 93 95 Zre
    have ZmA:= L3 F 91 93 123 Zse
    have ZnA:= L3 F 83 91 123 Zte
    have ZoA:= L3 F 75 91 123 Zue
    have ZpA:= L3 F 91 93 97 (fun u0 u1 u2 => Zve h38 u0 u1 u2)
    have ZqA:= L4 F 91 93 97 125 Zwe
    have ZrA:= L3 F 93 97 125 (fun u0 u1 u2 => Zxe h38 u0 u1 u2)
    have ZsA:= L3 F 93 97 221 (fun u0 u1 u2 => Zye h38 u0 u1 u2)
    have ZtA:= L3 F 29 93 125 (fun u0 u1 u2 => Zze u0 h38 u1 u2)
    have ZuA:= L3 F 93 125 221 (fun u0 u1 u2 => ZAe h38 u0 u1 u2)
    have ZvA:= L4 F 93 97 125 129 ZBe
    have ZwA:= L4 F 87 91 95 97 ZCe
    have ZxA:= L4 F 79 87 95 97 ZDe
    have ZyA:= L4 F 87 95 97 127 ZEe
    have ZzA:= L4 F 31 87 95 97 ZFe
    have ZAA:= L4 F 87 95 97 223 ZGe
    have ZBA:= L4 F 79 95 97 127 ZHe
    have ZCA:= L4 F 79 95 97 223 ZIe
    have ZDA:= L4 F 31 95 97 127 ZJe
    have ZEA:= L4 F 95 97 127 223 ZKe
    have ZFA:= L4 F 79 87 95 127 ZLe
    have ZGA:= L4 F 87 95 127 223 ZMe
    have ZHA:= L4 F 95 97 223 225 ZNe
    have ZIA:= L4 F 33 93 97 225 ZOe
    have ZJA:= L6 F 32 92 97 128 224 352 (fun u0 u1 u2 u3 u4 u5 => ZPe u0 h40 h44 u1 u2 u3 u4 u5)
    have ZKA:= L6 F 32 94 97 128 224 352 (fun u0 u1 u2 u3 u4 u5 => ZQe u0 h40 h44 u1 u2 u3 u4 u5)
    have ZLA:= L7 F 32 92 94 97 128 224 352 (fun u0 u1 u2 u3 u4 u5 u6 => ZRe u0 h40 u1 u2 u3 u4 u5 u6)
    have ZMA:= L7 F 32 92 94 97 128 224 352 (fun u0 u1 u2 u3 u4 u5 u6 => ZSe u0 h44 u1 u2 u3 u4 u5 u6)
    have ZNA:= L6 F 32 92 94 97 224 352 (fun u0 u1 u2 u3 u4 u5 => ZTe u0 h40 h44 u1 u2 u3 u4 u5)
    have ZOA:= L6 F 92 94 97 128 224 352 (fun u0 u1 u2 u3 u4 u5 => ZUe h40 h44 u0 u1 u2 u3 u4 u5)
    have ZPA:= L6 F 32 92 94 97 128 352 (fun u0 u1 u2 u3 u4 u5 => ZVe u0 h40 h44 u1 u2 u3 u4 u5)
    have ZQA:= L2 F 273 353 ZWe
    have ZRA:= L2 F 281 353 ZXe
    have ZSA:= L2 F 285 353 ZYe
    have ZTA:= L2 F 287 353 ZZe
    have ZUA:= L2 F 297 353 Zaf
    have ZVA:= L2 F 301 353 Zbf
    have ZWA:= L2 F 303 353 Zcf
    have ZXA:= L2 F 309 353 Zdf
    have ZYA:= L2 F 321 353 Zef
    have ZZA:= L2 F 333 353 Zff
    have ZaB:= L2 F 335 353 Zgf
    have ZbB:= L2 F 343 353 Zhf
    have ZcB:= L2 F 107 115 Zif
    have ZdB:= L4 F 102 106 114 354 (fun u0 u1 u2 u3 => Zjf h17 h33 h50 u0 u1 u2 u3)
    have ZeB:= L2 F 259 355 Zkf
    have ZfB:= L2 F 277 355 Zlf
    have ZgB:= L2 F 279 355 Zmf
    have ZhB:= L2 F 283 355 Znf
    have ZiB:= L2 F 293 355 Zof
    have ZjB:= L2 F 307 355 Zpf
    have ZkB:= L2 F 327 355 Zqf
    have ZlB:= L2 F 339 355 Zrf
    have ZmB:= L3 F 103 111 119 Zsf
    have ZnB:= L2 F 103 111 (fun u0 u1 => Ztf h35 u0 u1)
    have ZoB:= L2 F 103 119 (fun u0 u1 => Zuf h35 u0 u1)
    have ZpB:= L3 F 107 109 111 Zvf
    have ZqB:= L3 F 107 109 123 Zwf
    have ZrB:= L3 F 107 111 123 Zxf
    have ZsB:= L3 F 43 107 123 Zyf
    have ZtB:= L3 F 107 109 113 (fun u0 u1 u2 => Zzf h38 u0 u1 u2)
    have ZuB:= L3 F 107 109 125 (fun u0 u1 u2 => ZAf h38 u0 u1 u2)
    have ZvB:= L4 F 45 107 109 125 ZBf
    have ZwB:= L3 F 109 113 125 (fun u0 u1 u2 => ZCf h38 u0 u1 u2)
    have ZxB:= L4 F 45 109 113 125 ZDf
    have ZyB:= L3 F 45 109 113 (fun u0 u1 u2 => ZEf u0 h38 u1 u2)
    have ZzB:= L3 F 109 113 237 (fun u0 u1 u2 => ZFf h38 u0 u1 u2)
    have ZAB:= L3 F 45 109 125 (fun u0 u1 u2 => ZGf u0 h38 u1 u2)
    have ZBB:= L3 F 109 125 237 (fun u0 u1 u2 => ZHf h38 u0 u1 u2)
    have ZCB:= L3 F 45 109 237 (fun u0 u1 u2 => ZIf u0 h38 u1 u2)
    have ZDB:= L4 F 109 113 125 129 ZJf
    have ZEB:= L4 F 109 113 237 241 ZKf
    have ZFB:= L4 F 107 111 113 127 ZLf
    have ZGB:= L4 F 47 107 111 113 ZMf
    have ZHB:= L4 F 47 103 111 113 ZNf
    have ZIB:= L4 F 79 111 113 127 ZOf
    have ZJB:= L4 F 47 111 113 127 ZPf
    have ZKB:= L4 F 111 113 127 239 ZQf
    have ZLB:= L4 F 47 79 111 113 ZRf
    have ZMB:= L4 F 79 111 113 239 ZSf
    have ZNB:= L4 F 47 111 113 239 ZTf
    have ZOB:= L4 F 79 107 111 127 ZUf
    have ZPB:= L4 F 47 103 111 127 ZVf
    have ZQB:= L4 F 47 79 111 127 ZWf
    have ZRB:= L4 F 47 111 127 239 ZXf
    have ZSB:= L4 F 111 113 127 129 ZYf
    have ZTB:= L4 F 111 113 239 241 ZZf
    have ZUB:= L6 F 48 108 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 => Zag u0 h40 h52 u1 u2 u3 u4 u5)
    have ZVB:= L6 F 48 110 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 => Zbg u0 h40 h52 u1 u2 u3 u4 u5)
    have ZWB:= L7 F 48 108 110 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 u6 => Zcg u0 h40 u1 u2 u3 u4 u5 u6)
    have ZXB:= L6 F 48 108 110 113 240 368 (fun u0 u1 u2 u3 u4 u5 => Zdg u0 h40 h52 u1 u2 u3 u4 u5)
    have ZYB:= L6 F 108 110 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 => Zeg h40 h52 u0 u1 u2 u3 u4 u5)
    have ZZB:= L6 F 48 108 110 113 128 368 (fun u0 u1 u2 u3 u4 u5 => Zfg u0 h40 h52 u1 u2 u3 u4 u5)
    have ZaC:= L2 F 273 369 Zgg
    have ZbC:= L2 F 281 369 Zhg
    have ZcC:= L2 F 285 369 Zig
    have ZdC:= L2 F 297 369 Zjg
    have ZeC:= L2 F 301 369 Zkg
    have ZfC:= L2 F 303 369 Zlg
    have ZgC:= L2 F 309 369 Zmg
    have ZhC:= L2 F 321 369 Zng
    have ZiC:= L2 F 333 369 Zog
    have ZjC:= L2 F 343 369 Zpg
    have ZkC:= L2 F 353 369 Zqg
    have ZlC:= L3 F 115 117 119 Zrg
    have ZmC:= L3 F 115 117 123 Zsg
    have ZnC:= L3 F 51 115 123 Ztg
    have ZoC:= L7 F 50 82 115 116 118 122 370 (fun u0 u1 u2 u3 u4 u5 u6 => Zug u0 u1 u2 u3 u4 u5 h121 u6)
    have ZpC:= L4 F 115 117 119 121 Zvg
    have ZqC:= L4 F 115 117 121 125 Zwg
    have ZrC:= L4 F 53 115 117 121 Zxg
    have ZsC:= L4 F 53 115 117 125 Zyg
    have ZtC:= L4 F 53 117 121 125 Zzg
    have ZuC:= L4 F 117 121 125 245 ZAg
    have ZvC:= L4 F 53 117 121 245 ZBg
    have ZwC:= L4 F 53 117 125 245 ZCg
    have ZxC:= L6 F 52 114 117 124 244 372 (fun u0 u1 u2 u3 u4 u5 => ZDg u0 h42 h50 u1 u2 u3 u4 u5)
    have ZyC:= L6 F 52 114 117 120 244 372 (fun u0 u1 u2 u3 u4 u5 => ZEg u0 h42 h50 u1 u2 u3 u4 u5)
    have ZzC:= L4 F 117 121 125 129 ZFg
    have ZAC:= L2 F 259 373 ZGg
    have ZBC:= L2 F 355 373 ZHg
    have ZCC:= L4 F 115 119 121 127 ZIg
    have ZDC:= L4 F 87 115 119 121 ZJg
    have ZEC:= L4 F 103 119 121 127 ZKg
    have ZFC:= L4 F 87 119 121 127 ZLg
    have ZGC:= L4 F 119 121 127 247 ZMg
    have ZHC:= L4 F 87 103 119 121 ZNg
    have ZIC:= L4 F 87 119 121 247 ZOg
    have ZJC:= L4 F 87 103 119 127 ZPg
    have ZKC:= L7 F 86 102 114 119 126 246 374 (fun u0 u1 u2 u3 u4 u5 u6 => ZQg h27 u0 u1 u2 u3 u4 u5 u6)
    have ZLC:= L4 F 119 121 247 249 ZRg
    have ZMC:= L2 F 259 375 ZSg
    have ZNC:= L2 F 283 375 ZTg
    have ZOC:= L2 F 373 375 ZUg
    have ZPC:= L4 F 57 117 119 121 ZVg
    have ZQC:= L4 F 57 117 121 249 ZWg
    have ZRC:= L6 F 56 116 121 128 248 376 (fun u0 u1 u2 u3 u4 u5 => ZXg u0 h44 h52 u1 u2 u3 u4 u5)
    have ZSC:= L6 F 56 118 121 128 248 376 (fun u0 u1 u2 u3 u4 u5 => ZYg u0 h44 h52 u1 u2 u3 u4 u5)
    have ZTC:= L6 F 56 116 118 121 248 376 (fun u0 u1 u2 u3 u4 u5 => ZZg u0 h44 h52 u1 u2 u3 u4 u5)
    have ZUC:= L7 F 56 116 118 121 128 248 376 (fun u0 u1 u2 u3 u4 u5 u6 => Zah u0 h44 u1 u2 u3 u4 u5 u6)
    have ZVC:= L7 F 56 116 118 121 128 248 376 (fun u0 u1 u2 u3 u4 u5 u6 => Zbh u0 h52 u1 u2 u3 u4 u5 u6)
    have ZWC:= L6 F 116 118 121 128 248 376 (fun u0 u1 u2 u3 u4 u5 => Zch h44 h52 u0 u1 u2 u3 u4 u5)
    have ZXC:= L6 F 56 116 118 121 128 376 (fun u0 u1 u2 u3 u4 u5 => Zdh u0 h44 h52 u1 u2 u3 u4 u5)
    have ZYC:= L2 F 273 377 Zeh
    have ZZC:= L2 F 281 377 Zfh
    have ZaD:= L2 F 285 377 Zgh
    have ZbD:= L2 F 297 377 Zhh
    have ZcD:= L2 F 303 377 Zih
    have ZdD:= L2 F 309 377 Zjh
    have ZeD:= L2 F 321 377 Zkh
    have ZfD:= L2 F 353 377 Zlh
    have ZgD:= L2 F 369 377 Zmh
    have ZhD:= L2 F 371 377 Znh
    have ZiD:= L4 F 115 123 125 127 Zoh
    have ZjD:= L4 F 107 123 125 127 Zph
    have ZkD:= L4 F 91 123 125 127 Zqh
    have ZlD:= L4 F 59 123 125 127 Zrh
    have ZmD:= L4 F 123 125 127 251 Zsh
    have ZnD:= L4 F 59 107 123 125 Zth
    have ZoD:= L4 F 107 123 127 251 Zuh
    have ZpD:= L8 F 58 90 106 114 123 126 250 378 Zvh
    have ZqD:= L8 F 58 90 106 114 123 124 250 378 Zwh
    have ZrD:= L2 F 283 379 Zxh
    have ZsD:= L2 F 307 379 Zyh
    have ZtD:= L2 F 355 379 Zzh
    have ZuD:= L4 F 109 117 123 125 ZAh
    have ZvD:= L4 F 61 117 123 125 ZBh
    have ZwD:= L4 F 61 93 117 125 ZCh
    have ZxD:= L4 F 93 117 125 253 ZDh
    have ZyD:= L8 F 60 92 108 116 125 128 252 380 ZEh
    have ZzD:= L8 F 60 92 108 122 125 128 252 380 ZFh
    have ZAD:= L8 F 60 92 116 122 125 128 252 380 ZGh
    have ZBD:= L8 F 60 108 116 122 125 128 252 380 ZHh
    have ZCD:= L8 F 92 108 116 122 125 128 252 380 ZIh
    have ZDD:= L2 F 281 381 ZJh
    have ZED:= L2 F 297 381 ZKh
    have ZFD:= L2 F 301 381 ZLh
    have ZGD:= L2 F 309 381 ZMh
    have ZHD:= L2 F 321 381 ZNh
    have ZID:= L2 F 353 381 ZOh
    have ZJD:= L2 F 369 381 ZPh
    have ZKD:= L2 F 377 381 ZQh
    have ZLD:= L4 F 111 119 123 127 ZRh
    have ZMD:= L4 F 95 119 123 127 ZSh
    have ZND:= L4 F 63 119 123 127 ZTh
    have ZOD:= L4 F 63 95 123 127 ZUh
    have ZPD:= L4 F 111 119 127 255 ZVh
    have ZQD:= L4 F 63 95 119 127 ZWh
    have ZRD:= L4 F 63 119 127 255 ZXh
    have ZSD:= L8 F 62 94 110 118 127 128 254 382 ZYh
    have ZTD:= L8 F 62 94 110 122 127 128 254 382 ZZh
    have ZUD:= L8 F 62 94 118 122 127 128 254 382 Zai
    have ZVD:= L8 F 62 110 118 122 127 128 254 382 Zbi
    have ZWD:= L8 F 94 110 118 122 127 128 254 382 Zci
    have ZXD:= L2 F 281 383 Zdi
    have ZYD:= L2 F 321 383 Zei
    have ZZD:= L2 F 353 383 Zfi
    have ZaE:= L2 F 369 383 Zgi
    have ZbE:= L2 F 377 383 Zhi
    have ZcE:= L4 F 121 125 127 129 Zii
    have ZdE:= L4 F 113 125 127 129 Zji
    have ZeE:= L4 F 97 125 127 129 Zki
    have ZfE:= L4 F 65 125 127 129 Zli
    have ZgE:= L4 F 113 121 127 129 Zmi
    have ZhE:= L4 F 97 121 127 129 Zni
    have ZiE:= L4 F 65 121 127 129 Zoi
    have ZjE:= L4 F 97 113 127 129 Zpi
    have ZkE:= L4 F 65 113 127 129 Zqi
    have ZlE:= L4 F 65 97 127 129 Zri
    have ZmE:= L4 F 113 121 125 129 Zsi
    have ZnE:= L4 F 97 121 125 129 Zti
    have ZoE:= L4 F 65 121 125 129 Zui
    have ZpE:= L4 F 97 113 125 129 Zvi
    have ZqE:= L4 F 65 113 125 129 Zwi
    have ZrE:= L4 F 65 97 125 129 Zxi
    have ZsE:= L4 F 97 113 121 129 Zyi
    have ZtE:= L4 F 65 113 121 129 Zzi
    have ZuE:= L4 F 113 121 129 257 ZAi
    have ZvE:= L4 F 65 97 121 129 ZBi
    have ZwE:= L4 F 97 121 129 257 ZCi
    have ZxE:= L4 F 65 97 113 129 ZDi
    have ZyE:= L4 F 97 113 129 257 ZEi
    have ZzE:= L3 F 137 153 169 ZHi
    have ZAE:= L3 F 137 152 168 (fun u0 u1 u2 => ZIi h4 h66 h67 u0 u1 u2 h100)
    have ZBE:= L3 F 141 157 173 ZJi
    have ZCE:= L5 F 12 141 156 172 204 (fun u0 u1 u2 u3 u4 => ZKi u0 h66 h69 u1 u2 u3 u4)
    have ZDE:= L3 F 143 159 175 ZLi
    have ZEE:= L3 F 143 159 207 ZMi
    have ZFE:= L3 F 143 175 207 ZNi
    have ZGE:= L5 F 14 143 158 174 206 (fun u0 u1 u2 u3 u4 => ZOi u0 h67 h69 u1 u2 u3 u4)
    have ZHE:= L2 F 141 143 ZPi
    have ZIE:= L2 F 137 143 ZQi
    have ZJE:= L2 F 143 161 ZRi
    have ZKE:= L2 F 143 177 ZSi
    have ZLE:= L2 F 143 209 ZTi
    have ZME:= L2 F 137 141 ZUi
    have ZNE:= L2 F 141 161 ZVi
    have ZOE:= L2 F 141 209 ZWi
    have ZPE:= L2 F 137 161 ZXi
    have ZQE:= L2 F 137 177 ZYi
    have ZRE:= L2 F 137 209 ZZi
    have ZSE:= L2 F 161 177 Zaj
    have ZTE:= L2 F 161 209 Zbj
    have ZUE:= L2 F 177 209 Zcj
    have ZVE:= L6 F 136 140 142 160 176 208 Zdj
    have ZWE:= L3 F 149 153 157 (fun u0 u1 u2 => Zej u0 u1 u2 h106)
    have ZXE:= L3 F 149 153 181 (fun u0 u1 u2 => Zfj u0 u1 u2 h106)
    have ZYE:= L3 F 21 149 153 (fun u0 u1 u2 => Zgj u0 u1 u2 h106)
    have ZZE:= L3 F 149 157 181 (fun u0 u1 u2 => Zhj u0 u1 u2 h106)
    have ZaF:= L3 F 21 149 181 (fun u0 u1 u2 => Zij u0 u1 u2 h106)
    have ZbF:= L5 F 20 149 152 156 180 (fun u0 u1 u2 u3 u4 => Zjj u0 h66 h73 u1 u2 u3 u4)
    have ZcF:= L3 F 149 153 217 (fun u0 u1 u2 => Zkj u0 u1 h106 u2)
    have ZdF:= L3 F 149 181 245 (fun u0 u1 u2 => Zlj u0 u1 h106 u2)
    have ZeF:= L3 F 151 153 159 (fun u0 u1 u2 => Zmj u0 u1 u2 h91)
    have ZfF:= L4 F 151 153 159 215 Znj
    have ZgF:= L3 F 151 153 215 (fun u0 u1 u2 => Zoj u0 u1 h91 u2)
    have ZhF:= L3 F 23 151 153 (fun u0 u1 u2 => Zpj u0 u1 u2 h91)
    have ZiF:= L3 F 151 159 215 (fun u0 u1 u2 => Zqj u0 u1 h91 u2)
    have ZjF:= L3 F 23 151 159 (fun u0 u1 u2 => Zrj u0 u1 u2 h91)
    have ZkF:= L3 F 23 151 215 (fun u0 u1 u2 => Zsj u0 u1 h91 u2)
    have ZlF:= L5 F 22 151 152 158 214 (fun u0 u1 u2 u3 u4 => Ztj u0 h67 h73 u1 u2 u3 u4)
    have ZmF:= L3 F 151 153 185 (fun u0 u1 u2 => Zuj u0 u1 h91 u2)
    have ZnF:= L4 F 149 151 153 185 Zvj
    have ZoF:= L4 F 25 149 151 153 Zwj
    have ZpF:= L4 F 151 153 161 217 Zxj
    have ZqF:= L4 F 25 151 153 217 Zyj
    have ZrF:= L4 F 25 149 153 185 Zzj
    have ZsF:= L7 F 24 136 148 153 160 184 216 ZAj
    have ZtF:= L7 F 24 136 150 153 160 184 216 ZBj
    have ZuF:= L7 F 24 136 148 150 153 184 216 ZCj
    have ZvF:= L7 F 24 148 150 153 160 184 216 ZDj
    have ZwF:= L7 F 24 136 148 150 153 160 216 ZEj
    have ZxF:= L7 F 24 136 148 150 153 160 184 ZFj
    have ZyF:= L7 F 136 148 150 153 160 184 216 ZGj
    have ZzF:= L2 F 157 187 ZHj
    have ZAF:= L2 F 157 219 ZIj
    have ZBF:= L2 F 159 187 ZJj
    have ZCF:= L2 F 187 219 ZKj
    have ZDF:= L4 F 156 158 186 218 (fun u0 u1 u2 u3 => ZLj h69 h73 u0 u1 u2 u3)
    have ZEF:= L3 F 149 157 161 ZMj
    have ZFF:= L3 F 141 149 157 ZNj
    have ZGF:= L3 F 149 157 189 ZOj
    have ZHF:= L3 F 149 157 221 ZPj
    have ZIF:= L3 F 157 189 221 ZQj
    have ZJF:= L7 F 28 140 148 157 160 188 220 ZRj
    have ZKF:= L3 F 151 159 223 ZSj
    have ZLF:= L3 F 143 159 191 ZTj
    have ZMF:= L3 F 143 159 223 ZUj
    have ZNF:= L3 F 159 191 223 ZVj
    have ZOF:= L7 F 30 142 150 159 160 190 222 ZWj
    have ZPF:= L3 F 153 159 161 ZXj
    have ZQF:= L3 F 159 161 193 ZYj
    have ZRF:= L3 F 159 161 225 ZZj
    have ZSF:= L3 F 153 157 161 Zak
    have ZTF:= L3 F 157 161 193 Zbk
    have ZUF:= L3 F 157 161 225 Zck
    have ZVF:= L3 F 153 161 193 Zdk
    have ZWF:= L3 F 153 161 225 Zek
    have ZXF:= L3 F 161 193 225 Zfk
    have ZYF:= L4 F 165 169 173 181 Zgk
    have ZZF:= L4 F 37 165 169 173 Zhk
    have ZaG:= L4 F 37 165 169 181 Zik
    have ZbG:= L4 F 37 165 173 181 Zjk
    have ZcG:= L4 F 36 165 172 180 (fun u0 u1 u2 u3 => Zkk u0 h66 h81 u1 u2 u3 h114)
    have ZdG:= L4 F 36 165 168 180 (fun u0 u1 u2 u3 => Zlk u0 h66 h81 u1 u2 u3 h114)
    have ZeG:= L3 F 167 169 175 (fun u0 u1 u2 => Zmk u0 u1 u2 h91)
    have ZfG:= L3 F 39 167 169 (fun u0 u1 u2 => Znk u0 u1 u2 h91)
    have ZgG:= L3 F 39 167 175 (fun u0 u1 u2 => Zok u0 u1 u2 h91)
    have ZhG:= L4 F 38 167 168 174 (fun u0 u1 u2 u3 => Zpk u0 h67 h81 u1 u2 u3 h115)
    have ZiG:= L4 F 165 167 169 233 Zqk
    have ZjG:= L4 F 41 165 167 169 Zrk
    have ZkG:= L7 F 40 136 164 169 176 184 232 Zsk
    have ZlG:= L7 F 40 136 166 169 176 184 232 Ztk
    have ZmG:= L7 F 40 164 166 169 176 184 232 Zuk
    have ZnG:= L7 F 40 136 164 166 169 176 184 Zvk
    have ZoG:= L7 F 136 164 166 169 176 184 232 Zwk
    have ZpG:= L4 F 171 173 175 187 Zxk
    have ZqG:= L4 F 43 171 173 187 Zyk
    have ZrG:= L4 F 42 171 174 186 (fun u0 u1 u2 u3 => Zzk u0 h69 h81 u1 u2 u3 h117)
    have ZsG:= L4 F 171 172 174 186 (fun u0 u1 u2 u3 => ZAk h69 h81 u0 u1 u2 u3 h117)
    have ZtG:= L4 F 165 171 173 189 ZBk
    have ZuG:= L7 F 44 140 164 173 176 188 236 ZCk
    have ZvG:= L7 F 44 140 170 173 176 188 236 ZDk
    have ZwG:= L7 F 44 140 164 170 173 176 236 ZEk
    have ZxG:= L7 F 140 164 170 173 176 188 236 ZFk
    have ZyG:= L7 F 46 142 166 175 176 190 238 ZGk
    have ZzG:= L7 F 46 142 170 175 176 190 238 ZHk
    have ZAG:= L7 F 46 142 166 170 175 176 190 ZIk
    have ZBG:= L3 F 169 175 177 ZJk
    have ZCG:= L3 F 175 177 193 ZKk
    have ZDG:= L3 F 175 177 241 ZLk
    have ZEG:= L3 F 169 173 177 ZMk
    have ZFG:= L3 F 173 177 193 ZNk
    have ZGG:= L3 F 173 177 241 ZOk
    have ZHG:= L3 F 169 177 193 ZPk
    have ZIG:= L3 F 169 177 241 ZQk
    have ZJG:= L3 F 177 193 241 ZRk
    have ZKG:= L3 F 179 181 187 (fun u0 u1 u2 => ZSk u0 u1 h91 u2)
    have ZLG:= L3 F 51 179 181 (fun u0 u1 u2 => ZTk u0 u1 u2 h91)
    have ZMG:= L3 F 51 179 187 (fun u0 u1 u2 => ZUk u0 u1 h91 u2)
    have ZNG:= L4 F 50 179 180 186 (fun u0 u1 u2 u3 => ZVk u0 h73 h81 u1 u2 u3 h121)
    have ZOG:= L3 F 179 181 185 (fun u0 u1 u2 => ZWk u0 u1 h91 u2)
    have ZPG:= L4 F 179 181 187 189 ZXk
    have ZQG:= L4 F 149 179 181 189 ZYk
    have ZRG:= L4 F 179 181 189 245 ZZk
    have ZSG:= L4 F 149 165 179 181 Zal
    have ZTG:= L4 F 165 179 181 245 Zbl
    have ZUG:= L4 F 53 149 181 185 Zcl
    have ZVG:= L4 F 53 181 185 245 Zdl
    have ZWG:= L4 F 149 165 181 189 Zel
    have ZXG:= L4 F 165 181 189 245 Zfl
    have ZYG:= L4 F 53 181 189 245 Zgl
    have ZZG:= L7 F 52 148 164 181 184 188 244 Zhl
    have ZaH:= L7 F 52 148 164 178 181 184 244 Zil
    have ZbH:= L7 F 52 148 178 181 184 188 244 Zjl
    have ZcH:= L7 F 52 164 178 181 184 188 244 Zkl
    have ZdH:= L7 F 52 148 164 178 181 184 188 Zll
    have ZeH:= L4 F 181 185 189 193 Zml
    have ZfH:= L3 F 167 185 247 (fun u0 u1 u2 => Znl u0 h91 u1 u2)
    have ZgH:= L3 F 167 179 191 (fun u0 u1 u2 => Zol u0 u1 h91 u2)
    have ZhH:= L3 F 151 179 191 (fun u0 u1 u2 => Zpl u0 u1 h91 u2)
    have ZiH:= L3 F 151 167 179 (fun u0 u1 u2 => Zql u0 u1 u2 h91)
    have ZjH:= L3 F 167 179 247 (fun u0 u1 u2 => Zrl u0 u1 h91 u2)
    have ZkH:= L3 F 151 167 191 (fun u0 u1 u2 => Zsl u0 u1 h91 u2)
    have ZlH:= L3 F 167 191 247 (fun u0 u1 u2 => Ztl u0 h91 u1 u2)
    have ZmH:= L3 F 151 191 247 (fun u0 u1 u2 => Zul u0 h91 u1 u2)
    have ZnH:= L3 F 151 167 247 (fun u0 u1 u2 => Zvl u0 u1 h91 u2)
    have ZoH:= L5 F 150 166 178 190 246 (fun u0 u1 u2 u3 u4 => Zwl h27 u0 u1 u2 h91 u3 u4)
    have ZpH:= L5 F 150 166 184 190 246 (fun u0 u1 u2 u3 u4 => Zxl h27 u0 u1 h91 u2 u3 u4)
    have ZqH:= L5 F 150 166 178 184 246 (fun u0 u1 u2 u3 u4 => Zyl h27 u0 u1 u2 h91 u3 u4)
    have ZrH:= L5 F 150 178 184 190 246 (fun u0 u1 u2 u3 u4 => Zzl h27 u0 u1 h91 u2 u3 u4)
    have ZsH:= L5 F 166 178 184 190 246 (fun u0 u1 u2 u3 u4 => ZAl h27 u0 u1 h91 u2 u3 u4)
    have ZtH:= L5 F 150 166 178 184 190 (fun u0 u1 u2 u3 u4 => ZBl h27 u0 u1 u2 h91 u3 u4)
    have ZuH:= L3 F 185 191 193 (fun u0 u1 u2 => ZCl h91 u0 u1 u2)
    have ZvH:= L3 F 181 185 193 (fun u0 u1 u2 => ZDl u0 h91 u1 u2)
    have ZwH:= L3 F 169 181 185 (fun u0 u1 u2 => ZEl u0 u1 h91 u2)
    have ZxH:= L3 F 153 181 185 (fun u0 u1 u2 => ZFl u0 u1 h91 u2)
    have ZyH:= L3 F 181 185 249 (fun u0 u1 u2 => ZGl u0 h91 u1 u2)
    have ZzH:= L3 F 169 185 193 (fun u0 u1 u2 => ZHl u0 h91 u1 u2)
    have ZAH:= L3 F 153 185 193 (fun u0 u1 u2 => ZIl u0 h91 u1 u2)
    have ZBH:= L3 F 185 193 249 (fun u0 u1 u2 => ZJl h91 u0 u1 u2)
    have ZCH:= L3 F 57 185 193 (fun u0 u1 u2 => ZKl u0 h91 u1 u2)
    have ZDH:= L3 F 153 169 185 (fun u0 u1 u2 => ZLl u0 u1 h91 u2)
    have ZEH:= L3 F 169 185 249 (fun u0 u1 u2 => ZMl u0 h91 u1 u2)
    have ZFH:= L3 F 57 169 185 (fun u0 u1 u2 => ZNl u0 u1 h91 u2)
    have ZGH:= L3 F 153 185 249 (fun u0 u1 u2 => ZOl u0 h91 u1 u2)
    have ZHH:= L3 F 57 153 185 (fun u0 u1 u2 => ZPl u0 u1 h91 u2)
    have ZIH:= L3 F 57 185 249 (fun u0 u1 u2 => ZQl u0 h91 u1 u2)
    have ZJH:= L4 F 169 181 185 193 ZRl
    have ZKH:= L4 F 153 181 185 193 ZSl
    have ZLH:= L4 F 181 185 193 249 ZTl
    have ZMH:= L4 F 153 169 181 185 ZUl
    have ZNH:= L4 F 169 181 185 249 ZVl
    have ZOH:= L4 F 153 169 185 193 ZWl
    have ZPH:= L4 F 153 185 193 249 ZXl
    have ZQH:= L3 F 187 189 191 ZYl
    have ZRH:= L3 F 179 187 189 ZZl
    have ZSH:= L3 F 171 187 189 Zam
    have ZTH:= L3 F 187 189 251 Zbm
    have ZUH:= L3 F 187 191 251 Zcm
    have ZVH:= L3 F 171 179 187 Zdm
    have ZWH:= L3 F 171 187 251 Zem
    have ZXH:= L7 F 58 170 178 187 188 190 250 Zfm
    have ZYH:= L4 F 181 187 189 193 Zgm
    have ZZH:= L4 F 173 187 189 193 Zhm
    have ZaI:= L4 F 187 189 193 253 Zim
    have ZbI:= L4 F 173 181 187 189 Zjm
    have ZcI:= L4 F 181 187 189 253 Zkm
    have ZdI:= L4 F 173 187 189 253 Zlm
    have ZeI:= L4 F 173 181 189 193 Zmm
    have ZfI:= L4 F 157 181 189 193 Znm
    have ZgI:= L4 F 181 189 193 253 Zom
    have ZhI:= L4 F 61 181 189 193 Zpm
    have ZiI:= L4 F 157 173 189 193 Zqm
    have ZjI:= L4 F 173 189 193 253 Zrm
    have ZkI:= L4 F 61 173 189 193 Zsm
    have ZlI:= L4 F 157 189 193 253 Ztm
    have ZmI:= L4 F 61 189 193 253 Zum
    have ZnI:= L4 F 157 173 181 189 Zvm
    have ZoI:= L4 F 173 181 189 253 Zwm
    have ZpI:= L4 F 61 181 189 253 Zxm
    have ZqI:= L4 F 157 173 189 253 Zym
    have ZrI:= L7 F 60 156 172 180 186 189 252 Zzm
    have ZsI:= L7 F 60 156 172 186 189 192 252 ZAm
    have ZtI:= L7 F 60 156 180 186 189 192 252 ZBm
    have ZuI:= L3 F 187 191 193 (fun u0 u1 u2 => ZCm h91 u0 u1 u2)
    have ZvI:= L4 F 175 187 191 193 ZDm
    have ZwI:= L4 F 187 191 193 255 ZEm
    have ZxI:= L3 F 175 191 193 (fun u0 u1 u2 => ZFm u0 h91 u1 u2)
    have ZyI:= L3 F 159 191 193 (fun u0 u1 u2 => ZGm u0 h91 u1 u2)
    have ZzI:= L3 F 191 193 255 (fun u0 u1 u2 => ZHm h91 u0 u1 u2)
    have ZAI:= L3 F 63 191 193 (fun u0 u1 u2 => ZIm u0 h91 u1 u2)
    have ZBI:= L4 F 159 175 191 193 ZJm
    have ZCI:= L4 F 175 191 193 255 ZKm
    have ZDI:= L4 F 159 191 193 255 ZLm
    have ZEI:= L3 F 175 187 191 (fun u0 u1 u2 => ZMm u0 h91 u1 u2)
    have ZFI:= L3 F 187 191 255 (fun u0 u1 u2 => ZNm h91 u0 u1 u2)
    have ZGI:= L3 F 175 191 255 (fun u0 u1 u2 => ZOm u0 h91 u1 u2)
    have ZHI:= L3 F 63 175 191 (fun u0 u1 u2 => ZPm u0 u1 h91 u2)
    have ZII:= L3 F 159 191 255 (fun u0 u1 u2 => ZQm u0 h91 u1 u2)
    have ZJI:= L3 F 63 191 255 (fun u0 u1 u2 => ZRm u0 h91 u1 u2)
    have ZKI:= L4 F 191 193 255 257 ZSm
    have ZLI:= L4 F 161 189 191 193 ZTm
    have ZMI:= L4 F 189 191 193 257 ZUm
    have ZNI:= L4 F 65 189 191 193 ZVm
    have ZOI:= L4 F 161 191 193 257 ZWm
    have ZPI:= L4 F 65 185 189 193 ZXm
    have ZQI:= L4 F 161 189 193 257 ZYm
    have ZRI:= L4 F 65 185 193 257 ZZm
    have ZSI:= L7 F 64 160 176 184 188 193 256 Zan
    have ZTI:= L7 F 64 160 176 184 190 193 256 Zbn
    have ZUI:= L7 F 64 160 176 188 190 193 256 Zcn
    have ZVI:= L7 F 64 160 184 188 190 193 256 Zdn
    have ZWI:= L7 F 64 176 184 188 190 193 256 Zen
    have ZXI:= L7 F 64 160 176 184 188 190 193 Zfn
    have ZYI:= L7 F 160 176 184 188 190 193 256 Zgn
    have ZZI:= L4 F 141 205 221 237 Zmn
    have ZaJ:= L5 F 78 142 207 222 238 (fun u0 u1 u2 u3 u4 => Znn u0 u1 h99 h101 u2 u3 u4)
    have ZbJ:= L6 F 78 142 207 208 222 238 (fun u0 u1 u2 u3 u4 u5 => Zon u0 u1 h99 u2 u3 u4 u5)
    have ZcJ:= L6 F 78 142 207 208 222 238 (fun u0 u1 u2 u3 u4 u5 => Zpn u0 u1 h101 u2 u3 u4 u5)
    have ZdJ:= L5 F 78 142 207 208 238 (fun u0 u1 u2 u3 u4 => Zqn u0 u1 h99 h101 u2 u3 u4)
    have ZeJ:= L5 F 78 142 207 208 222 (fun u0 u1 u2 u3 u4 => Zrn u0 u1 h99 h101 u2 u3 u4)
    have ZfJ:= L5 F 78 207 208 222 238 (fun u0 u1 u2 u3 u4 => Zsn u0 h99 h101 u1 u2 u3 u4)
    have ZgJ:= L4 F 207 209 239 241 Ztn
    have ZhJ:= L4 F 207 223 239 255 Zun
    have ZiJ:= L3 F 205 207 209 Zvn
    have ZjJ:= L3 F 207 209 225 Zwn
    have ZkJ:= L3 F 207 209 241 Zxn
    have ZlJ:= L3 F 205 209 241 Zyn
    have ZmJ:= L3 F 209 225 241 Zzn
    have ZnJ:= L3 F 217 221 245 (fun u0 u1 u2 => ZAn h106 u0 u1 u2)
    have ZoJ:= L3 F 149 217 221 (fun u0 u1 u2 => ZBn u0 h106 u1 u2)
    have ZpJ:= L3 F 149 217 245 (fun u0 u1 u2 => ZCn u0 h106 u1 u2)
    have ZqJ:= L3 F 149 221 245 (fun u0 u1 u2 => ZDn u0 h106 u1 u2)
    have ZrJ:= L3 F 148 220 244 (fun u0 u1 u2 => ZEn h42 u0 h98 h105 h106 u1 u2)
    have ZsJ:= L3 F 148 216 244 (fun u0 u1 u2 => ZFn h42 u0 h98 h105 h106 u1 u2)
    have ZtJ:= L3 F 148 216 220 (fun u0 u1 u2 => ZGn h42 u0 h98 h105 h106 u1 u2)
    have ZuJ:= L3 F 216 220 244 (fun u0 u1 u2 => ZHn h42 h98 h105 h106 u0 u1 u2)
    have ZvJ:= L3 F 217 221 225 (fun u0 u1 u2 => ZIn h106 u0 u1 u2)
    have ZwJ:= L3 F 217 245 249 (fun u0 u1 u2 => ZJn h106 u0 u1 u2)
    have ZxJ:= L3 F 221 245 253 (fun u0 u1 u2 => ZKn h106 u0 u1 u2)
    have ZyJ:= L4 F 215 217 223 247 ZLn
    have ZzJ:= L4 F 151 215 217 223 ZMn
    have ZAJ:= L4 F 87 215 217 223 ZNn
    have ZBJ:= L4 F 87 215 217 247 ZOn
    have ZCJ:= L4 F 87 151 215 217 ZPn
    have ZDJ:= L5 F 86 150 215 222 246 (fun u0 u1 u2 u3 u4 => ZQn u0 u1 h99 h105 u2 u3 u4)
    have ZEJ:= L5 F 86 150 215 216 246 (fun u0 u1 u2 u3 u4 => ZRn u0 u1 h99 h105 u2 u3 u4)
    have ZFJ:= L5 F 86 150 215 216 222 (fun u0 u1 u2 u3 u4 => ZSn u0 u1 h99 h105 u2 u3 u4)
    have ZGJ:= L5 F 86 215 216 222 246 (fun u0 u1 u2 u3 u4 => ZTn u0 h99 h105 u1 u2 u3 u4)
    have ZHJ:= L4 F 215 223 247 255 ZUn
    have ZIJ:= L3 F 215 217 225 (fun u0 u1 u2 => ZVn h106 u0 u1 u2)
    have ZJJ:= L3 F 215 217 249 (fun u0 u1 u2 => ZWn h106 u0 u1 u2)
    have ZKJ:= L3 F 153 215 217 (fun u0 u1 u2 => ZXn u0 h106 u1 u2)
    have ZLJ:= L3 F 217 225 249 (fun u0 u1 u2 => ZYn h106 u0 u1 u2)
    have ZMJ:= L3 F 153 217 225 (fun u0 u1 u2 => ZZn u0 h106 u1 u2)
    have ZNJ:= L3 F 153 217 249 (fun u0 u1 u2 => Zao u0 h106 u1 u2)
    have ZOJ:= L4 F 153 217 225 249 Zbo
    have ZPJ:= L5 F 152 214 217 224 248 (fun u0 u1 u2 u3 u4 => Zco h44 u0 h100 u1 u2 u3 u4)
    have ZQJ:= L3 F 219 221 223 Zdo
    have ZRJ:= L3 F 219 221 251 Zeo
    have ZSJ:= L3 F 219 223 251 Zfo
    have ZTJ:= L5 F 90 219 220 222 250 (fun u0 u1 u2 u3 u4 => Zgo u0 h101 h105 u1 u2 u3 u4)
    have ZUJ:= L3 F 219 221 225 (fun u0 u1 u2 => Zho h106 u0 u1 u2)
    have ZVJ:= L3 F 205 219 221 (fun u0 u1 u2 => Zio u0 h106 u1 u2)
    have ZWJ:= L3 F 219 221 253 (fun u0 u1 u2 => Zjo h106 u0 u1 u2)
    have ZXJ:= L3 F 205 221 225 (fun u0 u1 u2 => Zko u0 h106 u1 u2)
    have ZYJ:= L3 F 221 225 253 (fun u0 u1 u2 => Zlo h106 u0 u1 u2)
    have ZZJ:= L3 F 157 221 225 (fun u0 u1 u2 => Zmo u0 h106 u1 u2)
    have ZaK:= L3 F 93 221 225 (fun u0 u1 u2 => Zno u0 h106 u1 u2)
    have ZbK:= L3 F 205 221 253 (fun u0 u1 u2 => Zoo u0 h106 u1 u2)
    have ZcK:= L3 F 157 205 221 (fun u0 u1 u2 => Zpo u0 u1 h106 u2)
    have ZdK:= L3 F 157 221 253 (fun u0 u1 u2 => Zqo u0 h106 u1 u2)
    have ZeK:= L7 F 92 156 204 218 221 224 252 Zro
    have ZfK:= L4 F 215 219 223 225 Zso
    have ZgK:= L4 F 207 219 223 225 Zto
    have ZhK:= L4 F 219 223 225 255 Zuo
    have ZiK:= L4 F 207 215 223 225 Zvo
    have ZjK:= L4 F 215 223 225 255 Zwo
    have ZkK:= L4 F 159 215 223 225 Zxo
    have ZlK:= L4 F 207 223 225 255 Zyo
    have ZmK:= L4 F 159 207 223 225 Zzo
    have ZnK:= L4 F 95 207 223 225 ZAo
    have ZoK:= L4 F 159 223 225 255 ZBo
    have ZpK:= L4 F 95 223 225 255 ZCo
    have ZqK:= L4 F 207 215 219 223 ZDo
    have ZrK:= L4 F 215 219 223 255 ZEo
    have ZsK:= L4 F 95 215 219 223 ZFo
    have ZtK:= L4 F 207 219 223 255 ZGo
    have ZuK:= L4 F 207 215 223 255 ZHo
    have ZvK:= L4 F 159 215 223 255 ZIo
    have ZwK:= L4 F 95 215 223 255 ZJo
    have ZxK:= L4 F 159 207 223 255 ZKo
    have ZyK:= L4 F 95 207 223 255 ZLo
    have ZzK:= L7 F 94 158 206 214 218 223 254 ZMo
    have ZAK:= L7 F 94 158 206 214 223 224 254 ZNo
    have ZBK:= L7 F 94 158 214 218 223 224 254 ZOo
    have ZCK:= L7 F 94 158 206 214 218 223 224 ZPo
    have ZDK:= L4 F 221 223 225 257 ZQo
    have ZEK:= L4 F 161 221 223 225 ZRo
    have ZFK:= L4 F 97 221 223 225 ZSo
    have ZGK:= L4 F 97 217 223 225 ZTo
    have ZHK:= L4 F 161 221 225 257 ZUo
    have ZIK:= L4 F 97 221 225 257 ZVo
    have ZJK:= L4 F 97 161 221 225 ZWo
    have ZKK:= L7 F 96 160 208 216 220 225 256 ZXo
    have ZLK:= L7 F 96 160 208 216 222 225 256 ZYo
    have ZMK:= L7 F 96 160 208 220 222 225 256 ZZo
    have ZNK:= L7 F 96 160 216 220 222 225 256 Zap
    have ZOK:= L7 F 96 160 208 216 220 222 225 Zbp
    have ZPK:= L7 F 96 208 216 220 222 225 256 Zcp
    have ZQK:= L7 F 160 208 216 220 222 225 256 Zdp
    have ZRK:= L4 F 169 233 241 249 Zip
    have ZSK:= L3 F 168 233 248 (fun u0 u1 u2 => Zjp h52 u0 h100 h114 h115 u1 u2)
    have ZTK:= L3 F 168 233 240 (fun u0 u1 u2 => Zkp h52 u0 h100 h114 h115 u1 u2)
    have ZUK:= L3 F 233 240 248 (fun u0 u1 u2 => Zlp h52 h100 h114 h115 u0 u1 u2)
    have ZVK:= L4 F 233 241 249 257 Zmp
    have ZWK:= L4 F 173 237 241 253 Znp
    have ZXK:= L4 F 109 237 241 253 Zop
    have ZYK:= L4 F 173 205 237 241 Zpp
    have ZZK:= L4 F 109 173 237 253 Zqp
    have ZaL:= L5 F 108 172 204 237 252 (fun u0 u1 u2 u3 u4 => Zrp u0 u1 u2 h114 h117 u3 u4)
    have ZbL:= L5 F 108 204 237 240 252 (fun u0 u1 u2 u3 u4 => Zsp u0 u1 h114 h117 u2 u3 u4)
    have ZcL:= L4 F 237 241 253 257 Ztp
    have ZdL:= L4 F 207 239 241 255 Zup
    have ZeL:= L4 F 175 239 241 255 Zvp
    have ZfL:= L4 F 111 239 241 255 Zwp
    have ZgL:= L4 F 175 207 239 241 Zxp
    have ZhL:= L4 F 111 207 239 241 Zyp
    have ZiL:= L4 F 111 175 239 241 Zzp
    have ZjL:= L4 F 175 207 239 255 ZAp
    have ZkL:= L4 F 111 207 239 255 ZBp
    have ZlL:= L4 F 111 175 207 239 ZCp
    have ZmL:= L5 F 110 174 206 239 254 (fun u0 u1 u2 u3 u4 => ZDp u0 u1 u2 h115 h117 u3 u4)
    have ZnL:= L5 F 110 174 239 240 254 (fun u0 u1 u2 u3 u4 => ZEp u0 u1 h115 h117 u2 u3 u4)
    have ZoL:= L4 F 239 241 255 257 ZFp
    have ZpL:= L4 F 233 237 239 241 ZGp
    have ZqL:= L4 F 237 239 241 257 ZHp
    have ZrL:= L4 F 233 239 241 257 ZIp
    have ZsL:= L4 F 113 233 239 241 ZJp
    have ZtL:= L4 F 113 239 241 257 ZKp
    have ZuL:= L4 F 233 237 241 257 ZLp
    have ZvL:= L4 F 113 233 237 241 ZMp
    have ZwL:= L4 F 209 233 241 257 ZNp
    have ZxL:= L4 F 113 233 241 257 ZOp
    have ZyL:= L4 F 113 177 233 241 ZPp
    have ZzL:= L7 F 112 176 208 232 236 241 256 ZQp
    have ZAL:= L7 F 112 176 208 232 238 241 256 ZRp
    have ZBL:= L7 F 112 176 208 236 238 241 256 ZSp
    have ZCL:= L7 F 112 176 208 232 236 238 241 ZTp
    have ZDL:= L7 F 112 176 232 236 238 241 256 ZUp
    have ZEL:= L7 F 176 208 232 236 238 241 256 ZVp
    have ZFL:= L3 F 245 249 253 (fun u0 u1 u2 => ZWp h106 u0 u1 u2)
    have ZGL:= L4 F 181 245 249 253 ZXp
    have ZHL:= L3 F 181 245 249 (fun u0 u1 u2 => ZYp u0 h106 u1 u2)
    have ZIL:= L3 F 117 245 249 (fun u0 u1 u2 => ZZp u0 h106 u1 u2)
    have ZJL:= L3 F 181 245 253 (fun u0 u1 u2 => Zaq u0 h106 u1 u2)
    have ZKL:= L3 F 117 245 253 (fun u0 u1 u2 => Zbq u0 h106 u1 u2)
    have ZLL:= L3 F 117 181 245 (fun u0 u1 u2 => Zcq u0 u1 h106 u2)
    have ZML:= L5 F 116 180 245 248 252 (fun u0 u1 u2 u3 u4 => Zdq u0 u1 h114 h121 u2 u3 u4)
    have ZNL:= L4 F 215 247 249 255 Zeq
    have ZOL:= L3 F 247 249 255 (fun u0 u1 u2 => Zfq h91 u0 u1 u2)
    have ZPL:= L3 F 215 247 249 (fun u0 u1 u2 => Zgq h91 u0 u1 u2)
    have ZQL:= L3 F 119 247 249 (fun u0 u1 u2 => Zhq u0 h91 u1 u2)
    have ZRL:= L3 F 215 247 255 (fun u0 u1 u2 => Ziq h91 u0 u1 u2)
    have ZSL:= L3 F 119 247 255 (fun u0 u1 u2 => Zjq u0 h91 u1 u2)
    have ZTL:= L3 F 119 215 247 (fun u0 u1 u2 => Zkq u0 h91 u1 u2)
    have ZUL:= L5 F 118 214 247 248 254 (fun u0 u1 u2 u3 u4 => Zlq u0 u1 h115 h121 u2 u3 u4)
    have ZVL:= L4 F 233 245 247 249 Zmq
    have ZWL:= L4 F 121 245 247 249 Znq
    have ZXL:= L4 F 217 247 249 257 Zoq
    have ZYL:= L4 F 217 233 247 249 Zpq
    have ZZL:= L4 F 121 233 247 249 Zqq
    have ZaM:= L4 F 233 245 249 257 Zrq
    have ZbM:= L4 F 185 245 249 257 Zsq
    have ZcM:= L4 F 121 245 249 257 Ztq
    have ZdM:= L4 F 185 233 245 249 Zuq
    have ZeM:= L4 F 121 233 245 249 Zvq
    have ZfM:= L4 F 217 233 249 257 Zwq
    have ZgM:= L4 F 185 217 249 257 Zxq
    have ZhM:= L4 F 121 217 249 257 Zyq
    have ZiM:= L4 F 185 217 233 249 Zzq
    have ZjM:= L4 F 121 217 233 249 ZAq
    have ZkM:= L7 F 120 184 216 232 244 249 256 ZBq
    have ZlM:= L7 F 120 184 216 232 246 249 256 ZCq
    have ZmM:= L7 F 120 184 216 232 244 246 249 ZDq
    have ZnM:= L7 F 120 184 216 244 246 249 256 ZEq
    have ZoM:= L7 F 120 184 232 244 246 249 256 ZFq
    have ZpM:= L7 F 184 216 232 244 246 249 256 ZGq
    have ZqM:= L4 F 219 251 253 255 ZHq
    have ZrM:= L4 F 187 251 253 255 ZIq
    have ZsM:= L4 F 123 251 253 255 ZJq
    have ZtM:= L4 F 123 219 251 253 ZKq
    have ZuM:= L4 F 123 187 251 253 ZLq
    have ZvM:= L4 F 123 219 251 255 ZMq
    have ZwM:= L5 F 122 186 218 251 254 (fun u0 u1 u2 u3 u4 => ZNq u0 u1 u2 h117 h121 u3 u4)
    have ZxM:= L5 F 122 186 218 251 252 (fun u0 u1 u2 u3 u4 => ZOq u0 u1 u2 h117 h121 u3 u4)
    have ZyM:= L5 F 122 186 251 252 254 (fun u0 u1 u2 u3 u4 => ZPq u0 u1 h117 h121 u2 u3 u4)
    have ZzM:= L5 F 122 218 251 252 254 (fun u0 u1 u2 u3 u4 => ZQq u0 u1 h117 h121 u2 u3 u4)
    have ZAM:= L4 F 251 253 255 257 ZRq
    have ZBM:= L4 F 189 245 251 253 ZSq
    have ZCM:= L4 F 189 221 251 253 ZTq
    have ZDM:= L4 F 189 221 253 257 ZUq
    have ZEM:= L4 F 125 221 253 257 ZVq
    have ZFM:= L4 F 189 237 245 253 ZWq
    have ZGM:= L4 F 125 221 245 253 ZXq
    have ZHM:= L4 F 125 189 245 253 ZYq
    have ZIM:= L4 F 189 221 237 253 ZZq
    have ZJM:= L4 F 125 189 221 253 Zar
    have ZKM:= L7 F 124 188 220 236 244 253 256 Zbr
    have ZLM:= L7 F 124 188 220 236 250 253 256 Zcr
    have ZMM:= L7 F 124 188 220 244 250 253 256 Zdr
    have ZNM:= L7 F 124 188 236 244 250 253 256 Zer
    have ZOM:= L4 F 127 223 247 255 Zfr
    have ZPM:= L7 F 126 190 222 238 246 255 256 Zgr
    have ZQM:= L7 F 126 190 222 238 250 255 256 Zhr
    have ZRM:= L7 F 126 190 222 246 250 255 256 Zir
    have ZSM:= L7 F 126 190 238 246 250 255 256 Zjr
    have ZTM:= L7 F 190 222 238 246 250 255 256 Zkr
    have ZUM:= L4 F 249 253 255 257 Zlr
    have ZVM:= L4 F 241 253 255 257 Zmr
    have ZWM:= L4 F 225 253 255 257 Znr
    have ZXM:= L4 F 193 253 255 257 Zor
    have ZYM:= L4 F 241 249 255 257 Zpr
    have ZZM:= L4 F 225 249 255 257 Zqr
    have ZaN:= L4 F 193 249 255 257 Zrr
    have ZbN:= L4 F 225 241 255 257 Zsr
    have ZcN:= L4 F 193 241 255 257 Ztr
    have ZdN:= L4 F 193 225 255 257 Zur
    have ZeN:= L4 F 241 249 253 257 Zvr
    have ZfN:= L4 F 193 249 253 257 Zwr
    have ZgN:= L4 F 225 241 253 257 Zxr
    have ZhN:= L4 F 193 241 253 257 Zyr
    have ZiN:= L4 F 129 241 253 257 Zzr
    have ZjN:= L4 F 193 225 253 257 ZAr
    have ZkN:= L4 F 225 241 249 257 ZBr
    have ZlN:= L4 F 193 241 249 257 ZCr
    have ZmN:= L4 F 129 241 249 257 ZDr
    have ZnN:= L4 F 193 225 249 257 ZEr
    have ZoN:= L4 F 129 193 249 257 ZFr
    have ZpN:= L4 F 193 225 241 257 ZGr
    have ZqN:= L4 F 129 225 241 257 ZHr
    have ZrN:= L7 F 128 192 224 248 252 254 257 ZIr
    have ZsN:= L7 F 128 224 240 248 252 254 257 ZJr
    have ZtN:= (show Holds F (2^404 ||| (2^408 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^460 ||| (2^462 ||| (2^470 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 408 (fun u1 => grow (f:=F) 420 (fun u2 => grow (f:=F) 422 (fun u3 => grow (f:=F) 424 (fun u4 => grow (f:=F) 426 (fun u5 => grow (f:=F) 428 (fun u6 => grow (f:=F) 430 (fun u7 => grow (f:=F) 434 (fun u8 => grow (f:=F) 436 (fun u9 => grow (f:=F) 440 (fun u10 => grow (f:=F) 444 (fun u11 => grow (f:=F) 446 (fun u12 => grow (f:=F) 448 (fun u13 => grow (f:=F) 460 (fun u14 => grow (f:=F) 462 (fun u15 => grow (f:=F) 470 (fun u16 => grow (f:=F) 476 (fun u17 => grow (f:=F) 478 (fun u18 => grow (f:=F) 480 (fun u19 => grow (f:=F) 492 (fun u20 => grow (f:=F) 494 (fun u21 => grow (f:=F) 496 (fun u22 => grow (f:=F) 500 (fun u23 => grow (f:=F) 502 (fun u24 => grow (f:=F) 504 (fun u25 => grow (f:=F) 506 (fun u26 => grow (f:=F) 508 (fun u27 => grow (f:=F) 510 (fun u28 => grow (f:=F) 512 (fun u29 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 => ZKr u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 h219 u10 u11 u12 u13 h226 h227 h228 h229 u14 u15 h233 h234 u16 h236 u17 u18 u19 h244 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29))))))))))))))))))))))))))))))))
    have ZuN:= (show Holds F (2^404 ||| (2^406 ||| (2^408 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^460 ||| (2^462 ||| (2^470 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 408 (fun u2 => grow (f:=F) 420 (fun u3 => grow (f:=F) 422 (fun u4 => grow (f:=F) 424 (fun u5 => grow (f:=F) 428 (fun u6 => grow (f:=F) 430 (fun u7 => grow (f:=F) 434 (fun u8 => grow (f:=F) 436 (fun u9 => grow (f:=F) 440 (fun u10 => grow (f:=F) 444 (fun u11 => grow (f:=F) 446 (fun u12 => grow (f:=F) 448 (fun u13 => grow (f:=F) 460 (fun u14 => grow (f:=F) 462 (fun u15 => grow (f:=F) 470 (fun u16 => grow (f:=F) 476 (fun u17 => grow (f:=F) 478 (fun u18 => grow (f:=F) 480 (fun u19 => grow (f:=F) 492 (fun u20 => grow (f:=F) 494 (fun u21 => grow (f:=F) 496 (fun u22 => grow (f:=F) 500 (fun u23 => grow (f:=F) 502 (fun u24 => grow (f:=F) 504 (fun u25 => grow (f:=F) 506 (fun u26 => grow (f:=F) 508 (fun u27 => grow (f:=F) 510 (fun u28 => grow (f:=F) 512 (fun u29 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 => ZLr u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 h219 u10 u11 u12 u13 h226 h227 h228 h229 u14 u15 h233 h234 u16 h236 u17 u18 u19 h244 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29))))))))))))))))))))))))))))))))
    have ZvN:= (show Holds F (2^404 ||| (2^406 ||| (2^408 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^460 ||| (2^462 ||| (2^470 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 408 (fun u2 => grow (f:=F) 420 (fun u3 => grow (f:=F) 422 (fun u4 => grow (f:=F) 424 (fun u5 => grow (f:=F) 426 (fun u6 => grow (f:=F) 428 (fun u7 => grow (f:=F) 430 (fun u8 => grow (f:=F) 434 (fun u9 => grow (f:=F) 436 (fun u10 => grow (f:=F) 440 (fun u11 => grow (f:=F) 444 (fun u12 => grow (f:=F) 446 (fun u13 => grow (f:=F) 448 (fun u14 => grow (f:=F) 460 (fun u15 => grow (f:=F) 462 (fun u16 => grow (f:=F) 470 (fun u17 => grow (f:=F) 476 (fun u18 => grow (f:=F) 478 (fun u19 => grow (f:=F) 480 (fun u20 => grow (f:=F) 492 (fun u21 => grow (f:=F) 494 (fun u22 => grow (f:=F) 496 (fun u23 => grow (f:=F) 500 (fun u24 => grow (f:=F) 502 (fun u25 => grow (f:=F) 504 (fun u26 => grow (f:=F) 506 (fun u27 => grow (f:=F) 508 (fun u28 => grow (f:=F) 510 (fun u29 => grow (f:=F) 512 (fun u30 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 => ZMr u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 h219 u11 u12 u13 u14 h226 h227 h229 u15 u16 h233 h234 u17 h236 u18 u19 u20 h244 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30)))))))))))))))))))))))))))))))))
    have ZwN:= (show Holds F (2^404 ||| (2^406 ||| (2^408 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^462 ||| (2^470 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 408 (fun u2 => grow (f:=F) 420 (fun u3 => grow (f:=F) 422 (fun u4 => grow (f:=F) 424 (fun u5 => grow (f:=F) 426 (fun u6 => grow (f:=F) 428 (fun u7 => grow (f:=F) 430 (fun u8 => grow (f:=F) 434 (fun u9 => grow (f:=F) 436 (fun u10 => grow (f:=F) 440 (fun u11 => grow (f:=F) 444 (fun u12 => grow (f:=F) 446 (fun u13 => grow (f:=F) 448 (fun u14 => grow (f:=F) 462 (fun u15 => grow (f:=F) 470 (fun u16 => grow (f:=F) 476 (fun u17 => grow (f:=F) 478 (fun u18 => grow (f:=F) 480 (fun u19 => grow (f:=F) 492 (fun u20 => grow (f:=F) 494 (fun u21 => grow (f:=F) 496 (fun u22 => grow (f:=F) 500 (fun u23 => grow (f:=F) 502 (fun u24 => grow (f:=F) 504 (fun u25 => grow (f:=F) 506 (fun u26 => grow (f:=F) 508 (fun u27 => grow (f:=F) 510 (fun u28 => grow (f:=F) 512 (fun u29 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 => ZNr u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 h219 u11 u12 u13 u14 h226 h227 h228 h229 u15 h233 h234 u16 h236 u17 u18 u19 h244 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29))))))))))))))))))))))))))))))))
    have ZxN:= (show Holds F (2^404 ||| (2^406 ||| (2^408 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^460 ||| (2^470 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 408 (fun u2 => grow (f:=F) 420 (fun u3 => grow (f:=F) 422 (fun u4 => grow (f:=F) 424 (fun u5 => grow (f:=F) 426 (fun u6 => grow (f:=F) 428 (fun u7 => grow (f:=F) 430 (fun u8 => grow (f:=F) 434 (fun u9 => grow (f:=F) 436 (fun u10 => grow (f:=F) 440 (fun u11 => grow (f:=F) 444 (fun u12 => grow (f:=F) 446 (fun u13 => grow (f:=F) 448 (fun u14 => grow (f:=F) 460 (fun u15 => grow (f:=F) 470 (fun u16 => grow (f:=F) 476 (fun u17 => grow (f:=F) 478 (fun u18 => grow (f:=F) 480 (fun u19 => grow (f:=F) 492 (fun u20 => grow (f:=F) 494 (fun u21 => grow (f:=F) 496 (fun u22 => grow (f:=F) 500 (fun u23 => grow (f:=F) 502 (fun u24 => grow (f:=F) 504 (fun u25 => grow (f:=F) 506 (fun u26 => grow (f:=F) 508 (fun u27 => grow (f:=F) 510 (fun u28 => grow (f:=F) 512 (fun u29 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 => ZOr u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 h219 u11 u12 u13 u14 h226 h227 h228 h229 u15 h233 h234 u16 h236 u17 u18 u19 h244 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29))))))))))))))))))))))))))))))))
    have ZyN:= L2 F 20 405 ZPr
    have ZzN:= L2 F 148 405 ZQr
    have ZAN:= L2 F 22 407 ZRr
    have ZBN:= L2 F 150 407 ZSr
    have ZCN:= L2 F 24 409 ZTr
    have ZDN:= L2 F 152 409 ZUr
    have ZEN:= L2 F 36 421 ZVr
    have ZFN:= L2 F 164 421 ZWr
    have ZGN:= L2 F 38 423 ZXr
    have ZHN:= L2 F 166 423 ZYr
    have ZIN:= L2 F 40 425 ZZr
    have ZJN:= L2 F 42 427 Zas
    have ZKN:= L2 F 170 427 Zbs
    have ZLN:= L2 F 44 429 Zcs
    have ZMN:= L2 F 172 429 Zds
    have ZNN:= L2 F 174 431 Zes
    have ZON:= L2 F 50 435 Zfs
    have ZPN:= L2 F 178 435 Zgs
    have ZQN:= L2 F 52 437 Zhs
    have ZRN:= L2 F 180 437 Zis
    have ZSN:= L2 F 56 441 Zks
    have ZTN:= L2 F 184 441 Zls
    have ZUN:= L2 F 60 445 Zms
    have ZVN:= L2 F 188 445 Zns
    have ZWN:= L2 F 62 447 Zos
    have ZXN:= L2 F 190 447 Zps
    have ZYN:= L2 F 64 449 Zqs
    have ZZN:= L2 F 192 449 Zrs
    have ZaO:= L2 F 204 461 Zws
    have ZbO:= L2 F 78 463 Zxs
    have ZcO:= L2 F 86 471 ZAs
    have ZdO:= L2 F 214 471 ZBs
    have ZeO:= L2 F 92 477 ZDs
    have ZfO:= L2 F 220 477 ZEs
    have ZgO:= L2 F 94 479 ZFs
    have ZhO:= L2 F 224 481 ZGs
    have ZiO:= L2 F 108 493 ZIs
    have ZjO:= L2 F 236 493 ZJs
    have ZkO:= L2 F 110 495 ZKs
    have ZlO:= L2 F 238 495 ZLs
    have ZmO:= L2 F 112 497 ZMs
    have ZnO:= L2 F 240 497 ZNs
    have ZoO:= L2 F 116 501 ZOs
    have ZpO:= L2 F 244 501 ZPs
    have ZqO:= L2 F 118 503 ZQs
    have ZrO:= L2 F 246 503 ZRs
    have ZsO:= L2 F 120 505 ZSs
    have ZtO:= L2 F 248 505 ZTs
    have ZuO:= L2 F 122 507 ZUs
    have ZvO:= L2 F 250 507 ZVs
    have ZwO:= L2 F 124 509 ZWs
    have ZxO:= L2 F 252 509 ZXs
    have ZyO:= L2 F 126 511 ZYs
    have ZzO:= L2 F 254 511 ZZs
    have ZAO:= L2 F 128 513 Zat
    have ZBO:= L6 F 21 97 113 149 225 241 Zbt
    have ZCO:= L6 F 21 113 121 149 241 249 Zct
    have ZDO:= L6 F 23 65 113 151 193 241 Zdt
    have ZEO:= L6 F 25 41 65 153 169 193 Zet
    have ZFO:= L6 F 25 65 87 153 193 215 Zft
    have ZGO:= L6 F 25 65 97 153 193 225 Zgt
    have ZHO:= L6 F 25 65 109 153 193 237 Zht
    have ZIO:= L6 F 25 65 113 153 193 241 Zit
    have ZJO:= L6 F 25 65 117 153 193 245 Zjt
    have ZKO:= L6 F 25 65 121 153 193 249 Zkt
    have ZLO:= L6 F 25 65 123 153 193 251 Zlt
    have ZMO:= L6 F 25 97 113 153 225 241 Zmt
    have ZNO:= L6 F 25 113 121 153 241 249 Znt
    have ZOO:= L6 F 39 65 113 167 193 241 Zot
    have ZPO:= L6 F 39 65 121 167 193 249 Zpt
    have ZQO:= L6 F 39 95 117 167 223 245 Zqt
    have ZRO:= L6 F 41 65 97 169 193 225 Zrt
    have ZSO:= L6 F 41 65 113 169 193 241 Zst
    have ZTO:= L6 F 43 65 123 171 193 251 Ztt
    have ZUO:= L6 F 51 65 113 179 193 241 Zut
    have ZVO:= L6 F 51 65 121 179 193 249 Zvt
    have ZWO:= L6 F 53 65 113 181 193 241 Zwt
    have ZXO:= L6 F 53 65 121 181 193 249 Zxt
    have ZYO:= L6 F 61 65 113 189 193 241 Zyt
    have ZZO:= L6 F 61 97 113 189 225 241 Zzt
    have ZaP:= L6 F 61 113 121 189 241 249 ZAt
    have ZbP:= L6 F 63 65 113 191 193 241 ZBt
    have ZcP:= L6 F 63 113 121 191 241 249 ZCt
    have ZdP:= L6 F 65 87 113 193 215 241 ZDt
    have ZeP:= L6 F 65 93 113 193 221 241 ZEt
    have ZfP:= L6 F 65 95 113 193 223 241 ZFt
    have ZgP:= L6 F 65 97 111 193 225 239 ZGt
    have ZhP:= L6 F 65 97 113 193 225 241 ZHt
    have ZiP:= L6 F 65 97 121 193 225 249 ZIt
    have ZjP:= L6 F 65 109 121 193 237 249 ZJt
    have ZkP:= L6 F 65 111 121 193 239 249 ZKt
    have ZlP:= L6 F 65 113 119 193 241 247 ZLt
    have ZmP:= L6 F 65 113 121 193 241 249 ZMt
    have ZnP:= L6 F 65 113 123 193 241 251 ZNt
    have ZoP:= L6 F 65 121 123 193 249 251 ZOt
    have ZpP:= L5 F 79 113 205 207 241 (fun u0 u1 u2 u3 u4 => ZPt h38 u0 u1 u2 u3 u4)
    have ZqP:= L6 F 95 97 113 223 225 241 ZQt
    have ZrP:= L6 F 97 111 113 225 239 241 ZRt
    have ZsP:= L6 F 97 113 117 225 241 245 ZSt
    have ZtP:= L6 F 97 113 121 225 241 249 ZTt
    have ZuP:= L6 F 97 113 123 225 241 251 ZUt
    have ZvP:= L6 F 97 113 125 225 241 253 ZVt
    have ZwP:= L6 F 113 121 123 241 249 251 ZWt
    have ZxP:= L6 F 113 121 127 241 249 255 ZXt
    have ZyP:= L2 F 24 152 (fun u0 u1 => Zcu u0 u1 h97)
    have ZzP:= L2 F 40 168 (fun u0 u1 => Zfu u0 u1 h97)
    have ZAP:= L2 F 44 172 (fun u0 u1 => Zgu u0 u1 h97)
    have ZBP:= L4 F 44 112 172 240 Zhu
    have ZCP:= L2 F 46 174 (fun u0 u1 => Ziu u0 u1 h97)
    have ZDP:= L2 F 52 180 (fun u0 u1 => Zju u0 u1 h97)
    have ZEP:= L2 F 64 192 (fun u0 u1 => Zlu u0 u1 h97)
    have ZFP:= L2 F 78 206 (fun u0 u1 => Znu u0 h97 u1)
    have ZGP:= L2 F 86 214 (fun u0 u1 => Zpu u0 h97 u1)
    have ZHP:= L2 F 96 224 (fun u0 u1 => Zqu u0 h97 u1)
    have ZIP:= L2 F 112 240 (fun u0 u1 => Zru u0 h97 u1)
    have ZJP:= L2 F 120 248 (fun u0 u1 => Zsu u0 h97 u1)
    have Zaa:= L2 F 124 252 (fun u0 u1 => Ztu u0 h97 u1)
    have ZKP:= L2 F 126 254 (fun u0 u1 => Zuu u0 h97 u1)
    have ZLP:= L4 F 78 126 206 254 Zvu
    have ZMP:= L2 F 6 518 (fun u0 u1 => Zyu u0 h67 u1)
    have ZNP:= L2 F 519 1344 (fun u0 u1 => ZAu u0 h661 u1)
    have ZOP:= L2 F 1345 1366 (fun u0 u1 => ZDu h261 u0 u1)
    have ZPP:= L2 F 1367 1386 ZFu
    have ZQP:= L2 F 1387 1408 (fun u0 u1 => ZIu h265 u0 u1)
    have ZRP:= L2 F 1409 1428 ZKu
    have ZSP:= L3 F 28 156 540 ZLu
    have ZTP:= L2 F 541 1448 (fun u0 u1 => ZMu u0 h713 u1)
    have ZUP:= L3 F 541 1429 1450 ZNu
    have ZVP:= L3 F 30 158 542 ZOu
    have ZWP:= L2 F 1449 1468 ZPu
    have ZXP:= L2 F 1451 1470 ZQu
    have ZYP:= L3 F 543 1451 1472 ZRu
    have ZZP:= L2 F 1469 1490 (fun u0 u1 => ZTu h273 u0 u1)
    have ZaQ:= L2 F 1471 1492 (fun u0 u1 => ZUu h273 u0 u1)
    have ZbQ:= L2 F 1473 1494 (fun u0 u1 => ZVu h273 u0 u1)
    have ZcQ:= L2 F 1491 1510 ZWu
    have ZdQ:= L2 F 1493 1512 ZXu
    have ZeQ:= L2 F 1495 1514 ZYu
    have ZfQ:= L2 F 1511 1530 ZZu
    have ZgQ:= L2 F 1513 1532 Zav
    have ZhQ:= L2 F 1515 1534 Zbv
    have ZiQ:= L2 F 1531 1550 Zcv
    have ZjQ:= L2 F 1533 1552 Zdv
    have ZkQ:= L2 F 1535 1554 Zev
    have ZlQ:= L2 F 1551 1570 Zfv
    have ZmQ:= L2 F 1553 1572 Zgv
    have ZnQ:= L2 F 1555 1574 Zhv
    have ZoQ:= L2 F 1571 1590 Ziv
    have ZpQ:= L2 F 1573 1592 Zjv
    have ZqQ:= L2 F 1575 1594 Zkv
    have ZrQ:= L3 F 58 186 570 Zlv
    have ZsQ:= L2 F 1593 1612 Zmv
    have ZtQ:= L3 F 571 1591 1612 Znv
    have ZuQ:= L2 F 1595 1614 Zov
    have ZvQ:= L3 F 571 1593 1614 Zpv
    have ZwQ:= L2 F 1613 1632 Zqv
    have ZxQ:= L2 F 1615 1634 Zrv
    have ZyQ:= L2 F 1633 1652 Zsv
    have ZzQ:= L2 F 1635 1654 Ztv
    have ZAQ:= L2 F 1653 1672 Zuv
    have ZBQ:= L2 F 1655 1674 Zvv
    have ZCQ:= L2 F 1673 1692 Zwv
    have ZDQ:= L2 F 1675 1694 Zxv
    have ZEQ:= L2 F 1693 1712 Zyv
    have ZFQ:= L2 F 1695 1714 Zzv
    have ZGQ:= L2 F 1713 1732 ZAv
    have ZHQ:= L2 F 1715 1734 ZBv
    have ZIQ:= L2 F 1733 1752 ZCv
    have ZJQ:= L2 F 1735 1754 ZDv
    have ZKQ:= L3 F 90 218 602 ZEv
    have ZLQ:= L2 F 1755 1774 ZFv
    have ZMQ:= L3 F 603 1753 1774 ZGv
    have ZNQ:= L2 F 1775 1794 ZHv
    have ZOQ:= L2 F 1795 1816 (fun u0 u1 => ZJv h306 u0 u1)
    have ZPQ:= L2 F 102 614 (fun u0 u1 => ZKv u0 h115 u1)
    have ZQQ:= L2 F 1817 1836 ZLv
    have ZRQ:= L3 F 615 1817 1838 ZMv
    have ZSQ:= L2 F 106 618 (fun u0 u1 => ZNv u0 h117 u1)
    have ZTQ:= L2 F 1839 1858 ZOv
    have ZUQ:= L3 F 619 1837 1858 ZPv
    have ZVQ:= L2 F 619 1839 (fun u0 u1 => ZQv u0 u1 h930)
    have ZWQ:= L2 F 1859 1878 ZRv
    have ZXQ:= L2 F 114 626 (fun u0 u1 => ZTv u0 h121 u1)
    have ZYQ:= L2 F 627 1879 (fun u0 u1 => ZVv u0 u1 h950)
    have ZZQ:= R (R (R (R (R ZCP (R ZzP (R ZEP (R (R (R (R ZyG (R ZTI ZJE 80) 71) ZzH 92) ZeG 83) ZxI 95) 96) 84) 87) Ziy 32) Zhy 20) Zcy 23) Zxw 88
    have ZaR:= R ZKA Zpx 16
    have ZbR:= R (R ZRC ZtC 58) ZHy 28
    have ZcR:= R ZcH (R ZdH ZdF 74) 122
    have ZdR:= R (R ZSD ZFC 59) ZyA 47
    have ZeR:= R (R ZdB ZjD 53) ZiD 57
    have ZfR:= R Zbw ZeB 129
    have ZgR:= R ZMA (R ZSD ZZD 191) 176
    have ZhR:= R ZVB ZIB 55
    have ZiR:= R ZdB ZfR 177
    have ZjR:= R ZDF ZkK 79
    have ZkR:= R (R ZtF ZDH 92) ZzE 68
    have ZlR:= R ZkR ZgF 75
    have ZmR:= R ZKK ZYJ 110
    have ZnR:= R ZmR ZgN 128
    have ZoR:= R ZwF (R ZsF ZmF 92) 75
    have ZpR:= R ZtJ (R ZuJ ZdF 122) 74
    have ZqR:= R Zvw Zhw 6
    have ZrR:= R ZJx Zrx 18
    have ZsR:= R ZyD ZrA 46
    have ZtR:= R ZAL (R ZCL ZcL 118) 128
    have ZuR:= R ZzP ZfG 84
    have ZvR:= R ZxF (R ZtF ZcF 108) 74
    have ZwR:= R (R ZkR ZOJ 108) ZWF 80
    have ZxR:= R (R ZlG ZRK 116) ZIG 88
    have ZyR:= R (R ZSI ZjN 128) ZXF 80
    have ZzR:= R (R ZSI ZhN 128) ZJG 88
    have ZAR:= R (R ZnG ZYF 82) ZEG 88
    have ZBR:= R ZmR ZjN 128
    have ZCR:= R ZyR ZgI 94
    have ZDR:= R ZSI (R ZXI ZKI 95) 128
    have ZER:= R ZDF ZDI 79
    have ZFR:= R ZER ZwI 93
    have ZGR:= R ZYI ZFR 95
    have ZHR:= R ZKA ZfD 176
    have ZIR:= R ZnR ZmJ 104
    have ZJR:= R ZSI (R ZTI (R ZER ZaI 93) 95) 94
    have ZKR:= R (R (R ZBP ZCB 22) ZzB 56) ZZK 86
    have ZLR:= R ZEJ (R ZFJ ZHJ 111) 123
    have ZMR:= R (R ZDF ZyI 79) ZuI 93
    have ZNR:= R ZTJ ZWw 45
    have ZOR:= R ZTI (R ZSI ZQH 94) 95
    have ZPR:= R (R ZTI ZPH 92) ZVF 80
    have ZQR:= R (R ZnM ZHL 122) ZLH 92
    have ZRR:= R (R ZyD ZZy 30) ZAB 54
    have ZSR:= R (R (R (R (R ZyD ZwC 58) ZGM 126) ZuA 46) ZwB 54) ZWy 30
    have ZTR:= R ZJA ZrA 46
    have ZUR:= R (R ZTI ZcN 128) ZJG 88
    have ZVR:= R (R ZDF ZlI 78) ZaI 93
    have ZWR:= R ZCx Zhy 24
    have ZXR:= R (R ZDF ZTF 78) ZQF 79
    have ZYR:= R ZAP (R ZDP (R ZcG Ztx 18) 26) 22
    have ZZR:= R (R ZAP Ztx 22) ZZF 86
    have ZaS:= R (R ZKP ZzI 127) ZFC 63
    have ZbS:= R (R (R ZLK ZjK 111) ZbN 128) ZmJ 104
    have ZcS:= R (R (R ZYI ZjI 94) ZjN 128) ZFG 88
    have ZdS:= R (R ZDF ZfI 78) ZYH 93
    have ZeS:= R Zvz (R Zwz Zuw 24) 16
    have ZfS:= R (R (R ZyD (R ZJA ZID 176) 190) Zqx 16) ZWy 30
    have ZgS:= R ZqR ZZx 24
    have ZhS:= R ZgS Zmw 7
    have ZiS:= R (R (R (R (R ZdB (R ZSw ZhB 141) 177) ZlD 29) ZkD 45) ZjD 53) ZiD 57
    have ZjS:= R Zbw ZXw 129
    have ZkS:= R (R ZUz (R (R ZSw ZjS 141) ZoA 45) 37) Zsw 6
    have ZlS:= R ZUB (R ZXB ZSB 55) 64
    have ZmS:= R ZUB (R ZVB ZpB 55) 54
    have ZnS:= R (R ZVB ZkE 64) ZJB 55
    have ZoS:= R ZoM (R ZlM ZpJ 108) 122
    have ZpS:= R ZwG (R ZuG ZSH 94) 85
    have ZqS:= R (R ZzL ZkN 128) ZRK 116
    have ZrS:= R (R ZKA ZjE 64) ZyA 47
    have ZsS:= R ZuG (R ZxG (R ZrG ZHx 21) 85) 22
    have ZtS:= R ZTI (R ZSM (R ZPM (R ZXR ZSJ 109) 111) 125) 80
    have ZuS:= R ZSC ZFC 59
    have ZvS:= R ZGJ ZjK 111
    have ZwS:= R (R (R ZLK ZmJ 104) ZpN 128) ZXF 80
    have ZxS:= R ZTI ZdN 128
    have ZyS:= R (R ZxS ZFR 95) ZXF 80
    have ZzS:= R ZIP ZhR 56
    have ZAS:= R ZIP (R (R (R (R ZSR (R ZUB ZJD 184) 190) ZwB 54) Ziy 24) ZqE 64) 56
    have ZBS:= R ZPK (R ZNK ZTE 80) 104
    have ZCS:= R (R ZDP Zzw 26) ZaF 90
    have ZDS:= R ZEP (R ZTI ZpN 128) 96
    have ZES:= R Zaa (R ZJP (R ZuJ (R (R ZML ZuC 58) ZpR 90) 122) 60) 62
    have ZFS:= R ZDP ZXE 90
    have ZGS:= R ZbF ZCS 10
    have ZHS:= R ZFP ZEz 39
    have ZIS:= R ZHS ZjJ 103
    have ZJS:= R (R ZDF ZBI 79) ZvI 93
    have ZKS:= R ZAw (R Zbw ZCw 129) 138
    have ZLS:= R ZKS Zax 14
    have ZMS:= R (R Zaa ZwB 62) ZYJ 126
    have ZNS:= R (R ZtJ ZGS 74) ZpR 90
    have ZOS:= R ZyD ZHD 190
    have ZPS:= R Zsz ZOS 160
    have ZQS:= R Zaa (R ZEP (R (R (R ZDP (R ZPS ZWy 30) 26) ZIL 58) ZHL 90) 32) 62
    have ZRS:= R (R ZJA ZYJ 112) ZsA 46
    have ZSS:= R ZzP ZkG 84
    have ZTS:= R ZUB ZxB 54
    have ZUS:= R ZPA ZrA 46
    have ZVS:= R (R ZKP ZwK 127) ZEA 63
    have ZWS:= R (R ZJw (R ZUS ZRA 176) 140) Zpx 16
    have ZXS:= R ZzP ZlG 84
    have ZYS:= R ZFP ZeJ 103
    have ZZS:= R (R (R ZzP (R ZAP (R ZWR Zrx 18) 22) 20) ZFG 86) ZHG 84
    have ZaT:= R (R (R ZSw (R (R Zbw (R ZiS ZJz 51) 3) ZXw 129) 141) ZlD 29) ZkD 45
    have ZbT:= R ZzP (R ZOR (R (R (R ZAP (R ZCx Zrx 18) 22) Zgy 24) ZZH 86) 32) 20
    have ZcT:= R ZdJ ZFE 71
    have ZdT:= R (R Zsz Zey 24) ZZy 30
    have ZeT:= R ZEJ ZgF 75
    have ZfT:= R ZuJ (R ZES ZKL 126) 122
    have ZgT:= R (R (R (R ZTJ ZqM 125) ZWJ 110) ZrK 111) ZWw 45
    have ZhT:= R ZJw (R ZsJ ZCS 74) 10
    have ZiT:= R ZML ZvC 58
    have ZjT:= R ZDP (R ZJP (R ZtJ (R ZsJ (R ZiT ZxJ 126) 122) 110) 60) 26
    have ZkT:= R ZsJ (R ZjT ZLL 90) 122
    have ZlT:= R (R ZDP ZvC 26) ZLL 90
    have ZmT:= R (R (R (R Zaa (R ZXQ (R (R (R (R ZNP (R ZSP (R (R ZOP (R (R ZPP (R (R ZQP (R (R ZRP (R (R ZUP (R (R ZXP (R (R ZaQ (R (R ZdQ (R (R ZgQ (R (R ZjQ (R (R ZmQ (R (R ZpQ (R (R ZsQ (R (R (R ZwQ (R (R ZyQ (R (R ZAQ (R (R ZCQ (R (R ZEQ (R (R ZGQ (R (R ZIQ (R (R (R ZVP (R ZKQ (R (R ZrQ ZRw 29) ZBF 93) 45) 79) ZMQ 301) ZYP 271) 876) ZbQ 736) 866) ZeQ 747) 856) ZhQ 757) 846) ZkQ 767) 836) ZnQ 777) 826) ZqQ 787) 816) ZuQ 797) ZvQ 285) 806) ZxQ 807) 796) ZzQ 817) 786) ZBQ 827) 776) ZDQ 837) 766) ZFQ 847) 756) ZHQ 857) 746) ZJQ 867) 735) ZLQ 877) 725) ZNQ 887) 714) ZOQ 897) 704) ZRQ 908) 693) ZTQ 919) 683) ZWQ 929) 270) 672) ZYQ 939) ZWJ 109) ZdK 78) 313) 126) ZrC 57) ZtC 62) Zyw 14
    have ZnT:= R (R ZfJ ZkJ 104) ZdL 119
    have ZoT:= R ZFP (R ZnT ZuK 111) 103
    have ZpT:= R ZfJ (R ZaJ ZLE 71) 104
    have ZqT:= R ZJP (R (R (R ZJw (R ZUC (R (R ZrJ ZlT 122) ZCS 74) 58) 10) ZeD 188) ZAz 140) 60
    have ZrT:= R Zaa (R ZIP (R ZDL (R ZAL (R (R ZaL ZlJ 102) ZBB 54) 104) 118) 120) 62
    have ZsT:= R ZpT ZkL 119
    have ZtT:= R ZSI (R ZTI (R (R ZDF ZNF 79) ZQH 93) 95) 94
    have ZuT:= R ZSC (R ZTC ZzC 58) 64
    have ZvT:= R ZGS ZGF 78
    have ZwT:= R ZyR (R ZvT ZCR 90) 94
    have ZxT:= R ZFP ZlK 103
    have ZyT:= R ZxT ZEz 39
    have ZzT:= R ZYS ZEz 39
    have ZAT:= R ZJx Zhw 6
    have ZBT:= R ZFP (R (R (R Zaa (R ZIP (R (R (R ZUB (R ZYB (R (R ZCP (R ZcT ZlL 119) 87) Zcy 23) 55) 24) ZmE 64) ZMS 54) 56) 62) ZYJ 126) ZjJ 104) 103
    have ZCT:= R ZCP ZeG 87
    have ZDT:= R (R ZSI ZeI 94) ZJH 92
    have ZET:= R ZKP ZlK 127
    have ZFT:= R (R (R ZMK ZlK 111) ZdN 128) ZjJ 104
    have ZGT:= R ZGP ZEz 43
    have ZHT:= R ZHS ZmK 103
    have ZIT:= R (R ZNw ZXE 76) ZCS 10
    have ZJT:= R ZEP (R ZTI (R ZWI (R ZXR ZYH 93) 94) 80) 96
    have ZKT:= R ZFP (R ZpT (R (R (R (R ZIP (R ZCP (R (R (R ZWB Zcy 24) ZpE 64) ZwB 54) 23) 56) ZjL 87) ZdL 120) ZkL 55) 119) 103
    have ZLT:= R ZKT ZEz 39
    have ZMT:= R ZEP (R ZJT ZFR 95) 96
    have ZNT:= R ZsJ ZXE 74
    have ZOT:= R (R ZNT ZNJ 108) ZHL 122
    have ZPT:= R ZFP (R (R ZFP (R ZcT ZkJ 104) 103) ZgL 119) 103
    have ZQT:= R ZKP (R ZFP ZnT 103) 127
    have ZRT:= R ZKP ZdL 127
    have ZST:= R ZCP ZPT 87
    have ZTT:= R ZPT ZEz 39
    have ZUT:= R ZKA (R (R (R ZKP (R ZFP (R (R (R ZaJ (R (R ZKA ZlK 112) ZyK 47) 111) ZjL 119) ZFE 71) 103) 127) ZxA 39) ZrS 63) 47
    have ZVT:= R ZUB ZwB 54
    have ZWT:= R ZIP (R ZVT ZkC 184) 56
    have ZXT:= R ZCP ZTT 87
    have ZYT:= R (R ZuJ ZYJ 110) ZFL 122
    have ZZT:= R ZsJ (R ZuJ (R ZGS ZHF 78) 110) 74
    have ZaU:= R ZEP (R ZTI (R ZWI (R (R (R (R ZVR (R ZrJ ZWJ 110) 109) ZGS 74) ZQF 79) ZTF 78) 94) 80) 96
    have ZbU:= R (R ZFR ZdK 78) ZWJ 109
    have ZcU:= R ZHS ZdL 103
    have ZdU:= R (R ZQT ZxA 39) ZyA 63
    have ZeU:= R (R (R ZPA ZdU 47) ZFK 111) ZsA 46
    have ZfU:= R ZdU ZAA 111
    have ZgU:= R ZCP ZhS 23
    have ZhU:= R ZIP (R (R ZBT (R ZYB ZIB 55) 39) ZMS 54) 56
    have ZiU:= R ZGP (R ZvS ZNL 123) 107
    have ZjU:= R ZFP ZpT 103
    have ZkU:= R (R ZjU ZKB 119) ZIB 39
    have ZlU:= R ZIP (R ZVB (R ZIP (R (R (R (R ZFP (R ZCP (R ZcT ZjJ 104) 87) 103) ZKB 119) ZJB 23) ZhR 39) 56) 55) 56
    have ZmU:= R ZJP (R ZkT (R ZFS ZtC 26) 74) 60
    have ZnU:= R (R (R (R ZSI (R ZAP ZFG 86) 88) Zcz 22) Zdz 94) ZWy 32
    have ZoU:= R ZIP (R Zaa (R (R ZsR ZJD 190) ZwB 54) 62) 56
    have ZpU:= R (R (R ZPR (R ZCP ZCI 87) 95) Zcy 23) Zxw 88
    have ZqU:= R (R ZIP (R (R (R ZUB (R (R (R (R ZzP (R ZEP (R ZSI ZOH 92) 96) 84) Ziy 32) Zhy 20) Zxw 88) 24) ZwB 54) ZHM 94) 56) ZWF 80
    have ZrU:= R ZQK (R ZOF ZLE 71) 104
    have ZsU:= R (R ZpU Ziy 32) ZaN 128
    have ZtU:= R (R ZyP (R ZIP (R (R (R (R (R (R ZUB (R (R ZAP (R (R ZYI ZFG 88) ZjI 94) 86) ZyB 22) 54) (R (R (R (R (R (R ZRS (R (R ZJR ZZS 88) Zqx 32) 16) ZdC 148) ZkC 176) ZUM 128) ZWJ 109) ZdK 78) 184) ZbU 95) ZsU 24) ZPH 92) ZVF 80) 56) 76) ZUM 128
    have ZuU:= R ZyP (R (R ZGP (R ZLR ZfF 75) 107) (R ZHS ZxK 103) 43) 76
    have ZvU:= R ZlM ZOL 123
    have ZwU:= R ZUB ZoU 184
    have ZxU:= R (R ZTI ZzI 95) ZaN 128
    have ZyU:= R ZGP (R ZFJ ZgF 75) 107
    have ZzU:= R ZyU ZEA 111
    have ZAU:= R ZOA ZyA 47
    have ZBU:= R ZkA (R (R ZbA (R ZdB ZlB 177) 169) ZHz 51) 41
    have ZCU:= R ZzD ZiS 61
    have ZDU:= R Zaa ZCU 62
    have ZEU:= R ZGP (R ZGJ ZPL 123) 107
    have ZFU:= R ZvO (R ZuO ZmD 61) 125
    have ZGU:= R (R ZYI ZXM 128) ZbU 95
    have ZHU:= R (R (R (R (R (R ZzP (R ZEP (R ZAP (R ZCP (R (R (R (R ZXI ZJS 95) ZjI 94) ZVF 80) ZOH 92) 87) 86) 96) 84) Zcy 23) Zfy 22) Ziy 32) Zhy 20) Zxw 88
    have ZIU:= R ZAP ZjI 86
    have ZJU:= R ZIP (R (R ZUB (R (R (R (R ZDR ZIU 94) Zfy 22) Ziy 32) Zxw 88) 24) (R (R ZIP (R (R (R (R ZAP (R (R ZLM (R (R ZGR ZFG 88) ZqM 109) 125) ZjI 94) 86) ZyB 22) ZwB 62) ZKR 118) 56) ZXM 128) 54) 56
    have ZKU:= R ZIP (R ZVB (R ZkU (R (R ZOA ZQz 46) ZEA 47) 111) 55) 56
    have ZLU:= R (R ZST ZJB 23) ZIB 39
    have ZMU:= R (R ZkM ZtC 60) ZIL 122
    have ZNU:= R Zaa (R ZyD (R (R (R ZAP (R ZzL ZGG 88) 86) ZBB 118) ZRR 22) 54) 62
    have ZOU:= R (R ZGP ZHS 43) ZgK 103
    have ZPU:= R ZzP ZRK 84
    have ZQU:= R (R (R ZxM ZnP 61) ZRJ 109) ZTH 93
    have ZRU:= R ZyP (R (R ZDP (R (R (R Zaa (R (R (R (R ZzP (R (R (R ZsF (R (R ZkG (R (R (R ZyD (R Zyy ZGD 154) 190) ZZR 18) ZYE 10) 82) ZMU 58) 74) ZRK 116) ZzE 68) 84) ZNJ 108) ZJG 88) ZnU 30) 62) ZlN 128) ZPH 92) 26) ZVF 80) 76
    have ZSU:= R (R ZDL ZwB 56) ZBB 118
    have ZTU:= R ZOA ZfU 47
    have ZUU:= R (R ZCP ZRB 23) ZiL 87
    have ZVU:= R ZyM ZmD 61
    have ZWU:= R ZuG (R ZtI ZpS 93) 94
    have ZXU:= R ZSK ZzE 84
    have ZYU:= R ZGP ZLR 107
    have ZZU:= R (R ZHP (R (R ZBL ZwB 56) ZmJ 104) 112) ZBB 118
    have ZaV:= R ZGP ZGJ 107
    have ZbV:= R ZHP (R (R ZHP ZIR 112) ZWF 80) 112
    have ZcV:= R ZJP ZRC 60
    have ZdV:= R ZHS ZgK 103
    have ZeV:= R ZtT ZdV 109
    have ZfV:= R (R ZCx Zdy 24) Zrx 18
    have ZgV:= R ZHS ZkJ 103
    have ZhV:= R (R ZtR (R ZFP ZdL 103) 119) (R ZzL (R ZAL (R (R (R ZAP ZgU 22) ZeL 87) ZWK 86) 119) 118) 39
    have ZiV:= R Zaa ZbV 126
    have ZjV:= R ZHP (R (R ZKK ZWF 80) ZmJ 104) 112
    have ZkV:= R (R ZQK ZhK 111) ZmJ 104
    have ZlV:= R Zaa (R (R ZIP (R (R (R (R (R ZUB (R ZnM (R (R ZyD ZtC 58) ZJD 190) 60) 184) ZAS 122) Ziy 24) ZaK 46) ZMS 54) 56) ZWy 30) 62
    have ZmV:= R (R (R Zcx Zmx 16) ZTw 78) Zgw 6
    have ZnV:= R ZGP ZBU 43
    have ZoV:= R ZHP (R (R (R ZLK (R ZFP ZjJ 103) 104) ZFA 39) ZGA 111) 112
    have ZpV:= R Zaa (R (R ZzD (R (R (R ZzP (R (R Zsz (R ZDx (R (R ZkS (R ZDU ZAx 51) 3) Zjx 15) 19) 16) ZDy 28) 20) Ziy 24) ZlD 29) 61) ZWy 30) 62
    have ZqV:= R ZIP (R (R (R ZDP (R ZHP (R (R (R (R (R (R Zaa (R (R (R ZHP (R (R (R (R ZDP (R (R ZlV (R (R (R ZKP (R ZGP (R (R (R ZIP (R (R (R ZDP (R (R ZlV (R (R ZKP (R (R (R Zaa (R (R (R (R (R ZUB (R (R (R ZzD (R ZyD (R (R (R (R ZMU (R ZnV (R (R ZTK ZwR 84) (R ZyP ZhF 76) 75) 11) 116) ZkD 45) ZjD 53) ZiD 57) 58) 61) ZjC 171) ZJD 190) 184) Ziy 24) ZaK 46) ZMS 54) ZWy 30) 62) ZQL 59) ZPL 107) 63) ZOL 127) 123) ZYT 126) 26) ZOT 90) ZGH 92) 56) (R (R ZDP (R (R (R ZlV (R (R ZGP (R (R ZKP (R (R (R Zaa (R (R ZIP (R (R (R (R (R ZUB (R ZsJ (R (R (R (R (R (R (R Zyz ZkE 64) Ziy 24) (R (R (R ZDU ZHz 51) Zlz 15) ZmV 14) 31) ZCS 10) ZcC 142) ZJD 190) ZhC 160) 74) 184) ZAS 122) Ziy 24) ZaK 46) ZMS 54) 56) ZWy 30) 62) Zox 16) ZEy 28) 63) ZOL 127) 43) ZPL 107) 123) ZYT 126) ZGH 92) 26) ZOT 90) 12) ZoV 47) 43) 63) ZPL 107) ZOL 127) 123) ZGH 92) 26) ZOT 90) ZWF 80) ZYT 126) 112) (R (R (R ZKP (R (R ZIP (R (R (R ZWB ZkU 55) ZDK 111) ZMS 54) 56) (R (R (R (R (R (R (R (R ZsJ (R (R (R ZpV (R (R Zaa (R (R ZKP (R ZzD (R (R (R (R (R (R (R ZkR (R ZGP (R (R (R Zuz (R (R (R ZUz (R ZSw (R ZDU (R (R (R ZNz (R ZnV ZFA 47) 39) ZJC 59) ZPz 165) 51) 141) 37) Zjx 15) Zsw 6) 16) (R ZKP (R (R ZnV ZND 59) ZOD 47) 63) 31) ZhF 11) 43) 75) ZlR 107) Ziy 24) ZlD 29) ZiD 57) ZjD 53) ZkD 45) 61) 63) ZWy 30) 62) (R (R Zsz ZEy 28) Zox 16) 12) 84) ZmV 14) ZYE 10) 74) ZSR 122) ZjC 171) ZcC 142) ZdC 148) ZiC 166) ZJD 190) ZhC 160) 184) 63) ZZM 127) ZnN 96) 128) ZWy 30) 62) ZMS 54) ZXJ 102) ZaK 46) ZYT 126) ZWF 80) 112) 26) ZOT 90) Ziy 24) 56
    have ZrV:= R ZqV (R (R (R ZIP (R (R (R ZDP (R (R (R (R ZlV (R (R (R ZKP (R ZGP (R (R (R ZWB (R ZPA ZkC 176) 184) ZyA 47) ZkU 55) 43) 63) ZPL 107) ZOL 127) 123) ZMS 54) ZFK 111) ZGH 92) 26) ZOT 90) Ziy 24) 56) Zqx 16) ZsA 46) 48
    have ZsV:= R ZGP (R ZYU ZgF 75) 107
    have ZtV:= R ZIP (R ZlS ZwB 54) 56
    have ZuV:= R ZLA (R (R ZEU ZEA 111) ZAU 43) 47
    have ZvV:= R (R ZIP (R (R ZuV (R ZtV ZkC 184) 176) Ziy 24) 56) Zqx 16
    have ZwV:= R (R ZKP (R (R (R (R ZDP (R Zaa (R (R ZqV (R (R ZIP (R (R (R ZTR (R (R (R (R ZqV (R (R Zaa (R ZKP (R ZsV (R ZIP (R (R ZTR (R (R (R (R (R ZDP (R (R (R (R (R (R (R Zaa (R ZqV (R (R (R ZTR (R ZzP (R ZIP (R ZWT Zhy 24) 56) 20) 176) (R ZKP (R (R (R (R ZDP (R Zaa (R (R ZqV (R (R (R ZIP (R (R (R (R ZsF (R (R ZTR (R ZnM (R (R (R (R (R ZIP ZVB 56) (R (R (R Zyz (R Zsz (R ZAD (R (R (R ZSM ZoP 125) ZkP 119) Zoz 95) 61) 96) 31) ZtC 58) ZFy 28) 55) ZkC 184) ZID 190) ZYA 160) 60) 176) ZqJ 122) 74) ZzE 68) ZGH 92) Ziy 24) 56) Zqx 16) ZsA 46) 48) ZWy 30) 62) 26) ZOT 90) ZrV 112) ZOL 123) 127) 84) Zqx 16) 48) 62) ZrV 112) (R (R (R Zsz (R ZnM (R (R (R (R ZIP (R Zaa (R ZWT (R (R ZCP Zcy 23) (R ZIP (R (R (R Zaa (R ZGP (R ZWT (R (R (R ZFP (R (R (R ZYB (R ZyD (R (R (R ZaJ (R (R ZXI (R (R (R ZBK ZNF 79) ZQJ 109) ZAA 47) 95) ZDR 127) 111) Zdz 94) ZlL 119) 30) 55) ZwB 54) ZFE 71) 103) Ziy 32) ZEz 39) 24) 43) 62) ZID 190) ZkC 184) 56) 87) 24) 62) 56) ZJO 58) ZZS 88) ZFO 107) 122) 96) (R (R (R Zsz ZWy 30) Ziy 24) ZKO 96) 60) ZEy 28) 12) ZGH 92) Ziy 24) ZsA 46) ZWy 30) 26) ZOT 90) ZOL 123) ZYA 160) ZUA 148) 176) ZrV 112) 56) 43) 127) 62) Zqx 16) 48) (R (R Zsz (R (R ZnM ZSR 122) ZFy 60) 28) ZVF 96) 80) ZID 190) ZYA 160) 176) ZGH 92) Ziy 24) 56) Zqx 16) 48) ZWy 30) 62) 26) ZOT 90) ZrV 112) ZOL 123) 127) (R (R Zaa (R ZqV (R ZvV ZsA 46) 48) 62) ZrV 112) 63
    have ZxV:= R ZOw (R (R (R (R Zbw (R ZXC (R (R ZdB ZrC 57) ZeB 177) 58) 129) ZhA 59) ZHz 51) ZEw 3) 11
    have ZyV:= R ZvG (R ZNM (R ZKM (R (R ZDF ZRJ 109) ZWH 93) 110) 125) 85
    have ZzV:= R ZwV (R ZIP (R ZqV (R (R ZRS (R (R (R (R (R (R ZnM (R ZUB (R (R ZAP (R (R (R (R ZsV (R (R ZDP (R (R (R (R (R ZsJ (R (R (R (R (R (R ZwV (R ZIP (R ZqV (R (R ZRS (R (R (R (R (R (R ZnM (R ZUB (R (R (R (R ZDP (R (R (R (R (R (R Zsz (R Ztz (R (R (R ZNM (R (R ZDF (R (R (R (R ZtF (R ZOF ZIE 71) 68) ZuU 111) ZeF 75) ZUw 15) 79) ZrM 93) 125) ZJI 95) ZXy 94) 31) 30) ZtU 96) ZWJ 109) ZdK 78) ZYA 160) ZFy 28) 26) ZOT 90) ZKR 118) ZwB 62) 54) 60) ZOL 123) ZFL 122) ZGH 92) Ziy 24) ZkC 184) 176) Zqx 16) 48) 56) 126) (R Zsz (R (R (R (R ZyV ZXy 94) ZPF 79) ZSE 88) ZNE 70) 30) 80) ZtU 96) ZxV 12) ZdK 78) ZYE 10) 74) ZYA 160) ZRA 140) ZfD 188) ZFy 28) 26) ZOT 90) 43) ZmS 53) ZKR 118) ZwB 62) 86) ZyB 22) 54) 60) ZOL 123) ZFL 122) ZGH 92) Ziy 24) ZkC 184) 176) Zqx 16) 48) 56) 126
    have ZAV:= R (R ZVB (R (R (R ZIP (R (R ZlS (R (R (R ZVB (R ZCP (R ZFP (R (R ZkU (R (R ZdJ (R (R (R (R ZtF (R (R ZOw (R (R (R Zbw (R Zvw (R (R Znw Zdx 15) Zpw 135) 7) 129) ZSz 6) Zew 3) 11) ZEy 28) 12) (R (R ZBK ZeF 79) ZgF 107) 75) ZRE 68) ZEA 47) 104) ZFE 71) 111) ZKB 119) 103) 87) 55) ZzS 39) ZnS 23) 54) Ziy 24) 56) Zqx 16) (R ZFP (R (R (R ZdJ ZTE 104) ZJE 71) ZKB 119) 103) 80) 55) ZzS 39
    have ZBV:= R (R ZKP ZzV 127) (R ZwV (R (R ZsJ (R (R (R (R ZqV (R (R (R ZIP (R (R (R ZDP (R (R ZuV (R (R (R (R ZAV ZkC 184) ZQA 136) ZRA 140) ZzV 127) 176) ZGH 92) 26) ZOT 90) Ziy 24) 56) Zqx 16) ZsA 46) 48) ZYT 112) ZWJ 109) ZYE 10) 74) ZFL 122) 126) 63
    have ZCV:= R ZyG ZeG 83
    have ZDV:= R ZIP ZVT 56
    have ZEV:= R ZJA ZWT 176
    have ZFV:= R (R (R ZIP (R ZEV Ziy 24) 56) Zqx 16) ZsA 46
    have ZGV:= R ZKP (R ZIP (R ZAV Ziy 24) 56) 63
    have ZHV:= R (R ZDP (R ZqV (R (R ZBV (R (R (R (R ZKP (R Zaa ZvV 62) 63) (R (R (R ZsJ (R (R ZKP (R (R (R ZuV (R (R (R ZGV ZkC 184) ZQA 136) ZRA 140) 176) ZGH 92) Zqx 16) 63) ZYE 10) 74) ZWJ 109) ZFL 122) 126) (R ZBV (R (R Zaa (R ZqV (R ZFV ZIK 112) 48) 62) ZUM 126) 128) 127) ZIK 112) 128) ZsA 46) 48) 26) ZOT 90
    have ZIV:= R (R (R Zaa (R ZHP ZYT 112) 126) ZxE 48) ZqE 62
    have ZJV:= R ZGP (R ZeT ZPL 123) 107
    have ZKV:= R ZHP (R ZKK ZIS 104) 112
    have ZLV:= R Zuz (R Zsz (R (R (R ZCP (R ZzP (R (R (R ZlG ZeG 83) ZzE 68) ZBG 88) 84) 87) ZDy 20) Zkz 23) 28) 31
    have ZMV:= R Zjy ZMG 89
    have ZNV:= R ZvU ZZM 128
    have ZOV:= R ZIP (R Zaa (R ZwU ZwB 54) 62) 56
    have ZPV:= R ZIP (R (R (R ZuJ (R (R Zaa (R (R ZDP (R (R (R (R (R ZHP (R ZIP (R ZJV (R (R (R (R ZuJ (R (R (R (R ZDP (R Zaa (R (R (R (R ZtJ (R (R (R ZHP (R ZKP (R (R ZiU (R ZHS (R (R ZPK ZlK 111) ZjJ 104) 103) 43) ZZM 128) 127) 112) (R ZKV (R (R (R (R (R (R ZlU (R (R (R (R ZyD (R ZBD (R (R (R (R ZLV (R (R ZHP (R (R ZDP (R (R ZIP (R (R ZSw (R (R (R ZFP (R (R ZOK (R (R (R ZDF (R (R ZAy (R Zzy (R (R ZzP (R (R (R ZkG (R (R (R ZdJ (R ZnL ZKB 55) 119) ZBG 87) ZKE 71) 88) ZZR 82) ZzE 68) 84) ZDy 20) 18) 28) ZMV 25) 93) ZmK 79) ZgK 109) 111) ZjJ 104) 103) ZEz 39) Zly 153) 141) ZtA 14) 56) ZWy 30) 26) ZWF 80) 112) Zjx 15) 16) ZiD 57) ZlD 29) ZmA 45) 61) 46) ZgC 154) ZJD 190) ZhC 160) 184) ZYE 10) ZwB 54) ZZM 127) ZaM 116) ZnN 96) 128) 63) ZWE 78) 74) ZGH 92) ZWF 80) ZWy 30) 62) 26) ZOT 90) ZIL 58) ZFL 126) 122) ZHV 110) ZIV 64) Ziy 24) 43) 56) 112) ZOV 48) Ziy 24) ZIL 58) ZWy 30) 26) ZOT 90) 62) ZFL 126) 122) ZHV 110) ZIV 64) 56
    have ZQV:= R (R (R ZEP (R (R ZHP (R (R ZJV ZKV 43) ZnN 128) 112) ZVF 80) 96) ZPV 32) (R (R ZEP (R ZHP (R (R (R (R ZIP (R (R (R (R ZHP (R (R (R (R ZEP (R (R (R ZDP (R (R Zaa (R (R (R ZIP (R (R ZJV (R ZUB (R (R ZHS (R (R ZLK (R ZtT (R (R (R ZzP (R ZAP (R ZrR Zhw 6) 22) 20) ZFG 86) ZHG 84) 88) 111) ZjJ 104) 103) ZeC 150) 184) 43) ZwB 54) 56) ZnU 30) ZnN 128) 62) ZGH 92) 26) ZOT 90) ZVF 80) 96) ZPV 32) ZZJ 78) ZUJ 109) 112) (R (R (R ZTI (R ZCP ZJS 87) 95) Zcy 23) Zxw 88) 24) ZUJ 109) ZZJ 78) 56) ZGH 92) ZVF 80) ZnN 128) 112) 96) ZPV 32) 110
    have ZRV:= R ZQV (R Zaa (R (R ZEP (R (R (R ZDP (R (R ZIP (R (R (R (R (R ZuJ (R (R ZOV (R (R (R ZZQ (R ZYB (R ZKP ZKB 63) 55) 119) ZsU 127) ZoU 184) 24) ZIL 58) 122) (R (R ZEP (R (R (R ZDP (R (R Zaa (R (R (R ZIP (R (R ZQV (R ZJV (R (R (R (R (R (R ZUB (R (R ZKP ZsU 127) (R ZIP (R ZYB (R ZUB (R ZkU (R (R ZtT Ziy 32) Zxw 88) 111) 24) 55) 56) 63) 24) (R Zaa (R (R (R (R (R ZyD (R ZzD (R (R (R (R ZnM (R (R (R (R ZKP (R (R (R (R (R ZPA (R ZBU (R (R (R ZkS Zew 3) Znx 14) Zkx 15) 11) 16) ZkD 45) ZjD 53) ZlD 29) ZyA 47) 63) ZPL 107) ZOL 127) ZQL 59) 123) ZsC 57) ZtC 60) ZIL 122) 61) 58) ZjC 171) ZkC 176) ZiC 166) ZJD 190) 62) 184) ZUJ 109) ZXJ 102) ZZJ 78) ZaK 46) 43) 48) ZwB 54) 56) ZnU 30) ZnN 128) 62) ZGH 92) 26) ZOT 90) ZVF 80) 96) ZPV 32) 110) ZnU 30) ZnN 128) ZwB 54) 56) ZGH 92) 26) ZOT 90) ZVF 80) 96) ZPV 32) 62) 48
    have ZSV:= R ZtV (R ZAU ZkC 176) 184
    have ZTV:= R ZEP (R (R (R (R (R (R (R ZzP (R ZAP (R ZCP (R (R (R (R ZnG (R ZXI (R (R (R ZAG (R ZFP ZFE 103) 71) ZEz 39) ZtG 85) 94) 82) ZxI 95) ZeG 83) ZzE 68) 87) 86) 84) Zcy 23) Zfy 22) Zhy 20) Zxw 88) ZGH 92) ZVF 80) 96
    have ZUV:= R (R (R (R Zaa (R ZKP (R (R ZnM ZOL 123) ZFL 122) 127) 126) ZjE 63) ZpE 62) ZsE 60
    have ZVV:= R ZIP (R (R (R ZEP (R (R (R ZEP (R ZJV (R ZIP (R (R ZJV (R ZQV (R Zaa (R (R ZEP (R (R (R ZDP (R (R ZIP (R (R (R (R ZuJ (R (R (R ZUB (R (R (R (R ZyD (R ZKP (R ZnU ZaN 128) 127) 30) ZSV 63) ZrA 46) ZJD 190) 184) ZIL 58) ZwB 54) 122) (R ZIP (R ZJV (R (R ZQV (R (R (R (R (R Zaa (R ZEP (R ZJV (R (R ZKP (R (R ZEP (R (R ZDP (R (R Zaa (R (R ZIP (R ZKP (R (R (R ZPR (R ZVI (R (R (R (R ZzP (R ZAP (R ZrI (R (R (R ZIP (R ZTS ZpE 64) 56) Zdy 24) (R (R (R (R (R (R (R (R (R ZEx (R ZsH (R ZRM (R ZyD (R ZOA (R ZnM ZQO 122) 47) 58) 111) 83) 19) (R (R (R ZWR (R ZUB ZdC 184) 148) ZmE 64) ZHy 28) 60) ZdC 148) ZkC 176) ZJD 190) ZTH 125) ZRH 89) ZxB 54) Zrx 18) 184) 93) 22) 20) ZIF 78) ZFG 86) ZHG 84) 94) 88) ZzI 95) ZOL 123) 127) 56) ZnU 30) 62) ZGH 92) 26) ZVF 80) 96) ZaN 128) 127) ZSV 63) 43) 96) 62) ZsA 46) ZOT 90) ZTV 24) ZRV 112) 48) ZPV 32) 43) 56) 110) ZTV 24) ZRV 112) 56) ZGH 92) 26) ZOT 90) ZVF 80) 96) ZPV 32) 62) 48) 43) (R (R (R (R ZuJ (R ZHP (R (R (R (R (R (R ZKP (R ZAU (R (R ZUB (R ZVB (R (R (R ZAP (R ZPR ZFG 88) 86) (R (R ZkU (R ZCP (R ZJS ZQJ 109) 87) 111) ZJB 23) 95) ZyB 22) 55) 54) ZkC 184) 176) 63) (R (R ZEP (R (R (R (R (R ZJR ZXM 128) (R ZpM (R ZTK ZHG 84) 116) 88) ZOL 123) ZVF 80) ZfN 128) 96) ZGH 92) 127) ZHU 24) ZdK 78) ZWJ 109) ZsA 46) 48) 110) ZfN 128) ZYT 112) ZFL 122) 126) 56) 43) 96) ZPV 32) (R (R (R ZHP (R ZEP (R (R (R (R ZDP (R (R (R Zaa (R (R (R (R (R (R ZKP (R (R ZEP (R ZHP (R (R (R ZtJ (R ZBS (R ZKK (R (R (R ZtT ZUE 88) ZhK 109) ZWE 78) 104) 111) 74) ZMJ 108) ZWF 80) 112) 96) (R (R (R ZxU (R ZnM (R (R (R (R (R ZzP (R ZAP (R ZsF (R (R (R (R ZJx (R ZZS ZPx 148) 150) ZGy 28) Zhw 6) Zrx 18) 12) 22) 20) ZqJ 74) ZFG 86) ZHG 84) ZQE 68) 122) 88) ZOL 123) ZpU 24) 110) 127) ZnU 30) ZDB 54) ZdE 63) ZpE 48) ZmE 60) 62) ZYT 126) ZGH 92) 26) ZOT 90) ZVF 80) ZoN 128) 96) 112) ZUV 48) ZoN 128) 64) 96) ZPV 32) ZGH 92) 56
    have ZWV:= R ZYI ZMR 95
    have ZXV:= R ZWV ZFG 88
    have ZYV:= R (R (R ZzP (R ZoR ZzE 68) 84) ZLy 12) ZKy 20
    have ZZV:= R (R ZKP ZlU 63) (R (R (R ZIP (R (R ZUB (R (R (R ZAP (R (R ZLM (R (R (R (R ZDF (R ZcS (R (R (R ZrU ZnF 75) ZoK 111) ZUw 15) 92) 79) ZFR 95) ZrM 93) ZqM 109) 125) ZjI 94) 86) ZyB 22) ZKR 118) 54) (R (R (R (R (R ZzP (R ZAP (R ZCP (R (R ZcS ZCI 95) ZOH 92) 87) 86) 84) Zcy 23) Zfy 22) Zhy 20) ZWF 80) 24) 56) ZWF 80) ZWM 128) 127
    have ZaW:= R ZEJ ZTL 123
    have ZbW:= R ZRC ZgD 188
    have ZcW:= R (R ZGP ZeT 107) ZGC 123
    have ZdW:= R ZVC (R ZcW ZuS 43) 59
    have ZeW:= R ZIP (R (R ZJP (R (R (R ZIP (R (R (R (R ZJP (R Zaa (R ZES (R (R (R (R ZUB (R (R (R ZyD (R (R ZDP (R (R ZRC ZYV 28) ZXE 74) 90) ZWy 26) 30) ZgD 188) ZJD 190) 184) ZaK 46) ZwB 54) ZmU 58) 110) 62) 60) ZVV 124) ZWF 80) Ziy 24) 56) (R (R (R ZuJ (R ZtJ (R (R ZDP (R (R (R (R ZJP (R (R ZIP (R (R (R (R (R ZJP (R ZNK (R ZKK (R (R (R (R ZFP (R (R ZIP (R ZUB (R ZVB (R (R (R (R (R ZKP (R ZAP (R ZCP (R (R (R (R ZzG (R ZDF ZpG 93) 85) ZGI 95) ZhK 109) ZoK 79) 87) 86) 127) ZLB 23) ZMB 119) ZyB 22) ZlU 63) 55) 54) 56) ZbW 184) 39) ZjJ 103) ZUE 88) ZLE 71) 104) 111) 60) ZWF 80) (R (R ZRC (R (R (R ZUB (R (R (R (R ZKP (R (R Zsz (R Ztz (R (R (R ZLM (R (R (R ZDF (R (R (R ZrU ZoK 111) ZeF 75) ZUw 15) 79) ZrM 93) ZqM 109) 125) ZJI 95) ZXy 94) 31) 30) ZZV 96) 127) ZKR 118) ZqU 62) ZlU 63) 54) ZgD 184) ZeD 160) 188) Zqx 16) 48) ZWF 80) Ziy 24) 56) ZFy 28) 60) (R (R ZKP (R ZlU (R ZdW ZgD 188) 184) 63) ZWM 127) 128) ZFy 28) ZWE 78) 26) ZfT 58) 74) 122) ZpR 90) ZYJ 110) 126) Ziy 24) 60) ZVV 124) 56
    have ZfW:= R ZzP ZHG 84
    have ZgW:= R ZIP (R ZUB (R ZYB (R ZBT (R ZZQ ZMB 119) 39) 55) 24) 56
    have ZhW:= R ZWC ZFC 59
    have ZiW:= R (R ZDP (R (R ZEP (R (R (R ZJP (R ZRC (R ZWC (R (R (R ZzP (R (R (R ZTI (R ZGP ZaS 43) 95) ZlR 107) ZHG 88) 84) ZIy 12) ZHy 20) 59) 28) 60) ZWF 80) ZAH 92) 96) ZfT 58) 26) ZpR 90
    have ZjW:= R ZIP (R (R (R (R ZEP (R (R (R (R ZEP (R (R ZJP (R Zaa (R ZES (R (R (R (R ZEP (R (R ZES (R (R (R (R (R ZIP (R Zaa (R (R (R (R (R ZJP (R ZgW (R ZTI (R (R Zaa (R ZEP (R ZJP (R (R (R ZyD (R ZRC (R (R ZDP (R (R (R ZsF ZKH 92) ZXE 74) (R (R (R ZSI ZfW 88) ZOy 20) ZhI 94) 12) 90) ZnU 26) 28) 30) ZgD 188) ZJD 190) 60) 96) 62) ZQE 68) 88) 184) 60) ZWF 80) ZAH 92) ZmU 58) ZwB 54) 62) 56) ZaK 46) ZMR 95) ZUJ 109) ZZJ 78) 110) ZVV 124) 96) ZeW 32) (R (R (R ZKP (R ZhU (R (R ZyU ZhW 43) ZgD 188) 184) 63) ZDK 111) ZdN 127) 128) ZmU 58) 110) 62) 60) ZVV 124) 96) ZeW 32) (R (R (R ZuJ (R ZtJ (R (R ZiW (R (R (R ZZV (R (R (R ZSI ZIU 94) Zfy 22) Zxw 88) 24) ZqU 62) ZgD 184) 188) ZWE 78) 74) 122) ZjN 128) ZYJ 110) 126) ZAH 92) 96) ZeW 32) ZWF 80) ZVV 124) 56
    have ZkW:= R ZEP (R (R (R (R ZTI (R ZFP (R (R ZeJ ZKE 71) ZUE 104) 103) 88) ZAA 111) ZxA 39) ZaS 95) 96
    have ZlW:= R ZEP (R (R (R ZHP (R ZJP (R (R (R ZWC (R ZOA (R (R ZGP (R ZaW ZgF 75) 107) ZkW 43) 47) 59) ZkC 176) ZgD 188) 60) 48) ZVF 80) ZAH 92) 96
    have ZmW:= R ZIP (R (R (R ZAP ZTS 22) ZFG 86) Zxw 24) 56
    have ZnW:= R (R (R ZHP (R ZIP (R Zaa (R ZES (R (R (R (R ZEP (R (R (R (R ZEP (R (R (R ZIP (R (R (R ZTI (R (R (R ZKP (R ZCP (R ZtV Zcy 24) 23) 63) ZxI 87) ZzI 127) 95) ZmW 88) ZlW 184) 56) ZVF 80) ZAH 92) 96) (R ZsN (R ZsV (R (R (R (R (R ZXI (R ZOA (R (R ZDV (R (R ZAP (R (R ZyD ZwB 54) ZkI 30) 86) Zfy 22) 24) ZID 190) 176) 94) (R (R ZKT ZAA 111) ZxA 39) 47) ZmW 88) (R ZJP (R ZHP (R (R (R ZWC (R ZOA ZdA 47) 59) ZkC 176) ZgD 188) 48) 60) 184) ZzI 95) 43) 127) 128) ZAH 92) ZVF 80) 96) (R ZHP ZFV 48) 32) ZsA 46) ZmU 58) 110) 62) 56) 48) ZjW 112) ZVV 124
    have ZoW:= R ZXV ZjI 94
    have ZpW:= R ZDF (R (R ZrH ZeF 75) ZNG 89) 79
    have ZqW:= R ZpW ZrM 93
    have ZrW:= R (R (R Zsz (R ZzP (R ZWR Zsy 18) 20) 30) ZDH 84) ZAH 96
    have ZsW:= R (R ZSw ZzA 15) ZwA 45
    have ZtW:= R ZzP ZWR 20
    have ZuW:= R (R ZAP (R (R ZXI ZjI 94) ZFG 88) 86) ZyB 22
    have ZvW:= R ZEP (R (R (R ZJP (R ZRC (R ZWC (R (R (R ZzP (R (R (R ZGP (R (R (R ZKP (R ZTI ZXM 128) 127) ZaS 95) ZFC 63) 43) ZlR 107) ZHG 88) 84) ZIy 12) ZHy 20) 59) 28) 60) ZVF 80) ZAH 92) 96
    have ZwW:= R ZIP (R (R ZJP (R (R ZIP (R (R (R ZHP (R ZnW (R (R (R ZtJ (R (R ZDP (R (R (R ZEP (R (R (R ZvW (R (R (R (R ZKP (R (R ZIP (R ZUB (R ZYB (R (R ZkU (R ZKA ZEA 47) 111) Zuw 16) 55) 24) 56) (R ZKU (R (R ZKA (R ZzU ZrS 43) 47) Zuw 16) 24) 54) 63) ZJU 127) ZgD 184) ZfD 176) 188) ZAH 92) ZVF 80) 96) (R ZHP (R ZIP (R ZJP (R (R (R (R ZRC (R (R (R ZKA (R ZUB (R ZVB (R (R ZKP (R ZsV (R (R (R ZFP ZsT 103) ZAA 111) ZxA 39) 43) 127) ZKU 63) 55) 54) 47) ZgD 184) ZfD 176) 188) ZFy 28) Zqx 16) Ziy 24) 60) 56) 48) 32) ZWE 78) 26) ZfT 58) 74) ZpR 90) (R ZnW (R (R ZIP (R (R (R (R (R (R ZEP (R (R (R (R (R ZUB ZuW 54) (R (R (R ZEP (R (R (R ZsJ (R (R ZDP (R ZHP (R (R (R ZOA (R (R (R ZEP (R (R (R ZJP (R ZlW (R ZTI (R ZZS ZCy 28) 88) 58) 60) ZVF 80) ZAH 92) 96) ZdC 148) (R (R ZKP (R ZzU ZAU 43) 63) ZXM 127) 128) 47) ZkC 176) ZsA 46) 48) 26) ZXE 90) 74) ZxJ 122) ZMR 95) 96) ZdK 78) ZWJ 109) 184) ZMR 95) ZAH 92) ZVF 80) 96) (R ZnW (R (R ZsJ (R (R ZDP (R (R (R (R ZIP (R (R (R (R (R (R ZHP (R (R (R (R ZJP (R (R (R (R (R (R ZJA (R (R (R (R (R (R (R (R ZRC (R ZSC (R ZUB (R (R ZVB (R (R (R (R (R (R (R ZdB (R ZAP (R (R (R ZGV (R ZsV (R (R (R (R (R ZHP (R ZDP (R ZGV (R ZIP (R (R ZUB (R (R (R (R ZIP (R (R ZUB (R (R ZAP (R (R ZHP (R (R ZDP (R ZGV (R (R (R Zsz (R Ztz (R (R (R (R ZNM ZqW 125) ZJI 95) Zoy 25) ZXy 94) 31) 30) ZoW 96) ZSL 123) 127) 26) Zqx 16) 48) ZKR 118) 86) ZyB 22) 54) ZHU 24) 56) (R (R (R Zsz (R ZDF (R (R ZNM ZrM 125) ZXy 94) 93) 30) ZPF 79) ZVF 96) 80) Zqx 16) ZKR 118) 54) ZHU 24) 56) 127) 26) 48) (R (R (R (R (R (R Zsz (R Ztz (R (R (R (R (R (R (R (R (R ZpW (R (R (R ZAP (R ZIP (R (R (R (R (R (R ZAP (R (R (R (R (R (R (R ZIP (R (R ZvG (R ZuG (R (R (R (R ZdG (R (R ZCP (R ZrH (R ZsH (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZvN ZIN 212) ZdO 235) ZCN 204) ZAN 203) ZlO 247) ZGN 211) ZbO 231) ZjG 20) ZgF 107) ZoF 12) ZhF 11) ZNB 119) ZTx 19) ZLB 39) ZJN 213) 83) 75) 23) ZNN 215) 84) ZqG 21) ZVH 89) ZpG 87) 82) 85) ZnO 248) 56) ZyN 202) ZYE 10) ZRN 218) ZXE 90) ZjO 246) ZLN 214) 86) ZrO 251) ZVN 222) ZEN 210) ZXN 223) (R (R (R (R ZFP (R ZYS (R ZdJ ZhJ 119) 111) 103) (R (R (R ZCP (R ZzG ZpG 85) 87) ZLB 23) ZMB 119) 39) ZHE 71) ZOE 104) 70) 56) 86) ZJI 95) (R ZtW ZEG 84) 88) 93) ZgO 239) ZsW 47) ZON 217) ZJI 95) Zoy 25) Zsy 18) ZVy 14) ZTy 29) 31) 30) ZZN 224) ZvO 253) ZDM 94) ZXM 96) ZAM 125) 128) ZyO 255) ZSL 123) ZPD 63) 43) 127) ZrW 92) ZhB 141) 86) 177) ZwO 254) ZmB 51) ZyB 22) ZKR 118) ZrC 57) ZmU 62) 55) ZmS 53) 54) 59) 58) ZkC 184) ZUA 148) ZQA 136) ZfD 188) ZRA 140) ZYA 160) ZSN 220) 176) ZFy 28) Zqx 16) ZtO 252) ZAO 256) ZhO 240) 60) ZVV 124) ZeO 238) ZsA 46) 48) ZjW 112) ZaO 230) ZbK 102) ZHU 24) ZWJ 109) 56) ZdK 78) ZpO 250) ZYE 10) 26) ZXE 90) 74) ZxJ 122) 126) 32) ZHU 24) ZdK 78) ZWJ 109) ZVV 124) 56) ZjW 112) 126) 110) 126) 48) ZjW 112) ZVV 124) 56) (R (R ZHP (R (R (R (R (R (R (R ZEP (R Zaa (R ZKP (R ZBR (R (R (R ZtJ (R ZBS (R (R (R (R (R ZUI ZVR 94) ZFR 95) ZoK 79) ZhK 109) ZWE 78) 111) 74) ZUE 88) ZYJ 110) 104) 127) 126) 96) ZuE 128) ZgE 63) ZmE 62) ZtE 32) ZMJ 108) ZWF 80) 112) ZsE 48) 64) 60) ZVV 124) 56
    have ZxW:= R ZEJ ZkF 75
    have ZyW:= R ZCP (R ZzP (R ZhG Zzx 19) 20) 23
    have ZzW:= R ZIP (R (R (R Zaa (R (R (R (R (R (R ZEP (R (R (R (R (R ZTI (R ZVI (R (R (R (R (R (R ZmW (R ZzP (R ZAP (R (R (R (R (R (R (R ZLx (R ZJx (R ZyD (R ZzD (R ZUz (R (R (R (R (R (R ZDP (R ZsJ (R (R ZdS (R (R ZsH (R ZtH (R (R (R (R (R (R ZKP (R ZGP (R ZLK (R ZBU ZyA 47) 48) 43) 63) ZKF 111) ZjF 11) ZPL 107) ZOL 127) ZQL 59) 75) 123) ZyW 83) 79) ZQG 89) 74) 90) ZoA 45) ZmC 57) ZIL 122) Zrx 26) ZsB 53) 37) 61) 58) 18) 21) Zhw 6) Zfz 30) ZjC 171) ZeC 150) ZiC 166) ZJD 190) 22) 20) 184) ZCG 87) ZFG 86) ZHG 84) Zxw 24) ZUE 104) 94) 88) ZBH 92) ZMR 95) ZnN 128) ZXF 80) 96) (R (R ZyP (R (R (R Zaa (R (R ZyP (R ZDP (R ZZT ZAS 122) 26) 12) ZwW 76) 62) ZYJ 126) (R (R ZsJ (R (R (R ZIP (R (R (R (R ZUB (R (R (R (R (R (R (R Zaa (R (R (R (R ZIT (R ZJw (R (R (R (R ZzP (R (R Zbw (R (R (R ZyD (R ZzD (R ZyC ZmC 57) 61) 58) (R (R (R ZAP (R (R (R ZcH (R (R ZuG ZbL 118) (R (R (R (R (R ZDF (R ZUz (R Zvw (R (R ZFP (R ZYS ZmK 111) 103) ZWz 39) 7) 37) 79) ZHE 71) ZOE 104) Ziw 6) ZKG 93) 70) 89) ZYF 82) ZEG 88) 86) Zbz 94) ZZy 22) 30) ZAC 186) 129) Zew 3) 84) ZEy 26) ZLy 60) ZJy 20) 28) 11) ZaK 46) ZZJ 78) ZUJ 109) 62) ZYJ 126) Zox 16) ZJD 190) ZbC 140) ZiC 166) ZaC 136) 184) ZMS 54) Ziy 24) ZXJ 102) 56) ZyH 92) ZCS 10) 74) ZHL 122) 90) 12) ZwW 76) 32) ZaK 46) ZZJ 78) ZUJ 109) ZMS 54) 62) ZYJ 126) ZXJ 102) 56
    have ZAW:= R ZJw (R ZRC (R ZkT ZCS 74) 58) 10
    have ZBW:= R ZJP (R ZyP ZAW 12) 60
    have ZCW:= R (R ZBW ZgD 188) ZbC 140
    have ZDW:= R ZIP (R ZJP (R (R ZyP (R (R (R (R ZUB ZCW 184) ZLy 28) Zox 16) Ziy 24) 12) ZwW 76) 60) 56
    have ZEW:= R ZyP (R ZjT ZGS 74) 12
    have ZFW:= R ZKP ZdN 127
    have ZGW:= R ZIP (R (R (R ZJP (R (R ZEP (R (R (R ZgW ZFW 128) ZhU 63) (R (R (R (R ZEW (R ZIP (R (R (R (R ZEP (R ZJP (R ZyP (R (R Zaa (R (R (R (R (R (R (R (R (R (R ZEP (R (R (R (R ZJP (R Zaa (R (R ZXI (R ZKP (R (R (R (R ZAP (R ZyD (R ZzD (R (R ZkT (R (R (R (R (R (R ZXQ (R ZrQ (R ZSQ (R ZKQ (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZSP (R Zcx Zlx 16) 14) ZTP 270) ZWP 724) ZZP 734) ZcQ 745) ZfQ 755) ZiQ 765) ZlQ 775) ZoQ 785) ZtQ 795) ZwQ 806) ZyQ 816) ZAQ 826) ZCQ 836) ZEQ 846) ZGQ 856) ZIQ 866) ZMQ 876) ZNQ 887) ZOQ 897) ZQQ 908) ZUQ 918) ZWQ 929) ZYQ 939) 301) 309) 285) 313) ZCS 10) ZkD 45) ZjD 53) ZlD 29) ZqC 57) 74) Zhw 6) 61) 58) 22) ZYH 93) ZhI 30) ZeI 86) 63) 94) ZyS 127) 62) 60) ZXF 80) ZMR 95) ZvH 92) 96) ZJD 190) ZcC 142) (R (R (R (R ZzP (R ZAP (R ZCP (R (R (R ZRC (R ZSC (R ZUz (R ZkT (R (R (R ZLw (R (R (R ZzP (R ZDx (R (R (R Zbw (R (R (R ZdB (R ZKz ZMz 39) 53) ZLz 163) ZeB 177) 129) Zyx 51) (R ZDx Zxx 19) 3) 19) 20) Zxw 24) ZhA 43) 11) ZCS 10) ZqC 57) 74) 37) 59) 58) Zhw 6) ZOy 28) 23) 22) 20) ZCG 87) ZFG 86) ZHG 84) 88) ZdC 148) ZiC 166) ZgD 188) ZbC 140) ZaK 46) ZUJ 109) 62) ZYJ 126) 12) 60) 96) ZDW 32) ZXJ 102) ZMS 54) 56) 90) ZzW 124) ZZJ 78) ZwW 76) 184) 96) ZDW 32) 60) ZzW 124) ZMS 54) 56
    have ZHW:= R (R ZyP (R ZIP (R (R (R ZtJ (R ZNS (R ZDP (R (R (R (R ZJP (R ZES (R (R (R ZRC (R (R (R ZJw (R (R (R (R ZUB (R (R ZEP (R ZBR (R (R (R ZGP ZIS 43) (R (R Zaa (R ZKP (R (R (R ZNK ZjK 111) ZYJ 110) ZjN 128) 127) 126) ZIJ 108) 107) ZwB 62) 104) 96) ZlU 63) 54) Zpx 48) Zox 32) Zuw 24) 16) ZgD 184) ZZC 140) 188) ZIy 28) ZfT 58) 126) 60) (R ZIP (R (R ZtJ (R (R ZyP (R ZNS (R (R (R (R ZDP (R ZuJ (R (R (R Zaa (R (R (R ZEP (R (R (R ZSI (R (R (R ZmW (R ZKK ZoU 48) 184) ZUE 104) ZnU 30) 88) ZBH 92) ZnN 128) 96) (R Zaa (R ZIP (R (R (R (R (R ZUB (R (R (R Zsz (R Zyz (R ZyD (R (R (R (R (R ZYI (R ZKK ZUE 104) 88) ZrA 48) Zoz 95) ZBH 92) ZnN 128) 46) 31) 96) ZJD 190) ZhC 160) 184) ZEy 28) ZWy 30) Zox 16) Ziy 24) 56) 62) 32) ZwB 54) 62) ZIL 58) ZYT 126) 122) 26) ZpR 90) ZUF 80) ZGF 94) 78) 12) ZwW 76) 74) ZGW 110) 56) 124) ZUF 80) ZCS 10) 26) 78) 74) ZpR 90) ZGW 110) 56) 12) ZwW 76
    have ZIW:= R ZHP (R ZJA Zpx 16) 48
    have ZJW:= R ZIP (R ZVT Ziy 24) 56
    have ZKW:= R (R ZyP (R (R ZIP (R ZHP (R (R ZIW (R (R (R ZVB (R ZUB (R (R (R (R Zaa (R (R (R ZZT (R ZsJ (R (R (R (R ZJw (R ZAP (R (R (R ZzP (R (R (R ZuG (R (R (R (R ZnG (R (R (R ZFP (R ZCP (R ZdJ ZNB 119) 23) 103) ZeG 87) (R ZHP (R ZIP (R (R (R ZJA (R (R ZVB (R (R (R (R ZKP (R ZCP (R ZCV ZGI 95) 87) 127) ZLB 23) ZMB 119) ZzS 63) 55) ZkC 184) 176) Zqx 16) Ziy 24) 56) 48) 39) 83) ZHE 71) ZME 68) ZOE 104) 70) ZYF 82) ZEG 88) 84) ZoI 94) ZJy 20) 86) 28) ZyB 22) ZCS 10) ZyH 92) 74) 90) ZKR 118) ZFL 122) 126) ZJW 62) Zpx 16) ZRA 140) 54) 55) Ziy 24) ZkC 184) 176) ZsA 46) 48) 56) ZHW 112) 12) ZwW 76
    have ZLW:= R ZJw ZCS 10
    have ZMW:= R (R ZDP ZSR 26) ZHL 90
    have ZNW:= R Zaa (R ZEP (R (R ZyP (R ZDP (R ZZT (R (R ZyD (R (R ZXI (R ZWI (R (R ZXS ZaM 116) ZPE 68) 128) 80) Zdz 94) 30) ZIL 58) 122) 26) 12) ZBH 92) 96) 62
    have ZOW:= R (R ZAR (R ZXI ZPE 80) 68) ZeI 94
    have ZPW:= R ZEP (R (R ZyP (R (R (R (R (R ZZT (R (R ZJT (R (R ZVI ZSE 80) ZgI 94) 88) ZMR 95) 90) ZfN 128) ZdK 78) ZWJ 109) ZFL 122) 12) ZBH 92) 96
    have ZQW:= R (R (R (R ZIP (R Zaa (R (R ZIP (R (R ZHP (R (R ZEP (R (R ZyP (R (R ZIW (R (R Zaa (R (R (R (R ZUB (R (R (R (R ZzP (R ZAP (R ZCP (R (R (R ZNW ZOW 90) ZxI 95) ZeG 83) 87) 86) 84) Zcy 23) Zfy 22) Zhy 20) 24) ZID 190) ZBH 92) ZmW 88) 62) ZkC 184) 176) ZsA 46) 12) ZwW 76) 96) ZKW 32) 48) ZHW 112) 56) ZwB 54) 62) 56) ZPW 126) ZKW 32) ZwW 76
    have ZRW:= R (R ZuJ (R (R Zaa (R (R ZHP (R (R (R ZHP (R (R ZyP (R (R ZEP (R ZIP (R (R ZuJ (R (R Zaa (R (R ZtJ (R (R (R ZDP (R (R ZJA (R (R (R (R ZJw (R ZUB (R (R (R (R ZCP (R ZzP (R ZEP (R (R ZNW ZxI 95) ZeG 83) 96) 84) 87) Zcy 23) ZGy 20) ZmW 88) 24) 28) ZkC 184) ZRA 140) ZID 190) 176) Zpx 16) 26) ZpR 90) ZCS 10) 74) ZwB 54) 62) ZFL 126) 122) ZQW 110) 56) 96) (R ZIP (R (R ZuJ (R (R Zaa (R (R (R (R ZDP (R (R ZHP (R (R ZwU ZWy 30) Ziy 24) 48) ZHW 112) 26) ZpR 90) ZIL 58) ZwB 54) 62) ZFL 126) 122) ZQW 110) 56) 32) 12) ZwW 76) 48) ZHW 112) ZrA 46) 48) ZHW 112) 62) ZFL 126) 122) ZQW 110
    have ZSW:= R (R (R (R ZHP (R (R ZyP (R (R ZJP (R (R ZAW ZLy 28) Zpx 16) 60) ZRW 124) 12) ZwW 76) 48) ZHW 112) ZRA 140) ZfD 188
    have ZTW:= R ZDP (R ZJP ZiT 60) 26
    have ZUW:= R ZjT (R ZEW ZHF 78) 74
    have ZVW:= R ZEP (R (R (R (R (R (R ZzP (R ZAP (R ZCP (R (R ZOW ZxI 95) ZeG 83) 87) 86) 84) Zcy 23) Zfy 22) Zhy 20) Zxw 88) ZvH 92) 96
    have ZWW:= R ZDV ZVW 24
    have ZXW:= R ZJw ZZC 140
    have ZYW:= R ZRC ZXW 188
    have ZZW:= R (R ZYW ZIy 28) ZCS 10
    have ZaX:= R ZIP (R (R ZyP (R (R (R ZyP (R (R ZHP (R (R (R ZJP (R (R (R ZtJ (R (R ZDP ZZW 26) ZfT 58) 74) ZpR 90) (R (R ZHP (R (R ZyP (R (R ZIP (R (R (R ZJA (R (R (R ZEP (R ZUW (R (R (R ZUB (R ZVB (R (R Zaa (R (R (R (R (R (R ZAP (R (R ZAP (R ZEP (R (R ZJT (R ZXI (R (R (R ZXR (R ZKP (R ZvG (R (R ZCP ZpG 87) ZJB 23) 85) 63) 93) ZNE 70) ZXM 127) 80) 128) ZgI 94) 96) 86) ZFG 88) 86) ZyB 22) ZMR 95) ZKR 118) ZdK 78) ZWJ 109) 126) (R ZIP (R (R ZHP (R (R (R ZyP (R (R (R ZJA (R (R (R ZUW ZWW 90) ZSW 32) ZkC 184) 176) ZsA 46) Zpx 16) 12) ZwW 76) ZRW 124) 48) ZHW 112) 56) 62) 55) 54) ZVW 24) ZvH 92) 90) 96) ZSW 32) ZkC 184) 176) ZsA 46) Zpx 16) 56) ZRW 124) 12) ZwW 76) 48) ZHW 112) 110) 60) ZRW 124) Zpx 16) 48) ZHW 112) 12) ZwW 76) (R (R ZJP (R (R (R (R (R (R ZEP (R Zaa (R ZHP (R ZKP (R (R (R (R ZtJ (R ZNS (R ZKK (R (R ZUI ZUE 88) ZGF 94) 104) 78) 74) ZzI 95) ZXF 80) ZYJ 110) 127) 112) 126) 96) ZuE 128) ZgE 63) ZsE 48) ZmE 62) ZtE 32) 60) (R (R ZEP (R (R (R (R ZHP (R (R (R Zaa (R (R (R ZKP (R (R ZxU (R (R (R (R (R (R (R ZVI (R ZKK (R ZAP (R (R (R (R ZsH (R ZrI ZRH 93) 89) Zfz 30) ZIF 78) ZyW 83) 22) 110) 94) ZCG 87) ZFG 86) ZHG 84) ZUE 104) ZQR 90) ZzI 95) 88) ZOL 123) 127) ZdE 63) ZmE 60) 62) ZXF 80) ZYT 126) 112) ZUV 48) ZBH 92) ZoN 128) 96) ZIV 32) 124) 64) 12) ZwW 76) 56
    have ZbX:= R ZAP (R Zaa (R (R (R (R (R ZoW (R ZNM (R (R ZXR (R ZvG ZWH 85) 93) ZNE 70) 125) 80) ZjI 94) ZFG 88) ZfN 128) ZBH 92) 126) 86
    have ZcX:= R (R ZZG ZoI 94) ZYF 82
    have ZdX:= R (R ZZG ZeI 94) ZYF 82
    have ZeX:= R (R (R (R ZFP (R ZCP (R (R ZyG ZFE 71) ZeG 83) 87) 103) ZKB 119) ZJB 23) ZIB 39
    have ZfX:= R (R (R (R ZzP (R ZCP (R (R (R ZCP (R (R ZIP (R (R ZYB (R ZFP (R (R ZyG ZlL 119) ZFE 71) 103) 55) ZEz 39) 56) ZkC 184) 87) ZxI 95) ZeG 83) 87) 84) Zcy 23) Zhy 20) Zxw 88
    have ZgX:= R ZyP (R ZaU ZJT 90) 12
    have ZhX:= R ZaX (R (R ZyP (R (R ZHP (R (R ZIP (R (R ZGP (R (R (R ZJA (R (R (R ZEP (R (R (R Zaa (R (R (R (R (R (R ZgX (R (R ZUB (R ZAP ZyB 22) 54) ZFG 86) 88) (R ZyP (R (R ZaU ZVW 90) Zxw 88) 12) 24) ZMR 95) ZfN 128) ZdK 78) ZWJ 109) 126) (R ZIP (R (R ZEP (R ZIP (R ZWT ZfX 24) 56) 96) ZwB 54) 56) 62) ZBH 92) 96) (R ZIP (R (R ZaX (R (R ZyP (R (R ZHP (R (R (R ZJA (R (R (R (R (R ZGP (R (R (R ZUB (R (R ZVB (R (R Zaa (R (R (R (R (R (R ZAP (R Zvw (R Zbw (R (R (R (R (R (R (R ZKw (R Ztz (R (R Znw ZUx 23) ZDw 15) 31) 11) ZYA 160) ZRA 140) Zow 71) (R (R (R (R ZzP (R ZDP ZcX 90) 84) ZEy 26) ZMy 92) ZJy 20) 28) ZbX 96) Zpw 135) 129) 7) 86) ZSz 6) ZyB 22) ZKR 118) ZdK 78) ZWJ 109) 126) ZIz 3) 55) ZJW 62) 54) ZEz 39) ZwJ 122) 43) ZJJ 107) ZoJ 74) ZQA 136) ZkC 184) 176) ZsA 46) Zpx 16) 48) ZLJ 112) 12) ZNJ 76) 108) Ziy 24) 56) 32) ZkC 184) 176) ZsA 46) ZwJ 122) 43) ZJJ 107) 56) Zpx 16) 48) ZLJ 112) 12) ZNJ 76) 108
    have ZiX:= R (R ZUB (R (R (R ZNw (R ZKA ZeA 47) 11) ZkC 176) ZbC 140) 184) Zpx 16
    have ZjX:= R ZIU ZyB 22
    have ZkX:= R ZyP (R (R ZGS ZqI 78) ZoI 90) 12
    have ZlX:= R ZaX (R ZIP (R (R (R ZyP (R (R ZrJ (R (R ZEP (R (R (R ZaX (R (R ZyP (R (R (R ZrJ (R (R (R ZGP (R (R ZIP (R (R Zaa (R (R (R ZyP (R ZHP (R ZIP ZiX 56) 48) 12) (R (R ZKM ZjX 94) ZKR 118) 54) ZfN 128) 126) (R ZaX (R (R ZyP (R (R ZHP (R (R ZTR ZWT 176) Zpx 16) 48) ZLJ 112) 12) ZNJ 76) 108) 62) 56) ZLJ 112) 43) ZJJ 107) ZCS 10) 74) ZhX 110) ZwJ 122) 12) ZNJ 76) 108) (R (R (R (R ZCP (R ZGS (R (R (R ZXI ZGF 94) ZEF 80) ZxI 95) 78) 87) ZVW 90) Zcy 23) Zxw 88) 24) ZBH 92) 96) (R ZaX (R (R ZyP (R (R (R ZrJ (R (R (R ZHP (R (R ZIP (R (R ZGP (R (R ZaX (R (R ZyP (R (R (R ZrJ (R (R (R ZHP (R (R ZGP (R ZIP (R ZiX Ziy 24) 56) 43) ZJJ 107) 48) ZLJ 112) ZCS 10) 74) ZhX 110) ZwJ 122) 12) ZNJ 76) 108) (R (R Zaa (R (R (R ZAP (R (R ZKM (R (R (R (R ZKP (R ZrS (R (R ZJw (R (R (R ZzP (R ZDP (R (R (R ZuG (R ZkG ZME 68) 70) ZYF 82) ZEG 88) 90) 84) ZEy 26) ZJy 20) 28) ZRA 140) 176) 63) ZUM 127) ZgM 92) ZfM 116) 128) ZkX 94) 86) ZyB 22) ZKR 118) 126) ZwB 62) 54) 43) ZJJ 107) 56) Zpx 16) 48) ZLJ 112) ZCS 10) 74) ZhX 110) ZwJ 122) 12) ZNJ 76) 108) 32) 74) ZhX 110) 12) ZwJ 122) ZNJ 76) 56) 108
    have ZmX:= R ZIP ZUB 56
    have ZnX:= R ZJP (R (R ZSC (R (R (R ZiR ZDC 57) ZHz 51) ZIz 3) 59) ZKy 28) 60
    have ZoX:= R ZyP (R ZKw (R Zbw ZEw 3) 11) 12
    have ZpX:= R (R ZJP (R ZIP (R ZVB (R ZSC (R (R (R ZdB (R ZoX ZeB 129) 177) ZDC 57) ZmB 51) 59) 55) 56) 60) ZlX 124
    have ZqX:= R ZIP (R (R (R ZJP (R ZaX (R (R ZHP (R (R (R ZJA (R (R (R (R ZmX (R (R (R ZGP (R (R ZyP (R (R ZVB (R ZRC (R ZSC (R ZKw (R (R (R ZiR Zew 3) ZpC 57) ZmB 51) 11) 59) 58) 55) ZLy 28) 12) ZKJ 76) 107) (R ZIP (R (R ZaX (R (R ZHP (R (R (R ZJP (R (R ZJA (R (R ZmX (R (R (R (R (R ZyP (R ZpX ZLy 28) 12) (R ZIP (R (R ZaX (R (R ZHP (R (R (R (R ZJA (R (R ZmX (R (R (R (R ZzP (R (R ZIP (R ZaX (R (R ZHP (R ZJP (R (R (R ZJA (R (R (R (R ZmX (R (R (R (R ZVB (R (R ZAP (R (R (R (R ZXS (R ZkG (R (R (R (R ZIP (R (R ZaX (R (R ZHP (R (R (R ZJP (R (R ZJA (R (R ZmX (R (R Zaa (R (R (R ZAP (R (R (R (R ZVB (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZXS (R ZkG (R (R (R (R (R (R (R ZCP (R (R ZDP (R (R (R (R (R (R (R (R ZKP (R (R ZFP (R (R ZRC (R ZSC (R ZpT (R (R (R (R (R ZdB (R (R (R ZDF (R (R (R (R (R (R (R (R ZSM (R (R (R (R (R (R Ztz (R ZtN (R ZJN ZRx 21) 213) 31) ZZN 224) ZXM 96) ZON 217) ZVN 222) ZXN 223) 128) ZvO 253) ZMV 25) ZdI 94) ZFI 95) ZrM 125) ZVw 29) ZjB 153) 93) ZgO 239) ZrO 251) 177) ZxK 79) ZAA 47) ZSL 123) ZrC 57) 111) 59) 58) ZlO 247) 103) ZbO 231) 127) ZyO 255) ZFy 28) ZHB 51) ZNB 119) ZLB 39) ZnS 63) ZEN 210) 26) ZRN 218) 23) ZNN 215) ZGN 211) ZZF 18) ZYF 90) ZeG 87) ZfG 19) 82) 83) ZIN 212) ZnO 248) ZAO 256) ZtO 252) ZpO 250) ZnJ 122) ZhO 240) ZzN 202) ZoJ 74) ZeO 238) ZYA 160) ZfD 188) ZwO 254) ZWJ 109) ZdK 78) ZaO 230) ZjO 246) ZKR 118) ZtB 53) ZLN 214) ZdO 235) ZKJ 107) 55) ZUK 116) ZzE 68) ZEG 88) 86) ZyB 22) ZbK 102) 126) (R ZIP (R (R ZaX (R (R ZHP (R (R ZEV ZsA 46) Zqx 16) 48) ZvJ 112) 108) Ziy 24) 56) 62) 54) ZkC 184) 176) ZsA 46) 60) ZlX 124) Zqx 16) 48) ZvJ 112) 108) Ziy 24) 56) ZTN 220) ZDH 92) (R (R (R ZCN (R ZCP (R ZDP (R (R (R ZRC (R (R ZiR ZIz 3) ZrC 57) 58) ZHB 51) ZLy 28) 26) 23) 12) ZYF 90) ZeG 87) 204) 82) 83) ZEG 88) ZDH 92) ZzE 68) 86) ZyB 22) 55) ZUK 116) ZnX 20) ZtB 53) 54) ZkC 184) Ziy 24) ZfD 188) 176) ZsA 46) Zqx 16) 60) 48) ZvJ 112) 108) 56) ZlX 124) 84) ZnX 20) ZfD 188) ZtB 53) 54) ZkC 184) 176) ZsA 46) ZlX 124) Zqx 16) 48) ZvJ 112) 108) Ziy 24) 56) 76) ZRA 140) ZfD 188) ZtB 53) 54) ZkC 184) 176) ZsA 46) 60) ZlX 124) Zqx 16) 48) ZvJ 112) 108) Ziy 24) 56) 43) ZtB 53) 54) ZkC 184) ZfD 188) ZRA 140) 176) ZsA 46) Zqx 16) 48) ZvJ 112) 108) 60) ZlX 124) Ziy 24) 56
    have ZrX:= R ZRC (R (R ZrJ ZLW 74) ZlT 122) 58
    have ZsX:= R (R ZrX ZgD 188) ZbC 140
    have ZtX:= R (R ZJP (R (R ZyP (R (R (R (R ZIP (R (R ZUB ZsX 184) Ziy 24) 56) ZqX 110) Zox 16) ZLy 28) 12) (R (R ZIP (R (R ZaX (R (R ZJP (R (R (R ZHP (R ZrJ (R (R (R ZUB (R (R (R ZRC (R (R (R Zaa (R ZDP ZJL 90) 126) ZFy 26) ZTR 62) 28) ZkC 176) ZgD 188) 184) ZlT 58) Zqx 16) 122) 48) ZcF 74) ZMJ 112) 60) ZlX 124) 108) Ziy 24) 56) ZqX 110) 76) 60) ZlX 124
    have ZuX:= R ZCP (R (R (R ZjU ZNB 119) ZAA 111) ZxA 39) 23
    have ZvX:= R ZIP (R (R ZtX (R (R Zaa (R (R ZaX (R (R ZJP (R (R (R ZHP (R ZrJ (R (R (R (R ZDP (R (R ZRC (R (R (R (R ZKA (R ZVB ZuX 55) 47) ZUT 87) ZgD 184) ZfD 176) 188) ZFy 28) 26) ZJL 90) ZlT 58) Zqx 16) 122) 48) ZcF 74) ZMJ 112) 60) ZlX 124) 108) Ziy 24) 126) ZwB 62) 54) ZqX 110) 56
    have ZwX:= R (R (R ZKw (R ZSC ZhA 59) 11) ZgD 188) ZbC 140
    have ZxX:= R Zaa (R ZrJ (R ZKM ZkX 94) 74) 126
    have ZyX:= R ZsT ZlK 111
    have ZzX:= R ZHP (R (R ZKA ZuX 47) ZUT 87) 48
    have ZAX:= R ZyP (R ZJP ZsX 60) 12
    have ZBX:= R (R ZrX ZfD 188) ZRA 140
    have ZCX:= R (R ZJA ZBX 176) ZQz 46
    have ZDX:= R (R ZIP (R (R ZaX (R (R ZJP (R (R ZGP (R (R (R ZyP (R ZHP (R (R (R (R ZmX ZCX 54) ZAX 184) ZLy 28) Zox 16) 48) 12) ZIJ 112) ZKJ 76) 107) (R (R ZJP (R (R ZyP (R (R (R ZtX (R ZIP (R (R (R (R ZHP (R (R ZIP (R ZVB (R ZzX (R (R ZpX ZfD 188) ZRA 140) 176) 55) 56) (R (R (R (R ZKw (R ZKA (R ZSC ZgA 59) 47) 11) ZkC 176) ZgD 188) ZbC 140) 184) 48) (R (R ZJP (R (R ZyP (R (R (R ZIP (R (R (R ZVB (R (R ZKP (R (R ZFP ZyX 103) ZEz 39) 127) ZlU 63) 55) ZwX 184) Ziy 24) 56) Zox 16) ZLy 28) 12) ZvX 76) 60) ZlX 124) 112) Ziy 24) ZtB 53) 56) 54) Zox 16) ZLy 28) 12) ZvX 76) 60) ZlX 124) 43) 60) ZlX 124) 108) Ziy 24) 56) ZqX 110
    have ZEX:= R Zaa (R (R (R ZuW ZMR 95) ZdK 78) ZWJ 109) 126
    have ZFX:= R (R ZIP (R (R ZJP (R ZaX (R (R ZEP (R (R (R (R (R ZrJ (R (R (R ZHP (R ZEP (R ZJP (R ZIP (R (R (R (R ZKA (R (R Zaa (R ZCP (R ZKP (R (R (R ZVB (R (R ZWC ZgD 188) ZkW 59) 184) ZXM 128) Zcy 24) 127) 23) 126) ZzX 55) 47) ZrS 63) ZUT 87) ZTR 62) 56) 60) 96) 48) (R (R (R ZWC (R (R (R ZKP (R (R Zaa (R ZTW ZWW 90) 62) (R ZEP (R ZJU (R (R ZVI ZlI 94) ZXM 128) 78) 96) 126) 127) ZaS 95) ZFC 63) 59) ZkC 184) ZfD 188) 176) ZlT 58) 122) ZMJ 112) ZcF 74) ZVF 80) ZAH 92) 96) ZDX 32) 108) 60) ZlX 124) 56) (R ZaX (R (R ZHP (R ZIP (R (R ZJA (R (R ZEP (R (R (R (R (R ZIP (R (R ZEP (R ZmX ZfX 24) 96) ZDX 32) 56) ZkC 184) (R ZEX ZwB 62) 54) ZVF 80) ZAH 92) 96) ZDX 32) 176) ZsA 46) 56) 48) ZMJ 112) 108) 110
    have ZGX:= R ZEP (R ZIP (R ZVB (R ZUB (R (R Zaa (R (R ZAP (R (R (R (R ZXI (R ZKP (R (R ZCP ZJB 23) ZxI 87) 63) 95) ZDR 127) ZjI 94) ZFG 88) 86) ZyB 22) 126) ZwB 62) 54) 55) 56) 96
    have ZHX:= R ZaX (R (R ZEP (R (R (R (R (R (R ZFX (R (R (R ZrJ (R ZGX (R (R ZJP (R (R ZHP (R ZEP (R (R ZRC (R ZWC (R (R (R (R ZKP (R ZOA (R (R Zaa (R (R (R ZDP (R ZTI (R ZfW ZHy 20) 88) 26) ZXM 128) ZJL 90) 126) ZrA 62) 46) 127) ZdA 47) ZaS 95) ZFC 63) 59) 28) ZgD 188) 96) 48) ZlT 58) 60) ZkC 176) 184) 122) (R ZFX (R (R ZIP (R (R ZEP (R (R (R (R ZaX (R (R ZHP (R (R (R ZFX (R (R (R (R (R ZIP (R (R ZJP (R (R ZEP (R (R (R ZOA (R (R (R (R ZKP (R ZFP (R ZpT (R (R (R (R ZVB (R (R (R (R (R (R (R (R ZWC (R ZSC (R (R ZDP (R (R Zbw (R (R (R (R (R (R (R ZEP (R ZUz (R ZNz (R (R ZxC (R (R ZCP (R (R (R ZdB (R ZsW (R (R (R ZWx (R ZzD ZQy 30) 31) ZnD 61) ZIx 21) 29) 53) ZXw 141) ZeB 177) 23) (R (R ZVI ZEM 128) ZJM 94) 126) 62) ZcB 57) 53) 37) 96) ZsA 46) ZwA 45) ZxA 39) ZOz 165) ZAC 186) (R (R (R Zaa (R ZAP (R (R (R (R (R ZGR ZgI 94) ZFG 88) ZXM 128) ZdK 78) ZWJ 109) 86) 126) ZyB 22) ZwB 62) 54) 129) (R ZFP (R ZEP (R (R (R ZYS (R (R (R ZDR ZdS 94) ZEE 79) ZKE 88) 71) ZiJ 104) ZVJ 109) 96) 103) 102) 90) ZCy 26) 28) 58) ZdA 59) ZHz 51) ZIz 3) ZfC 151) ZiC 166) ZgD 188) ZJD 190) 184) ZjL 87) ZkL 55) ZzI 95) 119) 103) 127) ZAA 111) ZxA 39) ZAU 63) 47) ZVF 80) ZAH 92) 96) ZDX 32) 60) ZlX 124) 56) Zsw 6) Zrw 7) Zuw 24) Znx 14) 16) ZnJ 122) ZsA 46) 48) ZMJ 112) 108) (R (R (R ZUB ZEX 54) ZWT 62) ZkC 184) 176) ZVF 80) ZAH 92) 96) ZDX 32) 56) Zuw 24) 16) 110) Zuw 24) 16) ZAH 92) ZVF 80) ZcF 74) ZMJ 112) ZlX 124) 96) ZDX 32) 108
    have ZIX:= R ZyP (R (R ZHP (R (R ZIP (R ZPJ (R ZWT (R (R (R ZNw (R ZKw (R ZDP ZBw 26) 28) 10) ZVW 90) ZiA 11) 24) 107) 56) Zpx 16) 48) ZRA 140) 12
    have ZJX:= R ZyP (R ZHP (R (R ZEP (R ZJP (R ZPJ (R (R (R (R ZNw (R ZKw (R (R (R (R ZDP (R ZrH (R ZzP (R (R (R (R ZXI ZXR 80) ZHG 88) ZKG 93) ZgI 94) 84) 89) 90) ZOy 20) ZCH 92) ZBw 26) 28) 10) ZiA 11) ZBJ 123) ZCJ 75) 107) 60) 96) Zpx 16) 48) 12
    have ZKX:= R ZaX (R (R (R ZyP (R (R ZHP (R (R (R ZJA (R (R (R ZEP (R (R Zaa (R (R (R ZJX ZMR 95) ZdK 78) ZWJ 109) 126) (R ZaX (R (R (R ZyP (R (R ZHP (R (R (R ZJA (R ZIX ZDX 32) 176) ZsA 46) Zpx 16) 48) ZvJ 112) 12) ZHX 76) ZlX 124) 108) 62) 96) ZDX 32) ZRA 140) 176) ZsA 46) Zpx 16) 48) ZvJ 112) 12) ZHX 76) ZlX 124) 108
    have ZLX:= R (R ZRC ZIy 28) ZtC 58
    have ZMX:= R ZEP (R (R (R (R ZDP (R ZzP (R ZCR ZHG 88) 84) 90) ZOy 20) ZIy 26) ZCH 92) 96
    have ZNX:= R ZFP (R ZIP (R ZVB (R (R ZKP ZyX 127) ZlU 63) 55) 56) 103
    have ZOX:= R ZIP (R (R ZEP (R (R (R ZyP (R (R ZJP (R (R Zaa (R (R (R (R ZNX (R (R (R (R ZzP (R ZAP (R ZCP (R (R ZcS ZxI 95) ZzH 92) 87) 86) 84) Zcy 23) Zfy 22) Zhy 20) 24) ZEz 39) ZwX 184) ZMX 28) 126) (R ZIP (R (R ZEP (R (R (R (R (R ZUB (R ZYB (R (R (R ZzP (R ZCP (R (R (R ZTI (R ZFW ZeX 63) 128) ZxI 95) ZzH 92) 87) 84) Zcy 23) Zhy 20) 55) 24) ZmW 88) (R ZIP (R (R ZEP (R (R (R ZyP (R (R (R ZJP (R (R (R (R ZwX (R (R (R (R (R (R ZDP (R ZzP (R (R Zbw (R (R (R ZJP (R ZKP (R (R ZWC (R (R (R ZrJ (R ZdB (R ZIT (R (R (R ZWD ZeA 47) ZFB 55) ZjD 61) 11) 53) 74) ZqC 57) ZlT 122) 58) ZFC 59) 63) 60) (R ZxS ZzI 95) 127) ZeB 177) 129) ZHG 88) 84) 90) ZHz 51) ZIz 3) ZOy 20) ZIy 26) ZCH 92) 28) ZgD 188) ZbC 140) ZaE 191) 60) ZlX 124) ZKX 110) 12) ZHX 76) ZXF 80) 96) ZDX 32) 56) 184) ZwB 54) ZXF 80) 96) ZDX 32) 56) 62) 60) ZlX 124) 12) ZHX 76) ZXF 80) 96) ZDX 32) 56
    have ZPX:= R ZJP (R (R (R (R (R ZKP (R ZMK ZxT 111) 127) ZEz 39) ZIS 104) ZuS 63) ZgD 188) 60
    have ZQX:= R (R ZyP (R (R (R ZEP (R (R ZJP (R (R ZOX (R (R (R (R Zaa (R (R (R (R ZNX ZEz 39) ZPX 184) ZMX 28) ZjN 128) 126) (R (R ZyP (R ZOX (R (R (R (R (R ZIP (R (R ZEP (R (R (R (R ZJP (R (R ZUB (R (R (R (R (R (R (R ZFP (R (R ZKP (R (R ZWC (R (R (R Zbw (R (R ZdB (R (R ZWD (R (R ZpT (R ZYS (R ZnL ZFE 87) 71) 119) ZnK 111) 47) ZFB 55) 53) ZeB 177) 129) ZiS 61) ZqC 57) 58) ZFC 59) 63) ZFT 127) 103) ZHz 51) ZIz 3) ZEz 39) ZIS 104) ZgD 188) ZaE 191) 184) ZwB 54) 60) ZlX 124) ZKX 110) ZXF 80) 96) ZDX 32) 56) Zuw 24) Zpx 48) Zix 15) Zlx 14) 16) 12) ZHX 76) 62) Zpx 48) Zuw 24) 16) ZXF 80) 60) ZlX 124) 96) ZDX 32) ZKX 110) 12) ZHX 76
    have ZRX:= R (R ZpH ZxI 95) ZeG 83
    have ZSX:= R (R ZyP (R (R ZHP (R (R ZIP (R ZaX (R (R ZEP (R (R ZPJ (R (R (R (R (R ZVB (R (R (R ZzP (R ZCP (R ZRX ZzH 92) 87) 84) Zcy 23) Zhy 20) 24) (R ZaX (R (R (R (R ZPJ (R (R (R Zaa (R ZyP (R ZHP (R (R ZIP (R (R ZEP (R ZzX (R (R (R ZKP (R (R ZJX ZzI 95) ZgT 109) 127) ZRA 140) ZkU 63) 176) 96) ZDX 32) 56) Zpx 16) 48) 12) 126) (R (R ZyP (R (R ZHP (R (R ZaX (R (R (R ZTR ZIX 176) ZlX 124) ZDX 32) 108) Zpx 16) 48) ZQX 112) 12) ZHX 76) 62) ZAJ 111) 107) ZQX 112) ZlX 124) ZHX 76) 108) 55) (R (R ZKA ZfA 47) ZkC 176) 184) ZBJ 123) ZCJ 75) 107) ZlX 124) 96) ZDX 32) 108) 56) Zpx 16) 48) ZQX 112) 12) ZHX 76
    have ZTX:= R ZpH ZTL 123
    have ZUX:= R ZaX (R (R ZGP (R (R ZyP (R ZIP (R (R ZJP (R (R ZHP (R (R (R ZEP (R (R ZJA (R (R (R (R ZaX (R (R ZGP (R ZIP (R (R ZyP (R (R ZHP (R (R (R ZJA (R (R (R ZmX (R ZVB (R (R (R Zvw (R (R (R ZKz (R Zbw ZLz 129) 163) Zcw 3) ZZz 39) 7) ZSz 6) ZnB 51) 55) 54) ZQA 136) ZkC 184) 176) ZsA 46) Zpx 16) 48) ZIJ 112) 12) ZKJ 76) 56) 107) ZSX 43) 108) (R (R (R (R ZzP (R ZCP (R ZDP (R (R (R (R (R ZKw (R ZSC (R ZTX ZkF 75) 59) 11) ZIy 28) ZxI 95) ZeG 83) ZzH 92) 26) 87) 84) ZVW 90) Zcy 23) Zhy 20) 24) ZfD 188) ZRA 140) 176) ZsA 46) 96) ZDX 32) Zpx 16) 48) ZIJ 112) 60) ZlX 124) 56) 12) ZKJ 76) 107) ZSX 43) 108
    have ZVX:= R ZGw (R Zbw ZHw 129) 139
    have ZWX:= R (R ZVX Zfx 15) Zew 3
    have ZXX:= R (R (R ZDP (R ZzP ZYF 84) 90) ZOy 20) ZIy 26
    have ZYX:= R ZyP (R ZHP (R (R ZJP ZCX 60) Zpx 16) 48) 12
    have ZZX:= R ZIP (R (R (R ZEP (R (R (R (R (R ZaX (R (R ZGP (R ZIP (R ZJP (R (R (R ZyP (R (R (R ZEP (R (R ZmX (R (R ZAP (R (R ZYX (R (R (R (R ZGX (R ZzP (R ZkG ZPE 68) 84) 80) ZXX 82) ZOy 20) ZCH 92) 28) ZFG 88) 86) ZyB 22) 54) (R (R (R ZaX (R (R ZGP (R ZJP (R (R ZyP (R (R ZHP (R (R (R (R ZAX (R ZKA (R (R ZDP (R (R Zaa (R (R ZrJ (R ZIT (R ZWX ZkF 75) 11) 74) ZJL 122) 126) (R ZaX (R (R ZGP (R (R ZyP (R (R ZHP (R (R ZTR ZkC 176) Zpx 16) 48) ZIJ 112) 12) ZKJ 76) 107) ZSX 43) 108) 62) 90) ZIy 26) 47) 28) ZkC 176) ZbC 140) Zpx 16) 48) ZIJ 112) 12) ZKJ 76) 60) 107) ZSX 43) 108) ZlX 124) ZUX 110) 184) 96) ZDX 32) ZIJ 112) 12) ZKJ 76) ZUK 116) 60) 56) 107) ZSX 43) 108) ZlX 124) ZUX 110) (R (R (R (R (R ZzP (R ZAP (R ZCP (R (R (R (R ZXS (R ZmG (R (R (R ZXI (R ZAG ZtG 85) 94) ZIE 71) ZPE 80) 82) 68) ZxI 95) ZeG 83) ZzH 92) 87) 86) 84) Zcy 23) Zfy 22) Zhy 20) Zxw 88) 24) ZUK 116) 96) ZDX 32) ZlX 124) 56
    have ZaY:= R ZaU ZgI 90
    have ZbY:= R ZWI ZaY 94
    have ZcY:= R (R ZHP (R ZZX (R ZIP (R ZaX (R (R (R (R ZGP (R ZJP (R (R (R (R ZEP (R ZKP (R (R ZHS ZFT 103) ZXF 80) 127) 96) ZgE 63) ZsE 48) ZtE 32) 60) 43) ZLJ 124) ZIJ 107) ZvJ 110) 108) 56) 64) 112) (R ZZX (R ZaX (R ZIP (R (R (R (R (R (R ZJP (R ZEP (R Zaa (R ZKP (R (R (R (R (R (R (R ZoM ZaN 128) ZOL 123) ZBH 92) (R (R ZyP (R ZTK (R ZbY ZHG 88) 84) 12) ZzI 95) 116) ZBH 92) ZwJ 122) ZNJ 76) 127) 126) 96) 124) ZyE 128) ZjE 63) ZpE 62) ZxE 32) ZsE 60) 56) 108) 64) 48
    have ZdY:= R (R (R (R ZKP (R ZDF (R (R ZFP ZmK 103) ZIB 39) 79) 63) ZZH 93) (R (R (R ZDF (R ZYI ZZH 94) 93) ZFR 95) ZoK 79) 127) ZXF 80
    have ZeY:= R (R (R ZcY (R (R (R (R (R (R ZDP (R (R (R ZDP (R ZcY (R (R (R (R (R (R (R (R (R ZKK (R (R (R (R ZYI (R (R (R ZwS (R (R (R Zaa (R (R ZRU (R (R (R ZZB (R (R ZAP (R ZfV (R (R (R ZJx ZPx 150) Zhw 6) Zrx 18) 148) 22) ZdY 86) 55) (R ZcY (R (R ZDP (R (R (R ZYI (R (R (R Zaa (R (R (R ZyD (R (R ZWR (R ZDx (R (R ZDF (R (R (R ZtH ZeF 75) ZNG 89) ZOO 83) 79) Zqy 25) 19) 18) ZbT 93) 58) ZdC 148) ZJD 190) 62) Ziy 24) Zgz 30) 94) ZMR 95) ZJG 88) 26) ZSO 84) 120) 184) ZSO 84) 20) ZwB 54) 62) ZYT 126) Ziy 24) 111) ZeP 46) Zgz 30) 94) ZMR 95) ZUJ 109) ZZJ 78) 110) ZhP 48) ZmJ 104) ZLJ 108) ZkN 128) ZXF 80) ZJG 88) ZBH 92) ZIO 12) 120) 26) ZOT 90) (R (R ZzP (R (R (R ZwR (R ZoR (R ZlG (R ZoS ZnH 123) 83) 74) 75) ZRK 116) ZzE 68) 84) ZDy 20) 28) 26) ZIO 12) ZOT 90) ZLJ 108) ZkN 128) ZJG 88) 120) ZBH 92) ZXF 80
    have ZfY:= R ZZB ZJD 184
    have ZgY:= R ZyP (R (R (R ZhT ZMW 122) ZbC 140) ZJD 190) 12
    have ZhY:= R (R ZMR ZUJ 109) ZZJ 78
    have ZiY:= R (R Zaa (R (R ZDP (R ZsR ZnU 30) 26) ZOT 90) 62) ZBH 92
    have ZjY:= R ZcY (R (R (R (R (R (R (R (R (R (R ZcY (R (R (R (R Zaa (R (R (R (R (R ZDS (R ZSI (R (R (R ZKP (R ZCP (R (R (R ZZB (R (R (R ZuJ (R ZtJ (R ZKK (R (R (R (R (R ZbF ZGF 78) ZBO 10) ZpR 90) ZiY 76) ZsP 58) 48) 74) 122) ZhY 110) ZJD 190) 184) ZJB 55) Zcy 24) 23) 63) ZxI 87) ZxU 127) 94) 95) (R (R ZyP (R (R ZzP (R (R (R (R ZcY (R (R (R (R (R (R (R ZKK (R (R (R (R ZYI (R (R ZwS (R (R (R Zaa (R (R (R ZZB (R (R ZAP (R (R (R ZVE (R (R (R Zvw (R (R ZDF (R (R ZDP ZbT 26) ZFx 148) 93) ZdS 90) 136) ZMF 79) Zow 7) 71) ZCE 70) Zhw 6) 22) ZdY 86) 55) ZgY 184) ZwB 54) 62) ZYT 126) Ziy 24) 111) ZXJ 102) 94) ZMR 95) ZUJ 109) ZZJ 78) 110) ZhP 48) ZmJ 104) ZLJ 108) ZkN 128) ZXF 80) ZJG 88) 120) ZBH 92) ZJy 28) ZAE 68) 20) (R (R ZcY (R (R (R (R (R ZKK (R (R (R (R (R (R (R (R Zaa (R (R (R (R ZkM (R ZKP (R ZMW (R ZfY ZeX 55) 190) 63) 122) ZNV 127) ZRK 116) ZwB 54) 62) ZYT 126) ZJG 88) ZBH 92) Ziy 24) ZMR 95) ZUJ 109) ZZJ 78) 110) ZhP 48) ZmJ 104) ZLJ 108) ZkN 128) 120) ZXF 80) 84) 12) ZeY 76) 32) ZmJ 104) ZkN 128) ZwB 54) 62) ZYT 126) ZLJ 108) ZJG 88) 120) ZBH 92) ZXF 80) (R (R (R ZDS (R ZKK ZhY 110) 95) ZtP 48) ZmP 32) 60) ZXF 80) ZBH 92) ZJG 88) ZmJ 104) ZkN 128) ZLJ 108) 120
    have ZkY:= R ZzP ZDy 20
    have ZlY:= R (R ZEP (R (R ZcY (R (R (R Zaa (R (R (R (R ZDP (R (R (R ZnM (R ZkM (R ZyP (R (R (R ZKP (R ZzP (R (R (R ZZB ZgY 184) ZJy 28) ZLU 55) 20) 63) ZRK 84) ZOL 127) 12) 116) 123) ZOT 76) ZHL 122) 90) (R (R (R ZEP (R (R ZcY (R (R (R Zaa (R (R (R (R ZZB (R (R ZKP (R (R ZNV (R ZnM (R (R ZQS ZkY 28) ZRK 84) 122) 116) ZOL 123) 127) ZLU 63) 55) (R ZEP (R (R (R ZcY (R (R (R Zsz (R (R (R ZkM ZPU 116) ZDy 20) ZMW 122) 28) ZJD 190) ZhC 160) 120) Ziy 24) ZWy 30) 32) 184) ZkN 128) ZwB 54) 62) ZYT 126) ZLJ 108) 120) Ziy 24) 32) ZjY 96) ZaK 46) 26) ZkN 128) ZwB 54) 62) ZYT 126) ZLJ 108) 120) Ziy 24) 32) ZjY 96
    have ZmY:= R (R (R ZPS ZtC 58) ZFy 28) ZWy 30
    have ZnY:= R (R (R Zaa (R (R (R ZEP (R (R (R (R (R ZEP (R (R (R (R Zaa (R (R (R ZtJ (R ZDP (R (R (R ZyP (R (R (R Zsz (R ZJw ZAz 140) 160) ZCS 10) ZEy 28) 12) (R (R (R (R ZDP (R ZuJ (R (R ZEP (R (R ZcY (R (R Zaa (R (R (R ZjV (R (R ZZB (R (R ZKP (R ZNV (R (R ZzP (R (R ZQS ZrA 46) ZDy 28) 20) ZRK 84) 116) 127) ZLU 63) 55) (R ZJV (R ZcY (R ZjV (R (R ZUS ZkC 176) ZfU 47) 48) 120) 43) 184) 48) ZkN 128) ZwB 54) 62) ZYT 126) 120) Ziy 24) 32) ZjY 96) 122) 26) ZpR 90) ZlY 110) ZLJ 108) 76) ZWy 30) 26) 74) ZpR 90) ZlY 110) 62) ZYT 126) ZLJ 108) Ziy 24) 32) ZjY 96) (R (R (R (R ZyP (R ZDP (R ZZT (R (R ZQS (R Zsz (R (R (R ZtJ ZLW 74) ZAz 140) ZaK 110) 160) 46) ZWy 30) 122) 26) 12) ZyH 90) ZGH 76) ZIH 28) 92) (R ZcY (R (R (R (R (R (R (R ZtJ (R ZKK (R (R (R ZbF ZWF 76) ZUF 78) ZCO 10) 80) 74) ZpR 90) (R ZcY (R (R (R ZEP (R (R (R Zaa (R (R (R (R (R ZDP (R (R (R ZsJ (R ZyP (R (R (R ZJw (R (R (R ZZB (R Ztz (R (R (R (R ZKP (R (R ZiU (R ZPM ZyT 111) 43) ZOL 123) 127) ZcP 95) ZLU 63) ZTB 119) 31) 55) ZAz 160) ZgY 184) 140) ZLy 28) ZaF 10) 12) 74) ZOT 76) ZHL 122) 90) ZmY 26) ZaK 46) ZkN 128) ZwB 54) 62) ZYT 126) Ziy 24) 32) ZjY 96) ZLJ 108) 120) 110) ZtP 48) ZmJ 104) ZLJ 108) ZkN 128) 120) 60) Ziy 24) 32) ZjY 96) ZwB 54) 62) ZYT 126) ZLJ 108
    have ZoY:= R ZnY (R (R ZnY (R (R (R ZcY (R (R (R Zaa (R (R (R (R (R ZnY (R (R (R ZcY (R (R (R Zaa (R (R (R (R ZEP (R (R ZDS (R ZSI (R (R (R ZKP (R ZuJ (R ZKK (R (R (R (R (R ZZB (R ZyD ZJD 190) 184) ZIA 46) ZZO 30) ZIL 58) ZLU 55) 48) 122) 63) ZhY 110) ZxU 127) 94) 95) ZJG 88) 96) ZmJ 104) ZkN 128) ZwB 54) 62) ZYT 126) ZLJ 108) 120) Zww 80) Zuw 24) 16) (R (R (R (R ZnY (R (R (R ZcY (R (R (R Zaa (R (R (R (R (R (R (R ZyP (R ZKK (R (R (R (R (R (R ZDP (R (R (R ZZB (R (R ZKP (R (R ZNV (R ZnM (R (R (R (R (R ZSR (R ZzP (R ZsF (R (R (R (R ZzP (R ZDP (R (R ZWR (R ZAP (R ZWU Zsx 82) 86) 18) ZfV 22) 26) 20) ZDy 28) ZME 70) ZED 148) 68) 20) 190) ZqJ 74) ZyL 88) ZvL 118) ZRK 84) 122) 116) ZOL 123) 127) ZLU 63) 55) (R ZcY (R Zaa (R (R (R (R (R (R ZnM (R ZkM (R (R (R ZKP ZpV 63) ZRK 84) ZOL 127) 116) 123) ZMW 122) ZdC 148) ZiC 166) ZJD 190) ZhC 160) 62) 120) 184) ZWy 30) 26) ZZJ 78) ZaK 46) (R (R ZKK ZXJ 110) ZMJ 108) 102) ZeY 96) ZOT 90) 110) 76) Zqx 48) Zmx 14) Zox 12) ZmJ 104) ZkN 128) ZwB 54) 62) ZYT 126) ZLJ 108) 120) Zww 80) Zuw 24) 16) (R ZyP (R ZKK (R ZLK (R (R ZJV (R (R ZDP (R (R (R ZyD (R (R (R ZZB (R ZFP (R ZET ZLU 63) 103) 55) ZEz 39) ZJD 184) 190) ZtC 58) ZWy 30) 26) ZaK 46) 43) ZOT 90) 111) 110) 76) 60) Zqx 48) Zox 12) 32) ZmJ 104) ZkN 128) ZwB 54) 62) ZYT 126) ZLJ 108) 120) Zww 80) Zuw 24) 16) (R (R (R ZyP (R ZEP Zox 32) 12) ZBH 96) ZGH 76) 92) 16
    have ZpY:= R (R ZJP (R ZcY (R (R (R (R (R (R ZKK (R ZMK (R (R (R (R ZyP (R ZGP (R (R (R ZFP (R (R (R ZCP (R ZKP (R (R (R (R ZuS (R ZSD ZbE 191) 188) ZFC 59) Zkz 31) ZJB 55) 63) 23) ZFT 127) ZPT 87) 103) ZEz 39) ZLy 28) 43) 12) ZfP 47) ZIJ 107) ZMJ 76) 111) 108) (R ZcY (R (R (R (R (R (R (R ZJP (R (R (R (R (R (R ZLK (R ZYI (R (R ZyP (R ZUW (R (R ZdS (R (R (R (R ZGP (R ZFP (R ZKP (R (R (R ZSC (R ZZB ZgD 184) 188) ZFC 59) ZIB 55) 63) 39) 43) ZoK 127) ZmK 103) ZkK 107) 79) ZLy 28) 90) 12) (R ZcY (R (R (R (R (R (R ZYI (R (R (R (R Zaa (R (R (R (R ZLK (R (R (R (R (R (R (R (R (R ZyD (R (R (R ZZB (R (R (R (R ZKP (R (R (R ZSM (R ZEL (R (R ZSK (R ZDP (R (R ZkR (R (R (R (R ZDF (R ZYI (R (R ZAP (R (R (R ZnG ZrR 20) Zhw 6) ZYR 82) 22) ZZH 86) 94) 93) ZnH 83) ZmH 95) ZeF 79) 75) ZzE 68) 26) 84) ZdS 90) 116) 123) ZoK 79) ZaL 118) 127) ZdY 86) ZLU 63) ZTB 119) 55) ZJD 184) ZFD 150) 190) ZIO 12) ZmU 58) ZoY 124) Ziy 24) ZeP 46) ZZJ 78) ZUJ 109) ZMS 54) 111) ZvJ 108) ZmJ 104) ZhP 48) 62) ZXJ 102) Zgz 30) ZQU 125) 94) ZhY 95) ZpN 128) ZXF 80) ZJG 88) ZYJ 126) 120) 76) 94) 111) ZhY 95) ZMS 54) ZUJ 109) ZvJ 108) ZmJ 104) 60) ZoY 124) Ziy 24) ZJG 88) ZpN 128) ZXF 80) ZhP 48) 120) 110) ZhP 48) ZXF 80) ZpN 128) ZmJ 104) 120) 60) ZoY 124
    have ZqY:= R ZZB (R (R (R ZKP (R ZsV (R (R ZFP (R ZpT ZlK 111) 103) ZEz 39) 43) 127) ZLU 63) ZTB 119) 55
    have ZrY:= R ZGP (R ZyP (R ZlF ZFw 11) 12) 43
    have ZsY:= R ZcY (R (R ZKP (R (R (R (R Zaa (R (R ZJP (R (R ZKT (R (R ZCP (R (R ZPM (R (R (R ZSC (R ZGP (R ZeU ZfD 176) 43) 188) ZRL 107) ZSL 59) 123) ZGI 95) 87) ZLB 23) 39) ZFK 111) 60) ZoY 124) 62) ZYJ 126) ZTB 119) ZbN 128) 127) ZLU 63) 120
    have ZtY:= R (R (R (R ZJP (R (R (R (R Zaa (R (R ZDP (R (R ZyP (R (R (R (R (R (R (R ZcY (R (R (R ZZB (R (R (R ZKP (R (R (R (R ZcY (R (R ZKP (R (R (R ZJP (R (R ZLK (R (R (R (R ZDF (R ZFP (R (R (R (R ZCP (R (R ZrH (R ZtH (R (R (R (R ZSC (R ZzP (R ZDx ZbD 148) 20) 188) ZgG 19) ZeG 84) ZSL 59) 83) 123) ZrY 75) 87) ZLB 23) ZFI 95) ZKG 89) 39) 93) ZlK 103) ZoK 79) ZbS 107) 111) ZmJ 104) 60) ZoY 124) ZbN 128) 127) ZLU 63) 120) (R (R (R (R (R ZYS (R ZDF (R (R (R ZCP (R ZzG (R ZQM ZWH 125) 85) 87) ZFI 95) ZLB 23) 93) 39) ZRF 79) ZEK 111) ZSE 88) ZJE 71) 80) ZsY 48) ZbN 128) 127) ZLU 63) ZTB 119) 55) ZCW 184) ZmJ 104) 120) ZoY 124) ZvJ 108) ZZJ 78) ZUJ 109) ZMS 54) ZLy 28) 12) (R (R (R (R (R (R (R ZJP (R Zaa (R (R ZDP (R (R ZcY (R (R (R (R (R ZRC (R ZqY ZgD 184) 188) ZYV 28) ZXE 74) ZWF 80) ZmU 58) 120) ZvJ 108) 90) ZmY 26) 62) 60) ZoY 124) Ziy 24) ZpY 96) ZMS 54) ZaK 46) ZYJ 126) 76) 90) ZmY 26) 62) ZYJ 126) ZMS 54) ZaK 46) 60) ZoY 124) Ziy 24) ZpY 96
    have ZuY:= R (R (R ZDF ZrM 93) ZuU 79) ZSJ 109
    have ZvY:= R ZYW ZCS 10
    have ZwY:= R ZFP (R (R (R ZpT ZET 111) ZLU 63) ZTB 119) 103
    have ZxY:= R ZyP (R (R (R Zaa (R (R ZcY (R (R ZqY (R ZyP (R Zaa (R (R ZJP ZbW 60) ZmU 58) 62) 76) 184) Ziy 24) 120) ZwB 54) 62) ZoY 124) ZMJ 108) 76
    have ZyY:= R (R ZJP (R ZcY (R (R (R (R ZJP (R ZcY (R (R (R (R (R (R ZJP (R (R ZtJ (R (R ZDP (R (R (R ZyP ZvY 12) (R (R ZJP (R (R (R ZDP (R (R ZcY (R ZES (R (R (R ZtJ (R (R (R (R (R ZjV (R (R ZQK (R (R (R (R ZRC (R (R (R (R (R Zsz (R Ztz (R ZPA (R (R (R ZAP (R (R (R ZLM (R (R (R ZKP (R (R (R ZZB (R ZWD (R (R (R ZSw ZVy 14) ZTy 29) (R (R (R (R ZdB ZhB 177) ZEC 51) ZCC 57) ZtB 53) 141) 59) 54) Zlz 15) ZLU 55) 63) ZuY 127) ZuP 61) 125) ZpA 45) ZWK 118) 86) ZXy 94) ZUy 22) 46) 31) 30) ZgD 184) ZfD 176) ZbE 191) ZeD 160) 188) ZqP 47) ZMO 12) ZvP 62) 111) ZWE 78) 48) ZWF 80) ZmJ 104) Ziy 24) ZpY 96) 74) ZfT 58) ZgN 128) 126) 120) ZFy 28) 26) ZpR 90) ZtY 110) 60) ZoY 124) 76) ZFy 28) 26) ZfT 58) 74) ZpR 90) 60) ZoY 124) ZtY 110) (R (R (R ZyP (R ZGP (R (R (R (R (R (R (R ZCP (R (R ZZB (R (R (R Zaa (R (R (R (R Zbw (R ZAP (R (R ZxX (R ZdB (R (R (R (R ZRC (R ZDP (R (R (R (R Zsz (R Ztz (R ZKw (R ZJw (R (R (R (R (R ZLM (R ZKP (R ZoC ZsM 61) 127) 125) Zny 25) ZcA 41) Zkz 63) ZXy 94) 10) 11) 31) 30) ZhD 185) ZZC 140) ZqT 160) 26) 188) ZDC 59) ZJL 90) ZlT 58) 57) 122) ZeB 177) 86) 129) ZyB 22) ZtB 53) ZgN 128) 126) ZEB 118) ZwB 62) 54) ZwY 55) 23) ZPT 87) ZHz 51) ZIz 3) ZEz 39) ZwX 184) ZLy 28) 43) 12) ZIJ 107) ZMJ 76) 108) ZtY 110) ZpY 96) 120) 60) ZoY 124) Ziy 24) (R (R (R (R ZyP (R (R (R ZxY (R ZYV (R ZFS ZFy 26) 74) 28) ZbV 126) ZMJ 108) 76) Zqx 48) Zox 12) Zww 80) 16) 120) 60) ZoY 124
    have ZzY:= R ZAP (R ZZB ZyB 54) 22
    have ZAY:= R ZyP (R ZtJ (R ZNS ZGF 78) 74) 12
    have ZBY:= R ZyP (R ZKP (R ZJP (R ZuS (R (R (R ZSD (R ZKw ZeA 11) 47) ZZC 140) ZbE 191) 188) 60) 63) 12
    have ZCY:= R (R ZSD (R ZMK ZGA 111) 47) ZdR 48
    have ZDY:= R (R ZJP (R ZcY (R (R (R ZEP (R (R (R (R ZDS (R ZSI (R (R (R (R (R ZKP (R ZCP (R (R (R (R ZyP (R ZAY (R (R ZGP (R (R ZCY (R (R (R ZZB (R ZSC (R (R Zaa ZMX 126) ZwB 62) 28) 54) ZbE 188) ZaE 184) 191) ZaS 59) 43) ZIJ 107) 108) 12) (R (R ZEP (R (R ZcY (R (R ZDS (R (R ZCP (R (R (R ZKP (R (R (R (R ZSI (R (R (R ZES (R ZiW (R (R ZzY ZgD 184) ZjI 86) 188) 126) ZMJ 108) ZoY 124) 94) ZpN 128) ZhY 110) ZLU 55) 63) ZzI 127) Zcy 24) 23) ZxI 87) 95) ZJG 88) 120) ZXF 80) 96) ZyY 32) 76) Zcy 24) ZLU 55) 23) 63) ZhY 110) ZAI 31) ZxI 87) ZzI 127) 94) 95) ZXF 80) ZpN 128) ZJG 88) 96) ZyY 32) ZmJ 104) 120) 60) ZoY 124
    have ZEY:= R (R ZJP (R ZDY (R (R (R ZcY (R (R (R (R (R ZzP (R ZDP (R ZjT (R (R ZxY (R (R (R ZnR (R (R ZQK (R (R ZRC (R (R (R (R (R (R (R ZPA (R ZAP (R (R (R (R ZEL (R ZZB ZrP 55) 119) ZQz 54) ZWK 118) ZGG 88) 86) 46) ZfV 22) ZgD 184) ZfD 176) ZbD 148) ZSK 116) ZqP 47) 188) Zqx 16) 111) ZfT 58) 48) ZgN 128) ZYJ 110) 126) ZrF 12) 74) 26) 20) ZxH 90) ZDH 84) ZWF 80) ZmJ 104) 120) Ziy 24) ZNy 28) 92) 60) ZoY 124
    have ZFY:= R ZtJ (R ZvY ZfT 58) 74
    have ZGY:= R ZDY (R (R ZJP (R ZcY (R (R (R (R (R (R ZJP (R ZDY (R (R (R ZyP (R (R ZFY (R (R ZyP (R (R (R ZJP (R ZDY (R (R (R ZcY (R (R (R (R (R (R (R ZyP (R ZDY (R (R (R (R (R ZJP (R (R ZcY (R (R ZZB (R (R (R ZwY (R ZKP (R ZGT ZbS 107) 127) 39) ZsY 48) ZLU 63) 55) ZCW 184) 120) ZNy 28) 60) Ziy 24) Zox 16) ZMS 54) ZoY 124) 92) 12) ZEY 76) (R ZZB (R (R (R (R (R (R (R (R ZwY (R ZDF (R ZKP (R (R (R ZCP (R ZyG (R ZPM ZfH 123) 83) 87) ZFI 95) ZLB 23) 127) 93) 39) ZLU 63) ZTB 119) ZRF 79) ZHK 128) ZEK 111) ZSE 88) ZJE 71) 55) 80) ZCW 184) ZMS 54) ZUJ 109) ZZJ 78) 120) Ziy 24) ZNy 28) 92) 60) ZoY 124) Zox 16) 12) ZEY 76) 110) Zox 16) 12) ZEY 76) ZNy 28) 92) 60) ZoY 124) (R (R (R (R ZyP (R ZGP (R (R (R (R ZFP (R (R (R (R (R ZCP (R ZZB (R (R (R Zaa (R (R (R (R (R Zbw (R ZAP (R (R ZxX (R ZdB (R (R (R ZRC (R (R Zvw (R (R ZYS (R (R ZKP (R ZBY Zkz 31) 63) ZlK 127) 111) Zow 71) 7) ZYC 136) 188) ZDC 59) ZlT 58) 57) 122) ZeB 177) 86) 129) ZyB 22) ZSz 6) ZtB 53) ZgN 128) 126) ZEB 118) ZwB 62) 54) 23) ZHz 51) ZIz 3) ZwY 55) ZPT 87) 103) ZEz 39) ZwX 184) Zox 16) 43) 12) ZIJ 107) ZvJ 110) ZMJ 76) 108) ZNy 28) Ziy 24) ZmJ 104) 120) 60) ZoY 124) 92
    have ZHY:= R ZAY ZUW 110
    have ZIY:= R (R Zaa ZjX 126) ZwB 62
    have ZJY:= R ZZB (R ZwY ZEz 39) 55
    have ZKY:= R ZcY (R (R ZDY (R (R ZEP (R (R (R (R (R (R (R (R (R ZyP (R ZzP (R ZUI (R (R ZHY (R (R (R ZGP (R (R (R ZcY (R (R ZEP (R (R (R (R ZDY (R (R ZUI (R (R (R (R ZHY (R (R (R (R ZGP (R (R ZzP (R (R (R ZJY ZAX 184) ZCH 28) Zhy 24) 20) ZzH 84) 43) ZIJ 107) ZIY 54) ZvJ 110) 108) ZvH 90) ZAH 76) ZoY 124) 94) ZuH 95) 92) ZpN 128) ZXF 80) ZJG 88) 96) ZGY 32) 120) (R (R ZJY ZPX 184) Zpx 48) 16) ZIY 54) 43) ZIJ 107) ZvJ 110) 108) Zhy 24) 94) 20) 12) ZuH 95) ZzH 84) ZvH 90) ZAH 76) ZCH 28) ZXF 80) ZpN 128) ZJG 88) 96) ZGY 32) 92) ZoY 124) 120
    have ZLY:= R (R ZcY (R (R Zaa (R (R (R (R ZbX ZyB 22) ZdK 78) ZWJ 109) ZFL 122) 126) ZEB 118) 120) ZwB 62
    have ZMY:= R ZXT Zkz 23
    have ZNY:= R (R ZKP ZMY 63) ZOL 127
    have ZOY:= R ZnM ZNY 123
    have ZPY:= R ZcY (R Zsz (R Ztz (R (R Zaa (R (R ZOY ZeN 128) ZFL 122) 126) ZWy 62) 31) 30) 120
    have ZQY:= R ZcY (R (R ZHP (R (R (R (R (R (R ZJV (R ZDP (R ZTU (R (R (R ZcY (R (R ZHP (R (R ZJV (R ZTU (R (R (R ZDP (R (R (R (R (R ZcY (R (R ZHP (R (R ZJV (R ZTU (R (R (R (R (R ZDP (R (R (R (R (R ZcY (R (R ZHP (R (R ZTU (R (R (R (R (R ZPY (R (R (R (R ZZB (R (R (R ZKP (R (R (R ZnM (R ZSM (R ZYI (R ZQU ZxJ 126) 94) 125) 122) ZzI 95) ZOL 123) 127) ZLU 63) ZTB 119) 55) ZLY 54) ZlN 128) ZJG 88) 96) Ziy 24) Zqx 16) ZYA 160) ZkC 184) 176) ZsA 46) 48) ZKY 112) 120) (R (R (R Zsz (R Ztz (R (R (R (R (R Zaa (R ZAP (R (R (R (R (R ZNM (R (R (R ZKP (R (R ZWD ZLU 55) ZFC 59) 63) (R ZcY (R (R (R (R (R (R ZpM (R ZPM ZsL 119) 116) ZuY 111) ZxP 63) ZOL 123) ZFL 122) ZeN 128) 120) 127) ZwP 61) 125) ZWK 118) ZdK 78) ZeN 128) ZFL 122) 86) 126) ZcP 95) ZUy 22) ZaP 94) ZWy 62) 31) 30) ZNO 12) ZmP 96) 60) Ziy 24) Zqx 16) ZGH 92) 26) ZOT 90) ZfU 47) ZYA 160) ZZD 191) 176) 43) ZsA 46) 48) ZKY 112) 120) (R (R (R (R (R (R Zsz (R ZPY (R (R (R (R Zaa (R ZAP (R (R (R ZyV ZWK 118) ZeN 128) ZFL 122) 86) 126) ZUy 22) ZaP 94) ZWy 62) 60) 30) ZPF 79) ZSF 78) ZVF 96) ZSE 88) ZNE 70) 80) Ziy 24) Zqx 16) ZGH 92) 26) ZOT 90) ZYA 160) 176) 43) ZsA 46) 48) ZKY 112) 120) (R (R (R (R (R ZzP (R (R (R (R (R ZKP (R ZvU ZYM 128) 127) ZLV 63) (R (R (R (R ZsF (R ZkM ZqJ 122) 74) ZVF 80) ZlN 128) ZGH 92) 96) ZRK 116) ZzE 68) 84) ZBy 30) ZDy 20) ZFy 60) ZEy 12) 28) ZYA 160) 176) 26) 43) ZGH 92) ZOT 90) Ziy 24) Zqx 16) ZsA 46) 48) ZKY 112) 120
    have ZRY:= R ZDP (R (R ZcY (R (R (R (R (R (R (R ZAP (R ZYI (R (R (R (R (R ZJx (R ZpW Zqy 25) 18) ZaI 93) Zhw 6) ZyB 54) ZUy 30) 94) 22) ZMR 95) ZoW 86) ZlP 123) ZVF 80) ZhN 128) ZJG 88) 120) Ziy 24) 26
    have ZSY:= R (R ZqW ZSL 123) ZJI 95
    have ZTY:= R ZcW ZFC 43
    have ZUY:= R ZNM ZSY 125
    have ZVY:= R ZDP ZrW 26
    have ZWY:= R (R ZHP (R (R (R (R (R ZJP (R ZJA (R (R (R (R (R (R ZHP (R (R (R (R ZJP (R ZJA (R (R (R (R ZHP (R (R (R ZcY (R (R ZJP (R ZJA (R (R (R (R (R ZSC (R ZRC (R ZkT (R (R (R (R (R Zaa (R ZDP (R (R (R Zsz (R Ztz (R (R (R (R ZAP (R (R (R ZKP (R ZUY ZVM 128) 127) ZTY 63) ZWK 118) 86) Zoy 25) ZXy 94) ZUy 22) 31) 30) ZRY 96) ZWJ 109) 26) 126) ZWE 78) ZXE 90) ZmU 62) ZlT 122) 74) 58) 59) Ziy 24) ZYA 160) ZfD 188) ZVA 150) 176) 60) ZQY 124) 120) Zqx 16) ZsA 46) 48) ZKY 112) (R (R (R (R ZDP (R ZzP (R (R (R ZsJ (R (R ZuF (R (R Zaa (R (R ZyD (R (R (R ZAP (R (R ZAR (R ZcR ZiH 89) 83) ZYF 82) 86) Zbz 94) ZZy 22) 30) ZwB 54) 62) ZxJ 126) 75) ZkT 58) 122) ZzE 68) ZXE 74) 84) 90) ZKy 20) ZLy 12) ZFy 26) 28) ZID 190) 176) 60) ZQY 124) Zqx 16) ZsA 46) 48) ZKY 112) (R (R (R ZRC ZVY 58) ZxH 90) ZNy 28) 92) ZUA 148) ZfD 188) ZYA 160) 176) 60) ZQY 124) Ziy 24) Zqx 16) ZsA 46) 48) ZKY 112
    have ZXY:= R (R ZZB ZwB 54) ZLU 55
    have ZYY:= R (R ZBW ZfD 188) ZRA 140
    have ZZY:= R ZJA ZYY 176
    have ZaZ:= R (R ZHP (R (R (R (R ZyP (R (R ZJP (R ZZY ZLy 28) 60) (R (R ZyP (R (R ZHP (R (R (R ZcY (R ZIW (R (R (R ZHP (R (R ZyP (R ZIW (R (R (R (R (R ZJw (R (R ZsJ (R (R (R (R ZDP (R Zaa (R ZfS (R (R Zsz ZLY 96) ZWy 30) 54) 62) 26) ZIL 58) ZxJ 126) ZHL 90) 122) ZCS 74) 10) Ziy 24) Zqx 16) ZYA 160) ZRA 140) 176) 12) ZsA 46) 48) (R (R (R (R ZDP (R ZzP (R (R (R (R ZcY (R ZkM (R (R (R ZKP (R Zaa ZXY 62) 63) ZeN 126) ZYM 127) 128) 120) ZIH 92) ZRK 116) ZHL 122) 84) 90) ZJy 20) ZEy 26) ZLy 60) 28) ZkC 184) 176) 120) Ziy 24) ZsA 46) 48) ZKY 112) 12) ZWY 76) 124) 12) ZWY 76) Zqx 16) ZsA 46) 48) ZKY 112
    have ZbZ:= R ZNM ZWK 118
    have ZcZ:= R ZZB ZfL 55
    have ZdZ:= R (R ZyW ZPT 87) ZEz 39
    have ZeZ:= R (R ZHP (R (R (R ZaZ (R ZJA (R (R (R (R (R ZJP (R (R ZRC (R (R ZaZ (R (R ZGP (R (R ZJP (R (R ZHP (R (R (R ZJA (R (R ZSC (R (R (R ZKP (R ZRC (R (R (R (R (R (R (R (R ZcY (R (R (R ZcY (R ZDP (R (R Zaa (R (R (R (R (R Zsz (R Ztz (R (R (R (R ZAP (R ZbZ ZSY 125) 86) Zoy 25) ZXy 94) ZUy 22) 31) 30) ZRY 96) ZVM 128) ZdK 78) ZWJ 109) 126) ZtC 62) 26) 120) Ziy 24) (R (R (R Zsz (R Ztz (R (R (R Zaa (R (R (R (R (R ZbH (R (R ZDF (R (R ZFP (R (R ZPM ZxK 111) ZdL 119) 103) ZEz 39) 79) ZKG 93) 89) ZpI 94) ZVM 128) ZdK 78) ZWJ 109) 126) (R (R Zsz (R (R (R ZAP (R ZZG (R (R ZtW ZbG 18) ZYF 84) 82) 86) Zbz 94) ZdT 22) 30) Ziy 24) 62) ZJI 95) 31) 30) (R (R ZKP (R (R (R (R (R (R ZYI (R (R (R (R ZAP (R Zaa (R ZSM (R ZcZ ZxB 54) 119) 62) 22) ZQU 125) ZgI 126) ZeI 86) 94) ZcN 128) ZaS 95) ZVF 80) ZJG 88) Ziy 24) 127) ZIC 123) 96) (R (R (R Zsz Zvy 30) ZWO 96) Ziy 24) 26) 90) 120) Ziy 24) ZnJ 122) ZoJ 74) ZYA 160) ZUA 148) ZVA 150) ZkC 184) 58) 127) ZuS 63) ZIC 123) 59) ZfD 188) 176) Zqx 16) ZsA 46) 48) ZKY 112) 60) ZNJ 124) 43) ZKJ 107) 108) (R ZVY ZxH 90) 92) 58) Ziy 24) 60) ZNJ 124) ZYA 160) ZfD 188) ZUA 148) 176) 108) Zqx 16) ZsA 46) 48) ZKY 112
    have ZfZ:= R (R ZHP (R ZcY (R ZGP (R (R Zaa (R (R ZZB (R ZyD (R ZzD (R (R (R (R ZkA (R ZBU ZnA 45) 41) ZrB 53) ZqC 57) ZPC 59) 61) 58) 55) ZxB 54) 62) ZfU 47) 43) 120) 48) ZKY 112
    have ZgZ:= R ZcY (R ZaZ (R (R ZJP (R ZeZ (R (R ZzP (R (R (R (R ZDP (R (R (R (R ZHP (R (R (R ZJA (R (R (R (R (R (R (R (R (R (R (R ZxF (R ZAP (R (R ZfZ (R (R (R (R ZWV ZhN 128) ZgI 94) ZdK 78) ZWJ 109) 126) ZhF 11) 22) 75) ZdX 86) Zqz 30) ZVF 80) Ziy 24) ZnJ 122) ZoJ 74) ZKJ 107) ZID 190) ZbB 171) ZkC 184) 176) Zqx 16) ZsA 46) 48) ZKY 112) ZHH 92) ZLy 12) 90) ZFy 26) ZzE 68) ZIG 88) 84) ZKy 20) 28) 60) ZNJ 124) 108) 120
    have ZhZ:= R ZDP (R (R (R ZAP (R ZZG ZYF 82) 86) Zbz 94) ZZy 22) 90
    have ZiZ:= R (R ZAR (R ZaH ZiH 89) 83) ZYF 82
    have ZjZ:= R ZbH (R (R ZDF (R (R ZxF ZeF 75) ZPF 80) 79) ZKG 93) 89
    have ZkZ:= R ZaZ (R (R (R (R ZHP (R (R (R (R ZcY (R (R ZJP (R ZJA (R (R (R (R ZeZ (R (R (R (R (R ZzP (R ZDP (R (R (R (R (R (R ZcY (R ZaZ (R (R ZJP (R ZeZ (R (R ZzP (R (R (R (R ZDP (R (R (R (R ZHP (R (R ZGP (R (R (R (R ZJA (R (R (R (R (R (R (R (R (R Zaa (R (R Zuz (R (R ZxF (R (R (R (R (R (R ZZB (R (R (R ZKP (R (R (R ZKP (R ZDP (R ZzP (R (R (R ZbH (R (R ZDF (R (R ZQM ZQJ 111) ZRJ 125) 109) ZKG 93) 89) (R ZKP (R ZsI (R (R (R (R ZtH (R ZQM (R (R ZCK (R ZCP (R ZdJ ZLB 39) 23) 103) ZeG 87) 111) 83) ZTH 125) ZKG 89) ZCF 109) 93) 127) 94) (R ZKP (R ZDP (R ZzP (R (R ZAR (R ZaH (R ZZG (R (R (R ZDF (R ZSM ZRJ 125) 109) ZjH 123) ZPG 93) 94) 89) 83) ZYF 82) 84) 90) 127) 86) 84) 90) 127) (R (R ZlG (R ZkG (R (R (R (R ZCP (R ZAP (R (R ZKx (R ZMx Ztw 24) 6) ZRx 21) 22) 23) ZaG 18) ZYF 86) ZeG 87) 82) 83) ZxL 116) 128) ZJI 95) 127) ZLU 63) ZTB 119) 55) ZwB 54) ZPF 79) ZSF 78) ZTE 104) ZJE 71) 80) (R ZzP (R (R ZDP (R (R (R (R ZAP ZiZ 86) ZfZ 22) ZhF 11) ZHH 92) 90) ZzE 68) 84) 75) 31) ZhZ 30) 62) Ziy 24) ZnJ 122) ZoJ 74) ZYA 160) ZID 190) ZVA 150) ZbB 171) ZkC 184) 176) Zqx 16) ZsA 46) ZfU 47) 43) ZKJ 107) 48) ZKY 112) ZHH 92) ZLy 12) 90) ZFy 26) ZzE 68) ZIG 88) 84) ZKy 20) 28) 60) ZNJ 124) 108) 120) ZgZ 96) (R (R (R (R ZAP (R (R (R ZZB (R (R ZAP (R ZzP (R Zuz (R ZJx (R ZLx (R (R (R ZnG ZCT 83) ZRx 23) ZaG 82) 21) 18) 31) 84) 22) (R ZjZ ZpI 94) 30) 55) Zhw 6) ZyB 54) 22) ZcX 86) ZdK 78) ZWJ 109) 126) ZgZ 96) ZIG 88) ZzE 68) 90) 84) ZFy 26) ZKy 20) ZLy 12) ZHH 92) 28) ZkC 184) ZVA 150) ZYA 160) 176) 60) ZNJ 124) 120) Ziy 24) Zqx 16) ZsA 46) 48) ZKY 112) ZnJ 122) ZoJ 74) 108
    have ZlZ:= R (R ZHP (R (R (R ZaZ (R (R ZyP (R ZJA (R (R (R (R (R (R (R ZcY (R (R ZGP (R ZJw (R ZKw (R (R (R (R ZCP (R (R (R ZKS (R Zvw (R (R Zsz (R Zyz (R (R ZZB ZUx 55) ZLY 54) 31) 96) Zax 30) 7) 14) (R ZKS ZZw 14) 6) (R (R ZaZ (R (R ZGP (R (R ZHP (R (R (R (R ZJA (R (R ZPQ (R (R ZcY (R (R ZFP (R (R (R (R (R ZHP (R (R ZJA (R (R (R Zaa (R (R ZZB (R Zaa (R ZyP (R ZHP (R (R ZJA (R (R (R (R (R ZfS (R ZKw (R ZzD (R (R (R ZiR ZrB 53) ZEw 3) ZsC 57) 61) 11) 58) ZWy 30) ZEy 28) ZID 190) ZRA 140) 176) Zpx 16) 48) 12) 62) 55) ZwB 54) 62) Ziy 24) ZkC 184) 176) Zqx 16) 48) (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZyP (R (R ZJw (R ZKw (R Zsz (R (R (R (R (R ZSP (R ZMP (R ZNP (R ZOP (R ZPP (R ZQP (R ZRP (R ZUP (R ZXP (R (R ZaQ (R ZVP (R ZdQ (R (R ZgQ (R ZrQ (R ZjQ (R (R ZmQ ZpQ 786) ZvQ 796) 776) 285) 766) ZBF 93) 756) 79) 746) ZYP 271) 735) 725) 714) 704) 693) 683) 672) 259) 270) ZTy 29) ZDw 15) ZEw 3) Zyw 14) 30) 11) 10) ZEy 28) 12) ZYA 160) ZRA 140) ZbQ 736) ZeQ 747) ZhQ 757) ZkQ 767) ZnQ 777) ZqQ 787) ZuQ 797) (R (R (R ZZB (R (R (R ZdJ (R ZKP (R (R (R ZGU ZVR 94) ZEE 79) ZJE 80) 127) 71) ZLU 63) ZTB 119) 55) ZLY 54) ZJG 88) 96) ZxQ 807) ZzQ 817) ZBQ 827) ZDQ 837) ZFQ 847) ZHQ 857) ZJQ 867) ZLQ 877) ZNQ 887) ZOQ 897) ZdK 78) ZWJ 109) 126) Ziy 24) ZkC 184) ZkJ 104) 103) ZEz 39) 120) ZRQ 908) 307) ZHz 51) 176) ZkZ 76) Zqx 16) ZsA 46) 48) ZKY 112) 43) ZJJ 107) 108) (R ZTQ (R (R ZWQ (R ZSQ (R (R ZXQ ZcB 57) ZYQ 313) 53) 939) ZVQ 309) 929) 919) 26) 23) ZPT 87) ZEw 3) ZEz 39) 11) 10) 43) ZJJ 107) 120) Ziy 24) ZoJ 74) ZYA 160) ZRA 140) ZQA 136) ZkC 184) 176) 12) ZkZ 76) 108) Zqx 16) ZsA 46) 48) ZKY 112
    have ZmZ:= R (R ZJP (R (R ZHP (R (R ZyP (R (R (R ZJA (R (R ZRC (R ZSC (R (R (R (R ZJw (R ZKw (R (R (R (R Zyz (R ZPQ (R ZMP (R ZmT Zex 15) 259) 307) 31) Zew 3) ZoB 51) Zty 30) 11) 10) Ziy 24) ZYA 160) ZRA 140) 59) 58) ZfD 188) 176) Zqx 16) ZsA 46) 12) ZkZ 76) 48) ZKY 112) 60) ZlZ 124
    have ZnZ:= R ZKS Zew 3
    have ZoZ:= R ZzP ZCx 20
    have ZpZ:= R (R (R ZJP (R ZRC (R ZoZ Zwy 18) 58) 60) ZzH 84) ZBH 124
    have ZqZ:= R (R Zsz (R (R (R ZoZ (R ZcV ZEH 124) 84) Zry 18) Zty 58) 30) ZpZ 96
    have ZrZ:= R (R ZKS Zdw 3) Zax 14
    have ZsZ:= R (R ZoM ZOL 123) ZYM 128
    have ZtZ:= R (R ZHP (R (R (R ZcY (R (R ZaZ (R (R (R ZyP (R ZJA (R (R (R (R ZyP (R (R ZHP (R (R (R ZaZ (R ZJA (R (R (R (R (R (R (R ZJw (R ZKw (R (R (R ZHP (R (R (R ZyP (R ZaZ (R (R ZJA (R (R ZKw (R ZJw (R (R (R (R (R (R Zsz (R ZnZ Zax 14) 30) (R (R (R (R ZHP (R ZaZ (R (R ZyP (R (R (R ZJA (R (R ZKw (R ZJw (R (R ZcY (R (R ZPJ (R (R (R Zbw (R ZKS (R (R ZGw ZQw 15) ZHw 139) 14) 129) Zew 3) ZdP 43) 107) ZDO 75) 120) ZoJ 74) 10) 11) ZRA 140) 176) Zqx 16) ZsA 46) 12) ZkZ 76) 108) 48) ZKY 112) ZlZ 124) ZmZ 26) 96) ZmZ 26) Ziy 24) ZoJ 74) ZYA 160) 10) 11) ZRA 140) 176) ZsA 46) 108) 12) ZkZ 76) Zqx 16) 48) ZKY 112) (R (R ZDP (R (R (R ZzP (R Zsz (R ZDx ZrZ 19) 30) 20) ZvH 96) ZwH 84) 90) ZqZ 26) 92) 11) 10) Ziy 24) ZoJ 74) ZYA 160) ZRA 140) ZfD 188) ZUA 148) 176) 108) Zqx 16) ZsA 46) 48) ZKY 112) 12) ZkZ 76) (R (R (R (R (R ZJP (R ZDP (R ZzP (R (R (R ZGP (R (R (R (R ZCP (R (R ZKP (R (R (R ZZB (R ZgR (R (R (R Zaa (R (R (R ZoM ZGL 122) ZNH 92) ZeN 128) 126) ZQL 123) ZwB 62) 59) 54) Zkz 31) ZLU 55) 63) ZsZ 127) 23) ZPT 87) ZfU 47) ZEz 39) 43) ZRK 116) ZJJ 107) 84) 90) 124) ZJy 20) ZEy 26) ZLy 60) ZMy 92) 28) ZkC 184) 176) 12) ZkZ 76) ZnJ 122) 108) ZsA 46) 120) Ziy 24) Zqx 16) 48) ZKY 112
    have ZuZ:= R (R ZyU (R ZKP ZEA 63) 111) ZsV 127
    have ZvZ:= R ZRC ZHR 188
    have ZwZ:= R ZHP (R ZcY (R (R (R (R ZJP (R ZrJ (R ZGP (R (R ZvZ ZfU 47) ZlT 58) 43) 122) 60) ZKJ 107) ZcF 74) ZNJ 124) 120) 48
    have ZxZ:= R (R (R ZHP (R (R (R (R ZDP (R (R (R ZHP (R (R ZcY (R (R ZJP (R (R ZRC (R (R ZKA (R ZuZ ZfU 43) 47) ZfD 176) 188) ZfT 58) 60) (R (R ZtJ (R (R ZcY (R ZuJ (R (R (R ZHP (R (R (R (R (R Zaa (R ZTR (R (R (R (R (R (R (R ZZB (R ZfS (R ZBD (R Zsz (R Zyz (R ZAy (R (R (R (R (R (R (R (R Zjy (R ZpD ZsD 189) 153) ZnC 57) ZUO 89) ZrB 53) ZRy 29) ZnP 125) ZqA 45) ZLU 63) 25) 31) 96) 61) 46) 55) ZkC 184) ZXA 154) ZID 190) ZYA 160) ZWy 30) ZwB 54) 176) 62) ZIL 58) ZFL 126) Ziy 24) Zqx 16) 48) ZKY 112) ZpR 90) 122) 120) ZYE 10) 74) ZtZ 110) 124) 120) Zqx 16) 48) ZKY 112) ZtZ 110) 26) ZpR 90) ZwZ 108) Zqx 16) 48) ZKY 112) ZtZ 110
    have ZyZ:= R (R ZyP (R (R (R ZHP (R (R (R ZuJ (R ZtJ (R ZNS (R (R (R (R ZJP (R ZYW ZfT 58) 60) (R ZcY (R ZyP (R (R (R (R Zaa (R ZJw (R (R (R Zsz (R Zyz (R (R (R (R ZYI ZbP 95) ZlN 128) ZBH 92) ZJG 88) 31) 96) ZAz 160) ZWy 30) 140) 62) ZFL 126) Ziy 24) Zqx 16) 12) 120) 124) ZEF 80) ZCS 10) 78) 74) 122) ZAY 94) Zqx 16) 48) ZKY 112) ZtZ 110) 12) ZxZ 76
    have ZzZ:= R ZHP (R ZyP (R ZcY (R (R (R ZrJ (R ZGP (R (R (R ZJw (R ZKA ZRA 176) 140) ZfU 47) ZCS 10) 43) 74) ZJJ 107) ZwJ 122) 120) 12) 48
    have ZAZ:= R ZcY (R ZWX ZfU 43) 120
    have ZBZ:= R ZKw (R ZAZ ZkF 75) 11
    have ZCZ:= R ZJP (R ZHP (R ZyP (R (R (R ZHP (R ZyP (R ZcY (R (R ZJA (R ZKA (R (R ZGP (R ZBZ (R ZGP (R (R ZJP (R (R (R Zsz (R Ztz (R ZSC (R ZRC (R (R (R (R (R (R (R (R ZSw (R ZKC ZNC 187) 141) ZrC 57) ZTL 123) ZoB 51) ZQD 63) Zgx 15) ZTy 29) Zbx 14) 58) 59) 31) 30) ZZC 188) ZAz 160) 60) ZlA 45) 107) 140) 107) ZfU 43) 47) 46) Zqx 16) 120) 12) 48) (R (R (R (R Zsz (R ZJw (R ZRC Zty 58) 10) 30) ZfD 188) ZRA 140) ZYA 160) 176) Zqx 16) 12) 48) 60
    have ZDZ:= R ZzP (R ZJP (R ZcY (R (R (R (R ZRC (R (R ZAP (R (R Zaa (R ZKM ZWK 118) 126) ZlT 122) 86) ZbR 62) 58) ZfV 22) ZZC 188) ZGx 148) 120) 60) 20
    have ZEZ:= R ZcY (R (R ZyP (R (R (R ZHP (R (R (R ZyZ (R (R ZJP (R ZCZ (R (R (R ZHP (R (R ZyP (R ZyZ (R (R (R ZcY (R (R ZJP (R (R ZcY (R (R (R (R ZHP (R (R (R (R ZyZ (R (R ZJP (R ZyP (R ZrJ (R (R ZGS (R ZJw (R (R (R (R (R (R ZRC (R (R Zaa (R (R ZYI (R ZMM (R (R ZwM ZnP 61) ZzI 127) 125) 95) ZhN 128) 126) ZtC 62) 58) ZZC 188) ZGF 94) ZEF 80) ZAF 109) ZzF 93) 140) 78) ZCS 10) 74) 12) 60) ZzZ 124) 108) ZxZ 76) ZtZ 110) Zqx 16) 48) ZKY 112) ZJG 88) ZWO 90) 120) (R (R ZRC (R (R ZKw (R (R ZHR ZAZ 47) ZDO 75) 11) ZZC 140) 188) ZlT 58) 122) 60) ZzZ 124) 120) Zqx 16) ZtZ 110) 108) 12) ZxZ 76) 48) ZKY 112) (R (R (R (R (R ZJw (R ZKw (R (R (R (R ZrJ (R ZKA (R (R ZRC ZfD 188) ZlT 58) 176) 122) ZAZ 47) ZDO 75) ZCS 74) 11) 10) ZDZ 140) ZRI 128) ZPI 94) ZzH 84) 92) 96) 60) ZzZ 124) 108) Ziy 24) Zqx 16) 48) ZKY 112) ZtZ 110) 12) ZxZ 76) 120
    have ZFZ:= R ZHP (R ZyP (R ZcY (R (R ZJA (R ZKA (R (R ZGP (R ZBZ (R ZGP (R ZJP (R (R (R Zsz (R Ztz (R ZSC (R ZRC (R (R (R (R (R (R (R ZxC (R ZKC ZOC 187) 186) ZpC 57) ZlT 122) ZoB 51) ZTL 123) ZQD 63) ZwD 62) 58) 59) 31) 30) ZZC 188) ZAz 160) 60) 107) 140) 107) ZfU 43) 47) 46) Zqx 16) 120) 12) 48
    have ZGZ:= R (R (R ZHP (R (R (R (R ZyP (R (R ZDP (R ZpR (R (R ZJP (R (R ZFZ ZBX 176) (R (R ZHP (R (R ZyP (R (R (R ZDP (R ZpR (R (R ZcY (R (R ZJP (R (R ZJw (R ZKw (R (R (R ZrJ (R (R ZvZ ZLL 58) ZAZ 47) 122) ZDO 75) ZCS 74) 11) 10) (R (R ZHP (R (R (R (R ZDP (R ZpR (R (R ZcY (R (R (R ZJP (R (R (R (R (R ZJA (R ZKA (R ZSC (R ZRC (R (R (R (R (R (R (R Zyz (R (R (R Zaa (R ZxC (R (R (R (R ZKM (R ZdB (R ZKC (R (R ZZB ZFB 55) ZXK 54) 63) 53) 118) ZOC 187) ZBC 177) ZhN 128) 186) 126) ZwD 62) ZYO 94) 30) (R ZcY (R (R ZHP (R (R ZKA (R (R (R ZKC (R (R ZxC ZTR 62) ZOC 186) 187) ZQD 63) ZfU 43) 47) Zqx 16) 48) ZlP 123) 120) 31) ZoB 51) ZpC 57) ZlT 122) ZlP 123) ZfU 43) 58) 59) 47) 46) ZZC 188) ZRA 176) ZAz 160) Ziy 24) 60) ZAX 184) ZzZ 124) 120) Zqx 16) 108) 90) ZEZ 26) ZtZ 110) ZxZ 76) 48) ZKY 112) 140) 60) ZzZ 124) 120) Zqx 16) 108) 90) ZEZ 26) ZtZ 110) 12) ZxZ 76) 48) ZKY 112) 96) 60) ZzZ 124) 108) 90) ZEZ 26) 12) ZxZ 76) Ziy 24) Zqx 16) 48) ZKY 112) ZtZ 110
    have ZHZ:= R ZSD Zkz 31
    have ZIZ:= R (R ZHP (R ZcY (R (R (R ZGZ (R (R ZyP (R (R (R (R (R ZJP (R ZDP (R ZzP (R (R ZpR (R (R ZrJ (R (R (R ZGP (R ZKP (R (R ZrS (R (R (R (R ZIT (R (R (R (R ZCP ZHZ 23) ZhA 59) ZPT 87) ZEz 39) 11) ZRA 140) ZZD 191) ZLU 55) 176) ZfU 47) 63) 43) ZsZ 127) ZJJ 107) 74) ZRK 116) 108) ZHL 122) 84) 90) 124) ZJy 20) ZEy 26) ZLy 60) ZMy 92) 12) (R ZGZ (R (R (R ZHP (R (R (R ZcY (R (R ZHP (R (R ZuJ (R ZDP (R (R ZJP (R (R (R Zaa (R (R ZfS ZrA 46) ZwB 54) 62) ZIL 58) ZFL 126) 124) ZFy 60) 26) 122) ZpR 90) 48) (R (R (R (R ZJP (R ZrJ (R ZGP (R (R (R (R ZDP (R ZKA (R (R (R (R Zaa (R ZWC (R (R (R (R ZZB (R (R (R (R ZCP (R ZiR ZGB 53) 23) ZIz 3) ZPT 87) ZEz 39) 55) ZHC 51) ZDC 57) ZwB 54) 59) 62) ZkC 184) ZfD 188) ZJL 126) 176) 90) ZfU 47) ZlT 58) ZFy 26) 43) 122) 60) ZKJ 107) ZcF 74) ZNJ 124) 108) 120) Ziy 24) Zqx 16) 48) ZKY 112) ZtZ 110) 28) 76) 28) ZtZ 110) Zqx 16) 120) 48) ZKY 112
    have ZJZ:= R (R (R ZUR ZzI 95) ZAH 92) ZVF 80
    have ZKZ:= R (R ZOA ZzU 47) ZAU 43
    have ZLZ:= R ZJP (R ZHP (R ZcY (R (R ZJP (R ZHP (R (R ZSC (R ZKZ ZfD 176) 188) ZTY 59) 48) 60) (R (R ZGP (R ZTU (R ZuS ZfD 188) 176) 43) ZKJ 107) 108) 120) 48) 60
    have ZMZ:= R ZHP ZKZ 48
    have ZNZ:= R ZLZ (R ZJP (R (R ZMZ (R (R ZWC (R ZkT (R ZFS ZCy 26) 74) 58) ZfD 188) 176) ZTY 59) 60) 28
    have ZOZ:= R (R ZHP (R (R ZcY (R (R ZEP (R (R (R (R (R ZJP (R (R ZKP (R (R ZLZ (R ZNZ (R (R ZGP (R (R ZTU (R (R (R (R (R ZdR (R ZWD (R ZWC (R (R (R ZTI (R ZDP (R (R (R Zaa (R ZZB ZuD 54) 62) ZVW 24) ZhN 126) 90) 128) ZCy 26) ZAI 95) 58) 61) 31) ZkC 184) ZfD 188) ZZD 191) ZFC 59) 176) ZfU 47) 43) ZKJ 107) 108) 28) ZLU 55) 63) ZJZ 127) 60) (R (R ZEP (R (R (R (R ZHP (R (R ZcY (R (R (R (R (R ZPR (R (R ZJV (R (R ZKP (R ZTU (R ZCP (R (R (R ZZB Zcy 24) ZkC 184) ZLU 55) 23) 176) 63) ZxI 87) 43) ZxU 127) 95) ZLY 54) ZlN 128) ZNJ 108) ZJG 88) 120) ZsA 46) 48) ZKY 112) ZAH 92) ZVF 80) 96) ZIZ 32) 124) ZVF 80) ZAH 92) ZJG 88) 96) ZIZ 32) 120) ZsA 46) 48) ZKY 112
    have ZPZ:= R (R ZyP (R (R ZHP (R (R ZcY (R (R ZEP (R (R (R (R (R ZIW (R (R (R (R (R ZsJ (R ZZT (R (R (R ZZB (R (R (R ZKP (R (R ZMT (R (R ZtS ZCF 93) ZzI 95) 109) ZOL 123) 127) ZTB 119) ZLU 63) 55) ZVW 24) ZHF 78) 90) 74) (R Zaa (R (R ZEP (R (R ZcY (R (R (R (R ZHP (R (R (R (R (R ZDP (R ZyD (R ZnU (R (R (R (R (R ZWI (R ZMR (R (R (R (R ZKP (R ZCP (R (R (R (R ZZB ZdE 64) ZwB 54) Zcy 24) (R (R (R (R ZLP ZbJ 103) ZLB 39) ZJB 63) ZNB 119) 55) 23) 63) ZQJ 111) ZxI 87) ZzI 127) 109) 95) ZTF 78) ZTE 104) ZJE 71) Zdz 94) 80) 30) 26) ZIL 58) ZHL 90) ZJG 88) ZsA 46) 48) ZKY 112) ZBH 92) ZlN 128) 120) ZLY 54) 96) ZIZ 32) 62) 122) ZkC 184) ZID 190) ZPW 126) 176) ZLY 54) ZlN 128) ZBH 92) ZJG 88) 96) ZIZ 32) 120) ZsA 46) 48) ZKY 112) 12) ZOZ 76
    have ZQZ:= R (R ZzP (R ZEP (R (R ZcY (R (R ZKP (R (R (R ZMT (R ZUR (R ZWI (R (R (R (R (R ZQM (R ZkG ZsL 116) 119) ZWG 82) ZPE 68) ZQJ 111) ZRJ 125) 94) 80) 109) ZzI 95) ZcN 128) 127) ZJG 88) 120) ZvH 92) 96) 84) ZHF 78
    have ZRZ:= R (R ZRM ZQJ 111) ZRJ 125
    have ZSZ:= R (R ZHP (R (R (R ZyP (R (R (R ZJP (R ZJA (R (R (R ZEP (R ZUW (R (R ZcY (R (R (R ZWC (R (R (R (R ZKP (R ZUR (R (R (R ZMT ZRZ 109) ZTF 78) ZcN 128) 80) 127) ZaS 95) ZIC 123) ZFC 63) 59) (R (R ZJP (R (R ZyP (R (R ZHP (R (R (R ZJA (R (R (R ZBW (R (R (R (R (R ZUW (R (R ZcY (R ZkT (R (R (R ZQZ (R (R ZZB (R (R ZcY (R (R ZEP (R (R (R ZdR (R ZWD (R (R (R Zaa (R (R ZJT ZhN 128) ZWJ 109) 126) ZuD 62) ZAI 95) 61) 31) ZJG 88) ZvH 92) 96) ZfU 47) 120) (R ZEP (R (R ZcY (R (R (R (R (R ZMT (R ZUR (R ZFP (R (R (R (R (R ZXR (R ZcJ ZtK 111) 109) ZTE 104) ZdL 119) ZJE 71) ZCF 93) 103) 80) 109) ZEz 39) ZzI 95) ZcN 128) ZJG 88) 120) ZvH 92) 96) 127) 54) ZLU 55) 63) ZHF 78) ZPC 59) 74) 120) ZVW 24) 90) ZIZ 32) ZZD 191) ZkC 184) ZOy 20) 28) ZfD 188) ZRA 140) 176) ZsA 46) Zpx 16) 48) ZKY 112) 12) ZOZ 76) 60) ZPZ 124) 58) ZJG 88) 120) ZvH 92) 90) 96) ZIZ 32) ZfD 188) 176) 60) ZPZ 124) Zpx 16) 12) ZOZ 76) ZsA 46) 48) ZKY 112
    have ZTZ:= R ZcY (R (R ZyP (R (R ZHP (R (R (R (R ZEP (R (R ZJP (R ZUW (R (R (R ZJA (R (R (R (R (R ZGP (R (R ZWC (R (R ZaV (R ZEJ (R (R (R (R (R (R ZsJ (R (R Zaa (R (R ZKP ZXY 63) (R ZEP (R (R (R ZEP (R ZWI (R ZSI (R ZFR ZTF 78) 80) 95) 96) ZcN 128) ZJG 88) 96) 127) 62) ZxJ 126) 122) ZdS 94) ZIT 74) ZiF 79) ZkF 11) ZQJ 109) 75) 111) ZTL 123) 59) (R (R ZGP (R (R ZJP (R (R ZyP (R (R ZHP (R (R (R ZJA (R (R (R ZBW (R (R (R (R (R ZEP (R ZUW (R (R (R ZcY (R (R ZkT (R (R (R ZIT (R ZQZ (R (R (R (R ZFJ (R ZZB (R (R (R (R ZWD (R ZJT (R (R Zaa ZhN 126) ZuD 62) 128) 61) ZMR 95) ZEA 47) ZQJ 109) 54) 111) ZLR 127) ZLU 55) ZkF 75) 63) 11) ZHF 78) ZPC 59) 74) ZJG 88) 120) ZVW 24) ZvH 92) 90) 96) ZIZ 32) ZZD 191) ZkC 184) ZOy 20) 28) ZfD 188) ZRA 140) 176) ZsA 46) Zpx 16) 48) ZKY 112) 12) ZOZ 76) 60) ZPZ 124) 107) ZSZ 43) 58) 107) ZSZ 43) ZkC 184) ZfD 188) ZRA 140) 176) ZvH 92) ZVW 24) 90) 60) ZPZ 124) 96) ZIZ 32) ZsA 46) Zpx 16) 48) ZKY 112) 12) ZOZ 76) 120
    have ZUZ:= R (R ZHP (R (R (R ZyP (R (R ZTZ (R ZJA (R (R ZcY (R (R ZEP (R (R (R (R (R ZGP (R (R ZFP (R (R (R ZCP (R (R ZZB (R (R (R ZdJ (R ZKP (R ZxU ZJE 80) 127) 71) ZLU 63) ZTB 119) 55) Zcy 24) 23) ZkJ 104) ZPT 87) 103) ZEz 39) 43) ZJJ 107) ZLY 54) ZBH 92) ZJG 88) 96) ZIZ 32) 120) ZkC 184) 176) 108) Zpx 16) 12) ZOZ 76) ZsA 46) 48) ZKY 112
    have ZVZ:= R (R ZEP (R ZKP (R (R ZcY (R (R (R ZJP (R (R ZHP (R (R (R ZyP (R (R ZJA (R (R (R (R ZUR (R ZWI (R (R ZKw (R ZSC (R (R (R ZGP (R (R ZDJ (R ZrH (R (R ZXR ZRH 93) ZQJ 109) 89) 111) ZkF 75) 107) ZSL 123) (R ZKP (R (R ZJP (R ZyP (R ZKw (R ZSC (R (R (R ZrH (R (R ZXR ZRZ 109) ZRH 93) 89) ZIC 123) ZFw 75) 59) 11) 12) 60) ZzI 95) 127) 43) 59) 11) (R ZcY (R (R ZEP (R ZKP (R (R (R (R ZWI (R (R ZJP (R (R ZHP (R (R (R ZyP (R (R ZTZ (R ZJA (R (R (R (R (R (R ZzP (R ZDP (R (R (R ZJT (R (R ZAP (R (R (R Zaa (R (R ZQM ZcZ 119) ZxB 54) 62) ZQJ 111) ZRJ 125) 22) ZgI 126) 109) ZdX 86) ZVW 24) 90) 84) ZIy 26) ZOy 20) ZnJ 122) ZoJ 74) ZkC 184) 176) 108) Zpx 16) 12) ZOZ 76) ZsA 46) 48) ZKY 112) 60) ZUZ 124) 94) ZJG 88) ZzI 95) ZcN 128) 127) 96) ZIZ 32) 120) 28) 94) 80) ZJG 88) ZRA 140) ZfD 188) 176) Zpx 16) 12) ZOZ 76) ZsA 46) 48) ZKY 112) 60) ZUZ 124) ZcN 128) 120) ZzI 95) 127) 96) ZIZ 32
    have ZWZ:= R ZyP (R (R (R (R ZJw (R ZDP (R ZzP (R ZpZ Zhy 24) 20) 26) 10) ZzH 84) ZvH 90) ZPy 28) 12
    have ZXZ:= R (R ZEP (R (R ZHP (R ZcY (R (R (R ZyP (R (R ZTZ (R (R (R ZJA (R (R (R (R (R (R ZJP (R (R ZVZ (R (R (R ZcY (R (R ZEP (R (R (R ZHP (R ZyP (R (R (R ZJA (R (R (R (R (R ZJP (R (R ZVZ (R (R (R (R (R ZKw (R ZSC (R (R (R (R ZGP (R (R (R (R Zbw (R (R (R (R ZdB (R ZGw (R ZKz (R (R (R (R ZaA (R ZZB (R (R (R ZUz (R ZiR ZMz 53) 37) Ztw 6) ZpP 102) 24) 103) ZtB 54) Zdx 7) ZMz 37) 39) 15) 53) ZLz 163) ZHw 139) ZeB 177) 129) Zew 3) ZAZ 47) ZkF 75) 107) ZCC 57) ZEC 51) ZFC 43) 59) 11) ZZA 166) ZaB 167) ZkC 184) ZLU 55) 63) ZWZ 92) 60) ZUZ 124) ZUA 148) ZfD 188) ZRA 140) 176) ZsA 46) Zpx 16) 12) 48) ZKY 112) ZOZ 76) 96) ZIZ 32) 120) (R (R (R ZzP (R ZDP (R (R ZzY ZdX 86) ZVW 24) 90) 84) ZIy 26) ZOy 20) 28) ZLU 55) 63) ZWZ 92) 60) ZUZ 124) ZkC 184) ZUA 148) ZfD 188) ZRA 140) 176) ZoJ 74) ZnJ 122) 108) Zpx 16) 12) ZOZ 76) ZsA 46) 120) 48) ZKY 112) 96) ZIZ 32
    have ZYZ:= R ZcY (R ZFP (R (R ZEP (R (R (R ZxU (R (R ZdJ ZJE 71) ZdL 119) 80) ZJG 88) ZBH 92) 96) ZkJ 104) 103) 120
    have ZZZ:= R (R ZcY (R (R ZEP (R (R (R ZHP (R (R (R (R ZcY (R (R ZEP (R (R (R (R (R (R ZtJ (R (R ZyP (R (R ZGS (R ZSI ZEF 80) 78) ZAY 94) 12) (R (R ZuJ (R (R Zaa (R (R (R ZcY (R (R ZEP (R (R (R ZHP (R (R (R ZJV (R ZKP (R (R ZiY (R ZfY ZLU 55) 190) ZTV 24) 63) 43) ZJZ 127) ZVF 80) 48) ZKY 112) ZlN 128) 96) ZIZ 32) 120) ZIL 58) ZwB 54) 62) ZFL 126) 122) ZXZ 110) 76) 74) ZpR 90) ZJG 88) ZXZ 110) ZBH 92) ZlN 128) 96) ZIZ 32) 120) (R (R (R (R ZyP (R ZrJ (R ZGP (R (R (R (R ZKA (R (R (R (R ZNw (R (R (R (R ZCP (R (R (R ZKP (R (R ZSD (R ZZB (R (R ZWI ZIY 94) ZAI 95) 54) 31) ZLU 55) 63) ZYZ 127) Zcy 24) 23) ZPT 87) ZhA 59) ZEz 39) 11) ZkC 184) ZRA 140) ZZD 191) 176) ZfU 47) ZCS 10) Zpx 16) 43) 74) 12) ZJJ 107) ZwJ 122) ZNJ 76) 108) ZlN 128) ZBH 92) 48) ZKY 112) ZJG 88) 96) ZIZ 32) 120) ZXZ 110
    have Zaab:= R (R ZJP (R (R (R ZHP (R (R ZtJ (R (R ZDP (R (R ZyP (R ZZW Zpx 16) 12) (R ZcY (R (R ZEP (R (R (R ZES (R (R (R ZDP (R (R (R (R (R (R ZSI (R ZvW (R ZKP (R (R (R (R (R ZAP (R ZZB Zfy 24) 22) ZLU 55) ZgD 184) ZjI 86) ZIY 54) 63) 188) 94) ZJZ 127) ZVF 80) ZAH 92) ZJG 88) ZfT 58) 26) ZpR 90) ZhN 128) 126) ZZZ 124) ZXZ 110) 96) ZIZ 32) 120) 76) 26) ZfT 58) 74) ZpR 90) 48) ZKY 112) ZXZ 110) 60) ZZZ 124
    have Zbab:= R (R ZJP (R (R ZHP (R Zaab (R (R ZcY (R (R ZEP (R (R (R (R (R (R (R ZKP (R ZrJ (R ZGP (R (R (R (R ZWC (R (R (R (R ZdR (R ZrS (R (R (R ZXI (R ZZB ZIY 54) 94) Zuw 24) ZAI 95) 16) 31) ZgD 184) ZfD 176) ZbE 191) 188) ZFC 59) ZlT 58) ZLU 55) 43) 122) 63) ZKJ 107) ZcF 74) ZJZ 127) ZVF 80) ZAH 92) ZJG 88) 96) ZIZ 32) 120) ZXZ 110) 108) 48) ZKY 112) 60) ZZZ 124
    have Zcab:= R (R (R ZyP (R ZJP ZrX 60) 12) ZRA 140) ZfD 188
    have Zdab:= R ZtS ZcZ 119
    have Zeab:= R (R ZHP (R (R ZyP (R (R (R ZJP (R (R ZcY (R (R ZEP (R (R ZKP (R (R (R ZWI (R ZUR (R (R (R ZGP (R (R (R ZcY (R ZKP (R ZoT (R (R (R ZEP (R (R (R (R ZHP (R (R ZyP (R (R ZaR (R (R ZRM (R (R (R ZXR (R Zaa ZgT 126) 109) ZTR 62) ZTH 93) 125) ZCA 111) 47) Zpx 16) 12) Zbab 76) 48) ZKY 112) ZcN 128) ZzI 95) 96) ZIZ 32) ZRL 123) 39) 127) 120) (R (R Zcab (R (R ZDP (R (R Zdab ZYH 93) ZVW 24) 90) ZIy 26) 28) ZkC 184) 176) ZRL 123) 107) (R ZKP (R (R ZEP (R ZcY (R (R (R (R (R ZWI (R (R (R ZHP (R (R ZyP (R (R (R ZJP (R Zaab (R (R ZaR (R (R Zcab (R (R ZDP (R (R (R Zdab ZVW 24) (R ZPJ ZBJ 107) 123) ZYH 93) 90) ZIy 26) 28) ZkC 184) 176) ZfU 47) 108) 60) ZZZ 124) Zpx 16) 12) Zbab 76) 48) ZKY 112) ZIY 54) 94) ZcN 128) ZJG 88) ZXZ 110) ZzI 95) 120) 96) ZIZ 32) 127) 43) ZIY 54) 80) 94) ZzI 95) ZcN 128) 127) ZJG 88) 96) ZIZ 32) 120) ZXZ 110) 60) ZZZ 124) Zpx 16) 12) Zbab 76) 48) ZKY 112
    have Zfab:= R ZAP ZqR 22
    have Zgab:= R (R ZHP (R (R ZyP (R (R (R ZJP (R (R (R ZEP (R ZcY (R Zeab (R (R (R ZcY (R Zeab (R (R (R ZyP (R (R ZHP (R (R (R ZEP (R (R ZaR (R (R (R ZFP (R (R (R ZeJ (R ZpT (R ZCP (R (R (R (R (R ZSI (R (R (R Zaa (R ZZB (R (R Zfab ZaC 136) ZjI 86) 184) 126) ZIY 54) ZTR 62) 94) Zcy 24) ZtL 128) Zow 7) ZJE 80) 23) 119) 71) ZkJ 104) ZPT 87) 103) ZBA 39) ZEA 111) 47) ZJG 88) 96) ZIZ 32) Zpx 16) 48) ZKY 112) 12) Zbab 76) ZLU 55) 63) 120) (R (R Zcab (R (R ZDP (R (R ZZB (R (R (R (R Zaa (R (R ZKM ZJL 122) ZhN 128) 126) ZIY 94) ZEB 118) ZwB 62) 54) ZVW 24) 90) ZIy 26) 28) ZkC 184) 176) ZLU 55) 63) 120) 96) ZIZ 32) ZXZ 110) 60) ZZZ 124) Zpx 16) 12) Zbab 76) 48) ZKY 112
    have Zhab:= R ZZB ZYX 54
    have Ziab:= R ZcY (R (R ZHP (R (R ZEP (R (R (R ZJP (R (R ZyP (R (R Zgab (R (R (R (R ZzP (R (R (R (R ZHP (R ZcY (R (R ZyP (R (R ZJP (R (R (R Zgab (R (R (R ZaR (R (R ZGP (R (R ZEP (R (R ZzP (R (R (R ZKP (R ZoT (R Zhab ZXz 55) 39) 127) ZAX 184) Zhy 24) 20) ZzH 84) 96) ZIZ 32) 107) ZfU 43) 47) Zcab 176) ZPy 28) 92) Zpx 16) ZXZ 110) 60) ZZZ 124) 12) Zbab 76) 120) 48) ZKY 112) (R Zhab ZLU 55) 63) Zhy 24) 20) ZAX 184) ZzH 84) ZPy 28) 92) Zpx 16) 12) Zbab 76) 60) ZZZ 124) ZXZ 110) 96) ZIZ 32) 48) ZKY 112) 120
    have Zjab:= R ZHP (R (R (R (R Zaa ZfS 62) ZIL 58) ZxJ 126) ZsA 46) 48
    have Zkab:= R ZEP (R ZcY (R (R ZDS ZhY 95) ZXF 80) 120) 96
    have Zlab:= R ZhZ ZWy 26
    have Zmab:= R (R ZbT (R (R (R Zaa (R (R ZAP (R (R (R ZJx (R (R (R ZzP ZqS 84) Zrx 20) ZaL 118) 18) Zhw 6) ZAB 54) 22) ZmJ 104) 62) ZPx 150) ZZH 86) 148) ZJG 88
    have Znab:= R (R ZkM (R (R ZsF ZqJ 74) ZzE 68) 122) ZRK 116
    have Zoab:= R ZHP (R (R ZKP ZpK 127) ZoV 63) 112
    have Zpab:= R ZzP (R ZDP (R ZdG Zsx 18) 26) 20
    have Zqab:= R (R ZcY (R (R (R ZYI Zmab 94) ZhY 95) ZJG 88) 120) ZXJ 102
    have Zrab:= R ZJV (R ZHP (R (R ZcY (R (R ZLK (R (R (R ZDP (R (R Zaa (R (R (R (R (R (R (R ZzP (R (R (R (R (R (R ZFP (R (R (R (R ZCP (R ZKP (R ZDF (R (R (R ZeS (R (R (R (R (R ZAP (R Zbw (R (R (R (R ZTD (R ZzD (R ZZU ZUU 119) 54) 55) ZeR 61) ZeB 177) ZGG 88) 129) 86) ZfV 22) ZYD 191) ZHD 190) ZCz 148) 160) Zqab 96) Zkz 31) 93) 63) 23) ZmK 79) ZlK 127) ZPT 87) 103) ZHz 51) ZIz 3) ZEz 39) ZDy 28) Zgy 24) 20) Znab 84) Ziab 56) ZaK 46) ZZJ 78) ZUJ 109) ZWy 30) 62) ZbV 126) 26) ZOT 90) Zoab 47) 111) ZmJ 104) 120) ZWF 80) 112) 43
    have Zsab:= R (R ZDP (R ZJV (R ZcY (R (R ZHP (R (R (R (R (R (R (R Zaa (R ZLK (R (R (R Zrab (R (R (R ZzP (R (R (R (R (R ZDP (R Zaa (R (R (R ZJV (R (R ZyD (R (R ZXC (R (R ZKP ZyT 127) ZTY 63) 59) ZKD 188) 190) ZWy 30) 43) ZFy 28) ZtC 58) 62) 26) ZOT 90) (R (R (R ZAP (R (R ZZU (R ZzL (R (R (R ZWU (R (R ZtF (R (R (R (R ZKP (R ZzK (R (R (R (R (R (R ZXC (R Zwz ZeD 160) 188) ZWy 30) ZtC 58) (R ZCP Zkz 23) 31) ZgL 87) ZTY 59) 103) 63) ZyT 127) ZeF 79) ZgF 107) 75) ZME 68) 70) (R ZzP (R (R (R ZDP (R (R Zaa (R (R (R (R (R (R (R ZDF (R ZpW (R (R ZrH ZVO 89) ZeF 75) 25) 79) Zqab 93) ZhY 95) ZZJ 78) ZUJ 109) ZWF 80) ZWy 30) 62) ZFy 28) 26) ZOT 90) Zgy 24) 20) 96) ZZL 123) 116) 119) ZGG 88) 86) ZAB 22) ZBB 118) 54) Zgy 24) Zpab 82) 20) (R (R ZDP (R ZcY (R (R Zaa (R Zrab (R (R (R (R ZHP (R (R (R (R (R (R (R ZNU (R ZsF (R (R (R ZXC (R ZpM ZLC 123) 59) ZqJ 122) ZKD 188) 74) 190) ZzE 68) ZRK 116) Ziab 56) ZmJ 104) ZaK 46) ZWF 80) 112) ZWy 30) ZFy 28) ZtC 58) 60) 62) ZbV 126) 120) 26) ZOT 90) 84) ZFy 28) 60) Zoab 47) ZWy 30) 111) 62) ZWF 80) ZUJ 109) ZZJ 78) ZaK 46) ZmJ 104) ZbV 126) 112) Ziab 56) 120) 43) 26) ZOT 90
    have Ztab:= R ZcY ZOY 120
    have Zuab:= R Zyz (R (R Zaa (R (R ZoW ZdK 78) ZWJ 109) 126) ZWy 62) 30
    have Zvab:= R Zsab (R (R (R ZJV (R ZcY (R (R ZPA (R (R (R (R ZDP (R (R ZzP (R (R (R (R ZPY (R ZAP (R (R Zuab (R (R ZcY (R (R ZJV (R (R ZYI (R (R (R Ztab (R (R ZoR (R ZvF (R (R (R (R (R ZDF (R ZYS ZQJ 111) 109) ZEz 39) ZeF 79) ZIE 71) ZRE 104) 75) 68) ZqJ 74) 122) ZZH 93) ZIF 78) 94) Zoz 95) 43) ZJG 88) 120) ZVF 80) 31) ZVF 80) 86) 96) ZfV 22) ZDy 28) Zgy 24) 20) (R (R ZDP (R (R ZcY (R (R (R Znab (R ZkM (R (R (R (R ZzL (R Zjab (R Zaa ZBB 62) 54) 118) ZxJ 126) ZJK 112) ZTE 104) 122) 80) ZRK 116) ZIG 88) 120) Ziab 56) 26) ZOT 90) 84) 26) ZOT 90) ZYA 160) ZUA 148) 176) ZfU 47) 120) 43) ZsA 46) Zqx 16) 48
    have Zwab:= R Zaa (R (R (R ZyD ZBB 54) ZtC 58) ZWy 30) 62
    have Zxab:= R (R Zsz ZUy 30) Zey 24
    have Zyab:= R Zwab ZWK 126
    have Zzab:= R (R ZDP (R ZJV (R (R ZcY (R Zsab (R (R (R (R ZPA (R (R (R Zvab (R (R (R (R ZDP (R Zvab (R (R Zsab (R (R (R ZJV (R ZcY (R (R ZPA (R (R (R (R (R ZzP (R (R (R ZCx (R ZDx (R ZAP (R (R (R Zaa (R (R (R (R (R (R Zsz (R Ztz (R (R (R (R ZNM (R ZXC (R (R ZKP ZTY 63) ZSY 127) 59) 125) Zmy 25) Zsy 58) ZXy 94) 31) 30) ZoW 96) ZWK 118) ZdK 78) ZWJ 109) ZFL 122) 126) (R (R ZDP (R (R (R (R (R (R (R (R (R Zyz ZKy 28) Zgy 24) Zqx 16) ZvE 64) (R Zsz (R ZXC (R (R ZYI (R (R (R (R ZsH (R ZNG ZVO 25) 89) ZZH 93) ZLC 123) ZPO 83) 94) Zoz 95) 59) 96) 31) ZtC 58) ZWy 30) Zqx 16) ZFy 28) 26) Zgy 24) 62) ZGG 88) 86) 19) 18) ZfV 22) Zgy 24) 20) (R (R ZDP (R ZJV (R ZcY (R (R (R (R (R ZkR (R ZsF (R (R ZpM (R (R (R ZXC (R (R ZoG (R (R ZFP (R ZYR (R Zaa (R (R ZzL ZWK 118) ZkJ 104) 126) 86) 103) ZMU 62) 82) ZEz 39) 58) ZnH 83) ZQL 59) 123) ZqJ 122) 74) 75) ZzE 68) ZRK 116) ZIG 88) Ziab 56) 120) 43) 26) ZOT 90) 84) ZYA 160) ZfD 188) ZUA 148) 176) ZfU 47) 120) 43) ZsA 46) Zqx 16) 48) ZFy 28) 60) 26) ZOT 90) (R (R (R (R (R (R ZAP (R (R ZzL (R (R ZzP (R (R (R ZuG (R Zsz ZXy 30) 94) Zgy 24) Zpab 82) 20) ZRK 84) 116) Zyab 118) 86) Zxab 22) ZVF 96) ZTE 104) ZSE 88) ZNE 70) 80) ZFy 28) 60) ZID 190) ZYA 160) 176) Zqx 16) ZfU 47) ZsA 46) 48) 120) Ziab 56) 43) 26) ZOT 90
    have ZAab:= R ZcY (R (R (R ZCP (R ZzP (R (R ZxR ZzE 68) ZeG 83) 84) 87) Zgy 20) Zby 23) 120
    have ZBab:= R ZDF ZHT 79
    have ZCab:= R (R ZTD ZeR 61) Zkz 31
    have ZDab:= R (R ZDP (R Zzab (R (R ZJV (R ZcY (R (R (R (R ZHP (R (R (R (R Zaa (R (R (R ZcY (R ZHP (R ZJV (R (R (R ZLK (R (R (R ZDP (R (R Zaa (R (R (R Zzab (R (R (R (R (R (R ZzP (R (R Zsz (R (R (R ZoZ (R (R ZAP (R (R (R (R (R ZDP (R Zaa (R (R (R (R Zsz (R (R (R (R ZJV (R (R ZyD (R ZnM (R (R (R ZOw (R ZKP (R (R (R Zaa (R ZCU ZmV 14) 62) ZHz 51) ZDw 15) 63) 11) ZOL 127) Zwy 10) 123) 58) ZQS 122) 43) ZAz 140) ZBz 142) ZHD 190) 160) Zox 16) ZEy 28) ZWy 30) 62) 26) ZOT 90) ZAab 24) (R ZZU (R (R (R (R (R ZFP (R (R ZKP (R Zbw (R (R ZCP (R ZCab ZeB 177) 23) ZhL 55) 129) 63) ZPT 87) 103) ZHz 51) ZIz 3) ZyT 127) ZEz 39) 119) 54) ZGG 88) 86) ZfV 22) 18) ZYD 191) ZCz 148) 160) (R (R ZDP (R Zaa (R (R (R (R (R (R (R ZBab Zqab 93) ZAab 24) ZEy 28) ZZJ 78) ZUJ 109) ZWF 80) ZWy 30) 62) 26) ZOT 90) 96) 20) (R ZcY (R (R Zaa (R ZHP (R (R (R (R (R ZDP (R (R (R (R (R (R (R (R ZqS (R ZkM (R ZlM (R (R (R ZQS (R ZyF (R (R ZxR ZnH 83) ZEO 20) 75) 96) ZqJ 74) ZBB 54) 123) 122) 118) ZzE 68) ZRK 116) ZIG 88) Ziab 56) ZAab 24) Zox 16) ZEy 28) 26) ZOT 90) ZmJ 104) ZaK 46) ZWF 80) 112) 62) ZbV 126) 120) 84) Ziab 56) ZAab 24) Zox 16) ZEy 28) 12) ZaK 46) ZWy 30) 62) ZbV 126) 26) ZOT 90) Zoab 47) 111) ZmJ 104) ZWF 80) 43) 112) 120) (R (R (R ZmY (R Zsz (R (R (R (R (R ZxV (R ZNU (R (R ZsJ ZeM 122) ZCS 74) 116) 10) ZHD 190) ZeD 188) ZAz 140) ZuB 53) 160) 54) ZtC 58) ZKO 96) 60) ZWy 30) 62) ZaK 46) ZmJ 104) ZbV 126) 112) Ziab 56) ZAab 24) Zox 16) 120) 43) ZEy 28) 12) 26) ZOT 90
    have ZEab:= R ZcY (R (R (R ZDP (R (R ZzL (R ZkM (R Zjab ZHO 54) 122) 118) Ziab 56) 26) ZOT 90) ZJG 88) 120
    have ZFab:= R ZcY (R (R ZDP (R (R (R (R (R ZDP (R ZJV (R ZcY (R (R Zzab (R (R (R ZDab (R (R (R ZPA (R (R (R (R Zzab (R (R ZDab (R (R ZJV (R ZcY (R (R ZPA (R (R (R (R ZDP (R (R (R ZPY (R (R (R (R ZFP (R (R ZEab (R (R ZzP (R (R ZAP (R Zuab (R ZcY (R Zzab (R ZDab (R (R (R ZJV (R (R ZPA (R (R (R ZDP (R (R (R ZPY (R (R (R ZFP (R (R ZEab (R (R ZzP (R (R ZDx (R (R ZCP (R (R Ztab (R (R Zjab (R Zvw ZSz 6) 54) ZSx 7) 122) ZQA 136) 23) ZPT 87) 19) ZUA 148) 20) ZRK 84) 116) ZkJ 104) 103) ZEz 39) ZGO 112) 96) ZAab 24) ZEy 28) 26) ZOT 90) ZYA 160) 176) ZfU 47) 43) ZsA 46) Zox 16) 48) 12) 120) 31) 86) ZfV 22) 20) ZRK 84) 116) ZkJ 104) 103) ZEz 39) ZGO 112) ZVF 80) 96) ZAab 24) ZEy 28) 26) ZOT 90) ZYA 160) ZUA 148) 176) ZfU 47) 120) 43) ZsA 46) 48) Zox 16) 12) (R (R Ztz (R (R (R ZAP (R ZFP (R (R (R (R (R ZCP (R ZBL (R ZRT Zkz 63) 119) 23) ZkJ 104) Zyab 118) ZGG 88) ZPT 87) 103) 86) ZEz 39) Zxab 22) 31) ZKO 96) 60) ZID 190) ZYA 160) 176) ZfU 47) ZsA 46) 48) ZEy 28) Zox 16) 12) Ziab 56) 120) 43) 26) ZOT 90) ZAab 24) (R (R (R (R (R (R ZHP (R ZKP (R Zaa (R (R (R ZMZ (R (R ZLV ZYA 160) ZWy 30) 176) Zqx 16) ZsA 46) 62) 63) 48) ZeN 126) ZVK 116) ZlN 96) ZYM 127) ZkN 112) 128) ZAab 24) 26) ZOT 90) 120
    have ZGab:= R ZBab ZZH 93
    have ZHab:= R ZcY (R (R Zaa (R (R (R ZqS (R (R ZaL ZGab 86) ZBB 54) 118) Ziab 56) ZmJ 104) 62) ZJG 88) 120
    have ZIab:= R (R ZcY (R ZHP (R (R (R (R (R (R ZwS (R (R (R ZYI (R (R ZzP (R (R ZcY (R ZyP (R (R (R ZYI (R (R Zaa (R (R (R (R ZBab Zmab 93) Ziab 56) ZEy 28) ZWy 30) 62) ZHab 84) 94) ZXF 80) ZJG 88) 12) 120) Zgy 24) 20) ZHab 84) 94) ZhY 95) ZXF 80) 111) ZJG 88) ZZJ 78) ZXJ 102) ZUJ 109) ZYJ 126) 112) 120) ZFab 76
    have ZJab:= R ZyP (R ZcY (R Zaa (R (R (R (R (R Zsz (R (R (R ZJw (R ZoX (R (R (R ZsJ (R (R ZQS (R ZAD (R (R (R ZAP (R (R (R ZFP (R (R ZBL (R ZRT ZeR 63) 119) ZHz 51) 103) ZGG 88) ZEz 39) 86) ZBB 118) ZRR 22) 61) 54) ZIL 58) 122) ZeB 177) ZCS 74) 129) 10) ZHD 190) ZAz 140) 160) Ziab 56) Zox 16) ZEy 28) ZWy 30) 62) 120) 12
    have ZKab:= R ZXT Zby 23
    have ZLab:= R ZJab ZKab 24
    have ZMab:= R ZcY (R ZHP (R (R ZyP (R (R (R ZDP (R (R ZsJ (R ZkM (R ZnM (R (R (R (R ZzP (R ZGP (R (R (R ZJw (R (R (R Ztz (R Zyz (R (R (R (R ZYI Zgz 94) ZhY 95) ZXF 80) ZJG 88) 30) 96) Ztab 31) ZAz 160) 140) Zgy 24) ZJy 28) 43) 20) ZPL 107) ZRK 84) ZaF 10) 123) 116) 74) ZHL 122) 90) (R ZcY (R ZHP (R (R (R (R (R (R ZHP (R (R Zaa (R (R (R ZyP (R (R ZcY (R (R (R (R (R (R ZGP (R (R (R ZGP (R (R ZGJ (R ZlM ZDK 128) 111) ZPL 123) 107) (R (R ZGJ (R ZKP (R (R ZnM (R (R (R (R ZzP (R (R ZFP (R ZDF (R (R (R (R Zsz (R ZQS (R (R (R (R (R ZDx (R ZAP (R (R ZpS (R ZZU (R (R (R (R ZmL (R (R (R (R ZAG ZpG 85) ZEI 95) ZgG 83) (R (R Zvw Zmw 7) Zay 24) 23) 87) ZUU 55) ZHE 71) Ziw 6) 119) 70) ZGG 88) 86) 19) ZAB 22) ZBB 118) ZCz 148) Zzz 136) 54) 160) Zqab 96) Zpab 82) Zgy 24) 93) 39) ZHL 90) 20) ZkK 79) ZiK 103) ZEK 80) 122) ZRK 84) 63) 111) ZPL 123) 116) ZiU 127) 107) Ziab 56) Zox 16) ZaK 46) ZZJ 78) ZUJ 109) 120) ZEy 28) 12) ZFab 76) ZWy 30) 62) ZYJ 126) 112) (R ZLab ZIab 96) 43) ZFab 76) ZmJ 104) ZaK 46) ZYJ 126) 112) 120) 26) Zox 16) 12) ZFab 76) 112) 120
    have ZNab:= R (R ZyP (R (R ZcY (R ZHP (R (R (R (R Zaa (R ZMab (R (R (R ZDP (R (R ZsJ (R (R ZJw (R (R (R (R (R ZAP (R (R ZGP (R (R ZGJ (R ZpM (R (R (R ZDF (R ZzP (R (R (R (R ZCx (R ZcR ZbG 82) 18) Zgy 24) ZKG 89) ZbI 94) 20) 93) ZRK 84) ZkK 79) 116) 111) ZPL 123) 107) (R (R ZAP (R ZDP (R (R ZcY (R ZHP (R (R (R Zsz (R Ztz (R (R (R ZoZ (R (R ZcR (R (R ZDF (R (R ZLK ZHT 111) ZRF 80) 79) ZKG 93) 89) ZbG 82) 18) (R ZcY (R (R ZpM ZNY 123) ZRK 116) 120) 84) Zbz 94) 31) 30) ZKab 24) ZmJ 104) 112) 120) ZHL 122) 90) 86) ZdT 22) 43) 86) ZdT 22) (R ZcY (R ZHP (R (R (R ZwS (R (R (R ZYI (R ZdS (R (R ZFP (R ZGT ZkK 107) 39) ZmK 103) 79) 94) ZhY 95) ZXF 80) 111) ZJG 88) ZUJ 109) 112) 120) 96) ZGx 148) ZAz 160) 140) ZaF 10) 74) ZHL 122) 90) (R (R ZyP (R ZMab (R (R ZHP (R (R Zaa (R (R (R (R (R (R (R ZGP (R (R (R ZKP (R ZEJ (R (R ZKw (R (R (R (R ZeS (R ZAD (R ZXC ZND 59) 61) 31) ZZC 188) ZDD 190) ZAz 160) 140) ZkF 11) 75) 63) ZPL 123) ZiU 127) 107) (R ZcY (R ZLab ZmJ 104) 120) 43) (R ZMab (R ZHP (R (R (R (R (R ZcY (R (R (R ZyP (R (R (R ZwS (R (R (R (R (R ZYI (R ZGP (R ZZT (R (R (R ZDF (R ZzL (R (R ZaL ZjP 54) ZZH 86) 118) 93) ZeM 116) ZkK 79) 122) 107) 94) ZXO 90) ZIab 43) ZhY 95) ZXF 80) 111) ZJG 88) Ziab 56) 12) ZFab 76) ZmJ 104) 120) ZZJ 78) ZXJ 102) ZUJ 109) ZYJ 126) 112) 60) 96) ZtC 58) ZWy 30) Zox 16) ZaK 46) 62) ZYJ 126) 112) ZLy 28) 60) 12) ZFab 76) 26) ZLy 28) 60) 62) ZYJ 126) ZUJ 109) ZZJ 78) 112) 120) Zox 16) 12) ZFab 76
    have ZOab:= R (R ZEU (R (R Zaa (R (R ZcY (R (R ZeU (R (R (R (R (R (R ZFP (R (R (R Zbw (R ZpT (R ZCP (R ZKP (R (R ZCab ZgP 55) ZeB 177) 63) 23) 119) 129) ZKT 127) ZPT 87) 103) ZHz 51) ZIz 3) ZEz 39) ZkC 184) ZZD 191) 176) ZfU 47) 120) ZFK 111) 62) ZYJ 126) 43) ZFK 111
    have ZPab:= R ZyP (R (R ZcY (R (R ZsJ (R ZkM (R (R (R ZzP (R ZJw ZJy 28) 20) ZRK 84) ZaF 10) 116) 74) ZHL 122) 120) Zox 16) 12
    have ZQab:= R (R ZyP (R ZNab (R (R (R (R ZIW (R (R (R ZDP (R (R (R ZKw (R ZGP (R ZxW ZPL 123) 107) 11) (R (R ZyP (R ZNab (R (R ZcY (R (R (R ZIW (R (R (R (R ZKw (R ZJw (R (R (R (R (R ZsJ (R (R (R Zaa (R (R ZAD (R (R ZKP (R (R (R ZlM (R ZpH (R ZdZ ZRK 84) 83) 116) ZzI 95) ZOL 123) 127) ZaT 63) 61) ZWy 30) 62) ZIL 58) ZxJ 126) 122) Zyw 14) ZCS 74) ZFw 75) ZDw 15) 10) 11) ZEy 28) ZID 190) ZRA 140) 176) ZOab 112) Zox 16) 120) ZsA 46) 48) 12) ZFab 76) 43) ZEy 28) 26) ZPab 90) ZRA 140) 176) ZOab 112) Zox 16) ZsA 46) 48) 12) ZFab 76
    have ZRab:= R (R ZyP (R (R ZNab (R (R (R ZcY (R (R ZyP (R ZNab (R (R (R (R (R ZIW (R (R (R (R (R ZDP (R ZZT (R (R (R (R (R Zjab (R ZKw (R ZJw (R ZAP (R Zaa (R (R (R (R Zsz (R ZeS (R ZAD (R (R (R (R (R ZCP (R ZzP (R ZKP (R (R ZSU ZRK 116) ZeL 119) 127) 84) 87) ZaT 63) Zex 15) Zgy 20) Zby 23) 61) 31) 24) ZWy 30) ZGG 88) Zyw 14) 62) 86) 10) 11) 54) ZIL 58) ZxJ 126) Zxab 22) ZEy 28) 122) 26) ZPab 90) ZRA 140) ZID 190) ZYA 160) 176) (R ZNab (R (R ZEU (R (R ZcY (R (R (R (R ZyP (R ZNab (R (R (R ZeU (R (R (R (R ZDP ZJab 26) ZKab 24) ZPab 90) ZRA 140) 176) Zox 16) ZsA 46) 48) 12) ZFab 76) ZQab 96) ZmJ 104) 120) ZYJ 126) 43) ZFK 111) 48) 112) ZQab 96) Zox 16) ZsA 46) 48) 12) ZFab 76) 120) (R (R (R ZIW (R (R (R ZKw (R ZJw (R (R ZsJ (R (R (R ZXC (R (R ZGP ZxW 107) (R ZyP (R ZKw ZhA 11) 12) 43) 59) ZWL 123) ZIL 58) 122) ZCS 74) 10) 11) ZfD 188) ZRA 140) 176) (R ZyP (R (R (R ZEU (R ZcY (R ZyP (R (R (R (R (R (R ZeU (R (R (R ZKw (R ZJw (R (R (R (R (R Zsz ZLS 30) ZJab 26) ZCS 74) ZEw 3) ZKab 24) 10) 11) ZRA 140) ZYA 160) 176) ZsA 46) ZmJ 104) ZYJ 126) ZOab 96) Zox 16) 12) 120) 43) ZFK 111) ZLy 28) 12) 112) ZLy 28) 60) ZsA 46) 48) Zox 16) 12) ZFab 76
    have ZSab:= R ZcY ZTT 120
    have ZTab:= R ZcY (R (R ZyP (R (R ZRab (R (R ZHP (R (R ZIW (R (R (R (R ZyP (R ZcY (R ZRab (R (R ZHP (R (R ZIW (R (R (R (R (R ZGP (R (R ZmM (R ZEJ (R (R (R ZDP (R ZKw ZEy 28) 26) ZkF 11) ZHL 90) 75) 122) ZPL 123) 107) (R (R ZyP (R ZcY (R ZRab (R (R ZHP (R (R ZIW (R (R (R (R (R Zaa (R (R ZKP (R (R (R (R (R (R (R ZDP (R (R ZsJ (R ZmM (R (R (R (R ZJw (R (R ZzP (R (R (R ZCP (R (R (R Zuz (R ZgR (R (R (R (R ZAP (R (R ZFP (R ZeK (R ZpT ZQJ 111) 109) 103) (R (R ZCL ZYK 118) ZlJ 104) 102) 86) ZQB 39) ZUU 119) ZZy 22) 55) 30) Zkz 31) Zby 24) 23) ZSab 87) ZIG 88) 84) ZJy 20) 28) ZQL 59) ZaF 10) ZHF 78) 123) 74) ZHL 122) 90) (R Zaa (R ZyP (R (R (R (R ZoX (R ZKw (R ZJw (R ZeS (R (R (R (R (R (R ZsJ (R ZSw (R (R ZAD ZkD 61) ZIL 58) 45) 122) Ziz 29) Zyw 14) ZCS 74) ZDw 15) ZXw 141) 31) 10) 11) 129) ZWy 30) ZEy 28) Zox 16) 12) 62) 26) ZfU 47) Ziab 56) Zox 16) ZlN 96) ZVK 116) 63) ZYM 127) 62) ZeN 126) ZYA 160) ZID 190) ZRA 140) 176) ZsA 46) 48) ZkN 112) 128) 120) 12) ZFab 76) 43) Zox 16) ZVK 116) ZRA 140) 176) ZsA 46) 48) ZkN 112) 128) 120) 12) ZFab 76) (R (R ZhT ZLy 28) ZcM 122) 60) ZRA 140) 176) ZsA 46) 48) ZkN 112) 128) Zox 16) 12) ZFab 76) 120
    have ZUab:= R (R ZjU ZQB 39) ZUU 119
    have ZVab:= R ZeR (R (R Zbw ZIz 3) ZeB 129) 177
    have ZWab:= R (R ZcY (R ZEP (R (R (R ZHP (R (R (R ZJV (R (R (R ZPR (R (R ZTU (R ZKP (R ZSI (R (R (R (R (R (R (R ZCP (R ZDF (R (R (R Zaa (R (R ZTD (R ZSD (R ZVab ZJC 51) 59) 61) ZUab 55) 62) ZQJ 111) ZWJ 126) 109) 23) ZIF 78) ZZD 191) ZyI 79) ZAI 31) ZxI 87) ZOR 93) 94) 63) 176) ZfU 47) 95) ZVF 80) ZJZ 127) 43) ZlN 128) ZsA 46) 48) Zkab 112) ZJG 88) 96) 120) ZTab 32
    have ZXab:= R ZYZ ZEz 39
    have ZYab:= R (R ZSw ZkD 45) ZlD 29
    have ZZab:= R ZSU ZUU 119
    have Zabb:= R ZmL ZUU 55
    have Zbbb:= R ZeR ZfR 177
    have Zcbb:= R ZUD (R ZWD ZXx 55) 31
    have Zdbb:= R ZKP (R Zaa (R ZcY (R ZEP (R (R (R ZAL (R ZzL (R (R (R ZdR (R ZyD (R (R ZWI ZhI 94) ZAI 95) 30) 31) ZBB 54) ZUU 55) 118) 119) Ziab 56) ZJG 88) 96) 120) 62) 63
    have Zebb:= R ZcY (R (R ZEP (R (R (R ZHP (R (R (R ZyP (R (R ZIW (R (R (R ZGP (R (R ZEJ (R (R ZKw (R ZNw (R (R (R ZDP (R ZsJ ZHL 122) 90) ZCS 74) ZBw 26) 10) 28) ZkF 11) 75) ZPL 123) 107) (R (R ZcY (R ZEP (R (R (R ZHP (R (R (R ZyP (R ZIW (R (R (R (R (R (R Zaa (R (R (R (R (R ZcY (R ZEP (R (R (R ZHP (R (R (R (R ZyP (R ZIW (R (R (R (R (R (R (R (R (R ZKP (R (R ZDP (R (R ZQR (R ZsJ (R (R ZIT (R (R (R (R (R ZCP (R Zcbb (R Zaa Zbbb 62) 61) 23) ZPT 87) ZHz 51) ZEz 39) ZEw 3) 11) ZQL 59) 74) 123) ZHL 122) 90) (R ZcY (R ZyP (R (R ZKP (R Zaa (R ZEP (R (R (R (R (R ZKP (R Zaa (R ZcY (R ZyP (R (R (R ZKw (R ZJw (R ZoX (R (R (R (R (R (R ZsJ (R (R (R ZlM (R (R (R ZCD (R ZWD ZZab 55) 54) ZYab 61) ZQL 59) 123) (R (R ZcY (R (R (R (R ZzP (R (R ZCP (R (R (R ZpH (R ZqH (R ZoZ (R (R ZNG Zpy 25) ZuI 93) 18) 89) 95) Zay 24) ZyW 83) 23) ZPT 87) 20) ZEz 39) ZVL 123) ZRK 84) 120) ZHL 90) 116) ZIL 58) 122) ZXw 141) Zyw 14) ZCS 74) ZFw 75) ZDw 15) 129) 10) 11) ZJG 88) ZlN 128) 12) 120) 62) 63) (R (R ZzP (R (R (R (R (R ZEP (R (R ZSI (R ZWI (R ZlM (R (R ZXS ZlH 83) ZPE 68) 123) 95) 80) ZBH 92) 96) (R (R ZyD (R (R ZSU (R ZzL (R Zabb ZgJ 103) 104) 119) ZBB 118) 54) Zdz 30) 94) ZMU 58) ZRK 116) ZSab 87) 84) ZGy 20) 28) Ziab 56) ZJG 88) ZlN 128) 96) 62) 63) ZXab 127) 12) 120) 26) 63) ZXab 127) ZlN 128) ZPW 126) Zpx 16) ZID 190) ZZD 191) ZRA 140) ZUA 148) 176) 12) ZWab 76) ZsA 46) ZfU 47) 48) Zkab 112) ZJG 88) 96) 120) ZTab 32) (R (R ZDP (R (R ZsJ (R (R ZJw (R (R (R ZzP (R (R ZpM (R (R Zdbb ZgV 104) ZOL 127) 123) ZRK 116) 84) ZQC 58) ZOy 20) 28) ZaF 10) 74) ZHL 122) 90) (R ZyP (R (R (R ZKw (R ZXC ZhA 59) 11) ZtC 58) ZIy 28) 12) 26) 60) ZlN 128) Zpx 16) 62) ZPW 126) ZID 190) ZZD 191) ZRA 140) ZfD 188) 176) 12) ZWab 76) ZsA 46) 48) Zkab 112) ZJG 88) 96) 120) ZTab 32) 43) ZRA 140) 176) Zpx 16) 12) ZWab 76) ZsA 46) 48) Zkab 112) ZJG 88) 96) ZTab 32) 120
    have Zfbb:= R ZzP (R (R (R ZCP (R (R ZmG (R ZtH ZSG 89) 82) ZeG 83) 87) Zkz 23) Zmz 95) 84
    have Zgbb:= R ZCP (R (R ZcY (R Zsz (R Zyz (R (R (R ZKP (R (R ZsZ (R ZpH (R ZyW ZRK 84) 83) 116) ZOL 123) 127) Zkz 63) Zoz 95) 31) 96) 120) Zby 24) 23
    have Zhbb:= R ZcY (R ZzP (R (R ZKP (R (R ZSU (R ZzL (R (R (R (R ZXS (R ZmL ZeG 87) 83) ZkJ 103) ZRE 68) ZUU 55) 104) 119) ZBB 118) 63) ZIG 88) 84) 120
    have Zibb:= R ZKS Zaz 14
    have Zjbb:= R (R Zuz Zkz 31) Zby 24
    have Zkbb:= R ZCP ZSab 87
    have Zlbb:= R ZcY (R Zebb (R (R ZHP (R (R (R ZGP (R ZTU (R (R (R (R ZyP (R (R (R (R (R ZcY (R Zebb (R (R ZHP (R (R (R ZGP (R ZTU (R (R (R (R ZyP (R (R (R (R ZcY (R Zebb (R (R (R (R (R ZGP (R (R ZHP (R ZyP (R (R (R (R ZTU (R (R (R (R (R ZcY (R ZyP (R (R (R (R ZFP (R (R (R ZCP (R (R (R ZyP (R ZKw (R ZJw (R (R Zgbb ZLS 30) ZFw 75) 10) 11) 12) (R (R ZzP (R (R (R ZoM (R (R ZAL (R (R ZKP (R ZHZ ZUU 55) 63) ZQL 59) 119) ZsZ 127) 123) ZRK 116) ZIG 88) 84) ZJy 20) 28) (R ZCP (R (R ZcY (R ZyP (R (R (R ZKw (R ZJw (R (R Zgbb (R (R (R (R Zaa (R ZAP (R ZoZ (R (R (R ZzL ZRK 116) ZGG 88) ZWK 118) 84) 86) 126) Zry 18) ZUy 22) ZWy 62) 30) ZFw 75) 10) 11) ZEy 28) Ziab 56) 12) 120) Zby 24) 23) 26) 23) ZkJ 104) ZPT 87) 103) ZIz 3) ZEz 39) Ziab 56) 12) 120) ZUA 148) ZRA 140) ZZD 191) ZYA 160) 176) ZsA 46) ZfU 47) Zpx 16) 12) 48) ZvJ 112) 43) ZJJ 107) ZNJ 76) ZoJ 74) ZnJ 122) 108) 120) (R (R (R ZKw (R ZJw (R (R (R (R ZcY (R (R ZFP (R (R ZKS (R (R ZCP (R (R (R Zsz (R Zyz (R (R (R ZAL ZRT 119) Zkz 63) ZJG 88) 31) 96) Zby 24) Zax 30) 23) ZkJ 104) 14) ZPT 87) 103) ZEz 39) 120) Ziab 56) (R (R ZGP (R (R ZyP (R ZcY (R (R ZHP (R (R ZTU (R (R (R (R ZKw (R ZJw (R (R (R ZMP (R (R (R (R ZPQ (R ZXC ZmT 58) 307) ZhA 59) ZHz 51) ZDw 15) 259) ZEw 3) ZfD 188) 10) 11) ZLy 28) Zpx 16) ZRA 140) 176) ZsA 46) 48) ZvJ 112) 120) 12) ZNJ 76) 43) ZJJ 107) 26) ZEw 3) 10) 11) ZLy 28) ZjM 116) 60) ZoJ 74) Zpx 16) 12) ZNJ 76) ZYA 160) ZRA 140) 176) 43) ZJJ 107) ZsA 46) 48) ZvJ 112) 108) 120) (R (R (R (R (R (R ZKP (R Zaa (R (R Zaa (R ZyP (R ZGP (R ZKw (R ZJw (R (R (R (R (R Zgbb (R Zsz (R ZeS (R (R (R ZpH (R ZzP ZeG 84) 83) Zgy 20) ZHI 95) 31) 24) 87) Zibb 30) (R ZGP (R ZyP (R ZcY (R ZKw (R (R Zaa (R (R Zgbb ZTT 87) ZWy 30) 62) ZFw 75) 11) 120) 12) 43) 26) ZFw 75) ZEw 3) 10) 11) 43) 12) 62) (R (R (R ZzP (R (R Zkbb Zjbb 23) ZhZ 30) 84) ZEy 26) ZJy 20) 28) 62) 63) ZXL 123) ZeN 126) ZlN 96) ZYM 127) ZhM 60) 128) ZnJ 122) ZoJ 74) Zpx 16) 12) ZNJ 76) ZYA 160) ZRA 140) 176) 43) ZJJ 107) ZsA 46) 48) ZvJ 112) 108) 120
    have Zmbb:= R ZcY (R ZEP (R (R (R (R ZgX ZMR 95) ZdK 78) ZWJ 109) ZJG 88) 96) 120
    have Znbb:= R (R (R (R (R (R ZYS ZBK 111) ZQF 79) ZTE 104) ZJE 71) (R ZeJ ZQJ 111) 109) ZJE 71
    have Zobb:= R (R ZDP (R Zebb (R (R (R ZcY (R ZEP (R (R (R ZHP (R (R (R ZGP (R ZTU (R (R ZyP (R (R (R (R ZcY (R ZEP (R (R ZHP (R ZGP (R (R (R ZFP (R (R (R ZCP (R (R ZSI (R (R (R (R ZFP (R ZEP (R ZJT (R (R ZSI (R (R ZDF (R (R (R ZeK (R ZYS ZiJ 104) 102) ZLF 71) ZgI 126) 79) ZtT 111) 94) ZOR 93) 95) 96) 103) (R ZAP (R (R ZeJ (R ZgS Zow 7) 71) ZQJ 111) 22) 109) ZeI 86) ZIF 78) 94) (R ZFP Znbb 103) 80) 23) ZkJ 104) ZPT 87) 103) ZsA 46) ZfU 47) 43) 48) ZJG 88) 96) 120) ZEz 39) ZXab 127) Zpx 16) 12) ZQA 136) 176) 43) ZJJ 107) ZsA 46) 48) ZvJ 112) ZlN 128) 96) 120) Zlbb 32) ZNJ 76) 108) 90) (R (R Zebb (R (R (R ZHP (R (R (R ZyP (R (R ZcY (R (R ZGP (R (R ZTU (R (R (R (R ZEP (R (R (R ZKw (R (R Zaa (R ZcY (R (R (R (R (R (R Zbw (R ZCP (R ZKP (R (R Zcbb ZeR 61) ZeB 177) 63) 23) 129) ZYZ 127) ZPT 87) ZhA 59) ZHz 51) ZEz 39) 120) 62) ZEw 3) 11) Zmbb 126) ZlN 128) 96) Zlbb 32) ZRA 140) ZZD 191) 176) ZfU 47) 43) ZJJ 107) 120) Zpx 16) 12) ZNJ 76) ZsA 46) 48) ZvJ 112) ZnJ 122) 108) (R Zebb (R (R (R (R ZcY (R ZEP (R (R (R ZHP (R (R ZGP (R ZyP (R (R (R (R ZzP (R (R ZoM (R (R (R (R ZKP (R ZcY (R ZEP (R (R ZHP (R ZGP (R (R (R (R ZFP (R (R ZAL (R (R ZgR (R (R ZTI Znbb 80) ZAI 95) 31) ZUU 55) 119) ZkJ 104) 103) Ziab 56) ZsA 46) ZfU 47) 43) 48) ZJG 88) 96) 120) 63) ZEz 39) ZQL 59) ZsZ 127) 123) ZRK 116) 84) ZIy 60) ZGy 20) Zpx 16) 12) 43) ZJJ 107) 48) ZvJ 112) ZlN 128) 96) 120) Zlbb 32) ZNJ 76) ZnJ 122) 108) 28) 26
    have Zpbb:= R (R ZHP ZsA 48) ZaK 112
    have Zqbb:= R (R ZyP (R (R (R ZZT ZgM 108) ZbM 122) ZyH 90) 12) ZGH 76
    have Zrbb:= R (R Zobb (R (R Zobb (R (R ZyP (R (R ZEP (R (R ZzP (R (R (R (R ZDP (R (R (R Zobb (R (R ZEP (R (R ZzP (R (R (R ZyP (R (R (R ZDP (R (R (R ZcY (R ZZT (R (R (R (R Zaa (R (R Zsz (R (R (R ZIW (R ZNU ZmJ 104) 112) ZHD 190) ZYA 176) 160) ZWy 30) 62) ZdM 116) ZIL 58) ZxJ 126) 122) 120) Ziab 56) ZIH 28) 26) ZyH 90) Zox 16) 12) ZGH 76) Zgy 24) 20) ZEH 84) 32) ZBH 96) 92) (R (R ZHP (R ZJA (R (R (R (R (R ZJw ZqZ 10) ZUA 148) ZfD 188) ZRA 140) ZYA 160) 176) 48) ZvJ 112) 108) ZIH 28) 26) ZyH 90) Zox 16) Zgy 24) 20) ZEH 84) 32) ZBH 96) 12) ZGH 76) 92) Zqbb 128) 92) Zpbb 46
    have Zsbb:= R (R ZJP (R ZcY (R ZyP (R (R (R (R (R (R (R (R (R Zaa (R (R (R ZjT (R (R ZoR (R ZvF (R (R (R (R (R ZzL (R ZzP (R ZDF (R (R (R (R ZaL (R ZRC (R (R (R (R (R ZoZ (R ZdH ZbG 82) 18) Zwab 26) ZbD 148) ZKD 190) ZbI 94) 188) 86) ZKG 89) Zgy 24) ZBB 54) 93) 20) 118) ZeF 79) ZXU 116) ZzE 84) ZQE 88) 75) 68) ZYV 28) 90) (R Zaa (R (R ZJP (R ZyP (R (R (R ZcY (R (R (R ZDP (R (R (R ZRC (R (R (R ZAD (R ZNU (R ZyD (R ZAy (R (R (R (R (R ZvR (R (R ZDF (R ZMV (R (R ZdB ZHz 51) ZjB 177) 153) 93) ZeF 79) 75) ZSy 29) ZnC 57) ZXU 68) ZqB 53) 25) 54) 116) 61) ZdD 154) ZKD 190) 188) ZWy 30) ZFy 28) 26) ZYE 10) ZXE 90) 120) Ziab 56) Zpbb 46) 76) 60) Zrbb 124) 62) 74) ZmU 58) 62) ZWF 80) ZYJ 126) ZUJ 109) ZXJ 102) ZZJ 78) ZmJ 104) Ziab 56) Zpbb 46) 76) 120) 60) Zrbb 124
    have Ztbb:= R ZcY (R (R ZyP (R (R (R ZYI (R ZvR (R ZVR ZeF 79) 75) 94) ZMR 95) ZVF 80) 76) ZJG 88) 120
    have Zubb:= R ZyP (R (R ZcV ZkT 58) ZXE 74) 76
    have Zvbb:= R (R (R ZFP (R ZdJ ZdL 119) 103) ZJE 71) ZTE 104
    have Zwbb:= R Zvbb ZEz 39
    have Zxbb:= R ZYV (R ZcY (R (R (R (R ZKP Zwbb 127) ZNZ 63) Zrbb 124) Zpbb 46) 120) 80
    have Zybb:= R ZdR (R ZUab ZQJ 111) 55
    have Zzbb:= R ZCP Zybb 23
    have ZAbb:= R (R ZJP (R (R ZcY (R ZyP (R (R ZEP (R (R (R (R ZKP (R (R ZSI (R ZTI (R ZMZ (R ZHP (R (R (R (R ZMR (R Zzbb ZZD 191) 109) ZAI 31) ZxI 87) ZIF 78) 48) 176) 95) 94) Zkab 112) 63) ZVF 80) ZJG 88) ZJZ 127) 96) (R (R ZJP (R ZcY (R ZyP (R (R (R ZHP (R ZTU (R (R (R ZDP (R (R Zubb Zxbb 28) ZXE 74) 90) (R (R ZJP (R (R ZcY (R (R ZHP (R (R ZyP (R ZTU (R (R (R (R (R (R (R ZRC (R ZSC (R (R ZkT (R (R ZKP (R (R (R Zaa (R (R (R (R (R ZAP (R (R (R (R ZDL ZWK 118) ZVM 128) ZcU 119) ZGG 88) 86) Zxab 22) (R ZcY (R (R Ztbb (R ZhV ZRE 104) 68) ZJG 88) 120) 96) (R Zaa (R (R (R ZJP (R (R (R ZyP (R (R ZcY (R (R (R (R (R Zsz (R Ztz (R ZAP (R (R (R ZUY Zyab 118) Zoy 25) ZXy 94) 86) 31) 30) Zxab 22) Ztbb 96) ZKab 24) ZXU 68) 120) Zpbb 46) 76) ZFy 28) ZlT 122) 60) Zrbb 124) ZWJ 109) 126) 116) ZWJ 109) 126) ZHF 78) ZXE 90) 127) ZmU 62) 74) ZNZ 63) 59) 58) Ziab 56) Zqx 16) ZYA 160) ZID 190) ZfD 188) ZQA 136) 176) 76) Zpbb 46) 48) Zsbb 112) 120) ZFy 28) 60) Zrbb 124) 26) ZfD 188) 176) 48) Zsbb 112) Zpbb 46) 76) 120) 60) Zrbb 124) 32) 76) 120) Zpbb 46) 60) Zrbb 124
    have ZBbb:= R Zsz ZKab 24
    have ZCbb:= R ZDP (R (R ZJP (R (R ZRC (R (R (R ZcY (R (R (R ZyF (R Zsz (R (R (R ZDF (R (R ZdH (R (R ZoZ ZYF 84) ZbG 18) 82) ZKG 89) 93) Zbz 94) ZeF 79) 30) 75) ZKab 24) ZXU 68) 120) ZeD 160) ZbD 148) 188) ZmU 58) 60) ZXE 74) 90
    have ZDbb:= R ZcY (R (R ZJP (R ZAbb (R (R (R (R ZHP (R ZTU (R (R ZRC (R ZSC (R (R (R (R ZsJ (R ZuJ (R (R (R ZOw (R ZJA ZRA 176) 140) ZsA 46) ZCS 10) 110) 74) Zpx 16) ZhA 11) ZlT 122) 59) 58) ZfD 188) 176) 48) (R ZcY (R (R ZJP (R ZAbb (R (R (R (R (R (R (R (R (R (R Zaa (R (R ZRC (R (R (R (R (R (R (R ZAP (R ZLK (R (R (R (R (R (R ZzL (R ZAL (R ZNU (R (R (R ZCD (R (R (R ZFP (R (R (R ZKP (R (R ZCP (R ZiS (R (R ZSD Zjz 31) ZFC 59) 15) 23) ZhL 55) 63) ZHz 51) ZPT 87) 103) ZyT 127) ZEz 39) 61) Zaz 14) ZBB 54) 30) 119) 118) ZCbb 116) (R Zaa (R (R (R ZBbb ZWy 30) Zox 16) ZLy 28) 62) 26) (R (R ZXV ZGab 94) ZWF 80) 96) Zoab 47) ZGG 88) 111) 86) (R ZeU Zpx 16) 48) ZRR 22) ZfD 176) ZbE 191) ZKD 190) ZeD 160) 188) ZmU 58) 62) ZWF 80) ZYJ 126) ZUJ 109) ZZJ 78) ZmJ 104) Ziab 56) Zpbb 46) Zox 16) ZLy 28) 12) 60) Zrbb 124) 120) 112) Zpbb 46) ZLy 28) 12) 60) Zrbb 124) 120
    have ZEbb:= R (R Zaa (R (R (R ZcY (R (R (R ZJP (R ZAbb (R (R (R (R (R (R ZRC (R (R (R (R (R ZJw (R ZAP (R (R (R Zsz (R (R ZXV ZXF 80) (R ZsJ (R ZjT ZYG 90) 122) 94) 96) ZCS 74) ZKab 24) 86) 10) ZRR 22) ZZC 140) ZKD 190) ZeD 160) 188) ZWy 30) ZtC 58) Zpbb 46) Zox 16) ZLy 28) 12) 60) Zrbb 124) ZDbb 76) 120) ZZJ 78) ZUJ 109) 62) ZYJ 126
    have ZFbb:= R (R ZcY (R (R (R ZUW (R (R (R (R ZwS (R ZYI (R ZdS ZHT 79) 94) 111) ZXF 80) ZhY 95) ZJG 88) 90) ZDbb 76) Zrbb 124) 120) ZUJ 109
    have ZGbb:= R Zsz Zibb 30
    have ZHbb:= R ZJP (R (R (R ZBW (R ZKw (R ZJw (R (R (R ZGbb ZCS 74) ZEw 3) ZeD 160) 10) 11) 188) Zox 16) ZLy 28) 60
    have ZIbb:= R ZcY (R (R ZLK (R ZJP (R ZcY (R (R (R Ztz (R ZSC (R (R (R ZKP (R (R (R (R (R ZDF (R ZrH ZKG 89) 93) ZrY 75) ZJI 95) ZoK 79) ZbS 107) 127) ZIC 123) ZuS 63) 59) 31) ZZC 188) ZAz 160) 120) 60) 111) ZmJ 104) 120
    have ZJbb:= R (R ZzT ZEK 111) ZJE 71
    have ZKbb:= R ZHP (R ZJA (R ZNA (R (R (R ZQT ZAA 111) ZxA 39) ZlE 63) 47) 64) 48
    have ZLbb:= R ZrH ZRG 89
    have ZMbb:= R ZcY (R ZEP (R (R (R ZHP (R (R ZJP (R (R (R ZKP (R ZSI (R ZTI (R (R (R (R ZMR Zzbb 109) ZAI 31) ZxI 87) ZIF 78) 95) 94) 63) ZVF 80) ZJZ 127) 60) Zrbb 124) 48) Zkab 112) ZJG 88) 96) 120
    have ZNbb:= R ZJT ZMR 95
    have ZObb:= R ZAP ZhS 22
    have ZPbb:= R (R ZcY (R ZEP (R (R ZFP (R (R (R ZCP (R (R ZcY (R ZEP (R (R (R ZHP (R (R ZJP (R ZSI (R ZTI (R (R (R (R ZMR (R ZKP Zybb 63) 109) ZAI 31) ZzI 127) ZIF 78) 95) 94) 60) Zrbb 124) 48) Zkab 112) ZJG 88) 96) 120) (R (R (R ZYS (R ZNbb ZQJ 109) 111) ZTF 78) ZJE 71) 80) 23) ZkJ 104) ZPT 87) 103) ZJG 88) 96) 120) ZEz 39
    have ZQbb:= R (R (R ZcY (R ZAbb (R (R ZEP (R (R (R ZHP (R (R ZJA (R (R (R ZUW ZPbb 90) ZMbb 76) ZZD 191) 176) Zpx 16) 48) Zkab 112) ZJG 88) 96) (R (R (R ZJP (R ZAbb (R (R (R (R ZcY (R (R ZKbb (R ZcY (R (R (R ZcY (R (R Zaa (R (R (R (R ZAbb (R (R ZUW (R (R (R (R (R ZJP (R (R (R (R (R ZcY (R ZJP (R (R (R (R (R ZCP (R (R ZHbb ZIbb 140) Zby 24) 23) ZPT 87) ZEz 39) ZLy 28) Zox 16) 60) 120) (R (R Zaa (R (R ZcY (R (R (R (R (R ZzL (R ZYI (R (R ZaL ZeI 86) ZBB 54) 94) 118) ZXF 80) ZhY 95) ZJG 88) ZmJ 104) 120) ZXJ 102) 62) ZYJ 126) 96) ZeU 48) ZYY 176) ZLy 28) 60) Zox 16) ZEbb 26) ZUJ 109) ZZJ 78) 90) ZDbb 76) 12) Zrbb 124) (R ZAbb (R (R ZcY (R (R ZJP (R (R (R (R (R (R ZcY (R (R ZJP (R ZAbb (R (R (R (R (R (R (R Zaa (R (R (R ZUW (R (R (R (R (R Zaa (R (R (R ZcY (R (R (R ZUW (R ZJP (R ZAbb (R (R (R (R ZHbb (R (R (R (R Zsz (R Ztz (R ZSC (R (R ZAP (R (R (R ZKP (R (R ZIbb (R (R (R (R ZRM (R ZPM (R ZDF (R (R ZvG ZpL 118) ZWH 85) 93) 119) 125) ZRF 79) ZEK 111) ZNE 70) 80) ZJI 95) 127) ZIC 123) Zbz 94) 86) ZuS 63) 59) 31) 30) ZdT 22) ZZC 188) ZAz 160) 140) ZKab 24) Zox 16) ZLy 28) 12) 60) 90) ZDbb 76) Zrbb 124) 120) ZZJ 78) ZUJ 109) 62) ZYJ 126) ZEbb 26) ZFbb 96) (R ZHbb (R ZIbb ZSE 80) 140) 88) 90) ZZJ 78) ZUJ 109) 62) ZYJ 126) ZEbb 26) ZKab 24) ZDbb 76) ZLy 28) Zox 16) 12) 60) Zrbb 124) 120) ZFbb 96) ZeU 48) ZYY 176) ZDbb 76) ZLy 28) 60) Zrbb 124) 120) Zox 16) 12) 116) Ziab 56) 62) ZYJ 126) 120) ZJbb 80) ZmJ 104) 120) 112) ZYY 176) 120) Zpbb 46) Zox 16) ZLy 28) 12) 60) Zrbb 124) ZDbb 76) 32) 12) 120) Zpbb 46) Zrbb 124
    have ZRbb:= R ZJP (R (R ZRC (R ZSC (R (R (R Zaa (R ZYI (R ZVR ZWJ 109) 94) 126) ZaS 95) ZtC 62) 59) 58) ZFy 28) 60
    have ZSbb:= R (R ZcY (R (R ZQbb (R (R (R ZJP (R (R ZHP (R (R ZOA (R (R (R ZSC (R ZKP (R (R (R ZYI (R ZdS ZRZ 109) 94) ZaS 95) ZIC 123) 127) 59) ZLZ 63) ZfD 188) 176) ZfU 47) 48) Zpbb 46) 60) Zrbb 124) ZvJ 112) 108) ZJG 88) 120) ZVF 80
    have ZTbb:= R ZYI (R ZbH ZhH 89) 95
    have ZUbb:= R ZxF (R ZpH (R ZdZ ZzE 84) 83) 68
    have ZVbb:= R (R (R ZUbb ZIC 123) ZyI 95) ZeF 75
    have ZWbb:= R ZAT ZAB 54
    have ZXbb:= R (R ZcY (R (R ZQbb (R (R (R ZJP (R (R ZHP (R (R ZOA (R (R (R (R ZcY (R (R ZQbb (R (R (R ZJP (R (R ZHP (R (R ZOA (R (R (R (R (R (R ZDP (R (R (R ZQbb (R (R (R ZJP (R (R ZHP (R ZcY (R (R ZOA (R (R (R ZSC (R ZSbb ZVbb 79) 59) ZoJ 74) ZfD 188) 176) ZfU 47) 120) 48) Zpbb 46) 60) Zrbb 124) ZvJ 112) 108) ZVF 80) (R (R (R (R ZzP (R (R (R ZxF (R ZkG (R ZAP (R ZTbb (R (R (R Zaa ZWbb 62) ZgI 126) ZaG 18) 94) 22) 82) 75) ZdX 86) ZzE 68) 84) Zrz 24) Zqz 30) ZKy 20) 28) 90) (R (R ZcY (R (R ZQbb (R (R (R ZJP (R (R ZHP (R (R ZOA (R (R (R (R ZRbb (R ZSC ZVbb 59) 79) ZFy 28) ZoJ 74) ZfD 188) 176) ZfU 47) 48) Zpbb 46) 60) Zrbb 124) ZvJ 112) 108) ZJG 88) 120) ZVF 80) 26) (R (R ZcY (R (R ZQbb (R (R (R (R ZJP (R (R ZHP (R (R ZOA (R (R (R (R (R (R (R (R ZSK (R ZxF (R (R (R (R ZDP (R (R ZAP (R (R ZSbb (R (R ZTbb (R (R ZdS (R Zaa (R (R ZRR (R (R (R (R (R ZzD (R ZLx (R ZBU ZsB 53) 21) 61) ZqC 57) ZPC 59) Zhw 6) ZAB 54) 58) ZWw 45) 62) 109) ZgI 126) 94) Zqz 30) 28) Zey 24) 22) ZdX 86) 90) ZRbb 26) ZeF 79) ZhF 11) 75) 84) ZXU 68) ZnJ 122) ZoJ 74) ZID 190) ZfD 188) ZVA 150) ZbB 171) 176) ZfU 47) 48) Zpbb 46) 60) Zrbb 124) ZvJ 112) ZKJ 107) 108) ZJG 88) 120) ZVF 80) 116) ZnJ 122) ZoJ 74) ZVA 150) 176) ZfU 47) 48) Zpbb 46) 60) Zrbb 124) ZvJ 112) 108) ZJG 88) 120) ZVF 80) (R (R (R (R (R ZSC (R ZFP (R ZKP (R (R (R (R ZYI (R ZrH (R ZSM (R (R (R (R ZxM (R (R (R (R ZGU ZXR 80) ZrM 93) ZCM 94) ZWJ 109) 126) ZLO 61) ZRJ 109) ZRH 93) 125) 89) 94) ZdL 119) ZaS 95) ZIC 123) 127) 103) 59) ZLZ 63) ZEz 39) ZqF 75) ZLy 28) 12) ZfD 188) 176) ZfU 47) 48) Zpbb 46) 60) Zrbb 124) ZvJ 112) 108) ZJG 88) 120) ZVF 80
    have ZYbb:= R (R ZNM ZdI 94) ZrM 125
    have ZZbb:= R (R ZUbb ZII 95) ZeF 75
    have Zacb:= R (R ZQbb (R (R ZHP (R (R (R ZJP (R (R ZcY (R (R ZOA (R (R (R (R (R (R (R (R (R ZRC (R ZSC (R ZAP (R ZKP (R (R (R (R Zaa (R (R (R (R ZDF ZZbb 79) ZYbb 93) ZdK 78) ZWJ 109) 126) Zyab 118) ZIC 123) ZtC 62) 127) 86) 59) 58) ZLZ 63) Zxab 22) ZFy 28) ZnJ 122) ZoJ 74) ZYA 160) ZID 190) ZfD 188) 176) ZfU 47) 120) Zpbb 46) 60) Zrbb 124) Zqx 16) 48) ZvJ 112) 108) ZXbb 96
    have Zbcb:= R (R ZDF (R (R (R Zaa (R ZAP ZdT 22) 62) ZbI 86) ZcI 126) 93) ZIF 78
    have Zccb:= R ZDP (R (R ZbH (R ZZG (R (R ZDF (R (R Zaa (R (R ZAP (R (R (R ZzP (R ZCx Zgy 24) 20) ZbG 18) ZYF 84) 86) ZdT 22) 62) ZdK 126) 78) ZKG 93) 82) 89) Zbcb 94) 90
    have Zdcb:= R (R ZQbb (R (R (R ZJP (R (R ZHP (R ZcY (R (R ZOA (R (R (R (R (R (R ZDP (R (R (R (R ZQbb (R (R ZHP (R (R (R ZJP (R (R ZcY (R (R ZOA (R (R (R (R (R (R (R (R ZSC (R ZKP (R (R (R Zccb (R (R (R Zaa ZLT 62) ZQJ 111) ZWJ 126) 109) (R ZcY ZZbb 120) 79) ZIC 123) 127) 59) ZLZ 63) ZnJ 122) ZoJ 74) ZYA 160) ZfD 188) ZUA 148) ZkC 184) 176) ZfU 47) 120) Zpbb 46) 60) Zrbb 124) Zqx 16) 48) ZvJ 112) 108) ZXbb 96) Zacb 26) (R (R (R ZzP (R (R ZxF (R (R (R (R (R (R ZDP (R ZQbb (R (R (R (R Zaa (R (R ZDF (R (R ZbH ZKG 89) ZcI 94) 93) ZdK 78) 126) (R ZQbb (R (R (R ZHP (R ZcY (R (R ZOA (R (R (R (R (R (R ZDP (R ZZG (R (R (R ZAP (R ZWbb Zey 24) 22) ZaG 18) ZYF 86) 82) 90) Zlab 30) (R (R ZDF (R (R (R (R ZQbb (R (R (R (R (R (R ZDP (R (R (R (R (R (R ZHP (R (R (R ZcY (R (R ZOA (R (R (R (R (R ZDF (R ZeK (R (R (R (R (R (R ZaH (R (R ZAP (R (R (R (R (R (R (R (R (R (R (R ZQbb (R (R (R ZJP (R (R ZHP (R ZcY (R (R ZOA (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZsH (R (R ZUL (R (R (R (R ZFP (R (R ZKT (R (R (R (R (R ZBL (R (R (R ZwN ZiO 246) ZBB 54) ZyO 255) 118) ZlO 247) ZOM 63) ZNN 215) ZdL 119) 111) ZPT 87) 103) ZbO 231) ZEz 39) ZqO 251) 127) ZIC 59) 123) ZHN 211) ZAO 256) ZmO 248) Ziab 56) ZeO 238) ZtO 252) ZTN 220) ZhO 240) ZpO 250) ZnJ 122) ZzN 202) ZoJ 74) ZgO 239) ZkC 184) 176) ZfU 47) 120) 48) Zpbb 46) 60) Zrbb 124) ZvJ 112) 108) ZdO 235) ZAN 203) ZXN 223) ZPN 217) (R (R (R ZCP (R ZzL (R ZrT (R (R (R (R ZKP (R ZJx (R ZVE (R (R ZGE Zqw 7) ZdL 103) 71) 6) 127) ZZI 70) ZBB 54) Zjbb 63) 119) 118) 23) ZiG 116) ZeG 87) 83) ZEN 210) Zey 24) ZaG 18) ZKN 213) ZvO 253) 22) ZMN 214) 82) ZlJ 104) ZSH 85) ZTH 125) ZbI 86) ZKG 89) 102) 93) ZIF 78) Ziab 56) ZYA 160) ZVA 150) 176) ZfU 47) 120) Zpbb 46) Zqx 16) 48) ZvJ 112) ZKJ 107) ZZN 224) ZXbb 96) ZQN 218) 90) ZzE 68) ZUN 222) Zlab 30) ZnJ 122) ZoJ 74) 108) ZxO 254) ZJM 126) ZQH 95) 93) ZIF 78) 94) ZnJ 122) ZoJ 74) ZVA 150) 176) ZfU 47) 120) 48) Zpbb 46) ZvJ 112) 108) 62) ZnJ 122) ZoJ 74) 108) 90) ZIG 88) (R ZAP (R (R ZDP (R (R (R (R Zaa (R (R (R (R (R ZZG (R ZJx ZaG 18) 82) Zhw 6) ZAB 54) ZsI 94) Zlab 30) 62) ZWJ 126) ZAF 78) ZCF 93) 90) Zey 24) 22) 109) ZiZ 86) ZeF 79) ZhF 11) 75) ZzE 68) 84) ZIN 212) ZKy 20) 28) 90) Zacb 26) ZCN 204) ZnJ 122) ZoJ 74) ZVA 150) 176) ZfU 47) 120) 48) Zpbb 46) 60) Zrbb 124) ZvJ 112) 108) ZXbb 96
    have Zecb:= R ZHP (R (R (R ZcY (R (R ZOA (R (R (R (R (R (R ZJP (R (R (R (R ZRC (R ZSC (R ZFP (R (R (R ZKP (R (R ZCP (R ZOw (R (R (R ZdJ (R ZpT (R Zsz (R (R (R Zccb Zty 26) ZQJ 109) ZEE 79) 30) 111) 71) Zby 24) ZdL 119) 10) 23) ZkJ 104) 127) ZhA 11) ZPT 87) 103) 59) 58) ZLZ 63) ZEz 39) ZLy 28) 60) Zrbb 124) ZYA 160) ZRA 140) ZfD 188) ZUA 148) 176) ZfU 47) 120) Zpbb 46) Zqx 16) 48
    have Zfcb:= R ZMR ZWJ 109
    have Zgcb:= R ZEP ZNbb 96
    have Zhcb:= R ZQbb (R (R (R (R (R ZJP (R (R ZHP (R ZcY (R (R ZOA (R (R (R (R Zaa (R ZyP (R (R (R ZDP ZPbb 90) ZLX 26) ZfD 188) 12) 62) Zmbb 126) ZMbb 76) ZZD 191) 176) ZfU 47) 120) 48) Zpbb 46) 60) Zrbb 124) ZvJ 112) (R (R ZyP (R ZcY (R (R ZJP (R ZQbb (R (R ZHP (R (R (R (R ZOA (R (R (R ZKw (R (R ZSC (R ZPJ ZjA 107) 59) ZfD 188) 11) ZLy 28) ZRA 140) 176) ZfU 47) Zpbb 46) Zqx 16) 48) ZvJ 112) 108) 60) Zrbb 124) 120) 12) (R (R ZQbb (R (R (R (R (R Zdcb (R (R (R (R ZQbb (R (R (R (R (R ZJP (R (R (R Zdcb (R (R (R (R (R ZHP (R (R ZcY (R (R ZOA (R (R (R (R ZDF (R (R ZDP (R (R ZbH (R (R ZrH (R (R ZUL Zwbb 127) ZIC 59) 123) ZQH 95) 94) ZKG 89) 90) (R ZHP (R (R (R ZJP (R (R ZcY (R (R (R (R ZRC (R ZAP (R ZKP (R (R (R Zaa ZYbb 126) Zyab 118) ZtC 62) 127) 86) 58) ZLZ 63) Zxab 22) ZFy 28) 120) Zpbb 46) 60) Zrbb 124) Zqx 16) 48) 26) 93) ZYA 160) ZID 190) ZfD 188) 176) ZfU 47) 120) Zpbb 46) 48) ZKJ 107) ZpF 75) ZSF 78) ZPF 79) 80) Zecb 12) ZXbb 96) 60) Zrbb 124) ZoJ 74) ZnJ 122) ZvJ 112) 108) (R ZzT ZQJ 111) 109) ZTE 104) ZJE 71) 80) Zecb 12) ZnJ 122) ZoJ 74) ZvJ 112) 108) ZXbb 96) 76) 32) ZnJ 122) 108
    have Zicb:= R (R ZJP (R (R (R (R (R (R ZyP (R ZUW (R ZzP (R (R (R (R ZHP (R ZJA (R (R (R (R ZJw ZpZ 10) ZUA 148) ZfD 188) ZRA 140) 176) 48) Zgy 24) ZvJ 112) Zox 16) 20) 108) 12) ZzH 84) ZvH 90) ZAH 76) Zpbb 46) ZNy 28) 60) Zrbb 124
    have Zjcb:= R ZHP (R (R ZJA (R (R (R (R Zsz (R ZRC (R ZoZ Zsy 18) 58) 30) ZUA 148) ZfD 188) ZYA 160) 176) Zqx 16) 48
    have Zkcb:= R ZzP (R (R ZJP (R (R Zjcb ZvJ 112) Zpbb 46) 60) Zgy 24) 20
    have Zlcb:= R ZUW (R (R ZsJ ZVG 122) ZUG 74) 90
    have Zmcb:= R (R ZJP (R Zhcb (R (R ZcY (R (R (R Zlcb (R (R ZCZ ZKab 24) ZvJ 112) 108) (R Zhcb (R (R (R ZJP (R (R ZcY (R (R (R (R ZAP (R (R Zhcb (R (R ZzP (R (R (R (R ZJP (R (R (R Zjcb (R Zhcb (R (R (R ZjT (R (R (R ZzP (R ZcY (R (R (R ZJP (R (R (R (R (R (R Zaa (R (R (R ZbR (R (R ZDx (R ZRC ZbD 188) 148) (R (R (R (R Zsz (R (R ZAD (R (R (R ZBL (R (R ZKP (R ZYab (R ZiS (R ZjS ZAx 3) 51) 141) 63) ZcU 127) 119) Zjx 15) ZmV 14) 61) Zwab 118) 16) ZaD 142) ZKD 190) ZeD 160) 19) 188) ZWy 30) ZmU 58) 62) ZYJ 126) ZmJ 104) Ziab 56) Zpbb 46) ZNy 28) 60) Zicb 96) Zgy 24) 120) 20) ZDH 84) ZYE 10) 74) Zrbb 124) ZxH 90) 92) 112) Zpbb 46) ZNy 28) 60) Zrbb 124) Zicb 96) Zgy 24) 20) ZDH 84) 92) ZGG 88) 86) (R ZzP (R ZcY (R (R ZJP (R ZfV (R (R (R (R Zsz (R (R ZiV Zqx 48) ZbR 62) 16) ZbD 188) ZCz 160) ZUy 30) 148) 60) Zgy 24) 120) 20) 22) Zkcb 108) ZDH 84) 120) ZNy 28) 60) Zrbb 124) Zicb 96) 92) 76) Zicb 96) 120) ZNy 28) 92) 60) Zrbb 124
    have Zncb:= R ZJP (R ZRC (R ZSC (R (R ZPQ ZHC 51) ZmT 307) 59) 58) 60
    have Zocb:= R (R (R Zhcb (R (R ZEP (R (R (R (R ZyP (R ZDP (R ZUW (R (R ZHP (R (R ZJA (R (R (R ZKw (R ZJw (R (R (R ZMP Zncb 259) ZEw 3) ZDw 15) 10) 11) ZfD 188) ZRA 140) 176) Zpx 16) 48) ZvJ 112) 108) 26) 12) ZvH 90) ZCH 28) ZAH 76) 96) (R Zhcb (R (R ZDP (R (R ZzP (R (R (R ZyP (R (R ZcY (R (R (R ZJP (R (R (R (R Zhcb (R (R ZDP (R (R ZyP (R (R ZcY (R (R ZJP (R (R (R (R ZKbb (R (R (R (R ZJP (R Zhcb (R (R ZcY (R (R ZDP (R (R ZyP (R (R (R (R ZzP (R (R (R (R (R (R (R Zaa (R ZLK (R (R ZzP (R (R ZyP (R (R ZcY (R ZJP (R ZSC (R ZBW (R (R (R (R (R ZKP (R Ztz (R (R (R (R (R ZoH (R ZyW (R (R (R ZzP ZDx 20) ZgG 19) ZeG 84) 87) 83) ZrY 75) ZoK 79) ZJI 95) ZbS 107) 31) 127) ZGx 148) ZAz 160) ZFC 63) ZIC 123) 140) 59) 60) 120) Zox 16) 12) Zgy 24) 20) (R (R (R Zsz (R ZKw (R ZJw (R (R (R ZKS ZCS 74) ZEw 3) Zaz 14) 10) 11) 30) ZZC 140) ZeD 160) 188) 111) 62) ZeU 48) ZYJ 126) ZmJ 104) ZvH 96) ZOG 89) Zgy 24) 20) ZwH 84) ZYY 176) Zox 16) 12) ZxH 76) 90) Zmcb 26) 120) ZNy 28) 92) 60) Zrbb 124) ZJbb 80) ZmJ 104) 112) ZYY 176) Zpbb 46) ZNy 28) 60) Zrbb 124) 120) Zox 16) 12) ZxH 76) 90) Zmcb 26) 92) (R (R (R ZKbb (R (R (R Zsz (R ZKw (R ZJw (R ZLS ZEw 3) 10) 11) 30) ZRA 140) ZYA 160) 176) ZoJ 74) ZvJ 112) 108) Zpbb 46) ZNy 28) 60) Zrbb 124) ZvH 96) 120) Zox 16) 12) ZxH 76) Zgy 24) 20) ZwH 84) 90) Zmcb 26) 92) 32) 92) Zpbb 46) Zrbb 124
    have Zpcb:= R ZHP ZTU 48
    have Zqcb:= R Zsz ZeD 160
    have Zrcb:= R Zocb (R ZcY (R (R ZJP (R (R (R (R (R Zpcb (R ZKP (R (R (R ZRC (R Zaa ZmU 62) 58) ZVM 126) ZfD 188) 127) 176) ZLZ 63) (R (R ZJP (R (R Zocb (R ZcY (R (R (R (R Zaa (R ZKP (R (R ZuS (R (R ZeS ZMY 31) ZeD 160) 188) ZWy 30) 63) 62) ZbN 127) ZpN 96) ZYJ 126) 120) 128) ZFy 28) 60) Zrbb 124) 112) ZFy 28) Zpbb 46) 60) Zrbb 124) 120) 128
    have Zscb:= R Zocb (R (R (R ZcY (R (R ZEP (R (R (R ZKP ZNZ 63) ZpN 112) ZJZ 127) 96) (R ZcY (R (R ZJP (R (R (R ZDP (R (R (R (R Zpcb (R (R ZRC Zxbb 28) ZfD 188) 176) (R (R ZDP (R (R ZsJ (R (R Zaa (R (R (R (R Zocb (R ZcY (R ZJP (R (R (R (R (R (R (R (R (R (R ZKP (R ZRC (R (R (R (R (R (R ZAP (R (R (R ZsF (R ZyF (R (R (R (R ZOw (R (R ZzP (R (R Zaa (R ZJP (R (R (R ZOw (R (R ZjT (R (R (R ZUC (R ZkG (R (R (R ZAP ZRR 22) ZYF 86) ZKD 190) 82) 188) ZMH 92) ZkT 58) 90) ZCS 74) 10) ZoE 64) Zox 16) 60) 62) ZzE 68) 84) (R (R ZGbb ZIz 3) Zgy 24) 20) 10) ZCbb 116) ZhF 11) Zox 16) 75) 12) (R ZzT ZIE 71) 68) ZGG 88) 86) ZRR 22) ZZC 140) ZKD 190) ZeD 160) ZFC 59) 188) 63) ZYV 28) ZDK 111) ZbN 127) ZWF 80) ZpN 96) ZUJ 109) ZZJ 78) ZmJ 104) Zpbb 46) 60) 120) 128) ZxH 92) ZkT 58) Zrbb 124) 62) ZxJ 126) 122) ZXE 74) 90) Zrcb 26) 112) ZkT 58) ZXE 74) 90) Zrcb 26) Zpbb 46) 60) Zrbb 124) 120) 32) 120) Zpbb 46) Zrbb 124) 128
    have Ztcb:= R ZiR ZjD 53
    have Zucb:= R Zocb (R ZcY (R (R ZJP (R (R (R ZyP (R ZUW (R (R ZEP (R (R (R (R ZHP (R Zpcb (R ZKP (R Zaa (R (R (R (R (R (R (R (R (R ZWC (R ZCP (R ZkT (R (R Zcbb (R ZIT (R (R Ztcb ZHz 51) ZEw 3) 11) 61) ZqC 57) 74) 23) 58) ZPT 87) ZFC 59) ZEz 39) ZfD 188) ZRA 140) ZZD 191) Zpx 16) ZfU 47) 62) 63) 176) 48) ZhN 126) ZcN 127) ZpN 112) 96) (R (R ZcY (R (R ZJP (R (R ZyP (R (R (R (R ZKbb (R (R Zocb (R (R ZKP (R Zaa (R (R ZuT (R (R (R ZJw (R (R (R (R (R (R ZyP (R ZcY (R (R ZCP (R ZHbb Zby 24) 23) ZPT 87) 120) 12) ZEz 39) ZpN 96) (R Zaa (R ZyP (R (R (R ZAD (R ZyP (R ZKw (R ZJw (R ZoX (R (R (R (R (R ZSw ZXw 141) Zyw 14) ZDw 15) ZkD 45) ZlD 29) 129) 10) 11) 12) 61) ZWy 30) Zox 16) 12) 62) 26) ZkT 58) ZCS 74) 10) ZZC 140) ZKD 190) 188) ZFC 59) 62) 63) ZbN 127) 128) ZYJ 126) 112) ZYY 176) Zox 16) ZLy 28) 12) Zscb 76) 60) Zrbb 124) 120) Zpbb 46) 32) 90) 12) Zscb 76) Zpbb 46) 60) Zrbb 124) 120) 128
    have Zvcb:= R ZcY (R ZEP (R ZJP (R (R ZKP (R (R Zaa (R ZBbb Zlab 30) 62) ZVM 126) 127) ZuS 63) 60) 32) 120
    have Zwcb:= R ZcY (R (R (R ZJP (R Zucb (R (R Zpcb (R (R (R (R ZHP (R (R (R Zocb (R (R ZEP (R (R (R (R (R (R ZFP (R ZKP (R ZDP (R (R (R ZdJ (R ZpT (R (R (R Zccb ZQJ 109) ZEE 79) ZxH 92) 111) 71) ZdL 119) ZkJ 104) 90) 127) 103) Zkcb 26) ZuS 63) ZEz 39) (R ZEP (R (R Zvcb ZDH 92) Zqx 16) 32) 84) Zqx 16) 32) (R Zucb (R ZcY (R (R (R (R Zocb (R (R ZKP ZLZ 63) ZcN 127) 128) ZvJ 112) Zrbb 124) Zpbb 46) 120) 108) 96) 128) ZnJ 122) ZoJ 74) 48) ZYA 160) ZfD 188) ZUA 148) 176) ZvJ 112) 108) 60) Zrbb 124) Zpbb 46) 120
    have Zxcb:= R ZKP ZuS 63
    have Zycb:= R (R ZJP (R ZcY (R Zocb (R (R Zucb (R (R Zpcb (R (R Zxcb ZcN 127) ZfD 188) 176) ZvJ 112) 108) Zpbb 46) 128) 120) 60) Zrbb 124
    have Zzcb:= R ZcY (R (R (R Zucb (R (R Zpcb (R (R (R ZyP (R ZHP (R (R ZJw (R (R (R ZEP (R (R ZzP (R (R Zsz (R (R ZKw (R (R ZMP (R (R (R (R ZnZ Zncb 26) ZoJ 74) ZfD 188) ZDw 15) 259) ZEw 3) 11) Zax 14) 30) Zgy 24) 20) (R (R (R ZyP (R ZcY (R (R (R Zucb (R (R Zpcb (R (R ZHP (R (R ZKw (R (R ZMP (R (R ZJw (R (R (R (R (R Zocb (R Zvcb (R (R ZDP ZwH 90) Zncb 26) 92) 128) ZnJ 122) ZoJ 74) ZYA 160) ZfD 188) 10) ZDw 15) 259) ZEw 3) 11) Zpx 16) 48) ZRA 140) 176) ZvJ 112) 108) Zrbb 124) Zpbb 46) 120) 12) Zwcb 76) Zycb 96) 84) 32) ZYA 160) Zycb 96) 10) Zpx 16) 48) 12) Zwcb 76) ZRA 140) 176) ZvJ 112) 108) Zrbb 124) Zpbb 46) 120
    have ZAcb:= R Zzcb (R (R ZcY (R (R (R ZJP (R Zucb (R (R Zpcb (R (R (R (R ZHP (R (R Zocb (R (R (R ZKP (R Zaa (R (R ZWC (R (R (R ZKP (R ZcY (R (R ZyP (R (R (R (R ZxF (R (R (R (R ZCP (R Zcbb (R (R ZBU ZkD 45) ZjD 53) 61) 23) ZPT 87) ZEz 39) ZhF 11) 75) ZVF 80) ZzE 68) ZKJ 107) 76) ZfU 47) 120) 63) (R (R (R ZCP (R (R ZcY (R ZEP (R (R ZKP (R Zpcb (R (R ZHP (R (R Zcbb (R ZcY (R (R ZKP (R (R Zaa ZVab 62) ZhN 126) 63) ZcN 127) 120) 61) ZfU 47) 48) ZZD 191) 176) 63) ZcN 127) 96) 120) ZHz 51) 23) ZSab 87) ZLy 32) 12) ZqC 57) 58) ZFC 59) 62) 63) ZhN 126) ZcN 127) 128) ZoJ 74) 48) ZZD 191) ZfD 188) ZbB 171) 176) ZvJ 112) 108) 60) Zrbb 124) Zpbb 46) 120) ZFH 92) 28
    have ZBcb:= R (R ZJP (R (R ZcY (R Zocb (R Zucb (R (R ZHP (R Zpcb (R (R (R Zzcb (R (R ZzP (R (R (R ZyP (R ZEP (R (R (R ZKP (R Zaa (R (R (R (R (R (R ZCP (R Zcbb Zbbb 61) 23) ZHz 51) ZIz 3) ZPT 87) ZEz 39) ZFC 59) 62) 63) ZhN 126) ZJZ 127) 96) 76) ZKy 32) ZOy 12) 20) (R Zzcb (R (R Zucb (R (R (R (R Zocb (R (R ZJP (R (R ZEP (R (R (R ZyP (R ZDP (R (R (R ZrN (R (R (R ZjZ ZDM 94) ZdK 78) ZWJ 109) 126) (R Zucb (R (R (R ZEP (R Zzcb (R (R (R ZJP (R (R (R Zocb (R ZcY (R (R (R (R (R ZHP (R (R (R Zpcb (R (R Zkbb (R (R ZyP (R (R ZDP (R ZcY (R (R (R ZFP (R (R ZdJ (R ZxF (R (R Zfab ZiZ 86) Zow 7) 75) 71) Zvbb 80) 103) ZgV 104) ZEz 39) 120) 90) ZzE 68) 76) Zby 24) 23) ZQA 136) 176) Zpbb 46) Zqx 16) 48) ZvJ 112) ZKy 20) ZLy 12) ZoL 119) 120) 128) ZoJ 74) ZFy 26) 60) Zrbb 124) ZFH 92) 28) 32) ZAcb 96) ZnJ 122) 108) 127) ZzE 68) 90) 76) ZFy 26) ZLy 12) 32) ZAcb 96) 60) Zrbb 124) 128) ZvJ 112) ZnJ 122) ZoJ 74) 108) ZFH 92) 28) 84) 28) ZZD 191) ZfU 47) 176) 48) ZvJ 112) 108) 128) 120) Zpbb 46) 60) Zrbb 124
    have ZCcb:= R ZyP (R (R ZlR ZVF 80) ZKJ 108) 76
    have ZDcb:= R ZGP (R ZcY (R (R (R (R (R ZYI (R ZdS (R (R ZFJ ZkK 111) ZiF 75) 79) 94) ZhY 95) ZXF 80) ZpN 128) ZUJ 109) 120) 107
    have ZEcb:= R ZcY (R (R ZGP (R ZCcb (R (R ZJP (R (R (R (R (R ZGP (R ZCcb (R (R (R ZcY (R (R (R (R ZUW (R (R ZHP (R ZZY Zpx 16) 48) ZDcb 112) 90) (R (R ZJP (R (R ZGP (R (R ZcY (R (R (R (R (R (R ZyU (R (R ZKP (R (R ZyF (R ZNZ (R (R (R (R (R (R (R Zkab (R (R ZSC (R ZDP (R Zaa (R ZYI (R ZDF (R (R (R (R ZAP ZZH 86) ZRR 22) ZtC 58) ZKD 190) 93) 94) 62) 26) 188) ZkK 79) 32) ZhY 95) ZpN 128) ZYJ 126) ZHF 78) ZXE 90) ZTY 59) 112) 74) ZQJ 109) 63) ZgF 75) 111) ZsV 127) ZVF 80) ZzE 68) Zpbb 46) ZIG 88) 120) ZzH 92) 107) ZBcb 43) 60) Zrbb 124) 76) Zpbb 46) ZIG 88) 120) ZzH 92) Zrbb 124) 12) 107) ZBcb 43) (R (R (R (R (R ZHP (R (R ZJA (R (R (R (R (R (R ZKw (R ZJw (R ZRC (R ZSC (R (R (R (R (R (R (R Zbw (R (R ZDJ (R (R (R (R (R ZCP (R ZdB (R ZGw (R ZKz (R ZKC (R (R (R (R (R (R (R ZAP (R ZaA (R ZKS (R (R (R ZTD (R Zaa (R (R (R ZbZ ZjI 94) ZhN 128) ZoD 125) 126) 61) ZLX 62) ZuK 127) 26) 103) 86) Zex 31) ZQw 14) ZMz 37) ZQB 55) Zmw 7) ZhS 22) 63) 39) 15) 53) 23) ZMC 187) ZLz 163) ZHw 139) ZeB 177) 111) ZRX 87) 129) ZoB 51) Zew 3) ZTL 123) ZlC 57) ZAZ 47) ZkF 75) 59) 58) 10) 11) ZQA 136) ZaB 167) ZfD 188) ZRA 140) ZZD 191) 176) Zpx 16) 48) ZKJ 76) ZoJ 74) ZnJ 122) ZvJ 112) 108) Zpbb 46) ZzH 92) 60) Zrbb 124) 12) 107) ZBcb 43) 120
    have ZFcb:= R ZGP (R ZvS ZvJ 108) 107
    have ZGcb:= R (R (R ZBW ZsV 76) Zrbb 124) ZBcb 43
    have ZHcb:= R ZRC (R (R ZJP (R (R ZcY (R (R ZGP (R (R (R ZHP (R (R ZEP (R (R ZJA (R (R (R (R ZoT (R (R (R (R ZDP (R (R ZuT (R ZGcb (R (R (R (R ZeS (R (R (R Zbw (R ZKC ZMC 187) 129) ZRD 63) ZoB 51) 31) ZGz 3) Zlab 30) ZoJ 74) 108) 59) ZwH 92) 90) ZqC 57) ZtC 26) ZlT 122) 39) ZYA 160) ZRA 140) ZfD 188) 176) Zqx 16) 32) ZEcb 96) 48) ZFcb 112) ZRL 123) 107) Zpbb 46) 120) ZBcb 43) 60) Zrbb 124) 58
    have ZIcb:= R ZGP (R (R (R ZDJ ZvK 111) ZiF 75) ZRL 123) 107
    have ZJcb:= R (R ZYbb ZWK 118) ZVM 128
    have ZKcb:= R (R ZEP (R (R ZGP (R ZcY (R (R (R (R ZJP (R (R (R ZGP (R (R (R ZHP (R (R ZEP (R (R ZJA (R (R Zaa ZHcb 62) ZfD 188) 176) Zqx 16) 32) ZEcb 96) 48) ZFcb 112) ZRL 123) 107) Zpbb 46) ZBcb 43) 60) Zrbb 124) (R (R (R (R (R ZHP (R (R ZRS (R (R (R (R (R ZDF (R (R (R ZAP (R (R ZDP (R (R (R (R ZrH (R ZbH (R (R (R ZyP (R (R ZMw ZoF 76) ZCS 10) 12) ZgF 76) ZkF 11) 74) 75) ZKG 89) Zbcb 94) ZwH 92) 90) Zxab 26) 22) ZJcb 86) ZFI 95) 93) ZIcb 79) (R (R ZEP (R (R ZGP (R (R ZJP (R (R (R (R ZHP (R (R ZJA (R ZHcb ZfD 188) 176) Zqx 16) 48) ZFcb 112) ZRL 123) Zpbb 46) 60) Zrbb 124) 107) ZBcb 43) 32) ZEcb 96) 62) ZRA 140) ZYA 160) 176) Zqx 16) 48) ZdK 78) ZWJ 109) ZxJ 122) ZFcb 112) 126) ZRL 123) 120) 107) ZBcb 43) 32) ZEcb 96
    have ZLcb:= R ZyP (R ZlR ZWF 80) 76
    have ZMcb:= R (R ZMV (R ZYab Zly 141) 153) ZnC 57
    have ZNcb:= R (R ZGP (R (R ZLcb (R (R (R Zaa (R (R ZEP (R (R (R ZJP (R (R (R ZKP (R (R (R ZyU (R (R (R (R ZyF (R (R ZUC (R (R (R ZDF (R (R (R (R (R (R ZOw (R ZAy (R (R (R ZeS (R ZAD (R ZMcb Zex 15) 61) 31) ZVw 29) ZmV 14) 25) 11) ZdD 154) ZaD 142) ZZC 140) ZKD 190) ZeD 160) 93) ZCS 10) ZXE 90) 188) ZkK 79) 74) ZTY 59) ZWF 80) ZgF 75) 111) ZzE 68) Zpbb 46) 63) ZKcb 127) ZtC 58) 60) Zrbb 124) ZWy 30) 32) ZEcb 96) 62) ZZJ 78) ZUJ 109) 12) ZvJ 108) 107) ZBcb 43
    have ZOcb:= R ZHP ZJA 48
    have ZPcb:= R (R (R ZJP (R (R ZEP (R (R ZKP (R Zaa (R (R ZOcb (R (R (R (R (R ZJP (R Zaa (R (R (R ZGP (R (R ZLcb (R (R (R (R (R (R ZcY (R (R ZGP (R ZLcb (R Zaa (R (R ZEP (R (R ZJP (R (R (R ZKP (R (R ZeS (R (R (R ZCP (R ZPT (R ZLX (R (R (R (R ZAD (R ZJw (R ZiS Zyw 14) 10) 61) ZFz 51) ZZC 140) ZKD 190) 188) 39) 87) Zlz 15) Zjbb 23) 31) Zpbb 46) 63) ZKcb 127) ZtC 58) 60) ZWy 30) 32) ZEcb 96) 62) 12) 107) ZBcb 43) 120) ZNcb 76) Zrbb 124) ZvJ 108) (R (R (R ZKw (R ZUC (R ZaW ZkF 75) 59) 11) ZeD 188) ZAz 140) 160) ZNcb 76) 12) ZvJ 108) 107) ZBcb 43) ZtC 58) 62) 60) Zrbb 124) (R Zlcb ZDH 76) 92) ZvJ 108) Zrbb 124) 112) (R (R (R (R (R (R ZeS (R ZAD (R ZUC ZND 59) 61) 31) ZfD 188) ZID 190) ZYA 160) ZtC 58) ZWy 30) 176) 62) 63) ZKcb 127) 32) ZEcb 96) 60) Zrbb 124) Zpbb 46
    have ZQcb:= R (R (R ZyP (R ZlR ZKJ 108) 76) Zox 12) Zww 80
    have ZRcb:= R ZyF ZXE 74
    have ZScb:= R (R ZGP (R (R ZEP (R (R (R ZKP (R (R ZJP (R (R Zaa (R (R ZDP (R (R (R ZHP (R ZJA (R (R (R (R (R (R ZGP (R (R ZyP (R Zubb ZKJ 108) 76) Zrbb 124) 107) ZBcb 43) (R (R ZJw (R ZKw (R (R (R (R (R ZGP (R (R ZJP (R ZEJ (R (R ZVC ZTL 59) ZkT 58) 123) 60) Zrbb 124) 107) ZBcb 43) (R (R (R (R ZeS (R ZCP (R (R (R ZuT ZTX 59) ZeG 83) Zmz 95) 87) 31) (R (R (R Zyz Zkz 31) ZhZ 30) Zby 24) 23) Zlab 30) ZnJ 122) 108) ZkF 75) ZCS 74) 11) 10) (R (R ZGP (R (R ZJP (R (R ZdW ZmU 58) ZKJ 108) 60) Zrbb 124) 107) ZBcb 43) 76) 12) ZfD 188) ZRA 140) ZYA 160) 176) 48) (R (R ZGP (R (R ZEP (R (R (R ZDP (R (R Zaa (R (R ZJP (R (R (R (R ZLcb (R (R (R ZKw (R ZJw (R (R (R ZEJ (R ZFJ (R (R (R (R ZUC (R ZDF (R (R (R (R (R ZAP (R ZcR ZYF 82) 86) Zbcb 94) ZdT 22) ZKG 89) ZeD 160) 93) 188) ZkK 79) ZTL 59) ZkT 58) 111) 123) ZCS 74) ZkF 75) 10) 11) (R (R (R (R (R ZGP (R (R ZEP (R (R (R ZDP (R (R Zaa (R (R ZJP (R (R (R (R ZAP (R (R ZuT (R (R ZaV (R (R ZDF (R (R ZcR ZKG 89) Zbcb 94) 93) ZkK 79) 111) ZTL 123) 59) ZYF 82) 86) ZdT 22) ZZC 188) ZAz 160) 60) Zrbb 124) 62) ZwH 92) 90) ZPcb 26) ZQcb 16) 32) ZEcb 96) 107) ZBcb 43) ZvJ 108) ZZJ 78) ZUJ 109) 140) (R (R (R (R ZRcb ZWF 80) ZgF 75) ZzE 68) ZwH 92) 76) 12) ZUJ 109) ZZJ 78) ZvJ 108) 60) Zrbb 124) 62) ZwH 92) 90) ZPcb 26) ZQcb 16) 32) ZEcb 96) 107) ZBcb 43) 112) ZwH 92) 90) ZPcb 26) 62) Zpbb 46) 60) Zrbb 124) 63) ZKcb 127) ZQcb 16) 32) ZEcb 96) 107) ZBcb 43
    have ZTcb:= R (R Ztz Zkz 31) Zby 24
    have ZUcb:= R ZGP (R ZVX ZkF 75) 107
    have ZVcb:= R ZNT ZKJ 108
    have ZWcb:= R (R ZGP (R ZcY (R (R ZEP (R (R ZKP (R (R ZScb (R (R (R ZHP (R ZRS (R (R (R (R (R ZCP (R ZPT (R (R ZDP (R (R (R ZyP (R ZJw (R (R (R ZAP (R (R ZqR (R Zsz (R (R ZKS ZYy 14) Zkw 3) 30) 7) Zey 24) 22) ZcX 86) ZCS 74) 10) 12) ZVcb 76) ZwH 92) 90) (R ZScb (R (R ZHP (R (R ZKP (R ZcY (R (R ZEP (R (R ZGP (R (R (R ZJP (R ZRS (R (R (R ZCP (R ZPT (R (R (R (R ZyP (R ZJw (R (R (R ZGP (R (R ZEP (R (R (R ZJP (R ZScb (R (R ZHP (R ZRS (R ZSC ZfD 188) 176) 48) ZYJ 112) 126) 60) Zrbb 124) ZQcb 16) 32) ZEcb 96) 107) ZBcb 43) (R ZRC (R (R ZPQ (R ZEP (R (R ZeS (R (R (R ZMP ZGz 3) ZmT 259) Zlz 15) 31) Zty 30) 32) 307) ZEC 51) 58) 59) 10) 12) (R (R ZGP (R (R ZScb (R (R (R ZKP (R (R ZNZ ZKJ 108) Zpbb 46) 63) ZKcb 127) ZYJ 112) 126) Zrbb 124) 107) ZBcb 43) 76) ZRA 140) ZfD 188) 39) 87) ZTcb 23) ZYA 160) 176) 60) Zrbb 124) ZQcb 16) 107) ZBcb 43) 32) ZEcb 96) 120) 63) ZKcb 127) 48) ZYJ 112) 126) 26) 39) 87) ZTcb 23) ZQA 136) ZRA 140) ZYA 160) 176) 48) ZxJ 122) ZYJ 112) 126) ZQcb 16) 63) ZKcb 127) 32) ZEcb 96) 120) 107) ZBcb 43
    have ZXcb:= R (R (R ZEP ZCcb 96) ZIy 12) ZFy 32
    have ZYcb:= R (R (R (R ZRcb ZgF 75) ZVF 80) ZzE 68) ZKJ 108
    have ZZcb:= R ZcY (R ZKP (R (R (R (R ZJT ZRZ 109) ZRL 123) ZzI 95) ZcN 128) 127) 120
    have Zadb:= R ZcY (R (R (R (R ZoT (R ZWI (R ZJT (R (R (R (R ZAP (R ZTM (R (R ZCP ZeL 87) ZhS 23) 119) 22) ZQJ 111) ZRJ 125) ZeI 86) 109) 94) 39) ZRL 123) ZzI 95) ZcN 128) 120
    have Zbdb:= R (R ZJP (R (R ZGP (R (R ZWcb (R (R ZcY (R (R ZCcb (R (R (R ZHP (R ZJA (R (R (R (R ZDP (R ZPT (R (R (R (R ZAP (R (R ZcY (R ZPT (R (R ZJP (R (R ZGP (R ZWcb (R ZCcb (R (R (R (R (R (R (R (R ZHP (R ZJA (R (R ZDP (R (R (R (R (R ZAP (R Zaa (R ZZcb (R (R (R (R Zaa (R (R ZJP (R (R ZGP (R ZWcb (R (R (R (R ZWC (R (R (R (R Zbw (R (R (R ZdB (R ZzD ZvB 54) 53) (R (R ZdB (R (R ZxC (R Zbw ZAC 129) 186) ZjD 62) 53) ZfR 177) 61) ZeB 177) 129) ZqC 57) ZlT 122) ZFz 51) 58) ZGz 3) Zpbb 46) ZXcb 26) 28) 107) ZBcb 43) 60) Zrbb 124) 62) (R (R Zbw (R ZAD (R ZeR ZeB 177) 61) 129) ZPC 58) 59) ZID 190) ZfD 188) 63) 62) 22) ZOW 86) ZGz 3) ZFz 51) ZxI 95) 90) ZXcb 26) 176) 48) Zkab 112) ZLy 32) ZIG 88) Zpbb 46) ZeG 83) ZFH 92) ZOy 20) 12) 28) 107) ZBcb 43) 60) Zrbb 124) 39) 120) (R (R ZWI (R ZXI (R (R (R ZXS (R (R ZyG ZhS 23) ZrL 119) 116) ZPE 68) ZJE 71) 80) 128) ZhI 94) 30) 22) ZOW 86) ZeG 83) ZxI 95) 39) 90) ZXcb 26) ZOy 20) ZQA 136) 176) 48) Zkab 112) ZLy 32) 12) ZIG 88) 120) ZFH 92) 28) Zpbb 46) 107) ZBcb 43) 60) Zrbb 124
    have Zcdb:= R Zaa (R (R ZGP (R ZcY (R (R ZWcb (R (R (R ZJP (R (R ZDP (R ZCcb (R (R ZZcb (R (R (R (R ZHP (R ZJA (R (R (R ZNw (R (R (R ZGP (R ZWcb (R (R (R ZJP (R (R ZDP (R (R ZcY (R ZCcb (R (R (R (R (R ZHP (R ZJA (R (R ZNw (R (R ZCP (R Zaa (R (R (R ZZcb (R ZHP (R ZJA (R (R (R ZJP (R ZWC (R (R (R (R (R (R ZUcb Zew 3) (R (R Zcbb (R ZSD (R (R ZeR (R ZKz ZkB 163) 177) ZPB 51) 55) 61) ZDA 47) 15) (R ZUcb Znz 15) 31) (R (R ZHP (R ZJA (R (R (R (R (R ZSD (R (R ZGP (R (R ZHP (R (R ZJA (R (R (R ZGw (R ZWD (R (R ZdB ZOB 53) ZgB 177) 55) 139) Ztcb 61) ZZD 191) 176) ZBA 47) 48) ZkF 75) 107) Znz 15) 31) ZFz 51) ZQB 55) ZBA 47) ZZD 191) 176) 48) Zew 3) 39) Zew 3) ZqC 57) 58) 60) ZZD 191) ZfD 188) 176) 48) 63) Zadb 127) ZQA 136) 62) 23) Zbdb 87) 11) ZRA 140) 176) 48) Zkab 112) ZLy 32) ZIG 88) Zpbb 46) 12) 120) ZYcb 76) 90) ZXcb 26) 60) Zrbb 124) ZFH 92) 28) 107) ZBcb 43) (R (R (R ZAD (R Zbbb Zew 3) 61) ZEC 51) ZPC 58) 59) 11) ZID 190) ZRA 140) 176) 48) Zkab 112) Zpbb 46) ZYcb 76) 63) ZLy 32) 12) 90) ZXcb 26) 60) Zrbb 124) ZFH 92) 28) ZIG 88) 120) 107) ZBcb 43) 62
    have Zddb:= R (R (R (R ZGP (R ZcY (R (R ZWcb (R (R (R ZJP (R (R ZDP (R ZCcb (R (R ZZcb (R Zaa (R (R (R (R (R ZHP (R ZJA (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R Zcdb (R (R (R (R (R (R (R ZGP (R ZCcb (R Zcdb (R ZWcb (R (R ZCP (R ZcY (R (R (R (R ZJP (R (R (R (R ZHP (R ZJA (R (R (R (R (R ZGP (R ZCcb (R (R Zaa (R ZcY (R (R ZWcb (R (R (R ZJP (R (R ZDP (R (R ZZcb (R (R (R ZWC (R (R (R ZAP (R (R Zaa (R ZzD ZAB 54) 62) (R ZDP (R (R (R ZAP (R ZAT ZZx 24) 22) (R (R Zux (R (R (R ZeR (R Zbw ZJz 3) 51) Zwx 129) ZiB 177) 146) ZaG 82) 18) ZuD 54) 90) 61) 22) ZdX 86) ZlT 122) 58) Zpbb 46) ZOy 20) 63) ZLy 32) 90) ZXcb 26) 60) Zrbb 124) ZFH 92) 28) ZIG 88) 120) 62) ZCS 74) 12) 107) ZBcb 43) ZID 190) ZfD 188) ZVA 150) 176) 48) Zkab 112) Zpbb 46) ZLy 32) 60) Zrbb 124) ZFH 92) ZIG 88) 120) 23) Zbdb 87) 28) 10) 12) 107) ZBcb 43) (R (R (R (R (R (R (R ZyD (R ZAD (R (R (R (R (R (R ZeR (R (R (R (R (R (R (R (R Zbw (R (R (R (R (R (R (R (R (R (R (R (R ZuN ZEN 210) Zvx 18) ZLN 214) ZaO 230) ZGN 211) ZbO 231) ZAB 22) ZTz 102) ZON 217) Zfw 19) ZGz 39) Zky 25) 3) ZjB 153) ZiB 146) ZeB 129) ZWN 223) ZkO 247) ZgO 239) ZjO 246) 177) ZND 31) ZLD 55) ZlD 29) ZMD 47) ZBB 118) 61) 54) ZoO 250) ZrO 251) ZCC 57) ZEC 51) ZPC 58) ZTL 123) 59) ZzN 202) ZAN 203) ZCS 74) ZIw 11) 10) ZUN 222) ZAO 256) ZmO 248) Ziab 56) ZeO 238) ZtO 252) ZcO 235) ZTN 220) ZQN 218) ZIN 212) ZOy 20) ZYN 224) ZhO 240) ZID 190) ZDN 204) ZYcb 76) ZzO 255) Zadb 127) ZQA 136) 176) 48) Zkab 112) Zpbb 46) ZxO 254) ZFU 253) 62) 63) ZLy 32) 12) 90) ZXcb 26) 60) Zrbb 124) ZFH 92) 28) ZIG 88) 120) 107) ZBcb 43) ZNN 215) Zbdb 87
    have Zedb:= R ZJP (R ZcY (R ZWC (R (R Zcbb (R (R (R (R ZFP (R ZVD (R (R ZeJ (R (R ZXI ZJE 80) ZAI 95) 71) ZkJ 104) 31) 103) ZUab 55) ZBA 39) ZEA 111) 47) ZvD 61) 58) 120) 60
    have Zfdb:= R (R (R ZJP (R (R ZGP (R ZWcb (R (R ZDP (R (R (R ZCP (R (R ZcY (R (R (R ZCcb (R (R ZZcb (R Zaa (R (R (R (R (R (R (R ZHP (R (R (R (R (R (R (R (R (R (R (R (R (R (R Zedb (R (R (R (R ZDJ (R ZEJ (R (R (R (R (R (R (R (R ZbH (R ZZG (R (R ZAP (R (R (R (R (R (R (R (R (R (R ZCD (R (R ZXI (R (R (R ZMR (R (R (R (R (R (R ZxN ZaO 230) ZHN 211) ZcK 102) ZWN 223) ZkO 247) ZgH 83) 78) ZND 31) ZLD 55) 95) ZKN 213) 61) ZiO 246) ZEN 210) ZON 217) ZXR 80) ZsG 85) ZOx 54) ZaG 18) ZLG 25) ZKG 93) 22) ZMN 214) 82) 89) ZdX 86) ZgO 239) ZoJ 74) ZnJ 122) ZEA 47) ZQJ 109) ZoO 250) 108) 111) ZrO 251) ZPC 58) ZTL 123) 59) ZAO 256) ZmO 248) Ziab 56) ZeO 238) Zpbb 46) ZtO 252) ZcO 235) ZTN 220) ZQN 218) ZIN 212) ZOy 20) ZYN 224) ZhO 240) 48) Zkab 112) ZDN 204) ZYcb 76) ZzO 255) ZxO 254) ZFU 253) 62) 63) ZLy 32) 12) ZFH 92) ZIG 88) 120) ZNN 215) 23) ZVN 222) ZhI 94) 90) ZXcb 26) 28) 107) ZBcb 43) 60) Zrbb 124) ZBN 203
    have Zgdb:= R (R ZGP (R (R ZJP (R ZcY (R (R ZWcb (R (R (R ZDP (R (R ZyP (R (R (R (R (R ZuF ZxH 92) ZgF 75) ZXE 74) ZzE 68) ZKJ 108) 76) (R (R ZEP (R (R (R (R ZJP (R (R ZGP (R ZWcb (R (R ZDP (R (R ZcY (R ZCcb (R (R (R (R (R ZGP (R ZCcb (R (R ZWcb (R (R ZJP (R (R ZGP (R (R (R ZcY (R (R ZCcb (R (R (R ZHP (R ZJA (R (R (R (R (R ZDP (R (R (R (R Zddb (R (R (R (R ZNw (R Zfdb ZkF 75) 11) ZRA 140) ZYcb 76) ZyN 202) 30) Zbdb 87) Zadb 127) ZQA 136) 90) ZXcb 26) ZfD 188) ZZD 191) ZID 190) 176) 48) Zkab 112) ZLy 32) 12) ZIG 88) 120) ZFH 92) Zpbb 46) 107) ZBcb 43) 60) Zrbb 124) 28) (R (R (R Zddb (R (R ZWcb (R (R (R ZJP (R (R ZDP (R (R (R ZCP (R Zaa (R ZcY (R (R (R (R (R (R ZHP (R ZJA (R (R (R ZZcb (R (R (R (R (R Zedb (R Zfdb (R (R (R (R (R ZKS (R ZAw (R (R (R (R (R ZCD (R ZdB ZuB 53) 54) (R (R (R ZYab Zhx 15) ZND 31) ZMD 47) 61) ZYw 141) ZfB 177) Zjw 7) 138) 3) ZiF 79) ZCC 57) ZEC 51) ZPC 58) 75) 59) ZID 190) ZZD 191) ZfD 188) ZTA 143) 63) Zadb 127) ZQA 136) 176) 48) Zkab 112) Zpbb 46) ZLy 32) ZFH 92) ZIG 88) 120) 62) 23) Zbdb 87) ZhI 94) 90) ZXcb 26) 60) Zrbb 124) ZIw 11) 28) Zax 14) 30) ZzN 202) ZCS 74) 10) 12) 107) ZBcb 43) (R (R Zmbb ZhN 128) ZxJ 122) 126) ZYcb 76) ZLy 32) 12) 120) ZFH 92) 90) ZXcb 26) 28) 107) ZBcb 43) 60) Zrbb 124) (R ZHP Zpx 48) 16) Zkab 112) 96) ZLy 32) 12) 90) ZXcb 26) ZFH 92) 28) ZIG 88) 120) 60) Zrbb 124) 107) ZBcb 43
    have Zhdb:= R ZcY (R (R (R ZGP (R (R (R (R ZyP (R (R (R ZyU (R (R (R (R (R (R ZtF ZgF 75) ZAH 92) (R (R ZvF (R ZKP (R (R (R (R ZNZ (R (R (R (R (R (R Zaa (R ZYI (R ZzL (R ZDF (R (R ZaL ZZH 86) ZBB 54) 93) 118) 94) 62) ZkK 79) ZpN 128) ZYJ 126) ZXJ 102) ZMR 95) 112) ZHF 78) ZXU 116) ZRE 104) 63) 74) ZQJ 109) 68) ZsV 127) ZAH 92) ZgF 75) 111) ZVF 80) ZKJ 108) 76) Ziab 56) Zpbb 46) Zrbb 124) 107) ZBcb 43) ZJG 88) 120
    have Zidb:= R ZUcb ZQw 15
    have Zjdb:= R (R ZJP (R (R ZGP (R (R (R ZHP (R (R ZcY (R ZoT (R ZJA (R (R (R (R ZzP (R ZGcb (R (R (R (R ZJw (R ZKw (R (R ZnZ Zidb 14) ZGz 3) 11) 10) ZKJ 76) ZoJ 74) ZbR 26) 108) 20) Zgdb 84) ZRA 140) ZfD 188) 176) 39) 120) Zpbb 46) 48) ZFcb 112) ZRL 123) 107) ZBcb 43) 60) Zrbb 124
    have Zkdb:= R (R ZJP (R (R ZzP (R (R (R (R ZKP (R (R (R ZOcb (R ZYY (R (R (R (R ZJw (R ZKw (R (R ZnZ (R Zidb Zew 3) 14) ZbR 26) 11) 10) ZoJ 74) ZfD 188) ZRA 140) 108) 176) ZLZ 76) Zpbb 46) 63) Zjdb 127) ZBcb 43) ZOy 28) 20) Zgdb 84) 60) Zrbb 124
    have Zldb:= R Zhdb (R (R (R Zhdb (R (R (R (R Zhdb (R ZJP (R (R ZzP (R (R (R ZKP (R ZDP (R ZLX (R (R (R ZDP (R (R ZcY (R (R (R ZOcb (R (R (R (R Zkab (R ZUW (R (R (R (R ZcY (R (R ZGP (R (R (R (R (R ZMZ (R (R (R ZzL ZSK 116) ZpN 128) ZmJ 104) 112) ZKJ 108) Ziab 56) Zpbb 46) Zgdb 84) 107) ZJG 88) 120) ZBcb 43) Zrbb 124) (R ZcY (R (R (R ZJP (R (R Zwab (R (R (R ZYI Zfcb 95) ZIM 94) ZdK 78) 126) Zpbb 46) 60) Zrbb 124) ZJG 88) 120) 118) 76) 32) ZXF 80) ZpN 128) ZvJ 108) 112) Zpbb 46) ZJG 88) 120) Zrbb 124) 26) ZfD 176) ZKD 190) 188) 26) 63) Zjdb 127) ZOy 28) 20) Zgdb 84) 60) 12) Zrbb 124) (R Zkdb (R ZcY (R (R ZDcb ZvJ 108) ZJG 88) 120) 112) 90) ZBcb 43) 12) (R (R (R ZUW (R Zkdb ZvJ 112) 108) ZvH 90) ZAH 76) 92) Zrbb 124) 12
    have Zmdb:= R ZcY (R (R (R ZzP (R ZDP (R (R (R ZAP (R (R (R ZoW (R ZuG ZNE 70) 80) ZWK 118) ZjI 94) 86) ZfV 22) Zpab 82) 26) 20) ZJG 88) ZhN 128) 120
    have Zndb:= R (R ZcY (R (R Zhdb (R (R (R ZJP (R (R ZzP (R Zhdb (R (R ZcY (R (R (R (R Zaa (R (R (R (R (R ZHP (R (R ZRS (R (R (R (R (R (R ZJP (R (R ZzP (R Zhdb (R (R (R Zaa (R (R ZGP (R (R ZHP (R ZRS (R (R ZRC (R (R (R ZcY (R (R (R (R (R (R Zmdb (R (R ZYY (R ZJw (R (R (R ZDP (R (R (R ZbH (R ZYI (R ZXR ZKG 93) 80) 89) ZMR 95) ZgI 94) 90) Zxy 26) ZoJ 74) 10) 108) ZVcb 76) 90) ZJG 88) ZxJ 122) ZWJ 109) ZdK 78) ZhN 128) 120) ZRA 140) ZUA 148) 58) ZfD 188) 176) 48) ZYJ 112) 107) ZBcb 43) 126) Zldb 62) ZOy 28) 12) 20) Zgdb 84) 60) Zrbb 124) (R (R (R ZJw (R ZDP (R (R ZpZ (R (R ZAP (R (R (R (R ZUI (R ZzL ZTE 104) 80) ZWK 118) ZjI 94) Zgy 32) 86) ZSK 116) 24) ZfV 22) 26) 10) ZvH 90) ZAH 76) 92) ZUA 148) ZfD 188) ZRA 140) 176) ZMR 95) 48) ZhN 128) ZdK 78) ZWJ 109) ZYJ 112) 126) Zldb 62) Ziab 56) ZJG 88) 120) ZOy 28) 12) 20) Zgdb 84) 60) Zrbb 124) (R (R (R (R ZHP (R (R (R (R Zkab (R ZUI (R (R ZHY ZvH 90) ZAH 76) 94) 92) ZhY 95) ZpN 128) ZvJ 108) 112) Zpx 48) Zox 32) Zww 80) 16) 12) ZJG 88) 120) Zrbb 124
    have Zodb:= R (R ZJP (R (R ZzP (R (R ZEP (R (R (R ZGP (R (R ZyP (R (R ZyU (R (R (R (R ZEJ (R ZKP (R (R ZLZ (R (R (R (R (R Zaa (R (R ZDF (R (R ZDP (R ZjT (R (R ZVC (R (R (R (R (R (R (R ZeS (R ZAD (R ZAy (R (R ZMcb Zlz 15) ZmV 14) 25) 61) 31) ZdD 154) ZaD 142) ZKD 190) ZeD 160) ZYE 10) ZWy 30) 188) ZVw 29) 74) 26) ZmU 58) 93) (R (R ZvF ZXE 74) ZxH 92) 90) 62) ZkK 79) ZWF 80) ZYJ 126) ZZJ 78) 112) ZTL 59) 63) 123) ZQJ 109) ZsV 127) ZgF 75) 111) ZKJ 108) 76) Zpbb 46) 107) ZBcb 43) ZKy 28) 32) Zndb 96) 20) Zgdb 84) 60) Zrbb 124
    have Zpdb:= R (R ZEP (R Zodb (R (R (R ZzP (R (R (R ZJP (R (R ZDP (R (R Zaa (R (R ZHP (R ZRS (R (R (R (R Zsz (R ZRC (R ZCx Zsy 18) 58) 30) ZUA 148) ZfD 188) ZYA 160) 176) 48) ZYJ 112) 126) (R ZDP (R (R ZEP (R Zodb (R (R (R ZzP (R (R (R ZJP (R (R (R ZbR Zqcb 188) ZWy 30) ZKy 28) 60) Zrbb 124) Zgy 24) 20) Zgdb 84) Zox 16) 12) 32) Zndb 96) 26) 62) 26) ZKy 28) 60) Zrbb 124) Zgy 24) 20) Zgdb 84) Zox 16) 12) 32) Zndb 96
    have Zqdb:= R (R (R ZLX Zqcb 188) ZWy 30) Zox 16
    have Zrdb:= R ZDF (R (R (R (R ZOF ZDE 71) ZkK 111) ZiF 75) ZRF 80) 79
    have Zsdb:= R (R ZEP (R Zodb (R (R Zaa (R Zkdb (R (R ZJP (R (R ZGP (R (R ZzP (R (R ZEP (R (R (R Zodb (R Zaa (R (R (R (R ZKP (R Zpdb (R (R (R (R (R (R ZRC (R (R (R Zsz (R Ztz (R (R (R ZCx (R (R (R (R ZAP (R ZCP (R (R ZcR (R Zrdb ZKG 93) 89) ZbG 82) 87) 86) Zlz 15) Zmz 95) Zbz 94) 18) ZTcb 23) ZdT 22) 31) 30) ZbD 148) ZeD 160) 188) (R (R ZkT (R ZJw ZaF 10) 74) ZmU 76) 58) (R (R (R (R (R ZJP (R (R ZGP (R (R ZzP (R (R ZEP (R (R (R Zodb (R Zaa (R (R Zpdb (R (R (R (R (R Zsz (R (R ZCx (R ZSC (R (R ZAP (R (R (R ZEJ (R ZcR (R (R ZDF ZKG 93) ZiF 79) 89) 75) ZbG 82) ZTL 123) 86) Zbz 94) 59) 18) ZdT 22) 30) ZZC 188) ZGx 148) ZAz 160) Zox 16) 90) Zqdb 26) 62) 12) Zgy 24) ZKy 28) 32) Zndb 96) 20) Zgdb 84) 107) ZBcb 43) 60) Zrbb 124) ZvJ 108) ZZJ 78) ZUJ 109) 140) ZUJ 109) ZZJ 78) ZvJ 108) 90) 63) Zjdb 127) Zox 16) Zqdb 26) 62) 12) Zgy 24) ZKy 28) 32) Zndb 96) 20) Zgdb 84) 107) ZBcb 43) 60) Zrbb 124) 112) 62) Zox 16) 12) 32) Zndb 96
    have Ztdb:= R Zpdb (R (R ZEP (R Zodb (R (R (R ZzP (R (R (R ZJP (R (R (R ZGP (R (R (R ZHP (R (R ZRS (R (R (R (R (R ZYY (R Zsz (R ZJw (R ZKw (R ZDx (R ZrZ ZoJ 74) 19) 11) 10) 30) 108) (R (R (R (R ZJw (R Zsz Zuy 30) 10) ZEy 28) ZYA 160) ZRA 140) 26) ZUA 148) ZRA 140) ZYA 160) 176) ZVcb 76) 48) ZxJ 122) ZYJ 112) 107) ZBcb 43) ZKy 28) 60) Zrbb 124) Zgy 24) 20) Zgdb 84) Zox 16) 12) 32) Zndb 96) 90
    have Zudb:= R (R ZEP (R Zodb (R (R (R Zaa (R Zkdb (R Zodb (R (R ZJP (R (R ZzP (R (R ZEP (R (R (R (R ZGP (R (R Zaa (R (R ZKP (R Zpdb (R Zsdb (R (R (R (R (R (R (R (R Zsz (R Ztz (R (R (R (R (R (R ZAP (R ZCP (R Zrdb (R ZEP (R Ztz (R (R (R ZCP (R (R ZXH ZVw 29) ZpG 85) 87) Zmz 95) ZTcb 23) 31) 32) 93) 87) 86) Zlz 15) Zmz 95) Zbz 94) ZTcb 23) ZdT 22) 31) 30) (R Zpdb (R (R Zsdb (R (R (R ZEP (R Zodb (R (R (R ZJP (R (R ZzP (R (R (R ZBW ZeD 188) ZAz 140) ZKy 28) 20) Zgdb 84) 60) Zrbb 124) Zox 16) 12) 32) Zndb 96) ZxH 76) 92) Ztdb 126) 90) 160) (R ZKP (R Zaa (R ZzM ZmD 61) 62) 63) 125) ZUJ 109) ZZJ 78) ZvJ 108) Zgy 24) ZOG 89) 92) 90) 63) Zjdb 127) 62) Ztdb 126) 107) ZBcb 43) Zox 16) ZKy 28) 32) Zndb 96) 20) Zgdb 84) 60) Zrbb 124) 12) 112) 62) Ztdb 126) Zox 16) 12) 32) Zndb 96
    have Zvdb:= R Zaa (R (R ZPA (R (R (R (R Zyz (R ZAD (R (R ZaT Zlz 15) ZmV 14) 61) 31) ZSA 142) ZID 190) ZYA 160) 176) ZrA 46) 62
    have Zwdb:= R (R ZcY (R (R (R (R ZyP (R (R (R (R ZuJ (R ZtJ (R ZQK (R ZKK (R ZDP (R (R (R (R ZyP (R (R (R ZcY (R (R (R (R ZQK (R ZtJ (R (R (R (R ZES (R ZJV (R ZeV (R (R (R ZyP (R (R (R ZDP (R (R ZcY (R (R Zaa (R (R ZuJ (R (R ZES (R (R ZKK (R ZQK (R (R ZtJ (R (R (R (R (R (R ZtJ (R (R ZcY (R (R (R (R ZQK (R (R (R ZKP (R (R (R (R (R ZNV (R ZYI (R ZDF (R (R (R (R ZsH (R ZSM (R ZyW ZeL 87) 119) 83) ZTH 125) ZRH 89) ZRK 84) 93) 94) 116) ZkV 109) ZoK 79) ZzI 95) ZOL 123) 127) ZJG 88) ZAH 92) 111) ZXF 80) ZmJ 104) ZpN 128) 120) ZWE 78) 74) ZMJ 108) Zvdb 63) ZiP 60) ZAab 24) ZYE 10) 74) ZHA 47) 111) 48) ZmJ 104) 124) ZwC 58) 122) ZnU 30) 62) ZpN 128) 120) ZAH 92) 26) ZpR 90) ZMJ 108) 76) Zudb 110) ZXF 80) 32) 43) 124) ZJG 88) ZAH 92) ZWE 78) 74) 111) ZMJ 108) ZmJ 104) ZpN 128) 120) ZXF 80) Zudb 110) 76) (R (R (R ZJP (R (R ZKP (R (R ZUC (R (R (R ZPA (R (R ZzP (R (R Zmdb (R ZAP (R (R (R (R ZLM ZrA 62) ZWK 118) ZjI 94) ZSJ 125) 86) 109) ZfV 22) 20) (R ZyP (R (R ZcY (R (R (R (R ZGP (R Ztbb ZdV 109) 43) ZzE 68) ZCcb 107) ZpN 128) 120) ZAH 92) 76) 84) 46) ZfD 176) ZbD 148) 188) ZTY 59) 63) (R ZcY (R (R (R (R ZQK (R (R (R (R (R ZYI ZVR 94) ZkV 109) ZoK 79) ZzI 95) ZJG 88) 111) ZXF 80) ZmJ 104) ZpN 128) 120) 127) 60) ZKL 58) ZFL 124) 126) ZHA 47) ZWE 78) 26) 48) 111) 74) 122) ZpR 90) ZMJ 108) ZAH 92) 76) Zudb 110) ZmJ 104) ZpN 128) 120) ZXF 80
    have Zxdb:= R Zaa (R ZcY (R Zwdb (R (R (R (R (R (R ZtJ (R ZQK (R ZKK (R ZES (R (R (R (R ZWS (R (R (R ZJV ZeV 43) ZGO 32) ZWE 78) 76) ZBH 92) ZHA 47) ZCS 10) 124) 48) 111) 74) Zudb 110) ZJG 88) ZmJ 104) ZpN 128) ZXF 80) 12) 120) 62
    have Zydb:= R (R ZrJ ZvT 74) ZTW 122
    have Zzdb:= R Zxdb (R (R ZGP (R (R (R Zaa (R ZcY (R Zwdb (R (R (R (R (R (R (R ZYI (R Zydb (R (R (R (R ZMK (R (R ZDF ZhK 109) (R (R ZMK ZoK 111) ZRF 80) 79) 111) (R (R (R ZLT ZAX 184) Zudb 110) ZGK 111) 48) ZYH 93) ZfI 78) 90) 94) ZzI 95) Zudb 110) ZJG 88) ZmJ 104) ZpN 128) ZXF 80) 12) 120) 62) ZLJ 124) ZMJ 76) 43) ZIJ 107) 108
    have ZAdb:= R ZcY (R (R (R ZUS Zcab 176) Zudb 110) ZfU 47) 120
    have ZBdb:= R ZKP (R ZdS (R (R ZNR ZVU 125) ZdV 111) 109) 63
    have ZCdb:= R ZcY (R Zwdb (R (R (R Zxdb (R (R (R (R Zxdb (R (R ZGP (R (R (R Zaa (R Zwdb (R (R ZcY (R (R (R (R (R ZTI (R ZSI (R (R (R (R Zydb ZBdb 90) ZyI 79) ZzI 127) ZOR 93) 94) 95) (R Zxdb (R (R ZcY (R (R Zaa (R (R (R ZGP (R (R (R (R (R ZMK ZAdb 48) ZpN 128) ZXF 80) Zudb 110) (R Zxdb (R (R ZJP (R (R ZGP (R (R ZKP (R (R ZSC (R Zwdb (R Zxdb (R (R (R ZJP (R (R ZGP (R (R ZKP (R (R (R ZJP (R Zaa (R (R ZDP (R (R (R ZrJ (R ZUC (R ZXW ZCS 10) 188) 74) ZtC 58) ZTW 122) 26) Zudb 110) 62) 60) (R (R (R ZcY (R (R Zaa (R (R (R (R (R (R (R ZJw (R ZKw (R (R (R ZrJ (R (R ZYI (R (R (R ZCY (R ZCP (R (R (R Zyz (R ZFP (R (R (R (R ZAP (R ZMR (R (R ZJF ZiI 94) ZBE 70) 78) 86) ZgK 109) Zaz 14) ZZy 22) 103) 30) ZQB 39) Zby 24) 23) 55) ZxI 87) Zoz 31) 95) (R ZLbb ZNI 95) 94) 122) ZFw 75) ZCS 74) 11) 10) ZZC 140) ZbE 191) ZJG 88) ZmJ 104) ZpN 128) ZXF 80) 62) ZqT 160) 120) Zudb 110) ZUL 123) 90) ZFC 59) 63) Zzdb 127) 43) ZIJ 107) 60) ZMJ 76) ZLJ 124) 108) 12) 188) ZFC 59) 63) Zzdb 127) 43) ZIJ 107) 60) ZLJ 124) 108) 111) 43) ZIJ 107) ZMJ 76) 62) ZmJ 104) 120) ZLJ 124) 108) 32) Zudb 110) ZJG 88) ZpN 128) 120) ZXF 80) 12) 62) ZMJ 76) ZLJ 124) 43) ZIJ 107) 108) (R (R (R ZDP (R (R (R ZrJ (R (R ZJw ZDZ 140) ZCS 10) 74) Zydb 94) ZTW 122) 26) ZzH 84) ZvH 90) 92) ZMJ 76) ZLJ 124) 108) Zudb 110) ZpN 128) 12) 120
    have ZDdb:= R ZYT ZLJ 108
    have ZEdb:= R (R ZcY (R (R (R (R (R (R (R ZbV (R ZtJ (R ZQK (R (R (R ZtT (R ZOU (R (R (R (R ZjR ZOR 93) ZfK 109) ZGO 32) ZVF 80) 107) 109) ZWE 78) ZGO 32) 111) 74) 48) ZMJ 108) ZAH 92) Zudb 110) ZJG 88) ZmJ 104) ZpN 128) 120) ZXF 80
    have ZFdb:= R ZFY Zudb 110
    have ZGdb:= R Zwdb (R ZCdb (R (R (R ZJP ZFdb 60) ZDdb 124) ZEdb 76) 126) 12
    have ZHdb:= R ZcY (R (R (R (R (R Zwdb (R ZCdb (R (R ZJP (R (R (R Zwdb (R ZCdb (R (R (R ZcY (R (R (R (R ZGdb (R (R ZGP (R (R ZTI (R ZSI (R (R (R ZrJ (R ZVR (R (R ZNR ZdV 111) ZBM 125) 109) 122) ZyI 79) ZwT 74) 94) 95) (R ZGdb (R (R ZGP (R Zwdb (R ZCdb (R (R (R ZJP (R ZcY (R (R (R (R (R (R (R ZGdb (R (R ZGP (R Zwdb (R ZCdb (R (R (R ZJP (R ZcY (R (R (R (R (R (R (R ZDP (R (R ZKP (R (R (R (R ZYI (R (R (R ZCP (R (R Zyz (R (R ZAP (R (R ZBL (R ZBY ZUU 55) 119) ZWK 118) 86) ZUy 22) 30) Zby 24) 23) ZxI 87) Zoz 31) 95) (R Zwdb (R ZCdb (R (R (R (R ZJP (R ZcY (R (R ZGP (R (R (R (R (R ZAP (R (R Zyz ZMY 31) Zey 24) 22) ZjI 86) Zgz 30) ZqT 160) ZFC 59) 43) ZIJ 107) 120) 60) ZDdb 124) Zudb 110) ZEdb 76) 126) 12) 94) ZqT 160) ZFC 59) 63) (R ZGdb (R (R ZGP (R Zwdb (R ZCdb (R (R ZcY (R (R (R (R (R (R (R (R ZYI (R (R (R ZrJ (R (R ZBL ZcU 119) ZFM 118) 122) ZGS 74) ZlI 78) 94) ZzI 95) Ziab 56) Zudb 110) ZJG 88) ZmJ 104) ZpN 128) ZXF 80) 120) ZEdb 76) 126) 12) 43) ZIJ 107) 108) 127) 26) Ziab 56) Zudb 110) ZJG 88) ZmJ 104) ZpN 128) ZXF 80) 120) 60) ZDdb 124) ZEdb 76) 126) 12) 43) ZIJ 107) 108) (R (R (R (R ZrJ (R ZYI (R (R (R (R (R (R ZJw (R ZMR (R ZKP (R ZCP (R (R (R ZCY ZUab 55) ZdV 111) ZXD 191) 23) 63) 109) 140) ZaS 59) ZxI 87) ZzI 127) ZZE 78) ZaF 10) 95) 74) ZgI 94) ZJL 122) (R (R ZYI Zoz 95) ZgI 94) 31) 90) Zudb 110) ZJG 88) ZmJ 104) ZpN 128) ZXF 80) 120) 60) ZDdb 124) ZEdb 76) 126) 12) 43) ZIJ 107) 108) 32) 43) ZIJ 107) 108) Zudb 110) ZJG 88) ZpN 128) 120) ZXF 80) ZEdb 76) 126) 12) (R (R (R ZDP (R ZzP (R (R ZzL (R (R (R ZAP (R (R (R ZfV (R (R (R (R ZJw (R ZRC (R (R ZJx Zty 30) Zwy 18) 58) 10) ZPx 150) ZbD 188) ZGx 140) 148) Zhw 6) Zdy 24) 22) ZXK 54) ZWK 86) 118) ZSK 116) 20) 26) ZzH 84) ZvH 90) 92) ZEdb 76) 60) ZDdb 124) 126) 12) ZpN 128) ZmJ 104) Ziab 56) ZJG 88) 120
    have ZIdb:= R ZcY (R (R (R (R Zaa (R (R ZDP (R (R (R ZHP (R (R ZJV (R ZTR (R (R ZuJ (R (R ZtJ (R (R (R (R (R ZKP Zvdb 63) (R (R ZDP (R Zaa (R (R (R ZuJ (R (R ZJV (R ZcY (R (R (R (R (R (R ZiY (R ZFP (R (R (R ZBL ZdL 119) ZkJ 104) ZBB 118) 103) 54) ZEz 39) Ziab 56) ZJG 88) ZVF 80) ZlN 128) 120) 43) ZwC 58) 122) ZNJ 108) Zudb 110) 62) 26) ZOT 90) 127) ZfU 47) ZID 190) ZYE 10) 74) ZwC 58) 122) Zudb 110) 176) 43) ZNJ 108) 48) ZHdb 112) ZnU 30) 26) ZOT 90) 62) ZAH 92) ZVF 80) ZlN 128) 120
    have ZJdb:= R ZAD (R (R Zbbb ZHz 51) ZIz 3) 61
    have ZKdb:= R (R ZiY (R ZKP (R ZJdb ZVz 46) 63) 54) ZJZ 127
    have ZLdb:= R ZES ZwZ 108
    have ZMdb:= R (R (R ZLdb (R (R (R Zaa (R ZHP (R (R ZJV (R ZTR (R (R (R ZuJ (R (R ZDP (R (R (R (R ZcY (R (R ZKdb ZnU 30) ZlN 128) 120) ZAH 92) ZVF 80) ZwC 58) 26) ZOT 90) 122) Zudb 110) ZID 190) 176) 43) ZNJ 108) 48) 62) (R (R ZIdb ZAab 24) ZAH 92) 32) ZHdb 112) 124) Zudb 110) ZHdb 112
    have ZNdb:= R Zaa (R ZTR Zcab 176) 62
    have ZOdb:= R (R (R ZHP (R (R ZNdb Zudb 110) ZMdb 76) 48) ZHdb 112) (R (R ZcY (R (R (R (R ZyP (R ZLdb (R ZcY (R ZyP (R (R (R ZDP (R Zaa (R (R ZHP (R (R ZJV (R ZTR (R (R ZuJ (R (R (R (R (R (R ZKdb (R ZcY (R ZyP (R (R ZDP (R Zaa (R (R ZHP (R (R (R ZuJ (R (R ZtJ (R (R ZIdb (R ZyP (R (R ZDP (R (R (R Zaa (R (R (R (R (R (R ZCP (R ZzP (R (R (R ZkG (R (R Zyy (R (R (R ZzP (R (R ZPT (R Zaa (R (R (R ZRU (R ZLA (R ZSU (R (R ZKP ZeL 127) ZBA 63) 119) 47) 54) ZJG 88) ZlN 128) 62) 39) ZRK 116) 84) ZrA 46) ZXA 176) 154) ZZR 18) 82) ZRK 116) ZzE 68) 84) 87) Zgy 20) Zby 23) ZJG 88) Zqx 16) ZnU 30) 62) ZlN 128) ZPH 92) 26) ZVF 80) 76) 24) ZYE 10) 74) ZwC 58) 122) Zudb 110) ZNJ 108) 48) ZHdb 112) 62) 26) ZOT 90) 76) 120) 32) ZID 190) ZnU 30) ZlN 128) ZVF 80) ZwC 58) 122) Zudb 110) 176) 43) ZNJ 108) 48) ZHdb 112) 62) 26) ZOT 90) ZAH 92) 76) 120) 124) 76) Zudb 110) ZHdb 112) (R Zaa (R (R (R (R (R (R (R (R ZtJ (R (R ZNS (R ZDP (R (R (R (R ZJw (R ZSI (R ZYI (R (R (R (R Zyz (R ZCP Zby 23) 24) ZxI 87) Zoz 31) ZAz 160) 95) 32) 140) ZnU 30) ZEF 80) ZCS 10) 26) 78) ZAY 94) 74) ZpR 90) ZzZ 108) ZlN 128) ZBH 92) Zudb 110) ZJG 88) ZHdb 112) 62) 12) 120) ZMdb 76) 124
    have ZPdb:= R ZHP ZTR 48
    have ZQdb:= R (R ZuJ ZFL 122) ZNJ 108
    have ZRdb:= R ZcY (R (R ZGP (R ZuZ ZKJ 108) 107) ZfU 43) 120
    have ZSdb:= R ZRC ZfT 58
    have ZTdb:= R (R (R ZJP ZSdb 60) ZQdb 124) Zudb 110
    have ZUdb:= R (R ZHP (R (R (R ZKA (R (R ZOdb (R ZTdb ZwZ 108) 126) ZfD 188) 176) ZRdb 47) Zudb 110) 48) ZHdb 112
    have ZVdb:= R (R ZrJ ZJL 122) ZXE 74
    have ZWdb:= R (R (R ZuJ ZzZ 108) ZFL 122) Zudb 110
    have ZXdb:= R ZcY (R (R ZGP (R ZJP (R ZyP (R ZRC (R ZBZ ZZC 140) 188) 12) 60) 107) ZfU 43) 120
    have ZYdb:= R ZcY (R (R (R ZHP (R ZOdb (R (R (R ZyP (R (R ZJP (R (R (R ZHP (R ZOdb (R (R ZyP (R (R ZJP (R ZcY (R (R (R ZOdb (R (R ZyP (R (R (R (R ZHP (R (R (R ZaR Zcab 176) (R ZOdb (R (R ZrJ (R (R (R (R (R ZHP ZXdb 48) ZWdb 124) ZHdb 112) ZUdb 76) ZKL 58) 122) Zudb 110) 126) 47) (R ZDP (R ZOdb (R (R ZyP (R (R ZcY (R (R (R ZHP (R (R (R ZGS (R ZJw (R (R (R (R (R (R (R (R (R ZzR (R ZYI (R ZKA (R (R (R (R ZKP (R ZCP (R (R (R (R (R (R ZFP (R Zyz (R (R ZeJ (R (R (R ZAP (R ZWx (R (R ZLM (R ZvG (R ZwM ZTO 61) 85) 125) ZWK 118) 21) 86) Zow 7) ZUy 22) 71) ZkJ 104) 30) 103) ZUab 55) Zby 24) ZBA 39) ZEA 111) ZPdb 62) 23) 63) ZxI 87) ZzI 127) Zoz 31) 47) 95) 32) ZRA 176) ZYx 151) ZAz 160) ZGF 94) ZEF 80) ZAF 109) ZzF 93) (R ZbF ZFF 78) 70) 140) 78) ZCS 10) ZJG 88) 48) Zudb 110) ZhN 128) 120) ZHdb 112) 12) ZUdb 76) 126) 26) 74) 48) Zudb 110) ZWdb 124) ZHdb 112) 12) ZUdb 76) 126) (R (R ZrJ (R (R ZJw (R (R ZKA (R (R ZGP (R (R ZOcb (R (R (R (R (R (R ZRC (R (R ZKM (R (R ZAP (R (R (R ZYI (R (R ZYI (R ZWI (R (R (R ZYS (R Zvw ZYz 7) 39) Zey 24) ZJE 71) 32) 80) ZTE 104) 80) (R (R (R ZKP (R ZCP (R (R (R ZFP (R Zvw (R (R ZeJ Zow 71) ZkJ 104) 7) 103) ZZx 24) ZBA 39) 23) 63) ZxI 87) ZzI 127) 95) Zhw 6) 22) ZWK 86) 118) ZxD 62) 58) ZJG 88) ZhN 128) ZgI 94) ZPw 136) ZZC 188) 46) ZVS 111) 107) ZfU 43) 47) ZRA 176) 140) ZaF 10) 74) ZJL 122) 90) Zudb 110) 120) 60) ZWdb 124) 12) ZUdb 76) 126) 48) ZHdb 112) (R (R (R ZDP (R (R ZKA (R ZXdb (R (R ZrJ (R (R ZGS (R ZJw (R ZDZ ZGF 94) 140) 78) ZCS 10) 74) ZlT 122) 58) 47) Zcab 176) 26) ZzH 84) ZvH 90) 92) 60) ZWdb 124) 12) ZUdb 76) ZhN 128) 126) 48) ZHdb 112) Zudb 110) 120
    have ZZdb:= R Zaa (R ZYdb (R (R ZcY (R (R (R (R (R (R ZJP (R ZES (R (R (R ZyP (R ZGP (R (R (R ZDP (R ZDS (R ZSI (R (R (R ZBdb ZyI 79) ZzI 127) ZOR 93) 94) 95) 90) ZLy 32) ZIy 26) 43) 12) ZIJ 107) ZMJ 76) 108) 60) (R ZYdb (R (R (R (R (R ZDP (R (R ZcY (R (R (R (R ZyP (R (R ZSI ZEy 32) ZAY 94) 12) ZJG 88) ZCH 92) ZpN 128) 120) ZXF 80) 26) ZpR 90) (R (R (R (R ZDP (R (R ZcY (R (R (R ZKK (R ZtJ (R ZYdb (R (R ZJV (R (R (R ZYdb (R (R ZcY (R (R (R (R (R ZQK (R ZeV ZJG 88) 111) ZmJ 104) ZLJ 108) Zudb 110) ZpN 128) 120) ZCH 92) 28) ZXF 80) (R (R ZkY (R (R ZyP (R (R (R ZcY (R (R (R (R ZwR (R (R (R ZlM (R ZXS ZnH 83) 123) ZRO 20) ZzE 68) 75) ZRK 116) ZJG 88) ZpN 128) 120) ZAH 92) ZMJ 108) 76) ZiP 60) 84) ZGO 12) 32) 43) ZWE 78) 28) 74) 48) ZmJ 104) ZpN 128) 120) ZXF 80) 26) ZpR 90) ZLJ 108) Zudb 110) 76) ZLJ 108) Zudb 110) 28) 124) ZXF 80) ZpN 128) Zudb 110) ZJG 88) 120) ZCH 92) 28) 62
    have Zaeb:= R ZRR ZrA 46
    have Zbeb:= R ZAP Zaeb 22
    have Zceb:= R ZcY (R (R (R ZHP (R ZYdb (R (R ZKA (R (R (R (R ZJP (R ZES (R (R (R ZGP (R ZrJ (R (R (R (R (R ZJP (R (R ZES (R (R ZrJ (R (R (R ZGP (R (R ZcY (R (R ZTI (R ZWC ZaS 59) 95) ZJG 88) 120) ZVF 80) 43) ZKJ 107) ZlT 58) 122) ZcF 74) 108) Zudb 110) 60) (R ZJP (R (R ZES (R (R ZrJ (R (R ZTW (R (R ZGP (R (R (R (R ZzP (R Zaa (R ZcY (R (R ZKP (R (R Zbeb (R (R ZYI ZeI 94) ZJH 92) 86) ZzI 95) 127) ZJG 88) 120) 62) 84) ZhW 63) ZKy 20) ZVF 80) 43) ZKJ 107) 90) ZlT 58) 122) ZcF 74) 108) Zudb 110) 60) 32) ZCH 92) (R (R ZKP ZhW 63) ZcN 127) 128) ZlT 58) 122) 43) ZcF 74) ZKJ 107) 108) 60) (R (R ZHP (R (R ZYdb (R ZcY (R (R ZKA (R (R (R Zaa (R (R (R (R (R (R ZuJ (R ZDP (R (R (R (R ZDP (R (R (R ZtJ (R (R ZYdb (R (R ZKP (R (R Zaa (R ZYdb (R (R ZcY (R (R (R ZDP (R (R (R (R ZuJ (R (R ZJV (R (R ZHP (R (R ZKA (R (R ZJdb ZrA 46) ZID 190) 176) ZRdb 47) 48) ZZdb 112) 43) ZIL 58) 122) ZNJ 108) Zudb 110) ZnU 30) 26) ZOT 90) ZlN 128) 120) ZCH 92) 28) 62) ZVF 80) 63) (R ZcY (R (R (R (R (R ZxU (R ZoS (R ZPU ZDy 20) 116) 32) ZOL 123) ZJG 88) ZCH 92) ZlN 128) 120) 127) 28) ZVF 80) 74) ZNJ 108) Zudb 110) 26) ZOT 90) (R (R (R (R (R ZiY Zhbb 54) ZJZ 127) ZHy 20) ZFy 32) ZeM 116) 60) ZIL 58) 26) 122) ZOT 90) ZNJ 108) ZlN 128) Ziab 56) ZCH 92) 62) ZVF 80) ZID 190) 176) ZRdb 47) 120) 28) Zudb 110) 48) ZZdb 112) 124) ZfD 188) ZID 190) 176) ZRdb 47) 28) 48) ZZdb 112) Zudb 110) 120
    have Zdeb:= R ZSD (R (R ZAL (R ZrT (R (R ZkG ZYF 82) ZRE 68) 86) 104) ZUU 119) 55
    have Zeeb:= R ZSD ZUU 55
    have Zfeb:= R ZKP (R (R ZGP (R ZcY (R (R (R (R ZFP (R (R (R ZdJ (R (R (R ZpH (R ZSD ZAI 31) 95) ZUU 55) ZyW 83) 119) ZhA 59) ZPT 87) 103) ZEz 39) ZYL 123) ZRK 84) 120) 43) ZJJ 107) 63
    have Zgeb:= R ZcY (R (R ZyP (R (R (R ZHP (R ZYdb (R Zaa (R (R (R (R (R (R ZcY (R (R (R ZyP (R (R (R ZHP (R ZYdb (R Zaa (R (R (R (R (R ZPdb (R (R (R (R (R ZcY (R (R ZyP (R (R (R (R (R ZSI (R ZTI (R ZKP (R ZAY (R (R (R (R (R (R (R ZrJ (R ZGP (R (R (R ZGS (R (R (R (R ZoM (R ZrT (R Zeeb ZQL 59) 119) 123) (R ZcY (R (R (R ZqH ZyW 83) ZYL 123) ZRK 84) 120) 116) ZQG 89) ZeI 86) 90) ZfU 47) ZGF 78) 43) 74) ZrY 75) ZJJ 107) ZwJ 122) ZyI 79) ZAI 31) ZxI 87) 108) 63) 95) 94) ZxU 127) Ziab 56) Zudb 110) ZJG 88) 12) ZlN 128) 120) (R (R (R (R (R (R ZNS (R (R (R ZrJ (R ZGP (R (R (R ZGS (R (R (R ZNw (R Zgcb (R ZKP (R (R ZoM (R ZzL (R ZAL (R (R (R (R ZSD (R ZWD (R (R (R ZWI (R ZNR (R (R (R (R (R ZAK (R ZAP (R ZtH (R ZSS (R (R (R ZyW (R (R ZJx ZBx 18) Zhw 6) 84) Zdy 24) ZgL 87) 20) 83) 22) 103) ZWG 82) ZQG 89) ZhI 30) ZeI 86) 111) 94) ZmD 125) ZAI 95) 61) 31) ZUU 55) ZBB 54) ZQL 59) 119) 118) 123) Zfeb 116) 63) 109) 11) ZXab 127) ZfU 47) 90) ZCS 10) ZrY 75) 43) 74) ZJJ 107) ZwJ 122) 108) ZQF 79) ZTF 78) ZTE 104) ZPE 68) ZJE 71) 80) ZVA 150) ZRA 140) ZZD 191) 176) (R ZcY (R (R (R ZyP (R (R (R ZHP (R ZYdb (R Zaa (R (R (R (R (R (R (R ZDP (R ZzP (R ZpR (R (R (R (R ZoM (R (R ZGP (R (R ZKP (R ZTR (R (R Zdeb ZZD 191) ZfU 47) 176) 63) ZQL 59) 43) ZsZ 127) 123) ZJJ 107) ZRK 116) ZHL 122) 108) 84) 90) ZJy 20) Zpz 31) ZEy 26) Ziab 56) ZJG 88) ZCH 92) 62) 28) 48) ZZdb 112) Zudb 110) 12) Zceb 76) ZlN 128) 120) 32) Ziab 56) ZJG 88) ZCH 92) 62) 28) 48) ZZdb 112) Zudb 110) 12) Zceb 76) ZlN 128) 120) (R (R (R (R (R ZDP (R ZzP (R ZPdb (R ZpR (R (R (R (R (R ZGP (R (R (R Zdbb ZrA 46) ZgV 104) (R (R ZAL ZcU 119) ZgV 104) 127) 43) ZJJ 107) ZZD 191) ZID 190) ZRK 116) 108) 176) 84) 90) ZLy 32) ZOy 20) ZIy 26) ZQC 58) 60) ZlN 128) Ziab 56) ZJG 88) ZCH 92) 62) 28) 48) ZZdb 112) Zudb 110) 12) Zceb 76) 120
    have Zheb:= R ZKP (R Zaa ZVU 62) 63
    have Zieb:= R (R ZVx Zmw 7) ZQB 55
    have Zjeb:= R ZqH (R ZFP (R Zieb ZuR 19) 39) 83
    have Zkeb:= R ZCP (R (R (R Zjeb ZqK 103) ZyJ 123) ZkF 75) 23
    have Zleb:= R (R ZzP (R (R ZDP (R (R ZAR (R ZcH ZgH 89) 83) ZXX 82) 90) ZIy 26) 84) ZOy 20
    have Zmeb:= R ZES ZPJ 108
    have Zneb:= R ZAR (R ZdH ZgH 89) 83
    have Zoeb:= R (R ZzP (R (R ZDP (R Zneb ZXX 82) 90) ZIy 26) 84) ZOy 20
    have Zpeb:= R (R ZyP (R ZYdb (R (R ZJP (R (R ZzP (R (R ZDP (R (R (R ZES (R ZcY (R (R Zaa (R (R (R ZPdb (R (R (R (R ZrJ (R (R (R ZKP (R ZzP (R ZES (R ZcY (R (R ZSI (R ZTI (R (R (R (R (R (R (R ZMR (R (R ZAP (R ZCP (R ZNR (R (R ZPJ (R (R (R Zjeb ZzJ 75) ZqK 103) ZyJ 123) 107) ZZx 24) 111) 23) 22) Zheb 125) 109) ZAI 31) ZxI 87) ZRG 89) ZfI 78) ZDT 86) ZOR 93) 95) 94) ZJG 88) 120) 108) 84) 63) (R (R (R Zgcb (R (R (R ZNR (R (R Zmeb Zudb 110) (R (R (R (R (R ZFP (R ZCP (R (R ZWI ZLbb 94) (R (R ZObb Zoeb 86) ZLI 94) 95) 23) 39) ZRX 87) ZzJ 75) ZqK 103) ZyJ 123) 107) 111) Zheb 125) ZCF 93) 109) ZTF 78) ZPE 68) 80) (R ZzP (R ZcY (R (R (R ZTI (R ZWI (R (R Zvbb (R (R (R ZAP (R ZnG (R ZgU ZeG 87) 83) 22) ZXG 82) ZeI 86) 39) ZPE 68) 94) 80) ZzI 95) ZJG 88) 120) 84) 127) 122) (R (R (R (R (R ZES (R ZPJ (R ZYdb (R (R (R (R (R (R ZES (R ZyP (R ZJP (R (R (R (R ZDP (R Zaa (R ZcY (R ZPdb (R (R (R ZIT (R (R ZKP (R (R (R Zgcb (R (R (R ZNR (R (R ZcY (R (R (R Zgcb (R ZzP (R ZSI (R ZTI (R (R (R (R (R ZAP (R ZCP (R (R ZPJ Zkeb 107) ZZx 24) 23) 22) ZAI 31) ZxI 87) ZQG 89) ZDT 86) 95) 94) 84) 109) ZZE 78) ZJG 88) 120) (R (R (R (R ZzP (R (R (R (R (R ZFP (R ZCP (R (R ZWI (R ZrH ZQG 89) 94) (R (R ZObb Zleb 86) ZLI 94) 95) 23) 39) ZRX 87) ZqK 103) ZyJ 123) ZkF 75) 84) ZQA 136) ZdF 122) ZPE 68) 80) 111) Zheb 125) ZCF 93) 109) ZZE 78) ZJG 88) 63) (R ZcY (R (R (R Zgcb (R (R ZTI (R Zvbb (R ZPJ (R (R (R (R ZDJ ZRL 123) ZrK 111) ZkF 75) ZEz 43) 107) 39) 80) ZzI 95) 109) ZZE 78) ZJG 88) 120) 127) 11) ZRA 140) ZWA 151) 176) 120) 62) 90) ZIy 26) ZLy 32) ZOy 20) 60) 12) 108) Zgeb 124) Zceb 76) ZZdb 112) Zudb 110) ZCH 92) 28) 107) 108) Zgeb 124) Zceb 76) Zudb 110) ZZdb 112) 74) ZWA 151) ZQA 136) 176) ZJG 88) ZCH 92) 62) ZZdb 112) 120) 108) Zudb 110) ZLy 32) 90) ZIy 26) 84) ZOy 20) 60) Zgeb 124) 28) 12) Zceb 76
    have Zqeb:= R ZSS (R (R (R (R ZCP ZsS 23) ZuL 118) ZKG 93) ZeG 87) 116
    have Zreb:= R ZCP ZCV 87
    have Zseb:= R ZcY (R (R (R Zaa (R ZYdb (R Zpeb (R ZPdb (R (R (R (R ZyP (R (R ZJP (R (R ZzP (R (R ZDP (R ZES (R (R (R (R ZIT (R (R ZYdb (R (R ZyP (R (R ZJP (R (R ZDP (R ZcY (R (R (R Zaa (R Zpeb (R (R ZPdb (R (R ZIT (R (R (R (R (R (R ZES (R (R (R (R (R (R Zmeb ZZdb 112) Zudb 110) Zgeb 124) Zceb 76) (R (R (R ZcY (R (R ZzP (R (R ZXI (R (R (R (R (R ZAP (R ZrH (R ZtH (R (R (R (R ZCP (R ZdS (R (R (R ZOF (R ZqR Zow 7) 71) ZUw 15) ZZx 24) 79) 23) ZNR 109) ZeG 87) ZyJ 111) 83) 123) 22) Zheb 125) ZQG 89) ZeI 86) ZYH 93) 94) ZJG 88) 84) ZcN 127) 120) (R (R (R (R ZMR (R (R ZCP (R ZNR (R (R ZFP (R ZObb (R (R ZCP (R (R ZzP (R (R ZDP (R (R ZcY (R (R (R (R Zleb (R (R ZcH (R (R (R ZmG ZgH 83) (R ZSI (R ZuG ZuL 118) 128) 116) ZME 70) 89) ZhS 22) 68) ZXX 82) ZJG 88) ZCH 92) 120) ZLy 32) 90) ZIy 26) 84) ZOy 20) 23) ZxI 87) 86) 39) ZqK 103) 111) 23) Zheb 125) 109) ZMI 94) ZxI 87) ZuI 93) 95) ZkF 75) 107) ZCH 92) 108) ZOy 20) ZLy 32) ZQA 136) ZdF 122) ZZE 78) 11) ZRA 140) 176) ZcN 127) 128) 62) ZZdb 112) Zudb 110) 120) 90) ZIy 26) 60) Zgeb 124) 12) Zceb 76) 28) (R (R (R (R (R (R (R ZPJ (R (R (R ZAP (R (R ZlG (R ZSS (R (R (R ZCP (R ZrH (R (R ZYS ZhS 39) ZyJ 111) 123) 23) ZSG 89) ZeG 87) 82) 83) (R ZcY (R (R (R (R ZUcb (R (R ZqR (R Zreb ZZx 23) 24) Zdx 7) 15) Zew 3) (R (R ZPJ (R (R ZjU ZAJ 111) ZEz 39) 107) ZrL 119) 43) ZrL 119) 120) 116) 22) (R (R ZzP (R (R ZDP (R (R (R ZcY (R (R (R ZOW (R ZcH Zqeb 89) 83) ZXX 82) ZJG 88) 120) ZCH 92) ZLy 32) 90) ZIy 26) 84) ZOy 20) 86) ZkF 75) 107) ZOI 95) ZQI 94) ZTE 104) ZPE 68) ZNE 70) ZJE 71) 80) 11) ZdF 122) ZJG 88) ZCH 92) 108) 90) ZIy 26) 84) ZOy 20) 60) Zgeb 124) 12) Zceb 76) ZRA 140) ZQA 136) 176) 128) 28) 62) ZZdb 112) Zudb 110) 120
    have Zteb:= R (R ZyD ZAB 54) ZrA 46
    have Zueb:= R Zaa (R (R (R ZAP Zteb 22) ZhI 30) ZeI 86) 62
    have Zveb:= R (R Zaa (R (R Zteb (R (R ZqR (R (R ZCD (R (R (R ZYab ZjS 141) Zjw 3) Zlw 15) 61) Zez 14) 7) ZAB 54) 30) ZrA 46) 62) ZZx 24
    have Zweb:= R ZYdb (R (R ZcY (R (R (R Zaa (R (R ZHP (R (R ZyP (R (R ZJP (R (R (R ZDP (R ZzP (R Zpeb (R (R ZKP (R ZPdb (R (R (R (R (R ZrJ (R (R (R (R ZcY (R (R ZYdb (R (R (R ZHP (R (R ZyP (R (R ZJP (R (R ZDP (R Zpeb (R Zaa (R (R ZKP (R ZPdb (R (R (R ZrJ (R (R (R (R (R (R ZXI (R (R (R ZCP (R (R ZAP Zveb 22) (R ZCP (R (R ZzP (R (R ZDP (R ZcY (R (R Zoeb (R ZdH (R (R (R ZsS (R ZmG ZuL 116) 118) ZgH 83) ZME 70) 89) 68) ZXX 82) 120) 90) ZIy 26) 84) ZOy 20) 23) 86) 23) ZxI 87) ZuI 93) 95) ZJG 88) ZLy 32) ZQA 136) Zueb 94) ZlT 58) 122) Zseb 74) ZID 190) 176) 63) ZcN 127) 62) 128) 90) ZIy 26) 60) Zgeb 124) 12) Zceb 76) 48) ZZdb 112) ZCH 92) 28) Zudb 110) 120) (R (R (R (R (R (R ZAP (R (R ZlG (R (R ZCP Zveb 23) ZeG 87) 83) (R ZcY (R (R Zreb (R (R ZJP (R Zaa (R ZWC (R (R (R Zteb (R (R ZqR (R (R ZCD (R ZiS Zlw 15) 61) Zez 14) 7) ZAB 54) 30) ZrA 46) ZEC 51) 59) 62) 60) ZZx 24) 23) ZrL 119) 120) 116) 22) (R (R ZzP (R (R ZDP (R (R (R ZcY (R (R (R ZOW (R ZdH Zqeb 89) 83) ZXX 82) ZJG 88) 120) ZCH 92) ZLy 32) 90) ZIy 26) 84) ZOy 20) 86) ZOI 95) ZPE 68) ZNE 70) ZJE 71) 80) Zueb 94) ZlT 58) 122) Zseb 74) ZQA 136) ZfD 188) ZID 190) 176) 63) ZcN 127) 128) 84) 90) ZOy 20) ZIy 26) 60) Zgeb 124) 12) Zceb 76) 48) ZZdb 112) 62) Zudb 110) ZJG 88) 120) ZCH 92) 28
    have Zxeb:= R ZyP (R (R ZGS ZlI 78) ZgI 90) 12
    have Zyeb:= R ZJP (R (R ZHP (R ZcY (R (R (R ZuJ (R (R ZGP (R (R (R ZoM (R (R (R ZKP (R ZtR Zeeb 119) 63) ZQL 59) ZsZ 127) 123) Ziab 56) ZfU 47) 43) ZJJ 107) 108) ZFL 122) Zudb 110) 120) 48) ZDdb 112) 124
    have Zzeb:= R ZCP (R ZJP (R (R ZHP (R (R (R ZuJ (R ZcY (R (R ZGP (R (R ZKA (R (R (R (R ZzP (R (R Zyeb (R (R ZCP (R ZKP (R ZzP (R (R (R ZkG (R ZFP (R ZYR (R (R (R ZDL ZmL 119) ZWK 118) ZQB 55) 86) 39) 82) ZkJ 103) ZRE 68) 84) 63) 23) (R ZzP (R (R (R ZSS (R ZFP (R ZObb ZYF 86) 39) 82) ZkJ 103) ZRE 68) 84) 90) 104) ZRK 116) 84) Ziab 56) ZZD 191) ZQA 136) 176) ZfU 47) 43) ZJJ 107) 120) 108) ZFL 122) Zudb 110) 48) ZDdb 112) 124) 23
    have ZAeb:= R ZcY (R Zweb (R (R ZYdb (R (R (R (R ZJP (R (R (R (R ZuJ (R ZrJ (R ZHP (R ZyP (R (R (R ZGP (R (R ZKA (R (R (R ZNw (R (R (R (R Zweb (R (R ZJP (R (R (R ZrJ (R (R (R ZHP (R ZuJ (R ZcY (R (R ZGP (R (R ZKA (R (R ZyP (R (R ZYdb (R (R (R ZYI (R ZWI (R (R (R Zyeb (R ZPU ZJy 20) 116) Zpz 31) ZTE 104) 32) 80) ZJG 88) ZCH 92) 28) ZhN 128) 12) ZZD 191) 176) ZfU 47) 43) ZJJ 107) 120) 108) 48) ZDdb 112) Zxeb 94) 74) ZFL 122) ZQdb 76) 124) Zudb 110) 126) (R (R (R (R Zzeb (R (R ZzR (R (R (R Zyeb Zfeb 116) ZJE 71) ZgV 104) 80) ZJy 32) 20) ZAI 31) ZxI 87) ZzI 127) 95) Zxeb 94) ZFw 75) 11) ZRA 140) ZZD 191) 176) ZfU 47) 43) ZCS 10) ZJJ 107) 12) 48) 74) 108) ZQdb 76) ZDdb 112) ZFL 122) 124) Zudb 110) ZJG 88) ZCH 92) 28) ZhN 128) 126) 120
    have ZBeb:= R (R ZTI (R ZYI (R (R ZDP ZgI 90) ZFy 26) 94) 32) (R (R ZyP (R (R (R ZDP (R ZWI ZgI 94) 90) ZLy 32) ZIy 26) 12) ZVF 76) 80
    have ZCeb:= R ZyP (R (R ZcY (R (R (R (R ZBeb (R (R (R ZDP (R (R (R ZzP (R (R ZnG (R (R ZkR (R ZxF ZcF 74) 108) ZkH 75) 83) ZzE 68) 84) ZHy 20) ZYR 82) 26) ZjI 86) ZgI 90) 95) ZhN 128) ZCH 92) ZJG 88) 120) ZVF 80) 76
    have ZDeb:= R ZcY (R (R (R ZYdb (R (R Zweb (R (R ZAeb (R (R ZBeb (R (R (R (R (R ZCP (R (R ZcY (R (R (R (R ZyP (R (R (R ZSI (R (R ZDP ZVdb 90) ZFy 26) 32) ZCeb 94) ZVF 80) 76) ZJG 88) ZCH 92) ZhN 128) 120) (R (R (R (R ZDP (R ZzP (R (R ZpR (R (R (R ZrJ (R ZSI (R (R (R (R (R (R ZXR (R (R ZAP (R (R (R ZPJ (R ZcY (R (R ZHP (R ZCP (R ZKP (R (R ZKA (R (R (R (R ZNw (R (R (R ZNR (R ZTD ZtM 61) 125) ZUab 55) Zkeb 111) 11) ZWA 151) ZRA 140) ZZD 191) 176) (R (R ZYS ZBA 39) ZsK 111) 47) 63) 23) 48) Zudb 110) 120) 107) (R (R ZnG ZSG 82) ZgH 83) 89) ZZx 24) 22) Zleb 86) 109) ZTE 104) ZPE 68) ZJE 71) ZCS 10) ZXE 76) 80) 74) ZgI 94) ZJL 122) 108) ZMX 112) 84) 90) ZLy 32) ZOy 20) ZIy 26) 12) 23) ZAI 31) ZxI 87) ZzI 127) ZuI 93) 95) (R ZAeb (R ZcY (R Zweb (R (R ZYdb (R (R (R (R (R (R (R (R ZuJ (R ZrJ (R ZHP (R ZyP (R (R (R (R (R ZGP (R ZzR (R ZWI (R (R (R (R (R ZKA (R ZtR (R ZKP (R (R ZdR ZUU 55) ZZD 191) 63) 119) 176) ZAI 31) ZzI 127) ZTE 104) ZfU 47) 95) 80) 43) ZLy 32) Zxeb 94) ZjM 116) ZJJ 107) 12) 48) 74) 108) ZQdb 76) ZDdb 112) ZFL 122) Ziab 56) Zudb 110) ZJG 88) ZCH 92) 28) ZhN 128) 126) 120) 60) 124) 60) ZhN 128) 126) ZCH 92) 28) Zudb 110) ZJG 88) 120
    have ZEeb:= R ZcY (R (R (R ZyP (R ZjV ZNJ 108) 76) Zqx 48) Zox 12) 120
    have ZFeb:= R ZcY (R ZHP (R (R ZKK ZLJ 108) ZmJ 104) 112) 120
    have ZGeb:= R ZDeb (R (R ZcY (R (R ZJP (R (R ZFeb (R (R ZcY (R (R ZDeb (R (R ZJP (R (R (R (R (R ZTI (R (R (R (R ZKP (R Zaa (R ZyP (R (R (R ZJV (R ZuJ (R ZtJ (R ZjV (R ZDP (R (R (R (R (R (R ZMR (R ZNR (R (R (R ZTU (R (R ZAD ZaT 61) ZID 190) 176) ZdV 112) ZrA 46) 111) 109) ZnU 30) Znx 14) Zkx 15) ZWE 78) ZIL 58) 26) 48) 74) 122) 43) ZOT 90) ZNJ 108) 76) 62) 63) Zheb 125) ZOR 93) ZxU 127) 95) ZEeb 32) Zudb 110) ZBH 92) ZlN 128) 124) Zww 80) 16) ZJG 88) 120) Zpx 12) 48) ZlN 128) 124) Zudb 110) 120) Zww 80) 16
    have ZHeb:= R (R (R (R ZyP (R ZHP (R ZES ZMJ 108) 112) 76) ZEeb 124) Zqx 48) Zox 12
    have ZIeb:= R ZDeb (R ZcY (R (R ZGeb (R (R ZDeb (R (R ZcY (R (R (R (R (R (R ZDeb (R (R (R ZcY (R (R ZTI (R (R ZSI (R (R (R ZyP (R (R ZHP (R (R (R (R Zydb (R ZGP (R ZMK (R ZdS ZdV 109) 111) 43) 90) ZmJ 104) (R ZHP (R (R ZtJ (R ZBS (R (R ZjR ZfK 109) ZGF 78) 111) 74) ZIJ 108) 112) 107) ZFeb 124) 112) Zpx 48) 12) (R ZcY (R (R ZDeb (R (R (R (R ZTI (R ZSI (R ZGeb (R (R ZES (R (R (R (R ZHP (R ZGP (R ZrJ (R (R ZTW (R (R (R (R ZAP (R ZWC (R Zaa (R Zteb ZKD 190) 62) 188) 22) ZhI 30) ZeI 86) ZlT 58) 90) ZaS 59) 122) 43) 48) ZcF 74) ZKJ 107) ZMJ 112) 108) (R ZcY (R (R ZDeb (R (R (R (R ZTI (R (R ZKP (R (R (R (R ZGeb (R Zaa (R ZFeb (R (R ZJV (R ZuJ (R ZtJ (R (R (R (R ZMR (R ZNR (R (R (R ZTU (R (R (R ZiY (R ZdR ZZab 55) 54) ZZD 191) ZID 190) 176) ZrA 46) ZdV 112) 111) 109) ZWE 78) ZeM 116) ZIL 58) 74) 122) 43) ZNJ 108) 48) 62) 60) ZAI 31) Zheb 125) ZOR 93) 63) ZzI 127) 95) ZHeb 32) Zudb 110) Zww 80) 16) ZJG 88) 120) 124) 60) 94) 95) ZHeb 32) Zudb 110) Zww 80) 16) ZJG 88) 120) 76) ZyI 79) 94) ZOR 93) 95) ZJG 88) 120) Zww 80) ZHeb 32) 16) Zudb 110) (R (R (R (R (R ZyP (R ZUI Zydb 94) 12) ZuH 95) ZvH 90) ZAH 76) ZBH 124) 92) ZHeb 32) Zudb 110) ZJG 88) 120) Zww 80) 16) (R (R (R (R ZES (R ZHP (R ZKP (R (R ZyP (R (R (R (R ZGP (R ZrJ (R (R (R ZWC (R ZHP (R Zaa (R (R ZOA ZrA 46) ZfD 176) 62) 48) 188) ZlT 58) ZFC 59) 122) 43) ZRdb 47) ZcF 74) ZKJ 107) 76) Zpx 12) 63) 48) 108) ZcN 127) ZpN 112) ZlN 124) 128) 60) Zudb 110) 120) 16
    have ZJeb:= R ZcY (R (R (R (R (R (R (R (R ZSI (R ZrJ Zxeb 74) 94) ZEeb 32) ZQdb 76) ZFL 122) ZBH 92) ZJG 88) Zww 80) ZhN 128) 120
    have ZKeb:= R ZcY (R ZHP (R ZbV ZMJ 108) 112) 120
    have ZLeb:= R (R ZDeb (R ZIeb (R (R ZJP (R (R ZcY (R (R ZKeb (R (R ZzR (R (R (R ZcY (R (R ZDeb (R (R ZIeb (R (R (R ZKeb (R (R ZTI (R ZzR (R (R ZMR (R (R (R (R ZKP (R (R (R (R ZJP (R (R (R ZcY (R (R ZDeb (R (R ZIeb (R (R (R ZKeb (R (R ZTI (R ZzR (R (R ZMR (R (R (R ZCP (R (R ZDP (R (R (R ZKP (R (R (R (R (R (R (R ZJP (R ZuJ (R ZtJ (R (R (R ZTdb (R (R (R (R (R (R (R ZUD (R ZAy (R (R (R (R ZSw (R ZqD ZrD 189) 141) (R (R (R (R ZWx ZsB 21) ZrB 55) Zrw 7) Zuw 24) 53) ZSy 29) ZnC 57) 25) 61) ZdD 154) ZcD 151) ZbE 191) ZYE 10) ZBM 125) ZHM 62) 188) ZTY 59) ZfT 58) 74) 122) 60) ZJeb 124) Zudb 110) Zkx 15) Znx 14) ZRdb 47) ZmI 30) 63) ZJZ 127) ZAI 31) 26) ZgI 90) 23) ZxI 87) ZWw 45) 109) ZlI 78) 94) 95) Zqx 32) 48) ZAH 92) ZhN 128) 126) Zww 80) 16) ZJG 88) 120) (R (R (R ZGP (R ZrJ (R (R (R (R (R ZUC (R ZNR (R (R ZAK (R ZSD (R (R ZBL ZUU 119) ZkJ 104) 55) 103) ZbE 191) 111) 188) ZBM 125) ZFM 118) ZKL 58) ZFC 59) 122) 43) ZcF 74) ZKJ 107) 108) Ziab 56) 60) ZJeb 124) Zudb 110) ZRdb 47) 63) ZJZ 127) ZAI 31) ZyI 79) 109) ZlI 78) 94) 95) Zqx 32) 48) ZAH 92) ZhN 128) 126) Zww 80) 16) ZJG 88) 120) (R ZcY (R (R ZDeb (R (R ZIeb (R (R (R ZKeb (R (R ZTI (R ZzR (R (R ZMR (R (R (R (R ZQK (R ZOU ZfK 107) 111) ZMJ 108) ZmJ 104) Zudb 110) 109) ZlI 78) 94) 95) Zqx 32) 48) ZAH 92) ZhN 128) 126) Zww 80) 16) ZJG 88) 120) 112) (R ZCeb Zpx 12) 28) 94) Zqx 32) 48) ZAH 92) 120) Zww 80) 60) ZJeb 124) 126) 16) Zudb 110
    have ZMeb:= R (R (R ZUI (R (R (R ZrJ (R ZzL ZFM 118) 122) ZSK 116) Zxeb 74) 94) ZuH 95) ZzH 84
    have ZNeb:= R (R (R ZcY (R (R ZDeb (R (R ZIeb (R (R (R (R ZyP (R (R (R ZHP (R (R (R (R ZcY (R ZDeb (R ZIeb (R (R (R ZyP (R (R (R ZHP (R ZES (R ZIR (R ZtJ (R (R (R ZGS ZWF 76) ZEF 78) ZpR 90) 74) 80) 126) 112) (R ZHP (R (R ZGP (R (R (R (R ZMK (R (R (R ZzR (R ZTI (R (R (R ZVR (R ZFP ZgK 103) 109) ZEz 39) ZNF 79) 95) 94) ZJG 88) Zox 32) 111) ZmJ 104) ZhN 128) Zww 80) 43) ZIJ 107) 112) 108) Zpx 48) 12) ZLeb 76) ZJeb 124) 126) 16) 120) Zudb 110) ZMeb 92) ZmJ 104) 112) Zpx 48) Zox 32) 12) ZLeb 76) ZJeb 124) ZhN 128) 126) Zww 80) 16) ZJG 88) 120) Ziab 56) Zudb 110
    have ZOeb:= R ZEP (R ZDP (R (R (R Zsz (R ZUS ZYA 176) 160) ZDy 28) ZWy 30) 26) 32
    have ZPeb:= R (R (R ZEP (R (R ZJP (R Zaa (R (R ZcY (R (R (R (R ZJV (R (R ZuJ (R ZjV (R ZDP (R (R (R (R (R ZzP (R (R ZlM (R (R ZKP (R ZLV (R (R ZOS ZrA 46) Zhbb 54) 160) 63) ZOL 127) 123) ZRK 116) 84) ZOeb 20) ZWy 30) ZIL 58) ZfU 47) 26) 48) 122) ZAab 24) 43) ZOT 90) ZNJ 108) ZGH 92) 120) Ziab 56) 62) 124) ZHeb 16) 32) ZNeb 96) Zudb 110
    have ZQeb:= R ZcY (R ZyP (R (R ZEP (R (R (R ZtJ (R ZNS (R ZDP (R (R (R (R ZFeb (R ZWS (R (R ZGP (R (R ZaV ZVS 111) ZPL 123) 107) ZfU 43) 47) 48) ZEy 28) ZEF 80) ZCS 10) 26) 78) 74) ZpR 90) Zudb 110) 32) ZNeb 96) 12) 120
    have ZReb:= R ZJP (R Zaa (R (R ZEP (R (R (R (R ZyP (R ZQeb (R (R ZzZ (R (R ZcY (R ZJP (R (R ZyP (R (R ZEP (R (R (R Zaa (R ZQeb (R (R ZHP (R ZzZ (R (R ZzP (R (R (R (R ZGP (R (R ZrJ (R (R (R ZKA (R (R ZNw (R (R (R ZDP (R (R (R ZoM (R (R (R ZKP (R Zdeb Zfbb 31) 63) ZQL 59) ZsZ 127) 123) Ziab 56) ZZD 191) 90) ZEy 26) ZFw 75) 11) ZRA 140) 176) ZfU 47) ZCS 10) 74) ZwJ 122) 43) ZJJ 107) ZIG 88) ZRK 116) 84) ZJy 20) 28) 48) ZLJ 112) 108) 62) ZHeb 16) Zudb 110) 32) ZNeb 96) 12) ZPeb 76) 124) 120) ZMy 92) 28) ZLJ 112) 108) 12) ZPeb 76) ZHeb 16) Zudb 110) 32) ZNeb 96) 62) 124
    have ZSeb:= R ZcY (R (R ZHP (R (R ZEP (R (R (R (R (R (R ZDP (R (R ZcY (R (R (R (R ZKP (R ZLV (R Zaa ZWy 62) 30) 63) ZeN 126) ZlN 96) ZYM 127) 120) ZAab 24) 26) ZOT 90) (R ZPdb ZYA 176) 160) ZVK 116) Zqbb 92) Zqx 16) 32) ZNeb 96) 48) ZkN 112) 120
    have ZTeb:= R ZyP (R (R ZHP (R (R ZEP (R (R (R ZtJ (R ZDP (R (R (R ZJw (R ZPdb ZRA 176) 140) ZEy 28) ZCS 10) 26) 74) ZpR 90) Zqx 16) 32) ZNeb 96) 48) Zudb 110) 12
    have ZUeb:= R Zaa (R (R ZEP (R (R ZcY (R ZJP (R ZReb (R (R (R (R (R ZHP (R ZKP (R (R (R ZyP (R ZTeb (R (R (R (R ZzZ (R ZPdb (R ZGP (R ZrJ (R (R (R (R (R (R ZDP (R ZzP (R ZNw (R (R (R (R (R ZJP (R Zaa (R ZcY (R ZReb (R (R (R ZKP (R (R ZTeb (R (R ZrJ (R (R (R ZEP (R (R ZGP (R ZyP (R ZHP (R (R (R ZPdb (R (R ZNw (R (R ZzZ (R (R (R (R ZDP (R ZzP (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZrH (R ZpH (R (R (R (R (R (R (R (R (R (R ZSS (R (R (R ZCP (R (R Zjbb (R (R (R (R ZAP (R ZsS (R (R (R (R (R (R (R ZuN (R ZbO Zieb 39) 231) ZaO 230) ZlO 247) ZiO 246) ZYK 102) ZqL 119) ZBB 54) 118) 86) ZLN 214) ZZy 22) Zby 24) 30) ZME 70) 23) ZNN 215) ZGN 211) 68) ZFN 210) ZVN 222) ZON 217) ZeG 87) ZuR 19) ZSG 82) ZQG 94) ZLG 25) ZKG 93) 83) 89) ZAO 256) ZmO 248) Ziab 56) ZfO 238) ZZN 224) ZxO 254) ZsO 252) ZTN 220) ZhO 240) ZzO 255) ZFU 253) ZDN 204) ZdO 235) ZpO 250) ZrO 251) ZXL 123) ZYA 160) ZWA 151) ZQN 218) ZIN 212) ZgO 239) ZfU 47) ZyN 202) ZBN 203) ZWN 223) Zfbb 31) ZIG 88) 84) 90) ZEy 26) Zqbb 92) ZJy 20) 28) ZFw 75) 11) ZRA 140) 176) ZCS 10) Zqx 16) 48) 12) 43) ZJJ 107) 32) ZNeb 96) ZVK 116) 74) ZwJ 122) 108) ZSeb 76) 63) ZYM 127) ZkN 112) 128) 120) 62) 124) Zudb 110) (R (R (R ZqH (R ZmG ZSG 82) 89) (R (R (R ZcR (R ZCP (R (R Zjbb (R ZAP ZZy 22) 30) ZYF 86) 23) 82) ZeG 87) ZgH 89) 83) (R ZEP (R (R (R (R ZqH ZCT 83) Zjbb 23) ZQG 89) Zbz 30) 32) 94) 95) ZFw 75) ZIG 88) 11) 84) 90) ZCS 10) ZRA 140) ZYA 160) ZJy 20) ZEy 26) 74) 43) 176) 28) ZXL 123) ZwJ 122) ZJJ 107) 108) 12) ZSeb 76) Zqx 16) 63) 48) ZYM 127) ZkN 112) Zqbb 92) ZVK 116) 128) 124) 120) Zudb 110) 32) ZNeb 96) 62
    have ZVeb:= R (R (R ZEP (R (R ZUeb (R Zaa (R ZcY (R (R (R (R ZJV (R (R ZuJ (R ZtJ (R ZjV (R ZDP (R (R (R (R (R (R (R (R Zsz (R ZzP (R (R (R (R ZkG (R Zyy ZZR 18) 82) ZzE 68) ZIG 88) ZDz 154) 84) 160) ZOeb 20) ZWy 30) ZFy 28) ZYE 10) ZeM 116) ZIL 58) ZfU 47) 26) 48) 74) 122) ZAab 24) 43) ZOT 90) ZNJ 108) ZGH 92) 120) 62) 60) ZHeb 16) 32) ZNeb 96) Zudb 110
    have ZWeb:= R (R ZES (R ZwZ ZMJ 112) 108) Zudb 110
    have ZXeb:= R Zaa (R Zbeb ZYF 86) 62
    have ZYeb:= R (R (R ZEP (R (R ZUeb (R Zaa (R ZcY (R (R ZES (R (R (R (R ZHP (R ZGP (R ZrJ (R ZTW (R (R ZTR (R (R (R (R (R ZWeb (R (R (R ZzP (R (R (R (R ZSS (R ZWC (R (R ZKP (R (R (R ZUeb (R (R (R ZES (R (R ZGP (R (R ZEP (R (R Zaa (R (R ZHP (R ZcY (R ZTR (R (R (R ZrJ (R (R ZWC (R (R ZWeb (R (R ZzP (R (R (R (R ZTW (R (R (R (R ZsH (R ZnG ZTG 82) 89) (R (R ZdH (R (R ZxF Zwbb 80) ZiH 75) 89) ZiG 82) 83) (R ZUeb (R (R (R ZES (R (R ZGP (R (R ZEP (R (R Zaa (R (R ZHP (R ZcY (R ZTR (R (R (R ZrJ (R (R ZWC (R (R (R (R ZWeb (R (R ZzP (R (R (R (R (R ZTW (R (R (R (R (R ZnG (R ZrH (R (R (R ZCP (R (R Zuz (R (R Zbeb (R Zaa (R (R (R (R ZDF (R ZAD (R ZyD (R (R (R (R ZpD (R ZdB ZtD 177) 189) ZuB 53) ZvM 125) ZWw 45) 54) 61) 109) ZrA 46) ZbI 93) ZnI 78) 62) 86) Zhz 29) 31) Zby 24) 23) ZeF 79) ZeG 87) 75) 83) ZRG 89) ZXG 82) Zbz 30) ZxH 92) 90) ZYA 160) ZID 190) ZIG 88) ZzE 68) 84) ZKy 20) 28) ZHC 51) ZIC 123) ZDC 57) 59) ZlT 58) 122) ZcF 74) ZfD 188) 176) 120) 48) ZMJ 112) 62) ZHeb 16) 32) ZNeb 96) 43) ZKJ 107) 108) ZVeb 124) Zudb 110) 60) 94) ZxH 92) 90) ZFy 26) ZIG 88) ZzE 68) 84) ZKy 20) 28) ZIC 123) 59) ZlT 58) 122) ZcF 74) ZfD 188) 176) 120) 48) ZMJ 112) 62) ZHeb 16) 32) ZNeb 96) 43) ZKJ 107) 108) ZVeb 124) Zudb 110) 60) ZLy 12) (R ZzP (R ZEP (R (R (R ZCP (R (R Zuz (R (R (R ZAP (R Zneb ZYF 82) 86) Zbz 94) ZZy 22) 30) Zby 24) 23) ZGI 87) ZJI 31) 32) 84) 95) 127) ZFC 63) 59) 116) ZXeb 82) ZzE 68) ZIG 88) 84) ZFy 26) ZKy 20) 28) ZfD 188) ZID 190) ZYA 160) ZxH 92) 176) ZlT 58) 90) 122) 43) 48) ZcF 74) ZKJ 107) ZMJ 112) 108) ZVeb 124) 120) 62) 60) ZHeb 16) 32) ZNeb 96) Zudb 110
    have ZZeb:= R (R ZQeb (R ZzZ ZLJ 112) 108) Zudb 110
    have Zafb:= R ZFP (R ZnT ZlK 111) 103
    have Zbfb:= R Zafb ZEz 39
    have Zcfb:= R (R ZGP Zbfb 43) ZIJ 107
    have Zdfb:= R ZXT ZTcb 23
    have Zefb:= R (R Zdfb ZqT 160) ZFC 59
    have Zffb:= R ZKP Zefb 63
    have Zgfb:= R Zaa (R (R (R ZEP (R (R (R ZUeb (R ZyP (R (R (R (R ZGP (R ZES (R (R ZKw (R (R (R ZHP (R (R (R ZKA ZAZ 47) Zcab 176) Zudb 110) 48) ZIJ 112) ZkF 75) 11) (R ZUeb (R (R Zaa (R (R ZEP (R (R (R ZyP (R (R (R ZES (R ZcY (R (R (R (R ZHP (R (R ZGP (R ZcY (R Zxcb (R ZHP Zbfb 112) 127) 120) 43) ZIJ 107) 112) (R (R ZTR (R ZPA (R (R ZGP ZfU 43) ZIJ 107) 47) 112) ZrA 46) 48) ZZC 188) ZRA 176) 120) 108) ZZeb 124) ZLy 28) 12) ZYeb 76) ZHeb 16) 32) ZNeb 96) 62) Zudb 110) 60) 140) 108) 107) (R ZUeb (R (R ZEP (R (R ZyP (R (R (R (R Zaa (R (R (R (R Zaa (R (R ZEP (R (R (R ZUeb (R ZyP (R (R (R ZES (R ZHP (R (R ZGP (R ZcY (R Zffb (R ZUeb (R (R ZEP (R (R ZyP (R (R (R (R Zaa (R (R ZES (R ZcY (R ZHP Zcfb 112) 120) 108) ZZeb 124) 62) ZHeb 16) Zudb 110) ZLy 28) 12) ZYeb 76) 32) ZNeb 96) 60) 127) 120) 43) ZIJ 107) 112) 108) ZZeb 124) ZLy 28) 12) 60) ZYeb 76) ZHeb 16) 32) ZNeb 96) 62) Zudb 110) ZAdb 48) ZZeb 124) 62) ZHeb 16) Zudb 110) ZLy 28) 12) ZYeb 76) 32) ZNeb 96) 60) 43) ZZeb 124) ZLy 28) 12) 60) ZYeb 76) ZHeb 16) 32) ZNeb 96) Zudb 110) 62
    have Zhfb:= R ZFZ ZCZ 26
    have Zifb:= R Zgfb (R ZUeb (R Zaa (R (R ZEP (R (R ZcY (R (R ZES (R (R (R (R ZHP (R ZrN (R ZGP (R ZrJ (R (R (R ZTR (R ZTW (R (R ZWeb (R (R (R (R (R ZzP (R (R (R (R ZSS (R (R (R (R (R ZAP (R ZFP (R ZKT (R ZdJ (R (R (R (R ZuG (R (R ZDF ZnI 78) ZpS 93) 94) ZHE 70) ZtK 109) ZxK 79) 71) 111) 103) 86) ZEz 39) Zaeb 22) ZuL 118) ZwL 104) 116) ZXeb 82) ZzE 68) ZIG 88) 84) ZKy 20) ZxH 92) ZkC 184) ZID 190) 28) ZlT 58) 90) 176) ZoL 119) Zqx 16) 122) 43) 127) 48) ZcF 74) ZKJ 107) ZMJ 112) 108) ZSeb 124) 120) Zudb 110) 32) ZNeb 96) 62) 60) 128
    have Zjfb:= R (R ZuJ ZhM 108) ZcM 122
    have Zkfb:= R Zgfb (R (R ZUeb (R (R (R (R ZHP (R ZEP (R (R ZyP (R (R ZNdb Zox 16) ZLy 28) 12) Zifb 76) 32) 48) (R ZUeb (R (R Zgfb (R (R ZES (R (R ZEP (R (R ZyP (R (R (R ZcY (R (R (R ZKP (R ZGP Zefb 43) 63) ZIJ 107) ZbN 127) 120) Zox 16) ZLy 28) 12) Zifb 76) 32) ZNeb 96) 108) Zjfb 124) 128) Zudb 110) 60) 112) ZNeb 96) Zjfb 124) 60) Zudb 110) 128
    have Zlfb:= R Zkfb (R (R ZEP (R (R ZcY (R (R (R (R (R ZuJ (R ZrJ (R ZHP (R (R ZyP (R ZWdb (R (R (R (R (R (R (R ZGP (R ZDP (R ZzP (R (R (R (R ZKA (R (R (R (R ZKP (R ZNw (R (R (R Zzeb (R Zyeb (R (R ZxR ZRE 68) ZeG 83) 104) 87) Zfbb 31) ZFw 75) 11) 63) ZRA 140) ZZD 191) ZsZ 127) 176) ZRK 116) ZIG 88) ZfU 47) 84) 90) 43) ZJy 20) ZEy 26) ZLy 60) ZMy 92) ZCS 10) ZJJ 107) 28) 12) ZEeb 16) 48) 74) 108) ZQdb 76) ZeN 128) ZDdb 112) ZFL 122) 120) Zudb 110) 32) ZNeb 96) 126
    have Zmfb:= R ZcY Zbfb 120
    have Znfb:= R Zkfb (R ZKeb (R (R (R ZJP (R ZcY (R (R (R ZEP (R (R (R (R (R (R (R (R ZtJ (R (R ZQK (R ZDP (R (R (R (R ZGP (R (R (R (R ZKP (R ZDF (R (R ZUC (R (R (R (R (R ZPA (R ZAP (R (R (R (R (R ZBL (R ZLM (R (R ZWD ZuM 61) ZUU 55) 125) 119) ZrA 62) ZdI 94) ZWK 118) ZGG 88) 86) 46) Zxab 22) ZfD 176) ZbE 191) ZeD 160) 188) ZTY 59) 93) 63) ZkK 79) ZfK 109) ZsV 127) 107) (R (R ZEP (R (R ZJP (R (R (R (R ZDP (R (R ZcY (R Zkfb (R (R ZKeb (R (R (R ZKP (R (R ZUC (R Zdfb ZeD 160) 188) ZTY 59) 63) Zmfb 127) Zqx 16) 48) ZfT 58) 126) 120) ZFy 28) 26) ZpR 90) ZMJ 108) Zudb 110) 60) Zlfb 124) 32) ZNeb 96) 43) ZFy 28) ZWE 78) 26) 111) ZfT 58) 74) ZpR 90) ZWF 80) ZMJ 108) ZgN 128) ZmJ 104) Ziab 56) Zqx 16) 32) ZNeb 96) Zudb 110) 120) 60) Zlfb 124) ZRdb 47) 48) 126
    have Zofb:= R (R ZJP (R (R ZEP (R (R ZDP (R (R Zkfb (R ZKeb (R (R (R ZEP (R (R (R (R Zkfb (R ZKeb (R (R (R ZJP (R (R (R ZEP (R (R (R ZKA (R ZSdb ZfD 188) 176) Znfb 112) Zqx 16) 32) ZNeb 96) Zudb 110) 60) Zlfb 124) ZRdb 47) 48) 126) ZwZ 108) Znfb 112) Zqx 16) 32) ZNeb 96) Zudb 110) 48) 126) ZFy 28) 26) (R Zkfb (R ZVdb Zudb 110) 126) 90) 32) ZNeb 96) 60) Zlfb 124
    have Zpfb:= R (R ZGP (R (R (R ZJP (R (R ZEP (R (R ZyP (R (R ZFdb Zox 16) ZLy 28) 12) Zofb 76) 32) ZNeb 96) 60) Zlfb 124) ZIJ 108) 107) (R (R ZJP (R (R ZEP (R (R ZyP (R (R (R ZcY (R (R (R ZHP (R (R ZKA Zcab 176) ZfU 47) 48) (R ZcY (R (R ZJP (R (R ZEP (R (R ZyP (R (R (R (R Zffb Zmfb 127) Zudb 110) Zox 16) ZLy 28) 12) Zofb 76) 32) ZNeb 96) 60) Zlfb 124) 120) 112) Zudb 110) 120) Zox 16) ZLy 28) 12) Zofb 76) 32) ZNeb 96) 60) Zlfb 124) 43
    have Zqfb:= R (R ZKP (R (R ZyP (R (R ZJP (R (R ZHP (R ZcY (R (R (R ZEP (R (R (R (R Zhfb (R ZaR (R (R ZST ZBA 39) Zby 23) 47) 24) Zcab 176) Zox 16) ZLy 28) 32) ZNeb 96) Zudb 110) 120) 48) Zpfb 112) 60) Zlfb 124) 12) Zofb 76) 63) (R ZcY (R Zkfb (R (R (R ZyP (R (R ZJP (R (R ZHP (R ZcY (R (R Zkfb (R (R ZEP (R (R (R (R Zhfb (R ZaR (R (R (R ZXdb (R ZAP (R (R ZxX ZWK 118) ZlT 122) 86) 58) Zey 22) ZTR 62) 47) 24) Zcab 176) Zox 16) ZLy 28) 32) ZNeb 96) 126) Zudb 110) 120) 48) Zpfb 112) 60) Zlfb 124) 12) Zofb 76) ZVM 128) 126) 120) 127
    have Zrfb:= R ZEP ZJZ 96
    have Zsfb:= R (R Zaa (R Zqfb (R ZcY (R (R (R (R ZFeb (R ZEP (R (R ZSI (R (R (R (R (R ZKP (R ZwS ZeE 48) 63) ZtT 111) ZyS 127) ZUJ 109) ZIF 78) 94) ZJG 88) 96) 110) ZeE 48) ZfE 32) ZqN 128) 120) 64) 62) ZDdb 126
    have Ztfb:= R Zqfb (R ZcY (R (R (R (R (R (R ZJP (R (R (R ZKP (R ZJP (R (R ZJV Zmfb 43) ZMJ 108) 124) 127) Zsfb 63) ZGH 92) 124) ZMJ 108) ZWF 80) (R (R ZEP (R (R (R (R (R ZKP (R ZjV ZhE 48) 63) Zkab 110) ZJZ 127) ZAH 92) ZJG 88) 96) (R (R ZiV ZvE 48) ZoE 62) 32) 60) ZMJ 108) ZqN 128) 120) 64
    have Zufb:= R Zqfb (R ZcY (R (R ZHP (R (R (R ZHP (R Zqfb (R ZcY (R ZJP (R (R (R (R ZKP (R (R (R ZEP (R Zaa (R (R (R ZQdb (R ZzR (R (R ZTI Zfcb 95) ZlI 78) 94) 110) ZVF 80) ZJG 88) 126) 96) ZeE 62) ZlE 32) 63) (R Zqfb (R ZcY (R ZJP (R (R (R (R (R ZHP (R (R ZnM (R (R Zaa (R Zrfb ZrE 32) 62) ZFL 126) 122) ZOL 123) 48) Ztfb 112) ZGH 92) ZNJ 108) ZmN 128) 124) 120) 64) 127) ZmN 128) ZGH 92) 124) 120) 64) 48) Ztfb 112) (R (R (R ZKP Zrfb 127) ZvE 32) ZhE 63) 60) 48) Ztfb 112) 120) 64
    have Zvfb:= R ZJP (R ZcY (R (R Zafb (R ZiU ZEz 43) 39) ZLJ 108) 120) 124
    have Zwfb:= R ZcY (R (R (R ZyP (R ZKK (R ZNS ZUF 78) 80) 12) Zufb 76) ZmJ 104) 120
    have Zxfb:= R Zqfb (R ZcY (R ZJP (R (R (R ZyP (R ZnM (R ZZT ZyH 90) 92) 12) Zufb 76) ZmN 128) 124) 120) 64
    have Zyfb:= R ZJP (R (R Zqfb (R ZcY (R (R (R ZyP (R (R ZHP (R (R Zaa (R (R (R (R ZHP (R ZcY (R ZJP (R (R Zqfb (R (R Zaa (R (R Zxfb (R (R ZGP (R (R (R ZyP (R (R (R ZrJ (R (R ZJw (R (R (R ZNA (R (R ZyP (R (R ZcY (R (R (R (R ZFP (R (R (R Zvw (R ZdJ Zow 71) 7) ZdL 119) ZRz 6) 103) ZgV 104) ZKab 24) ZEz 39) 120) Zox 16) 12) Zufb 76) 46) ZRA 176) ZPw 136) 140) ZCS 10) 74) (R ZJP (R (R Zqfb (R (R ZHP (R (R Zaa (R (R Zxfb (R (R ZGP (R (R (R ZyP (R (R ZcY (R (R (R (R (R ZKbb (R (R (R (R (R ZKw (R (R (R ZJP (R (R Zqfb (R (R ZHP (R (R Zaa (R (R Zxfb (R (R ZGP (R ZcY (R (R ZoM (R (R (R ZFP (R (R (R (R ZpT (R ZpH (R (R ZDF ZFI 93) ZxK 79) 95) 111) ZyW 83) ZdL 119) ZPT 87) 103) ZEz 39) ZRK 84) 116) ZmN 128) 120) 43) ZJJ 107) 108) ZFL 122) 126) ZrE 62) 48) Zvfb 112) 64) ZOL 123) 124) (R (R (R (R (R ZzP (R ZDP (R (R (R ZcY (R ZhV ZgV 104) 120) (R (R (R ZCP (R ZAP (R (R (R (R ZqR (R Zxz (R ZNx ZQx 21) 31) 7) Zrx 18) Zhw 6) ZUy 30) 22) 23) ZGG 86) ZDG 87) 88) Zgy 24) 26) 20) ZiM 116) ZyH 90) ZEH 84) ZBH 96) 92) ZFw 75) 11) ZVA 150) ZQA 136) ZRA 140) ZYA 160) 176) ZdK 78) ZWJ 109) Zpbb 46) ZmN 128) 120) Zox 16) 12) Zufb 76) ZxE 56) 43) ZJJ 107) 108) ZFL 122) 126) ZrE 62) 48) Zvfb 112) 64) ZOL 123) 124) 110) Zox 16) 12) Zufb 76) ZfU 47) 43) ZJJ 107) 108) ZFL 122) 126) ZrE 62) 64) ZOL 123) 124) 120) 48) Zvfb 112) (R (R (R ZoM ZPU 116) ZJy 20) ZIH 92) 28) ZFL 122) 126) ZrE 62) 48) Zvfb 112) 12) Zufb 76) ZmN 128) 120) 64) ZOL 123) 124
    have Zzfb:= R Zqfb (R ZcY (R ZJP (R (R (R ZyP (R (R ZEP (R (R (R (R ZWI (R (R Zaa (R ZaY ZFL 122) 126) (R ZcY (R ZJP (R Zqfb (R (R (R ZEP (R (R (R (R ZlM (R ZsZ ZwJ 122) 108) ZOL 123) (R (R ZzP (R (R ZxU (R (R ZHP (R (R ZYZ (R (R ZyP (R (R (R (R (R ZGP (R (R ZGP (R ZHP (R (R ZyP (R ZYU (R ZaV (R (R (R ZNA (R ZKw ZRA 140) 176) ZVS 47) ZkF 11) 111) 75) 12) Zufb 76) 48) 107) ZJJ 108) 107) ZEz 43) ZOL 123) (R (R (R ZGP (R ZDP (R ZJP (R (R (R (R ZQR (R ZKP ZNL 127) 123) ZeE 63) ZoN 128) ZJJ 108) 124) 90) 107) ZGy 26) ZEz 43) 28) ZvA 46) 12) Zufb 76) 39) Zww 16) 48) ZXF 112) 80) ZJG 88) 20) ZRK 84) 116) ZBH 92) 96) Zyfb 32) ZmN 128) 64) 124) 120) 62) 94) ZzI 95) ZBH 92) ZJG 88) 96) Zyfb 32) 12) Zufb 76) ZmN 128) 124) 120) 64
    have ZAfb:= R (R ZKP (R ZJP (R Zqfb (R (R (R ZHP (R Zaa ZDdb 126) 112) ZfE 62) ZlE 48) 64) 124) 63) Zzfb 127
    have ZBfb:= R ZcY (R (R Zqfb (R ZJP (R (R (R ZKP (R (R ZEP (R (R (R (R ZHP (R (R Zaa (R (R (R ZuJ (R ZrJ (R (R (R ZGP (R ZWI (R ZSI (R ZMM (R (R (R (R ZzT (R (R (R ZDF ZSJ 109) ZUH 93) ZNF 79) 111) ZTF 78) ZTE 104) ZJE 71) 125) 80) 95) 43) Zxeb 94) ZJJ 107) 74) 108) Zmbb 110) ZFL 122) 126) ZeE 62) 48) (R ZJP (R (R ZEP (R (R (R ZKP (R (R Zsfb ZXF 80) ZLJ 108) 63) Zzfb 127) ZBH 92) 96) ZAfb 32) 124) 112) ZBH 92) ZJG 88) 96) ZAfb 32) 63) Zzfb 127) ZmN 128) 124) 64) Zufb 76) 120
    have ZCfb:= R ZBfb (R (R ZyP (R Zqfb (R ZcY (R (R (R ZHP (R (R (R (R ZKP (R ZEP (R Zaa (R (R (R (R ZbY ZFL 122) ZzI 95) ZBH 92) ZJG 88) 126) 96) 127) ZnE 62) ZvE 32) ZhE 63) 48) (R Zqfb (R ZcY (R (R ZBfb (R (R (R Zaa (R (R (R (R Zwfb (R ZEP (R ZKP (R (R (R (R ZyS ZBH 92) ZJG 88) ZUJ 109) ZZJ 78) 127) 96) 110) ZcE 63) ZoE 32) ZnE 48) 62) ZLJ 108) ZDdb 126) 60) ZmN 128) 120) 64) 112) ZmN 128) 120) 64) 12) Zufb 76) 60
    have ZDfb:= R Zqfb (R ZcY (R (R (R (R Zafb (R (R ZEP (R (R (R (R ZUI (R ZUR (R (R ZHY (R ZGT ZIJ 107) 108) ZeH 90) 92) 94) ZXF 80) ZzI 95) ZJG 88) 96) (R Zqfb (R ZcY (R (R ZBfb (R (R (R Zaa (R (R Zwfb Zcfb 108) ZYJ 110) 126) ZoE 62) ZvE 48) 60) ZqN 128) 120) 64) 32) 39) Zufb 76) ZCfb 124) ZqN 128) 120) 64
    have ZEfb:= R (R ZBfb (R (R Zqfb (R ZcY (R (R (R (R ZKP (R (R (R (R ZEP (R Zaa (R (R (R (R (R ZBfb (R Zqfb (R (R ZKP (R (R (R Zaa (R (R ZcY (R (R (R (R ZEP (R (R ZMK (R (R (R (R ZyP (R (R ZTI (R ZyR (R ZrJ (R (R (R (R ZVR (R ZBL (R Zabb ZgK 103) 119) 109) ZFM 118) ZyI 79) ZxI 87) 122) 94) 95) ZwT 74) 12) Zufb 76) ZgE 56) ZJG 88) 111) ZXF 80) 96) ZiE 32) ZqN 128) ZmJ 104) 120) ZYJ 110) 126) ZcE 62) ZhE 48) 63) ZDfb 127) 64) 60) ZMeb 92) ZYJ 110) ZXF 80) ZJG 88) 126) 96) ZgE 56) ZcE 62) ZiE 32) 63) ZDfb 127) ZqN 128) ZmJ 104) 120) 64) Zufb 76) 60) ZCfb 124
    have ZFfb:= R ZBfb (R Zqfb (R (R ZHP (R (R ZKP (R (R ZEP (R (R ZcY (R (R (R Zaa (R (R (R (R ZTI (R ZWI (R (R (R ZVR (R ZHY (R ZPJ ZgT 107) 108) 109) ZgI 90) ZQF 79) 94) 80) ZCfb 124) Zufb 76) ZwE 128) 126) ZnE 62) ZJG 88) 120) ZzI 95) 96) ZvE 32) 127) ZhE 63) 48) ZEfb 112) 64) 60
    have ZGfb:= R ZBfb (R Zqfb (R (R ZHP (R (R Zaa (R (R (R (R ZKP (R (R ZEP (R (R ZcY (R (R (R (R (R ZUI ZXR 80) ZjI 94) ZJcb 93) ZwE 128) ZJG 88) 120) ZzI 95) 96) ZvE 32) 127) ZhE 63) ZxJ 122) ZWJ 109) 126) ZnE 62) 48) ZEfb 112) 64) 60
    have ZHfb:= R (R ZAP (R (R ZHP (R ZBfb (R Zqfb (R (R Zaa (R (R (R ZEP (R ZFfb (R (R (R (R (R ZzP (R ZDP (R (R ZcY (R (R ZKP (R ZyP (R (R ZVR (R ZIcb (R (R (R (R ZNA (R ZCx ZUA 148) 176) Zrx 18) Zdy 24) ZfU 47) 43) 79) Zpx 16) 12) 127) ZhE 63) 120) ZCH 28) 26) 20) ZzH 84) Zpbb 46) ZWJ 109) ZvH 90) 92) 96) ZvE 32) Zufb 76) 126) ZnE 62) 64) 60) 48) ZEfb 112) 22) ZGfb 86
    have ZIfb:= R ZhV (R ZfV ZFx 148) 136
    have ZJfb:= R Zqfb (R ZBfb (R (R ZHP (R (R ZEP (R ZFfb (R (R ZSK ZCfb 124) ZzH 84) 92) 96) ZvE 32) 48) ZEfb 112) 60) 64
    exact finish (R (R Zqfb (R ZBfb (R (R ZHP (R (R ZEP (R ZFfb (R (R ZzP (R (R ZDP (R (R (R ZKP (R (R ZcY (R (R (R Zaa (R (R (R (R ZyP (R (R (R ZUI (R (R ZBfb (R Zqfb (R (R ZHP (R (R ZKP (R (R ZEP (R (R (R ZcY (R (R ZUI (R (R ZFfb (R (R (R (R (R Zaa (R ZAP (R ZuG ZWK 118) 86) 126) ZnE 62) Zpab 82) ZzH 84) ZvH 90) 92) ZNE 70) 80) ZJG 88) 120) ZwE 128) ZzI 95) 96) ZvE 32) 127) ZhE 63) 48) ZEfb 112) 64) 60) (R ZIfb ZTE 104) 22) 80) (R (R ZcY (R ZBfb (R Zqfb (R (R ZHP (R (R Zaa (R (R (R ZEP (R ZFfb (R (R ZzP (R (R ZDP (R (R (R (R ZKP (R (R (R (R ZyP (R (R (R (R ZrJ (R ZAP (R (R (R ZfV (R (R (R ZzL ZsE 56) ZiN 128) (R ZDL (R (R (R (R ZqR (R ZCP (R ZFP Zmw 39) 23) 7) ZeL 87) ZkJ 103) ZFx 136) 119) 104) 148) Zdy 24) ZFM 118) 22) 122) ZjI 86) Zxeb 74) Zpx 16) 12) Zufb 76) ZsE 56) ZwE 128) 127) ZhE 63) ZJG 88) ZCH 28) 26) ZvH 90) 20) ZzH 84) 92) 96) ZvE 32) (R Zqfb (R ZBfb (R (R ZHP (R (R ZEP (R ZFfb (R (R ZzP (R (R ZDP (R (R (R ZKP (R (R ZcY (R (R (R Zaa (R (R (R (R ZyP (R (R (R ZAP (R (R ZUI (R (R ZIfb (R Zqfb (R ZBfb (R (R ZHP (R (R (R (R Zaa (R (R (R ZKP (R (R (R ZEP (R (R ZcY (R (R ZUI (R ZXR (R (R ZNM (R Zvbb (R (R ZAP (R (R ZFfb (R (R ZzP (R (R ZDP (R (R (R ZyP (R (R (R ZfV (R ZQM (R (R ZNA ZCA 47) ZUA 176) 111) 148) ZpL 119) Zpx 16) 12) Zufb 76) ZCH 28) 26) ZvH 90) 20) ZzH 84) 92) Zpbb 46) 22) ZGfb 86) 39) 118) ZrM 125) 93) 80) ZJG 88) 120) ZzI 95) 96) ZvE 32) ZWJ 109) 127) ZhE 63) ZxJ 122) 126) ZnE 62) ZHfb 94) ZwE 128) 48) ZEfb 112) 60) 64) 116) ZTE 104) 80) ZHfb 94) 22) ZGfb 86) Zpx 16) 12) Zufb 76) ZsE 56) ZwE 128) 126) ZnE 62) ZJG 88) 120) ZzI 95) 127) ZhE 63) ZCH 28) 26) ZvH 90) 20) ZzH 84) 92) 96) ZvE 32) 48) ZEfb 112) 60) 64) 110) 126) ZnE 62) 48) ZEfb 112) 64) 60) 120) ZJfb 116) 94) Zpx 16) 12) Zufb 76) ZsE 56) ZwE 128) 126) ZnE 62) ZJG 88) 120) ZzI 95) 127) ZhE 63) ZCH 28) 26) ZvH 90) 20) ZzH 84) 92) 96) ZvE 32) 48) ZEfb 112) 60) 64) ZJfb 116)
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact Zaw
