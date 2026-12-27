import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1:= by
  intro z w d h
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
    have v1:= next b (by simp) v bv sv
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
  have p50 : (¬f 2 → ¬f 3 → ¬f 5 → ¬f 9 → ¬f 17 → ¬f 33 → ¬f 129 → False):= by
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
  have p77 : (f 2 → f 6 → f 10 → False):= fun t2 t6 t10 => upper 2 1 6 10 (by decide) t2 (basePin 0 (by simp) (by decide)) t6 t10
  have p81 : (f 2 → f 10 → f 18 → False):= fun t2 t10 t18 => upper 2 1 10 18 (by decide) t2 (basePin 0 (by simp) (by decide)) t10 t18
  have p82 : (f 2 → f 10 → f 34 → False):= fun t2 t10 t34 => upper 2 1 10 34 (by decide) t2 (basePin 0 (by simp) (by decide)) t10 t34
  have p148 : (f 3 → f 11 → f 19 → False):= fun t3 t11 t19 => upper 3 1 11 19 (by decide) t3 (basePin 0 (by simp) (by decide)) t11 t19
  have p149 : (f 3 → f 11 → f 35 → False):= fun t3 t11 t35 => upper 3 1 11 35 (by decide) t3 (basePin 0 (by simp) (by decide)) t11 t35
  have p165 : (f 3 → ¬f 4 → ¬f 7 → ¬f 11 → ¬f 19 → ¬f 35 → ¬f 67 → ¬f 131 → False):= by
    intro n3 n4 n7 n11 n19 n35 n67 n131
    have r:= n3
    change ∃ i, (z i).2.val=2 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n131 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n131 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (0 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (2 ^^^ q.val) = true →
            q.val=3 ∨ q.val=6 ∨ q.val=10 ∨ q.val=18 ∨ q.val=34 ∨ q.val=0:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n7 ⟨j,t,sj⟩).elim
        · exact (n11 ⟨j,t,sj⟩).elim
        · exact (n19 ⟨j,t,sj⟩).elim
        · exact (n35 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n67 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p193 : (f 3 → f 4 → f 20 → False):= fun t3 t4 t20 => upper 4 3 8 20 (by decide) t4 t3 (basePin 7 (by simp) (by decide)) t20
  have p194 : (f 3 → f 4 → f 36 → False):= fun t3 t4 t36 => upper 4 3 8 36 (by decide) t4 t3 (basePin 7 (by simp) (by decide)) t36
  have p203 : (f 2 → f 4 → f 20 → False):= fun t2 t4 t20 => upper 4 2 8 20 (by decide) t4 t2 (basePin 7 (by simp) (by decide)) t20
  have p212 : (f 4 → f 12 → f 20 → False):= fun t4 t12 t20 => upper 4 8 12 20 (by decide) t4 (basePin 7 (by simp) (by decide)) t12 t20
  have p213 : (f 4 → f 12 → f 36 → False):= fun t4 t12 t36 => upper 4 8 12 36 (by decide) t4 (basePin 7 (by simp) (by decide)) t12 t36
  have p215 : (f 4 → f 20 → f 36 → False):= fun t4 t20 t36 => upper 4 8 20 36 (by decide) t4 (basePin 7 (by simp) (by decide)) t20 t36
  have p232 : (f 4 → f 68 → False):= by
    intro h1 h3
    have h0 : f 8:= basePin 7 (by simp) (by decide)
    have h2 : f 72:= alt 7 (by simp) (by decide)
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=3 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=3 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      right; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e0.trans e2.symm))
    have t13:= (edge i1 i3).mp (by
      right; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e1.trans e3.symm))
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p316 : (f 2 → f 6 → f 38 → False):= fun t2 t6 t38 => upper 6 2 8 38 (by decide) t6 t2 (basePin 7 (by simp) (by decide)) t38
  have p321 : (f 6 → f 22 → f 38 → False):= fun t6 t22 t38 => upper 6 8 22 38 (by decide) t6 (basePin 7 (by simp) (by decide)) t22 t38
  have p344 : (f 6 → f 70 → False):= by
    intro h1 h3
    have h0 : f 8:= basePin 7 (by simp) (by decide)
    have h2 : f 72:= alt 7 (by simp) (by decide)
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=5 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=5 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      right; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e0.trans e2.symm))
    have t13:= (edge i1 i3).mp (by
      right; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e1.trans e3.symm))
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p359 : (f 3 → f 7 → f 23 → False):= fun t3 t7 t23 => upper 7 3 8 23 (by decide) t7 t3 (basePin 7 (by simp) (by decide)) t23
  have p365 : (f 7 → f 23 → f 39 → False):= fun t7 t23 t39 => upper 7 8 23 39 (by decide) t7 (basePin 7 (by simp) (by decide)) t23 t39
  have p398 : (f 7 → f 71 → False):= by
    intro h1 h3
    have h0 : f 8:= basePin 7 (by simp) (by decide)
    have h2 : f 72:= alt 7 (by simp) (by decide)
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=6 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=6 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      right; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e0.trans e2.symm))
    have t13:= (edge i1 i3).mp (by
      right; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e1.trans e3.symm))
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p412 : (f 6 → f 7 → False):= fun t6 t7 => upper 8 6 7 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t7 (alt 7 (by simp) (by decide))
  have p419 : (f 7 → f 16 → False):= fun t7 t16 => upper 8 7 16 72 (by decide) (basePin 7 (by simp) (by decide)) t7 t16 (alt 7 (by simp) (by decide))
  have p429 : (f 6 → f 16 → False):= fun t6 t16 => upper 8 6 16 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t16 (alt 7 (by simp) (by decide))
  have p431 : (f 6 → f 24 → False):= fun t6 t24 => upper 8 6 24 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t24 (alt 7 (by simp) (by decide))
  have p435 : (f 4 → f 16 → False):= fun t4 t16 => upper 8 4 16 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t16 (alt 7 (by simp) (by decide))
  have p438 : (f 4 → f 40 → False):= fun t4 t40 => upper 8 4 40 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t40 (alt 7 (by simp) (by decide))
  have p440 : (f 16 → f 24 → False):= fun t16 t24 => upper 8 16 24 72 (by decide) (basePin 7 (by simp) (by decide)) t16 t24 (alt 7 (by simp) (by decide))
  have p441 : (f 16 → f 40 → False):= fun t16 t40 => upper 8 16 40 72 (by decide) (basePin 7 (by simp) (by decide)) t16 t40 (alt 7 (by simp) (by decide))
  have p449 : (¬f 4 → ¬f 6 → ¬f 7 → ¬f 16 → ¬f 24 → ¬f 40 → ¬f 136 → False):= by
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
  have p452 : (f 16 → f 80 → False):= by
    intro h1 h3
    have h0 : f 8:= basePin 7 (by simp) (by decide)
    have h2 : f 72:= alt 7 (by simp) (by decide)
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=15 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=15 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      right; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e0.trans e2.symm))
    have t13:= (edge i1 i3).mp (by
      right; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e1.trans e3.symm))
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p455 : (f 40 → f 104 → False):= by
    intro h1 h3
    have h0 : f 8:= basePin 7 (by simp) (by decide)
    have h2 : f 72:= alt 7 (by simp) (by decide)
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=39 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=39 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      right; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e0.trans e2.symm))
    have t13:= (edge i1 i3).mp (by
      right; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e1.trans e3.symm))
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p535 : (f 2 → f 10 → f 12 → f 14 → False):= fun t2 t10 t12 t14 => upper 10 2 12 14 (by decide) t10 t2 t12 t14
  have p537 : (f 10 → f 12 → f 14 → f 42 → False):= fun t10 t12 t14 t42 => upper 10 12 14 42 (by decide) t10 t12 t14 t42
  have p539 : (f 2 → f 10 → f 12 → f 26 → False):= fun t2 t10 t12 t26 => upper 10 2 12 26 (by decide) t10 t2 t12 t26
  have p540 : (f 2 → f 10 → f 12 → f 42 → False):= fun t2 t10 t12 t42 => upper 10 2 12 42 (by decide) t10 t2 t12 t42
  have p542 : (f 10 → f 12 → f 26 → f 42 → False):= fun t10 t12 t26 t42 => upper 10 12 26 42 (by decide) t10 t12 t26 t42
  have p543 : (f 10 → f 12 → f 26 → f 74 → False):= fun t10 t12 t26 t74 => upper 10 12 26 74 (by decide) t10 t12 t26 t74
  have p544 : (f 10 → f 12 → f 42 → f 74 → False):= fun t10 t12 t42 t74 => upper 10 12 42 74 (by decide) t10 t12 t42 t74
  have p556 : (¬f 2 → ¬f 9 → f 10 → ¬f 14 → ¬f 26 → ¬f 42 → ¬f 74 → ¬f 138 → False):= by
    intro n2 n9 n10 n14 n26 n42 n74 n138
    have r:= n10
    change ∃ i, (z i).2.val=9 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n138 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n138 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (11 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (9 ^^^ q.val) = true →
            q.val=1 ∨ q.val=8 ∨ q.val=13 ∨ q.val=25 ∨ q.val=41 ∨ q.val=11:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n2 ⟨j,t,sj⟩).elim
        · exact (n9 ⟨j,t,sj⟩).elim
        · exact (n14 ⟨j,t,sj⟩).elim
        · exact (n26 ⟨j,t,sj⟩).elim
        · exact (n42 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n74 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p572 : (f 129 → f 138 → False):= exclude 0 9 (by decide +kernel)
  have p581 : (f 3 → f 11 → f 12 → f 15 → False):= fun t3 t11 t12 t15 => upper 11 3 12 15 (by decide) t11 t3 t12 t15
  have p582 : (f 11 → f 12 → f 15 → f 27 → False):= fun t11 t12 t15 t27 => upper 11 12 15 27 (by decide) t11 t12 t15 t27
  have p583 : (f 11 → f 12 → f 15 → f 43 → False):= fun t11 t12 t15 t43 => upper 11 12 15 43 (by decide) t11 t12 t15 t43
  have p585 : (f 3 → f 11 → f 12 → f 27 → False):= fun t3 t11 t12 t27 => upper 11 3 12 27 (by decide) t11 t3 t12 t27
  have p586 : (f 3 → f 11 → f 12 → f 43 → False):= fun t3 t11 t12 t43 => upper 11 3 12 43 (by decide) t11 t3 t12 t43
  have p588 : (f 11 → f 12 → f 27 → f 43 → False):= fun t11 t12 t27 t43 => upper 11 12 27 43 (by decide) t11 t12 t27 t43
  have p589 : (f 11 → f 12 → f 27 → f 75 → False):= fun t11 t12 t27 t75 => upper 11 12 27 75 (by decide) t11 t12 t27 t75
  have p610 : (f 11 → f 27 → f 43 → f 75 → False):= fun t11 t27 t43 t75 => upper 11 27 43 75 (by decide) t11 t27 t43 t75
  have p611 : (¬f 3 → ¬f 9 → f 11 → ¬f 15 → ¬f 27 → ¬f 43 → ¬f 75 → ¬f 139 → False):= by
    intro n3 n9 n11 n15 n27 n43 n75 n139
    have r:= n11
    change ∃ i, (z i).2.val=10 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n139 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n139 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (11 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (10 ^^^ q.val) = true →
            q.val=2 ∨ q.val=8 ∨ q.val=14 ∨ q.val=26 ∨ q.val=42 ∨ q.val=11:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n3 ⟨j,t,sj⟩).elim
        · exact (n9 ⟨j,t,sj⟩).elim
        · exact (n15 ⟨j,t,sj⟩).elim
        · exact (n27 ⟨j,t,sj⟩).elim
        · exact (n43 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n75 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p621 : (f 11 → f 12 → f 75 → f 76 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=10 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=10 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      right; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e0.trans e2.symm))
    have t13:= (edge i1 i3).mp (by
      right; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e1.trans e3.symm))
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p628 : (f 129 → f 139 → False):= exclude 0 10 (by decide +kernel)
  have p668 : (¬f 4 → ¬f 10 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= by
    intro n4 n10 n12 n16 n28 n44 n76 n140
    have r:= n12
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n140 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n140 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (10 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (11 ^^^ q.val) = true →
            q.val=3 ∨ q.val=9 ∨ q.val=15 ∨ q.val=27 ∨ q.val=43 ∨ q.val=10:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n10 ⟨j,t,sj⟩).elim
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n76 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p669 : (¬f 4 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= by
    intro n4 n11 n12 n16 n28 n44 n76 n140
    have r:= n12
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n140 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n140 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (9 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (11 ^^^ q.val) = true →
            q.val=3 ∨ q.val=10 ∨ q.val=15 ∨ q.val=27 ∨ q.val=43 ∨ q.val=9:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n11 ⟨j,t,sj⟩).elim
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n76 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p670 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= by
    intro n4 n10 n11 n12 n28 n44 n76 n140
    have r:= n12
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n140 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n140 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (15 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (11 ^^^ q.val) = true →
            q.val=3 ∨ q.val=9 ∨ q.val=10 ∨ q.val=27 ∨ q.val=43 ∨ q.val=15:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n10 ⟨j,t,sj⟩).elim
        · exact (n11 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n76 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p671 : (¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= by
    intro n10 n11 n12 n16 n28 n44 n76 n140
    have r:= n12
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n140 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n140 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (3 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (11 ^^^ q.val) = true →
            q.val=9 ∨ q.val=10 ∨ q.val=15 ∨ q.val=27 ∨ q.val=43 ∨ q.val=3:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n10 ⟨j,t,sj⟩).elim
        · exact (n11 ⟨j,t,sj⟩).elim
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n76 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p674 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 140 → False):= by
    intro n4 n10 n11 n12 n16 n28 n44 n140
    have r:= n12
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n140 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n140 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (11 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (11 ^^^ q.val) = true →
            q.val=3 ∨ q.val=9 ∨ q.val=10 ∨ q.val=15 ∨ q.val=27 ∨ q.val=43:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n10 ⟨j,t,sj⟩).elim
        · exact (n11 ⟨j,t,sj⟩).elim
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p682 : (f 131 → f 140 → False):= exclude 2 11 (by decide +kernel)
  have p684 : (f 136 → f 140 → False):= exclude 7 11 (by decide +kernel)
  have p690 : (f 14 → f 15 → False):= fun t14 t15 => upper 13 14 15 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t15 (alt 12 (by simp) (by decide))
  have p700 : (f 14 → f 45 → False):= fun t14 t45 => upper 13 14 45 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t45 (alt 12 (by simp) (by decide))
  have p727 : (¬f 5 → ¬f 9 → ¬f 14 → ¬f 15 → ¬f 29 → ¬f 45 → ¬f 141 → False):= by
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
  have p734 : (f 15 → f 79 → False):= by
    intro h1 h3
    have h0 : f 13:= basePin 12 (by simp) (by decide)
    have h2 : f 77:= alt 12 (by simp) (by decide)
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=14 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=14 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      right; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e0.trans e2.symm))
    have t13:= (edge i1 i3).mp (by
      right; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e1.trans e3.symm))
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p736 : (f 29 → f 93 → False):= by
    intro h1 h3
    have h0 : f 13:= basePin 12 (by simp) (by decide)
    have h2 : f 77:= alt 12 (by simp) (by decide)
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=28 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=28 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      right; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e0.trans e2.symm))
    have t13:= (edge i1 i3).mp (by
      right; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e1.trans e3.symm))
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p737 : (f 45 → f 109 → False):= by
    intro h1 h3
    have h0 : f 13:= basePin 12 (by simp) (by decide)
    have h2 : f 77:= alt 12 (by simp) (by decide)
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=44 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=44 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      right; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e0.trans e2.symm))
    have t13:= (edge i1 i3).mp (by
      right; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · exact Fin.ext (e1.trans e3.symm))
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p738 : (f 129 → f 141 → False):= exclude 0 12 (by decide +kernel)
  have p749 : (f 6 → f 10 → f 14 → False):= fun t6 t10 t14 => upper 14 6 10 13 (by decide) t14 t6 t10 (basePin 12 (by simp) (by decide))
  have p751 : (f 10 → f 14 → f 46 → False):= fun t10 t14 t46 => upper 14 10 13 46 (by decide) t14 t10 (basePin 12 (by simp) (by decide)) t46
  have p815 : (f 11 → f 15 → f 47 → False):= fun t11 t15 t47 => upper 15 11 13 47 (by decide) t15 t11 (basePin 12 (by simp) (by decide)) t47
  have p858 : (f 12 → f 15 → f 16 → False):= fun t12 t15 t16 => upper 16 8 12 15 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t15
  have p868 : (f 12 → f 14 → f 16 → False):= fun t12 t14 t16 => upper 16 8 12 14 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t14
  have p878 : (f 12 → f 16 → f 32 → False):= fun t12 t16 t32 => upper 16 8 12 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t32
  have p879 : (f 12 → f 16 → f 48 → False):= fun t12 t16 t48 => upper 16 8 12 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t48
  have p884 : (f 16 → f 32 → f 48 → False):= fun t16 t32 t48 => upper 16 8 32 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t32 t48
  have p985 : (f 18 → f 20 → f 22 → f 26 → False):= fun t18 t20 t22 t26 => upper 18 20 22 26 (by decide) t18 t20 t22 t26
  have p989 : (f 2 → f 18 → f 20 → f 26 → False):= fun t2 t18 t20 t26 => upper 18 2 20 26 (by decide) t18 t2 t20 t26
  have p990 : (f 18 → f 20 → f 26 → f 50 → False):= fun t18 t20 t26 t50 => upper 18 20 26 50 (by decide) t18 t20 t26 t50
  have p996 : (f 18 → f 22 → f 26 → f 50 → False):= fun t18 t22 t26 t50 => upper 18 22 26 50 (by decide) t18 t22 t26 t50
  have p997 : (f 18 → f 22 → f 26 → f 82 → False):= fun t18 t22 t26 t82 => upper 18 22 26 82 (by decide) t18 t22 t26 t82
  have p1035 : (f 19 → f 20 → f 23 → f 27 → False):= fun t19 t20 t23 t27 => upper 19 20 23 27 (by decide) t19 t20 t23 t27
  have p1039 : (f 3 → f 19 → f 20 → f 27 → False):= fun t3 t19 t20 t27 => upper 19 3 20 27 (by decide) t19 t3 t20 t27
  have p1040 : (f 19 → f 20 → f 27 → f 51 → False):= fun t19 t20 t27 t51 => upper 19 20 27 51 (by decide) t19 t20 t27 t51
  have p1041 : (f 19 → f 20 → f 27 → f 83 → False):= fun t19 t20 t27 t83 => upper 19 20 27 83 (by decide) t19 t20 t27 t83
  have p1055 : (f 3 → f 19 → f 23 → f 27 → False):= fun t3 t19 t23 t27 => upper 19 3 23 27 (by decide) t19 t3 t23 t27
  have p1057 : (f 19 → f 23 → f 27 → f 83 → False):= fun t19 t23 t27 t83 => upper 19 23 27 83 (by decide) t19 t23 t27 t83
  have p1068 : (¬f 3 → ¬f 17 → f 19 → ¬f 20 → ¬f 23 → ¬f 51 → ¬f 83 → ¬f 147 → False):= by
    intro n3 n17 n19 n20 n23 n51 n83 n147
    have r:= n19
    change ∃ i, (z i).2.val=18 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n147 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n147 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (26 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (18 ^^^ q.val) = true →
            q.val=2 ∨ q.val=16 ∨ q.val=19 ∨ q.val=22 ∨ q.val=50 ∨ q.val=26:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n3 ⟨j,t,sj⟩).elim
        · exact (n17 ⟨j,t,sj⟩).elim
        · exact (n20 ⟨j,t,sj⟩).elim
        · exact (n23 ⟨j,t,sj⟩).elim
        · exact (n51 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n83 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p1076 : (f 19 → f 23 → f 27 → f 31 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=18 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=22 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=26 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=30 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p1082 : (f 129 → f 147 → False):= exclude 0 18 (by decide +kernel)
  have p1126 : (¬f 4 → ¬f 18 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False):= by
    intro n4 n18 n20 n24 n28 n52 n84 n148
    have r:= n20
    change ∃ i, (z i).2.val=19 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n148 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n148 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (18 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (19 ^^^ q.val) = true →
            q.val=3 ∨ q.val=17 ∨ q.val=23 ∨ q.val=27 ∨ q.val=51 ∨ q.val=18:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n18 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n84 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p1127 : (¬f 4 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False):= by
    intro n4 n19 n20 n24 n28 n52 n84 n148
    have r:= n20
    change ∃ i, (z i).2.val=19 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n148 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n148 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (17 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (19 ^^^ q.val) = true →
            q.val=3 ∨ q.val=18 ∨ q.val=23 ∨ q.val=27 ∨ q.val=51 ∨ q.val=17:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n19 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n84 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p1142 : (f 136 → f 148 → False):= exclude 7 19 (by decide +kernel)
  have p1144 : (f 140 → f 148 → False):= exclude 11 19 (by decide +kernel)
  have p1149 : (f 21 → f 22 → f 23 → f 29 → False):= fun t21 t22 t23 t29 => upper 21 22 23 29 (by decide) t21 t22 t23 t29
  have p1216 : (f 6 → f 18 → f 21 → f 22 → False):= fun t6 t18 t21 t22 => upper 22 6 18 21 (by decide) t22 t6 t18 t21
  have p1245 : (¬f 6 → ¬f 18 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False):= by
    intro n6 n18 n22 n24 n30 n54 n86 n150
    have r:= n22
    change ∃ i, (z i).2.val=21 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n150 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n150 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (20 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (21 ^^^ q.val) = true →
            q.val=5 ∨ q.val=17 ∨ q.val=23 ∨ q.val=29 ∨ q.val=53 ∨ q.val=20:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n6 ⟨j,t,sj⟩).elim
        · exact (n18 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n30 ⟨j,t,sj⟩).elim
        · exact (n54 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n86 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p1246 : (¬f 6 → ¬f 18 → ¬f 21 → f 22 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False):= by
    intro n6 n18 n21 n22 n30 n54 n86 n150
    have r:= n22
    change ∃ i, (z i).2.val=21 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n150 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n150 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (23 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (21 ^^^ q.val) = true →
            q.val=5 ∨ q.val=17 ∨ q.val=20 ∨ q.val=29 ∨ q.val=53 ∨ q.val=23:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n6 ⟨j,t,sj⟩).elim
        · exact (n18 ⟨j,t,sj⟩).elim
        · exact (n21 ⟨j,t,sj⟩).elim
        · exact (n30 ⟨j,t,sj⟩).elim
        · exact (n54 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n86 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p1247 : (¬f 6 → ¬f 21 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False):= by
    intro n6 n21 n22 n24 n30 n54 n86 n150
    have r:= n22
    change ∃ i, (z i).2.val=21 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n150 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n150 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (17 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (21 ^^^ q.val) = true →
            q.val=5 ∨ q.val=20 ∨ q.val=23 ∨ q.val=29 ∨ q.val=53 ∨ q.val=17:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n6 ⟨j,t,sj⟩).elim
        · exact (n21 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n30 ⟨j,t,sj⟩).elim
        · exact (n54 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n86 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p1249 : (¬f 18 → ¬f 21 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False):= by
    intro n18 n21 n22 n24 n30 n54 n86 n150
    have r:= n22
    change ∃ i, (z i).2.val=21 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n150 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n150 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (5 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (21 ^^^ q.val) = true →
            q.val=17 ∨ q.val=20 ∨ q.val=23 ∨ q.val=29 ∨ q.val=53 ∨ q.val=5:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n18 ⟨j,t,sj⟩).elim
        · exact (n21 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n30 ⟨j,t,sj⟩).elim
        · exact (n54 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n86 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p1263 : (f 140 → f 150 → False):= exclude 11 21 (by decide +kernel)
  have p1267 : (f 148 → f 150 → False):= exclude 19 21 (by decide +kernel)
  have p1304 : (¬f 7 → ¬f 19 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → ¬f 151 → False):= by
    intro n7 n19 n23 n24 n31 n55 n87 n151
    have r:= n23
    change ∃ i, (z i).2.val=22 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n151 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n151 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (20 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (22 ^^^ q.val) = true →
            q.val=6 ∨ q.val=18 ∨ q.val=23 ∨ q.val=30 ∨ q.val=54 ∨ q.val=20:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n7 ⟨j,t,sj⟩).elim
        · exact (n19 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n31 ⟨j,t,sj⟩).elim
        · exact (n55 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n87 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p1305 : (¬f 7 → ¬f 21 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → ¬f 151 → False):= by
    intro n7 n21 n23 n24 n31 n55 n87 n151
    have r:= n23
    change ∃ i, (z i).2.val=22 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n151 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n151 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (18 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (22 ^^^ q.val) = true →
            q.val=6 ∨ q.val=20 ∨ q.val=23 ∨ q.val=30 ∨ q.val=54 ∨ q.val=18:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n7 ⟨j,t,sj⟩).elim
        · exact (n21 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n31 ⟨j,t,sj⟩).elim
        · exact (n55 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n87 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p1306 : (¬f 7 → ¬f 19 → ¬f 21 → f 23 → ¬f 24 → ¬f 55 → ¬f 87 → ¬f 151 → False):= by
    intro n7 n19 n21 n23 n24 n55 n87 n151
    have r:= n23
    change ∃ i, (z i).2.val=22 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n151 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n151 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (30 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (22 ^^^ q.val) = true →
            q.val=6 ∨ q.val=18 ∨ q.val=20 ∨ q.val=23 ∨ q.val=54 ∨ q.val=30:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n7 ⟨j,t,sj⟩).elim
        · exact (n19 ⟨j,t,sj⟩).elim
        · exact (n21 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n55 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n87 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p1319 : (f 136 → f 151 → False):= exclude 7 22 (by decide +kernel)
  have p1321 : (f 140 → f 151 → False):= exclude 11 22 (by decide +kernel)
  have p1329 : (f 22 → f 23 → f 24 → False):= fun t22 t23 t24 => upper 24 8 22 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t23
  have p1333 : (f 20 → f 23 → f 24 → False):= fun t20 t23 t24 => upper 24 8 20 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t23
  have p1336 : (f 23 → f 24 → f 32 → False):= fun t23 t24 t32 => upper 24 8 23 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t32
  have p1343 : (f 20 → f 22 → f 24 → False):= fun t20 t22 t24 => upper 24 8 20 22 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t22
  have p1346 : (f 22 → f 24 → f 32 → False):= fun t22 t24 t32 => upper 24 8 22 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t32
  have p1352 : (f 20 → f 24 → f 32 → False):= fun t20 t24 t32 => upper 24 8 20 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t32
  have p1383 : (f 25 → f 26 → f 27 → f 29 → False):= fun t25 t26 t27 t29 => upper 25 26 27 29 (by decide) t25 t26 t27 t29
  have p1386 : (f 25 → f 26 → f 27 → f 57 → False):= fun t25 t26 t27 t57 => upper 25 26 27 57 (by decide) t25 t26 t27 t57
  have p1473 : (f 18 → f 26 → f 30 → f 58 → False):= fun t18 t26 t30 t58 => upper 26 18 30 58 (by decide) t26 t18 t30 t58
  have p1475 : (f 10 → f 26 → f 30 → f 58 → False):= fun t10 t26 t30 t58 => upper 26 10 30 58 (by decide) t26 t10 t30 t58
  have p1478 : (f 10 → f 18 → f 26 → f 58 → False):= fun t10 t18 t26 t58 => upper 26 10 18 58 (by decide) t26 t10 t18 t58
  have p1479 : (f 10 → f 18 → f 26 → f 90 → False):= fun t10 t18 t26 t90 => upper 26 10 18 90 (by decide) t26 t10 t18 t90
  have p1482 : (¬f 10 → ¬f 18 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False):= by
    intro n10 n18 n26 n28 n30 n58 n90 n154
    have r:= n26
    change ∃ i, (z i).2.val=25 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n154 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n154 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (24 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (25 ^^^ q.val) = true →
            q.val=9 ∨ q.val=17 ∨ q.val=27 ∨ q.val=29 ∨ q.val=57 ∨ q.val=24:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n10 ⟨j,t,sj⟩).elim
        · exact (n18 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n30 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n90 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p1485 : (¬f 10 → ¬f 25 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False):= by
    intro n10 n25 n26 n28 n30 n58 n90 n154
    have r:= n26
    change ∃ i, (z i).2.val=25 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n154 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n154 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (17 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (25 ^^^ q.val) = true →
            q.val=9 ∨ q.val=24 ∨ q.val=27 ∨ q.val=29 ∨ q.val=57 ∨ q.val=17:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n10 ⟨j,t,sj⟩).elim
        · exact (n25 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n30 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n90 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p1486 : (¬f 18 → ¬f 25 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False):= by
    intro n18 n25 n26 n28 n30 n58 n90 n154
    have r:= n26
    change ∃ i, (z i).2.val=25 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n154 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n154 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (9 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (25 ^^^ q.val) = true →
            q.val=17 ∨ q.val=24 ∨ q.val=27 ∨ q.val=29 ∨ q.val=57 ∨ q.val=9:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n18 ⟨j,t,sj⟩).elim
        · exact (n25 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n30 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n90 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p1500 : (f 140 → f 154 → False):= exclude 11 25 (by decide +kernel)
  have p1504 : (f 148 → f 154 → False):= exclude 19 25 (by decide +kernel)
  have p1505 : (f 150 → f 154 → False):= exclude 21 25 (by decide +kernel)
  have p1522 : (f 19 → f 25 → f 27 → f 31 → False):= fun t19 t25 t27 t31 => upper 27 19 25 31 (by decide) t27 t19 t25 t31
  have p1523 : (f 11 → f 25 → f 27 → f 31 → False):= fun t11 t25 t27 t31 => upper 27 11 25 31 (by decide) t27 t11 t25 t31
  have p1525 : (f 25 → f 27 → f 31 → f 91 → False):= fun t25 t27 t31 t91 => upper 27 25 31 91 (by decide) t27 t25 t31 t91
  have p1529 : (f 11 → f 25 → f 27 → f 59 → False):= fun t11 t25 t27 t59 => upper 27 11 25 59 (by decide) t27 t11 t25 t59
  have p1532 : (f 11 → f 19 → f 27 → f 31 → False):= fun t11 t19 t27 t31 => upper 27 11 19 31 (by decide) t27 t11 t19 t31
  have p1533 : (f 19 → f 27 → f 31 → f 59 → False):= fun t19 t27 t31 t59 => upper 27 19 31 59 (by decide) t27 t19 t31 t59
  have p1535 : (f 11 → f 27 → f 31 → f 59 → False):= fun t11 t27 t31 t59 => upper 27 11 31 59 (by decide) t27 t11 t31 t59
  have p1538 : (f 11 → f 19 → f 27 → f 59 → False):= fun t11 t19 t27 t59 => upper 27 11 19 59 (by decide) t27 t11 t19 t59
  have p1540 : (f 19 → f 27 → f 59 → f 91 → False):= fun t19 t27 t59 t91 => upper 27 19 59 91 (by decide) t27 t19 t59 t91
  have p1543 : (¬f 11 → ¬f 19 → f 27 → ¬f 28 → ¬f 31 → ¬f 59 → ¬f 91 → ¬f 155 → False):= by
    intro n11 n19 n27 n28 n31 n59 n91 n155
    have r:= n27
    change ∃ i, (z i).2.val=26 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n155 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n155 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (24 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (26 ^^^ q.val) = true →
            q.val=10 ∨ q.val=18 ∨ q.val=27 ∨ q.val=30 ∨ q.val=58 ∨ q.val=24:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n11 ⟨j,t,sj⟩).elim
        · exact (n19 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n31 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n91 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p1545 : (¬f 11 → ¬f 25 → f 27 → ¬f 28 → ¬f 31 → ¬f 59 → ¬f 91 → ¬f 155 → False):= by
    intro n11 n25 n27 n28 n31 n59 n91 n155
    have r:= n27
    change ∃ i, (z i).2.val=26 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n155 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n155 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (18 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (26 ^^^ q.val) = true →
            q.val=10 ∨ q.val=24 ∨ q.val=27 ∨ q.val=30 ∨ q.val=58 ∨ q.val=18:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n11 ⟨j,t,sj⟩).elim
        · exact (n25 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n31 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n91 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p1564 : (f 148 → f 155 → False):= exclude 19 26 (by decide +kernel)
  have p1566 : (f 151 → f 155 → False):= exclude 22 26 (by decide +kernel)
  have p1654 : (f 25 → f 29 → f 61 → False):= fun t25 t29 t61 => upper 29 13 25 61 (by decide) t29 (basePin 12 (by simp) (by decide)) t25 t61
  have p1657 : (f 21 → f 29 → f 61 → False):= fun t21 t29 t61 => upper 29 13 21 61 (by decide) t29 (basePin 12 (by simp) (by decide)) t21 t61
  have p1693 : (f 22 → f 26 → f 29 → f 30 → False):= fun t22 t26 t29 t30 => upper 30 22 26 29 (by decide) t30 t22 t26 t29
  have p1695 : (f 26 → f 29 → f 30 → f 62 → False):= fun t26 t29 t30 t62 => upper 30 26 29 62 (by decide) t30 t26 t29 t62
  have p1705 : (f 26 → f 30 → f 32 → f 62 → False):= fun t26 t30 t32 t62 => upper 30 26 32 62 (by decide) t30 t26 t32 t62
  have p1708 : (f 22 → f 30 → f 32 → f 62 → False):= fun t22 t30 t32 t62 => upper 30 22 32 62 (by decide) t30 t22 t32 t62
  have p1714 : (f 22 → f 26 → f 30 → f 62 → False):= fun t22 t26 t30 t62 => upper 30 22 26 62 (by decide) t30 t22 t26 t62
  have p1718 : (f 26 → f 30 → f 62 → f 94 → False):= fun t26 t30 t62 t94 => upper 30 26 62 94 (by decide) t30 t26 t62 t94
  have p1721 : (f 22 → f 30 → f 62 → f 94 → False):= fun t22 t30 t62 t94 => upper 30 22 62 94 (by decide) t30 t22 t62 t94
  have p1752 : (f 23 → f 27 → f 31 → f 32 → False):= fun t23 t27 t31 t32 => upper 31 23 27 32 (by decide) t31 t23 t27 t32
  have p1754 : (f 27 → f 31 → f 32 → f 63 → False):= fun t27 t31 t32 t63 => upper 31 27 32 63 (by decide) t31 t27 t32 t63
  have p1759 : (f 15 → f 31 → f 32 → f 63 → False):= fun t15 t31 t32 t63 => upper 31 15 32 63 (by decide) t31 t15 t32 t63
  have p1762 : (f 23 → f 27 → f 29 → f 31 → False):= fun t23 t27 t29 t31 => upper 31 23 27 29 (by decide) t31 t23 t27 t29
  have p1764 : (f 27 → f 29 → f 31 → f 63 → False):= fun t27 t29 t31 t63 => upper 31 27 29 63 (by decide) t31 t27 t29 t63
  have p1773 : (f 23 → f 27 → f 31 → f 63 → False):= fun t23 t27 t31 t63 => upper 31 23 27 63 (by decide) t31 t23 t27 t63
  have p1777 : (f 27 → f 31 → f 63 → f 95 → False):= fun t27 t31 t63 t95 => upper 31 27 63 95 (by decide) t31 t27 t63 t95
  have p1780 : (f 23 → f 31 → f 63 → f 95 → False):= fun t23 t31 t63 t95 => upper 31 23 63 95 (by decide) t31 t23 t63 t95
  have p1841 : (f 16 → f 32 → f 64 → f 96 → False):= fun t16 t32 t64 t96 => upper 32 16 64 96 (by decide) t32 t16 t64 t96
  have p1848 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 160 → False):= by
    intro n16 n24 n28 n30 n31 n32 n64 n160
    have r:= n32
    change ∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n160 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n160 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (31 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (31 ^^^ q.val) = true →
            q.val=15 ∨ q.val=23 ∨ q.val=27 ∨ q.val=29 ∨ q.val=30 ∨ q.val=63:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n30 ⟨j,t,sj⟩).elim
        · exact (n31 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p1855 : (f 140 → f 160 → False):= exclude 11 31 (by decide +kernel)
  have p1859 : (f 148 → f 160 → False):= exclude 19 31 (by decide +kernel)
  have p1860 : (f 150 → f 160 → False):= exclude 21 31 (by decide +kernel)
  have p1953 : (f 34 → f 36 → f 38 → f 42 → False):= fun t34 t36 t38 t42 => upper 34 36 38 42 (by decide) t34 t36 t38 t42
  have p1954 : (f 34 → f 36 → f 38 → f 50 → False):= fun t34 t36 t38 t50 => upper 34 36 38 50 (by decide) t34 t36 t38 t50
  have p1957 : (f 34 → f 36 → f 42 → f 50 → False):= fun t34 t36 t42 t50 => upper 34 36 42 50 (by decide) t34 t36 t42 t50
  have p1958 : (f 2 → f 34 → f 36 → f 42 → False):= fun t2 t34 t36 t42 => upper 34 2 36 42 (by decide) t34 t2 t36 t42
  have p1963 : (f 34 → f 38 → f 42 → f 50 → False):= fun t34 t38 t42 t50 => upper 34 38 42 50 (by decide) t34 t38 t42 t50
  have p1974 : (¬f 2 → ¬f 33 → f 34 → ¬f 38 → ¬f 42 → ¬f 50 → ¬f 98 → ¬f 162 → False):= by
    intro n2 n33 n34 n38 n42 n50 n98 n162
    have r:= n34
    change ∃ i, (z i).2.val=33 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n162 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n162 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (35 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (33 ^^^ q.val) = true →
            q.val=1 ∨ q.val=32 ∨ q.val=37 ∨ q.val=41 ∨ q.val=49 ∨ q.val=35:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n2 ⟨j,t,sj⟩).elim
        · exact (n33 ⟨j,t,sj⟩).elim
        · exact (n38 ⟨j,t,sj⟩).elim
        · exact (n42 ⟨j,t,sj⟩).elim
        · exact (n50 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n98 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p1990 : (f 129 → f 162 → False):= exclude 0 33 (by decide +kernel)
  have p2011 : (f 35 → f 36 → f 39 → f 43 → False):= fun t35 t36 t39 t43 => upper 35 36 39 43 (by decide) t35 t36 t39 t43
  have p2012 : (f 35 → f 36 → f 39 → f 51 → False):= fun t35 t36 t39 t51 => upper 35 36 39 51 (by decide) t35 t36 t39 t51
  have p2013 : (f 3 → f 35 → f 36 → f 39 → False):= fun t3 t35 t36 t39 => upper 35 3 36 39 (by decide) t35 t3 t36 t39
  have p2015 : (f 35 → f 36 → f 43 → f 51 → False):= fun t35 t36 t43 t51 => upper 35 36 43 51 (by decide) t35 t36 t43 t51
  have p2016 : (f 3 → f 35 → f 36 → f 43 → False):= fun t3 t35 t36 t43 => upper 35 3 36 43 (by decide) t35 t3 t36 t43
  have p2077 : (f 34 → f 35 → f 36 → f 52 → False):= fun t34 t35 t36 t52 => upper 36 34 35 52 (by decide) t36 t34 t35 t52
  have p2088 : (f 35 → f 36 → f 52 → f 100 → False):= fun t35 t36 t52 t100 => upper 36 35 52 100 (by decide) t36 t35 t52 t100
  have p2110 : (¬f 4 → ¬f 34 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False):= by
    intro n4 n34 n36 n40 n44 n52 n100 n164
    have r:= n36
    change ∃ i, (z i).2.val=35 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n164 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n164 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (34 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (35 ^^^ q.val) = true →
            q.val=3 ∨ q.val=33 ∨ q.val=39 ∨ q.val=43 ∨ q.val=51 ∨ q.val=34:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n34 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n100 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2111 : (¬f 4 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False):= by
    intro n4 n35 n36 n40 n44 n52 n100 n164
    have r:= n36
    change ∃ i, (z i).2.val=35 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n164 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n164 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (33 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (35 ^^^ q.val) = true →
            q.val=3 ∨ q.val=34 ∨ q.val=39 ∨ q.val=43 ∨ q.val=51 ∨ q.val=33:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n35 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n100 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2114 : (¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 100 → ¬f 164 → False):= by
    intro n4 n34 n35 n36 n40 n44 n100 n164
    have r:= n36
    change ∃ i, (z i).2.val=35 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n164 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n164 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (51 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (35 ^^^ q.val) = true →
            q.val=3 ∨ q.val=33 ∨ q.val=34 ∨ q.val=39 ∨ q.val=43 ∨ q.val=51:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n34 ⟨j,t,sj⟩).elim
        · exact (n35 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n100 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2116 : (¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 164 → False):= by
    intro n4 n34 n35 n36 n40 n44 n52 n164
    have r:= n36
    change ∃ i, (z i).2.val=35 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n164 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n164 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (35 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (35 ^^^ q.val) = true →
            q.val=3 ∨ q.val=33 ∨ q.val=34 ∨ q.val=39 ∨ q.val=43 ∨ q.val=51:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n34 ⟨j,t,sj⟩).elim
        · exact (n35 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2128 : (f 140 → f 164 → False):= exclude 11 35 (by decide +kernel)
  have p2132 : (f 148 → f 164 → False):= exclude 19 35 (by decide +kernel)
  have p2134 : (f 151 → f 164 → False):= exclude 22 35 (by decide +kernel)
  have p2142 : (f 37 → f 38 → f 39 → f 53 → False):= fun t37 t38 t39 t53 => upper 37 38 39 53 (by decide) t37 t38 t39 t53
  have p2176 : (¬f 5 → ¬f 33 → f 37 → ¬f 38 → ¬f 45 → ¬f 53 → ¬f 101 → ¬f 165 → False):= by
    intro n5 n33 n37 n38 n45 n53 n101 n165
    have r:= n37
    change ∃ i, (z i).2.val=36 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n165 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n165 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (38 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (36 ^^^ q.val) = true →
            q.val=4 ∨ q.val=32 ∨ q.val=37 ∨ q.val=44 ∨ q.val=52 ∨ q.val=38:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n5 ⟨j,t,sj⟩).elim
        · exact (n33 ⟨j,t,sj⟩).elim
        · exact (n38 ⟨j,t,sj⟩).elim
        · exact (n45 ⟨j,t,sj⟩).elim
        · exact (n53 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n101 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2192 : (f 129 → f 165 → False):= exclude 0 36 (by decide +kernel)
  have p2217 : (f 6 → f 34 → f 37 → f 38 → False):= fun t6 t34 t37 t38 => upper 38 6 34 37 (by decide) t38 t6 t34 t37
  have p2245 : (¬f 6 → ¬f 34 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False):= by
    intro n6 n34 n38 n40 n46 n54 n102 n166
    have r:= n38
    change ∃ i, (z i).2.val=37 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n166 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n166 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (36 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (37 ^^^ q.val) = true →
            q.val=5 ∨ q.val=33 ∨ q.val=39 ∨ q.val=45 ∨ q.val=53 ∨ q.val=36:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n6 ⟨j,t,sj⟩).elim
        · exact (n34 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n54 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n102 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2247 : (¬f 6 → ¬f 37 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False):= by
    intro n6 n37 n38 n40 n46 n54 n102 n166
    have r:= n38
    change ∃ i, (z i).2.val=37 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n166 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n166 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (33 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (37 ^^^ q.val) = true →
            q.val=5 ∨ q.val=36 ∨ q.val=39 ∨ q.val=45 ∨ q.val=53 ∨ q.val=33:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n6 ⟨j,t,sj⟩).elim
        · exact (n37 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n54 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n102 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2249 : (¬f 6 → ¬f 34 → ¬f 37 → f 38 → ¬f 40 → ¬f 46 → ¬f 102 → ¬f 166 → False):= by
    intro n6 n34 n37 n38 n40 n46 n102 n166
    have r:= n38
    change ∃ i, (z i).2.val=37 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n166 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n166 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (53 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (37 ^^^ q.val) = true →
            q.val=5 ∨ q.val=33 ∨ q.val=36 ∨ q.val=39 ∨ q.val=45 ∨ q.val=53:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n6 ⟨j,t,sj⟩).elim
        · exact (n34 ⟨j,t,sj⟩).elim
        · exact (n37 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n102 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2250 : (¬f 34 → ¬f 37 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False):= by
    intro n34 n37 n38 n40 n46 n54 n102 n166
    have r:= n38
    change ∃ i, (z i).2.val=37 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n166 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n166 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (5 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (37 ^^^ q.val) = true →
            q.val=33 ∨ q.val=36 ∨ q.val=39 ∨ q.val=45 ∨ q.val=53 ∨ q.val=5:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n34 ⟨j,t,sj⟩).elim
        · exact (n37 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n54 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n102 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2251 : (¬f 6 → ¬f 34 → ¬f 37 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 166 → False):= by
    intro n6 n34 n37 n38 n40 n46 n54 n166
    have r:= n38
    change ∃ i, (z i).2.val=37 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n166 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n166 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (37 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (37 ^^^ q.val) = true →
            q.val=5 ∨ q.val=33 ∨ q.val=36 ∨ q.val=39 ∨ q.val=45 ∨ q.val=53:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n6 ⟨j,t,sj⟩).elim
        · exact (n34 ⟨j,t,sj⟩).elim
        · exact (n37 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n54 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2261 : (f 136 → f 166 → False):= exclude 7 37 (by decide +kernel)
  have p2263 : (f 140 → f 166 → False):= exclude 11 37 (by decide +kernel)
  have p2268 : (f 150 → f 166 → False):= exclude 21 37 (by decide +kernel)
  have p2275 : (f 164 → f 166 → False):= exclude 35 37 (by decide +kernel)
  have p2292 : (f 35 → f 37 → f 39 → f 55 → False):= fun t35 t37 t39 t55 => upper 39 35 37 55 (by decide) t39 t35 t37 t55
  have p2302 : (f 7 → f 35 → f 39 → f 47 → False):= fun t7 t35 t39 t47 => upper 39 7 35 47 (by decide) t39 t7 t35 t47
  have p2303 : (f 35 → f 39 → f 47 → f 103 → False):= fun t35 t39 t47 t103 => upper 39 35 47 103 (by decide) t39 t35 t47 t103
  have p2312 : (¬f 7 → ¬f 35 → f 39 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 103 → ¬f 167 → False):= by
    intro n7 n35 n39 n40 n47 n55 n103 n167
    have r:= n39
    change ∃ i, (z i).2.val=38 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n167 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n167 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (36 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (38 ^^^ q.val) = true →
            q.val=6 ∨ q.val=34 ∨ q.val=39 ∨ q.val=46 ∨ q.val=54 ∨ q.val=36:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n7 ⟨j,t,sj⟩).elim
        · exact (n35 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n55 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n103 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2315 : (¬f 7 → ¬f 35 → ¬f 37 → f 39 → ¬f 40 → ¬f 47 → ¬f 103 → ¬f 167 → False):= by
    intro n7 n35 n37 n39 n40 n47 n103 n167
    have r:= n39
    change ∃ i, (z i).2.val=38 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n167 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n167 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (54 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (38 ^^^ q.val) = true →
            q.val=6 ∨ q.val=34 ∨ q.val=36 ∨ q.val=39 ∨ q.val=46 ∨ q.val=54:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n7 ⟨j,t,sj⟩).elim
        · exact (n35 ⟨j,t,sj⟩).elim
        · exact (n37 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n103 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2327 : (f 136 → f 167 → False):= exclude 7 38 (by decide +kernel)
  have p2329 : (f 140 → f 167 → False):= exclude 11 38 (by decide +kernel)
  have p2333 : (f 148 → f 167 → False):= exclude 19 38 (by decide +kernel)
  have p2346 : (f 38 → f 39 → f 40 → False):= fun t38 t39 t40 => upper 40 8 38 39 (by decide) t40 (basePin 7 (by simp) (by decide)) t38 t39
  have p2350 : (f 36 → f 39 → f 40 → False):= fun t36 t39 t40 => upper 40 8 36 39 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t39
  have p2353 : (f 39 → f 40 → f 48 → False):= fun t39 t40 t48 => upper 40 8 39 48 (by decide) t40 (basePin 7 (by simp) (by decide)) t39 t48
  have p2360 : (f 36 → f 38 → f 40 → False):= fun t36 t38 t40 => upper 40 8 36 38 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t38
  have p2363 : (f 38 → f 40 → f 48 → False):= fun t38 t40 t48 => upper 40 8 38 48 (by decide) t40 (basePin 7 (by simp) (by decide)) t38 t48
  have p2369 : (f 36 → f 40 → f 48 → False):= fun t36 t40 t48 => upper 40 8 36 48 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t48
  have p2407 : (f 41 → f 42 → f 43 → f 45 → False):= fun t41 t42 t43 t45 => upper 41 42 43 45 (by decide) t41 t42 t43 t45
  have p2442 : (¬f 9 → ¬f 33 → f 41 → ¬f 43 → ¬f 45 → ¬f 57 → ¬f 105 → ¬f 169 → False):= by
    intro n9 n33 n41 n43 n45 n57 n105 n169
    have r:= n41
    change ∃ i, (z i).2.val=40 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n169 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n169 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (41 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (40 ^^^ q.val) = true →
            q.val=8 ∨ q.val=32 ∨ q.val=42 ∨ q.val=44 ∨ q.val=56 ∨ q.val=41:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n9 ⟨j,t,sj⟩).elim
        · exact (n33 ⟨j,t,sj⟩).elim
        · exact (n43 ⟨j,t,sj⟩).elim
        · exact (n45 ⟨j,t,sj⟩).elim
        · exact (n57 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n105 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2443 : (¬f 9 → ¬f 33 → f 41 → ¬f 42 → ¬f 45 → ¬f 57 → ¬f 105 → ¬f 169 → False):= by
    intro n9 n33 n41 n42 n45 n57 n105 n169
    have r:= n41
    change ∃ i, (z i).2.val=40 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n169 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n169 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (42 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (40 ^^^ q.val) = true →
            q.val=8 ∨ q.val=32 ∨ q.val=41 ∨ q.val=44 ∨ q.val=56 ∨ q.val=42:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n9 ⟨j,t,sj⟩).elim
        · exact (n33 ⟨j,t,sj⟩).elim
        · exact (n42 ⟨j,t,sj⟩).elim
        · exact (n45 ⟨j,t,sj⟩).elim
        · exact (n57 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n105 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2444 : (¬f 9 → ¬f 33 → f 41 → ¬f 42 → ¬f 43 → ¬f 57 → ¬f 105 → ¬f 169 → False):= by
    intro n9 n33 n41 n42 n43 n57 n105 n169
    have r:= n41
    change ∃ i, (z i).2.val=40 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n169 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n169 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (44 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (40 ^^^ q.val) = true →
            q.val=8 ∨ q.val=32 ∨ q.val=41 ∨ q.val=42 ∨ q.val=56 ∨ q.val=44:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n9 ⟨j,t,sj⟩).elim
        · exact (n33 ⟨j,t,sj⟩).elim
        · exact (n42 ⟨j,t,sj⟩).elim
        · exact (n43 ⟨j,t,sj⟩).elim
        · exact (n57 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n105 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2459 : (f 129 → f 169 → False):= exclude 0 40 (by decide +kernel)
  have p2465 : (f 141 → f 169 → False):= exclude 12 40 (by decide +kernel)
  have p2489 : (f 10 → f 34 → f 41 → f 42 → False):= fun t10 t34 t41 t42 => upper 42 10 34 41 (by decide) t42 t10 t34 t41
  have p2507 : (f 10 → f 42 → f 46 → f 58 → False):= fun t10 t42 t46 t58 => upper 42 10 46 58 (by decide) t42 t10 t46 t58
  have p2510 : (f 10 → f 34 → f 42 → f 58 → False):= fun t10 t34 t42 t58 => upper 42 10 34 58 (by decide) t42 t10 t34 t58
  have p2514 : (¬f 10 → ¬f 34 → f 42 → ¬f 44 → ¬f 46 → ¬f 58 → ¬f 106 → ¬f 170 → False):= by
    intro n10 n34 n42 n44 n46 n58 n106 n170
    have r:= n42
    change ∃ i, (z i).2.val=41 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n170 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n170 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (40 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (41 ^^^ q.val) = true →
            q.val=9 ∨ q.val=33 ∨ q.val=43 ∨ q.val=45 ∨ q.val=57 ∨ q.val=40:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n10 ⟨j,t,sj⟩).elim
        · exact (n34 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n106 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2517 : (¬f 10 → ¬f 41 → f 42 → ¬f 44 → ¬f 46 → ¬f 58 → ¬f 106 → ¬f 170 → False):= by
    intro n10 n41 n42 n44 n46 n58 n106 n170
    have r:= n42
    change ∃ i, (z i).2.val=41 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n170 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n170 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (33 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (41 ^^^ q.val) = true →
            q.val=9 ∨ q.val=40 ∨ q.val=43 ∨ q.val=45 ∨ q.val=57 ∨ q.val=33:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n10 ⟨j,t,sj⟩).elim
        · exact (n41 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n106 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2520 : (¬f 10 → ¬f 34 → ¬f 41 → f 42 → ¬f 44 → ¬f 46 → ¬f 58 → ¬f 170 → False):= by
    intro n10 n34 n41 n42 n44 n46 n58 n170
    have r:= n42
    change ∃ i, (z i).2.val=41 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n170 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n170 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (41 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (41 ^^^ q.val) = true →
            q.val=9 ∨ q.val=33 ∨ q.val=40 ∨ q.val=43 ∨ q.val=45 ∨ q.val=57:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n10 ⟨j,t,sj⟩).elim
        · exact (n34 ⟨j,t,sj⟩).elim
        · exact (n41 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2524 : (f 42 → f 46 → f 58 → f 62 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=41 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=45 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=57 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p2532 : (f 140 → f 170 → False):= exclude 11 41 (by decide +kernel)
  have p2545 : (f 166 → f 170 → False):= exclude 37 41 (by decide +kernel)
  have p2575 : (f 11 → f 43 → f 47 → f 59 → False):= fun t11 t43 t47 t59 => upper 43 11 47 59 (by decide) t43 t11 t47 t59
  have p2578 : (f 11 → f 35 → f 43 → f 59 → False):= fun t11 t35 t43 t59 => upper 43 11 35 59 (by decide) t43 t11 t35 t59
  have p2583 : (¬f 11 → ¬f 35 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False):= by
    intro n11 n35 n43 n44 n47 n59 n107 n171
    have r:= n43
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n171 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n171 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (40 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (42 ^^^ q.val) = true →
            q.val=10 ∨ q.val=34 ∨ q.val=43 ∨ q.val=46 ∨ q.val=58 ∨ q.val=40:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n11 ⟨j,t,sj⟩).elim
        · exact (n35 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n107 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2584 : (¬f 11 → ¬f 35 → ¬f 41 → f 43 → ¬f 44 → ¬f 59 → ¬f 107 → ¬f 171 → False):= by
    intro n11 n35 n41 n43 n44 n59 n107 n171
    have r:= n43
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n171 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n171 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (46 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (42 ^^^ q.val) = true →
            q.val=10 ∨ q.val=34 ∨ q.val=40 ∨ q.val=43 ∨ q.val=58 ∨ q.val=46:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n11 ⟨j,t,sj⟩).elim
        · exact (n35 ⟨j,t,sj⟩).elim
        · exact (n41 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n107 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2585 : (¬f 11 → ¬f 41 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False):= by
    intro n11 n41 n43 n44 n47 n59 n107 n171
    have r:= n43
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n171 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n171 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (34 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (42 ^^^ q.val) = true →
            q.val=10 ∨ q.val=40 ∨ q.val=43 ∨ q.val=46 ∨ q.val=58 ∨ q.val=34:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n11 ⟨j,t,sj⟩).elim
        · exact (n41 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n107 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2586 : (¬f 11 → ¬f 35 → ¬f 41 → f 43 → ¬f 44 → ¬f 47 → ¬f 107 → ¬f 171 → False):= by
    intro n11 n35 n41 n43 n44 n47 n107 n171
    have r:= n43
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n171 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n171 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (58 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (42 ^^^ q.val) = true →
            q.val=10 ∨ q.val=34 ∨ q.val=40 ∨ q.val=43 ∨ q.val=46 ∨ q.val=58:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n11 ⟨j,t,sj⟩).elim
        · exact (n35 ⟨j,t,sj⟩).elim
        · exact (n41 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n107 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2587 : (¬f 35 → ¬f 41 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False):= by
    intro n35 n41 n43 n44 n47 n59 n107 n171
    have r:= n43
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n171 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n171 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (10 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (42 ^^^ q.val) = true →
            q.val=34 ∨ q.val=40 ∨ q.val=43 ∨ q.val=46 ∨ q.val=58 ∨ q.val=10:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n35 ⟨j,t,sj⟩).elim
        · exact (n41 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n107 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2592 : (f 43 → f 47 → f 59 → f 63 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=46 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=58 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=62 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p2600 : (f 140 → f 171 → False):= exclude 11 42 (by decide +kernel)
  have p2606 : (f 151 → f 171 → False):= exclude 22 42 (by decide +kernel)
  have p2614 : (f 167 → f 171 → False):= exclude 38 42 (by decide +kernel)
  have p2617 : (f 36 → f 42 → f 43 → f 44 → False):= fun t36 t42 t43 t44 => upper 44 36 42 43 (by decide) t44 t36 t42 t43
  have p2618 : (f 42 → f 43 → f 44 → f 60 → False):= fun t42 t43 t44 t60 => upper 44 42 43 60 (by decide) t44 t42 t43 t60
  have p2619 : (f 12 → f 42 → f 43 → f 44 → False):= fun t12 t42 t43 t44 => upper 44 12 42 43 (by decide) t44 t12 t42 t43
  have p2620 : (f 42 → f 43 → f 44 → f 108 → False):= fun t42 t43 t44 t108 => upper 44 42 43 108 (by decide) t44 t42 t43 t108
  have p2621 : (f 36 → f 43 → f 44 → f 48 → False):= fun t36 t43 t44 t48 => upper 44 36 43 48 (by decide) t44 t36 t43 t48
  have p2622 : (f 43 → f 44 → f 48 → f 60 → False):= fun t43 t44 t48 t60 => upper 44 43 48 60 (by decide) t44 t43 t48 t60
  have p2623 : (f 12 → f 43 → f 44 → f 48 → False):= fun t12 t43 t44 t48 => upper 44 12 43 48 (by decide) t44 t12 t43 t48
  have p2625 : (f 36 → f 43 → f 44 → f 60 → False):= fun t36 t43 t44 t60 => upper 44 36 43 60 (by decide) t44 t36 t43 t60
  have p2626 : (f 12 → f 36 → f 43 → f 44 → False):= fun t12 t36 t43 t44 => upper 44 12 36 43 (by decide) t44 t12 t36 t43
  have p2628 : (f 12 → f 43 → f 44 → f 60 → False):= fun t12 t43 t44 t60 => upper 44 12 43 60 (by decide) t44 t12 t43 t60
  have p2629 : (f 43 → f 44 → f 60 → f 108 → False):= fun t43 t44 t60 t108 => upper 44 43 60 108 (by decide) t44 t43 t60 t108
  have p2631 : (f 36 → f 42 → f 44 → f 48 → False):= fun t36 t42 t44 t48 => upper 44 36 42 48 (by decide) t44 t36 t42 t48
  have p2632 : (f 42 → f 44 → f 48 → f 60 → False):= fun t42 t44 t48 t60 => upper 44 42 48 60 (by decide) t44 t42 t48 t60
  have p2633 : (f 12 → f 42 → f 44 → f 48 → False):= fun t12 t42 t44 t48 => upper 44 12 42 48 (by decide) t44 t12 t42 t48
  have p2635 : (f 36 → f 42 → f 44 → f 60 → False):= fun t36 t42 t44 t60 => upper 44 36 42 60 (by decide) t44 t36 t42 t60
  have p2636 : (f 12 → f 36 → f 42 → f 44 → False):= fun t12 t36 t42 t44 => upper 44 12 36 42 (by decide) t44 t12 t36 t42
  have p2637 : (f 36 → f 42 → f 44 → f 108 → False):= fun t36 t42 t44 t108 => upper 44 36 42 108 (by decide) t44 t36 t42 t108
  have p2638 : (f 12 → f 42 → f 44 → f 60 → False):= fun t12 t42 t44 t60 => upper 44 12 42 60 (by decide) t44 t12 t42 t60
  have p2639 : (f 42 → f 44 → f 60 → f 108 → False):= fun t42 t44 t60 t108 => upper 44 42 60 108 (by decide) t44 t42 t60 t108
  have p2641 : (f 36 → f 44 → f 48 → f 60 → False):= fun t36 t44 t48 t60 => upper 44 36 48 60 (by decide) t44 t36 t48 t60
  have p2642 : (f 12 → f 36 → f 44 → f 48 → False):= fun t12 t36 t44 t48 => upper 44 12 36 48 (by decide) t44 t12 t36 t48
  have p2644 : (f 12 → f 44 → f 48 → f 60 → False):= fun t12 t44 t48 t60 => upper 44 12 48 60 (by decide) t44 t12 t48 t60
  have p2645 : (f 44 → f 48 → f 60 → f 108 → False):= fun t44 t48 t60 t108 => upper 44 48 60 108 (by decide) t44 t48 t60 t108
  have p2646 : (f 12 → f 44 → f 48 → f 108 → False):= fun t12 t44 t48 t108 => upper 44 12 48 108 (by decide) t44 t12 t48 t108
  have p2647 : (f 12 → f 36 → f 44 → f 60 → False):= fun t12 t36 t44 t60 => upper 44 12 36 60 (by decide) t44 t12 t36 t60
  have p2650 : (f 12 → f 44 → f 60 → f 108 → False):= fun t12 t44 t60 t108 => upper 44 12 60 108 (by decide) t44 t12 t60 t108
  have p2658 : (f 44 → f 48 → f 60 → f 64 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=43 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=63 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p2685 : (f 45 → f 46 → f 47 → False):= fun t45 t46 t47 => upper 45 13 46 47 (by decide) t45 (basePin 12 (by simp) (by decide)) t46 t47
  have p2708 : (f 37 → f 41 → f 45 → False):= fun t37 t41 t45 => upper 45 13 37 41 (by decide) t45 (basePin 12 (by simp) (by decide)) t37 t41
  have p2710 : (f 41 → f 45 → f 61 → False):= fun t41 t45 t61 => upper 45 13 41 61 (by decide) t45 (basePin 12 (by simp) (by decide)) t41 t61
  have p2722 : (¬f 37 → ¬f 41 → f 45 → ¬f 46 → ¬f 47 → ¬f 61 → ¬f 109 → ¬f 173 → False):= by
    intro n37 n41 n45 n46 n47 n61 n109 n173
    have r:= n45
    change ∃ i, (z i).2.val=44 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n173 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n173 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (12 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (44 ^^^ q.val) = true →
            q.val=36 ∨ q.val=40 ∨ q.val=45 ∨ q.val=46 ∨ q.val=60 ∨ q.val=12:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n37 ⟨j,t,sj⟩).elim
        · exact (n41 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n61 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n109 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2768 : (f 42 → f 46 → f 48 → f 62 → False):= fun t42 t46 t48 t62 => upper 46 42 48 62 (by decide) t46 t42 t48 t62
  have p2771 : (f 38 → f 46 → f 48 → f 62 → False):= fun t38 t46 t48 t62 => upper 46 38 48 62 (by decide) t46 t38 t48 t62
  have p2774 : (f 14 → f 46 → f 48 → f 62 → False):= fun t14 t46 t48 t62 => upper 46 14 48 62 (by decide) t46 t14 t48 t62
  have p2775 : (f 46 → f 48 → f 62 → f 110 → False):= fun t46 t48 t62 t110 => upper 46 48 62 110 (by decide) t46 t48 t62 t110
  have p2777 : (f 38 → f 42 → f 46 → f 62 → False):= fun t38 t42 t46 t62 => upper 46 38 42 62 (by decide) t46 t38 t42 t62
  have p2779 : (f 38 → f 42 → f 46 → f 110 → False):= fun t38 t42 t46 t110 => upper 46 38 42 110 (by decide) t46 t38 t42 t110
  have p2780 : (f 14 → f 42 → f 46 → f 62 → False):= fun t14 t42 t46 t62 => upper 46 14 42 62 (by decide) t46 t14 t42 t62
  have p2781 : (f 42 → f 46 → f 62 → f 110 → False):= fun t42 t46 t62 t110 => upper 46 42 62 110 (by decide) t46 t42 t62 t110
  have p2784 : (f 38 → f 46 → f 62 → f 110 → False):= fun t38 t46 t62 t110 => upper 46 38 62 110 (by decide) t46 t38 t62 t110
  have p2794 : (f 46 → f 48 → f 62 → f 64 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=45 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=63 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p2820 : (f 39 → f 45 → f 47 → f 48 → False):= fun t39 t45 t47 t48 => upper 47 39 45 48 (by decide) t47 t39 t45 t48
  have p2821 : (f 45 → f 47 → f 48 → f 63 → False):= fun t45 t47 t48 t63 => upper 47 45 48 63 (by decide) t47 t45 t48 t63
  have p2824 : (f 39 → f 43 → f 47 → f 48 → False):= fun t39 t43 t47 t48 => upper 47 39 43 48 (by decide) t47 t39 t43 t48
  have p2825 : (f 43 → f 47 → f 48 → f 63 → False):= fun t43 t47 t48 t63 => upper 47 43 48 63 (by decide) t47 t43 t48 t63
  have p2827 : (f 43 → f 47 → f 48 → f 111 → False):= fun t43 t47 t48 t111 => upper 47 43 48 111 (by decide) t47 t43 t48 t111
  have p2828 : (f 39 → f 47 → f 48 → f 63 → False):= fun t39 t47 t48 t63 => upper 47 39 48 63 (by decide) t47 t39 t48 t63
  have p2829 : (f 15 → f 39 → f 47 → f 48 → False):= fun t15 t39 t47 t48 => upper 47 15 39 48 (by decide) t47 t15 t39 t48
  have p2830 : (f 39 → f 47 → f 48 → f 111 → False):= fun t39 t47 t48 t111 => upper 47 39 48 111 (by decide) t47 t39 t48 t111
  have p2832 : (f 47 → f 48 → f 63 → f 111 → False):= fun t47 t48 t63 t111 => upper 47 48 63 111 (by decide) t47 t48 t63 t111
  have p2844 : (f 39 → f 43 → f 47 → f 63 → False):= fun t39 t43 t47 t63 => upper 47 39 43 63 (by decide) t47 t39 t43 t63
  have p2846 : (f 39 → f 43 → f 47 → f 111 → False):= fun t39 t43 t47 t111 => upper 47 39 43 111 (by decide) t47 t39 t43 t111
  have p2848 : (f 43 → f 47 → f 63 → f 111 → False):= fun t43 t47 t63 t111 => upper 47 43 63 111 (by decide) t47 t43 t63 t111
  have p2851 : (f 39 → f 47 → f 63 → f 111 → False):= fun t39 t47 t63 t111 => upper 47 39 63 111 (by decide) t47 t39 t63 t111
  have p2921 : (f 16 → f 48 → f 64 → f 112 → False):= fun t16 t48 t64 t112 => upper 48 16 64 112 (by decide) t48 t16 t64 t112
  have p2922 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False):= by
    intro n16 n40 n44 n46 n48 n64 n112 n176
    have r:= n48
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n176 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n176 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (46 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (47 ^^^ q.val) = true →
            q.val=15 ∨ q.val=39 ∨ q.val=43 ∨ q.val=45 ∨ q.val=63 ∨ q.val=46:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n112 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2923 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 47 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False):= by
    intro n16 n40 n44 n47 n48 n64 n112 n176
    have r:= n48
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n176 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n176 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (45 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (47 ^^^ q.val) = true →
            q.val=15 ∨ q.val=39 ∨ q.val=43 ∨ q.val=46 ∨ q.val=63 ∨ q.val=45:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n112 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2924 : (¬f 16 → ¬f 40 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False):= by
    intro n16 n40 n46 n47 n48 n64 n112 n176
    have r:= n48
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n176 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n176 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (43 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (47 ^^^ q.val) = true →
            q.val=15 ∨ q.val=39 ∨ q.val=45 ∨ q.val=46 ∨ q.val=63 ∨ q.val=43:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n112 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2925 : (¬f 16 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False):= by
    intro n16 n44 n46 n47 n48 n64 n112 n176
    have r:= n48
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n176 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n176 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (39 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (47 ^^^ q.val) = true →
            q.val=15 ∨ q.val=43 ∨ q.val=45 ∨ q.val=46 ∨ q.val=63 ∨ q.val=39:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n112 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2926 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 112 → ¬f 176 → False):= by
    intro n16 n40 n44 n46 n47 n48 n112 n176
    have r:= n48
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n176 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n176 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (63 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (47 ^^^ q.val) = true →
            q.val=15 ∨ q.val=39 ∨ q.val=43 ∨ q.val=45 ∨ q.val=46 ∨ q.val=63:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n112 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2927 : (¬f 40 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False):= by
    intro n40 n44 n46 n47 n48 n64 n112 n176
    have r:= n48
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n176 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n176 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (15 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (47 ^^^ q.val) = true →
            q.val=39 ∨ q.val=43 ∨ q.val=45 ∨ q.val=46 ∨ q.val=63 ∨ q.val=15:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n112 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2928 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 176 → False):= by
    intro n16 n40 n44 n46 n47 n48 n64 n176
    have r:= n48
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n176 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n176 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (47 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (47 ^^^ q.val) = true →
            q.val=15 ∨ q.val=39 ∨ q.val=43 ∨ q.val=45 ∨ q.val=46 ∨ q.val=63:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p2933 : (f 136 → f 176 → False):= exclude 7 47 (by decide +kernel)
  have p2935 : (f 140 → f 176 → False):= exclude 11 47 (by decide +kernel)
  have p2939 : (f 148 → f 176 → False):= exclude 19 47 (by decide +kernel)
  have p2941 : (f 151 → f 176 → False):= exclude 22 47 (by decide +kernel)
  have p2945 : (f 160 → f 176 → False):= exclude 31 47 (by decide +kernel)
  have p2947 : (f 164 → f 176 → False):= exclude 35 47 (by decide +kernel)
  have p2948 : (f 166 → f 176 → False):= exclude 37 47 (by decide +kernel)
  have p2949 : (f 167 → f 176 → False):= exclude 38 47 (by decide +kernel)
  have p2952 : (f 173 → f 176 → False):= exclude 44 47 (by decide +kernel)
  have p2957 : (f 50 → f 51 → False):= fun t50 t51 => upper 49 50 51 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t51 (alt 48 (by simp) (by decide))
  have p2961 : (f 50 → f 53 → False):= fun t50 t53 => upper 49 50 53 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t53 (alt 48 (by simp) (by decide))
  have p2964 : (f 50 → f 57 → False):= fun t50 t57 => upper 49 50 57 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t57 (alt 48 (by simp) (by decide))
  have p2971 : (f 51 → f 53 → False):= fun t51 t53 => upper 49 51 53 113 (by decide) (basePin 48 (by simp) (by decide)) t51 t53 (alt 48 (by simp) (by decide))
  have p2974 : (f 51 → f 57 → False):= fun t51 t57 => upper 49 51 57 113 (by decide) (basePin 48 (by simp) (by decide)) t51 t57 (alt 48 (by simp) (by decide))
  have p2980 : (f 53 → f 57 → False):= fun t53 t57 => upper 49 53 57 113 (by decide) (basePin 48 (by simp) (by decide)) t53 t57 (alt 48 (by simp) (by decide))
  have p2994 : (¬f 17 → ¬f 33 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → ¬f 177 → False):= by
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
  have p3005 : (f 129 → f 177 → False):= exclude 0 48 (by decide +kernel)
  have p3011 : (f 141 → f 177 → False):= exclude 12 48 (by decide +kernel)
  have p3025 : (f 169 → f 177 → False):= exclude 40 48 (by decide +kernel)
  have p3032 : (f 18 → f 50 → f 52 → False):= fun t18 t50 t52 => upper 50 18 49 52 (by decide) t50 t18 (basePin 48 (by simp) (by decide)) t52
  have p3035 : (f 34 → f 50 → f 54 → False):= fun t34 t50 t54 => upper 50 34 49 54 (by decide) t50 t34 (basePin 48 (by simp) (by decide)) t54
  have p3038 : (f 34 → f 50 → f 58 → False):= fun t34 t50 t58 => upper 50 34 49 58 (by decide) t50 t34 (basePin 48 (by simp) (by decide)) t58
  have p3102 : (f 51 → f 52 → f 59 → False):= fun t51 t52 t59 => upper 51 49 52 59 (by decide) t51 (basePin 48 (by simp) (by decide)) t52 t59
  have p3183 : (f 36 → f 51 → f 52 → f 60 → False):= fun t36 t51 t52 t60 => upper 52 36 51 60 (by decide) t52 t36 t51 t60
  have p3184 : (f 20 → f 51 → f 52 → f 60 → False):= fun t20 t51 t52 t60 => upper 52 20 51 60 (by decide) t52 t20 t51 t60
  have p3186 : (f 20 → f 36 → f 51 → f 52 → False):= fun t20 t36 t51 t52 => upper 52 20 36 51 (by decide) t52 t20 t36 t51
  have p3193 : (f 36 → f 50 → f 52 → f 60 → False):= fun t36 t50 t52 t60 => upper 52 36 50 60 (by decide) t52 t36 t50 t60
  have p3194 : (f 20 → f 50 → f 52 → f 60 → False):= fun t20 t50 t52 t60 => upper 52 20 50 60 (by decide) t52 t20 t50 t60
  have p3196 : (f 20 → f 36 → f 50 → f 52 → False):= fun t20 t36 t50 t52 => upper 52 20 36 50 (by decide) t52 t20 t36 t50
  have p3205 : (f 20 → f 36 → f 52 → f 60 → False):= fun t20 t36 t52 t60 => upper 52 20 36 60 (by decide) t52 t20 t36 t60
  have p3206 : (f 36 → f 52 → f 60 → f 116 → False):= fun t36 t52 t60 t116 => upper 52 36 60 116 (by decide) t52 t36 t60 t116
  have p3207 : (f 20 → f 52 → f 60 → f 116 → False):= fun t20 t52 t60 t116 => upper 52 20 60 116 (by decide) t52 t20 t60 t116
  have p3208 : (f 20 → f 36 → f 52 → f 116 → False):= fun t20 t36 t52 t116 => upper 52 20 36 116 (by decide) t52 t20 t36 t116
  have p3259 : (f 53 → f 55 → f 61 → False):= fun t53 t55 t61 => upper 53 49 55 61 (by decide) t53 (basePin 48 (by simp) (by decide)) t55 t61
  have p3260 : (f 37 → f 53 → f 55 → False):= fun t37 t53 t55 => upper 53 37 49 55 (by decide) t53 t37 (basePin 48 (by simp) (by decide)) t55
  have p3269 : (f 37 → f 53 → f 61 → False):= fun t37 t53 t61 => upper 53 37 49 61 (by decide) t53 t37 (basePin 48 (by simp) (by decide)) t61
  have p3328 : (f 22 → f 53 → f 54 → f 62 → False):= fun t22 t53 t54 t62 => upper 54 22 53 62 (by decide) t54 t22 t53 t62
  have p3349 : (f 22 → f 38 → f 54 → f 62 → False):= fun t22 t38 t54 t62 => upper 54 22 38 62 (by decide) t54 t22 t38 t62
  have p3350 : (f 38 → f 54 → f 62 → f 118 → False):= fun t38 t54 t62 t118 => upper 54 38 62 118 (by decide) t54 t38 t62 t118
  have p3351 : (f 22 → f 54 → f 62 → f 118 → False):= fun t22 t54 t62 t118 => upper 54 22 62 118 (by decide) t54 t22 t62 t118
  have p3408 : (f 39 → f 53 → f 55 → f 63 → False):= fun t39 t53 t55 t63 => upper 55 39 53 63 (by decide) t55 t39 t53 t63
  have p3409 : (f 23 → f 53 → f 55 → f 63 → False):= fun t23 t53 t55 t63 => upper 55 23 53 63 (by decide) t55 t23 t53 t63
  have p3414 : (f 39 → f 51 → f 55 → f 63 → False):= fun t39 t51 t55 t63 => upper 55 39 51 63 (by decide) t55 t39 t51 t63
  have p3420 : (f 23 → f 39 → f 55 → f 63 → False):= fun t23 t39 t55 t63 => upper 55 23 39 63 (by decide) t55 t23 t39 t63
  have p3421 : (f 39 → f 55 → f 63 → f 119 → False):= fun t39 t55 t63 t119 => upper 55 39 63 119 (by decide) t55 t39 t63 t119
  have p3422 : (f 23 → f 55 → f 63 → f 119 → False):= fun t23 t55 t63 t119 => upper 55 23 63 119 (by decide) t55 t23 t63 t119
  have p3423 : (f 23 → f 39 → f 55 → f 119 → False):= fun t23 t39 t55 t119 => upper 55 23 39 119 (by decide) t55 t23 t39 t119
  have p3557 : (f 25 → f 57 → f 61 → False):= fun t25 t57 t61 => upper 57 25 49 61 (by decide) t57 t25 (basePin 48 (by simp) (by decide)) t61
  have p3607 : (f 57 → f 58 → f 60 → f 62 → False):= fun t57 t58 t60 t62 => upper 58 57 60 62 (by decide) t58 t57 t60 t62
  have p3623 : (f 42 → f 58 → f 60 → f 62 → False):= fun t42 t58 t60 t62 => upper 58 42 60 62 (by decide) t58 t42 t60 t62
  have p3624 : (f 26 → f 58 → f 60 → f 62 → False):= fun t26 t58 t60 t62 => upper 58 26 60 62 (by decide) t58 t26 t60 t62
  have p3625 : (f 58 → f 60 → f 62 → f 122 → False):= fun t58 t60 t62 t122 => upper 58 60 62 122 (by decide) t58 t60 t62 t122
  have p3629 : (f 26 → f 42 → f 58 → f 60 → False):= fun t26 t42 t58 t60 => upper 58 26 42 60 (by decide) t58 t26 t42 t60
  have p3631 : (f 26 → f 58 → f 60 → f 122 → False):= fun t26 t58 t60 t122 => upper 58 26 60 122 (by decide) t58 t26 t60 t122
  have p3635 : (f 26 → f 42 → f 58 → f 62 → False):= fun t26 t42 t58 t62 => upper 58 26 42 62 (by decide) t58 t26 t42 t62
  have p3649 : (f 58 → f 60 → f 62 → f 64 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=57 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=63 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p3683 : (f 27 → f 57 → f 59 → f 60 → False):= fun t27 t57 t59 t60 => upper 59 27 57 60 (by decide) t59 t27 t57 t60
  have p3686 : (f 43 → f 59 → f 60 → f 63 → False):= fun t43 t59 t60 t63 => upper 59 43 60 63 (by decide) t59 t43 t60 t63
  have p3687 : (f 27 → f 59 → f 60 → f 63 → False):= fun t27 t59 t60 t63 => upper 59 27 60 63 (by decide) t59 t27 t60 t63
  have p3688 : (f 59 → f 60 → f 63 → f 123 → False):= fun t59 t60 t63 t123 => upper 59 60 63 123 (by decide) t59 t60 t63 t123
  have p3690 : (f 27 → f 51 → f 59 → f 60 → False):= fun t27 t51 t59 t60 => upper 59 27 51 60 (by decide) t59 t27 t51 t60
  have p3692 : (f 27 → f 43 → f 59 → f 60 → False):= fun t27 t43 t59 t60 => upper 59 27 43 60 (by decide) t59 t27 t43 t60
  have p3694 : (f 27 → f 59 → f 60 → f 123 → False):= fun t27 t59 t60 t123 => upper 59 27 60 123 (by decide) t59 t27 t60 t123
  have p3708 : (f 27 → f 43 → f 59 → f 63 → False):= fun t27 t43 t59 t63 => upper 59 27 43 63 (by decide) t59 t27 t43 t63
  have p3710 : (f 27 → f 59 → f 63 → f 123 → False):= fun t27 t59 t63 t123 => upper 59 27 63 123 (by decide) t59 t27 t63 t123
  have p3759 : (f 52 → f 59 → f 60 → f 64 → False):= fun t52 t59 t60 t64 => upper 60 52 59 64 (by decide) t60 t52 t59 t64
  have p3762 : (f 59 → f 60 → f 64 → f 124 → False):= fun t59 t60 t64 t124 => upper 60 59 64 124 (by decide) t60 t59 t64 t124
  have p3769 : (f 52 → f 58 → f 60 → f 64 → False):= fun t52 t58 t60 t64 => upper 60 52 58 64 (by decide) t60 t52 t58 t64
  have p3789 : (¬f 28 → ¬f 44 → ¬f 52 → ¬f 58 → f 60 → ¬f 64 → ¬f 124 → ¬f 188 → False):= by
    intro n28 n44 n52 n58 n60 n64 n124 n188
    have r:= n60
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n188 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n188 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (58 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (59 ^^^ q.val) = true →
            q.val=27 ∨ q.val=43 ∨ q.val=51 ∨ q.val=57 ∨ q.val=63 ∨ q.val=58:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n124 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p3790 : (¬f 28 → ¬f 44 → ¬f 52 → ¬f 59 → f 60 → ¬f 64 → ¬f 124 → ¬f 188 → False):= by
    intro n28 n44 n52 n59 n60 n64 n124 n188
    have r:= n60
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n188 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n188 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (57 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (59 ^^^ q.val) = true →
            q.val=27 ∨ q.val=43 ∨ q.val=51 ∨ q.val=58 ∨ q.val=63 ∨ q.val=57:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n124 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p3791 : (¬f 28 → ¬f 44 → ¬f 52 → ¬f 58 → ¬f 59 → f 60 → ¬f 124 → ¬f 188 → False):= by
    intro n28 n44 n52 n58 n59 n60 n124 n188
    have r:= n60
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n188 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n188 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (63 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (59 ^^^ q.val) = true →
            q.val=27 ∨ q.val=43 ∨ q.val=51 ∨ q.val=57 ∨ q.val=58 ∨ q.val=63:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n124 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p3792 : (¬f 28 → ¬f 44 → ¬f 58 → ¬f 59 → f 60 → ¬f 64 → ¬f 124 → ¬f 188 → False):= by
    intro n28 n44 n58 n59 n60 n64 n124 n188
    have r:= n60
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n188 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n188 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (51 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (59 ^^^ q.val) = true →
            q.val=27 ∨ q.val=43 ∨ q.val=57 ∨ q.val=58 ∨ q.val=63 ∨ q.val=51:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n124 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p3793 : (¬f 28 → ¬f 52 → ¬f 58 → ¬f 59 → f 60 → ¬f 64 → ¬f 124 → ¬f 188 → False):= by
    intro n28 n52 n58 n59 n60 n64 n124 n188
    have r:= n60
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n188 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n188 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (43 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (59 ^^^ q.val) = true →
            q.val=27 ∨ q.val=51 ∨ q.val=57 ∨ q.val=58 ∨ q.val=63 ∨ q.val=43:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n124 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p3794 : (¬f 44 → ¬f 52 → ¬f 58 → ¬f 59 → f 60 → ¬f 64 → ¬f 124 → ¬f 188 → False):= by
    intro n44 n52 n58 n59 n60 n64 n124 n188
    have r:= n60
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n188 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n188 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (27 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (59 ^^^ q.val) = true →
            q.val=43 ∨ q.val=51 ∨ q.val=57 ∨ q.val=58 ∨ q.val=63 ∨ q.val=27:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n124 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p3795 : (¬f 28 → ¬f 44 → ¬f 52 → ¬f 58 → ¬f 59 → f 60 → ¬f 64 → ¬f 188 → False):= by
    intro n28 n44 n52 n58 n59 n60 n64 n188
    have r:= n60
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n188 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n188 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (59 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (59 ^^^ q.val) = true →
            q.val=27 ∨ q.val=43 ∨ q.val=51 ∨ q.val=57 ∨ q.val=58 ∨ q.val=63:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n28 ⟨j,t,sj⟩).elim
        · exact (n44 ⟨j,t,sj⟩).elim
        · exact (n52 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p3800 : (f 136 → f 188 → False):= exclude 7 59 (by decide +kernel)
  have p3802 : (f 140 → f 188 → False):= exclude 11 59 (by decide +kernel)
  have p3806 : (f 148 → f 188 → False):= exclude 19 59 (by decide +kernel)
  have p3807 : (f 150 → f 188 → False):= exclude 21 59 (by decide +kernel)
  have p3808 : (f 151 → f 188 → False):= exclude 22 59 (by decide +kernel)
  have p3809 : (f 154 → f 188 → False):= exclude 25 59 (by decide +kernel)
  have p3810 : (f 155 → f 188 → False):= exclude 26 59 (by decide +kernel)
  have p3812 : (f 160 → f 188 → False):= exclude 31 59 (by decide +kernel)
  have p3814 : (f 164 → f 188 → False):= exclude 35 59 (by decide +kernel)
  have p3815 : (f 166 → f 188 → False):= exclude 37 59 (by decide +kernel)
  have p3816 : (f 167 → f 188 → False):= exclude 38 59 (by decide +kernel)
  have p3817 : (f 170 → f 188 → False):= exclude 41 59 (by decide +kernel)
  have p3818 : (f 171 → f 188 → False):= exclude 42 59 (by decide +kernel)
  have p3820 : (f 176 → f 188 → False):= exclude 47 59 (by decide +kernel)
  have p3826 : (f 57 → f 61 → f 62 → f 63 → False):= fun t57 t61 t62 t63 => upper 61 57 62 63 (by decide) t61 t57 t62 t63
  have p3827 : (f 53 → f 61 → f 62 → f 63 → False):= fun t53 t61 t62 t63 => upper 61 53 62 63 (by decide) t61 t53 t62 t63
  have p3828 : (f 45 → f 61 → f 62 → f 63 → False):= fun t45 t61 t62 t63 => upper 61 45 62 63 (by decide) t61 t45 t62 t63
  have p3829 : (f 29 → f 61 → f 62 → f 63 → False):= fun t29 t61 t62 t63 => upper 61 29 62 63 (by decide) t61 t29 t62 t63
  have p3837 : (f 53 → f 61 → f 62 → f 125 → False):= fun t53 t61 t62 t125 => upper 61 53 62 125 (by decide) t61 t53 t62 t125
  have p3839 : (f 45 → f 61 → f 62 → f 125 → False):= fun t45 t61 t62 t125 => upper 61 45 62 125 (by decide) t61 t45 t62 t125
  have p3840 : (f 29 → f 61 → f 62 → f 125 → False):= fun t29 t61 t62 t125 => upper 61 29 62 125 (by decide) t61 t29 t62 t125
  have p3868 : (f 61 → f 62 → f 63 → f 64 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=60 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=62 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=63 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p3907 : (f 46 → f 58 → f 61 → f 62 → False):= fun t46 t58 t61 t62 => upper 62 46 58 61 (by decide) t62 t46 t58 t61
  have p3936 : (¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= by
    intro n30 n46 n54 n58 n62 n64 n126 n190
    have r:= n62
    change ∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n190 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n190 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (60 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (61 ^^^ q.val) = true →
            q.val=29 ∨ q.val=45 ∨ q.val=53 ∨ q.val=57 ∨ q.val=63 ∨ q.val=60:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n30 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n54 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n126 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p3937 : (¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → ¬f 61 → f 62 → ¬f 126 → ¬f 190 → False):= by
    intro n30 n46 n54 n58 n61 n62 n126 n190
    have r:= n62
    change ∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n190 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n190 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (63 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (61 ^^^ q.val) = true →
            q.val=29 ∨ q.val=45 ∨ q.val=53 ∨ q.val=57 ∨ q.val=60 ∨ q.val=63:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n30 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n54 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        · exact (n61 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n126 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p3939 : (¬f 30 → ¬f 46 → ¬f 58 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= by
    intro n30 n46 n58 n61 n62 n64 n126 n190
    have r:= n62
    change ∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n190 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n190 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (53 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (61 ^^^ q.val) = true →
            q.val=29 ∨ q.val=45 ∨ q.val=57 ∨ q.val=60 ∨ q.val=63 ∨ q.val=53:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n30 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        · exact (n61 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n126 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p3940 : (¬f 30 → ¬f 54 → ¬f 58 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= by
    intro n30 n54 n58 n61 n62 n64 n126 n190
    have r:= n62
    change ∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n190 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n190 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (45 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (61 ^^^ q.val) = true →
            q.val=29 ∨ q.val=53 ∨ q.val=57 ∨ q.val=60 ∨ q.val=63 ∨ q.val=45:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n30 ⟨j,t,sj⟩).elim
        · exact (n54 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        · exact (n61 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n126 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p3941 : (¬f 46 → ¬f 54 → ¬f 58 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= by
    intro n46 n54 n58 n61 n62 n64 n126 n190
    have r:= n62
    change ∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n190 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n190 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (29 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (61 ^^^ q.val) = true →
            q.val=45 ∨ q.val=53 ∨ q.val=57 ∨ q.val=60 ∨ q.val=63 ∨ q.val=29:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n54 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        · exact (n61 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n126 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p3942 : (¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → ¬f 61 → f 62 → ¬f 64 → ¬f 190 → False):= by
    intro n30 n46 n54 n58 n61 n62 n64 n190
    have r:= n62
    change ∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n190 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n190 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (61 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (61 ^^^ q.val) = true →
            q.val=29 ∨ q.val=45 ∨ q.val=53 ∨ q.val=57 ∨ q.val=60 ∨ q.val=63:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n30 ⟨j,t,sj⟩).elim
        · exact (n46 ⟨j,t,sj⟩).elim
        · exact (n54 ⟨j,t,sj⟩).elim
        · exact (n58 ⟨j,t,sj⟩).elim
        · exact (n61 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p3949 : (f 140 → f 190 → False):= exclude 11 61 (by decide +kernel)
  have p3956 : (f 154 → f 190 → False):= exclude 25 61 (by decide +kernel)
  have p3963 : (f 167 → f 190 → False):= exclude 38 61 (by decide +kernel)
  have p3967 : (f 176 → f 190 → False):= exclude 47 61 (by decide +kernel)
  have p3973 : (f 188 → f 190 → False):= exclude 59 61 (by decide +kernel)
  have p3991 : (f 31 → f 59 → f 61 → f 63 → False):= fun t31 t59 t61 t63 => upper 63 31 59 61 (by decide) t63 t31 t59 t61
  have p4009 : (¬f 31 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 61 → f 63 → ¬f 127 → ¬f 191 → False):= by
    intro n31 n47 n55 n59 n61 n63 n127 n191
    have r:= n63
    change ∃ i, (z i).2.val=62 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n191 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n191 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (63 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (62 ^^^ q.val) = true →
            q.val=30 ∨ q.val=46 ∨ q.val=54 ∨ q.val=58 ∨ q.val=60 ∨ q.val=63:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n31 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n55 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        · exact (n61 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n127 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p4010 : (¬f 31 → ¬f 47 → ¬f 55 → ¬f 59 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= by
    intro n31 n47 n55 n59 n63 n64 n127 n191
    have r:= n63
    change ∃ i, (z i).2.val=62 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n191 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n191 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (60 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (62 ^^^ q.val) = true →
            q.val=30 ∨ q.val=46 ∨ q.val=54 ∨ q.val=58 ∨ q.val=63 ∨ q.val=60:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n31 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n55 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n127 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p4011 : (¬f 31 → ¬f 47 → ¬f 55 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= by
    intro n31 n47 n55 n61 n63 n64 n127 n191
    have r:= n63
    change ∃ i, (z i).2.val=62 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n191 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n191 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (58 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (62 ^^^ q.val) = true →
            q.val=30 ∨ q.val=46 ∨ q.val=54 ∨ q.val=60 ∨ q.val=63 ∨ q.val=58:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n31 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n55 ⟨j,t,sj⟩).elim
        · exact (n61 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n127 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p4012 : (¬f 31 → ¬f 47 → ¬f 59 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= by
    intro n31 n47 n59 n61 n63 n64 n127 n191
    have r:= n63
    change ∃ i, (z i).2.val=62 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n191 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n191 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (54 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (62 ^^^ q.val) = true →
            q.val=30 ∨ q.val=46 ∨ q.val=58 ∨ q.val=60 ∨ q.val=63 ∨ q.val=54:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n31 ⟨j,t,sj⟩).elim
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        · exact (n61 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n127 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p4013 : (¬f 31 → ¬f 55 → ¬f 59 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= by
    intro n31 n55 n59 n61 n63 n64 n127 n191
    have r:= n63
    change ∃ i, (z i).2.val=62 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n191 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n191 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (46 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (62 ^^^ q.val) = true →
            q.val=30 ∨ q.val=54 ∨ q.val=58 ∨ q.val=60 ∨ q.val=63 ∨ q.val=46:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n31 ⟨j,t,sj⟩).elim
        · exact (n55 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        · exact (n61 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n127 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p4014 : (¬f 47 → ¬f 55 → ¬f 59 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= by
    intro n47 n55 n59 n61 n63 n64 n127 n191
    have r:= n63
    change ∃ i, (z i).2.val=62 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n191 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n191 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1, (30 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (62 ^^^ q.val) = true →
            q.val=46 ∨ q.val=54 ∨ q.val=58 ∨ q.val=60 ∨ q.val=63 ∨ q.val=30:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n47 ⟨j,t,sj⟩).elim
        · exact (n55 ⟨j,t,sj⟩).elim
        · exact (n59 ⟨j,t,sj⟩).elim
        · exact (n61 ⟨j,t,sj⟩).elim
        · exact (n64 ⟨j,t,sj⟩).elim
        exact Prod.ext side.symm (Fin.ext t)
      have ne : (z j).1 ≠ (z 0).1:= fun h => side (same.trans h.symm)
      exact (n127 ⟨j,by rw [←eq];exact xi,by simp [ne]⟩).elim
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p4022 : (f 140 → f 191 → False):= exclude 11 62 (by decide +kernel)
  have p4032 : (f 160 → f 191 → False):= exclude 31 62 (by decide +kernel)
  have p4040 : (f 176 → f 191 → False):= exclude 47 62 (by decide +kernel)
  have p4046 : (f 188 → f 191 → False):= exclude 59 62 (by decide +kernel)
  have p4047 : (f 190 → f 191 → False):= exclude 61 62 (by decide +kernel)
  have p4048 : (f 60 → f 62 → f 63 → f 64 → False):= fun t60 t62 t63 t64 => upper 64 60 62 63 (by decide) t64 t60 t62 t63
  have p4050 : (f 48 → f 62 → f 63 → f 64 → False):= fun t48 t62 t63 t64 => upper 64 48 62 63 (by decide) t64 t48 t62 t63
  have p4051 : (f 32 → f 62 → f 63 → f 64 → False):= fun t32 t62 t63 t64 => upper 64 32 62 63 (by decide) t64 t32 t62 t63
  have p4054 : (f 48 → f 60 → f 63 → f 64 → False):= fun t48 t60 t63 t64 => upper 64 48 60 63 (by decide) t64 t48 t60 t63
  have p4064 : (f 48 → f 60 → f 62 → f 64 → False):= fun t48 t60 t62 t64 => upper 64 48 60 62 (by decide) t64 t48 t60 t62
  have p4065 : (f 32 → f 60 → f 62 → f 64 → False):= fun t32 t60 t62 t64 => upper 64 32 60 62 (by decide) t64 t32 t60 t62
  have p4071 : (f 48 → f 62 → f 64 → f 128 → False):= fun t48 t62 t64 t128 => upper 64 48 62 128 (by decide) t64 t48 t62 t128
  have p4076 : (f 32 → f 48 → f 60 → f 64 → False):= fun t32 t48 t60 t64 => upper 64 32 48 60 (by decide) t64 t32 t48 t60
  have p4135 : (f 66 → f 97 → False):= fun t66 t97 => upper 65 1 66 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t66 t97
  have p4145 : (f 67 → f 97 → False):= fun t67 t97 => upper 65 1 67 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t97
  have p4307 : (f 68 → f 76 → f 84 → False):= fun t68 t76 t84 => upper 68 72 76 84 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t84
  have p4308 : (f 68 → f 76 → f 100 → False):= fun t68 t76 t100 => upper 68 72 76 100 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t100
  have p4310 : (f 68 → f 84 → f 100 → False):= fun t68 t84 t100 => upper 68 72 84 100 (by decide) t68 (alt 7 (by simp) (by decide)) t84 t100
  have p4402 : (f 70 → f 78 → f 102 → False):= fun t70 t78 t102 => upper 70 72 78 102 (by decide) t70 (alt 7 (by simp) (by decide)) t78 t102
  have p4418 : (¬f 6 → ¬f 66 → ¬f 69 → f 70 → ¬f 78 → ¬f 86 → ¬f 102 → False):= fun n6 n66 n69 n70 n78 n86 n102 => sideFive 5 1 4 13 21 37 7 (by decide +kernel) n70 n6 n66 n69 n78 n86 n102
  have p4439 : (f 71 → f 79 → f 87 → False):= fun t71 t79 t87 => upper 71 72 79 87 (by decide) t71 (alt 7 (by simp) (by decide)) t79 t87
  have p4440 : (f 71 → f 79 → f 103 → False):= fun t71 t79 t103 => upper 71 72 79 103 (by decide) t71 (alt 7 (by simp) (by decide)) t79 t103
  have p4442 : (f 71 → f 87 → f 103 → False):= fun t71 t87 t103 => upper 71 72 87 103 (by decide) t71 (alt 7 (by simp) (by decide)) t87 t103
  have p4465 : (¬f 7 → ¬f 67 → ¬f 69 → f 71 → ¬f 79 → ¬f 87 → ¬f 103 → False):= fun n7 n67 n69 n71 n79 n87 n103 => sideFive 6 2 4 14 22 38 7 (by decide +kernel) n71 n7 n67 n69 n79 n87 n103
  have p4482 : (f 70 → f 71 → False):= fun t70 t71 => upper 72 8 70 71 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t71
  have p4486 : (f 68 → f 71 → False):= fun t68 t71 => upper 72 8 68 71 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t71
  have p4489 : (f 71 → f 80 → False):= fun t71 t80 => upper 72 8 71 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t80
  have p4496 : (f 68 → f 70 → False):= fun t68 t70 => upper 72 8 68 70 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t70
  have p4499 : (f 70 → f 80 → False):= fun t70 t80 => upper 72 8 70 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t80
  have p4502 : (f 70 → f 104 → False):= fun t70 t104 => upper 72 8 70 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t104
  have p4505 : (f 68 → f 80 → False):= fun t68 t80 => upper 72 8 68 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t80
  have p4508 : (f 68 → f 104 → False):= fun t68 t104 => upper 72 8 68 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t104
  have p4511 : (f 80 → f 104 → False):= fun t80 t104 => upper 72 8 80 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t80 t104
  have p4519 : (¬f 68 → ¬f 70 → ¬f 71 → ¬f 80 → ¬f 88 → ¬f 104 → False):= by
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
  have p4592 : (f 74 → f 76 → f 78 → f 106 → False):= fun t74 t76 t78 t106 => upper 74 76 78 106 (by decide) t74 t76 t78 t106
  have p4597 : (f 74 → f 76 → f 90 → f 106 → False):= fun t74 t76 t90 t106 => upper 74 76 90 106 (by decide) t74 t76 t90 t106
  have p4609 : (f 10 → f 74 → f 90 → f 106 → False):= fun t10 t74 t90 t106 => upper 74 10 90 106 (by decide) t74 t10 t90 t106
  have p4615 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 76 → ¬f 78 → ¬f 90 → False):= fun n10 n66 n73 n74 n76 n78 n90 => sideFive 9 1 8 11 13 25 41 (by decide +kernel) n74 n10 n66 n73 n76 n78 n90
  have p4619 : (f 74 → f 76 → f 106 → f 108 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=9 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=41 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=43 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p4622 : (f 74 → f 90 → f 106 → f 122 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=9 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=25 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=41 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=57 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p4630 : (f 75 → f 76 → f 79 → f 107 → False):= fun t75 t76 t79 t107 => upper 75 76 79 107 (by decide) t75 t76 t79 t107
  have p4635 : (f 75 → f 76 → f 91 → f 107 → False):= fun t75 t76 t91 t107 => upper 75 76 91 107 (by decide) t75 t76 t91 t107
  have p4636 : (f 11 → f 75 → f 76 → f 91 → False):= fun t11 t75 t76 t91 => upper 75 11 76 91 (by decide) t75 t11 t76 t91
  have p4637 : (f 11 → f 75 → f 76 → f 107 → False):= fun t11 t75 t76 t107 => upper 75 11 76 107 (by decide) t75 t11 t76 t107
  have p4653 : (f 11 → f 75 → f 79 → f 107 → False):= fun t11 t75 t79 t107 => upper 75 11 79 107 (by decide) t75 t11 t79 t107
  have p4657 : (f 11 → f 75 → f 91 → f 107 → False):= fun t11 t75 t91 t107 => upper 75 11 91 107 (by decide) t75 t11 t91 t107
  have p4663 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 76 → ¬f 79 → ¬f 91 → False):= fun n11 n67 n73 n75 n76 n79 n91 => sideFive 10 2 8 11 14 26 42 (by decide +kernel) n75 n11 n67 n73 n76 n79 n91
  have p4667 : (f 75 → f 76 → f 107 → f 108 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=10 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=11 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=43 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p4670 : (f 75 → f 91 → f 107 → f 123 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=10 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=26 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=58 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p4673 : (f 74 → f 75 → f 76 → f 92 → False):= fun t74 t75 t76 t92 => upper 76 74 75 92 (by decide) t76 t74 t75 t92
  have p4675 : (f 12 → f 74 → f 75 → f 76 → False):= fun t12 t74 t75 t76 => upper 76 12 74 75 (by decide) t76 t12 t74 t75
  have p4684 : (f 12 → f 75 → f 76 → f 92 → False):= fun t12 t75 t76 t92 => upper 76 12 75 92 (by decide) t76 t12 t75 t92
  have p4690 : (f 68 → f 74 → f 76 → f 92 → False):= fun t68 t74 t76 t92 => upper 76 68 74 92 (by decide) t76 t68 t74 t92
  have p4692 : (f 12 → f 68 → f 74 → f 76 → False):= fun t12 t68 t74 t76 => upper 76 12 68 74 (by decide) t76 t12 t68 t74
  have p4694 : (f 12 → f 74 → f 76 → f 92 → False):= fun t12 t74 t76 t92 => upper 76 12 74 92 (by decide) t76 t12 t74 t92
  have p4702 : (f 68 → f 76 → f 92 → f 108 → False):= fun t68 t76 t92 t108 => upper 76 68 92 108 (by decide) t76 t68 t92 t108
  have p4703 : (f 12 → f 68 → f 76 → f 92 → False):= fun t12 t68 t76 t92 => upper 76 12 68 92 (by decide) t76 t12 t68 t92
  have p4705 : (f 12 → f 76 → f 92 → f 108 → False):= fun t12 t76 t92 t108 => upper 76 12 92 108 (by decide) t76 t12 t92 t108
  have p4720 : (f 78 → f 79 → False):= fun t78 t79 => upper 77 13 78 79 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t79
  have p4739 : (f 79 → f 93 → False):= fun t79 t93 => upper 77 13 79 93 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t79 t93
  have p4740 : (f 79 → f 109 → False):= fun t79 t109 => upper 77 13 79 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t79 t109
  have p4757 : (¬f 69 → ¬f 73 → ¬f 78 → ¬f 79 → ¬f 93 → ¬f 109 → False):= by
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
  have p4764 : (f 74 → f 78 → f 80 → False):= fun t74 t78 t80 => upper 78 74 77 80 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t80
  have p4769 : (f 70 → f 74 → f 78 → False):= fun t70 t74 t78 => upper 78 70 74 77 (by decide) t78 t70 t74 (alt 12 (by simp) (by decide))
  have p4770 : (f 74 → f 78 → f 94 → False):= fun t74 t78 t94 => upper 78 74 77 94 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t94
  have p4771 : (f 74 → f 78 → f 110 → False):= fun t74 t78 t110 => upper 78 74 77 110 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t110
  have p4774 : (f 70 → f 78 → f 110 → False):= fun t70 t78 t110 => upper 78 70 77 110 (by decide) t78 t70 (alt 12 (by simp) (by decide)) t110
  have p4776 : (f 78 → f 94 → f 110 → False):= fun t78 t94 t110 => upper 78 77 94 110 (by decide) t78 (alt 12 (by simp) (by decide)) t94 t110
  have p4799 : (¬f 14 → ¬f 70 → ¬f 74 → f 78 → ¬f 80 → ¬f 94 → ¬f 110 → False):= fun n14 n70 n74 n78 n80 n94 n110 => sideFive 13 5 9 15 29 45 12 (by decide +kernel) n78 n14 n70 n74 n80 n94 n110
  have p4809 : (f 75 → f 79 → f 80 → False):= fun t75 t79 t80 => upper 79 75 77 80 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t80
  have p4824 : (f 71 → f 75 → f 79 → False):= fun t71 t75 t79 => upper 79 71 75 77 (by decide) t79 t71 t75 (alt 12 (by simp) (by decide))
  have p4825 : (f 75 → f 79 → f 95 → False):= fun t75 t79 t95 => upper 79 75 77 95 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t95
  have p4826 : (f 75 → f 79 → f 111 → False):= fun t75 t79 t111 => upper 79 75 77 111 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t111
  have p4828 : (f 71 → f 79 → f 95 → False):= fun t71 t79 t95 => upper 79 71 77 95 (by decide) t79 t71 (alt 12 (by simp) (by decide)) t95
  have p4845 : (¬f 15 → ¬f 71 → ¬f 75 → f 79 → ¬f 80 → ¬f 95 → ¬f 111 → False):= fun n15 n71 n75 n79 n80 n95 n111 => sideFive 14 6 10 15 30 46 12 (by decide +kernel) n79 n15 n71 n75 n80 n95 n111
  have p4863 : (f 79 → f 80 → f 96 → False):= fun t79 t80 t96 => upper 80 72 79 96 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t96
  have p4864 : (f 79 → f 80 → f 112 → False):= fun t79 t80 t112 => upper 80 72 79 112 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t112
  have p4873 : (f 78 → f 80 → f 96 → False):= fun t78 t80 t96 => upper 80 72 78 96 (by decide) t80 (alt 7 (by simp) (by decide)) t78 t96
  have p4874 : (f 78 → f 80 → f 112 → False):= fun t78 t80 t112 => upper 80 72 78 112 (by decide) t80 (alt 7 (by simp) (by decide)) t78 t112
  have p4879 : (f 76 → f 80 → f 96 → False):= fun t76 t80 t96 => upper 80 72 76 96 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t96
  have p4880 : (f 76 → f 80 → f 112 → False):= fun t76 t80 t112 => upper 80 72 76 112 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t112
  have p4885 : (f 80 → f 96 → f 112 → False):= fun t80 t96 t112 => upper 80 72 96 112 (by decide) t80 (alt 7 (by simp) (by decide)) t96 t112
  have p4985 : (¬f 18 → ¬f 66 → ¬f 81 → f 82 → ¬f 86 → ¬f 90 → ¬f 114 → False):= fun n18 n66 n81 n82 n86 n90 n114 => sideFive 17 1 16 21 25 49 19 (by decide +kernel) n82 n18 n66 n81 n86 n90 n114
  have p5032 : (¬f 19 → ¬f 67 → ¬f 81 → f 83 → ¬f 87 → ¬f 91 → ¬f 115 → False):= fun n19 n67 n81 n83 n87 n91 n115 => sideFive 18 2 16 22 26 50 19 (by decide +kernel) n83 n19 n67 n81 n87 n91 n115
  have p5034 : (¬f 19 → ¬f 67 → ¬f 81 → f 83 → ¬f 84 → ¬f 91 → ¬f 115 → False):= fun n19 n67 n81 n83 n84 n91 n115 => sideFive 18 2 16 19 26 50 22 (by decide +kernel) n83 n19 n67 n81 n84 n91 n115
  have p5055 : (f 83 → f 84 → f 92 → f 116 → False):= fun t83 t84 t92 t116 => upper 84 83 92 116 (by decide) t84 t83 t92 t116
  have p5078 : (f 20 → f 84 → f 92 → f 116 → False):= fun t20 t84 t92 t116 => upper 84 20 92 116 (by decide) t84 t20 t92 t116
  have p5083 : (¬f 20 → ¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 88 → ¬f 116 → False):= fun n20 n68 n82 n83 n84 n88 n116 => sideFive 19 3 17 18 23 51 27 (by decide +kernel) n84 n20 n68 n82 n83 n88 n116
  have p5219 : (¬f 23 → ¬f 71 → ¬f 83 → f 87 → ¬f 88 → ¬f 95 → ¬f 119 → False):= fun n23 n71 n83 n87 n88 n95 n119 => sideFive 22 6 18 23 30 54 20 (by decide +kernel) n87 n23 n71 n83 n88 n95 n119
  have p5223 : (¬f 23 → ¬f 71 → ¬f 83 → ¬f 85 → f 87 → ¬f 88 → ¬f 95 → False):= fun n23 n71 n83 n85 n87 n88 n95 => sideFive 22 6 18 20 23 30 54 (by decide +kernel) n87 n23 n71 n83 n85 n88 n95
  have p5343 : (f 26 → f 90 → f 92 → f 122 → False):= fun t26 t90 t92 t122 => upper 90 26 92 122 (by decide) t90 t26 t92 t122
  have p5361 : (f 90 → f 92 → f 94 → f 96 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=25 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=27 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=29 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p5375 : (f 27 → f 83 → f 91 → f 92 → False):= fun t27 t83 t91 t92 => upper 91 27 83 92 (by decide) t91 t27 t83 t92
  have p5377 : (f 27 → f 75 → f 91 → f 92 → False):= fun t27 t75 t91 t92 => upper 91 27 75 92 (by decide) t91 t27 t75 t92
  have p5378 : (f 27 → f 91 → f 92 → f 123 → False):= fun t27 t91 t92 t123 => upper 91 27 92 123 (by decide) t91 t27 t92 t123
  have p5393 : (f 27 → f 75 → f 91 → f 95 → False):= fun t27 t75 t91 t95 => upper 91 27 75 95 (by decide) t91 t27 t75 t95
  have p5406 : (f 91 → f 92 → f 95 → f 96 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=26 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=27 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=30 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p5409 : (f 90 → f 91 → f 92 → f 96 → False):= fun t90 t91 t92 t96 => upper 92 90 91 96 (by decide) t92 t90 t91 t96
  have p5410 : (f 84 → f 90 → f 91 → f 92 → False):= fun t84 t90 t91 t92 => upper 92 84 90 91 (by decide) t92 t84 t90 t91
  have p5414 : (f 84 → f 91 → f 92 → f 96 → False):= fun t84 t91 t92 t96 => upper 92 84 91 96 (by decide) t92 t84 t91 t96
  have p5415 : (f 76 → f 91 → f 92 → f 96 → False):= fun t76 t91 t92 t96 => upper 92 76 91 96 (by decide) t92 t76 t91 t96
  have p5416 : (f 91 → f 92 → f 96 → f 124 → False):= fun t91 t92 t96 t124 => upper 92 91 96 124 (by decide) t92 t91 t96 t124
  have p5418 : (f 76 → f 84 → f 91 → f 92 → False):= fun t76 t84 t91 t92 => upper 92 76 84 91 (by decide) t92 t76 t84 t91
  have p5424 : (f 84 → f 90 → f 92 → f 96 → False):= fun t84 t90 t92 t96 => upper 92 84 90 96 (by decide) t92 t84 t90 t96
  have p5425 : (f 76 → f 90 → f 92 → f 96 → False):= fun t76 t90 t92 t96 => upper 92 76 90 96 (by decide) t92 t76 t90 t96
  have p5426 : (f 90 → f 92 → f 96 → f 124 → False):= fun t90 t92 t96 t124 => upper 92 90 96 124 (by decide) t92 t90 t96 t124
  have p5428 : (f 76 → f 84 → f 90 → f 92 → False):= fun t76 t84 t90 t92 => upper 92 76 84 90 (by decide) t92 t76 t84 t90
  have p5434 : (f 76 → f 84 → f 92 → f 96 → False):= fun t76 t84 t92 t96 => upper 92 76 84 96 (by decide) t92 t76 t84 t96
  have p5435 : (f 84 → f 92 → f 96 → f 124 → False):= fun t84 t92 t96 t124 => upper 92 84 96 124 (by decide) t92 t84 t96 t124
  have p5437 : (f 76 → f 92 → f 96 → f 124 → False):= fun t76 t92 t96 t124 => upper 92 76 96 124 (by decide) t92 t76 t96 t124
  have p5446 : (¬f 28 → ¬f 76 → ¬f 84 → ¬f 90 → ¬f 91 → f 92 → ¬f 124 → False):= fun n28 n76 n84 n90 n91 n92 n124 => sideFive 27 11 19 25 26 59 31 (by decide +kernel) n92 n28 n76 n84 n90 n91 n124
  have p5458 : (f 89 → f 93 → f 94 → False):= fun t89 t93 t94 => upper 93 77 89 94 (by decide) t93 (alt 12 (by simp) (by decide)) t89 t94
  have p5461 : (f 85 → f 93 → f 94 → False):= fun t85 t93 t94 => upper 93 77 85 94 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t94
  have p5464 : (f 93 → f 94 → f 125 → False):= fun t93 t94 t125 => upper 93 77 94 125 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t125
  have p5500 : (f 93 → f 94 → f 96 → f 126 → False):= fun t93 t94 t96 t126 => upper 94 93 96 126 (by decide) t94 t93 t96 t126
  have p5514 : (f 90 → f 94 → f 96 → f 126 → False):= fun t90 t94 t96 t126 => upper 94 90 96 126 (by decide) t94 t90 t96 t126
  have p5519 : (f 78 → f 94 → f 96 → f 126 → False):= fun t78 t94 t96 t126 => upper 94 78 96 126 (by decide) t94 t78 t96 t126
  have p5521 : (f 30 → f 94 → f 96 → f 126 → False):= fun t30 t94 t96 t126 => upper 94 30 96 126 (by decide) t94 t30 t96 t126
  have p5533 : (¬f 30 → ¬f 78 → ¬f 86 → ¬f 90 → ¬f 93 → f 94 → ¬f 126 → False):= fun n30 n78 n86 n90 n93 n94 n126 => sideFive 29 13 21 25 28 61 31 (by decide +kernel) n94 n30 n78 n86 n90 n93 n126
  have p5540 : (f 91 → f 93 → f 95 → f 96 → False):= fun t91 t93 t95 t96 => upper 95 91 93 96 (by decide) t95 t91 t93 t96
  have p5541 : (f 87 → f 93 → f 95 → f 96 → False):= fun t87 t93 t95 t96 => upper 95 87 93 96 (by decide) t95 t87 t93 t96
  have p5543 : (f 93 → f 95 → f 96 → f 127 → False):= fun t93 t95 t96 t127 => upper 95 93 96 127 (by decide) t95 t93 t96 t127
  have p5546 : (f 79 → f 91 → f 95 → f 96 → False):= fun t79 t91 t95 t96 => upper 95 79 91 96 (by decide) t95 t79 t91 t96
  have p5547 : (f 91 → f 95 → f 96 → f 127 → False):= fun t91 t95 t96 t127 => upper 95 91 96 127 (by decide) t95 t91 t96 t127
  have p5549 : (f 79 → f 87 → f 95 → f 96 → False):= fun t79 t87 t95 t96 => upper 95 79 87 96 (by decide) t95 t79 t87 t96
  have p5550 : (f 87 → f 95 → f 96 → f 127 → False):= fun t87 t95 t96 t127 => upper 95 87 96 127 (by decide) t95 t87 t96 t127
  have p5551 : (f 31 → f 87 → f 95 → f 96 → False):= fun t31 t87 t95 t96 => upper 95 31 87 96 (by decide) t95 t31 t87 t96
  have p5552 : (f 79 → f 95 → f 96 → f 127 → False):= fun t79 t95 t96 t127 => upper 95 79 96 127 (by decide) t95 t79 t96 t127
  have p5554 : (f 31 → f 95 → f 96 → f 127 → False):= fun t31 t95 t96 t127 => upper 95 31 96 127 (by decide) t95 t31 t96 t127
  have p5560 : (f 87 → f 93 → f 95 → f 127 → False):= fun t87 t93 t95 t127 => upper 95 87 93 127 (by decide) t95 t87 t93 t127
  have p5571 : (f 79 → f 87 → f 95 → f 127 → False):= fun t79 t87 t95 t127 => upper 95 79 87 127 (by decide) t95 t79 t87 t127
  have p5582 : (f 95 → f 96 → f 127 → f 128 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=30 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=31 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=62 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=63 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p5620 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False):= fun n32 n80 n88 n94 n95 n96 n128 => sideFive 31 15 23 29 30 63 27 (by decide +kernel) n96 n32 n80 n88 n94 n95 n128
  have p5637 : (f 97 → f 98 → False):= fun t97 t98 => upper 97 65 98 113 (by decide) t97 (alt 0 (by simp) (by decide)) t98 (alt 48 (by simp) (by decide))
  have p5647 : (f 97 → f 99 → False):= fun t97 t99 => upper 97 65 99 113 (by decide) t97 (alt 0 (by simp) (by decide)) t99 (alt 48 (by simp) (by decide))
  have p5653 : (f 97 → f 101 → False):= fun t97 t101 => upper 97 65 101 113 (by decide) t97 (alt 0 (by simp) (by decide)) t101 (alt 48 (by simp) (by decide))
  have p5656 : (f 97 → f 105 → False):= fun t97 t105 => upper 97 65 105 113 (by decide) t97 (alt 0 (by simp) (by decide)) t105 (alt 48 (by simp) (by decide))
  have p5659 : (f 33 → f 97 → False):= fun t33 t97 => upper 97 33 65 113 (by decide) t97 t33 (alt 0 (by simp) (by decide)) (alt 48 (by simp) (by decide))
  have p5810 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 108 → ¬f 116 → False):= fun n36 n68 n98 n99 n100 n108 n116 => sideFive 35 3 33 34 43 51 39 (by decide +kernel) n100 n36 n68 n98 n99 n108 n116
  have p5811 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 116 → False):= fun n36 n68 n98 n99 n100 n104 n116 => sideFive 35 3 33 34 39 51 43 (by decide +kernel) n100 n36 n68 n98 n99 n104 n116
  have p5812 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → False):= fun n36 n68 n98 n99 n100 n104 n108 => sideFive 35 3 33 34 39 43 51 (by decide +kernel) n100 n36 n68 n98 n99 n104 n108
  have p5813 : (¬f 36 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False):= fun n36 n98 n99 n100 n104 n108 n116 => sideFive 35 33 34 39 43 51 3 (by decide +kernel) n100 n36 n98 n99 n104 n108 n116
  have p5814 : (¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False):= by
    intro n68 n98 n99 n100 n104 n108 n116
    have r:= n100
    change ∃ i, (z i).2.val=35 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩:= r
    have diff : (z i).1 ≠ (z 0).1:= by intro eq; simp [eq] at si
    have l : i ≠ 0:= by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51:= by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (35 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (35 ^^^ q.val) = true →
            q.val=3 ∨ q.val=33 ∨ q.val=34 ∨ q.val=39 ∨ q.val=43 ∨ q.val=51:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n68 ⟨j,t,sj⟩).elim
        · exact (n98 ⟨j,t,sj⟩).elim
        · exact (n99 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        · exact (n116 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1:= by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p5898 : (f 38 → f 102 → f 110 → f 118 → False):= fun t38 t102 t110 t118 => upper 102 38 110 118 (by decide) t102 t38 t110 t118
  have p5902 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 110 → ¬f 118 → False):= fun n38 n70 n98 n101 n102 n110 n118 => sideFive 37 5 33 36 45 53 39 (by decide +kernel) n102 n38 n70 n98 n101 n110 n118
  have p5904 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 118 → False):= fun n38 n70 n98 n101 n102 n104 n118 => sideFive 37 5 33 36 39 53 45 (by decide +kernel) n102 n38 n70 n98 n101 n104 n118
  have p5905 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → False):= fun n38 n70 n98 n101 n102 n104 n110 => sideFive 37 5 33 36 39 45 53 (by decide +kernel) n102 n38 n70 n98 n101 n104 n110
  have p5906 : (¬f 38 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False):= fun n38 n98 n101 n102 n104 n110 n118 => sideFive 37 33 36 39 45 53 5 (by decide +kernel) n102 n38 n98 n101 n104 n110 n118
  have p5943 : (f 39 → f 103 → f 111 → f 119 → False):= fun t39 t103 t111 t119 => upper 103 39 111 119 (by decide) t103 t39 t111 t119
  have p5949 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 119 → False):= fun n39 n71 n99 n101 n103 n104 n119 => sideFive 38 6 34 36 39 54 46 (by decide +kernel) n103 n39 n71 n99 n101 n104 n119
  have p5950 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → False):= fun n39 n71 n99 n101 n103 n104 n111 => sideFive 38 6 34 36 39 46 54 (by decide +kernel) n103 n39 n71 n99 n101 n104 n111
  have p5951 : (¬f 39 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False):= fun n39 n99 n101 n103 n104 n111 n119 => sideFive 38 34 36 39 46 54 6 (by decide +kernel) n103 n39 n99 n101 n104 n111 n119
  have p5955 : (f 103 → f 111 → f 119 → f 127 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=38 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=46 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=54 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=62 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p5959 : (f 102 → f 103 → f 104 → False):= fun t102 t103 t104 => upper 104 72 102 103 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t103
  have p5966 : (f 103 → f 104 → f 112 → False):= fun t103 t104 t112 => upper 104 72 103 112 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t112
  have p5968 : (f 103 → f 104 → f 120 → False):= fun t103 t104 t120 => upper 104 72 103 120 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t120
  have p5976 : (f 102 → f 104 → f 112 → False):= fun t102 t104 t112 => upper 104 72 102 112 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t112
  have p5978 : (f 102 → f 104 → f 120 → False):= fun t102 t104 t120 => upper 104 72 102 120 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t120
  have p5982 : (f 100 → f 104 → f 112 → False):= fun t100 t104 t112 => upper 104 72 100 112 (by decide) t104 (alt 7 (by simp) (by decide)) t100 t112
  have p5984 : (f 100 → f 104 → f 120 → False):= fun t100 t104 t120 => upper 104 72 100 120 (by decide) t104 (alt 7 (by simp) (by decide)) t100 t120
  have p5987 : (f 104 → f 112 → f 120 → False):= fun t104 t112 t120 => upper 104 72 112 120 (by decide) t104 (alt 7 (by simp) (by decide)) t112 t120
  have p6064 : (f 74 → f 106 → f 108 → f 110 → False):= fun t74 t106 t108 t110 => upper 106 74 108 110 (by decide) t106 t74 t108 t110
  have p6075 : (f 74 → f 106 → f 110 → f 122 → False):= fun t74 t106 t110 t122 => upper 106 74 110 122 (by decide) t106 t74 t110 t122
  have p6083 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 110 → ¬f 122 → False):= fun n42 n74 n98 n105 n106 n110 n122 => sideFive 41 9 33 40 45 57 43 (by decide +kernel) n106 n42 n74 n98 n105 n110 n122
  have p6084 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 122 → False):= fun n42 n74 n98 n105 n106 n108 n122 => sideFive 41 9 33 40 43 57 45 (by decide +kernel) n106 n42 n74 n98 n105 n108 n122
  have p6086 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → False):= fun n42 n74 n98 n105 n106 n108 n110 => sideFive 41 9 33 40 43 45 57 (by decide +kernel) n106 n42 n74 n98 n105 n108 n110
  have p6087 : (¬f 42 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → ¬f 122 → False):= fun n42 n98 n105 n106 n108 n110 n122 => sideFive 41 33 40 43 45 57 9 (by decide +kernel) n106 n42 n98 n105 n108 n110 n122
  have p6089 : (f 106 → f 108 → f 110 → f 112 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=41 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=43 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=45 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p6090 : (f 106 → f 108 → f 122 → f 124 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=41 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=43 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=57 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=59 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p6091 : (f 106 → f 110 → f 122 → f 126 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=41 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=45 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=57 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p6127 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 111 → ¬f 123 → False):= fun n43 n75 n99 n105 n107 n111 n123 => sideFive 42 10 34 40 46 58 43 (by decide +kernel) n107 n43 n75 n99 n105 n111 n123
  have p6129 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 123 → False):= fun n43 n75 n99 n105 n107 n108 n123 => sideFive 42 10 34 40 43 58 46 (by decide +kernel) n107 n43 n75 n99 n105 n108 n123
  have p6131 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → False):= fun n43 n75 n99 n105 n107 n108 n111 => sideFive 42 10 34 40 43 46 58 (by decide +kernel) n107 n43 n75 n99 n105 n108 n111
  have p6132 : (¬f 43 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → ¬f 123 → False):= fun n43 n99 n105 n107 n108 n111 n123 => sideFive 42 34 40 43 46 58 10 (by decide +kernel) n107 n43 n99 n105 n108 n111 n123
  have p6133 : (¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → ¬f 123 → False):= by
    intro n75 n99 n105 n107 n108 n111 n123
    have r:= n107
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩:= r
    have diff : (z i).1 ≠ (z 0).1:= by intro eq; simp [eq] at si
    have l : i ≠ 0:= by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51:= by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (42 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (42 ^^^ q.val) = true →
            q.val=10 ∨ q.val=34 ∨ q.val=40 ∨ q.val=43 ∨ q.val=46 ∨ q.val=58:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n75 ⟨j,t,sj⟩).elim
        · exact (n99 ⟨j,t,sj⟩).elim
        · exact (n105 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        · exact (n111 ⟨j,t,sj⟩).elim
        · exact (n123 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1:= by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p6134 : (f 107 → f 108 → f 111 → f 112 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=43 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=46 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p6136 : (f 107 → f 111 → f 123 → f 127 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=42 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=46 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=58 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=62 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p6137 : (f 106 → f 107 → f 108 → f 112 → False):= fun t106 t107 t108 t112 => upper 108 106 107 112 (by decide) t108 t106 t107 t112
  have p6138 : (f 100 → f 106 → f 107 → f 108 → False):= fun t100 t106 t107 t108 => upper 108 100 106 107 (by decide) t108 t100 t106 t107
  have p6139 : (f 106 → f 107 → f 108 → f 124 → False):= fun t106 t107 t108 t124 => upper 108 106 107 124 (by decide) t108 t106 t107 t124
  have p6140 : (f 76 → f 106 → f 107 → f 108 → False):= fun t76 t106 t107 t108 => upper 108 76 106 107 (by decide) t108 t76 t106 t107
  have p6142 : (f 100 → f 107 → f 108 → f 112 → False):= fun t100 t107 t108 t112 => upper 108 100 107 112 (by decide) t108 t100 t107 t112
  have p6143 : (f 107 → f 108 → f 112 → f 124 → False):= fun t107 t108 t112 t124 => upper 108 107 112 124 (by decide) t108 t107 t112 t124
  have p6144 : (f 76 → f 107 → f 108 → f 112 → False):= fun t76 t107 t108 t112 => upper 108 76 107 112 (by decide) t108 t76 t107 t112
  have p6146 : (f 100 → f 107 → f 108 → f 124 → False):= fun t100 t107 t108 t124 => upper 108 100 107 124 (by decide) t108 t100 t107 t124
  have p6147 : (f 76 → f 100 → f 107 → f 108 → False):= fun t76 t100 t107 t108 => upper 108 76 100 107 (by decide) t108 t76 t100 t107
  have p6149 : (f 76 → f 107 → f 108 → f 124 → False):= fun t76 t107 t108 t124 => upper 108 76 107 124 (by decide) t108 t76 t107 t124
  have p6150 : (f 44 → f 107 → f 108 → f 124 → False):= fun t44 t107 t108 t124 => upper 108 44 107 124 (by decide) t108 t44 t107 t124
  have p6152 : (f 100 → f 106 → f 108 → f 112 → False):= fun t100 t106 t108 t112 => upper 108 100 106 112 (by decide) t108 t100 t106 t112
  have p6153 : (f 106 → f 108 → f 112 → f 124 → False):= fun t106 t108 t112 t124 => upper 108 106 112 124 (by decide) t108 t106 t112 t124
  have p6154 : (f 76 → f 106 → f 108 → f 112 → False):= fun t76 t106 t108 t112 => upper 108 76 106 112 (by decide) t108 t76 t106 t112
  have p6155 : (f 44 → f 106 → f 108 → f 112 → False):= fun t44 t106 t108 t112 => upper 108 44 106 112 (by decide) t108 t44 t106 t112
  have p6156 : (f 100 → f 106 → f 108 → f 124 → False):= fun t100 t106 t108 t124 => upper 108 100 106 124 (by decide) t108 t100 t106 t124
  have p6157 : (f 76 → f 100 → f 106 → f 108 → False):= fun t76 t100 t106 t108 => upper 108 76 100 106 (by decide) t108 t76 t100 t106
  have p6159 : (f 76 → f 106 → f 108 → f 124 → False):= fun t76 t106 t108 t124 => upper 108 76 106 124 (by decide) t108 t76 t106 t124
  have p6161 : (f 44 → f 76 → f 106 → f 108 → False):= fun t44 t76 t106 t108 => upper 108 44 76 106 (by decide) t108 t44 t76 t106
  have p6162 : (f 100 → f 108 → f 112 → f 124 → False):= fun t100 t108 t112 t124 => upper 108 100 112 124 (by decide) t108 t100 t112 t124
  have p6163 : (f 76 → f 100 → f 108 → f 112 → False):= fun t76 t100 t108 t112 => upper 108 76 100 112 (by decide) t108 t76 t100 t112
  have p6166 : (f 44 → f 108 → f 112 → f 124 → False):= fun t44 t108 t112 t124 => upper 108 44 112 124 (by decide) t108 t44 t112 t124
  have p6169 : (f 44 → f 100 → f 108 → f 124 → False):= fun t44 t100 t108 t124 => upper 108 44 100 124 (by decide) t108 t44 t100 t124
  have p6173 : (¬f 44 → ¬f 76 → ¬f 100 → ¬f 107 → f 108 → ¬f 112 → ¬f 124 → False):= fun n44 n76 n100 n107 n108 n112 n124 => sideFive 43 11 35 42 47 59 41 (by decide +kernel) n108 n44 n76 n100 n107 n112 n124
  have p6220 : (¬f 45 → ¬f 101 → ¬f 105 → f 109 → ¬f 110 → ¬f 111 → ¬f 125 → False):= fun n45 n101 n105 n109 n110 n111 n125 => sideFive 44 36 40 45 46 60 12 (by decide +kernel) n109 n45 n101 n105 n110 n111 n125
  have p6225 : (f 106 → f 109 → f 110 → f 112 → False):= fun t106 t109 t110 t112 => upper 110 106 109 112 (by decide) t110 t106 t109 t112
  have p6226 : (f 102 → f 109 → f 110 → f 112 → False):= fun t102 t109 t110 t112 => upper 110 102 109 112 (by decide) t110 t102 t109 t112
  have p6227 : (f 109 → f 110 → f 112 → f 126 → False):= fun t109 t110 t112 t126 => upper 110 109 112 126 (by decide) t110 t109 t112 t126
  have p6231 : (f 106 → f 109 → f 110 → f 126 → False):= fun t106 t109 t110 t126 => upper 110 106 109 126 (by decide) t110 t106 t109 t126
  have p6240 : (f 102 → f 106 → f 110 → f 112 → False):= fun t102 t106 t110 t112 => upper 110 102 106 112 (by decide) t110 t102 t106 t112
  have p6241 : (f 106 → f 110 → f 112 → f 126 → False):= fun t106 t110 t112 t126 => upper 110 106 112 126 (by decide) t110 t106 t112 t126
  have p6242 : (f 78 → f 106 → f 110 → f 112 → False):= fun t78 t106 t110 t112 => upper 110 78 106 112 (by decide) t110 t78 t106 t112
  have p6243 : (f 46 → f 106 → f 110 → f 112 → False):= fun t46 t106 t110 t112 => upper 110 46 106 112 (by decide) t110 t46 t106 t112
  have p6244 : (f 102 → f 110 → f 112 → f 126 → False):= fun t102 t110 t112 t126 => upper 110 102 112 126 (by decide) t110 t102 t112 t126
  have p6245 : (f 78 → f 102 → f 110 → f 112 → False):= fun t78 t102 t110 t112 => upper 110 78 102 112 (by decide) t110 t78 t102 t112
  have p6246 : (f 46 → f 102 → f 110 → f 112 → False):= fun t46 t102 t110 t112 => upper 110 46 102 112 (by decide) t110 t46 t102 t112
  have p6247 : (f 78 → f 110 → f 112 → f 126 → False):= fun t78 t110 t112 t126 => upper 110 78 112 126 (by decide) t110 t78 t112 t126
  have p6250 : (f 102 → f 106 → f 110 → f 126 → False):= fun t102 t106 t110 t126 => upper 110 102 106 126 (by decide) t110 t102 t106 t126
  have p6253 : (f 78 → f 106 → f 110 → f 126 → False):= fun t78 t106 t110 t126 => upper 110 78 106 126 (by decide) t110 t78 t106 t126
  have p6254 : (f 46 → f 106 → f 110 → f 126 → False):= fun t46 t106 t110 t126 => upper 110 46 106 126 (by decide) t110 t46 t106 t126
  have p6268 : (f 107 → f 109 → f 111 → f 112 → False):= fun t107 t109 t111 t112 => upper 111 107 109 112 (by decide) t111 t107 t109 t112
  have p6269 : (f 103 → f 109 → f 111 → f 112 → False):= fun t103 t109 t111 t112 => upper 111 103 109 112 (by decide) t111 t103 t109 t112
  have p6270 : (f 109 → f 111 → f 112 → f 127 → False):= fun t109 t111 t112 t127 => upper 111 109 112 127 (by decide) t111 t109 t112 t127
  have p6273 : (f 103 → f 107 → f 111 → f 112 → False):= fun t103 t107 t111 t112 => upper 111 103 107 112 (by decide) t111 t103 t107 t112
  have p6274 : (f 107 → f 111 → f 112 → f 127 → False):= fun t107 t111 t112 t127 => upper 111 107 112 127 (by decide) t111 t107 t112 t127
  have p6275 : (f 79 → f 107 → f 111 → f 112 → False):= fun t79 t107 t111 t112 => upper 111 79 107 112 (by decide) t111 t79 t107 t112
  have p6276 : (f 47 → f 107 → f 111 → f 112 → False):= fun t47 t107 t111 t112 => upper 111 47 107 112 (by decide) t111 t47 t107 t112
  have p6277 : (f 103 → f 111 → f 112 → f 127 → False):= fun t103 t111 t112 t127 => upper 111 103 112 127 (by decide) t111 t103 t112 t127
  have p6278 : (f 79 → f 103 → f 111 → f 112 → False):= fun t79 t103 t111 t112 => upper 111 79 103 112 (by decide) t111 t79 t103 t112
  have p6279 : (f 47 → f 103 → f 111 → f 112 → False):= fun t47 t103 t111 t112 => upper 111 47 103 112 (by decide) t111 t47 t103 t112
  have p6280 : (f 79 → f 111 → f 112 → f 127 → False):= fun t79 t111 t112 t127 => upper 111 79 112 127 (by decide) t111 t79 t112 t127
  have p6281 : (f 47 → f 111 → f 112 → f 127 → False):= fun t47 t111 t112 t127 => upper 111 47 112 127 (by decide) t111 t47 t112 t127
  have p6284 : (f 107 → f 109 → f 111 → f 127 → False):= fun t107 t109 t111 t127 => upper 111 107 109 127 (by decide) t111 t107 t109 t127
  have p6293 : (f 103 → f 107 → f 111 → f 127 → False):= fun t103 t107 t111 t127 => upper 111 103 107 127 (by decide) t111 t103 t107 t127
  have p6296 : (f 79 → f 107 → f 111 → f 127 → False):= fun t79 t107 t111 t127 => upper 111 79 107 127 (by decide) t111 t79 t107 t127
  have p6297 : (f 47 → f 107 → f 111 → f 127 → False):= fun t47 t107 t111 t127 => upper 111 47 107 127 (by decide) t111 t47 t107 t127
  have p6315 : (f 48 → f 110 → f 111 → f 112 → False):= fun t48 t110 t111 t112 => upper 112 48 110 111 (by decide) t112 t48 t110 t111
  have p6318 : (f 80 → f 108 → f 111 → f 112 → False):= fun t80 t108 t111 t112 => upper 112 80 108 111 (by decide) t112 t80 t108 t111
  have p6319 : (f 48 → f 108 → f 111 → f 112 → False):= fun t48 t108 t111 t112 => upper 112 48 108 111 (by decide) t112 t48 t108 t111
  have p6332 : (f 48 → f 104 → f 110 → f 112 → False):= fun t48 t104 t110 t112 => upper 112 48 104 110 (by decide) t112 t48 t104 t110
  have p6334 : (f 48 → f 110 → f 112 → f 128 → False):= fun t48 t110 t112 t128 => upper 112 48 110 128 (by decide) t112 t48 t110 t128
  have p6335 : (f 48 → f 80 → f 110 → f 112 → False):= fun t48 t80 t110 t112 => upper 112 48 80 110 (by decide) t112 t48 t80 t110
  have p6346 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → f 112 → ¬f 128 → False):= fun n48 n80 n104 n108 n110 n112 n128 => sideFive 47 15 39 43 45 63 46 (by decide +kernel) n112 n48 n80 n104 n108 n110 n128
  have p6347 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 111 → f 112 → ¬f 128 → False):= fun n48 n80 n104 n108 n111 n112 n128 => sideFive 47 15 39 43 46 63 45 (by decide +kernel) n112 n48 n80 n104 n108 n111 n128
  have p6348 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False):= fun n48 n80 n104 n110 n111 n112 n128 => sideFive 47 15 39 45 46 63 43 (by decide +kernel) n112 n48 n80 n104 n110 n111 n128
  have p6352 : (¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False):= by
    intro n80 n104 n108 n110 n111 n112 n128
    have r:= n112
    change ∃ i, (z i).2.val=47 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩:= r
    have diff : (z i).1 ≠ (z 0).1:= by intro eq; simp [eq] at si
    have l : i ≠ 0:= by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51:= by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (47 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (47 ^^^ q.val) = true →
            q.val=15 ∨ q.val=39 ∨ q.val=43 ∨ q.val=45 ∨ q.val=46 ∨ q.val=63:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n80 ⟨j,t,sj⟩).elim
        · exact (n104 ⟨j,t,sj⟩).elim
        · exact (n108 ⟨j,t,sj⟩).elim
        · exact (n110 ⟨j,t,sj⟩).elim
        · exact (n111 ⟨j,t,sj⟩).elim
        · exact (n128 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1:= by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p6366 : (f 97 → f 114 → False):= fun t97 t114 => upper 113 49 97 114 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t114
  have p6376 : (f 97 → f 115 → False):= fun t97 t115 => upper 113 49 97 115 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t115
  have p6382 : (f 97 → f 117 → False):= fun t97 t117 => upper 113 49 97 117 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t117
  have p6385 : (f 97 → f 121 → False):= fun t97 t121 => upper 113 49 97 121 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t121
  have p6516 : (f 100 → f 116 → f 120 → f 124 → False):= fun t100 t116 t120 t124 => upper 116 100 120 124 (by decide) t116 t100 t120 t124
  have p6517 : (f 84 → f 116 → f 120 → f 124 → False):= fun t84 t116 t120 t124 => upper 116 84 120 124 (by decide) t116 t84 t120 t124
  have p6518 : (f 52 → f 116 → f 120 → f 124 → False):= fun t52 t116 t120 t124 => upper 116 52 120 124 (by decide) t116 t52 t120 t124
  have p6519 : (f 84 → f 100 → f 116 → f 120 → False):= fun t84 t100 t116 t120 => upper 116 84 100 120 (by decide) t116 t84 t100 t120
  have p6520 : (f 52 → f 100 → f 116 → f 120 → False):= fun t52 t100 t116 t120 => upper 116 52 100 120 (by decide) t116 t52 t100 t120
  have p6521 : (f 52 → f 84 → f 116 → f 120 → False):= fun t52 t84 t116 t120 => upper 116 52 84 120 (by decide) t116 t52 t84 t120
  have p6528 : (¬f 52 → ¬f 84 → ¬f 100 → ¬f 114 → ¬f 115 → f 116 → ¬f 124 → False):= fun n52 n84 n100 n114 n115 n116 n124 => sideFive 51 19 35 49 50 59 55 (by decide +kernel) n116 n52 n84 n100 n114 n115 n124
  have p6598 : (f 102 → f 118 → f 120 → f 126 → False):= fun t102 t118 t120 t126 => upper 118 102 120 126 (by decide) t118 t102 t120 t126
  have p6600 : (f 54 → f 118 → f 120 → f 126 → False):= fun t54 t118 t120 t126 => upper 118 54 120 126 (by decide) t118 t54 t120 t126
  have p6615 : (¬f 54 → ¬f 86 → ¬f 102 → ¬f 114 → ¬f 117 → f 118 → ¬f 126 → False):= fun n54 n86 n102 n114 n117 n118 n126 => sideFive 53 21 37 49 52 61 55 (by decide +kernel) n118 n54 n86 n102 n114 n117 n126
  have p6621 : (f 118 → f 120 → f 126 → f 128 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=53 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=55 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=61 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=63 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p6631 : (f 103 → f 119 → f 120 → f 127 → False):= fun t103 t119 t120 t127 => upper 119 103 120 127 (by decide) t119 t103 t120 t127
  have p6632 : (f 87 → f 119 → f 120 → f 127 → False):= fun t87 t119 t120 t127 => upper 119 87 120 127 (by decide) t119 t87 t120 t127
  have p6633 : (f 55 → f 119 → f 120 → f 127 → False):= fun t55 t119 t120 t127 => upper 119 55 120 127 (by decide) t119 t55 t120 t127
  have p6634 : (f 87 → f 103 → f 119 → f 120 → False):= fun t87 t103 t119 t120 => upper 119 87 103 120 (by decide) t119 t87 t103 t120
  have p6635 : (f 55 → f 103 → f 119 → f 120 → False):= fun t55 t103 t119 t120 => upper 119 55 103 120 (by decide) t119 t55 t103 t120
  have p6636 : (f 55 → f 87 → f 119 → f 120 → False):= fun t55 t87 t119 t120 => upper 119 55 87 120 (by decide) t119 t55 t87 t120
  have p6664 : (f 119 → f 120 → f 127 → f 128 → False):= by
    intro h0 h1 h2 h3
    change ∃ i, (z i).2.val=54 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h0
    obtain ⟨i0,e0,s0⟩:= h0
    change ∃ i, (z i).2.val=55 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h1
    obtain ⟨i1,e1,s1⟩:= h1
    change ∃ i, (z i).2.val=62 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h2
    obtain ⟨i2,e2,s2⟩:= h2
    change ∃ i, (z i).2.val=63 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at h3
    obtain ⟨i3,e3,s3⟩:= h3
    have t01:= (edge i0 i1).mp (by
      left; constructor
      · revert s0 s1; cases (z i0).1 <;> cases (z i1).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e1]; decide)
    have t23:= (edge i2 i3).mp (by
      left; constructor
      · revert s2 s3; cases (z i2).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e2,e3]; decide)
    have t02:= (edge i0 i2).mp (by
      left; constructor
      · revert s0 s2; cases (z i0).1 <;> cases (z i2).1 <;> cases (z 0).1 <;> decide
      · rw [e0,e2]; decide)
    have t13:= (edge i1 i3).mp (by
      left; constructor
      · revert s1 s3; cases (z i1).1 <;> cases (z i3).1 <;> cases (z 0).1 <;> decide
      · rw [e1,e3]; decide)
    have d1 : i0 ≠ i3:= by intro eq; subst i3; omega
    have d2 : i1 ≠ i2:= by intro eq; subst i2; omega
    omega
  have p6665 : (f 116 → f 118 → f 119 → f 120 → False):= fun t116 t118 t119 t120 => upper 120 116 118 119 (by decide) t120 t116 t118 t119
  have p6700 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 118 → f 120 → ¬f 128 → False):= fun n56 n88 n104 n116 n118 n120 n128 => sideFive 55 23 39 51 53 63 54 (by decide +kernel) n120 n56 n88 n104 n116 n118 n128
  have p6701 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 119 → f 120 → ¬f 128 → False):= fun n56 n88 n104 n116 n119 n120 n128 => sideFive 55 23 39 51 54 63 53 (by decide +kernel) n120 n56 n88 n104 n116 n119 n128
  have p6702 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 118 → ¬f 119 → f 120 → ¬f 128 → False):= fun n56 n88 n104 n118 n119 n120 n128 => sideFive 55 23 39 53 54 63 51 (by decide +kernel) n120 n56 n88 n104 n118 n119 n128
  have p6703 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 118 → ¬f 119 → f 120 → False):= fun n56 n88 n104 n116 n118 n119 n120 => sideFive 55 23 39 51 53 54 63 (by decide +kernel) n120 n56 n88 n104 n116 n118 n119
  have p6704 : (¬f 56 → ¬f 88 → ¬f 116 → ¬f 118 → ¬f 119 → f 120 → ¬f 128 → False):= fun n56 n88 n116 n118 n119 n120 n128 => sideFive 55 23 51 53 54 63 39 (by decide +kernel) n120 n56 n88 n116 n118 n119 n128
  have p6768 : (f 106 → f 122 → f 124 → f 126 → False):= fun t106 t122 t124 t126 => upper 122 106 124 126 (by decide) t122 t106 t124 t126
  have p6780 : (f 90 → f 106 → f 122 → f 126 → False):= fun t90 t106 t122 t126 => upper 122 90 106 126 (by decide) t122 t90 t106 t126
  have p6781 : (f 58 → f 106 → f 122 → f 126 → False):= fun t58 t106 t122 t126 => upper 122 58 106 126 (by decide) t122 t58 t106 t126
  have p6786 : (f 58 → f 90 → f 106 → f 122 → False):= fun t58 t90 t106 t122 => upper 122 58 90 106 (by decide) t122 t58 t90 t106
  have p6791 : (¬f 58 → ¬f 90 → ¬f 114 → ¬f 121 → f 122 → ¬f 124 → ¬f 126 → False):= fun n58 n90 n114 n121 n122 n124 n126 => sideFive 57 25 49 56 59 61 41 (by decide +kernel) n122 n58 n90 n114 n121 n124 n126
  have p6801 : (f 107 → f 123 → f 124 → f 127 → False):= fun t107 t123 t124 t127 => upper 123 107 124 127 (by decide) t123 t107 t124 t127
  have p6807 : (f 91 → f 107 → f 123 → f 124 → False):= fun t91 t107 t123 t124 => upper 123 91 107 124 (by decide) t123 t91 t107 t124
  have p6808 : (f 59 → f 107 → f 123 → f 124 → False):= fun t59 t107 t123 t124 => upper 123 59 107 124 (by decide) t123 t59 t107 t124
  have p6823 : (f 91 → f 107 → f 123 → f 127 → False):= fun t91 t107 t123 t127 => upper 123 91 107 127 (by decide) t123 t91 t107 t127
  have p6824 : (f 59 → f 107 → f 123 → f 127 → False):= fun t59 t107 t123 t127 => upper 123 59 107 127 (by decide) t123 t59 t107 t127
  have p6832 : (¬f 59 → ¬f 91 → ¬f 107 → ¬f 115 → ¬f 121 → f 123 → ¬f 124 → False):= fun n59 n91 n107 n115 n121 n123 n124 => sideFive 58 26 42 50 56 59 62 (by decide +kernel) n123 n59 n91 n107 n115 n121 n124
  have p6834 : (¬f 59 → ¬f 91 → ¬f 115 → ¬f 121 → f 123 → ¬f 124 → ¬f 127 → False):= fun n59 n91 n115 n121 n123 n124 n127 => sideFive 58 26 50 56 59 62 42 (by decide +kernel) n123 n59 n91 n115 n121 n124 n127
  have p6841 : (f 92 → f 122 → f 123 → f 124 → False):= fun t92 t122 t123 t124 => upper 124 92 122 123 (by decide) t124 t92 t122 t123
  have p6842 : (f 60 → f 122 → f 123 → f 124 → False):= fun t60 t122 t123 t124 => upper 124 60 122 123 (by decide) t124 t60 t122 t123
  have p6852 : (f 60 → f 92 → f 123 → f 124 → False):= fun t60 t92 t123 t124 => upper 124 60 92 123 (by decide) t124 t60 t92 t123
  have p6856 : (f 60 → f 122 → f 124 → f 128 → False):= fun t60 t122 t124 t128 => upper 124 60 122 128 (by decide) t124 t60 t122 t128
  have p6858 : (f 92 → f 116 → f 122 → f 124 → False):= fun t92 t116 t122 t124 => upper 124 92 116 122 (by decide) t124 t92 t116 t122
  have p6862 : (f 60 → f 92 → f 122 → f 124 → False):= fun t60 t92 t122 t124 => upper 124 60 92 122 (by decide) t124 t60 t92 t122
  have p6878 : (¬f 60 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n108 n116 n122 n123 n124 n128 => sideFive 59 43 51 57 58 63 27 (by decide +kernel) n124 n60 n108 n116 n122 n123 n128
  have p6882 : (f 109 → f 125 → f 126 → f 127 → False):= fun t109 t125 t126 t127 => upper 125 109 126 127 (by decide) t125 t109 t126 t127
  have p6916 : (¬f 61 → ¬f 93 → ¬f 109 → ¬f 117 → ¬f 121 → f 125 → ¬f 126 → False):= fun n61 n93 n109 n117 n121 n125 n126 => sideFive 60 28 44 52 56 61 62 (by decide +kernel) n125 n61 n93 n109 n117 n121 n126
  have p6928 : (f 118 → f 122 → f 125 → f 126 → False):= fun t118 t122 t125 t126 => upper 126 118 122 125 (by decide) t126 t118 t122 t125
  have p6930 : (f 94 → f 122 → f 125 → f 126 → False):= fun t94 t122 t125 t126 => upper 126 94 122 125 (by decide) t126 t94 t122 t125
  have p6932 : (f 110 → f 118 → f 125 → f 126 → False):= fun t110 t118 t125 t126 => upper 126 110 118 125 (by decide) t126 t110 t118 t125
  have p6935 : (f 94 → f 110 → f 125 → f 126 → False):= fun t94 t110 t125 t126 => upper 126 94 110 125 (by decide) t126 t94 t110 t125
  have p6949 : (f 94 → f 118 → f 122 → f 126 → False):= fun t94 t118 t122 t126 => upper 126 94 118 122 (by decide) t126 t94 t118 t122
  have p6954 : (f 94 → f 110 → f 118 → f 126 → False):= fun t94 t110 t118 t126 => upper 126 94 110 118 (by decide) t126 t94 t110 t118
  have p6955 : (f 62 → f 110 → f 118 → f 126 → False):= fun t62 t110 t118 t126 => upper 126 62 110 118 (by decide) t126 t62 t110 t118
  have p6956 : (f 62 → f 94 → f 118 → f 126 → False):= fun t62 t94 t118 t126 => upper 126 62 94 118 (by decide) t126 t62 t94 t118
  have p6991 : (f 95 → f 119 → f 123 → f 127 → False):= fun t95 t119 t123 t127 => upper 127 95 119 123 (by decide) t127 t95 t119 t123
  have p6992 : (f 63 → f 119 → f 123 → f 127 → False):= fun t63 t119 t123 t127 => upper 127 63 119 123 (by decide) t127 t63 t119 t123
  have p6996 : (f 95 → f 111 → f 119 → f 127 → False):= fun t95 t111 t119 t127 => upper 127 95 111 119 (by decide) t127 t95 t111 t119
  have p6997 : (f 63 → f 111 → f 119 → f 127 → False):= fun t63 t111 t119 t127 => upper 127 63 111 119 (by decide) t127 t63 t111 t119
  have p6998 : (f 63 → f 95 → f 119 → f 127 → False):= fun t63 t95 t119 t127 => upper 127 63 95 119 (by decide) t127 t63 t95 t119
  have p6999 : (f 63 → f 95 → f 111 → f 127 → False):= fun t63 t95 t111 t127 => upper 127 63 95 111 (by decide) t127 t63 t95 t111
  have p7001 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 119 → ¬f 123 → f 127 → ¬f 128 → False):= fun n63 n95 n111 n119 n123 n127 n128 => sideFive 62 30 46 54 58 63 60 (by decide +kernel) n127 n63 n95 n111 n119 n123 n128
  have p7002 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 119 → ¬f 125 → f 127 → ¬f 128 → False):= fun n63 n95 n111 n119 n125 n127 n128 => sideFive 62 30 46 54 60 63 58 (by decide +kernel) n127 n63 n95 n111 n119 n125 n128
  have p7003 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 123 → ¬f 125 → f 127 → ¬f 128 → False):= fun n63 n95 n111 n123 n125 n127 n128 => sideFive 62 30 46 58 60 63 54 (by decide +kernel) n127 n63 n95 n111 n123 n125 n128
  have p7004 : (¬f 63 → ¬f 95 → ¬f 119 → ¬f 123 → ¬f 125 → f 127 → ¬f 128 → False):= fun n63 n95 n119 n123 n125 n127 n128 => sideFive 62 30 54 58 60 63 46 (by decide +kernel) n127 n63 n95 n119 n123 n125 n128
  have p7008 : (f 120 → f 126 → f 127 → f 128 → False):= fun t120 t126 t127 t128 => upper 128 120 126 127 (by decide) t128 t120 t126 t127
  have p7009 : (f 112 → f 126 → f 127 → f 128 → False):= fun t112 t126 t127 t128 => upper 128 112 126 127 (by decide) t128 t112 t126 t127
  have p7014 : (f 96 → f 124 → f 127 → f 128 → False):= fun t96 t124 t127 t128 => upper 128 96 124 127 (by decide) t128 t96 t124 t127
  have p7016 : (f 112 → f 120 → f 127 → f 128 → False):= fun t112 t120 t127 t128 => upper 128 112 120 127 (by decide) t128 t112 t120 t127
  have p7017 : (f 96 → f 120 → f 127 → f 128 → False):= fun t96 t120 t127 t128 => upper 128 96 120 127 (by decide) t128 t96 t120 t127
  have p7018 : (f 64 → f 120 → f 127 → f 128 → False):= fun t64 t120 t127 t128 => upper 128 64 120 127 (by decide) t128 t64 t120 t127
  have p7019 : (f 96 → f 112 → f 127 → f 128 → False):= fun t96 t112 t127 t128 => upper 128 96 112 127 (by decide) t128 t96 t112 t127
  have p7026 : (f 112 → f 120 → f 126 → f 128 → False):= fun t112 t120 t126 t128 => upper 128 112 120 126 (by decide) t128 t112 t120 t126
  have p7027 : (f 96 → f 120 → f 126 → f 128 → False):= fun t96 t120 t126 t128 => upper 128 96 120 126 (by decide) t128 t96 t120 t126
  have p7032 : (f 112 → f 120 → f 124 → f 128 → False):= fun t112 t120 t124 t128 => upper 128 112 120 124 (by decide) t128 t112 t120 t124
  have p7035 : (f 96 → f 112 → f 124 → f 128 → False):= fun t96 t112 t124 t128 => upper 128 96 112 124 (by decide) t128 t96 t112 t124
  have p7036 : (f 64 → f 112 → f 124 → f 128 → False):= fun t64 t112 t124 t128 => upper 128 64 112 124 (by decide) t128 t64 t112 t124
  have p7038 : (f 96 → f 112 → f 120 → f 128 → False):= fun t96 t112 t120 t128 => upper 128 96 112 120 (by decide) t128 t96 t112 t120
  have p7039 : (f 64 → f 112 → f 120 → f 128 → False):= fun t64 t112 t120 t128 => upper 128 64 112 120 (by decide) t128 t64 t112 t120
  have p7040 : (f 64 → f 96 → f 120 → f 128 → False):= fun t64 t96 t120 t128 => upper 128 64 96 120 (by decide) t128 t64 t96 t120
  have p7073 : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
    intro n9 n10 n11 n17 n18 n19 n20 n21 n22 n24 n25 n26 n27 n29 n30 n31 n33 n34 n35 n36 n37 n38 n40 n41 n43 n45 n46 n47 n51 n53 n54 n55 n57 n58 n59 n60 n61 n62 n63
    apply extras 42 (by decide)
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
    · exact (ne rfl).elim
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
  have p7076 : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
    intro n9 n10 n11 n17 n18 n19 n20 n21 n22 n24 n25 n26 n27 n29 n30 n31 n33 n34 n35 n36 n37 n38 n40 n41 n42 n43 n45 n47 n51 n53 n54 n55 n57 n58 n59 n60 n61 n62 n63
    apply extras 46 (by decide)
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
    · exact n45
    · exact (ne rfl).elim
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
  have p7089 : (¬f 10 → f 202 → False):= by
    intro n q
    exact n (cross0 9 (by decide) q)
  have p7092 : (¬f 75 → f 203 → False):= by
    intro n q
    exact n (cross1 10 (by decide) q)
  have p7094 : (¬f 76 → f 204 → False):= by
    intro n q
    exact n (cross1 11 (by decide) q)
  have p7096 : (¬f 82 → f 210 → False):= by
    intro n q
    exact n (cross1 17 (by decide) q)
  have p7098 : (¬f 83 → f 211 → False):= by
    intro n q
    exact n (cross1 18 (by decide) q)
  have p7099 : (¬f 20 → f 212 → False):= by
    intro n q
    exact n (cross0 19 (by decide) q)
  have p7102 : (¬f 85 → f 213 → False):= by
    intro n q
    exact n (cross1 20 (by decide) q)
  have p7104 : (¬f 86 → f 214 → False):= by
    intro n q
    exact n (cross1 21 (by decide) q)
  have p7106 : (¬f 87 → f 215 → False):= by
    intro n q
    exact n (cross1 22 (by decide) q)
  have p7108 : (¬f 89 → f 217 → False):= by
    intro n q
    exact n (cross1 24 (by decide) q)
  have p7110 : (¬f 90 → f 218 → False):= by
    intro n q
    exact n (cross1 25 (by decide) q)
  have p7112 : (¬f 91 → f 219 → False):= by
    intro n q
    exact n (cross1 26 (by decide) q)
  have p7113 : (¬f 28 → f 220 → False):= by
    intro n q
    exact n (cross0 27 (by decide) q)
  have p7115 : (¬f 30 → f 222 → False):= by
    intro n q
    exact n (cross0 29 (by decide) q)
  have p7118 : (¬f 95 → f 223 → False):= by
    intro n q
    exact n (cross1 30 (by decide) q)
  have p7119 : (¬f 32 → f 224 → False):= by
    intro n q
    exact n (cross0 31 (by decide) q)
  have p7122 : (¬f 98 → f 226 → False):= by
    intro n q
    exact n (cross1 33 (by decide) q)
  have p7124 : (¬f 99 → f 227 → False):= by
    intro n q
    exact n (cross1 34 (by decide) q)
  have p7126 : (¬f 100 → f 228 → False):= by
    intro n q
    exact n (cross1 35 (by decide) q)
  have p7128 : (¬f 101 → f 229 → False):= by
    intro n q
    exact n (cross1 36 (by decide) q)
  have p7129 : (¬f 38 → f 230 → False):= by
    intro n q
    exact n (cross0 37 (by decide) q)
  have p7132 : (¬f 103 → f 231 → False):= by
    intro n q
    exact n (cross1 38 (by decide) q)
  have p7134 : (¬f 105 → f 233 → False):= by
    intro n q
    exact n (cross1 40 (by decide) q)
  have p7136 : (¬f 106 → f 234 → False):= by
    intro n q
    exact n (cross1 41 (by decide) q)
  have p7138 : (¬f 107 → f 235 → False):= by
    intro n q
    exact n (cross1 42 (by decide) q)
  have p7139 : (¬f 44 → f 236 → False):= by
    intro n q
    exact n (cross0 43 (by decide) q)
  have p7141 : (¬f 46 → f 238 → False):= by
    intro n q
    exact n (cross0 45 (by decide) q)
  have p7144 : (¬f 111 → f 239 → False):= by
    intro n q
    exact n (cross1 46 (by decide) q)
  have p7145 : (¬f 48 → f 240 → False):= by
    intro n q
    exact n (cross0 47 (by decide) q)
  have p7148 : (¬f 116 → f 244 → False):= by
    intro n q
    exact n (cross1 51 (by decide) q)
  have p7149 : (¬f 54 → f 246 → False):= by
    intro n q
    exact n (cross0 53 (by decide) q)
  have p7151 : (¬f 55 → f 247 → False):= by
    intro n q
    exact n (cross0 54 (by decide) q)
  have p7153 : (¬f 56 → f 248 → False):= by
    intro n q
    exact n (cross0 55 (by decide) q)
  have p7155 : (¬f 58 → f 250 → False):= by
    intro n q
    exact n (cross0 57 (by decide) q)
  have p7157 : (¬f 59 → f 251 → False):= by
    intro n q
    exact n (cross0 58 (by decide) q)
  have p7160 : (¬f 124 → f 252 → False):= by
    intro n q
    exact n (cross1 59 (by decide) q)
  have p7162 : (¬f 125 → f 253 → False):= by
    intro n q
    exact n (cross1 60 (by decide) q)
  have p7164 : (¬f 126 → f 254 → False):= by
    intro n q
    exact n (cross1 61 (by decide) q)
  have p7165 : (¬f 63 → f 255 → False):= by
    intro n q
    exact n (cross0 62 (by decide) q)
  have p7168 : (¬f 128 → f 256 → False):= by
    intro n q
    exact n (cross1 63 (by decide) q)
  have p8889 : (f 12 → f 27 → f 48 → f 76 → f 91 → f 112 → False):= triple 11 26 47 (by decide +kernel)
  have p8998 : (f 12 → f 32 → f 60 → f 76 → f 96 → f 124 → False):= triple 11 31 59 (by decide +kernel)
  have p9162 : (f 12 → f 43 → f 48 → f 76 → f 107 → f 112 → False):= triple 11 42 47 (by decide +kernel)
  have p9208 : (f 12 → f 47 → f 60 → f 76 → f 111 → f 124 → False):= triple 11 46 59 (by decide +kernel)
  have p9219 : (f 12 → f 48 → f 60 → f 76 → f 112 → f 124 → False):= triple 11 47 59 (by decide +kernel)
  have p9222 : (f 12 → f 48 → f 63 → f 76 → f 112 → f 127 → False):= triple 11 47 62 (by decide +kernel)
  have p13492 : (f 27 → f 32 → f 60 → f 91 → f 96 → f 124 → False):= triple 26 31 59 (by decide +kernel)
  have p13656 : (f 27 → f 43 → f 48 → f 91 → f 107 → f 112 → False):= triple 26 42 47 (by decide +kernel)
  have p13713 : (f 27 → f 48 → f 60 → f 91 → f 112 → f 124 → False):= triple 26 47 59 (by decide +kernel)
  have p14803 : (f 32 → f 36 → f 48 → f 96 → f 100 → f 112 → False):= triple 31 35 47 (by decide +kernel)
  have p14915 : (f 32 → f 43 → f 60 → f 96 → f 107 → f 124 → False):= triple 31 42 59 (by decide +kernel)
  have p15661 : (f 36 → f 48 → f 62 → f 100 → f 112 → f 126 → False):= triple 35 47 61 (by decide +kernel)
  have p15662 : (f 36 → f 48 → f 63 → f 100 → f 112 → f 127 → False):= triple 35 47 62 (by decide +kernel)
  have p16534 : (f 43 → f 48 → f 60 → f 107 → f 112 → f 124 → False):= triple 42 47 59 (by decide +kernel)
  have p16535 : (f 43 → f 48 → f 61 → f 107 → f 112 → f 125 → False):= triple 42 47 60 (by decide +kernel)
  have p17074 : (f 5 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 4 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17076 : (f 69 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 4 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17139 : (f 9 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 8 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17141 : (f 73 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 8 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17171 : (¬f 12 → ¬f 76 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 11 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 11 (by decide) lo hi)
  have p17195 : (f 17 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 16 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17197 : (f 81 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 16 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17224 : (¬f 20 → ¬f 84 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 19 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 19 (by decide) lo hi)
  have p17225 : (¬f 20 → ¬f 36 → ¬f 84 → ¬f 100 → False):= pair 19 35 (by decide +kernel)
  have p17232 : (¬f 20 → ¬f 60 → ¬f 84 → ¬f 124 → False):= pair 19 59 (by decide +kernel)
  have p17240 : (¬f 22 → ¬f 86 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 21 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 21 (by decide) lo hi)
  have p17255 : (¬f 23 → ¬f 87 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 22 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 22 (by decide) lo hi)
  have p17269 : (¬f 26 → ¬f 90 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have p17282 : (¬f 27 → ¬f 91 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 26 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 26 (by decide) lo hi)
  have p17306 : (¬f 36 → f 97 → ¬f 100 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 35 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 35 (by decide) lo hi)
  have p17308 : (¬f 38 → f 97 → ¬f 102 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 37 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 37 (by decide) lo hi)
  have p17310 : (¬f 39 → f 97 → ¬f 103 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 38 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 38 (by decide) lo hi)
  have p17312 : (¬f 42 → f 97 → ¬f 106 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have p17314 : (¬f 43 → f 97 → ¬f 107 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 42 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 42 (by decide) lo hi)
  have p17316 : (¬f 48 → f 97 → ¬f 112 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 47 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 47 (by decide) lo hi)
  have p17318 : (¬f 56 → f 97 → ¬f 120 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 55 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 55 (by decide) lo hi)
  have p17320 : (¬f 60 → f 97 → ¬f 124 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 59 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 59 (by decide) lo hi)
  have p17324 : (¬f 63 → f 97 → ¬f 127 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 62 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 62 (by decide) lo hi)
  have p17328 : (¬f 36 → ¬f 43 → ¬f 100 → ¬f 107 → False):= pair 35 42 (by decide +kernel)
  have p17331 : (¬f 36 → ¬f 60 → ¬f 100 → ¬f 124 → False):= pair 35 59 (by decide +kernel)
  have p17335 : (¬f 38 → ¬f 42 → ¬f 102 → ¬f 106 → False):= pair 37 41 (by decide +kernel)
  have p17343 : (¬f 39 → ¬f 43 → ¬f 103 → ¬f 107 → False):= pair 38 42 (by decide +kernel)
  have p18043 : (¬f 2 → ¬f 66 → ¬(1 ∉ w) → False):= fun a b n => n (absent 1 (by decide) a b)
  have p18045 : (1 ∉ w) → ¬c 1 1 → False:= fun u h => h (advance 0 0 (by decide) u (Nat.zero_le _))
  have p18064 : (¬f 3 → ¬f 67 → ¬(2 ∉ w) → False):= fun a b n => n (absent 2 (by decide) a b)
  have p18068 : ((2 ∉ w) → c 1 1 → ¬c 2 2 → False):= fun m u h => h (advance 1 1 (by decide) m u)
  have p18085 : (¬f 5 → ¬f 69 → ¬(4 ∉ w) → False):= fun a b n => n (absent 4 (by decide) a b)
  have p18091 : ((4 ∉ w) → c 2 2 → ¬c 3 3 → False):= fun m u h => h (advance 2 2 (by decide) m u)
  have p18111 : (c 3 3 → ¬c 4 3 → False):= fun u h => h (stay 3 3 (by decide) u)
  have p18127 : (¬f 9 → ¬f 73 → ¬(8 ∉ w) → False):= fun a b n => n (absent 8 (by decide) a b)
  have p18135 : ((8 ∉ w) → c 4 3 → ¬c 5 4 → False):= fun m u h => h (advance 4 3 (by decide) m u)
  have p18155 : (c 5 4 → ¬c 6 4 → False):= fun u h => h (stay 5 4 (by decide) u)
  have p18169 : (¬f 14 → ¬f 78 → ¬(13 ∉ w) → False):= fun a b n => n (absent 13 (by decide) a b)
  have p18176 : (c 6 4 → ¬c 7 4 → False):= fun u h => h (stay 6 4 (by decide) u)
  have p18179 : ((13 ∉ w) → c 6 4 → ¬c 7 5 → False):= fun m u h => h (advance 6 4 (by decide) m u)
  have p18190 : (¬f 15 → ¬f 79 → ¬(14 ∉ w) → False):= fun a b n => n (absent 14 (by decide) a b)
  have p18200 : ((14 ∉ w) → c 7 4 → ¬c 8 5 → False):= fun m u h => h (advance 7 4 (by decide) m u)
  have p18202 : ((14 ∉ w) → c 7 5 → ¬c 8 6 → False):= fun m u h => h (advance 7 5 (by decide) m u)
  have p18211 : (¬f 17 → ¬f 81 → ¬(16 ∉ w) → False):= fun a b n => n (absent 16 (by decide) a b)
  have p18223 : ((16 ∉ w) → c 8 5 → ¬c 9 6 → False):= fun m u h => h (advance 8 5 (by decide) m u)
  have p18225 : ((16 ∉ w) → c 8 6 → ¬c 9 7 → False):= fun m u h => h (advance 8 6 (by decide) m u)
  have p18243 : (c 9 6 → ¬c 10 6 → False):= fun u h => h (stay 9 6 (by decide) u)
  have p18245 : (c 9 7 → ¬c 10 7 → False):= fun u h => h (stay 9 7 (by decide) u)
  have p18264 : (c 10 6 → ¬c 11 6 → False):= fun u h => h (stay 10 6 (by decide) u)
  have p18266 : (c 10 7 → ¬c 11 7 → False):= fun u h => h (stay 10 7 (by decide) u)
  have p18285 : (c 11 6 → ¬c 12 6 → False):= fun u h => h (stay 11 6 (by decide) u)
  have p18287 : (c 11 7 → ¬c 12 7 → False):= fun u h => h (stay 11 7 (by decide) u)
  have p18306 : (c 12 6 → ¬c 13 6 → False):= fun u h => h (stay 12 6 (by decide) u)
  have p18308 : (c 12 7 → ¬c 13 7 → False):= fun u h => h (stay 12 7 (by decide) u)
  have p18327 : (c 13 6 → ¬c 14 6 → False):= fun u h => h (stay 13 6 (by decide) u)
  have p18329 : (c 13 7 → ¬c 14 7 → False):= fun u h => h (stay 13 7 (by decide) u)
  have p18348 : (c 14 6 → ¬c 15 6 → False):= fun u h => h (stay 14 6 (by decide) u)
  have p18350 : (c 14 7 → ¬c 15 7 → False):= fun u h => h (stay 14 7 (by decide) u)
  have p18369 : (c 15 6 → ¬c 16 6 → False):= fun u h => h (stay 15 6 (by decide) u)
  have p18371 : (c 15 7 → ¬c 16 7 → False):= fun u h => h (stay 15 7 (by decide) u)
  have p18390 : (c 16 6 → ¬c 17 6 → False):= fun u h => h (stay 16 6 (by decide) u)
  have p18392 : (c 16 7 → ¬c 17 7 → False):= fun u h => h (stay 16 7 (by decide) u)
  have p18411 : (c 17 6 → ¬c 18 6 → False):= fun u h => h (stay 17 6 (by decide) u)
  have p18413 : (c 17 7 → ¬c 18 7 → False):= fun u h => h (stay 17 7 (by decide) u)
  have p18432 : (c 18 6 → ¬c 19 6 → False):= fun u h => h (stay 18 6 (by decide) u)
  have p18434 : (c 18 7 → ¬c 19 7 → False):= fun u h => h (stay 18 7 (by decide) u)
  have p18453 : (c 19 6 → ¬c 20 6 → False):= fun u h => h (stay 19 6 (by decide) u)
  have p18455 : (c 19 7 → ¬c 20 7 → False):= fun u h => h (stay 19 7 (by decide) u)
  have p18474 : (c 20 6 → ¬c 21 6 → False):= fun u h => h (stay 20 6 (by decide) u)
  have p18476 : (c 20 7 → ¬c 21 7 → False):= fun u h => h (stay 20 7 (by decide) u)
  have p18495 : (c 21 6 → ¬c 22 6 → False):= fun u h => h (stay 21 6 (by decide) u)
  have p18497 : (c 21 7 → ¬c 22 7 → False):= fun u h => h (stay 21 7 (by decide) u)
  have p18505 : (¬f 45 → ¬f 109 → ¬(44 ∉ w) → False):= fun a b n => n (absent 44 (by decide) a b)
  have p18518 : (c 22 7 → ¬c 23 7 → False):= fun u h => h (stay 22 7 (by decide) u)
  have p18519 : ((44 ∉ w) → c 22 6 → ¬c 23 7 → False):= fun m u h => h (advance 22 6 (by decide) m u)
  have p18539 : (c 23 7 → ¬c 24 7 → False):= fun u h => h (stay 23 7 (by decide) u)
  have p18547 : (¬f 50 → ¬f 114 → ¬(49 ∉ w) → False):= fun a b n => n (absent 49 (by decide) a b)
  have p18560 : (c 24 7 → ¬c 25 7 → False):= fun u h => h (stay 24 7 (by decide) u)
  have p18563 : ((49 ∉ w) → c 24 7 → ¬c 25 8 → False):= fun m u h => h (advance 24 7 (by decide) m u)
  have p18568 : (¬f 51 → ¬f 115 → ¬(50 ∉ w) → False):= fun a b n => n (absent 50 (by decide) a b)
  have p18583 : (c 25 8 → ¬c 26 8 → False):= fun u h => h (stay 25 8 (by decide) u)
  have p18584 : ((50 ∉ w) → c 25 7 → ¬c 26 8 → False):= fun m u h => h (advance 25 7 (by decide) m u)
  have p18586 : ((50 ∉ w) → c 25 8 → ¬c 26 9 → False):= fun m u h => h (advance 25 8 (by decide) m u)
  have p18589 : (¬f 53 → ¬f 117 → ¬(52 ∉ w) → False):= fun a b n => n (absent 52 (by decide) a b)
  have p18606 : (c 26 9 → ¬c 27 9 → False):= fun u h => h (stay 26 9 (by decide) u)
  have p18607 : ((52 ∉ w) → c 26 8 → ¬c 27 9 → False):= fun m u h => h (advance 26 8 (by decide) m u)
  have p18609 : ((52 ∉ w) → c 26 9 → ¬c 27 10 → False):= fun m u h => h (advance 26 9 (by decide) m u)
  have p18627 : (c 27 9 → ¬c 28 9 → False):= fun u h => h (stay 27 9 (by decide) u)
  have p18629 : (c 27 10 → ¬c 28 10 → False):= fun u h => h (stay 27 10 (by decide) u)
  have p18631 : (¬f 57 → ¬f 121 → ¬(56 ∉ w) → False):= fun a b n => n (absent 56 (by decide) a b)
  have p18650 : (c 28 10 → ¬c 29 10 → False):= fun u h => h (stay 28 10 (by decide) u)
  have p18651 : ((56 ∉ w) → c 28 9 → ¬c 29 10 → False):= fun m u h => h (advance 28 9 (by decide) m u)
  have p18671 : (c 29 10 → ¬c 30 10 → False):= fun u h => h (stay 29 10 (by decide) u)
  have p18692 : (c 30 10 → ¬c 31 10 → False):= fun u h => h (stay 30 10 (by decide) u)
  have p18713 : (c 31 10 → ¬c 32 10 → False):= fun u h => h (stay 31 10 (by decide) u)
  have p18715 : c 32 10 → False:= tooMany
  have p600163 : (¬f 28 → ¬f 56 → f 62 → ¬f 86 → ¬f 88 → f 92 → f 96 → f 97 → False):= by
    intro h28 h56 h62 h86 h88 h92 h96 h97
    have h66 : ¬f 66:= fun tmp => p4135 tmp h97
    have h67 : ¬f 67:= fun tmp => p4145 tmp h97
    have h98 : ¬f 98:= fun tmp => p5637 h97 tmp
    have h99 : ¬f 99:= fun tmp => p5647 h97 tmp
    have h101 : ¬f 101:= fun tmp => p5653 h97 tmp
    have h105 : ¬f 105:= fun tmp => p5656 h97 tmp
    have h33 : ¬f 33:= fun tmp => p5659 tmp h97
    have h114 : ¬f 114:= fun tmp => p6366 h97 tmp
    have h115 : ¬f 115:= fun tmp => p6376 h97 tmp
    have h117 : ¬f 117:= fun tmp => p6382 h97 tmp
    have h121 : ¬f 121:= fun tmp => p6385 h97 tmp
    have h214 : ¬f 214:= fun tmp => p7104 h86 tmp
    have h220 : ¬f 220:= fun tmp => p7113 h28 tmp
    have h226 : ¬f 226:= fun tmp => p7122 h98 tmp
    have h227 : ¬f 227:= fun tmp => p7124 h99 tmp
    have h229 : ¬f 229:= fun tmp => p7128 h101 tmp
    have h233 : ¬f 233:= fun tmp => p7134 h105 tmp
    have h248 : ¬f 248:= fun tmp => p7153 h56 tmp
    have h5 : ¬f 5:= fun tmp => p17074 tmp h97
    have h69 : ¬f 69:= fun tmp => p17076 tmp h97
    have h9 : ¬f 9:= fun tmp => p17139 tmp h97
    have h73 : ¬f 73:= fun tmp => p17141 tmp h97
    have h17 : ¬f 17:= fun tmp => p17195 tmp h97
    have h81 : ¬f 81:= fun tmp => p17197 tmp h97
    have h22 : f 22:= Classical.byContradiction (fun tmp => p17240 tmp h86 h97)
    have h120 : f 120:= Classical.byContradiction (fun tmp => p17318 h56 h97 tmp)
    have h261 : (4 ∉ w):= Classical.byContradiction (fun tmp => p18085 h5 h69 tmp)
    have h265 : (8 ∉ w):= Classical.byContradiction (fun tmp => p18127 h9 h73 tmp)
    have h273 : (16 ∉ w):= Classical.byContradiction (fun tmp => p18211 h17 h81 tmp)
    have h980 : ¬c 32 10:= fun tmp => p18715 tmp
    have h970 : ¬c 31 10:= fun tmp => p18713 tmp h980
    have h960 : ¬c 30 10:= fun tmp => p18692 tmp h970
    have h950 : ¬c 29 10:= fun tmp => p18671 tmp h960
    have h940 : ¬c 28 10:= fun tmp => p18650 tmp h950
    have h930 : ¬c 27 10:= fun tmp => p18629 tmp h940
    let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
    have v84:= L3 F 4 6 258 (fun u0 u1 u2 => p50 u0 u1 h5 h9 h17 h33 u2)
    have v883:= L3 F 5 13 21 p77
    have v7180:= L3 F 5 21 37 p81
    have v124:= L3 F 5 21 69 p82
    have v4363:= L3 F 7 23 39 p148
    have v404:= L3 F 7 23 71 p149
    have v3084:= L7 F 7 8 14 22 38 70 262 (fun u0 u1 u2 u3 u4 u5 u6 => p165 u0 u1 u2 u3 u4 u5 h67 u6)
    have v5408:= L3 F 7 9 41 p193
    have v4012:= L3 F 7 9 73 p194
    have v7742:= L3 F 5 9 41 p203
    have v339:= L3 F 9 25 41 p212
    have v448:= L3 F 9 25 73 p213
    have v86:= L3 F 9 41 73 p215
    have v7171:= L2 F 9 137 p232
    have v6895:= L3 F 5 13 77 p316
    have v121:= L2 F 13 77 (fun u0 u1 => p321 u0 h22 u1)
    have v321:= L2 F 13 141 p344
    have v3085:= L3 F 7 15 47 p359
    have v61:= L3 F 15 47 79 p365
    have v4385:= L2 F 15 143 p398
    have v767:= L2 F 13 15 p412
    have v344:= L2 F 15 33 p419
    have v313:= L2 F 13 33 p429
    have v737:= L2 F 13 49 p431
    have v47:= L2 F 9 33 p435
    have v590:= L2 F 9 81 p438
    have v102:= L2 F 33 49 p440
    have v91:= L2 F 33 81 p441
    have v144:= L7 F 8 12 14 32 48 80 272 p449
    have v62:= L2 F 33 161 p452
    have v268:= L2 F 81 209 p455
    have v773:= L4 F 5 21 25 29 p535
    have v7873:= L4 F 21 25 29 85 p537
    have v7354:= L4 F 5 21 25 53 p539
    have v315:= L4 F 5 21 25 85 p540
    have v28:= L4 F 21 25 53 85 p542
    have v340:= L4 F 21 25 53 149 p543
    have v2486:= L4 F 21 25 85 149 p544
    have v4928:= L7 F 4 21 28 52 84 148 276 (fun u0 u1 u2 u3 u4 u5 u6 => p556 u0 h9 u1 u2 u3 u4 u5 u6)
    have v4927:= L2 F 259 277 p572
    have v2967:= L4 F 7 23 25 31 p581
    have v265:= L4 F 23 25 31 55 p582
    have v665:= L4 F 23 25 31 87 p583
    have v264:= L4 F 7 23 25 55 p585
    have v664:= L4 F 7 23 25 87 p586
    have v36:= L4 F 23 25 55 87 p588
    have v70:= L4 F 23 25 55 151 p589
    have v1496:= L4 F 23 55 87 151 p610
    have v7582:= L7 F 6 23 30 54 86 150 278 (fun u0 u1 u2 u3 u4 u5 u6 => p611 u0 h9 u1 u2 u3 u4 u5 u6)
    have v7642:= L4 F 23 25 151 153 p621
    have v7583:= L2 F 259 279 p628
    have v18:= L7 F 8 20 25 32 88 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => p668 u0 u1 u2 u3 h28 u4 u5 u6)
    have v19:= L7 F 8 22 25 32 88 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => p669 u0 u1 u2 u3 h28 u4 u5 u6)
    have v282:= L7 F 8 20 22 25 88 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => p670 u0 u1 u2 u3 h28 u4 u5 u6)
    have v3917:= L7 F 20 22 25 32 88 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => p671 u0 u1 u2 u3 h28 u4 u5 u6)
    have v352:= L7 F 8 20 22 25 32 88 280 (fun u0 u1 u2 u3 u4 u5 u6 => p674 u0 u1 u2 u3 u4 h28 u5 u6)
    have v6643:= L2 F 263 281 p682
    have v437:= L2 F 273 281 p684
    have v3262:= L2 F 29 31 p690
    have v865:= L2 F 29 91 p700
    have v209:= L5 F 28 30 58 90 282 (fun u0 u1 u2 u3 u4 => p727 h5 h9 u0 u1 u2 u3 u4)
    have v705:= L2 F 31 159 p734
    have v6484:= L2 F 59 187 p736
    have v839:= L2 F 91 219 p737
    have v412:= L2 F 259 283 p738
    have v6772:= L3 F 13 21 29 p749
    have v570:= L3 F 21 29 93 p751
    have v7585:= L3 F 23 31 95 p815
    have v377:= L3 F 25 31 33 p858
    have v314:= L3 F 25 29 33 p868
    have v33:= L3 F 25 33 65 p878
    have v13:= L3 F 25 33 97 p879
    have v198:= L3 F 33 65 97 p884
    have v140:= L3 F 37 41 53 (fun u0 u1 u2 => p985 u0 u1 h22 u2)
    have v7744:= L4 F 5 37 41 53 p989
    have v4693:= L4 F 37 41 53 101 p990
    have v6478:= L3 F 37 53 101 (fun u0 u1 u2 => p996 u0 h22 u1 u2)
    have v2825:= L3 F 37 53 165 (fun u0 u1 u2 => p997 u0 h22 u1 u2)
    have v151:= L4 F 39 41 47 55 p1035
    have v538:= L4 F 7 39 41 55 p1039
    have v4691:= L4 F 39 41 55 103 p1040
    have v628:= L4 F 39 41 55 167 p1041
    have v6646:= L4 F 7 39 47 55 p1055
    have v7152:= L4 F 39 47 55 167 p1057
    have v7326:= L7 F 6 39 40 46 102 166 294 (fun u0 u1 u2 u3 u4 u5 u6 => p1068 u0 h17 u1 u2 u3 u4 u5 u6)
    have v1178:= L4 F 39 47 55 63 p1076
    have v7341:= L2 F 259 295 p1082
    have v192:= L7 F 8 36 41 48 104 168 296 (fun u0 u1 u2 u3 u4 u5 u6 => p1126 u0 u1 u2 u3 h28 u4 u5 u6)
    have v107:= L7 F 8 38 41 48 104 168 296 (fun u0 u1 u2 u3 u4 u5 u6 => p1127 u0 u1 u2 u3 h28 u4 u5 u6)
    have v7827:= L2 F 273 297 p1142
    have v222:= L2 F 281 297 p1144
    have v6595:= L3 F 43 47 59 (fun u0 u1 u2 => p1149 u0 h22 u1 u2)
    have v1884:= L3 F 13 37 43 (fun u0 u1 u2 => p1216 u0 u1 u2 h22)
    have v363:= L6 F 12 36 48 60 108 300 (fun u0 u1 u2 u3 u4 u5 => p1245 u0 u1 h22 u2 u3 u4 h86 u5)
    have v3906:= L6 F 12 36 42 60 108 300 (fun u0 u1 u2 u3 u4 u5 => p1246 u0 u1 u2 h22 u3 u4 h86 u5)
    have v2927:= L6 F 12 42 48 60 108 300 (fun u0 u1 u2 u3 u4 u5 => p1247 u0 u1 h22 u2 u3 u4 h86 u5)
    have v3905:= L6 F 36 42 48 60 108 300 (fun u0 u1 u2 u3 u4 u5 => p1249 u0 u1 h22 u2 u3 u4 h86 u5)
    have v1891:= L2 F 281 301 p1263
    have v751:= L2 F 297 301 p1267
    have v386:= L8 F 14 38 47 48 62 110 174 302 p1304
    have v766:= L8 F 14 42 47 48 62 110 174 302 p1305
    have v1177:= L8 F 14 38 42 47 48 110 174 302 p1306
    have v7505:= L2 F 273 303 p1319
    have v299:= L2 F 281 303 p1321
    have v200:= L2 F 47 49 (fun u0 u1 => p1329 h22 u0 u1)
    have v297:= L3 F 41 47 49 p1333
    have v440:= L3 F 47 49 65 p1336
    have v168:= L2 F 41 49 (fun u0 u1 => p1343 u0 h22 u1)
    have v258:= L2 F 49 65 (fun u0 u1 => p1346 h22 u0 u1)
    have v134:= L3 F 41 49 65 p1352
    have v641:= L4 F 51 53 55 59 p1383
    have v561:= L4 F 51 53 55 115 p1386
    have v3715:= L4 F 37 53 61 117 p1473
    have v1188:= L4 F 21 53 61 117 p1475
    have v1190:= L4 F 21 37 53 117 p1478
    have v876:= L4 F 21 37 53 181 p1479
    have v401:= L7 F 20 36 53 60 116 180 308 (fun u0 u1 u2 u3 u4 u5 u6 => p1482 u0 u1 u2 h28 u3 u4 u5 u6)
    have v259:= L7 F 20 50 53 60 116 180 308 (fun u0 u1 u2 u3 u4 u5 u6 => p1485 u0 u1 u2 h28 u3 u4 u5 u6)
    have v6479:= L7 F 36 50 53 60 116 180 308 (fun u0 u1 u2 u3 u4 u5 u6 => p1486 u0 u1 u2 h28 u3 u4 u5 u6)
    have v260:= L2 F 281 309 p1500
    have v7801:= L2 F 297 309 p1504
    have v696:= L2 F 301 309 p1505
    have v1550:= L4 F 39 51 55 63 p1522
    have v2872:= L4 F 23 51 55 63 p1523
    have v3144:= L4 F 51 55 63 183 p1525
    have v2870:= L4 F 23 51 55 119 p1529
    have v1524:= L4 F 23 39 55 63 p1532
    have v3717:= L4 F 39 55 63 119 p1533
    have v604:= L4 F 23 55 63 119 p1535
    have v618:= L4 F 23 39 55 119 p1538
    have v4731:= L4 F 39 55 119 183 p1540
    have v346:= L7 F 22 38 55 62 118 182 310 (fun u0 u1 u2 u3 u4 u5 u6 => p1543 u0 u1 u2 h28 u3 u4 u5 u6)
    have v719:= L7 F 22 50 55 62 118 182 310 (fun u0 u1 u2 u3 u4 u5 u6 => p1545 u0 u1 u2 h28 u3 u4 u5 u6)
    have v541:= L2 F 297 311 p1564
    have v5615:= L2 F 303 311 p1566
    have v3551:= L3 F 51 59 123 p1654
    have v6454:= L3 F 43 59 123 p1657
    have v6482:= L3 F 53 59 61 (fun u0 u1 u2 => p1693 h22 u0 u1 u2)
    have v6461:= L3 F 53 59 61 (fun u0 u1 u2 => p1695 u0 u1 u2 h62)
    have v256:= L3 F 53 61 65 (fun u0 u1 u2 => p1705 u0 u1 u2 h62)
    have v253:= L2 F 61 65 (fun u0 u1 => p1708 h22 u0 u1 h62)
    have v263:= L2 F 53 61 (fun u0 u1 => p1714 h22 u0 u1 h62)
    have v430:= L3 F 53 61 189 (fun u0 u1 u2 => p1718 u0 u1 h62 u2)
    have v116:= L2 F 61 189 (fun u0 u1 => p1721 h22 u0 h62 u1)
    have v7799:= L4 F 47 55 63 65 p1752
    have v182:= L4 F 55 63 65 127 p1754
    have v2766:= L4 F 31 63 65 127 p1759
    have v6601:= L4 F 47 55 59 63 p1762
    have v4433:= L4 F 55 59 63 127 p1764
    have v343:= L4 F 47 55 63 127 p1773
    have v781:= L4 F 55 63 127 191 p1777
    have v1811:= L4 F 47 63 127 191 p1780
    have v855:= L3 F 33 65 129 (fun u0 u1 u2 => p1841 u0 u1 u2 h96)
    have v175:= L7 F 32 48 60 62 65 128 320 (fun u0 u1 u2 u3 u4 u5 u6 => p1848 u0 u1 h28 u2 u3 u4 u5 u6)
    have v302:= L2 F 281 321 p1855
    have v786:= L2 F 297 321 p1859
    have v3042:= L2 F 301 321 p1860
    have v197:= L4 F 69 73 77 85 p1953
    have v572:= L4 F 69 73 77 101 p1954
    have v848:= L4 F 69 73 85 101 p1957
    have v849:= L4 F 5 69 73 85 p1958
    have v3543:= L4 F 69 77 85 101 p1963
    have v568:= L6 F 4 69 76 84 100 324 (fun u0 u1 u2 u3 u4 u5 => p1974 u0 h33 u1 u2 u3 u4 h98 u5)
    have v569:= L2 F 259 325 p1990
    have v97:= L4 F 71 73 79 87 p2011
    have v847:= L4 F 71 73 79 103 p2012
    have v747:= L4 F 7 71 73 79 p2013
    have v7349:= L4 F 71 73 87 103 p2015
    have v910:= L4 F 7 71 73 87 p2016
    have v6886:= L4 F 69 71 73 105 p2077
    have v977:= L4 F 71 73 105 201 p2088
    have v92:= L8 F 8 68 73 80 88 104 200 328 p2110
    have v106:= L8 F 8 70 73 80 88 104 200 328 p2111
    have v308:= L8 F 8 68 70 73 80 88 200 328 p2114
    have v556:= L8 F 8 68 70 73 80 88 104 328 p2116
    have v225:= L2 F 281 329 p2128
    have v724:= L2 F 297 329 p2132
    have v5502:= L2 F 303 329 p2134
    have v635:= L4 F 75 77 79 107 p2142
    have v5679:= L5 F 75 76 90 106 330 (fun u0 u1 u2 u3 u4 => p2176 h5 h33 u0 u1 u2 u3 h101 u4)
    have v7555:= L2 F 259 331 p2192
    have v7975:= L4 F 13 69 75 77 p2217
    have v267:= L8 F 12 68 77 80 92 108 204 332 p2245
    have v6881:= L8 F 12 74 77 80 92 108 204 332 p2247
    have v4132:= L8 F 12 68 74 77 80 92 204 332 p2249
    have v3901:= L8 F 68 74 77 80 92 108 204 332 p2250
    have v2072:= L8 F 12 68 74 77 80 92 108 332 p2251
    have v7504:= L2 F 273 333 p2261
    have v644:= L2 F 281 333 p2263
    have v3002:= L2 F 301 333 p2268
    have v2431:= L2 F 329 333 p2275
    have v6156:= L4 F 71 75 79 111 p2292
    have v6520:= L4 F 15 71 79 95 p2302
    have v6353:= L4 F 71 79 95 207 p2303
    have v215:= L8 F 14 70 79 80 94 110 206 334 p2312
    have v861:= L8 F 14 70 74 79 80 94 206 334 p2315
    have v3882:= L2 F 273 335 p2327
    have v624:= L2 F 281 335 p2329
    have v4804:= L2 F 297 335 p2333
    have v224:= L3 F 77 79 81 p2346
    have v177:= L3 F 73 79 81 p2350
    have v150:= L3 F 79 81 97 p2353
    have v232:= L3 F 73 77 81 p2360
    have v147:= L3 F 77 81 97 p2363
    have v23:= L3 F 73 81 97 p2369
    have v6091:= L4 F 83 85 87 91 p2407
    have v853:= L5 F 83 86 90 114 338 (fun u0 u1 u2 u3 u4 => p2442 h9 h33 u0 u1 u2 u3 h105 u4)
    have v7323:= L5 F 83 84 90 114 338 (fun u0 u1 u2 u3 u4 => p2443 h9 h33 u0 u1 u2 u3 h105 u4)
    have v6145:= L5 F 83 84 86 114 338 (fun u0 u1 u2 u3 u4 => p2444 h9 h33 u0 u1 u2 u3 h105 u4)
    have v821:= L2 F 259 339 p2459
    have v7601:= L2 F 283 339 p2465
    have v827:= L4 F 21 69 83 85 p2489
    have v7748:= L4 F 21 85 93 117 p2507
    have v7746:= L4 F 21 69 85 117 p2510
    have v640:= L8 F 20 68 85 88 92 116 212 340 p2514
    have v854:= L8 F 20 82 85 88 92 116 212 340 p2517
    have v2070:= L8 F 20 68 82 85 88 92 116 340 p2520
    have v2977:= L3 F 85 93 117 (fun u0 u1 u2 => p2524 u0 u1 u2 h62)
    have v470:= L2 F 281 341 p2532
    have v4188:= L2 F 333 341 p2545
    have v4003:= L4 F 23 87 95 119 p2575
    have v746:= L4 F 23 71 87 119 p2578
    have v356:= L8 F 22 70 87 88 94 118 214 342 p2583
    have v5459:= L8 F 22 70 82 87 88 118 214 342 p2584
    have v754:= L8 F 22 82 87 88 94 118 214 342 p2585
    have v5493:= L8 F 22 70 82 87 88 94 214 342 p2586
    have v6096:= L8 F 70 82 87 88 94 118 214 342 p2587
    have v611:= L4 F 87 95 119 127 p2592
    have v354:= L2 F 281 343 p2600
    have v5500:= L2 F 303 343 p2606
    have v916:= L2 F 335 343 p2614
    have v7644:= L4 F 73 85 87 89 p2617
    have v808:= L4 F 85 87 89 121 p2618
    have v240:= L4 F 25 85 87 89 p2619
    have v787:= L4 F 85 87 89 217 p2620
    have v465:= L4 F 73 87 89 97 p2621
    have v1547:= L4 F 87 89 97 121 p2622
    have v129:= L4 F 25 87 89 97 p2623
    have v473:= L4 F 73 87 89 121 p2625
    have v127:= L4 F 25 73 87 89 p2626
    have v380:= L4 F 25 87 89 121 p2628
    have v2229:= L4 F 87 89 121 217 p2629
    have v4305:= L4 F 73 85 89 97 p2631
    have v4972:= L4 F 85 89 97 121 p2632
    have v152:= L4 F 25 85 89 97 p2633
    have v588:= L4 F 73 85 89 121 p2635
    have v274:= L4 F 25 73 85 89 p2636
    have v4713:= L4 F 73 85 89 217 p2637
    have v17:= L4 F 25 85 89 121 p2638
    have v246:= L4 F 85 89 121 217 p2639
    have v141:= L4 F 73 89 97 121 p2641
    have v815:= L4 F 25 73 89 97 p2642
    have v24:= L4 F 25 89 97 121 p2644
    have v5966:= L4 F 89 97 121 217 p2645
    have v7550:= L4 F 25 89 97 217 p2646
    have v411:= L4 F 25 73 89 121 p2647
    have v3891:= L4 F 25 89 121 217 p2650
    have v4267:= L4 F 89 97 121 129 p2658
    have v879:= L3 F 91 93 95 p2685
    have v4131:= L3 F 75 83 91 p2708
    have v469:= L3 F 83 91 123 p2710
    have v6152:= L8 F 74 82 91 92 94 122 218 346 p2722
    have v585:= L3 F 85 93 97 (fun u0 u1 u2 => p2768 u0 u1 u2 h62)
    have v370:= L3 F 77 93 97 (fun u0 u1 u2 => p2771 u0 u1 u2 h62)
    have v7086:= L3 F 29 93 97 (fun u0 u1 u2 => p2774 u0 u1 u2 h62)
    have v35:= L3 F 93 97 221 (fun u0 u1 u2 => p2775 u0 u1 h62 u2)
    have v172:= L3 F 77 85 93 (fun u0 u1 u2 => p2777 u0 u1 u2 h62)
    have v5010:= L4 F 77 85 93 221 p2779
    have v677:= L3 F 29 85 93 (fun u0 u1 u2 => p2780 u0 u1 u2 h62)
    have v301:= L3 F 85 93 221 (fun u0 u1 u2 => p2781 u0 u1 h62 u2)
    have v7762:= L3 F 77 93 221 (fun u0 u1 u2 => p2784 u0 u1 h62 u2)
    have v805:= L3 F 93 97 129 (fun u0 u1 u2 => p2794 u0 u1 h62 u2)
    have v884:= L4 F 79 91 95 97 p2820
    have v6182:= L4 F 91 95 97 127 p2821
    have v149:= L4 F 79 87 95 97 p2824
    have v226:= L4 F 87 95 97 127 p2825
    have v576:= L4 F 87 95 97 223 p2827
    have v193:= L4 F 79 95 97 127 p2828
    have v880:= L4 F 31 79 95 97 p2829
    have v5143:= L4 F 79 95 97 223 p2830
    have v119:= L4 F 95 97 127 223 p2832
    have v523:= L4 F 79 87 95 127 p2844
    have v557:= L4 F 79 87 95 223 p2846
    have v676:= L4 F 87 95 127 223 p2848
    have v2234:= L4 F 79 95 127 223 p2851
    have v5969:= L4 F 33 97 129 225 p2921
    have v43:= L8 F 32 80 88 92 97 128 224 352 p2922
    have v75:= L8 F 32 80 88 94 97 128 224 352 p2923
    have v5593:= L8 F 32 80 92 94 97 128 224 352 p2924
    have v1431:= L8 F 32 88 92 94 97 128 224 352 p2925
    have v247:= L8 F 32 80 88 92 94 97 224 352 p2926
    have v196:= L8 F 80 88 92 94 97 128 224 352 p2927
    have v213:= L8 F 32 80 88 92 94 97 128 352 p2928
    have v285:= L2 F 273 353 p2933
    have v21:= L2 F 281 353 p2935
    have v374:= L2 F 297 353 p2939
    have v7018:= L2 F 303 353 p2941
    have v605:= L2 F 321 353 p2945
    have v279:= L2 F 329 353 p2947
    have v899:= L2 F 333 353 p2948
    have v656:= L2 F 335 353 p2949
    have v6245:= L2 F 347 353 p2952
    have v3140:= L2 F 101 103 p2957
    have v3138:= L2 F 101 107 p2961
    have v3135:= L2 F 101 115 p2964
    have v7397:= L2 F 103 107 p2971
    have v2216:= L2 F 103 115 p2974
    have v886:= L2 F 107 115 p2980
    have v210:= L5 F 100 102 106 114 354 (fun u0 u1 u2 u3 u4 => p2994 h17 h33 u0 u1 u2 u3 u4)
    have v276:= L2 F 259 355 p3005
    have v518:= L2 F 283 355 p3011
    have v6146:= L2 F 339 355 p3025
    have v3032:= L3 F 37 101 105 p3032
    have v6457:= L3 F 69 101 109 p3035
    have v6967:= L3 F 69 101 117 p3038
    have v3030:= L3 F 103 105 119 p3102
    have v324:= L4 F 73 103 105 121 p3183
    have v478:= L4 F 41 103 105 121 p3184
    have v2906:= L4 F 41 73 103 105 p3186
    have v202:= L4 F 73 101 105 121 p3193
    have v666:= L4 F 41 101 105 121 p3194
    have v2904:= L4 F 41 73 101 105 p3196
    have v27:= L4 F 41 73 105 121 p3205
    have v138:= L4 F 73 105 121 233 p3206
    have v273:= L4 F 41 105 121 233 p3207
    have v393:= L4 F 41 73 105 233 p3208
    have v3555:= L3 F 107 111 123 p3259
    have v5680:= L3 F 75 107 111 p3260
    have v3899:= L3 F 75 107 123 p3269
    have v845:= L2 F 107 109 (fun u0 u1 => p3328 h22 u0 u1 h62)
    have v368:= L2 F 77 109 (fun u0 u1 => p3349 h22 u0 u1 h62)
    have v524:= L3 F 77 109 237 (fun u0 u1 u2 => p3350 u0 u1 h62 u2)
    have v65:= L2 F 109 237 (fun u0 u1 => p3351 h22 u0 h62 u1)
    have v537:= L4 F 79 107 111 127 p3408
    have v7320:= L4 F 47 107 111 127 p3409
    have v3557:= L4 F 79 103 111 127 p3414
    have v4540:= L4 F 47 79 111 127 p3420
    have v780:= L4 F 79 111 127 239 p3421
    have v3151:= L4 F 47 111 127 239 p3422
    have v7562:= L4 F 47 79 111 239 p3423
    have v642:= L3 F 51 115 123 p3557
    have v864:= L3 F 115 117 121 (fun u0 u1 u2 => p3607 u0 u1 u2 h62)
    have v48:= L3 F 85 117 121 (fun u0 u1 u2 => p3623 u0 u1 u2 h62)
    have v99:= L3 F 53 117 121 (fun u0 u1 u2 => p3624 u0 u1 u2 h62)
    have v558:= L3 F 117 121 245 (fun u0 u1 u2 => p3625 u0 u1 h62 u2)
    have v82:= L4 F 53 85 117 121 p3629
    have v417:= L4 F 53 117 121 245 p3631
    have v173:= L3 F 53 85 117 (fun u0 u1 u2 => p3635 u0 u1 u2 h62)
    have v7177:= L3 F 117 121 129 (fun u0 u1 u2 => p3649 u0 u1 h62 u2)
    have v565:= L4 F 55 115 119 121 p3683
    have v108:= L4 F 87 119 121 127 p3686
    have v53:= L4 F 55 119 121 127 p3687
    have v680:= L4 F 119 121 127 247 p3688
    have v575:= L4 F 55 103 119 121 p3690
    have v29:= L4 F 55 87 119 121 p3692
    have v88:= L4 F 55 119 121 247 p3694
    have v540:= L4 F 55 87 119 127 p3708
    have v7248:= L4 F 55 119 127 247 p3710
    have v1996:= L4 F 105 119 121 129 p3759
    have v4968:= L4 F 119 121 129 249 p3762
    have v312:= L4 F 105 117 121 129 p3769
    have v77:= L7 F 88 104 116 121 128 248 376 (fun u0 u1 u2 u3 u4 u5 u6 => p3789 h28 u0 u1 u2 u3 u4 u5 u6)
    have v50:= L7 F 88 104 118 121 128 248 376 (fun u0 u1 u2 u3 u4 u5 u6 => p3790 h28 u0 u1 u2 u3 u4 u5 u6)
    have v170:= L7 F 88 104 116 118 121 248 376 (fun u0 u1 u2 u3 u4 u5 u6 => p3791 h28 u0 u1 u2 u3 u4 u5 u6)
    have v30:= L7 F 88 116 118 121 128 248 376 (fun u0 u1 u2 u3 u4 u5 u6 => p3792 h28 u0 u1 u2 u3 u4 u5 u6)
    have v394:= L7 F 104 116 118 121 128 248 376 (fun u0 u1 u2 u3 u4 u5 u6 => p3793 h28 u0 u1 u2 u3 u4 u5 u6)
    have v7175:= L8 F 88 104 116 118 121 128 248 376 p3794
    have v6303:= L7 F 88 104 116 118 121 128 376 (fun u0 u1 u2 u3 u4 u5 u6 => p3795 h28 u0 u1 u2 u3 u4 u5 u6)
    have v433:= L2 F 273 377 p3800
    have v22:= L2 F 281 377 p3802
    have v37:= L2 F 297 377 p3806
    have v511:= L2 F 301 377 p3807
    have v6598:= L2 F 303 377 p3808
    have v563:= L2 F 309 377 p3809
    have v721:= L2 F 311 377 p3810
    have v371:= L2 F 321 377 p3812
    have v67:= L2 F 329 377 p3814
    have v506:= L2 F 333 377 p3815
    have v6118:= L2 F 335 377 p3816
    have v5993:= L2 F 341 377 p3817
    have v414:= L2 F 343 377 p3818
    have v20:= L2 F 353 377 p3820
    have v520:= L3 F 115 123 127 (fun u0 u1 u2 => p3826 u0 u1 h62 u2)
    have v739:= L3 F 107 123 127 (fun u0 u1 u2 => p3827 u0 u1 h62 u2)
    have v519:= L3 F 91 123 127 (fun u0 u1 u2 => p3828 u0 u1 h62 u2)
    have v738:= L3 F 59 123 127 (fun u0 u1 u2 => p3829 u0 u1 h62 u2)
    have v7081:= L3 F 107 123 251 (fun u0 u1 u2 => p3837 u0 u1 h62 u2)
    have v6031:= L3 F 91 123 251 (fun u0 u1 u2 => p3839 u0 u1 h62 u2)
    have v856:= L3 F 59 123 251 (fun u0 u1 u2 => p3840 u0 u1 h62 u2)
    have v1757:= L3 F 123 127 129 (fun u0 u1 u2 => p3868 u0 h62 u1 u2)
    have v7084:= L3 F 93 117 123 (fun u0 u1 u2 => p3907 u0 u1 u2 h62)
    have v132:= L7 F 60 92 108 116 128 252 380 (fun u0 u1 u2 u3 u4 u5 u6 => p3936 u0 u1 u2 u3 h62 u4 u5 u6)
    have v643:= L7 F 60 92 108 116 122 252 380 (fun u0 u1 u2 u3 u4 u5 u6 => p3937 u0 u1 u2 u3 u4 h62 u5 u6)
    have v4364:= L7 F 60 92 116 122 128 252 380 (fun u0 u1 u2 u3 u4 u5 u6 => p3939 u0 u1 u2 u3 h62 u4 u5 u6)
    have v685:= L7 F 60 108 116 122 128 252 380 (fun u0 u1 u2 u3 u4 u5 u6 => p3940 u0 u1 u2 u3 h62 u4 u5 u6)
    have v483:= L7 F 92 108 116 122 128 252 380 (fun u0 u1 u2 u3 u4 u5 u6 => p3941 u0 u1 u2 u3 h62 u4 u5 u6)
    have v3061:= L7 F 60 92 108 116 122 128 380 (fun u0 u1 u2 u3 u4 u5 u6 => p3942 u0 u1 u2 u3 u4 h62 u5 u6)
    have v195:= L2 F 281 381 p3949
    have v2888:= L2 F 309 381 p3956
    have v1277:= L2 F 335 381 p3963
    have v6935:= L2 F 353 381 p3967
    have v118:= L2 F 377 381 p3973
    have v3055:= L4 F 63 119 123 127 p3991
    have v622:= L8 F 62 94 110 118 122 127 254 382 p4009
    have v154:= L8 F 62 94 110 118 127 128 254 382 p4010
    have v687:= L8 F 62 94 110 122 127 128 254 382 p4011
    have v335:= L8 F 62 94 118 122 127 128 254 382 p4012
    have v486:= L8 F 62 110 118 122 127 128 254 382 p4013
    have v353:= L8 F 94 110 118 122 127 128 254 382 p4014
    have v446:= L2 F 281 383 p4022
    have v785:= L2 F 321 383 p4032
    have v667:= L2 F 353 383 p4040
    have v161:= L2 F 377 383 p4046
    have v2886:= L2 F 381 383 p4047
    have v201:= L3 F 121 127 129 (fun u0 u1 u2 => p4048 u0 h62 u1 u2)
    have v803:= L3 F 97 127 129 (fun u0 u1 u2 => p4050 u0 h62 u1 u2)
    have v422:= L3 F 65 127 129 (fun u0 u1 u2 => p4051 u0 h62 u1 u2)
    have v148:= L4 F 97 121 127 129 p4054
    have v80:= L3 F 97 121 129 (fun u0 u1 u2 => p4064 u0 u1 h62 u2)
    have v378:= L3 F 65 121 129 (fun u0 u1 u2 => p4065 u0 u1 h62 u2)
    have v804:= L3 F 97 129 257 (fun u0 u1 u2 => p4071 u0 h62 u1 u2)
    have v609:= L4 F 65 97 121 129 p4076
    have v3195:= L3 F 137 153 169 p4307
    have v205:= L3 F 137 153 201 p4308
    have v310:= L3 F 137 169 201 p4310
    have v7154:= L3 F 141 157 205 p4402
    have v3211:= L4 F 12 141 156 204 (fun u0 u1 u2 u3 => p4418 u0 h66 h69 u1 u2 h86 u3)
    have v704:= L3 F 143 159 175 p4439
    have v823:= L3 F 143 159 207 p4440
    have v5591:= L3 F 143 175 207 p4442
    have v6760:= L5 F 14 143 158 174 206 (fun u0 u1 u2 u3 u4 => p4465 u0 h67 h69 u1 u2 u3 u4)
    have v495:= L2 F 141 143 p4482
    have v317:= L2 F 137 143 p4486
    have v461:= L2 F 143 161 p4489
    have v468:= L2 F 137 141 p4496
    have v492:= L2 F 141 161 p4499
    have v630:= L2 F 141 209 p4502
    have v362:= L2 F 137 161 p4505
    have v298:= L2 F 137 209 p4508
    have v5764:= L2 F 161 209 p4511
    have v748:= L5 F 136 140 142 160 208 (fun u0 u1 u2 u3 u4 => p4519 u0 u1 u2 u3 h88 u4)
    have v497:= L4 F 149 153 157 213 p4592
    have v727:= L4 F 149 153 181 213 p4597
    have v4535:= L4 F 21 149 181 213 p4609
    have v337:= L5 F 20 149 152 156 180 (fun u0 u1 u2 u3 u4 => p4615 u0 h66 h73 u1 u2 u3 u4)
    have v735:= L4 F 149 153 213 217 p4619
    have v7440:= L4 F 149 181 213 245 p4622
    have v1828:= L4 F 151 153 159 215 p4630
    have v508:= L4 F 151 153 183 215 p4635
    have v7982:= L4 F 23 151 153 183 p4636
    have v1495:= L4 F 23 151 153 215 p4637
    have v857:= L4 F 23 151 159 215 p4653
    have v391:= L4 F 23 151 183 215 p4657
    have v416:= L5 F 22 151 152 158 182 (fun u0 u1 u2 u3 u4 => p4663 u0 h67 h73 u1 u2 u3 u4)
    have v4939:= L4 F 151 153 215 217 p4667
    have v4180:= L4 F 151 183 215 247 p4670
    have v234:= L3 F 149 151 153 (fun u0 u1 u2 => p4673 u0 u1 u2 h92)
    have v771:= L4 F 25 149 151 153 p4675
    have v294:= L3 F 25 151 153 (fun u0 u1 u2 => p4684 u0 u1 u2 h92)
    have v1381:= L3 F 137 149 153 (fun u0 u1 u2 => p4690 u0 u1 u2 h92)
    have v5912:= L4 F 25 137 149 153 p4692
    have v239:= L3 F 25 149 153 (fun u0 u1 u2 => p4694 u0 u1 u2 h92)
    have v358:= L3 F 137 153 217 (fun u0 u1 u2 => p4702 u0 u1 h92 u2)
    have v830:= L3 F 25 137 153 (fun u0 u1 u2 => p4703 u0 u1 u2 h92)
    have v355:= L3 F 25 153 217 (fun u0 u1 u2 => p4705 u0 u1 h92 u2)
    have v553:= L2 F 157 159 p4720
    have v250:= L2 F 159 187 p4739
    have v545:= L2 F 159 219 p4740
    have v72:= L4 F 156 158 186 218 (fun u0 u1 u2 u3 => p4757 h69 h73 u0 u1 u2 u3)
    have v7255:= L3 F 149 157 161 p4764
    have v744:= L3 F 141 149 157 p4769
    have v905:= L3 F 149 157 189 p4770
    have v427:= L3 F 149 157 221 p4771
    have v7446:= L3 F 141 157 221 p4774
    have v4049:= L3 F 157 189 221 p4776
    have v2485:= L7 F 28 140 148 157 160 188 220 p4799
    have v7094:= L3 F 151 159 161 p4809
    have v811:= L3 F 143 151 159 p4824
    have v798:= L3 F 151 159 191 p4825
    have v5773:= L3 F 151 159 223 p4826
    have v6761:= L3 F 143 159 191 p4828
    have v3244:= L7 F 30 142 150 159 160 190 222 p4845
    have v485:= L2 F 159 161 (fun u0 u1 => p4863 u0 u1 h96)
    have v3984:= L3 F 159 161 225 p4864
    have v2800:= L2 F 157 161 (fun u0 u1 => p4873 u0 u1 h96)
    have v4311:= L3 F 157 161 225 p4874
    have v184:= L2 F 153 161 (fun u0 u1 => p4879 u0 u1 h96)
    have v295:= L3 F 153 161 225 p4880
    have v26:= L2 F 161 225 (fun u0 u1 => p4885 u0 h96 u1)
    have v2824:= L3 F 36 165 180 (fun u0 u1 u2 => p4985 u0 h66 h81 u1 h86 u2 h114)
    have v7151:= L4 F 38 167 174 182 (fun u0 u1 u2 u3 => p5032 u0 h67 h81 u1 u2 u3 h115)
    have v1827:= L4 F 38 167 168 182 (fun u0 u1 u2 u3 => p5034 u0 h67 h81 u1 u2 u3 h115)
    have v7358:= L3 F 167 169 233 (fun u0 u1 u2 => p5055 u0 u1 h92 u2)
    have v7245:= L3 F 41 169 233 (fun u0 u1 u2 => p5078 u0 u1 h92 u2)
    have v637:= L6 F 40 136 164 166 169 232 (fun u0 u1 u2 u3 u4 u5 => p5083 u0 u1 u2 u3 u4 h88 u5)
    have v633:= L6 F 46 142 166 175 190 238 (fun u0 u1 u2 u3 u4 u5 => p5219 u0 u1 u2 u3 h88 u4 u5)
    have v4559:= L6 F 46 142 166 170 175 190 (fun u0 u1 u2 u3 u4 u5 => p5223 u0 u1 u2 u3 u4 h88 u5)
    have v7262:= L3 F 53 181 245 (fun u0 u1 u2 => p5343 u0 u1 h92 u2)
    have v286:= L2 F 181 189 (fun u0 u1 => p5361 u0 h92 u1 h96)
    have v4560:= L3 F 55 167 183 (fun u0 u1 u2 => p5375 u0 u1 u2 h92)
    have v316:= L3 F 55 151 183 (fun u0 u1 u2 => p5377 u0 u1 u2 h92)
    have v471:= L3 F 55 183 247 (fun u0 u1 u2 => p5378 u0 u1 h92 u2)
    have v5264:= L4 F 55 151 183 191 p5393
    have v489:= L2 F 183 191 (fun u0 u1 => p5406 u0 h92 u1 h96)
    have v32:= L2 F 181 183 (fun u0 u1 => p5409 u0 u1 h92 h96)
    have v2597:= L3 F 169 181 183 (fun u0 u1 u2 => p5410 u0 u1 u2 h92)
    have v78:= L2 F 169 183 (fun u0 u1 => p5414 u0 u1 h92 h96)
    have v69:= L2 F 153 183 (fun u0 u1 => p5415 u0 u1 h92 h96)
    have v120:= L2 F 183 249 (fun u0 u1 => p5416 u0 h92 h96 u1)
    have v2240:= L3 F 153 169 183 (fun u0 u1 u2 => p5418 u0 u1 u2 h92)
    have v42:= L2 F 169 181 (fun u0 u1 => p5424 u0 u1 h92 h96)
    have v64:= L2 F 153 181 (fun u0 u1 => p5425 u0 u1 h92 h96)
    have v59:= L2 F 181 249 (fun u0 u1 => p5426 u0 h92 h96 u1)
    have v7278:= L3 F 153 169 181 (fun u0 u1 u2 => p5428 u0 u1 u2 h92)
    have v52:= L2 F 153 169 (fun u0 u1 => p5434 u0 u1 h92 h96)
    have v135:= L2 F 169 249 (fun u0 u1 => p5435 u0 h92 h96 u1)
    have v58:= L2 F 153 249 (fun u0 u1 => p5437 u0 h92 h96 u1)
    have v251:= L5 F 152 168 180 182 248 (fun u0 u1 u2 u3 u4 => p5446 h28 u0 u1 u2 u3 h92 u4)
    have v1976:= L3 F 179 187 189 p5458
    have v638:= L3 F 171 187 189 p5461
    have v1974:= L3 F 187 189 251 p5464
    have v1835:= L3 F 187 189 253 (fun u0 u1 u2 => p5500 u0 u1 h96 u2)
    have v379:= L3 F 181 189 253 (fun u0 u1 u2 => p5514 u0 u1 h96 u2)
    have v631:= L3 F 157 189 253 (fun u0 u1 u2 => p5519 u0 u1 h96 u2)
    have v651:= L3 F 61 189 253 (fun u0 u1 u2 => p5521 u0 u1 h96 u2)
    have v4046:= L6 F 60 156 180 186 189 252 (fun u0 u1 u2 u3 u4 u5 => p5533 u0 u1 h86 u2 u3 u4 u5)
    have v7817:= L3 F 183 187 191 (fun u0 u1 u2 => p5540 u0 u1 u2 h96)
    have v405:= L3 F 175 187 191 (fun u0 u1 u2 => p5541 u0 u1 u2 h96)
    have v756:= L3 F 187 191 255 (fun u0 u1 u2 => p5543 u0 u1 h96 u2)
    have v7815:= L3 F 159 183 191 (fun u0 u1 u2 => p5546 u0 u1 u2 h96)
    have v103:= L3 F 183 191 255 (fun u0 u1 u2 => p5547 u0 u1 h96 u2)
    have v720:= L3 F 159 175 191 (fun u0 u1 u2 => p5549 u0 u1 u2 h96)
    have v122:= L3 F 175 191 255 (fun u0 u1 u2 => p5550 u0 u1 h96 u2)
    have v1809:= L3 F 63 175 191 (fun u0 u1 u2 => p5551 u0 u1 u2 h96)
    have v160:= L3 F 159 191 255 (fun u0 u1 u2 => p5552 u0 u1 h96 u2)
    have v219:= L3 F 63 191 255 (fun u0 u1 u2 => p5554 u0 u1 h96 u2)
    have v6385:= L4 F 175 187 191 255 p5560
    have v6387:= L4 F 159 175 191 255 p5571
    have v289:= L3 F 191 255 257 (fun u0 u1 u2 => p5582 u0 h96 u1 u2)
    have v38:= L5 F 64 160 188 190 256 (fun u0 u1 u2 u3 u4 => p5620 u0 u1 h88 u2 u3 h96 u4)
    have v5265:= L5 F 72 136 201 216 232 (fun u0 u1 u2 u3 u4 => p5810 u0 u1 h98 h99 u2 u3 u4)
    have v472:= L5 F 72 136 201 208 232 (fun u0 u1 u2 u3 u4 => p5811 u0 u1 h98 h99 u2 u3 u4)
    have v206:= L5 F 72 136 201 208 216 (fun u0 u1 u2 u3 u4 => p5812 u0 u1 h98 h99 u2 u3 u4)
    have v341:= L5 F 72 201 208 216 232 (fun u0 u1 u2 u3 u4 => p5813 u0 h98 h99 u1 u2 u3 u4)
    have v602:= L5 F 136 201 208 216 232 (fun u0 u1 u2 u3 u4 => p5814 u0 h98 h99 u1 u2 u3 u4)
    have v2052:= L4 F 77 205 221 237 p5898
    have v1830:= L5 F 76 140 205 220 236 (fun u0 u1 u2 u3 u4 => p5902 u0 u1 h98 h101 u2 u3 u4)
    have v3161:= L5 F 76 140 205 208 236 (fun u0 u1 u2 u3 u4 => p5904 u0 u1 h98 h101 u2 u3 u4)
    have v139:= L5 F 76 140 205 208 220 (fun u0 u1 u2 u3 u4 => p5905 u0 u1 h98 h101 u2 u3 u4)
    have v629:= L5 F 76 205 208 220 236 (fun u0 u1 u2 u3 u4 => p5906 u0 h98 h101 u1 u2 u3 u4)
    have v7564:= L4 F 79 207 223 239 p5943
    have v527:= L5 F 78 142 207 208 238 (fun u0 u1 u2 u3 u4 => p5949 u0 u1 h99 h101 u2 u3 u4)
    have v290:= L5 F 78 142 207 208 222 (fun u0 u1 u2 u3 u4 => p5950 u0 u1 h99 h101 u2 u3 u4)
    have v6301:= L5 F 78 207 208 222 238 (fun u0 u1 u2 u3 u4 => p5951 u0 h99 h101 u1 u2 u3 u4)
    have v7811:= L4 F 207 223 239 255 p5955
    have v810:= L3 F 205 207 209 p5959
    have v4885:= L3 F 207 209 225 p5966
    have v275:= L2 F 207 209 (fun u0 u1 => p5968 u0 u1 h120)
    have v743:= L3 F 205 209 225 p5976
    have v164:= L2 F 205 209 (fun u0 u1 => p5978 u0 u1 h120)
    have v208:= L3 F 201 209 225 p5982
    have v244:= L2 F 201 209 (fun u0 u1 => p5984 u0 u1 h120)
    have v14:= L2 F 209 225 (fun u0 u1 => p5987 u0 u1 h120)
    have v710:= L4 F 149 213 217 221 p6064
    have v5436:= L4 F 149 213 221 245 p6075
    have v63:= L5 F 84 148 213 220 244 (fun u0 u1 u2 u3 u4 => p6083 u0 u1 h98 h105 u2 u3 u4)
    have v110:= L5 F 84 148 213 216 244 (fun u0 u1 u2 u3 u4 => p6084 u0 u1 h98 h105 u2 u3 u4)
    have v79:= L5 F 84 148 213 216 220 (fun u0 u1 u2 u3 u4 => p6086 u0 u1 h98 h105 u2 u3 u4)
    have v126:= L5 F 84 213 216 220 244 (fun u0 u1 u2 u3 u4 => p6087 u0 h98 h105 u1 u2 u3 u4)
    have v158:= L4 F 213 217 221 225 p6089
    have v7543:= L4 F 213 217 245 249 p6090
    have v728:= L4 F 213 221 245 253 p6091
    have v87:= L5 F 86 150 215 222 246 (fun u0 u1 u2 u3 u4 => p6127 u0 u1 h99 h105 u2 u3 u4)
    have v101:= L5 F 86 150 215 216 246 (fun u0 u1 u2 u3 u4 => p6129 u0 u1 h99 h105 u2 u3 u4)
    have v187:= L5 F 86 150 215 216 222 (fun u0 u1 u2 u3 u4 => p6131 u0 u1 h99 h105 u2 u3 u4)
    have v162:= L5 F 86 215 216 222 246 (fun u0 u1 u2 u3 u4 => p6132 u0 h99 h105 u1 u2 u3 u4)
    have v348:= L5 F 150 215 216 222 246 (fun u0 u1 u2 u3 u4 => p6133 u0 h99 h105 u1 u2 u3 u4)
    have v390:= L4 F 215 217 223 225 p6134
    have v919:= L4 F 215 223 247 255 p6136
    have v34:= L4 F 213 215 217 225 p6137
    have v56:= L4 F 201 213 215 217 p6138
    have v167:= L4 F 213 215 217 249 p6139
    have v73:= L4 F 153 213 215 217 p6140
    have v96:= L4 F 201 215 217 225 p6142
    have v396:= L4 F 215 217 225 249 p6143
    have v360:= L4 F 153 215 217 225 p6144
    have v1043:= L4 F 201 215 217 249 p6146
    have v591:= L4 F 153 201 215 217 p6147
    have v791:= L4 F 153 215 217 249 p6149
    have v4709:= L4 F 89 215 217 249 p6150
    have v191:= L4 F 201 213 217 225 p6152
    have v284:= L4 F 213 217 225 249 p6153
    have v130:= L4 F 153 213 217 225 p6154
    have v742:= L4 F 89 213 217 225 p6155
    have v7819:= L4 F 201 213 217 249 p6156
    have v230:= L4 F 153 201 213 217 p6157
    have v529:= L4 F 153 213 217 249 p6159
    have v407:= L4 F 89 153 213 217 p6161
    have v307:= L4 F 201 217 225 249 p6162
    have v361:= L4 F 153 201 217 225 p6163
    have v7646:= L4 F 89 217 225 249 p6166
    have v4711:= L4 F 89 201 217 249 p6169
    have v986:= L7 F 88 152 200 214 217 224 248 p6173
    have v6616:= L5 F 90 219 220 222 250 (fun u0 u1 u2 u3 u4 => p6220 u0 h101 h105 u1 u2 u3 u4)
    have v278:= L4 F 213 219 221 225 p6225
    have v2764:= L4 F 205 219 221 225 p6226
    have v415:= L4 F 219 221 225 253 p6227
    have v729:= L4 F 213 219 221 253 p6231
    have v111:= L4 F 205 213 221 225 p6240
    have v188:= L4 F 213 221 225 253 p6241
    have v186:= L4 F 157 213 221 225 p6242
    have v369:= L4 F 93 213 221 225 p6243
    have v832:= L4 F 205 221 225 253 p6244
    have v683:= L4 F 157 205 221 225 p6245
    have v562:= L4 F 93 205 221 225 p6246
    have v533:= L4 F 157 221 225 253 p6247
    have v336:= L4 F 205 213 221 253 p6250
    have v730:= L4 F 157 213 221 253 p6253
    have v512:= L4 F 93 213 221 253 p6254
    have v413:= L4 F 215 219 223 225 p6268
    have v7339:= L4 F 207 219 223 225 p6269
    have v522:= L4 F 219 223 225 255 p6270
    have v421:= L4 F 207 215 223 225 p6273
    have v137:= L4 F 215 223 225 255 p6274
    have v254:= L4 F 159 215 223 225 p6275
    have v270:= L4 F 95 215 223 225 p6276
    have v292:= L4 F 207 223 225 255 p6277
    have v911:= L4 F 159 207 223 225 p6278
    have v474:= L4 F 95 207 223 225 p6279
    have v745:= L4 F 159 223 225 255 p6280
    have v862:= L4 F 95 223 225 255 p6281
    have v559:= L4 F 215 219 223 255 p6284
    have v426:= L4 F 207 215 223 255 p6293
    have v547:= L4 F 159 215 223 255 p6296
    have v166:= L4 F 95 215 223 255 p6297
    have v235:= L4 F 97 221 223 225 p6315
    have v7407:= L4 F 161 217 223 225 p6318
    have v965:= L4 F 97 217 223 225 p6319
    have v349:= L4 F 97 209 221 225 p6332
    have v498:= L4 F 97 221 225 257 p6334
    have v5762:= L4 F 97 161 221 225 p6335
    have v109:= L7 F 96 160 208 216 220 225 256 p6346
    have v163:= L7 F 96 160 208 216 222 225 256 p6347
    have v68:= L7 F 96 160 208 220 222 225 256 p6348
    have v3943:= L7 F 160 208 216 220 222 225 256 p6352
    have v296:= L3 F 201 233 249 (fun u0 u1 u2 => p6516 u0 u1 h120 u2)
    have v6222:= L3 F 169 233 249 (fun u0 u1 u2 => p6517 u0 u1 h120 u2)
    have v867:= L3 F 105 233 249 (fun u0 u1 u2 => p6518 u0 u1 h120 u2)
    have v199:= L3 F 169 201 233 (fun u0 u1 u2 => p6519 u0 u1 u2 h120)
    have v669:= L3 F 105 201 233 (fun u0 u1 u2 => p6520 u0 u1 u2 h120)
    have v826:= L3 F 105 169 233 (fun u0 u1 u2 => p6521 u0 u1 u2 h120)
    have v183:= L5 F 104 168 200 233 248 (fun u0 u1 u2 u3 u4 => p6528 u0 u1 u2 h114 h115 u3 u4)
    have v169:= L3 F 205 237 253 (fun u0 u1 u2 => p6598 u0 u1 h120 u2)
    have v305:= L3 F 109 237 253 (fun u0 u1 u2 => p6600 u0 u1 h120 u2)
    have v757:= L4 F 108 204 237 252 (fun u0 u1 u2 u3 => p6615 u0 h86 u1 h114 h117 u2 u3)
    have v7758:= L3 F 237 253 257 (fun u0 u1 u2 => p6621 u0 h120 u1 u2)
    have v112:= L3 F 207 239 255 (fun u0 u1 u2 => p6631 u0 u1 h120 u2)
    have v76:= L3 F 175 239 255 (fun u0 u1 u2 => p6632 u0 u1 h120 u2)
    have v89:= L3 F 111 239 255 (fun u0 u1 u2 => p6633 u0 u1 h120 u2)
    have v913:= L3 F 175 207 239 (fun u0 u1 u2 => p6634 u0 u1 u2 h120)
    have v384:= L3 F 111 207 239 (fun u0 u1 u2 => p6635 u0 u1 u2 h120)
    have v403:= L3 F 111 175 239 (fun u0 u1 u2 => p6636 u0 u1 u2 h120)
    have v904:= L3 F 239 255 257 (fun u0 u1 u2 => p6664 u0 h120 u1 u2)
    have v699:= L3 F 233 237 239 (fun u0 u1 u2 => p6665 u0 u1 u2 h120)
    have v45:= L4 F 208 232 236 256 (fun u0 u1 u2 u3 => p6700 h56 h88 u0 u1 u2 h120 u3)
    have v44:= L4 F 208 232 238 256 (fun u0 u1 u2 u3 => p6701 h56 h88 u0 u1 u2 h120 u3)
    have v718:= L4 F 208 236 238 256 (fun u0 u1 u2 u3 => p6702 h56 h88 u0 u1 u2 h120 u3)
    have v922:= L4 F 208 232 236 238 (fun u0 u1 u2 u3 => p6703 h56 h88 u0 u1 u2 u3 h120)
    have v432:= L4 F 232 236 238 256 (fun u0 u1 u2 u3 => p6704 h56 h88 u0 u1 u2 h120 u3)
    have v531:= L4 F 213 245 249 253 p6768
    have v6487:= L4 F 181 213 245 253 p6780
    have v774:= L4 F 117 213 245 253 p6781
    have v852:= L4 F 117 181 213 245 p6786
    have v238:= L5 F 116 180 245 248 252 (fun u0 u1 u2 u3 u4 => p6791 u0 u1 h114 h121 u2 u3 u4)
    have v277:= L4 F 215 247 249 255 p6801
    have v779:= L4 F 183 215 247 249 p6807
    have v539:= L4 F 119 215 247 249 p6808
    have v3297:= L4 F 183 215 247 255 p6823
    have v399:= L4 F 119 215 247 255 p6824
    have v5990:= L5 F 118 182 214 247 248 (fun u0 u1 u2 u3 u4 => p6832 u0 u1 u2 h115 h121 u3 u4)
    have v180:= L5 F 118 182 247 248 254 (fun u0 u1 u2 u3 u4 => p6834 u0 u1 h115 h121 u2 u3 u4)
    have v790:= L3 F 245 247 249 (fun u0 u1 u2 => p6841 h92 u0 u1 u2)
    have v813:= L4 F 121 245 247 249 p6842
    have v4621:= L3 F 121 247 249 (fun u0 u1 u2 => p6852 u0 h92 u1 u2)
    have v4317:= L4 F 121 245 249 257 p6856
    have v345:= L3 F 233 245 249 (fun u0 u1 u2 => p6858 h92 u0 u1 u2)
    have v769:= L3 F 121 245 249 (fun u0 u1 u2 => p6862 u0 h92 u1 u2)
    have v5415:= L7 F 120 216 232 244 246 249 256 p6878
    have v6617:= L4 F 219 251 253 255 p6882
    have v543:= L5 F 122 186 218 251 252 (fun u0 u1 u2 u3 u4 => p6916 u0 u1 u2 h117 h121 u3 u4)
    have v902:= L4 F 237 245 251 253 p6928
    have v877:= L4 F 189 245 251 253 p6930
    have v6391:= L4 F 221 237 251 253 p6932
    have v4421:= L4 F 189 221 251 253 p6935
    have v5290:= L4 F 189 237 245 253 p6949
    have v1623:= L4 F 189 221 237 253 p6954
    have v3025:= L3 F 221 237 253 (fun u0 u1 u2 => p6955 h62 u0 u1 u2)
    have v3027:= L3 F 189 237 253 (fun u0 u1 u2 => p6956 h62 u0 u1 u2)
    have v594:= L4 F 191 239 247 255 p6991
    have v6326:= L4 F 127 239 247 255 p6992
    have v825:= L4 F 191 223 239 255 p6996
    have v2671:= L4 F 127 223 239 255 p6997
    have v387:= L4 F 127 191 239 255 p6998
    have v3682:= L4 F 127 191 223 255 p6999
    have v544:= L7 F 126 190 222 238 246 255 256 p7001
    have v872:= L7 F 126 190 222 238 250 255 256 p7002
    have v419:= L7 F 126 190 222 246 250 255 256 p7003
    have v6907:= L7 F 126 190 238 246 250 255 256 p7004
    have v223:= L3 F 253 255 257 (fun u0 u1 u2 => p7008 h120 u0 u1 u2)
    have v584:= L4 F 225 253 255 257 p7009
    have v5417:= L3 F 249 255 257 (fun u0 u1 u2 => p7014 h96 u0 u1 u2)
    have v257:= L3 F 225 255 257 (fun u0 u1 u2 => p7016 u0 h120 u1 u2)
    have v54:= L2 F 255 257 (fun u0 u1 => p7017 h96 h120 u0 u1)
    have v385:= L3 F 129 255 257 (fun u0 u1 u2 => p7018 u0 h120 u1 u2)
    have v4427:= L3 F 225 255 257 (fun u0 u1 u2 => p7019 h96 u0 u1 u2)
    have v327:= L3 F 225 253 257 (fun u0 u1 u2 => p7026 u0 h120 u1 u2)
    have v408:= L2 F 253 257 (fun u0 u1 => p7027 h96 h120 u0 u1)
    have v204:= L3 F 225 249 257 (fun u0 u1 u2 => p7032 u0 h120 u1 u2)
    have v772:= L3 F 225 249 257 (fun u0 u1 u2 => p7035 h96 u0 u1 u2)
    have v3113:= L4 F 129 225 249 257 p7036
    have v51:= L2 F 225 257 (fun u0 u1 => p7038 h96 u0 h120 u1)
    have v227:= L3 F 129 225 257 (fun u0 u1 u2 => p7039 u0 u1 h120 u2)
    have v4228:= L2 F 129 257 (fun u0 u1 => p7040 u0 h96 h120 u1)
    have v1946:= (show Holds F (2^404 ||| (2^406 ||| (2^408 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^456 ||| (2^460 ||| (2^462 ||| (2^468 ||| (2^472 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^488 ||| (2^492 ||| (2^494 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0))))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 408 (fun u2 => grow (f:=F) 420 (fun u3 => grow (f:=F) 422 (fun u4 => grow (f:=F) 424 (fun u5 => grow (f:=F) 426 (fun u6 => grow (f:=F) 430 (fun u7 => grow (f:=F) 434 (fun u8 => grow (f:=F) 436 (fun u9 => grow (f:=F) 438 (fun u10 => grow (f:=F) 444 (fun u11 => grow (f:=F) 446 (fun u12 => grow (f:=F) 448 (fun u13 => grow (f:=F) 456 (fun u14 => grow (f:=F) 460 (fun u15 => grow (f:=F) 462 (fun u16 => grow (f:=F) 468 (fun u17 => grow (f:=F) 472 (fun u18 => grow (f:=F) 476 (fun u19 => grow (f:=F) 478 (fun u20 => grow (f:=F) 480 (fun u21 => grow (f:=F) 488 (fun u22 => grow (f:=F) 492 (fun u23 => grow (f:=F) 494 (fun u24 => grow (f:=F) 500 (fun u25 => grow (f:=F) 502 (fun u26 => grow (f:=F) 504 (fun u27 => grow (f:=F) 506 (fun u28 => grow (f:=F) 508 (fun u29 => grow (f:=F) 510 (fun u30 => grow (f:=F) 512 (fun u31 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 => p7073 u0 u1 u2 u3 u4 u5 u6 h214 u7 u8 u9 u10 h220 u11 u12 u13 h226 h227 u14 h229 u15 u16 h233 u17 u18 u19 u20 u21 u22 u23 u24 h248 u25 u26 u27 u28 u29 u30 u31) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31))))))))))))))))))))))))))))))))))
    have v1948:= (show Holds F (2^404 ||| (2^406 ||| (2^408 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^456 ||| (2^460 ||| (2^462 ||| (2^468 ||| (2^470 ||| (2^472 ||| (2^476 ||| (2^480 ||| (2^488 ||| (2^492 ||| (2^494 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0))))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 408 (fun u2 => grow (f:=F) 420 (fun u3 => grow (f:=F) 422 (fun u4 => grow (f:=F) 424 (fun u5 => grow (f:=F) 426 (fun u6 => grow (f:=F) 430 (fun u7 => grow (f:=F) 434 (fun u8 => grow (f:=F) 436 (fun u9 => grow (f:=F) 438 (fun u10 => grow (f:=F) 444 (fun u11 => grow (f:=F) 446 (fun u12 => grow (f:=F) 448 (fun u13 => grow (f:=F) 456 (fun u14 => grow (f:=F) 460 (fun u15 => grow (f:=F) 462 (fun u16 => grow (f:=F) 468 (fun u17 => grow (f:=F) 470 (fun u18 => grow (f:=F) 472 (fun u19 => grow (f:=F) 476 (fun u20 => grow (f:=F) 480 (fun u21 => grow (f:=F) 488 (fun u22 => grow (f:=F) 492 (fun u23 => grow (f:=F) 494 (fun u24 => grow (f:=F) 500 (fun u25 => grow (f:=F) 502 (fun u26 => grow (f:=F) 504 (fun u27 => grow (f:=F) 506 (fun u28 => grow (f:=F) 508 (fun u29 => grow (f:=F) 510 (fun u30 => grow (f:=F) 512 (fun u31 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 => p7076 u0 u1 u2 u3 u4 u5 u6 h214 u7 u8 u9 u10 h220 u11 u12 u13 h226 h227 u14 h229 u15 u16 h233 u17 u18 u19 u20 u21 u22 u23 u24 h248 u25 u26 u27 u28 u29 u30 u31) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31))))))))))))))))))))))))))))))))))
    have v2029:= L2 F 20 405 p7089
    have v1959:= L2 F 150 407 p7092
    have v1985:= L2 F 152 409 p7094
    have v1972:= L2 F 164 421 p7096
    have v2042:= L2 F 166 423 p7098
    have v2038:= L2 F 40 425 p7099
    have v1968:= L2 F 170 427 p7102
    have v2014:= L2 F 174 431 p7106
    have v1966:= L2 F 178 435 p7108
    have v2025:= L2 F 180 437 p7110
    have v2036:= L2 F 182 439 p7112
    have v2027:= L2 F 60 445 p7115
    have v2106:= L2 F 190 447 p7118
    have v2093:= L2 F 64 449 p7119
    have v1956:= L2 F 200 457 p7126
    have v1983:= L2 F 76 461 p7129
    have v2016:= L2 F 206 463 p7132
    have v1951:= L2 F 212 469 p7136
    have v1944:= L2 F 214 471 p7138
    have v1989:= L2 F 88 473 p7139
    have v1953:= L2 F 92 477 p7141
    have v1943:= L2 F 222 479 p7144
    have v2007:= L2 F 96 481 p7145
    have v1992:= L2 F 232 489 p7148
    have v2010:= L2 F 108 493 p7149
    have v2019:= L2 F 110 495 p7151
    have v1998:= L2 F 116 501 p7155
    have v1994:= L2 F 118 503 p7157
    have v1987:= L2 F 248 505 p7160
    have v1964:= L2 F 250 507 p7162
    have v2003:= L2 F 252 509 p7164
    have v2005:= L2 F 126 511 p7165
    have v2001:= L2 F 256 513 p7168
    have v834:= L6 F 25 55 97 153 183 225 p8889
    have v4662:= L5 F 25 65 121 153 249 (fun u0 u1 u2 u3 u4 => p8998 u0 u1 u2 u3 h96 u4)
    have v550:= L6 F 25 87 97 153 215 225 p9162
    have v5126:= L6 F 25 95 121 153 223 249 p9208
    have v5184:= L6 F 25 97 121 153 225 249 p9219
    have v5603:= L6 F 25 97 127 153 225 255 p9222
    have v4660:= L5 F 55 65 121 183 249 (fun u0 u1 u2 u3 u4 => p13492 u0 u1 u2 u3 h96 u4)
    have v5586:= L6 F 55 87 97 183 215 225 p13656
    have v5181:= L6 F 55 97 121 183 225 249 p13713
    have v3205:= L5 F 65 73 97 201 225 (fun u0 u1 u2 u3 u4 => p14803 u0 u1 u2 h96 u3 u4)
    have v4658:= L5 F 65 87 121 215 249 (fun u0 u1 u2 u3 u4 => p14915 u0 u1 u2 h96 u3 u4)
    have v3921:= L5 F 73 97 201 225 253 (fun u0 u1 u2 u3 u4 => p15661 u0 u1 h62 u2 u3 u4)
    have v5987:= L6 F 73 97 127 201 225 255 p15662
    have v807:= L6 F 87 97 121 215 225 249 p16534
    have v5025:= L6 F 87 97 123 215 225 251 p16535
    have v1:= L2 F 24 152 (fun u0 u1 => p17171 u0 u1 h97)
    have v4:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
    have v2808:= L4 F 40 72 168 200 p17225
    have v2807:= L4 F 40 120 168 248 p17232
    have v15:= L2 F 46 174 (fun u0 u1 => p17255 u0 u1 h97)
    have v6:= L2 F 52 180 (fun u0 u1 => p17269 u0 u1 h97)
    have v9:= L2 F 54 182 (fun u0 u1 => p17282 u0 u1 h97)
    have v10:= L2 F 72 200 (fun u0 u1 => p17306 u0 h97 u1)
    have v16:= L2 F 76 204 (fun u0 u1 => p17308 u0 h97 u1)
    have v25:= L2 F 78 206 (fun u0 u1 => p17310 u0 h97 u1)
    have v2:= L2 F 84 212 (fun u0 u1 => p17312 u0 h97 u1)
    have v8:= L2 F 86 214 (fun u0 u1 => p17314 u0 h97 u1)
    have v5:= L2 F 96 224 (fun u0 u1 => p17316 u0 h97 u1)
    have v0:= L2 F 120 248 (fun u0 u1 => p17320 u0 h97 u1)
    have v11:= L2 F 126 254 (fun u0 u1 => p17324 u0 h97 u1)
    have v4708:= L4 F 72 86 200 214 p17328
    have v2802:= L4 F 72 120 200 248 p17331
    have v7760:= L4 F 76 84 204 212 p17335
    have v2233:= L4 F 78 86 206 214 p17343
    have v895:= L2 F 4 516 (fun u0 u1 => p18043 u0 h66 u1)
    have v894:= L2 F 517 1322 p18045
    have v896:= L2 F 6 518 (fun u0 u1 => p18064 u0 h67 u1)
    have v893:= L3 F 519 1323 1344 p18068
    have v892:= L2 F 1345 1366 (fun u0 u1 => p18091 h261 u0 u1)
    have v891:= L2 F 1367 1386 p18111
    have v890:= L2 F 1387 1408 (fun u0 u1 => p18135 h265 u0 u1)
    have v889:= L2 F 1409 1428 p18155
    have v7480:= L3 F 28 156 540 p18169
    have v6800:= L2 F 1429 1448 p18176
    have v7457:= L3 F 541 1429 1450 p18179
    have v574:= L3 F 30 158 542 p18190
    have v6796:= L3 F 543 1449 1470 p18200
    have v7458:= L3 F 543 1451 1472 p18202
    have v6792:= L2 F 1471 1492 (fun u0 u1 => p18223 h273 u0 u1)
    have v7459:= L2 F 1473 1494 (fun u0 u1 => p18225 h273 u0 u1)
    have v6788:= L2 F 1493 1512 p18243
    have v7460:= L2 F 1495 1514 p18245
    have v6784:= L2 F 1513 1532 p18264
    have v7461:= L2 F 1515 1534 p18266
    have v6780:= L2 F 1533 1552 p18285
    have v7462:= L2 F 1535 1554 p18287
    have v6778:= L2 F 1553 1572 p18306
    have v7463:= L2 F 1555 1574 p18308
    have v6779:= L2 F 1573 1592 p18327
    have v7464:= L2 F 1575 1594 p18329
    have v6783:= L2 F 1593 1612 p18348
    have v2350:= L2 F 1595 1614 p18350
    have v6787:= L2 F 1613 1632 p18369
    have v7465:= L2 F 1615 1634 p18371
    have v6791:= L2 F 1633 1652 p18390
    have v7466:= L2 F 1635 1654 p18392
    have v6795:= L2 F 1653 1672 p18411
    have v7467:= L2 F 1655 1674 p18413
    have v6799:= L2 F 1673 1692 p18432
    have v7468:= L2 F 1675 1694 p18434
    have v6803:= L2 F 1693 1712 p18453
    have v7469:= L2 F 1695 1714 p18455
    have v6806:= L2 F 1713 1732 p18474
    have v7470:= L2 F 1715 1734 p18476
    have v6809:= L2 F 1733 1752 p18495
    have v7471:= L2 F 1735 1754 p18497
    have v6814:= L3 F 90 218 602 p18505
    have v7472:= L2 F 1755 1774 p18518
    have v6812:= L3 F 603 1753 1774 p18519
    have v476:= L2 F 1775 1794 p18539
    have v351:= L2 F 100 612 (fun u0 u1 => p18547 u0 h114 u1)
    have v658:= L2 F 1795 1814 p18560
    have v438:= L3 F 613 1795 1816 p18563
    have v328:= L2 F 102 614 (fun u0 u1 => p18568 u0 h115 u1)
    have v7444:= L2 F 1817 1836 p18583
    have v4027:= L3 F 615 1815 1836 p18584
    have v573:= L3 F 615 1817 1838 p18586
    have v402:= L2 F 106 618 (fun u0 u1 => p18589 u0 h117 u1)
    have v888:= L2 F 1839 1858 p18606
    have v749:= L3 F 619 1837 1858 p18607
    have v887:= L2 F 619 1839 (fun u0 u1 => p18609 u0 u1 h930)
    have v516:= L2 F 1859 1878 p18627
    have v514:= L2 F 114 626 (fun u0 u1 => p18631 u0 h121 u1)
    have v515:= L2 F 627 1879 (fun u0 u1 => p18651 u0 u1 h950)
    have v189:= R (R v75 v24 44) v13 16
    have v311:= R v77 v99 58
    have v859:= R v210 v739 53
    have v662:= R v859 v520 57
    have v802:= R v45 v273 116
    have v334:= R v210 (R v84 v276 129) 177
    have v736:= R (R v109 v188 110) v327 128
    have v682:= R v163 v137 111
    have v797:= R v107 v151 19
    have v142:= R v79 (R v126 v7440 122) 74
    have v907:= R v363 v140 18
    have v532:= R (R v192 v7742 4) v7744 18
    have v464:= R v44 (R v922 v7758 118) 128
    have v325:= R (R v72 v160 79) v756 93
    have v409:= R v736 v14 104
    have v156:= R v101 (R v187 v919 111) 123
    have v548:= R v401 (R v192 v7801 148) 154
    have v466:= R v18 (R v401 v260 154) 140
    have v517:= R (R v144 v121 6) v147 40
    have v458:= R v175 v253 30
    have v128:= R v1431 (R v196 v91 40) 16
    have v608:= R v132 v253 30
    have v713:= R v608 v368 54
    have v330:= R (R v43 v147 40) v370 46
    have v603:= R (R (R v175 v134 24) v198 16) v609 64
    have v395:= R (R v50 v1547 44) v29 59
    have v615:= R (R v72 v631 78) v1835 93
    have v653:= R v19 v36 11
    have v359:= R v107 (R v77 v37 188) 148
    have v692:= R v19 v22 140
    have v841:= R (R (R v395 v692 188) v36 11) v13 16
    have v366:= R v18 v28 10
    have v475:= R (R v366 v152 44) v13 16
    have v639:= R v6 (R v2824 v2825 18) 26
    have v447:= R (R v472 v468 68) v630 104
    have v753:= R (R (R (R (R v5 (R v10 (R v2 (R (R v736 v26 80) v208 104) 106) 100) 112) v17 42) v411 36) v3891 108) v24 48
    have v347:= R (R (R v9 (R v11 v103 127) 91) v108 63) v29 27
    have v145:= R (R v682 v257 128) v14 104
    have v534:= R (R v11 v145 127) v201 63
    have v650:= R v516 (R v514 v515 313) 939
    have v214:= R (R v517 v200 24) v61 7
    have v304:= R (R v44 v257 128) v14 104
    have v300:= R (R v44 v51 128) v14 104
    have v634:= R v210 (R v209 v518 141) 177
    have v243:= R (R (R (R v634 v738 29) v519 45) v739 53) v520 57
    have v717:= R v209 (R v84 v412 129) 141
    have v450:= R v77 v82 58
    have v525:= R v337 v744 78
    have v190:= R (R v653 v129 44) v13 16
    have v655:= R (R v215 v4003 47) v746 35
    have v760:= R (R (R v50 v692 188) v36 11) v29 59
    have v331:= R (R v106 v747 35) v4012 4
    have v700:= R (R v92 v197 34) v232 40
    have v657:= R (R (R (R v328 (R v402 (R v514 (R v4027 (R v749 (R v516 v515 939) 929) 918) 313) 309) 307) v3135 57) v3138 53) v3140 51
    have v494:= R v162 v137 111
    have v589:= R v494 v277 123
    have v211:= R v416 v70 11
    have v342:= R v162 (R v101 (R v211 v254 79) 75) 111
    have v236:= R (R (R v163 v14 104) v51 128) v26 80
    have v216:= R (R (R (R v11 v494 127) v88 123) v29 43) v53 63
    have v758:= R v757 v524 54
    have v789:= R v45 v758 118
    have v764:= R (R v337 v239 76) v186 78
    have v530:= R (R v337 v295 76) v4311 78
    have v765:= R v109 v14 104
    have v287:= R (R v0 v135 124) (R (R v6 (R v2 (R v5 (R (R (R v110 (R (R (R v2 (R v79 (R v110 (R v238 v188 126) 122) 110) 106) v769 124) v417 58) 122) (R (R v6 (R v2 (R v5 (R (R (R (R (R v6 (R v2 (R v5 (R (R v126 (R (R v238 v409 126) v417 58) 122) v34 108) 112) 106) 26) v764 110) (R v5 (R v6 (R (R (R v2 (R (R (R v126 (R v765 v4317 128) 122) (R v6 (R (R v5 v764 112) v340 10) 26) 110) v34 108) 106) v530 80) v340 10) 26) 112) 124) v530 80) v340 10) 112) 106) 26) v42 90) 74) v34 108) 112) 106) 26) v42 90) 60
    have v782:= R v2 (R v5 (R v10 (R (R (R v341 v296 116) v34 108) v208 104) 100) 112) 106
    have v420:= R v101 (R v342 v316 91) 75
    have v245:= R v760 v380 44
    have v40:= R (R v6 v340 26) v4535 90
    have v237:= R v0 (R v2 (R v126 (R (R v238 v558 58) v142 90) 122) 106) 60
    have v784:= R v180 v471 91
    have v536:= R v2 (R v5 (R (R v10 (R (R v206 (R (R (R v0 (R (R (R (R v5 (R v2 (R (R v10 (R (R v206 (R (R (R v0 (R v341 (R (R v4 (R (R (R (R v11 (R (R (R (R v163 (R v109 (R (R (R (R (R (R v25 (R v72 (R (R (R v11 (R v10 (R (R v341 (R v4 (R v0 (R (R (R v206 (R (R (R v420 (R (R v50 (R (R (R v154 (R v107 (R (R (R (R v15 (R v633 v405 95) 87) v628 83) v780 119) v4540 23) 19) 55) v37 148) v161 191) 188) v380 44) 43) v317 71) v205 76) 68) v216 59) v273 52) 60) 20) 116) v208 104) 100) 63) (R (R v420 v245 43) v102 16) 24) (R (R (R (R v38 (R v15 (R (R (R v251 (R v4559 v4560 83) 91) v638 85) v286 90) 87) 94) v343 23) v781 95) v182 32) 31) 93) 39) v186 78) v254 79) v413 109) v270 47) v421 103) 110) 111) v51 128) v317 71) v205 76) 63) v145 127) v534 64) v273 52) 20) v287 84) 116) 60) v782 124) v362 80) 68) v208 104) 100) v34 108) 106) 112) v784 123) v145 127) v216 59) 60) v782 124) v362 80) 68) v208 104) 100) v34 108) 112) 106
    have v535:= R v4 (R v192 (R v107 (R (R v15 (R (R v38 (R (R v6 v140 26) v286 90) 94) v405 95) 87) v151 23) 19) 18) 20
    have v318:= R v6 v59 90
    have v423:= R v2 (R v536 (R (R v4 (R (R (R (R (R v5 (R (R (R v4 (R (R (R (R (R v11 (R (R (R v236 (R v109 (R (R (R (R v72 (R (R v535 (R (R v50 (R v318 (R (R (R v6303 v411 44) v99 58) v53 59) 26) 124) v37 188) 148) v168 24) 93) v186 78) v254 79) v413 109) 110) 111) v51 128) v14 104) 63) v145 127) v411 44) v216 59) v27 52) 20) v534 64) v34 108) 112) (R v5 (R (R (R v11 (R (R v4 (R (R (R (R (R (R v50 (R v458 v371 160) 188) (R (R (R v342 v4658 43) v4660 91) v4662 76) 124) v216 59) v534 64) v33 16) v134 24) 20) v182 31) 63) v145 127) v34 108) 112) 32) (R v2 (R v5 (R (R (R (R (R v180 v4621 124) v471 91) v216 59) v145 127) v34 108) 112) 106) 123) v27 52) v411 44) 20) v287 84) 36) 106
    have v788:= R v175 (R (R v6 v256 26) v59 90) 30
    have v504:= R v44 v780 119
    have v165:= R v337 v40 10
    have v212:= R v4928 (R v84 v4927 129) 138
    have v31:= R v5 (R (R v536 (R (R v4 (R v2 (R v5 (R (R (R (R (R v11 (R (R v0 (R (R v163 (R v109 (R (R (R (R (R (R (R v25 (R v72 (R (R (R (R (R (R (R v535 (R (R (R (R v110 (R (R (R v420 (R (R (R (R v19 (R (R v215 v504 55) v344 7) 16) v97 35) v36 11) v127 44) 43) v790 123) v345 116) 122) v165 74) v4804 167) v222 140) 148) (R v16 (R (R v789 v393 116) v14 104) 38) 52) v58 76) v59 90) v168 24) (R v5 (R v2 (R (R (R (R v0 (R (R v163 (R (R v25 (R (R (R v11 (R v536 (R (R v4 (R (R (R (R (R (R v2 (R v5 (R (R (R v11 (R (R (R (R v4 (R (R (R (R v0 (R (R (R v2 (R v5 (R (R (R (R (R v0 (R (R v163 (R (R v25 (R (R (R v318 (R v11 (R (R (R v4 (R (R (R v175 (R (R (R v192 (R v107 (R (R v154 (R v335 (R (R (R (R v84 (R (R (R v210 v276 177) v520 57) v537 53) 129) v538 3) v4691 51) v4693 50) 61) 55) v532 2) 19) 18) v785 191) v786 148) 160) v256 30) v134 24) 20) v182 31) v422 64) 63) 26) v270 47) v33 16) 39) v421 103) 111) v204 128) 124) v423 60) v14 104) v145 127) v34 108) 112) 106) v287 84) (R (R v788 (R (R v0 (R (R v101 (R v4 (R (R (R v107 (R (R v342 v294 76) v4731 91) 19) v786 148) v134 24) 20) 75) v539 123) 124) v34 108) 160) v540 43) 59) 124) v423 60) v33 16) v134 24) 20) v287 84) v182 31) v422 64) 63) v145 127) v34 108) 112) 106) (R (R (R v11 (R v788 v422 64) 63) (R (R (R v154 (R (R (R v101 (R v420 v294 76) 75) v540 43) v539 123) 59) v504 55) v785 191) 160) v393 116) 52) v422 64) v182 31) v134 24) v33 16) 20) v287 84) 36) 63) v145 127) v270 47) 39) v421 103) 111) v204 128) 124) v423 60) v14 104) v34 108) 106) 112) 32) v177 40) 93) 39) v111 102) v186 78) v254 79) v413 109) v270 47) v421 103) 110) 111) v204 128) 124) v423 60) 63) v145 127) v14 104) v409 126) v34 108) 112) 106) 20) v287 84) 36) v26 80) 112
    have v816:= R v2 (R (R v79 v165 74) v142 90) 106
    have v194:= R v797 v297 24
    have v159:= R v4 v194 20
    have v801:= R (R v416 v120 91) v70 11
    have v428:= R (R v2 (R (R v31 (R (R (R (R (R (R v11 (R (R (R v11 (R (R (R v162 (R v348 (R v190 (R (R (R (R (R v416 (R (R (R (R v419 (R v544 (R v543 (R (R (R v25 (R (R v247 v149 47) v150 40) 39) v5025 112) v112 103) 61) 119) 125) v798 95) v545 109) v250 93) 79) v120 91) v21 176) v129 44) v36 11) 140) 75) 43) v13 16) v277 123) 127) (R (R (R (R (R v25 (R (R (R v156 (R v190 (R (R v247 v21 176) v129 44) 140) 43) v801 75) v150 40) 39) v166 47) v426 103) v547 79) v137 112) 111) v13 16) 127) v58 76) v803 63) v804 128) v805 46) (R (R v110 (R v126 (R (R v165 v239 76) v427 78) 110) 74) v531 122) 126) 48) v167 108) 106) v59 90
    have v819:= R (R v19 (R (R v101 v70 75) v190 43) 11) v13 16
    have v203:= R (R (R (R v10 v341 100) (R (R v10 v296 100) v23 36) 116) v23 36) v268 104
    have v812:= R v25 (R (R v290 (R v416 v811 79) 71) v70 11) 103
    have v551:= R v16 (R v139 v743 104) 102
    have v814:= R v75 (R v213 (R v551 v370 38) 46) 112
    have v542:= R (R v11 v166 127) v119 63
    have v552:= R (R (R v348 v801 75) (R (R (R v11 (R (R (R v187 v226 43) v119 111) v211 75) 63) v779 91) v277 127) 123) v542 111
    have v843:= R v211 v5264 91
    have v288:= R v5265 (R v341 v298 104) 68
    have v555:= R v31 (R v2 (R (R (R (R v126 (R (R v79 (R (R (R (R v816 (R (R (R (R (R v18 (R v814 v21 176) 140) v13 16) (R (R v10 (R v288 v345 116) 100) v815 36) 44) v552 47) v553 79) 78) v525 70) v58 76) v40 10) 74) v142 90) 122) v428 64) v203 40) v167 108) 106) 48
    have v755:= R v10 (R v288 v296 116) 100
    have v817:= R v165 v427 78
    have v554:= R v2 (R (R (R (R v110 v817 74) v345 122) v58 76) v59 90) 106
    have v822:= R v2 (R (R v555 (R v31 (R (R v10 (R v288 v554 116) 100) v815 36) 48) 110) v167 108) 106
    have v262:= R v25 v290 103
    have v46:= R (R v2 (R v31 (R v555 (R (R (R (R (R (R (R (R v31 (R v2 (R (R (R v110 (R (R v555 (R (R (R (R (R (R (R v819 (R (R v213 (R v43 (R v552 (R (R (R v342 (R v348 (R (R v262 v811 71) v149 39) 75) 43) v349 104) v235 111) 79) 112) 47) v21 176) 140) v790 123) v58 76) v120 91) v13 16) v203 40) v35 46) 110) v428 64) 122) v822 44) v167 108) 106) 48) (R (R (R (R v11 (R (R (R (R (R v18 (R (R v213 (R v43 (R v552 (R (R (R v25 (R v290 v823 71) 103) v349 104) v193 39) 79) 112) 47) v21 176) 140) (R (R v187 (R (R (R (R (R (R v352 (R v75 v21 176) 140) v226 47) v129 44) v36 11) v550 112) v13 16) 43) v771 75) 76) v13 16) v203 40) (R (R v43 (R (R v18 v58 76) v21 140) 176) v235 112) 111) 63) (R v2 (R (R (R (R v5415 v554 116) v5417 128) v277 123) v167 108) 106) 127) v40 10) v5436 122) 74) v13 16) v428 64) v203 40) v167 108) (R v31 (R (R (R (R v2 (R (R (R (R (R (R v2 (R (R (R (R v43 (R v75 (R (R v126 (R (R v79 (R (R (R (R v16 (R (R v139 (R (R v25 (R (R v162 v149 43) v5143 111) 39) v810 103) 104) (R (R v525 (R (R v348 v5126 111) (R v6 (R (R v337 v771 76) v340 10) 26) 75) 76) v744 78) 70) 102) v330 38) v40 10) v813 123) 74) v142 90) 122) v35 110) 47) 46) v13 16) v203 40) v167 108) 106) v24 44) (R (R (R (R (R v342 (R v11 (R (R v126 (R (R (R (R (R v187 v812 75) (R (R v213 v193 47) v148 64) 39) v349 104) v235 111) v35 46) 110) v813 122) 63) 123) (R v589 v807 43) 127) v5181 91) v807 43) v5184 76) 112) v13 16) v203 40) v167 108) 106) v24 44) (R (R (R (R v2 (R (R (R v110 (R (R v18 v239 76) v40 10) 74) v13 16) v167 108) 106) v24 44) v769 122) v21 140) 176) v428 64) 48) 60) v35 46) 110) 48) 106) v822 44
    have v833:= R (R v5593 v542 47) v235 112
    have v835:= R (R (R (R v162 (R (R v213 (R v43 (R (R (R (R (R v348 v812 75) v5586 91) v550 76) v349 104) v149 39) 112) 47) v129 44) 43) v833 111) v35 46) v13 16
    have v98:= R v10 v288 100
    have v750:= R (R v0 (R (R (R (R v30 (R (R v835 (R v43 (R (R v180 v834 91) v5603 127) 112) 123) v20 176) 188) v53 59) v13 16) v24 44) 60) v35 46
    have v836:= R (R v19 (R v156 v70 75) 11) v190 43
    have v838:= R v31 (R v98 (R (R (R v0 (R (R (R v2 (R v79 (R v110 (R (R (R (R (R v11 (R (R v30 (R (R (R (R v819 (R (R v187 (R v180 v4180 91) 75) v833 111) 123) v190 43) v20 176) v22 140) 188) v53 59) 63) (R v0 (R (R (R v836 (R v0 (R (R (R (R v835 (R v30 v399 59) 123) v22 188) v21 176) v24 44) 60) 140) v13 16) v24 44) 60) 127) (R v0 (R (R (R (R v98 (R (R (R v11 (R (R v0 (R (R (R v43 (R (R v156 v294 75) v550 43) 112) v13 16) v24 44) 60) v35 46) 127) v750 63) v23 40) 36) (R (R v30 (R (R (R v101 v294 75) v88 123) v29 43) 59) v20 188) 176) v24 44) v558 58) 60) 76) v558 58) v35 46) 122) 110) 106) v13 16) v24 44) 60) v46 124) v23 40) 36) 48
    have v241:= R v2 (R v126 (R v237 v774 126) 122) 106
    have v824:= R v16 v758 38
    have v837:= R v45 v824 118
    have v873:= R (R (R (R v6616 v6617 125) v729 110) v559 111) v839 45
    have v338:= R v31 (R (R v0 (R (R v838 (R (R v2 (R v838 (R (R v31 (R v98 (R (R (R v0 (R (R (R v18 (R (R (R (R v30 (R v241 (R (R (R v43 (R (R (R v837 v349 104) v111 102) v498 128) 112) (R (R (R (R v43 (R v16 v147 38) 40) v336 102) v188 112) v35 46) 126) v35 46) 110) 58) (R (R (R (R (R v189 (R v11 (R v162 v166 111) 127) 47) v88 123) v29 43) v53 63) v216 112) 59) v22 188) v21 176) 140) v13 16) v24 44) 60) v46 124) v23 40) 36) 48) v40 10) 74) 106) v239 76) 74) v80 64) 60) v46 124) 48
    have v842:= R v836 v13 16
    have v500:= R (R (R v10 v206 100) v23 36) v268 104
    have v57:= R (R (R (R v2808 (R v2807 v138 60) 36) (R (R v2802 v393 36) v273 60) 20) v826 84) v669 100
    have v831:= R v238 v417 58
    have v105:= R v6 (R v0 (R v2 (R v79 (R v110 (R v831 v728 126) 122) 110) 106) 60) 26
    have v844:= R v211 v316 91
    have v444:= R v2 (R v110 (R v105 v852 90) 122) 106
    have v85:= R v31 (R (R v0 (R (R (R v2 (R v338 (R (R (R v11 (R (R (R v50 (R (R (R (R v79 (R (R (R (R (R v50 (R (R (R v187 (R v19 v70 11) 75) v22 140) v760 43) 188) (R (R v128 v235 112) v119 47) 111) (R v750 (R (R v500 (R v10 v205 100) 68) v23 36) 40) 76) v35 46) v444 58) 110) (R v0 (R v11 (R (R (R (R (R (R v352 (R v18 (R (R (R (R v101 (R v187 (R (R v180 (R (R v75 v834 112) v119 47) 91) v500 40) 111) 123) v5912 68) v70 75) v36 43) 76) 11) v40 10) v13 16) v24 44) v148 64) v53 59) 63) 60) 74) v20 176) v22 140) 188) v53 59) v148 64) 63) (R (R v338 (R (R v31 (R v0 (R (R v2 (R (R v105 (R (R v165 (R v842 (R (R (R (R (R v170 (R (R v156 v844 75) v29 43) 59) v241 58) v22 188) v427 110) v553 79) 140) 78) v239 76) 74) (R (R v0 (R v31 (R (R (R v338 (R (R (R v338 (R v31 (R (R (R (R (R v0 (R (R v842 (R (R (R (R (R v38 (R v4 (R (R (R (R (R v156 (R v162 (R v211 v5773 79) 111) 75) (R (R v50 v399 59) v277 124) 123) v841 43) v273 52) v609 64) 20) 32) v42 84) v286 94) v32 91) v22 188) 140) v24 44) 60) v54 128) v64 76) (R v2 (R v31 (R v142 (R (R v338 (R (R (R (R (R (R (R (R v0 (R (R (R (R (R (R v4 (R v156 (R (R v190 (R v183 (R (R v206 (R (R v247 (R (R v262 v149 39) v166 111) 47) v23 40) 36) v21 176) 100) 140) v273 52) 43) 20) v211 75) v42 84) v32 91) v13 16) v24 44) 60) v485 79) v184 76) v5762 112) v5764 104) v362 68) v461 71) v46 124) 116) v35 46) 110) 48) 106) 80) v46 124) 48) 116) (R (R v31 (R (R v0 (R (R (R v156 v841 43) v843 75) v24 44) 60) v64 76) 48) v160 79) 95) v57 52) 116) v46 124) v80 64) 48) 60) v46 124) 90) 106) v24 44) 60) 48) v57 52) 116) v46 124) 127) v57 52) 116) 106) v13 16) v24 44) 60) v46 124) 48
    have v858:= R (R v87 v784 123) v119 111
    have v125:= R (R v6 v417 26) v852 90
    have v566:= R v25 (R (R v527 v5591 71) v275 104) 103
    have v663:= R (R v84 (R v243 v773 14) 2) v276 129
    have v869:= R v0 (R v11 (R v858 v53 59) 63) 60
    have v95:= R v31 (R v2 (R v85 (R (R v10 (R (R (R (R (R v0 (R (R (R v11 (R (R (R v2 (R (R v0 (R v11 (R (R v31 (R (R (R v85 (R (R (R (R (R v30 (R (R v10 (R v50 (R (R (R (R (R v63 (R (R v43 (R (R (R (R (R (R v18 (R v19 (R (R (R (R (R (R (R (R v11 (R (R v11 (R v353 (R v335 (R (R (R v15 (R (R v566 (R (R v210 (R (R (R v84 (R v209 v773 14) 2) v518 141) v276 129) 177) v537 53) 39) v403 119) 87) v4433 29) v343 23) 31) 55) 63) (R v859 v663 177) 61) 63) v864 57) v869 47) (R v2 (R (R v63 (R (R v11 (R (R (R v10 (R (R (R (R v212 (R (R v308 (R (R (R (R v11 (R v353 (R v335 (R (R v15 (R (R v566 (R (R (R v6152 (R v210 (R v6145 v6146 169) 177) 41) v537 53) v6156 37) 39) v403 119) 87) v343 23) 31) 55) 63) v839 109) v519 61) v864 57) 35) v124 34) 2) v6182 47) v865 14) v23 40) 36) v148 64) v53 59) 63) v35 46) 110) v125 122) 106) 45) v99 26) v264 3) v265 15) v70 75) 11) 10) v190 43) v6245 173) v279 164) v21 140) v667 191) 176) v35 46) 110) v13 16) v23 40) v324 51) v202 50) 52) 36) v125 122) 58) (R v0 (R v11 (R (R (R v10 (R (R (R (R (R (R (R v19 (R v189 (R v858 v70 75) 47) 11) v190 43) v20 176) v22 140) v13 16) v24 44) v23 40) 36) v148 64) v53 59) 63) 60) 188) v73 76) v56 100) v34 112) 108) v148 64) v24 44) 48) v53 59) 63) 60) v46 124) 106) (R (R v18 (R (R v189 (R (R (R (R v869 (R v25 (R (R v290 (R v844 v823 79) 71) v275 104) 103) 75) v119 111) v193 39) v226 43) 47) v21 176) 140) v40 10) 74) v148 64) 63) v13 16) v24 44) 60) v46 124) v34 112) v73 76) v23 40) 36) v56 100) 108) 106) 48
    have v293:= R v6301 v275 104
    have v870:= R v293 v112 119
    have v431:= R v25 v870 103
    have v179:= R v25 (R v870 v426 111) 103
    have v871:= R (R v30 (R (R v6 v42 90) v99 26) 58) v20 188
    have v874:= R v95 (R v31 (R v2 (R v85 (R (R v10 (R (R (R (R (R v0 (R (R (R (R (R v50 (R (R (R v19 (R v189 (R (R (R (R v87 (R v25 (R v293 v6326 119) 103) 123) v193 39) v166 111) v70 75) 47) 11) v20 176) v22 140) 188) v245 43) (R v95 (R v31 (R v2 (R v85 (R (R v10 (R (R (R (R v0 (R (R (R (R v4 (R (R v75 v871 176) (R (R v431 v193 39) v166 111) 47) 84) v27 20) v13 16) v24 44) 60) v46 124) v34 112) v23 40) 36) v56 100) 108) 106) 48) 127) 52) v13 16) v24 44) 60) v46 124) v34 112) v73 76) v23 40) 36) v56 100) 108) 106) 48) 127
    have v690:= R v44 v54 128
    have v875:= R v10 (R v0 (R v293 (R (R (R (R v50 (R (R (R v106 (R v189 v6353 47) 35) v20 176) v67 164) 188) v24 44) v23 40) (R (R v690 v275 104) v138 116) 52) 39) 60) 36
    have v866:= R (R v63 v125 122) v40 74
    have v783:= R v432 (R v44 (R (R v757 v164 102) v65 54) 104) 118
    have v878:= R v2 (R v0 (R (R (R v238 (R (R (R (R v568 (R (R v685 (R (R v3906 (R v3905 v737 24) 6) v6454 21) 61) v6457 54) 50) v876 18) v6461 30) v330 38) 90) v124 2) v125 58) 60) 106
    have v436:= R (R v95 (R v31 (R v2 (R v85 (R (R v10 (R (R (R (R (R v0 (R (R (R (R v25 (R (R v50 (R (R (R (R v18 (R v19 (R v106 (R v92 (R (R v43 (R v189 (R (R (R (R (R (R (R (R v84 (R v63 (R v212 (R (R v209 (R (R v2 (R v0 (R (R v10 (R (R v50 (R (R (R v92 (R (R v84 (R (R (R (R (R (R (R v878 (R (R v2 (R (R (R (R (R v6479 (R (R v568 (R v517 (R (R (R v15 (R (R (R v872 (R v38 v877 94) 125) (R (R v72 v2800 78) v485 79) 80) v122 95) 87) v258 32) v214 23) 24) 38) v6478 50) 18) v6482 30) v6484 93) v223 128) v6487 90) 106) v873 109) 126) v118 190) v433 136) v511 150) v563 154) v20 176) v569 162) 129) v124 2) 34) v331 3) v67 164) 188) v23 40) 36) v125 58) 60) 106) v641 25) 29) v412 141) 26) 122) 129) v570 14) v879 45) v35 110) v124 2) v6520 7) v265 15) v40 74) 47) 46) v331 3) 34) 35) 11) 10) v20 176) v67 164) v22 140) 188) (R v31 (R v2 (R v85 (R (R (R (R (R v0 (R (R (R v95 (R (R v25 (R (R v10 (R (R (R v2 (R v85 (R (R v10 (R (R v0 (R (R v31 (R (R v95 (R (R (R (R v43 (R (R v44 (R (R v16 v370 38) v164 102) 104) v54 128) 46) v13 16) v24 44) v23 40) 127) v34 112) 48) v138 116) 60) v46 124) 36) v56 100) 108) 106) (R (R (R (R v18 (R v30 (R (R (R v63 (R (R v783 v54 128) (R (R (R (R (R v16 (R v432 (R (R (R v15 (R v872 (R (R v72 v6385 93) v6387 79) 95) 87) v6391 125) v214 23) 118) 38) v223 128) v336 102) v730 78) v873 109) 126) 110) v125 122) v40 74) 58) 10) v285 136) v20 188) v21 140) 176) v138 116) 36) v874 63) 39) v875 103) 127) v56 100) v24 44) 60) v46 124) v73 76) v13 16) v34 112) 108) 106) 48) 52) 39) v875 103) v13 16) v24 44) 60) v46 124) v34 112) v73 76) v23 40) 36) v56 100) 108) 106) 48) 127) v874 63
    have v571:= R v144 v200 24
    have v882:= R (R (R (R v19 (R (R v3084 v3085 7) v6643 131) 140) v6646 19) v747 35) v264 11
    have v881:= R (R (R v43 (R (R (R v16 (R (R v139 (R v571 v321 6) 70) v164 104) 102) v214 38) v35 110) 46) v21 176) v437 136
    have v885:= R v2 (R (R (R v0 (R (R (R (R (R v0 (R v2 (R v63 (R (R v30 (R v571 v433 136) 188) v125 58) 122) 106) 60) (R (R v43 (R v571 v285 136) 176) v35 46) 110) v883 6) v13 16) v24 44) 60) v61 7) v40 74) 106
    have v898:= R (R v212 v883 2) v6772 14
    have v900:= R v888 (R (R v516 (R v402 (R (R v514 v886 57) v515 313) 53) 939) v887 309) 929
    have v897:= R v896 (R v895 (R v212 (R v894 (R (R v893 (R v6814 (R v892 (R (R v891 (R (R v890 (R (R v889 (R (R v6800 (R (R v6796 (R (R v6792 (R (R v6788 (R (R v6784 (R (R v6780 (R v6778 v6779 786) 776) v6783 796) 766) v6787 806) 756) v6791 816) 746) v6795 826) 735) v6799 836) 724) v6803 846) 714) v6806 856) 704) v6809 866) 693) v6812 876) 683) 301) 672) v865 45) 661) 14) 258) 259
    have v439:= R v95 (R v31 (R v2 (R v85 (R (R v10 (R (R (R (R (R v0 (R (R (R (R (R v95 (R v31 (R v2 (R v85 (R (R v10 (R (R (R (R (R v0 (R (R (R v436 (R v179 (R (R v15 (R (R (R v18 (R v19 (R (R (R (R v84 (R (R v31 (R (R (R v0 (R (R v2 (R v85 (R (R (R v10 (R v95 (R (R v436 (R v179 (R (R v15 (R (R (R (R (R v95 (R v31 (R (R v2 (R v85 (R (R v436 (R v179 (R (R v15 (R (R v0 (R (R v10 (R (R v50 (R (R (R v92 (R (R v84 (R (R v568 v214 38) v569 162) 129) v331 3) 34) v67 164) v433 136) 188) v23 40) 36) v24 44) 60) v13 16) 23) v76 87) 39) 119) v56 100) 108) 106) v46 124) 48) 127) (R (R (R v18 v881 140) (R v2 (R (R v95 (R v31 (R (R v85 (R (R (R v436 (R v179 (R (R v15 (R (R (R v0 (R (R (R v10 (R (R v84 (R (R (R v43 (R v189 (R (R (R (R (R v63 (R v209 (R (R (R v30 (R (R (R v766 v6595 21) v200 24) v6598 151) 188) v6601 31) v125 58) 29) 122) v880 15) v570 14) v879 45) v35 110) 47) 46) (R v31 (R (R v4 (R v0 (R v871 v24 44) 60) 84) v46 124) 48) 176) v412 141) 129) v23 40) 36) v89 55) v24 44) 60) v13 16) v61 7) 23) v76 87) 39) 119) v56 100) v34 112) 108) v46 124) 48) 127) v40 74) 106) 10) v27 20) 52) v23 40) v61 7) v882 3) 23) v76 87) 39) 119) v34 112) 127) 36) v56 100) v73 76) 108) 106) v24 44) 60) v46 124) v13 16) 48) (R (R (R (R v50 (R (R (R (R (R v92 (R v43 (R v189 (R (R (R (R (R v16 (R v63 (R v212 (R v209 (R (R v878 (R v629 v169 118) 126) v164 104) 29) 26) 122) 102) v884 45) v570 14) v35 110) v572 38) 47) 46) 34) v20 176) v67 164) v511 150) v118 190) 188) v202 52) v569 162) v412 141) 50) 129) v885 2) v265 15) v40 74) 11) 10) (R (R v881 v23 40) v61 7) 140) v882 3) 23) v76 87) 39) 119) v13 16) v24 44) 60) v46 124) v34 112) v73 76) v23 40) 36) v56 100) 108) 106) 48) 127) (R (R (R (R (R v75 (R v25 (R (R (R (R v18 (R v19 (R v50 (R v30 (R (R (R (R (R (R (R (R v574 (R v328 (R v351 (R v63 (R (R (R (R (R (R (R v897 (R (R (R (R v44 (R v432 (R (R v16 (R v267 v524 54) 38) v164 102) 118) 104) v54 128) (R (R v15 v885 23) v76 87) 119) v124 34) 2) v476 887) v438 897) v573 908) v898 6) v99 26) v35 46) 110) 306) 307) 271) v125 122) v138 116) v202 50) v324 51) v264 3) v265 15) v40 74) 58) 52) 11) 10) v899 166) v20 188) v21 140) 39) 176) v547 79) v426 103) v166 47) v559 109) 111) v900 919) v13 16) v24 44) 60) v46 124) v34 112) v73 76) v23 40) 36) v56 100) 108) 106) 48) 127
    have v903:= R v95 v54 127
    have v915:= R v212 v124 2
    have v901:= R v16 (R v267 (R v6881 (R (R (R v334 v635 53) v572 50) v124 2) 37) 34) 38
    have v171:= R v843 v798 79
    have v74:= R v2 (R (R v31 (R (R v0 (R (R v95 (R v179 (R (R v0 (R v439 (R (R (R (R (R (R v31 (R v2 (R v85 (R (R v10 (R (R (R (R (R (R (R (R (R v0 (R v439 (R (R v328 (R (R (R (R (R v95 (R v31 (R v2 (R v85 (R (R v10 (R (R (R (R (R (R (R (R v87 (R v544 v171 95) 75) (R (R (R (R v75 (R (R (R (R (R (R v95 (R v179 (R (R v0 (R v439 (R (R (R (R (R (R v31 (R v2 (R v85 (R (R v10 (R (R (R (R (R (R (R (R (R (R (R (R v18 (R v19 (R (R (R (R v87 (R (R (R v44 (R v432 (R (R v16 (R (R v16 (R v10 (R (R v0 (R (R (R v901 (R (R (R (R v898 (R (R v247 (R (R (R (R v144 (R v308 (R v861 v7975 37) 34) 6) v656 167) v279 164) v285 136) 176) (R (R v77 (R v483 (R (R (R (R v3901 (R v308 (R (R v334 v404 3) v3899 53) 35) 37) v232 40) v6886 34) v202 50) 61) 52) v99 58) 35) 26) v6895 2) v737 24) v767 7) 6) v370 46) v65 54) 60) v23 40) 36) 38) (R (R (R (R v15 (R v901 (R (R (R v6907 (R v63 v902 122) 125) v35 110) v122 95) 46) 87) v121 6) v214 23) v305 54) 126) 38) v164 102) 118) 104) v426 103) v166 47) 111) v264 3) v70 75) v40 74) 11) 10) v279 164) v285 136) v899 166) v20 188) v21 140) v6935 190) v13 16) v24 44) v34 112) v73 76) v23 40) 36) v56 100) 108) 106) 48) v53 63) v29 43) v565 57) v575 51) v88 123) 59) 60) v46 124) 39) 127) v903 128) (R v18 (R v19 (R (R (R (R (R v77 (R v92 (R v574 (R (R (R v351 (R (R (R v897 v476 887) v99 26) v438 897) 306) v124 2) v6967 50) 271) 34) 58) v264 3) v265 15) v40 74) v57 52) 11) 10) 116) v279 164) v20 188) v21 140) 176) v547 79) v166 47) v559 109) 111) v903 128) v13 16) v24 44) v34 112) v73 76) v23 40) 36) v56 100) 108) 106) 48) 127) v53 63) v29 43) v88 123) v573 908) 307) v575 51) 59) 60) v46 124) v900 919) (R (R (R v15 (R (R (R v31 (R (R (R v0 (R (R v2 (R v85 (R (R (R v10 (R v95 (R v179 (R (R v15 (R (R (R v439 (R (R (R v75 (R (R (R v19 (R (R (R v386 v200 24) v618 19) v604 31) 11) v7018 151) v21 140) 176) v34 112) v23 40) 59) v89 55) v61 7) 23) v76 87) 39) 127) 36) v56 100) v73 76) 108) 106) v24 44) 60) v46 124) v13 16) 48) (R (R (R (R v87 (R (R (R v19 (R v419 (R (R (R (R (R v43 (R (R (R v211 (R (R (R (R (R (R v6 (R (R v543 (R (R (R (R (R v77 (R v209 (R (R v210 v518 177) v202 50) 141) 52) v7081 53) v856 29) v7084 58) v7086 14) 61) (R (R (R (R v38 (R v16 (R v4 (R (R (R (R v797 v802 52) v169 118) v164 104) v440 24) 20) 102) 32) v42 84) v214 38) v379 94) 126) 90) (R v15 (R v0 (R (R (R v2 (R (R v77 (R (R (R v4 (R (R (R v63 (R v238 (R (R (R v45 (R v38 (R (R (R v16 v517 38) v440 24) v164 102) 32) 104) v877 94) v902 118) 126) 122) v165 74) v42 90) 84) v27 20) v138 116) 52) v99 58) 106) v13 16) v24 44) 60) 23) 26) v7094 80) v545 109) v553 78) v250 93) 79) v316 91) v35 110) 46) v22 188) v21 176) v222 148) v437 136) 125) 140) v171 95) v70 11) 75) v880 15) v884 45) v166 111) 47) v61 7) 23) v76 87) v904 128) 119) v13 16) v24 44) v34 112) v73 76) v23 40) 36) v56 100) 108) 106) 48) v53 63) v29 43) v88 123) v575 51) v565 57) 59) 60) v46 124) 39) 127) v80 64) 60) v46 124) 48) (R (R (R v10 (R v4 (R (R v288 v199 116) v56 108) 84) 100) v339 20) v448 36) 4) 106
    have v818:= R v472 v244 104
    have v906:= R v10 (R v818 v199 116) 100
    have v12:= R (R (R (R v4 v906 84) v339 20) v448 36) v7171 68
    have v100:= R v50 (R v170 v7177 58) 64
    have v908:= R v19 (R v282 (R (R (R (R v107 (R v192 (R v105 (R (R (R v212 v876 26) v7180 2) v538 3) 90) 18) 19) v40 74) v314 14) v102 24) 10) 16
    have v146:= R v5 (R (R (R v8 (R (R v2 (R v10 (R (R (R v98 (R v206 (R (R (R v4 (R (R (R v0 (R (R (R v100 (R (R v908 v37 148) v22 140) 188) v380 44) v29 59) 60) v57 52) v296 124) 20) v205 76) v310 84) 68) 116) v191 108) v208 104) 100) 106) v36 11) 43) v74 107) v12 4) 112
    have v909:= R (R (R (R (R v8 (R (R v2 v908 106) v36 11) 43) v74 107) v12 4) v22 140) v37 148
    have v441:= R v0 (R v146 (R (R (R v183 v7245 84) (R v0 (R v146 (R (R (R v8 (R (R (R v100 (R (R v5 (R (R v8 (R v146 (R (R v2 (R (R v909 (R (R v5 (R v2 (R (R v8 (R v146 (R (R (R v909 (R v105 v64 90) 76) v191 108) v127 44) 36) 43) v74 107) 106) 112) v239 74) 76) v191 108) 106) v127 44) 36) 43) v74 107) 112) v199 84) 188) v127 44) v29 59) 43) v74 107) v138 52) 36) 60) 100) v138 52) 36) 60
    have v429:= R v5 (R v2 (R v237 (R v409 (R v79 (R (R (R v165 v295 76) v7255 78) v142 90) 74) 80) 126) 106) 112
    have v912:= R (R v4 (R (R v0 (R v146 (R (R (R v8 (R (R (R v5 (R (R v2 (R v429 (R (R v16 (R v100 (R (R (R (R v92 (R v106 (R (R (R (R v8 (R v146 (R (R (R (R v2 (R v19 (R v282 (R (R (R (R v212 (R v110 (R v105 v7262 90) 122) 26) v40 74) v314 14) v124 2) 10) 16) 106) v36 11) v12 4) v127 44) 36) 43) v74 107) (R (R v105 v239 74) (R v4 v7278 84) 90) 76) v910 3) 35) 34) v67 164) v22 140) v232 40) 188) 38) v111 102) 110) 106) v12 4) 112) v127 44) v29 59) 43) v74 107) v138 52) 36) 60) v199 100) 84) v441 20
    have v442:= R v0 (R v146 (R (R (R v8 (R (R v5 (R (R (R v2 (R (R (R v4 (R (R v912 (R (R (R (R (R v4 (R (R v2 (R v5 (R v912 (R (R (R (R v4 (R (R (R v0 (R v146 (R (R (R v8 (R (R (R (R (R v6 (R (R v6 (R v0 (R v2 (R v100 (R (R (R (R v282 (R v63 v40 74) 10) v238 122) v22 140) v99 58) 188) 106) 60) 26) (R (R v68 (R (R (R v0 v100 60) v127 44) (R (R (R (R (R (R v19 (R v282 (R (R (R (R (R v92 (R v106 (R (R (R (R (R v84 (R v25 (R (R (R (R (R (R (R (R (R v11 (R v754 (R v38 (R (R v346 (R v719 (R v7326 (R (R v7323 (R (R v622 (R (R (R v210 (R v718 (R (R v16 v169 102) v572 38) 118) 50) v384 119) v7320 53) 55) v469 61) 45) v561 57) 23) 25) 19) v781 31) 95) 41) 63) v615 94) v474 47) v292 127) v911 79) v7339 109) v7341 147) v821 169) v276 177) 103) 129) v78 91) v97 39) v7349 51) v910 3) 35) 34) v7354 2) v33 32) v91 40) v7358 83) 10) 16) v414 171) v67 164) v721 155) v22 140) v161 191) 188) 111) v327 128) 126) 26) v36 11) v12 4) v127 44) v29 59) 43) v74 107) v138 52) 36) 60) v14 104) v199 100) 84) v441 20) v130 76) v158 110) 108) 112) 106) v42 90) 84) v441 20) (R (R (R (R (R v19 (R v551 (R (R (R v106 (R v262 v97 39) 35) v232 40) v225 164) 38) 140) v7407 111) v492 70) v461 71) v62 16) 80) v158 110) v130 76) 108) v199 100) 84) v441 20) v14 104) 106) v36 11) v12 4) 112) v127 44) 43) v74 107) v138 52) 36) 60
    have v221:= R v4 (R v535 v168 24) 20
    have v133:= R v304 v76 119
    have v443:= R v2 (R v5 (R (R (R (R (R v837 v51 128) v442 116) v111 102) v14 104) v188 126) 112) 106
    have v918:= R v5 (R v2 (R (R v429 (R (R (R (R (R v8 (R v0 (R (R v146 (R (R (R (R (R v68 (R (R v15 (R (R v8 (R (R v25 (R (R (R (R v356 (R (R (R v19 (R (R v215 (R v44 v403 119) 55) v344 7) 16) v916 167) v354 140) 171) v557 47) v97 35) v177 40) 39) v127 44) 43) (R v300 v913 119) 103) 87) (R v5 (R (R (R (R (R v68 (R (R (R v8 (R v0 (R (R v146 (R (R (R (R v5 (R (R (R (R (R v68 (R v25 (R (R v11 (R (R v5 (R (R (R (R (R v68 (R (R v11 (R (R v2 (R v429 (R (R (R (R v8 (R v0 (R (R v146 (R (R (R (R v44 (R (R (R v11 (R v0 (R v2 (R v154 (R (R (R v282 (R v30 v866 58) 10) v161 188) v446 140) 191) 106) 60) 63) v201 64) v384 55) 119) v36 11) v12 4) v127 44) 36) v29 59) 60) 43) v74 107) v442 116) v130 76) 108) 106) v474 47) 63) v292 127) 111) v26 80) v443 110) v51 128) v14 104) 112) v343 31) 63) v292 127) 103) 111) v26 80) v443 110) v51 128) v14 104) 112) (R (R (R (R (R v356 (R (R v44 (R (R v215 v7562 55) v7564 103) 119) v916 167) 171) v61 7) v557 47) v97 35) v177 40) 39) v36 11) v127 44) 36) v29 59) 60) 43) v74 107) v442 116) 111) v26 80) v443 110) v51 128) v14 104) 112) 23) 111) v51 128) v26 80) v36 11) v12 4) 36) v29 59) 60) 43) v74 107) v442 116) v14 104) v130 76) 108) v443 110) 106) 112
    have v487:= R v4 v135 84
    have v242:= R v5 (R v2 (R v918 (R (R (R (R (R v5 (R v2 (R v918 (R (R v79 (R (R (R (R v765 v772 128) v530 80) v40 10) v142 90) 74) v284 108) 124) 106) 112) (R (R v16 (R (R v789 v554 116) v188 126) 38) v111 102) 110) v772 128) (R v5 v14 112) 104) v284 108) 124) 106) 112
    have v921:= R (R v215 v61 7) v97 35
    have v920:= R v262 (R v527 v7811 119) 111
    have v923:= R (R v431 v576 111) v149 39
    have v577:= R (R v203 (R v10 v7819 100) 108) v23 36
    have v217:= R v25 (R v566 v913 119) 103
    have v614:= R (R v206 v208 104) v205 68
    have v560:= R v43 (R v75 (R (R (R (R (R v16 (R v25 (R (R v139 (R v290 v495 71) 70) v810 104) 103) 102) v576 111) v149 39) v35 110) v330 38) 47) 46
    have v185:= R v10 (R v106 v97 35) 36
    have v582:= R (R v356 v97 35) v149 47
    have v71:= R v25 (R v431 v292 111) 103
    have v924:= R v2 (R v110 (R v126 v817 110) 74) 106
    have v81:= R (R (R (R v11 v431 127) v576 111) v149 39) v226 63
    have v581:= R v8 (R v11 (R (R (R (R v25 (R (R (R v15 (R v154 v343 31) 23) v384 55) v217 87) 103) v582 39) v226 47) v540 59) 63) 43
    have v445:= R (R v8 (R (R v242 (R (R v2 (R v242 (R (R (R v8 (R (R (R (R (R (R v2 (R v242 (R (R (R v8 (R (R (R (R (R (R v19 (R (R (R (R (R v560 (R (R (R (R v924 (R (R v98 (R v44 (R v487 (R v8 (R v581 (R (R (R (R v213 (R v15 (R v25 (R (R (R (R v144 v61 7) v297 24) (R v814 v321 70) 6) v35 110) 39) 23) 46) v112 103) v76 87) v923 47) 127) 43) 20) 119) 36) v345 116) 122) v59 90) v14 104) v204 128) 112) v21 176) v354 171) v437 136) v446 191) 140) v58 76) v36 11) v12 4) v13 16) v129 44) 43) v74 107) v577 40) 48) 106) (R (R (R v560 (R v19 v21 140) 176) v529 76) v284 112) 108) v36 11) v12 4) v13 16) v129 44) 43) v74 107) v577 40) 48) 106) (R (R v2 (R (R (R (R (R (R (R v11 (R (R (R v19 (R (R (R (R v247 (R (R (R v924 (R (R v98 (R v44 (R (R (R (R v25 (R v15 v921 23) 39) v76 87) v89 55) v112 103) 119) 36) v345 116) 122) v14 104) v284 108) 112) v923 47) v21 176) v624 167) 140) v58 76) v59 90) 127) v803 63) v804 128) v805 46) v13 16) v129 44) v577 40) 106) v36 11) 64) 48) v12 4) 43) v74 107
    have v578:= R v444 v40 74
    have v579:= R v352 v22 140
    have v580:= R v16 v111 102
    have v583:= R (R v0 (R v242 (R (R v8 (R (R (R (R (R (R (R (R v2 (R (R (R v0 (R v2 (R (R v79 (R v30 (R v579 v40 10) 188) 74) v241 58) 106) 60) (R (R v213 (R v128 (R v580 v147 38) 112) 40) v35 46) 110) (R v0 (R v2 (R (R (R v352 (R v30 v578 58) 10) v20 188) v21 140) 106) 60) 176) 106) v13 16) v80 64) v81 47) v29 59) v129 44) v12 4) v36 11) 43) v74 107) 48) 60) v445 124
    have v66:= R (R v0 (R v242 (R (R v2 (R (R (R v242 (R (R v0 (R v583 (R (R v8 (R (R (R (R (R (R (R v19 (R v986 (R v245 (R (R (R (R (R v356 (R v128 (R v75 (R (R (R (R (R v16 v139 102) v447 70) v147 38) v35 110) v977 36) 40) 46) 35) v57 116) v244 104) v21 176) v354 171) 52) 100) 140) (R v583 v355 108) 76) v36 11) v13 16) v129 44) v29 59) v81 47) 43) (R v8 (R (R (R (R (R (R (R (R v10 (R v19 (R (R (R (R v25 (R v293 (R (R v11 (R v581 v148 64) 63) v112 127) 119) 103) v582 39) v354 171) v446 191) 140) 36) v965 111) v130 76) v191 100) v36 11) v13 16) v129 44) v29 59) 43) 112) 108) 60) v445 124) 48) v12 4) v74 107) 106) v80 64) 48) 60) v445 124
    have v496:= R v10 (R v206 v205 68) 100
    have v501:= R v4 v52 84
    have v176:= R (R v8 v29 43) v216 107
    have v917:= R v8 v589 107
    have v627:= R v1 v58 76
    have v323:= R v0 (R v2 (R v444 (R (R v6 v727 90) v99 26) 74) 106) 60
    have v702:= R v10 v614 100
    have v94:= R v627 v66 12
    have v392:= R v16 (R v1830 (R v629 v630 104) 70) 102
    have v332:= R (R v196 v81 47) v465 44
    have v272:= R (R v15 v3151 23) v403 87
    have v701:= R (R v1 (R (R (R v0 (R v5 (R (R v394 (R v713 v118 190) 188) v176 59) 112) 60) v323 58) v94 124) 76) v66 12
    have v703:= R (R (R v183 v3195 84) v205 100) v57 52
    have v41:= R v10 (R v496 v244 104) 100
    have v329:= R v1 v52 76
    have v707:= R (R v15 (R v72 (R (R (R (R v3244 v234 75) v704 71) v705 15) (R (R v72 v720 79) v405 93) 95) 79) 87) v221 93
    have v499:= R v8 (R v0 (R v11 (R (R (R v162 v180 123) v53 59) v119 111) 63) 60) 107
    have v711:= R v8 (R (R v499 (R v156 v234 75) 127) v69 91) 107
    have v714:= R (R (R v1 (R v41 (R (R (R v2 (R (R v0 (R v5 (R v236 (R (R (R (R (R (R (R (R v16 (R (R (R v1 v501 76) (R (R (R v394 (R (R (R (R (R (R (R (R v72 (R v25 (R v105 (R (R (R v8 (R (R v185 v473 44) v602 100) 43) v1381 68) v254 107) 74) 39) 79) v64 90) (R v5 (R (R v236 (R (R v72 v911 79) v221 93) 111) v51 128) 112) 103) v221 93) v52 84) v701 32) v67 164) v37 148) 188) v27 52) v86 4) 20) v232 40) 38) v51 128) v278 109) v111 102) v186 78) v369 46) v176 59) v14 104) 111) 112) 60) v184 80) 106) v323 58) v94 124) 36) 76) v66 12) (R (R v1 (R v41 (R (R v2 (R v0 (R (R (R (R v105 (R (R v2 (R (R v1 (R (R (R (R (R v105 (R (R (R v41 (R (R v0 (R v5 (R (R (R (R (R (R (R (R v394 (R v4 (R (R (R (R (R v15 (R v72 (R (R (R v748 v704 71) v485 80) (R v3211 v321 6) 70) 79) 87) v221 93) v194 23) v86 4) v37 148) 20) 188) v52 84) v51 128) v278 109) v111 102) v176 59) v14 104) (R v2 (R (R (R v5 (R (R (R v16 v701 38) v111 102) v369 46) 112) v57 52) v94 124) 106) 32) 112) 60) v323 58) 36) v57 52) v497 78) 74) v64 90) v703 68) v184 80) v94 124) 76) v66 12) 106) (R (R (R (R (R v0 (R (R v1 (R v77 v323 58) 76) v66 12) 60) (R (R (R (R v196 (R v711 v332 43) 47) (R v1 (R (R (R (R v41 (R (R (R (R (R (R v4 (R (R v707 v194 23) v86 4) 20) v329 84) (R (R v702 (R (R v183 v52 84) v3205 100) 36) v57 52) 32) v278 109) v235 111) v498 128) 36) v57 52) v184 80) v497 78) 76) 112) v20 176) v37 148) 188) v141 44) v500 40) v35 46) 48) 74) v64 90) v703 68) v57 52) 60) 106) v94 124) 36) 76) v66 12) 116
    have v406:= R v501 v27 20
    have v114:= R v8 v156 107
    have v509:= R v1 v406 76
    have v510:= R v0 v509 60
    have v731:= R (R v1 (R (R v0 (R v2 (R (R (R v1 (R (R v714 (R (R (R v1 (R v41 (R (R v0 (R (R (R (R v6 (R v105 (R (R (R (R v4 (R (R v311 (R (R v196 (R (R v499 v114 127) v332 43) 47) v20 176) 188) v27 52) 20) v234 75) v52 84) v69 91) 74) 26) v35 46) v23 40) v141 44) 60) v94 124) 36) 76) v66 12) (R (R v1 (R v41 (R (R v0 (R v714 (R (R (R v2 (R (R (R (R (R (R v30 (R (R (R (R (R v1 (R v41 (R (R v0 (R v105 (R (R v4 (R (R (R v707 v159 23) v27 52) v86 4) 20) v329 84) 74) 60) v184 80) 36) 76) v66 12) v64 90) (R v1 (R v41 (R v0 (R (R (R v30 (R (R (R v16 (R v713 v35 46) 38) v111 102) v118 190) 188) v176 59) v141 44) 60) 36) 76) 32) v37 148) 188) v278 109) v235 111) v186 78) v498 128) v176 59) 106) v323 58) v141 44) 48) 60) v94 124) 36) 76) v66 12) 112) 48) v64 90) 76) v66 12) (R (R (R (R (R v8 (R v10 (R v5 (R (R (R (R (R v196 (R (R v100 v510 52) v20 188) 176) v23 40) v35 46) v29 59) v81 47) 48) 36) 43) v130 112) v230 100) v73 107) v407 44) 108) 106) 60) v94 124) 76) v66 12
    have v410:= R (R v0 (R (R v1 (R v2 (R v731 (R (R (R (R v5 (R v16 (R (R (R v2 (R v731 (R (R v5 (R (R v16 (R (R (R (R (R (R (R (R v1 (R (R (R v0 (R v41 (R v110 (R (R (R (R (R (R (R v4 (R (R (R (R v0 (R v50 (R (R (R v8 v101 107) v88 123) v395 43) 59) 60) (R (R (R (R v196 (R (R v72 (R v499 (R v8 (R v156 v1828 75) 107) 127) 79) v332 43) 47) v221 93) v20 176) v37 148) 188) v27 52) v86 4) 20) v234 75) v52 84) v69 91) (R v6 (R (R v5 (R v0 (R (R v1 (R (R v16 (R (R (R (R v43 (R (R (R (R (R v4 (R (R (R (R v107 (R v192 (R v50 (R v77 (R (R v603 v3715 30) v3717 31) 58) 59) 18) 19) v27 52) v86 4) v134 24) 20) v52 84) v374 148) v20 188) v605 160) 176) v198 16) v512 46) v147 40) 38) v336 102) 76) v141 44) 60) 48) v188 112) 26) 32) v727 90) v141 44) 74) 36) 60) v94 124) v184 80) 76) v66 12) v728 122) v512 46) v729 109) v730 78) v408 128) v147 40) 38) v336 102) 48) v188 112) 126) 106) (R (R (R v8 (R v10 (R v332 (R (R v395 v510 52) v20 188) 176) 36) 43) v230 100) v73 107) 108) v147 40) 38) 48) v336 102) v512 46) v188 112) 126) 106) 76) v66 12) 60) v94 124
    have v734:= R v5 v409 112
    have v733:= R v0 (R v1 (R (R v0 (R (R v394 (R v8 (R (R v101 v234 75) v88 123) 107) 59) v395 43) 60) v509 52) 76) 60
    have v521:= R v5 (R v734 v295 80) 112
    have v283:= R (R v192 v168 24) v140 18
    have v507:= R v4 v283 20
    have v526:= R (R v1 (R v2 (R (R v0 (R (R (R (R v1 (R (R (R (R v0 (R v2 (R (R v41 (R v237 (R (R v79 (R v521 (R v733 (R (R (R (R (R (R v8 (R (R (R v187 (R v101 (R (R v180 v919 127) v88 59) 123) 111) v234 75) v69 91) 107) (R v1 (R v41 (R v0 (R (R (R v6 (R (R v75 (R (R (R v4 (R v507 v27 52) 20) v329 84) v47 4) 16) v81 47) 26) v23 40) v141 44) 60) 36) 76) 43) (R v1 (R v41 (R v0 (R v521 (R (R (R (R (R (R v3943 (R (R (R v8 (R (R (R (R v72 (R v4 (R v221 v86 4) 20) 93) v329 84) v413 109) v254 79) 107) (R v1 (R v41 (R (R (R v4 (R (R (R v15 (R v217 (R v185 v3921 100) 39) 87) v159 23) v86 4) 20) v52 84) v23 40) 36) 76) 43) (R v1 (R v0 (R v41 v509 36) 60) 76) 52) 111) v14 104) v184 80) v408 128) v497 78) v141 44) 48) 60) 36) 76) 112) v20 176) v67 164) v37 148) 188) 48) 74) v241 58) 126) 36) v142 90) 106) 60) v94 124) v410 110) (R (R (R v1 (R (R (R v0 (R (R v2 (R (R v41 (R v237 (R (R v79 (R v734 (R (R (R (R (R v733 (R (R v75 (R v711 v81 43) 47) v20 176) 188) (R v1 (R v41 (R v0 (R (R v6 (R (R v30 (R (R (R v1 (R v41 (R (R v4 (R (R (R v192 v140 18) v86 4) v134 24) 20) v52 84) 36) 76) v406 52) v37 148) 188) v176 59) 26) v141 44) 60) 36) 76) 112) v141 44) v23 40) v198 16) 48) 74) v241 58) 126) 36) v142 90) 106) v410 110) 60) v94 124) v184 80) 76) v66 12) (R (R v0 (R (R (R v1 (R v2 (R (R (R (R (R (R v8 (R v10 (R v5 (R v63 (R (R (R (R (R (R v75 (R v30 v20 188) 176) v125 58) v23 40) v198 16) v29 59) v81 47) 122) 48) 36) 43) v735 74) v130 112) v230 100) v73 107) v407 44) 106) 76) v66 12) v410 110) 60) v94 124) 108) 32) 76) v66 12) (R (R (R (R (R (R v8 (R v10 (R v5 (R v63 (R (R (R (R (R v30 (R (R (R (R (R v75 (R (R (R (R v15 (R v159 v52 84) 23) v217 87) v185 39) v47 4) 16) v510 52) v20 176) v67 164) v37 148) 188) v125 58) v23 40) v29 59) v81 47) 122) 48) 36) 43) v735 74) v130 112) v230 100) v73 107) v407 44) 108) v410 110) 60) v94 124) 106) 76) v66 12
    have v449:= R v283 v37 148
    have v762:= R v170 v449 188
    have v592:= R v762 v29 59
    have v528:= R v5 v80 48
    have v39:= R v2 (R (R v1 (R v526 (R (R v526 (R (R v1 (R v2 (R v41 (R (R (R v79 (R v6 (R (R v0 (R v237 (R (R v521 (R (R (R v11 (R (R (R v4 (R v114 (R (R v592 v27 52) v86 4) 43) 20) v234 75) v52 84) 127) v148 63) v4267 44) 48) v241 58) 126) 60) v627 124) 26) 74) v142 90) (R (R v1 (R v526 (R v2 (R (R v0 (R (R (R (R v41 (R (R (R v5 (R v236 (R v11 (R (R (R (R (R (R v16 (R (R (R v72 (R v4 (R v38 (R v6 (R (R (R (R v4 (R v221 (R (R (R (R v907 v368 54) v121 6) v751 150) v168 24) 148) 20) v430 30) v27 52) v86 4) 26) 94) 20) 93) v64 90) v325 95) 38) v52 84) v745 79) v278 109) v111 102) v186 78) 127) 111) 112) v201 63) v80 48) 36) v184 80) v4228 128) v378 32) 60) v94 124) 106) 64) 76) v66 12) 110) 36) 106) 76) v66 12) 64) (R (R (R v0 v528 60) v130 112) v529 124) 108) 64) 76) v66 12) 106
    have v778:= R v101 v508 75
    have v269:= R (R v9 v69 91) v39 27
    have v806:= R v9 v120 91
    have v83:= R v806 v39 27
    have v621:= R v9 v32 91
    have v513:= R v6 (R v0 v831 60) 26
    have v319:= R v105 (R (R v1 (R v2 (R v105 v165 74) 106) 12) v427 78) 74
    have v388:= R v9 v78 91
    have v712:= R (R v5 v5966 48) v742 112
    have v868:= R v18 (R v77 v866 58) 10
    have v397:= R (R v154 (R v68 v676 111) 47) (R (R v154 v108 59) v226 47) 48
    have v716:= R (R v1 (R v2 (R v79 (R v816 v905 78) 74) 106) 12) v319 110
    have v709:= R (R v2 (R (R v8 (R (R v106 (R v92 (R v915 v404 3) 34) 35) v56 100) 107) (R (R (R (R v556 v915 34) v664 3) v746 35) v12 4) 43) 106) v12 4
    have v688:= R v6 v32 90
    have v698:= R v84 (R v7582 v7583 139) 129
    have v626:= R v283 v222 148
    have v740:= R v4 v626 20
    have v694:= R v0 (R v1 (R (R v2 (R v18 (R v77 v578 58) 10) 106) v12 4) 12) 60
    have v672:= R (R v694 v20 188) v21 140
    have v775:= R (R (R v1 (R (R v0 (R v2 v868 106) 60) v12 4) 12) v21 140) v20 188
    have v231:= R (R v5 v35 48) v369 112
    have v481:= R (R v602 v199 116) v310 68
    have v668:= R v10 v472 100
    have v652:= R v1 v41 76
    have v320:= R (R (R v652 v2229 108) v380 12) v473 36
    have v660:= R (R v0 (R (R v2 (R (R (R v9 (R (R (R (R v1 (R v6 (R v319 (R v4 (R (R (R v5 (R (R v43 (R (R (R (R v19 (R (R v0 v311 60) (R (R (R v10 (R (R (R v44 (R v30 (R (R v11 (R (R (R (R v25 (R v15 (R v655 v61 7) 23) 39) v89 55) v76 87) v112 103) 127) v108 63) 59) 119) v99 58) v244 104) 100) v27 36) v57 116) 52) 11) v656 167) v20 188) v21 140) 176) v13 16) 48) v158 112) v12 4) 20) 108) 26) 12) v78 84) v32 90) v69 76) 91) v39 27) v231 46) 106) v320 44) 60) v83 124
    have v477:= R (R (R v5 v580 112) v232 38) v23 48
    have v659:= R v10 (R v2 (R v41 v230 108) 106) 100
    have v383:= R v5 (R v128 v81 47) 48
    have v673:= R (R v0 (R (R v2 (R (R v660 (R (R (R (R (R v10 (R (R v1 (R (R v2 (R (R v0 (R (R (R (R v9 (R (R v2 (R v660 (R (R (R (R (R v9 (R v319 v32 90) 91) v39 27) v83 124) v659 76) v477 36) 40) 106) (R (R v383 (R (R (R v6 v311 26) v32 90) v20 188) 176) v158 112) 108) 91) v39 27) v231 46) v320 44) 60) v83 124) 106) (R (R v98 (R v668 (R (R v44 (R (R v5 (R v383 (R v4 (R (R (R (R (R (R (R v25 (R v19 (R v18 (R (R (R (R (R v11 (R (R v353 (R v662 v663 177) 61) v108 59) 63) v664 3) v665 15) v384 55) v112 127) 10) 11) 103) v666 50) v478 51) v21 140) v667 191) v150 39) v81 47) 20) 176) 48) v310 84) 119) v158 112) 68) 108) v669 116) 52) 12) v659 76) 100) v477 36) v91 16) v590 4) v268 104) 40) v231 46) 106) v320 44) 60) v83 124
    have v674:= R v673 (R (R v0 (R (R v2 (R (R (R v1 (R (R v5 (R v383 (R v672 v13 16) 176) 48) v51 112) 12) v269 76) v231 46) 106) v320 44) 60) v83 124) 128
    have v400:= R (R v9 (R (R v0 (R v673 (R v2 (R (R (R (R v674 (R (R v0 (R (R v98 (R (R v4 (R (R v9 (R (R v319 v2597 90) (R v674 (R (R v0 (R (R (R v9 (R v2 (R (R v4 (R (R v10 (R v98 v230 108) 100) v27 36) 20) v2240 84) 106) 91) v39 27) v57 116) 60) v83 124) 52) 76) 91) v39 27) 84) v27 20) 36) v57 116) 60) v83 124) 52) (R (R v383 (R (R (R v11 (R (R v30 (R v688 v99 26) 58) v108 59) 63) v54 127) v20 188) 176) v158 112) 108) v320 44) v231 46) 106) 128) 60) v83 124) 91) v39 27
    have v104:= R v10 (R v906 v310 68) 100
    have v706:= R v1 v69 76
    have v647:= R v662 (R v243 (R (R v84 v2967 3) v276 129) 15) 177
    have v376:= R v5 v43 48
    have v280:= R (R v9 v706 91) v39 27
    have v708:= R (R v9 (R v8 (R v698 v391 75) 107) 91) v3262 15
    have v143:= R (R (R v9 (R v2 (R v280 (R (R v280 (R (R v8 (R (R v0 (R (R v9 (R v2 (R (R (R v319 (R (R (R (R v10 (R (R v0 (R (R v4 (R v2 (R (R v8 (R (R (R v11 (R (R (R (R (R (R v376 (R v672 (R (R (R (R (R (R v18 (R v19 (R v100 (R (R v92 (R v106 (R v709 (R (R v708 v404 3) v124 2) 14) 35) 34) v311 26) 59) 11) 10) v56 100) v710 74) v279 164) v20 188) v21 140) 108) 176) (R v0 (R v5 (R v2 (R (R v0 (R v5 (R (R (R v9 (R v41 (R (R v50 (R (R (R v128 (R (R v8 (R v187 v508 75) 107) v119 111) 47) (R (R v196 v226 47) v465 44) 43) v20 176) 188) (R (R (R v8 v778 107) v680 123) v108 43) 59) 36) 91) v39 27) (R (R v9 (R v2 (R (R v41 (R (R (R v0 (R v8 (R v778 v779 123) 107) 124) v465 43) v141 60) 36) v407 108) 106) 91) v39 27) 44) 48) 60) (R (R (R v8 (R v10 (R v332 (R (R (R v50 v473 44) v108 59) v20 188) 176) 36) 43) v230 100) v73 107) 108) 106) 48) 60) 76) v477 40) v39 27) v231 46) v12 4) 63) (R (R v0 (R v2 (R (R v8 (R (R v9 (R (R (R v5 (R (R (R v179 (R (R v43 (R (R (R (R (R (R (R (R (R v9 (R v694 (R v8 (R v114 v508 75) 107) 76) 91) v39 27) v83 124) v400 43) (R v100 (R (R (R (R (R v18 (R v19 (R v10 (R v92 (R (R v709 (R v708 v124 2) 14) v331 3) 34) 36) 11) 10) v56 100) v73 76) v710 74) v311 26) 59) 108) v12 4) v21 140) v20 188) v279 164) 176) v150 40) 39) v231 46) v24 44) 48) (R v8 (R v494 v158 108) 107) 112) v3297 123) 91) v39 27) 107) v400 43) 106) 60) v83 124) 127) (R v0 (R (R (R v10 (R v98 v56 108) 100) v27 36) v57 116) 60) 52) 107) v400 43) 106) 20) (R v388 v39 27) 84) 60) v83 124) 36) v56 100) v712 44) v158 112) 108) v32 90) v69 76) 106) 91) v39 27) 60) v83 124) 107) v400 43) 12) (R (R (R (R v5 (R (R (R (R v38 (R (R v716 v32 90) v69 76) 94) (R (R v9 (R v2 (R (R (R (R v72 v7815 79) v7817 93) v278 109) v186 78) 106) 91) v39 27) 95) v51 128) v158 108) 112) v13 48) v33 32) v62 80) 16) 12) 106) 91) v39 27) v83 124
    have v741:= R (R v18 v740 140) v40 10
    have v752:= R v4 (R v0 (R (R (R v2 (R v79 (R (R v18 (R v740 (R (R v98 v27 36) v57 116) 52) 140) v40 10) 74) 106) v143 110) v12 4) 60) 20
    have v768:= R (R v9 (R v2 (R (R (R v280 (R (R (R v280 (R (R (R (R v9 (R v2 (R (R (R (R v9 (R v237 v120 124) 91) v39 27) v143 110) (R (R (R (R (R v0 (R v10 (R (R (R v6 (R (R v4 (R v63 (R v741 v27 52) 74) 20) v513 122) 26) v78 84) v32 90) 36) 60) v130 76) v191 100) v742 44) v284 124) 108) 106) 91) v39 27) v143 110) v12 4) 12) (R (R v0 (R (R (R (R (R v6 (R v4 (R v752 (R (R v10 (R (R (R v45 (R (R (R v16 (R (R (R v283 (R (R (R (R v18 (R v77 (R (R v363 v1188 30) v1190 18) 58) 10) v751 150) v37 188) v222 140) 148) v121 6) v168 24) 38) v169 102) v305 54) 118) v183 116) v27 52) 36) v191 100) 108) 20) 26) v78 84) v32 90) v269 76) v753 44) 60) (R v2 (R (R v2 (R (R v126 v188 110) v531 122) 106) v284 108) 106) 124) 126) v12 4) 12) v51 128) v14 104) 106) 91) v39 27
    have v418:= R (R (R (R (R v10 (R v25 (R v16 (R v392 (R v139 (R (R v447 (R v527 v699 119) 116) v495 71) 70) 118) 102) 103) 100) v147 38) v150 39) v23 36) v268 104
    have v777:= R (R v5 (R (R v2 (R (R v126 (R v5 (R v1 (R (R (R v2 (R (R (R v63 (R v8 (R (R v560 (R v18 v21 140) 176) v40 10) 43) 74) v167 107) v7543 122) 106) v12 4) v7550 44) 12) 48) 108) v531 122) 106) v418 40) 48) v143 110
    have v776:= R v1 (R (R v2 (R (R v6 v752 26) v142 90) 106) v143 110) 12
    have v549:= R (R (R v9 (R v2 (R (R v5 (R (R (R (R (R v9 (R v280 (R (R (R (R v5 (R v0 (R (R (R (R v2 (R (R v63 (R (R v18 (R (R (R (R v16 (R v139 v164 104) 102) v330 38) v21 176) v525 70) 140) v40 10) 74) v513 122) 106) v143 110) v12 4) v24 44) 60) 48) v32 90) v83 124) v269 76) 12) 91) v39 27) v768 112) (R (R (R v1 (R (R (R v0 (R (R (R (R v0 (R v1 (R (R (R v5 (R (R v2 (R v10 (R (R (R v776 (R (R v8 (R (R v189 (R (R (R (R v775 (R v18 (R (R (R (R v63 (R v11 (R (R v30 v108 59) v774 58) 63) 122) (R (R v464 (R v25 v112 103) 119) (R v45 (R v44 (R (R (R v16 (R v15 v214 23) 38) v76 87) v169 102) 119) 118) 39) 127) v40 74) v57 116) 10) 52) v285 136) v20 188) v21 140) 176) v81 47) 43) v56 107) 108) v244 104) v104 84) 100) 106) v418 40) 48) v143 110) v12 4) 12) 60) v777 124) (R (R (R v6 (R v4 (R v776 (R (R (R v75 (R (R (R v8 (R v0 (R v1 (R (R (R (R (R v9 (R (R v77 (R (R v18 (R v19 (R (R (R v2 (R (R v8 (R (R v10 (R v106 (R v92 (R (R (R v698 v7585 15) v404 3) v124 2) 34) 35) 36) v56 100) 107) v81 43) 106) v39 27) v391 75) 11) 10) v22 140) 188) (R v1 (R v0 (R v2 (R (R v868 v67 188) v225 140) 106) 60) 12) 164) 91) v39 27) v418 40) v143 110) v12 4) 12) 60) 107) v81 43) (R (R v63 v741 74) v125 122) 58) 47) v775 176) v27 52) 108) 20) 26) v78 84) v32 90) 36) v753 44) 60) v777 124) v12 4) 12) v269 76) v408 128) 126) v418 40) 48) v768 112) 106) 91) v39 27) v143 110
    have v434:= R (R v9 (R v0 v120 124) 91) v39 27
    have v435:= R (R (R v9 (R v2 (R v549 (R (R (R (R v549 (R (R (R (R v9 (R (R (R (R (R (R v1 (R v38 (R v2 (R (R v63 (R v165 v905 78) 74) v513 122) 106) 94) 12) v489 95) v32 90) v69 76) v120 124) (R v2 (R (R (R (R v1 (R v5 (R v237 v130 108) 112) 76) (R v2 (R (R (R v1 (R (R v5 (R (R v109 v295 80) v14 104) 112) v529 108) 76) v198 48) v33 12) 106) 124) v198 48) v33 12) 106) 32) 91) v39 27) v143 110) v62 80) 16) (R v549 (R (R v5 (R v280 v13 12) 48) v51 112) 16) 128) (R (R (R v0 (R (R v1 (R (R (R v5 (R v429 (R (R (R v10 (R (R (R v4 (R v38 (R (R (R (R v63 (R v45 v5290 118) 122) v183 116) (R v1 (R (R v165 v631 78) v379 90) 12) 74) v27 52) 94) 20) v489 95) v78 84) 36) v191 100) v14 104) 108) 112) v13 48) v33 32) 12) v269 76) 60) v83 124) v408 128) 126) v62 80) 16) 106) 91) v39 27) v143 110
    have v648:= R v11 v201 63
    have v3:= R v434 (R v435 (R v528 (R v434 (R v435 (R v648 (R v435 (R (R (R v434 (R (R v1 (R (R (R v9 (R v2 (R v71 (R (R (R (R v38 (R (R (R v6 (R v716 (R v4 (R (R (R (R v10 (R v8 (R (R (R v185 (R v283 v724 148) 164) v27 52) v177 40) 43) 36) v34 107) v191 100) v712 44) 20) 108) 26) v78 84) v286 90) 94) v26 80) v103 95) (R v435 (R v434 v378 60) 64) 32) 39) 106) 91) v39 27) v12 4) 12) v269 76) 60) v83 124) v227 128) 64) 127) 64) 60) 112) 64) 60
    have v490:= R v18 (R v318 v28 26) 10
    have v309:= R v10 (R v98 v307 108) 100
    have v598:= R v9 (R v15 (R v7151 v7152 19) 23) 27
    have v914:= R v438 v573 908
    have v303:= R v144 v437 136
    have v55:= R v57 v867 124
    have v793:= R (R (R v9 (R v1 v7982 76) 91) (R (R v8 v1496 43) v1495 107) 27) v7642 12
    have v595:= R v10 v447 100
    have v479:= R (R v325 v533 78) v415 109
    have v218:= R v6 (R v1 v475 12) 26
    have v459:= R (R (R (R v77 (R v18 v22 140) 188) v82 58) v28 10) v33 16
    have v454:= R v16 (R (R v139 v468 70) v298 104) 102
    have v174:= R v8 (R v917 v396 108) 107
    have v759:= R v10 v700 36
    have v457:= R v3 (R v1 (R v490 v240 44) 12) 42
    have v115:= R v3 v585 42
    have v153:= R v38 v489 95
    have v281:= R v282 (R v3917 v47 16) 4
    have v333:= R (R v77 v48 58) v17 44
    have v505:= R (R v107 v538 19) v5408 4
    have v725:= R (R v7175 v808 44) v108 59
    have v322:= R v180 v7248 59
    have v252:= R v281 v28 10
    have v155:= R (R (R v281 v36 11) v240 44) v28 10
    have v809:= R v170 v82 58
    have v586:= R v809 v17 44
    have v763:= R (R v717 v738 29) v519 45
    have v491:= R (R v401 v140 18) v263 30
    have v610:= R (R (R v2233 v2234 39) v474 103) v270 107
    have v482:= R (R (R v6 (R v1 v155 12) 26) v52 76) v42 90
    have v389:= R (R v19 v377 16) v665 11
    have v178:= R (R v18 v7873 10) v314 16
    have v60:= R v38 v286 94
    have v229:= R v30 v53 59
    have v649:= R v18 v303 140
    have v117:= R v9 (R v1 v211 12) 27
    have v846:= R (R v68 v584 128) v832 110
    have v770:= R v15 (R (R v386 v61 7) v151 19) 23
    have v632:= R v466 v140 18
    have v424:= R v194 (R v100 v37 188) 148
    have v271:= R (R (R (R v7760 v562 102) v7762 38) v301 42) v369 106
    have v493:= R (R v907 v263 30) v168 24
    have v671:= R (R v75 v150 40) v193 47
    have v372:= R (R v45 v169 118) v164 104
    have v617:= R (R v45 v327 128) v14 104
    have v850:= R v331 v177 40
    have v792:= R v3 (R (R (R v0 (R v5 (R v3 (R (R v917 v7644 43) v7646 108) 42) 112) 124) v4305 48) v588 60) 42
    have v613:= R v218 v42 90
    have v220:= R (R v60 v122 95) v54 128
    have v425:= R (R v5 (R (R v9 (R v4 (R (R v0 (R (R (R (R (R (R (R (R v346 (R (R v386 (R v304 v89 119) 55) v5615 151) 155) (R v346 (R (R v159 v541 148) v57 52) 155) 116) v36 11) v347 59) v47 4) v344 7) v102 24) v219 31) 60) v151 19) 20) 27) v103 91) 112) v13 48
    have v587:= R v528 v176 112
    have v799:= R v117 v4939 76
    have v794:= R v1 (R v5 v13 48) 12
    have v796:= R v4 (R v8 (R (R (R (R v15 (R (R (R (R v9 (R v4 (R v159 (R (R (R (R v3 (R (R (R v114 (R v117 (R v41 (R (R (R v346 (R v359 v587 64) 59) v792 44) v793 11) 36) 76) 75) (R v3 (R (R v9 (R v4 (R (R v8 (R (R (R (R v424 (R v359 (R (R (R v5 (R (R (R v87 v117 75) v360 76) v137 111) 112) v80 48) v88 123) 64) 59) v246 44) v47 4) v102 24) 107) v151 19) 20) 27) v48 58) 42) 108) v48 58) 42) v102 24) v151 19) v541 155) 148) 20) 27) v47 4) v160 79) v219 31) 23) v122 87) v103 91) (R (R (R v10 (R v288 (R (R v794 v96 112) v591 76) 108) 100) v27 36) v57 116) 52) 107) 20
    have v357:= R v41 v406 36
    have v795:= R v5 v145 112
    have v800:= R v8 (R (R v15 (R (R v9 (R (R (R (R (R (R v3 (R v114 (R v117 (R (R (R (R v4 (R v796 (R v194 (R (R v795 (R (R (R v8 (R (R v162 (R v87 (R v117 v791 76) 75) 108) v277 123) 107) (R (R (R (R (R v346 (R (R v196 v585 46) v4968 64) 59) v542 47) v4972 44) v374 176) v541 155) 111) v174 112) 48) v151 19) 148) 124) 20) (R (R (R v114 (R v117 v52 76) 75) v160 79) v103 91) 84) v357 52) v793 11) 76) 75) 42) v62 80) v47 4) v91 40) v160 79) v219 31) 27) v103 91) 23) v122 87) 107
    have v546:= R v8 (R (R v794 v791 76) v174 112) 107
    have v381:= R v5 (R (R (R v68 (R (R v325 v683 78) v2764 109) 110) v743 104) v289 128) 112
    have v291:= R (R (R v0 (R (R (R v114 (R v117 v58 76) 75) v103 91) v546 108) 124) (R v800 (R (R v796 (R v329 (R v800 (R (R (R (R v8 (R (R v3 (R (R (R (R (R v5 (R (R (R v87 (R (R (R (R v68 v14 104) (R v3 (R v10 (R v16 (R (R (R v5 (R (R (R (R (R (R (R (R (R v92 (R v267 v2431 166) 164) (R v783 v57 116) 52) v368 54) v5010 46) v479 126) v313 6) v47 4) v91 40) v289 128) 112) v13 48) v197 34) 38) 36) 42) 110) v381 102) v594 119) 123) v96 100) v137 111) 112) v13 48) v62 80) v289 128) v246 44) 42) v799 75) 107) v103 91) v160 79) v546 124) 108) 12) 84) v546 124) 108) 60) v160 79
    have v820:= R v1 (R (R (R (R v9 (R (R v15 (R v291 (R v1 (R v4 (R v3 (R (R (R v0 (R v6 (R (R (R (R v194 (R (R v170 v37 188) v82 58) 148) v357 52) v347 59) v808 44) 26) 60) v64 90) v58 124) 42) 20) 76) 43) 23) v122 87) 27) v103 91) v47 4) v52 84) 76
    have v131:= R (R (R v10 v818 100) v27 36) v55 116
    have v350:= R v1 (R (R v820 (R v1 (R (R v4 (R v291 (R v3 (R v820 (R (R v1 (R (R v15 (R (R v9 (R (R (R (R v0 (R v6 (R (R v194 (R (R v3 (R v0 (R v809 v347 59) 60) 42) v37 188) 148) v131 52) 26) 60) v64 90) v58 124) v47 4) 27) v103 91) 23) v122 87) 76) v787 44) 108) 42) 43) 20) v358 68) 76) 108) v52 84) 76
    have v828:= R v350 v355 12
    have v829:= R (R v350 (R (R v5 (R v71 (R v291 (R (R v9 (R (R v3 (R (R (R v15 (R (R (R v0 (R (R v425 (R v104 (R (R (R v100 (R (R v0 (R v3 (R (R (R (R v185 (R v100 v67 188) 164) v47 4) v91 40) v240 44) 42) 60) (R (R (R (R (R v281 (R v556 (R v5459 v827 41) 34) 10) v96 107) v414 171) v67 164) v22 140) 100) 188) (R (R v15 (R v350 (R v291 (R v425 (R (R v5 (R (R (R (R (R v304 (R (R v922 (R v45 v904 128) 119) (R (R v68 (R (R v824 v479 126) v381 102) 110) v825 111) 118) 119) v826 116) v62 80) v289 128) v14 104) 112) v13 48) 84) 43) 12) 23) v122 87) 52) v97 35) 36) 84) v347 59) 60) v47 4) v91 40) 23) v122 87) v240 44) 42) v36 11) 27) v103 91) 43) 39) 112) v13 48) 12) v828 76
    have v90:= R v350 (R (R v5 (R v291 (R v3 (R (R (R v15 (R (R v9 (R (R (R (R (R (R (R (R (R v109 (R v236 (R (R (R (R (R v748 (R v6 (R v325 (R (R v155 (R (R (R (R (R (R (R v640 (R v16 (R (R (R v425 v104 84) v755 124) v197 36) 38) 34) v470 170) v683 102) v186 106) v301 46) v173 58) v28 10) 140) v830 76) 78) 26) 68) v522 109) (R (R v9 (R (R (R v3 (R (R (R (R v0 (R v4 (R v1 (R (R (R (R v5 (R (R v114 (R v8 (R (R (R v87 (R v10 (R (R v424 v27 52) v399 59) 36) 123) v96 100) v137 111) 107) 108) v425 43) 112) v17 44) v13 48) v117 75) 12) 20) 60) v64 76) v42 84) v59 124) 42) v47 4) v160 79) 27) v103 91) 90) (R v6760 v6761 79) 71) (R (R v109 (R v163 (R (R v72 v522 109) v7446 78) 111) 110) v492 80) 70) 111) 110) (R (R (R v163 v257 128) v292 111) v4885 104) 103) (R v350 (R (R v5 (R (R v71 (R v291 (R (R v9 (R (R v3 (R (R (R v15 (R (R (R (R (R (R (R (R v829 (R (R (R v10 (R (R (R v4 (R (R (R (R v770 (R (R (R (R v281 (R v308 (R (R (R v5493 (R v16 (R v381 v557 111) 102) 47) v197 38) v827 41) 34) 10) v5500 171) v5502 164) v299 140) 151) (R v44 v89 119) 55) (R (R (R (R (R v107 v867 52) v6222 84) (R v106 v724 164) 148) v393 52) v296 100) 116) v151 19) 20) (R v829 v135 124) 84) v97 35) 36) v396 107) v307 100) 124) v828 76) v62 80) v47 4) v102 24) v91 40) v289 128) v219 31) 23) v122 87) v240 44) 42) v36 11) 27) v103 91) 43) 39) v14 104) 112) v13 48) 12) 108) v14 104) v62 80) v344 7) v160 79) v756 93) v289 128) 27) v103 91) 23) v122 87) v240 44) 42) 43) 112) v13 48) 12
    have v382:= R (R v155 (R v586 v22 188) 140) v29 59
    have v467:= R (R v682 v96 108) v208 104
    have v840:= R (R (R (R v548 v28 10) v339 4) v140 18) v430 30
    have v564:= R (R (R (R v3 (R (R (R v6 (R (R (R (R (R (R (R v6 (R v38 (R (R (R v3 (R (R v4 (R v840 v173 58) 20) v481 84) 42) v102 24) v244 104) 94) 26) v60 90) v33 32) v62 80) v90 95) v54 128) (R (R (R v0 v382 60) v307 124) v361 76) 108) 26) v60 90) v33 32) 42) v62 80) v90 95) v54 128
    have v851:= R (R (R (R (R v6 v507 26) v60 90) v481 84) (R (R v795 v198 48) v62 80) 32) v96 108
    have v860:= R v0 (R (R v3 (R v170 (R v50 (R (R (R v6 v60 90) v855 32) v82 26) 64) 58) 42) v62 80) 60
    have v863:= R v3 (R (R (R v652 v246 108) v17 12) v792 36) 42
    have v567:= R (R (R v3 (R (R (R (R (R (R v5 (R (R (R (R v1 (R (R v6 (R v0 (R (R (R v3 (R (R v450 v80 64) (R v4 v449 20) 188) 42) v47 4) v863 44) 60) 26) v52 84) 76) v13 12) v60 90) v198 32) 48) (R v0 (R (R (R (R (R (R (R (R v3 (R v71 (R (R (R (R v0 (R (R (R (R v3 (R (R v860 (R (R (R (R v176 (R v419 (R (R v8 (R (R (R v1 (R (R (R (R v68 (R (R (R v6 (R (R v3 (R v1 (R (R (R v87 (R (R v799 (R (R (R (R (R v543 (R v252 (R (R (R (R (R v854 v853 41) (R v209 v7601 141) 169) v470 170) v856 29) v6031 45) 140) 61) v857 11) v705 15) v545 109) v250 93) 79) v316 91) 75) v82 58) v28 10) 12) 42) v301 46) 26) (R (R (R (R (R v38 (R v419 v4421 125) 94) v325 95) v415 109) v533 78) v4427 128) 126) v60 90) 110) v314 14) v33 32) v13 48) 12) v34 106) v360 76) 107) v29 43) 125) 108) v88 123) v565 57) v53 63) 59) (R (R v71 (R v0 (R (R (R (R (R v3 (R (R (R (R (R v8 (R (R v185 (R (R (R (R v15 (R v1 (R (R (R (R v496 (R (R v236 (R v544 v5987 63) 48) v5990 123) 36) v361 108) v69 91) v76 119) 76) 87) v564 12) v159 23) v29 59) 100) v482 84) 43) (R (R (R (R (R (R v71 (R v0 (R (R (R (R (R (R v3 (R (R v16 (R (R (R (R (R (R (R (R (R (R (R v71 (R v0 (R (R (R v3 (R v10 (R v92 (R v106 (R (R (R (R (R (R (R (R v15 v133 87) v159 23) v183 116) (R v16 (R (R (R (R (R (R (R (R (R v3 (R (R (R v6 (R v1 (R (R (R (R (R v68 (R (R v38 (R (R (R v259 (R v132 (R (R v334 v845 53) v561 57) 54) 25) v430 30) v562 46) 94) v846 126) 110) v28 10) v33 32) v82 58) v218 48) 12) 26) v52 76) v42 90) 42) v62 80) v47 4) v90 95) v54 128) v14 104) v118 190) v22 140) v563 154) 102) 84) v847 51) v848 50) v849 2) v850 3) 35) 34) 36) 42) v47 4) v91 40) 60) 39) v37 148) v67 164) v851 100) v62 80) v47 4) v90 95) v54 128) v14 104) v37 148) (R (R (R (R v38 (R (R (R v236 (R v68 (R (R v6 (R v10 (R v92 (R v106 (R (R v1 (R (R (R (R (R (R (R (R (R (R (R v854 (R v259 (R (R v334 (R v853 (R (R v643 v469 61) v845 54) 45) 53) v561 57) 25) 41) (R v84 v821 129) 169) v430 30) v28 10) v847 51) v848 50) v849 2) v850 3) v82 58) v562 46) v158 106) 12) v185 43) 35) 34) 36) 26) v846 126) 110) 108) (R (R v163 v360 108) v295 80) 76) v467 100) 94) v60 90) v5969 48) v855 32) 64) 102) (R (R (R (R v3 (R v759 (R (R (R (R (R v851 v62 80) v47 4) v90 95) v54 128) v14 104) 100) 42) v47 4) v37 148) v67 164) 38) 42) v62 80) v47 4) v91 40) v90 95) v54 128) 60) 39) v14 104) v118 190) v5993 170) v563 154) v67 164) 107) v67 164) v37 148) v22 140) 42) v47 4) v91 40) v90 95) v54 128) 60) 39) v14 104) 188) 42) v62 80) v90 95) v54 128) 60) v14 104) (R (R (R (R v8 (R (R v860 (R (R (R (R (R (R (R v185 (R v4 (R (R (R (R v15 (R v1 (R (R (R v496 (R v6 (R (R (R v215 v97 35) v177 40) (R (R (R v556 (R v6096 (R v861 (R (R (R (R v5679 v5680 53) v6091 45) v197 38) (R v84 v7555 129) 165) 37) 41) 34) v532 2) v97 35) 55) 26) 36) v361 108) (R (R v220 (R (R v1 v33 12) v64 76) 32) v62 80) 90) 76) 87) v505 3) v564 12) v159 23) 20) 100) v482 84) v414 171) v6118 167) v67 164) v37 148) v22 140) 188) v29 59) 43) v862 47) v292 103) v137 107) 111) v14 104) 39) 42) v47 4) v344 7) v102 24) v91 40) v90 95) v54 128) v863 44) 60) 112) v62 80) v90 95) v54 128) (R (R (R v6 (R v1 (R (R v5 (R v71 (R v174 (R (R v155 (R (R v185 v225 164) v564 100) 140) v240 44) 43) 39) 112) v13 48) 12) 26) v58 76) v59 90) 124) 42) v47 4) v91 40
    have v113:= R (R v9 (R (R (R (R (R v9 (R (R v4 (R (R v6 (R v3 (R (R v0 (R (R (R (R v1 (R v153 v840 94) 12) v69 76) v102 24) v82 58) 60) (R v806 v567 27) 124) 42) 26) v32 90) 20) v78 84) 91) v567 27) v54 128) v62 80) (R v706 v33 12) 32) 91) v567 27
    have v761:= R v0 (R v3 v333 42) 60
    have v136:= R v16 (R (R v16 (R v392 v832 110) 102) v169 118) 102
    have v723:= R v6 (R v4 (R v548 v140 18) 20) 26
    have v451:= R (R v4 (R (R v0 (R (R v41 (R (R (R v3 (R (R v0 (R (R (R v41 (R (R (R v6 (R (R v9 (R v77 (R v170 v587 59) 64) 27) v82 58) 26) v64 90) v588 44) 36) v357 52) v69 91) 60) v58 124) 42) (R (R v6 v449 26) v64 90) 188) v86 4) 36) v357 52) 60) v58 124) 20) v52 84
    have v7:= R v3 (R (R (R (R (R v0 (R v6 (R v4 (R v9 (R (R v451 (R (R (R (R (R v5 (R (R v0 (R (R v4 (R v451 (R (R (R v3 (R (R (R v6 (R (R (R v9 (R (R v15 (R (R (R (R v8 (R (R v10 (R (R v359 v80 64) v86 4) 36) v591 100) 107) (R v5 (R (R v4 (R v0 (R (R (R v170 (R (R (R v194 (R (R v247 v590 40) v47 16) 4) v20 176) v37 148) 188) v81 47) v29 59) 60) 20) v115 46) 48) 43) v151 19) v297 24) 23) (R v5 (R (R (R v0 (R (R v4 (R v451 (R (R (R v3 (R (R (R v6 (R (R (R v9 (R (R v217 (R (R (R v11 (R (R (R v0 (R v3 (R v450 (R v376 v20 176) 188) 42) 60) v80 64) (R v1 (R (R v10 (R v113 (R (R (R v0 (R v501 v131 20) 60) v58 124) v205 68) 52) 100) (R v1 (R (R v1 (R v113 (R v0 v406 60) 52) 76) v58 124) 76) 36) 76) 16) 127) (R (R (R (R v170 (R v128 v20 176) 188) v193 47) v148 64) v53 59) 63) v150 40) 39) (R (R v41 (R (R (R v11 (R (R (R v3 (R (R (R (R (R (R v114 (R v0 (R v6 (R v4 (R v9 (R (R (R (R (R v586 (R v579 v113 16) 188) v27 52) v28 10) v36 11) v29 59) 27) 20) 26) 60) 43) v69 91) v52 84) v64 90) v58 124) v294 75) 42) (R v3 (R (R (R v5 v702 112) v274 36) v152 48) 42) 44) v355 108) 127) (R (R v4 (R (R (R v9 (R (R v6 (R (R v0 (R (R (R v3 (R (R (R v762 v82 58) v53 59) v17 44) 42) v131 52) v830 68) 60) v58 124) 26) v64 90) 27) v69 91) v339 4) 20) v52 84) 63) v448 4) 36) v355 108) 12) 27) v69 91) v82 58) 26) v64 90) v246 44) 42) v131 52) v358 68) 108) 20) v52 84) 60) v58 124) v115 46) 48) 87) 27) v69 91) v82 58) 26) v64 90) v246 44) 42) v131 52) v358 68) 108) 20) v52 84) 60) v58 124) 48) (R (R (R v10 (R v8 (R v592 v86 4) 43) 36) v360 107) v361 100) 112) v131 52) v358 68) v246 44) 108) v82 58) 27) 20) 26) 60) v69 91) v52 84) v64 90) v58 124) 42
    have v233:= R (R v15 v1809 87) v1811 23
    have v248:= R v5 (R (R v128 (R v376 (R (R (R v8 v179 107) v150 39) v81 43) 40) 47) v115 46) 48
    have v364:= R v15 (R (R (R (R v386 (R v25 (R (R v920 v275 104) v4385 71) 103) 7) v770 39) v297 24) v151 19) 23
    have v398:= R (R v3 (R v16 (R (R (R (R v267 v121 6) v524 54) v232 40) v197 34) 38) 42) v169 102
    have v654:= R (R v4 (R v5 (R (R (R v1 (R (R v3 (R (R v104 (R (R v43 (R (R v613 v12 4) v21 140) 176) v23 40) 36) v152 44) 42) v13 16) 12) v7 76) v115 46) 48) 84) (R v5 (R (R (R v1 (R (R v3 (R (R v0 (R v131 (R (R (R (R v376 (R v128 (R (R v262 v119 111) v150 39) 47) 40) (R v3 (R v0 (R (R (R v1 (R (R (R (R (R v218 (R v621 v229 27) 90) v20 188) v21 140) v12 4) v152 44) 12) v7 76) v48 58) 60) 42) 176) v317 71) v298 104) 68) 60) v152 44) 42) v13 16) 12) v7 76) v115 46) 48) 20
    have v623:= R (R v1 (R (R v3 (R (R v318 v475 26) v21 140) 42) v12 4) 12) v7 76
    have v181:= R v5 (R (R (R v1 (R (R v3 (R (R v654 (R (R v43 (R v128 (R (R v203 (R (R v10 (R v8 v1043 107) 100) v81 43) 108) v23 36) 47) 40) (R v654 (R v5 v623 48) 124) 176) 124) v152 44) 42) v13 16) 12) v7 76) v115 46) 48
    have v675:= R (R v3 (R (R v1 (R v0 (R (R (R v38 (R v9 (R (R (R v229 (R (R (R (R (R (R v154 (R v8 (R v87 v270 111) 107) 47) v161 191) v322 123) v171 75) v482 43) v53 59) 188) v387 127) v233 31) 27) 95) v153 91) v17 44) 60) 12) v7 76) 42) v26 80
    have v678:= R (R v454 v271 110) v172 38
    have v681:= R v3 (R v0 (R (R (R v1 (R (R v181 (R (R (R (R v300 (R (R v45 (R (R (R (R (R (R (R v0 (R (R (R v1 (R (R v3 (R v4 (R v104 (R (R (R (R (R v3 (R v0 (R (R (R v1 (R (R (R v4 (R v3 (R v0 (R (R (R v1 (R (R v675 (R (R v132 (R (R v388 v229 27) v118 188) 190) v116 30) 94) v17 44) 12) v7 76) v48 58) 60) 42) 84) (R (R (R v132 (R (R (R v9 v153 91) v116 94) v229 27) 30) v22 188) v195 190) 140) v17 44) 12) v7 76) v48 58) 60) 42) v26 80) (R (R (R (R v109 (R v68 (R (R (R v8 (R (R v388 (R v0 (R (R v3 (R (R (R v1 (R (R v229 (R (R (R (R v353 v243 61) v389 15) v22 140) v161 191) 188) v17 44) 12) v7 76) v48 58) 42) v108 59) 60) 27) v676 47) 43) v2671 127) v390 107) 111) 108) v677 14) v271 110) v115 48) 46) v202 50) v324 51) 36) 84) 42) v12 4) 12) v7 76) v14 104) 60) v26 80) v51 128) v272 55) v65 54) (R (R v131 (R (R (R v10 (R v98 (R (R v8 (R (R (R v30 v48 58) v108 59) (R (R (R (R (R (R v483 v678 46) v243 61) v389 15) v178 14) v22 140) v118 190) 188) 43) v96 107) 108) 100) v666 50) v478 51) 68) v27 36) 20) v65 54) 118) v51 128) 119) v12 4) v55 116) v14 104) 112) v17 44) 12) v7 76) v48 58) 60) 42
    have v679:= R v87 (R v101 v390 108) 111
    have v484:= R v3 (R (R v1 (R v0 (R (R (R (R v19 (R (R v30 (R v9 (R (R (R v8 (R v679 v391 75) 107) v680 123) v108 43) 91) 59) v229 27) 11) v118 188) v195 140) v17 44) 60) 12) v7 76) 42
    have v684:= R (R v1 (R v3 (R (R v18 (R v19 (R v647 v315 2) 11) 10) v178 14) 42) 12) v7 76
    have v686:= R v0 (R (R v1 (R (R v181 (R v3 (R (R v681 (R (R (R (R (R (R v0 (R v3 (R v608 v48 58) 42) 60) (R (R v45 v51 128) v65 118) 54) v55 116) v14 104) v484 190) v33 16) 32) v48 58) 42) 112) v12 4) 12) v7 76) 60
    have v326:= R v181 (R v3 (R v0 (R (R (R v1 (R (R v181 (R v3 (R v0 (R (R v681 (R (R (R (R v4 (R v104 (R (R (R v686 (R (R (R (R v392 (R (R (R (R v685 (R v684 (R v243 (R (R v175 v2766 31) v302 160) 15) 140) 61) v253 30) v258 24) v65 54) 118) v677 14) v271 110) v172 38) 46) v202 50) v324 51) 36) 84) v17 44) v484 190) v33 16) 32) v48 58) 60) 42) 112) v12 4) 12) v7 76) (R v131 (R v686 v678 46) 68) 20) 60) 42) 112
    have v689:= R (R v6 v263 26) v59 90
    have v691:= R v181 (R (R v326 (R v309 (R (R (R v3 (R v300 (R v45 (R (R v326 v487 124) (R (R (R (R (R (R (R (R v1 (R v3 (R (R (R (R v483 (R (R (R (R (R (R v38 (R (R v6 (R (R v9 (R (R v259 (R v252 (R (R (R (R v486 v174 127) v2870 59) v2872 31) v155 43) 11) 25) v28 10) 27) v116 30) 26) v120 91) 94) v60 90) (R (R (R (R v486 (R v687 (R v8 (R (R (R (R v8 (R v162 v539 123) 107) v610 111) v611 43) v396 108) 107) 47) 59) (R v687 (R v486 v611 59) 47) 43) v387 127) v233 31) 95) v2886 191) v2888 154) v195 140) 190) (R (R v1 (R v3 (R (R (R (R (R v132 v689 30) v65 54) (R (R (R v684 (R v243 v377 15) 16) v178 14) v195 140) 190) v12 4) v274 44) 42) 12) v7 76) 61) v204 128) v274 44) 42) 12) v7 76) v26 80) v272 55) v65 54) (R v318 v173 26) 58) v2904 50) v2906 51) 20) 118) 119) 42) v14 104) v204 128) 36) 124) v55 116) 112
    have v600:= R (R v1 (R v3 (R (R (R (R v4 (R v6 (R v9 (R (R v155 (R v491 v260 154) 140) v28 10) 27) 26) 20) v120 91) v59 90) v135 84) 42) 12) v7 76
    have v695:= R v181 (R (R v3 (R v326 (R (R (R v3 (R (R v181 (R (R v326 (R (R (R v45 (R (R (R v1 (R v691 (R v309 (R (R v3 (R (R (R (R v132 (R v490 v195 140) 190) (R v691 v253 32) 30) v12 4) v274 44) 42) v33 16) 36) 32) 12) v7 76) v65 54) 118) v55 116) v204 128) 124) v14 104) 112) (R (R v6 (R v326 v59 124) 90) v173 26) 58) 42) (R (R (R (R (R v16 (R v139 (R (R v109 (R (R v8 v600 43) v396 107) 108) v492 80) 70) 102) v2977 58) v271 110) v172 38) v115 48) 46) v204 128) 124) 42) v14 104) 112
    have v693:= R v8 (R v87 v610 111) 107
    have v123:= R v181 (R (R v181 (R v695 (R v136 (R (R (R (R (R v1 (R (R v3 (R v44 (R v45 (R (R (R v136 (R (R (R (R (R (R (R (R (R v1 (R (R (R v38 (R v9 (R (R (R (R (R v9 (R (R v1 (R v3 (R v0 (R (R (R (R v229 (R (R (R (R v154 (R v622 v1757 61) 64) (R v693 v397 43) 47) v161 191) v53 59) 188) v48 58) v17 44) v322 123) 60) 42) 12) v7 76) 27) (R v309 (R (R (R v398 (R v4 (R v6 (R v493 v3002 150) 26) 20) 166) v59 90) v135 84) 36) 124) v171 75) v387 127) v233 31) 27) 95) v153 91) v26 80) 12) v7 76) v14 104) v327 128) v272 55) v305 54) v3025 110) v3027 94) v121 6) 38) (R (R (R (R (R (R v1 (R (R v3 (R v0 (R (R (R (R v3061 (R (R v175 (R (R (R v9 (R v30 (R (R (R v6 v366 26) v22 140) v32 90) 188) 91) v3055 59) (R (R v175 v258 24) v182 31) 27) 31) (R v3 (R v0 (R (R (R v1 (R (R (R (R (R (R v18 (R v19 (R (R (R v363 v121 6) v368 54) (R v30 (R (R (R v647 v3030 51) v3032 50) v315 2) 59) 18) 11) 10) v178 14) v371 188) v3042 150) v302 140) v17 44) 12) v7 76) v48 58) 60) 42) 160) 61) v484 190) v48 58) v17 44) 60) 42) v33 16) 12) v7 76) v258 24) v253 30) (R v309 (R (R v398 (R v490 v644 140) 166) v274 44) 36) 124) v33 16) 32) v305 54) 118) 119) 42) v12 4) 12) v7 76) v55 116) v14 104) v327 128) 38) 126) 112) (R v695 (R v3 (R v136 v172 38) 42) 126) 46) 112
    have v207:= R v5 (R (R (R v1 (R (R v3 (R v0 (R (R (R (R v77 (R (R v43 (R (R v128 (R (R (R (R v1 (R v5 (R (R v3 (R (R v43 (R (R v128 (R (R (R v25 (R (R v668 (R v290 v317 71) 68) v119 111) 103) v23 36) v268 104) 47) v671 39) 40) v152 44) 42) v13 16) 48) 12) v7 76) (R (R (R (R (R v25 v293 103) v119 111) v193 39) (R (R (R v262 (R v16 (R v3161 v495 70) 102) 71) v699 118) v119 111) 119) v268 104) 116) v330 38) 47) v671 39) 40) v20 176) 188) v48 58) v123 52) v17 44) 60) 42) v13 16) 12) v7 76) v115 46) 48
    have v306:= R (R (R v9 v159 27) v32 91) v42 84
    have v715:= R v0 (R (R v3 (R (R v1 (R v333 (R (R (R (R (R v207 (R (R (R (R (R (R v44 (R v45 (R (R (R v132 (R (R (R v38 (R (R v9 (R (R (R v251 (R (R (R (R (R v15 (R (R v100 (R v154 v161 191) 188) (R v217 (R v693 v523 43) 39) 47) 87) v171 75) v53 59) v322 123) v306 23) 90) v387 127) v233 31) 27) v675 84) 95) v153 91) v116 94) 30) v65 54) v272 55) 118) 119) v12 4) v17 44) v14 104) v26 80) v51 128) 112) v48 58) v118 190) v22 140) v37 148) 188) 12) v7 76) 42) v123 52) 60
    have v503:= R v8 (R v101 v96 108) 107
    have v502:= R (R v1 (R (R v3 (R v0 (R (R (R v333 (R (R (R (R (R v207 (R (R (R v60 (R (R (R (R (R v4 (R v183 (R v9 (R v15 (R (R (R v217 (R (R (R v503 (R v245 (R (R (R (R v281 (R v335 (R (R (R v763 v505 3) v315 2) v102 24) 61) 10) v523 47) v36 11) v389 15) 16) 43) v180 123) v220 127) 39) v171 75) v53 59) 87) 27) 100) 20) v233 31) v306 23) v32 91) v42 84) 95) v26 80) v51 128) 112) v161 191) v37 148) v178 14) v22 140) 188) v123 52) v17 44) 60) 42) v12 4) 12) v7 76
    have v249:= R v8 v679 107
    have v722:= R v207 (R v3 (R (R v1 (R v0 (R (R (R (R v333 (R (R v715 (R (R v6 (R (R v252 (R v18 (R (R (R v9 (R (R (R v249 v322 123) (R (R v155 (R v100 v22 188) 140) v29 59) 43) v70 75) 27) (R (R v1 (R (R v3 (R v0 (R (R (R v333 (R (R v715 (R (R v6 (R (R v18 (R (R (R v252 (R (R (R (R (R v207 (R (R (R v153 (R (R (R v4 (R (R v359 (R v4364 (R v763 v4363 3) 61) 19) v532 2) 20) v116 30) v78 84) 94) v26 80) v51 128) 112) v48 58) v118 190) v37 148) v178 14) 11) v102 24) v377 15) 16) v28 10) 26) v502 90) 116) v22 140) 188) v123 52) v17 44) 60) 42) v12 4) 12) v7 76) 91) v113 127) 16) 11) v28 10) 26) v502 90) 116) v22 140) 188) v12 4) v123 52) v17 44) 60) 12) v7 76) 42) 112
    have v726:= R v207 (R (R v3 (R (R v1 (R v0 (R (R (R (R v722 (R v136 (R (R v6 (R (R v450 v17 44) (R (R (R (R (R (R (R v18 (R (R (R (R (R v1 (R (R v45 (R (R v507 v104 84) v398 36) 118) v12 4) 12) v7 76) v14 104) (R (R v251 (R v104 (R v700 v199 100) 36) 84) (R (R v1 (R v3 (R v6 (R (R (R v153 (R (R v723 v651 30) v78 84) 94) v26 80) v28 10) 26) 42) 12) v7 76) 91) 116) v102 24) 16) v506 166) v67 164) v37 148) v22 140) v82 58) v28 10) 188) 26) (R (R v207 (R v722 (R (R v0 (R v136 (R (R (R v3 (R (R v1 (R (R (R (R v60 (R (R v4 (R (R v9 (R (R v50 v53 59) (R (R (R (R (R (R (R (R (R (R v15 (R v217 (R (R (R (R (R (R (R (R (R v45 (R (R (R (R v10 v503 100) v397 43) v398 36) v504 55) 118) v14 104) (R v183 (R v503 (R v245 (R (R (R (R (R v397 (R (R (R v281 (R v719 (R v335 (R v109 (R (R (R (R (R (R (R (R (R v718 (R v334 (R v717 (R (R (R (R (R v4132 (R v754 v4131 41) 37) v414 171) v506 166) v3543 34) v169 102) 45) 50) 118) v96 107) v642 57) v3551 29) v315 2) v505 3) v3555 53) v3557 51) v272 119) 108) 61) 25) 10) v102 24) v313 6) 55) v190 48) v523 47) v36 11) v389 15) 16) 43) 100) 116) (R (R v72 v533 78) v415 109) 110) v322 123) v224 40) v405 93) v720 79) v220 127) 39) 87) v306 23) v178 14) v506 166) v721 155) v37 148) v22 140) v161 191) v171 75) v53 59) 188) 27) v233 31) 20) v32 91) 95) v42 84) v12 4) v17 44) 12) v7 76) 42) v14 104) v51 128) 38) 60) v26 80) 126) 112) v123 52) 90) 38) 126) v12 4) v123 52) v17 44) 60) 12) v7 76) 42) v51 128) 112
    have v732:= R v3 (R v218 v59 90) 42
    have v593:= R v732 v7 76
    have v453:= R v16 (R v4046 (R (R v139 v7154 70) v4049 110) 78) 102
    have v697:= R v3 (R v6 (R (R (R v1 (R (R v4 (R (R v723 v168 24) v689 30) 20) v28 10) 12) v7 76) v173 58) 26) 42
    have v456:= R (R v697 v135 84) v59 90
    have v462:= R (R v1 (R v3 (R (R v755 v274 36) (R (R (R (R v4708 v4709 107) v4711 100) v4713 36) v787 43) 108) 42) 12) v7 76
    have v375:= R v3 v759 42
    have v49:= R (R (R v1 (R v3 (R (R (R (R v1 (R (R (R (R v726 (R (R v207 (R (R (R (R v0 (R (R (R v1 (R v3 (R (R (R (R v16 (R v392 (R v139 (R v109 (R v68 (R (R (R (R v8 (R v725 (R (R (R v6 (R (R (R v4 v388 84) v382 27) v493 20) 26) (R v0 (R v207 (R (R v726 (R (R (R (R (R v68 (R v3 (R v109 (R (R v8 (R (R (R v725 (R (R (R v60 (R (R (R (R v44 (R v397 v272 55) 119) v3682 127) v233 31) v502 116) 95) v108 59) v161 191) 188) v48 58) v123 52) 43) v390 107) 108) 42) 111) v271 110) v26 80) v14 104) v115 48) 46) v51 128) 112) 60) 90) v511 150) 188) 43) v390 107) v321 6) v65 54) 111) 108) 70) 118) 102) v271 110) v48 58) v172 38) 42) 12) v7 76) v123 52) 60) v14 104) v26 80) v51 128) 112) v115 48) 46) v456 124) v123 52) v12 4) 12) v7 76) (R (R v0 (R (R (R v761 (R (R (R v6 (R (R (R v4 (R v9 (R (R v458 v182 31) v134 24) 27) 20) v32 91) v42 84) 90) v459 26) v371 160) 188) v123 52) v17 44) 60) v33 16) 32) v12 4) 42) 12) v7 76) (R (R (R v1 (R v456 v12 4) 12) v7 76) v123 52) 124
    have v455:= R (R v1 v761 12) v7 76
    have v620:= R (R v8 (R (R (R v87 (R (R v117 v857 79) v391 91) 75) v399 123) v137 111) 107) v7 76
    have v452:= R v3 (R (R v551 v301 110) v172 38) 42
    have v597:= R v620 v655 43
    have v606:= R v175 (R (R (R v11 v304 127) (R (R (R v11 (R v15 v76 87) 127) v7799 23) v182 63) 119) v182 63) 31
    have v365:= R (R (R v11 (R (R (R v1 (R (R v3 (R v5 (R (R (R v248 (R (R (R (R v0 (R v218 (R (R v19 (R (R (R v30 (R v9 (R v4 (R (R (R (R v131 (R v8 (R (R (R v87 (R (R v38 (R v44 v825 119) 95) v286 94) 111) v298 104) v362 80) 107) 68) v36 43) v70 75) v88 123) 20) 27) 59) v42 84) v32 91) 11) v48 58) 90) 60) v593 124) v20 188) v21 140) 176) v13 16) v152 44) 48) 42) v12 4) 12) v7 76) v54 128) 127) v49 63) v55 116
    have v599:= R (R (R v11 (R (R (R v1 (R (R v3 (R v19 (R v18 (R (R v6 (R (R v60 (R v9 (R (R (R v249 v36 43) v70 75) v594 123) 27) 95) v32 91) 90) v28 26) 10) 11) 42) v12 4) 12) v7 76) v54 128) 127) v49 63) v26 80
    have v596:= R (R v11 (R (R (R v365 (R (R v45 (R (R v3 (R (R (R (R v153 (R v4 (R (R (R v132 (R v452 v595 70) 46) v27 36) v116 30) 20) 94) v78 84) v26 80) v48 58) 42) v65 54) 118) v14 104) 112) v55 116) v54 128) 127) v49 63
    have v601:= R (R (R v11 (R (R (R v1 (R (R v3 (R v0 (R v455 (R (R (R (R v18 (R (R v6 (R (R v15 v306 23) v220 87) 90) v28 26) 10) v37 148) v22 140) v17 44) 188) 60) 42) v12 4) 12) v7 76) v113 16) 127) v49 63) v26 80
    have v255:= R (R v1 (R (R (R (R (R (R v11 (R (R (R v1 (R (R v3 (R v5 (R (R v248 (R (R (R v455 v593 124) v20 188) v21 140) 176) v152 44) 48) 42) v12 4) 12) v7 76) v113 16) 127) v49 63) v601 112) v456 124) (R (R v11 (R v3 (R v365 (R (R v365 (R (R (R v11 (R v71 (R (R (R (R (R v1 (R v3 (R v0 (R (R (R v300 (R (R (R v45 (R (R v15 (R (R (R (R v599 (R (R (R (R v38 (R v6 (R (R v252 (R (R (R v132 (R v251 (R (R (R (R v104 (R (R (R v637 v639 82) v27 20) v454 68) 36) v301 110) v172 38) v598 83) 84) 46) v596 91) (R (R v1 (R v0 (R v3 (R (R (R v11 (R (R (R v30 v597 59) v118 188) v1277 167) 127) v49 63) v17 44) 42) 60) 12) v7 76) 190) 11) v116 30) 26) 94) v60 90) v90 95) v91 40) 16) (R (R v11 (R (R (R v365 (R (R v0 (R v45 (R (R v300 (R (R (R v3 (R (R (R v1 (R (R (R (R (R (R v30 (R (R (R v9 (R (R (R v249 (R (R v117 (R v38 (R (R (R v453 (R v132 v172 46) 38) v116 30) v250 93) 94) 79) v171 95) 75) v88 123) v29 43) 27) v596 91) (R (R v11 (R (R (R (R v60 (R v9 (R v4 (R v364 v219 31) 20) 27) 95) v42 84) v32 91) v54 128) 127) v49 63) 90) 59) v22 188) v299 151) v195 190) v26 80) v17 44) 12) v7 76) v48 58) 42) v133 87) v89 55) 119) v65 54) 118) 60) v14 104) 112) v55 116) v54 128) 127) v49 63) 140) v61 7) v65 54) 23) v89 55) 118) v133 87) (R (R v690 v112 119) v275 104) 103) 119) v48 58) v17 44) 60) 42) 12) v7 76) v54 128) v55 116) v14 104) 39) 127) v49 63) v26 80) 112) (R (R v174 (R v6 (R v600 v173 58) 26) 43) v59 90) 124) 112) 42) 127) v49 63) 52) v12 4) 12) v7 76
    have v367:= R (R v1 (R v3 (R v5 (R (R v255 (R (R (R v11 (R (R v248 (R (R (R (R (R (R v19 (R v0 (R v6 (R (R v30 (R (R (R v9 (R v4 (R (R v603 v253 30) v604 31) 20) 27) v42 84) v32 91) 59) v48 58) 90) 60) 11) v366 26) (R (R v1 (R v732 v12 4) 12) v7 76) 124) v20 188) v21 140) v605 160) 176) v12 4) 127) v49 63) v33 16) 32) v152 44) 48) 42) 12) v7 76
    have v607:= R v3 (R (R v1 (R (R (R (R v11 (R (R v19 (R v6 (R (R (R v9 (R v4 (R (R (R (R v8 (R v114 (R v10 v96 100) 108) 107) v27 36) v70 75) (R v653 v33 16) 43) 20) 27) v42 84) v32 91) 90) 11) v366 26) 127) v49 63) v33 16) v17 44) 12) v7 76) 42
    have v612:= R (R v1 (R v255 (R (R (R (R v0 (R v367 (R (R v11 (R (R (R (R v45 (R (R v3 (R (R (R v1 (R (R (R v255 (R v607 (R (R (R v30 (R (R v4 (R (R v10 (R v98 (R (R (R (R v8 (R v132 (R (R (R v9 v688 91) v256 26) v29 27) 30) 43) v452 46) v96 107) v595 70) 108) 100) v27 36) 20) (R v255 (R v367 (R (R v1 (R (R v607 (R (R (R v11 (R (R (R v15 (R (R (R (R (R v6 (R v9 (R v606 v256 30) 27) 26) v78 91) v42 90) v33 16) v440 24) 23) v133 87) v55 116) 127) v49 63) v302 160) 140) v12 4) 12) v7 76) 112) 32) 84) 59) v22 188) v195 190) 140) 32) v12 4) v17 44) 12) v7 76) v48 58) 42) v65 54) 118) v14 104) v55 116) v257 128) 127) v49 63) 112) 60) (R v367 (R (R v11 (R v174 (R v457 (R (R (R (R (R (R v6 (R v9 (R v4 (R (R v606 v134 24) v256 30) 20) 27) 26) v135 84) v120 91) v59 90) v55 116) v302 160) 140) 43) 127) v49 63) 112) 124) v12 4) v33 16) 32) 12) v7 76
    have v261:= R (R v1 (R v255 (R (R (R (R (R v0 (R v3 (R (R v255 (R v1 (R (R (R (R v6 (R (R v455 (R (R v19 (R (R (R (R (R (R v9 (R v4 (R v107 (R v458 v1524 31) 19) 20) 27) v258 24) v42 84) v32 91) v371 160) v37 148) 11) v22 140) 188) v33 16) 90) v459 26) v17 44) v12 4) 12) 32) v7 76) 42) 60) v612 52) (R v367 (R (R v11 (R v174 (R v457 (R (R (R (R (R v3 (R (R (R (R v6 (R v9 (R v4 (R (R (R (R (R v175 (R v259 (R v107 v1550 19) 25) 31) v134 24) v173 58) v256 30) v28 10) 20) 27) 26) v135 84) v120 91) v59 90) 42) v612 52) v302 160) v222 148) v260 154) 140) 43) 127) v49 63) 112) 124) v12 4) v33 16) 32) 12) v7 76
    have v460:= R v261 (R (R v11 (R (R (R (R v16 (R v3 (R (R v1 (R (R (R v5 (R (R (R (R v43 (R (R (R v4 v613 84) v21 140) (R (R (R (R v16 (R v131 (R (R (R v464 (R (R v25 v920 103) (R (R v15 (R (R (R (R v144 v285 136) v121 6) v168 24) v61 7) 23) v76 87) 39) 119) v317 71) v298 104) 68) 38) v372 102) v223 128) v55 116) 20) 176) v147 40) v115 46) v13 16) 48) v12 4) v17 44) 12) v7 76) 42) 38) v372 102) v55 116) v223 128) 127) v49 63) 126
    have v616:= R (R (R v38 (R (R v615 (R (R v68 v745 111) v3984 80) 79) v1623 110) 94) (R (R (R v68 v522 111) v415 110) v584 128) 109) v90 95
    have v373:= R (R v1 (R v0 (R v3 (R (R v261 (R (R v11 (R (R (R (R (R v16 (R v460 (R v71 (R v617 (R (R (R (R v15 (R (R (R (R (R v261 (R (R v460 (R v617 (R (R (R v11 (R (R (R v1 (R (R (R (R v11 (R v460 (R v71 (R (R (R v15 (R (R v261 (R (R (R (R v16 (R (R (R v304 (R (R v1 (R v3 (R (R (R v599 v303 140) v12 4) v17 44) 42) 12) v7 76) 119) v224 40) v121 6) 38) v372 102) v223 128) v200 24) 126) v61 7) 23) v133 87) v55 116) 39) 112) 127) v49 63) (R v616 v13 48) 16) v26 80) 12) v7 76) v223 128) 127) v49 63) v14 104) 118) 112) v55 116) 126) (R (R (R (R (R v30 (R v18 (R (R (R v267 (R v144 v7504 136) 166) v7746 34) v7748 46) 10) 58) v303 140) (R v144 v433 136) 188) (R v71 (R v136 (R (R (R v1 (R (R (R (R (R v44 (R (R (R (R v15 (R (R (R (R (R (R v19 v597 11) (R v144 v3882 136) 167) v303 140) v121 6) v61 7) v440 24) 23) v89 55) v112 103) v133 87) 119) v12 4) v14 104) v257 128) v33 16) 12) v7 76) v224 40) 38) 39) 59) v33 16) 32) v61 7) v200 24) v121 6) 23) v305 54) v224 40) v133 87) 118) 39) 112) 38) v372 102) v55 116) v12 4) v223 128) 127) v49 63) 126) v17 44) 42) 60) 12) v7 76
    have v619:= R (R v0 (R v5 (R v3 (R (R v1 (R (R (R v11 (R (R (R v248 (R (R v218 (R (R (R (R (R (R v15 (R (R (R v220 (R (R v633 v122 95) v461 71) 80) v76 119) (R v9 (R v4 (R v1827 v628 19) 20) 27) 83) 87) v42 84) v32 91) v306 23) v373 52) v374 148) 90) v21 140) 176) v13 16) v17 44) 127) v49 63) v12 4) 12) v7 76) 42) 48) 60) (R v3 (R (R v1 (R v0 (R (R (R (R v11 (R v5 (R (R v248 (R (R v50 (R (R (R v218 (R v19 (R (R (R (R (R v9 (R v4 (R v107 v618 19) 20) 27) v258 24) v42 84) v32 91) v374 148) 11) 90) v21 140) v12 4) 59) v20 188) 176) v13 16) 48) 127) v49 63) v373 52) v17 44) 60) 12) v7 76) 42) 32
    have v463:= R v261 (R (R v1 (R (R v3 (R v0 (R (R (R v619 (R v136 (R (R v619 (R v601 v373 52) 112) (R (R (R v6 (R v621 (R (R v1 (R v0 (R v3 (R (R (R v8 (R (R v19 (R (R (R v375 (R v50 (R v176 v96 108) 59) 100) v22 188) v225 164) 140) (R v8 (R (R v1 (R v0 (R v3 (R (R (R v11 (R (R (R v114 (R v50 (R (R v375 v67 164) v96 100) 188) 108) v620 59) v70 75) 127) v49 63) v17 44) 42) 60) 12) v7 76) 107) 11) 107) v245 43) v17 44) 42) 60) 12) v7 76) 27) 90) v459 26) v33 16) 32) 38) 112) v373 52) v17 44) 60) 42) v12 4) 12) v7 76) 126
    have v625:= R v463 (R (R (R v11 (R (R v1 (R v5 (R (R v248 v623 176) v13 16) 48) 12) v7 76) 127) v49 63) v462 44) 124
    have v93:= R v463 (R (R v11 (R v625 (R v174 (R (R (R v1 (R (R (R (R (R v6 (R v4 (R v457 v626 140) 20) 26) v113 16) v135 84) v59 90) v12 4) 12) v7 76) (R v463 (R (R v11 (R v625 (R v174 (R v71 (R (R v309 (R (R v3 (R v261 (R v136 (R (R (R (R (R (R v1 (R (R (R (R (R v6 (R v9 (R v155 (R (R (R v464 (R v308 (R (R v71 (R (R (R (R (R (R (R (R v15 (R (R (R v25 (R v921 v177 40) 39) (R (R v163 v862 111) (R v25 (R v215 v149 47) 39) 48) 47) v61 7) 23) v89 55) v112 103) v76 87) v257 128) v14 104) v177 40) v97 35) 39) v307 108) 100) 119) v624 167) v225 164) 140) 27) 26) v120 91) v59 90) v26 80) v12 4) 12) v7 76) v462 44) v14 104) v224 40) v197 34) 38) 126) 42) v97 35) 36) v55 116) 39) 43) 112) 127) v49 63) 124) 52) 43) 112) 127) v49 63) 124
    have v157:= R v0 (R v5 (R v93 v80 64) 48) 60
    have v636:= R (R v1 (R v3 (R v6 (R v632 v28 10) 26) 42) 12) v7 76
    have v646:= R v157 (R v93 (R v0 (R (R (R (R (R v1 (R (R (R v3 (R (R v9 (R (R v153 (R (R (R v4 (R v636 (R (R v1 (R v3 (R v6 (R (R v4 (R (R (R (R (R (R (R (R v401 v99 58) v140 18) (R v548 (R (R v802 (R v363 v65 54) 118) v696 150) 52) 154) v313 6) v47 4) v102 24) v99 58) v140 18) 20) v28 10) 26) 42) 12) v7 76) 16) 20) v116 30) v78 84) 94) v32 90) 91) v17 44) 42) v312 58) v12 4) 12) v7 76) v26 80) v14 104) v227 128) 60) 64) 112
    have v645:= R v3 (R (R v1 (R (R (R v93 (R (R (R v44 (R v45 (R (R (R v11 (R (R (R (R (R (R (R (R v4 (R (R v10 (R (R v8 (R (R v19 (R (R v364 (R (R (R v38 (R v636 v116 30) 94) v60 90) v219 95) 31) v299 151) 140) v36 11) 43) v467 107) 100) v27 36) 20) (R v71 (R v15 (R (R (R (R v1 (R (R v104 (R (R (R (R v1 (R v3 (R v6 (R (R v18 (R (R (R v15 (R (R (R v303 (R v466 (R (R (R v2927 (R v766 v767 7) 6) (R v1177 v1178 19) 31) v1884 21) 18) 6) v263 30) v200 24) 23) v1891 150) v299 151) 140) v28 10) 26) 42) 12) v7 76) v177 40) v42 90) 36) v12 4) 12) v7 76) v89 55) v61 7) 23) 39) 84) v312 58) v12 4) v26 80) v65 54) v89 55) v133 87) 127) v201 63) v80 48) 118) 119) v14 104) v227 128) 64) v55 116) v17 44) 12) v7 76) 42
    have v228:= R v0 (R v93 v648 64) 60
    have v266:= R v0 (R v93 (R (R v93 (R v0 (R v157 (R (R (R (R v45 (R v44 (R (R v1 (R (R v3 (R (R (R (R v157 (R (R v93 (R v0 (R (R (R (R v44 (R (R v3 (R (R v1 (R (R v11 (R (R (R v646 (R v645 (R (R (R v38 (R v6 (R (R (R (R v4 (R v251 (R (R (R v249 (R v155 (R (R (R v364 (R v259 v3144 25) 31) v260 154) v299 151) 140) 43) v471 123) v316 75) 91) 20) (R (R v1 (R v3 (R v157 (R (R v0 (R v93 (R (R (R v11 (R v646 (R v645 (R (R (R v6 (R (R v38 (R (R (R (R (R (R (R (R (R (R v45 (R (R v71 (R (R (R (R (R v104 (R (R (R (R v93 (R v0 (R v157 (R (R (R v11 (R (R (R (R v104 (R (R (R (R (R v1 (R v3 (R v6 (R (R (R (R (R (R (R v44 (R (R (R (R (R (R v45 (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R v16 (R v453 (R (R (R (R (R (R (R v637 (R (R (R (R (R (R (R v454 (R (R (R (R (R (R (R v1948 (R v1946 (R v1944 (R v1943 v137 111) 107) 239) 235) v1951 234) v1953 238) v111 106) v1956 228) v452 46) v1959 203) 110) v310 100) v468 70) v1964 253) v1966 217) v1968 213) v117 75) 68) v1972 210) v1974 125) v1976 89) v638 85) v250 79) v639 82) 93) 102) v1983 230) v1985 204) v1987 252) v1989 236) v17 44) v1992 244) v1994 251) v1996 59) v1998 250) v312 58) v2001 256) v2003 254) v2005 255) v2007 240) v80 48) v2010 246) v65 54) 118) v2014 215) v2016 231) v112 103) v2019 247) v89 55) 119) v14 104) v227 128) v2025 218) v2027 222) v2029 202) v28 10) 26) 42) 12) v7 76) v2036 219) v2038 212) v27 20) 36) v2042 211) v598 83) v133 87) 127) v201 63) v55 116) 112) 60) 64) (R (R (R (R (R v1 (R v3 (R (R (R v252 (R (R (R v8 (R v114 (R (R (R v68 (R v640 (R (R v267 v4188 166) v2052 102) 170) 110) v34 106) v137 111) 108) 107) v70 75) v155 43) 11) v17 44) v28 10) 42) 12) v7 76) (R (R (R (R (R v643 (R v259 (R v2072 (R v2070 (R (R (R (R v634 v635 53) v641 29) v642 57) v469 45) 41) 37) 25) 61) v470 170) v644 166) v260 154) v195 190) 140) v197 34) v172 46) 38) v202 50) v78 91) 36) v312 58) (R (R (R v4 v104 84) v478 20) v324 36) 51) v2093 224) v65 54) 39) v80 48) 118) v14 104) v55 116) v17 44) v313 6) v91 40) v377 15) v314 14) v2106 223) v116 30) 94) v28 10) 26) v60 90) v90 95) 16) 27) 127) v201 63) v227 128) 64) 60) v26 80) 112) 42) 12) v7 76) 84) v28 10) v116 30) 26) 94) v60 90) v90 95) 16) 27) v89 55) v133 87) 127) v201 63) 12) v7 76) 42) v312 58) 119) v14 104) v55 116) v227 128) 60) 64) v26 80) 112) (R v136 (R (R v228 (R (R v71 (R (R v15 (R (R (R (R (R (R (R v1 (R (R (R (R v1 v649 12) v7 76) v616 16) (R (R v649 v13 16) v150 40) 48) 12) v7 76) v26 80) (R (R v6 (R (R (R v60 (R v4 (R v9 (R (R (R v364 (R v144 v7505 136) 151) v90 16) v219 31) 27) 20) 95) v32 91) v42 84) 90) v28 26) 10) v200 24) v61 7) v224 40) 23) v89 55) 39) v133 87) 127) v121 6) 38) 126) v26 80) v17 44) 42) v12 4) 12) v7 76) 119) 118) v14 104) v55 116) v227 128) 112) 60) 64) v378 32) 64) 60
    have v661:= R v93 (R v0 (R (R v157 (R (R (R (R v228 (R (R (R (R v1 (R (R v3 (R (R (R v9 (R (R v6 (R (R (R v18 (R v8 (R (R (R (R (R v100 (R (R (R v16 (R v249 (R (R v117 (R v38 (R (R v453 v250 93) v263 30) 94) 79) v381 95) 75) 102) v88 123) v375 38) 59) v467 100) v137 111) v22 188) v225 164) 107) 140) v382 43) v28 10) 26) v42 90) 27) v78 91) v17 44) 42) v12 4) 12) v7 76) v385 128) v113 16) 127) v266 52) v14 104) v26 80) 112) v80 48) 60) 64
    have v480:= R (R v228 (R (R (R v1 (R (R v3 (R v0 (R (R (R v4 (R (R v6 (R v283 (R (R v18 v222 140) v28 10) 148) 26) (R (R v4 (R v157 (R (R v93 (R v228 (R (R (R v1 (R (R (R v3 (R v0 (R (R (R (R v60 (R v9 (R v15 (R (R v424 (R (R v249 v88 123) (R v4 (R v0 (R v424 v347 59) 60) 20) 43) 59) v171 75) 23) 27) 95) v220 87) v32 91) v17 44) 60) 42) v266 52) v12 4) 12) v7 76) v385 128) 127) 64) v26 80) 112) 20) v661 84) 90) 20) v661 84) v17 44) 60) 42) v12 4) 12) v7 76) v113 16) 127) v266 52
    have v670:= R v228 (R v157 (R v71 (R v480 (R v136 (R (R v0 (R v93 (R (R (R (R (R (R v1 (R (R v3 (R (R (R (R (R (R v60 (R v9 (R v15 (R v4 (R (R (R v159 (R (R (R (R (R v144 v7827 136) (R (R v18 (R (R (R (R (R (R (R (R (R (R (R (R (R v1 (R v3 (R (R v19 (R v18 (R (R (R (R (R (R (R (R (R v895 v894 258) (R v896 v893 259) 661) (R v892 v891 683) 672) v890 693) v889 704) (R v574 (R v7480 (R v7457 v7458 725) 270) 271) 714) v315 2) v264 3) v265 15) 10) 11) v178 14) 42) 12) v7 76) (R v7459 v7460 747) 736) (R v7461 v7462 767) 757) (R v7463 v7464 787) 777) v2350 797) (R v7465 v7466 817) 807) (R v7467 v7468 837) 827) (R v7469 v7470 857) 847) (R v7471 v7472 877) 867) v476 887) (R v658 (R (R v658 (R (R (R v402 (R v328 (R v351 (R v914 v887 919) 306) 307) 309) (R (R v402 (R v351 (R (R v438 v7444 908) v749 918) 306) 309) (R v650 v2216 57) 929) 51) v657 50) 907) (R (R (R (R (R v328 (R v351 (R v914 v888 919) 306) 307) v650 929) v886 57) v7397 51) v657 50) 53) 907) 897) (R (R v2485 v2486 74) v321 70) 78) 10) v178 14) 6) v222 140) v297 24) v61 7) 148) v479 110) v160 79) 20) 23) 27) 95) v42 84) v379 94) v220 87) v32 91) v17 44) 42) v12 4) 12) v7 76) v113 16) v266 52) v26 80) v385 128) 64) 60) v224 40) 38) 126) 39) 112) 127
    have v488:= R v0 (R v93 (R (R v93 (R v228 (R (R (R v1 (R (R (R v0 (R (R v157 (R v480 (R (R (R v4 (R v251 (R (R v3 (R (R v1 (R (R v153 (R (R (R v6 (R (R v632 v82 58) v28 10) 26) v379 90) v651 30) 94) v17 44) 12) v7 76) 42) v26 80) 91) 20) (R v3 (R (R v1 (R v0 (R (R v157 (R v480 (R v136 (R (R (R v228 (R (R (R v6 (R (R v18 (R (R v375 (R (R (R v481 (R v9 (R (R v8 v382 43) v96 107) 27) 108) v78 91) v14 104) 100) v225 164) 140) v28 10) 26) v670 90) v113 16) 127) v266 52) v12 4) 38) 126) 112) v17 44) 60) 12) v7 76) 42) 84) v670 90) 126) 112) v113 16) 60) v266 52) v12 4) 12) v7 76) v385 128) 127) 64) v378 32) 64) 60
    exact finish (R v3 (R v488 (R (R v6 (R (R (R v1 (R (R (R v4 (R (R (R v1 (R v5 (R (R v3 (R (R v6 (R (R v475 (R (R (R (R v4 v491 20) (R v488 v135 124) 84) v260 154) v173 58) 140) v28 10) 26) (R v488 v59 124) 90) 42) v12 4) 48) 12) v7 76) (R (R (R (R v93 (R (R (R v491 (R v697 (R (R (R (R v466 (R v45 (R (R v493 v65 54) v313 6) 118) 16) v55 116) v696 150) v140 18) 52) 154) v263 30) v3113 128) 64) (R v487 (R (R (R v10 (R v1 (R v614 v307 108) 76) 100) v339 12) v86 36) 20) 4) v462 44) v14 104) 112) 20) v135 84) v28 10) 12) v7 76) v173 58) 26) v59 90) 124) 42)
  dsimp only
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact p600163
