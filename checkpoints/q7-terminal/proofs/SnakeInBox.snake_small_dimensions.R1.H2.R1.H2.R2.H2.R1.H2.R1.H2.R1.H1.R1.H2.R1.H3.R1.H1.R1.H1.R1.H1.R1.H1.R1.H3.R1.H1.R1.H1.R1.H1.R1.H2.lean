import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2:= by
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
  have p75 : (f 2 → f 4 → f 34 → False):= fun t2 t4 t34 => upper 2 1 4 34 (by decide) t2 (basePin 0 (by simp) (by decide)) t4 t34
  have p77 : (f 2 → f 6 → f 10 → False):= fun t2 t6 t10 => upper 2 1 6 10 (by decide) t2 (basePin 0 (by simp) (by decide)) t6 t10
  have p84 : (f 2 → f 18 → f 34 → False):= fun t2 t18 t34 => upper 2 1 18 34 (by decide) t2 (basePin 0 (by simp) (by decide)) t18 t34
  have p107 : (f 2 → ¬f 4 → ¬f 6 → ¬f 10 → ¬f 18 → ¬f 34 → ¬f 66 → ¬f 130 → False):= fun n2 n4 n6 n10 n18 n34 n66 n130 => lowFive 1 3 5 9 17 33 0 (by decide +kernel) n2 n66 n130 n4 n6 n10 n18 n34
  have p149 : (f 3 → f 11 → f 35 → False):= fun t3 t11 t35 => upper 3 1 11 35 (by decide) t3 (basePin 0 (by simp) (by decide)) t11 t35
  have p165 : (f 3 → ¬f 4 → ¬f 7 → ¬f 11 → ¬f 19 → ¬f 35 → ¬f 67 → ¬f 131 → False):= fun n3 n4 n7 n11 n19 n35 n67 n131 => lowFive 2 3 6 10 18 34 0 (by decide +kernel) n3 n67 n131 n4 n7 n11 n19 n35
  have p192 : (f 3 → f 4 → f 12 → False):= fun t3 t4 t12 => upper 4 3 8 12 (by decide) t4 t3 (basePin 7 (by simp) (by decide)) t12
  have p194 : (f 3 → f 4 → f 36 → False):= fun t3 t4 t36 => upper 4 3 8 36 (by decide) t4 t3 (basePin 7 (by simp) (by decide)) t36
  have p202 : (f 2 → f 4 → f 12 → False):= fun t2 t4 t12 => upper 4 2 8 12 (by decide) t4 t2 (basePin 7 (by simp) (by decide)) t12
  have p203 : (f 2 → f 4 → f 20 → False):= fun t2 t4 t20 => upper 4 2 8 20 (by decide) t4 t2 (basePin 7 (by simp) (by decide)) t20
  have p204 : (f 2 → f 4 → f 36 → False):= fun t2 t4 t36 => upper 4 2 8 36 (by decide) t4 t2 (basePin 7 (by simp) (by decide)) t36
  have p212 : (f 4 → f 12 → f 20 → False):= fun t4 t12 t20 => upper 4 8 12 20 (by decide) t4 (basePin 7 (by simp) (by decide)) t12 t20
  have p213 : (f 4 → f 12 → f 36 → False):= fun t4 t12 t36 => upper 4 8 12 36 (by decide) t4 (basePin 7 (by simp) (by decide)) t12 t36
  have p215 : (f 4 → f 20 → f 36 → False):= fun t4 t20 t36 => upper 4 8 20 36 (by decide) t4 (basePin 7 (by simp) (by decide)) t20 t36
  have p232 : (f 4 → f 68 → False):= fun n4 n68 => square 4 8 68 72 (by unfold near; decide) n4 (basePin 7 (by simp) (by decide)) n68 (alt 7 (by simp) (by decide))
  have p316 : (f 2 → f 6 → f 38 → False):= fun t2 t6 t38 => upper 6 2 8 38 (by decide) t6 t2 (basePin 7 (by simp) (by decide)) t38
  have p319 : (f 6 → f 14 → f 38 → False):= fun t6 t14 t38 => upper 6 8 14 38 (by decide) t6 (basePin 7 (by simp) (by decide)) t14 t38
  have p321 : (f 6 → f 22 → f 38 → False):= fun t6 t22 t38 => upper 6 8 22 38 (by decide) t6 (basePin 7 (by simp) (by decide)) t22 t38
  have p335 : (¬f 2 → ¬f 5 → f 6 → ¬f 14 → ¬f 22 → ¬f 38 → ¬f 70 → ¬f 134 → False):= fun n2 n5 n6 n14 n22 n38 n70 n134 => lowFive 5 1 4 13 21 37 7 (by decide +kernel) n6 n70 n134 n2 n5 n14 n22 n38
  have p344 : (f 6 → f 70 → False):= fun n6 n70 => square 6 8 70 72 (by unfold near; decide) n6 (basePin 7 (by simp) (by decide)) n70 (alt 7 (by simp) (by decide))
  have p351 : (f 129 → f 134 → False):= exclude 0 5 (by decide +kernel)
  have p359 : (f 3 → f 7 → f 23 → False):= fun t3 t7 t23 => upper 7 3 8 23 (by decide) t7 t3 (basePin 7 (by simp) (by decide)) t23
  have p360 : (f 3 → f 7 → f 39 → False):= fun t3 t7 t39 => upper 7 3 8 39 (by decide) t7 t3 (basePin 7 (by simp) (by decide)) t39
  have p363 : (f 7 → f 15 → f 39 → False):= fun t7 t15 t39 => upper 7 8 15 39 (by decide) t7 (basePin 7 (by simp) (by decide)) t15 t39
  have p365 : (f 7 → f 23 → f 39 → False):= fun t7 t23 t39 => upper 7 8 23 39 (by decide) t7 (basePin 7 (by simp) (by decide)) t23 t39
  have p388 : (¬f 3 → ¬f 5 → f 7 → ¬f 15 → ¬f 23 → ¬f 39 → ¬f 71 → ¬f 135 → False):= fun n3 n5 n7 n15 n23 n39 n71 n135 => lowFive 6 2 4 14 22 38 7 (by decide +kernel) n7 n71 n135 n3 n5 n15 n23 n39
  have p398 : (f 7 → f 71 → False):= fun n7 n71 => square 7 8 71 72 (by unfold near; decide) n7 (basePin 7 (by simp) (by decide)) n71 (alt 7 (by simp) (by decide))
  have p405 : (f 129 → f 135 → False):= exclude 0 6 (by decide +kernel)
  have p412 : (f 6 → f 7 → False):= fun t6 t7 => upper 8 6 7 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t7 (alt 7 (by simp) (by decide))
  have p416 : (f 4 → f 7 → False):= fun t4 t7 => upper 8 4 7 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t7 (alt 7 (by simp) (by decide))
  have p419 : (f 7 → f 16 → False):= fun t7 t16 => upper 8 7 16 72 (by decide) (basePin 7 (by simp) (by decide)) t7 t16 (alt 7 (by simp) (by decide))
  have p426 : (f 4 → f 6 → False):= fun t4 t6 => upper 8 4 6 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t6 (alt 7 (by simp) (by decide))
  have p429 : (f 6 → f 16 → False):= fun t6 t16 => upper 8 6 16 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t16 (alt 7 (by simp) (by decide))
  have p435 : (f 4 → f 16 → False):= fun t4 t16 => upper 8 4 16 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t16 (alt 7 (by simp) (by decide))
  have p438 : (f 4 → f 40 → False):= fun t4 t40 => upper 8 4 40 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t40 (alt 7 (by simp) (by decide))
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
  have p452 : (f 16 → f 80 → False):= fun n16 n80 => square 8 16 72 80 (by unfold near; decide) (basePin 7 (by simp) (by decide)) n16 (alt 7 (by simp) (by decide)) n80
  have p455 : (f 40 → f 104 → False):= fun n40 n104 => square 8 40 72 104 (by unfold near; decide) (basePin 7 (by simp) (by decide)) n40 (alt 7 (by simp) (by decide)) n104
  have p536 : (f 10 → f 12 → f 14 → f 26 → False):= fun t10 t12 t14 t26 => upper 10 12 14 26 (by decide) t10 t12 t14 t26
  have p537 : (f 10 → f 12 → f 14 → f 42 → False):= fun t10 t12 t14 t42 => upper 10 12 14 42 (by decide) t10 t12 t14 t42
  have p539 : (f 2 → f 10 → f 12 → f 26 → False):= fun t2 t10 t12 t26 => upper 10 2 12 26 (by decide) t10 t2 t12 t26
  have p540 : (f 2 → f 10 → f 12 → f 42 → False):= fun t2 t10 t12 t42 => upper 10 2 12 42 (by decide) t10 t2 t12 t42
  have p542 : (f 10 → f 12 → f 26 → f 42 → False):= fun t10 t12 t26 t42 => upper 10 12 26 42 (by decide) t10 t12 t26 t42
  have p543 : (f 10 → f 12 → f 26 → f 74 → False):= fun t10 t12 t26 t74 => upper 10 12 26 74 (by decide) t10 t12 t26 t74
  have p544 : (f 10 → f 12 → f 42 → f 74 → False):= fun t10 t12 t42 t74 => upper 10 12 42 74 (by decide) t10 t12 t42 t74
  have p548 : (f 10 → f 14 → f 26 → f 42 → False):= fun t10 t14 t26 t42 => upper 10 14 26 42 (by decide) t10 t14 t26 t42
  have p550 : (f 10 → f 14 → f 42 → f 74 → False):= fun t10 t14 t42 t74 => upper 10 14 42 74 (by decide) t10 t14 t42 t74
  have p551 : (f 2 → f 10 → f 26 → f 42 → False):= fun t2 t10 t26 t42 => upper 10 2 26 42 (by decide) t10 t2 t26 t42
  have p554 : (f 10 → f 26 → f 42 → f 74 → False):= fun t10 t26 t42 t74 => upper 10 26 42 74 (by decide) t10 t26 t42 t74
  have p569 : (f 10 → f 26 → f 42 → f 58 → False):= square 10 26 42 58 (by unfold near; decide)
  have p583 : (f 11 → f 12 → f 15 → f 43 → False):= fun t11 t12 t15 t43 => upper 11 12 15 43 (by decide) t11 t12 t15 t43
  have p585 : (f 3 → f 11 → f 12 → f 27 → False):= fun t3 t11 t12 t27 => upper 11 3 12 27 (by decide) t11 t3 t12 t27
  have p586 : (f 3 → f 11 → f 12 → f 43 → False):= fun t3 t11 t12 t43 => upper 11 3 12 43 (by decide) t11 t3 t12 t43
  have p588 : (f 11 → f 12 → f 27 → f 43 → False):= fun t11 t12 t27 t43 => upper 11 12 27 43 (by decide) t11 t12 t27 t43
  have p589 : (f 11 → f 12 → f 27 → f 75 → False):= fun t11 t12 t27 t75 => upper 11 12 27 75 (by decide) t11 t12 t27 t75
  have p590 : (f 11 → f 12 → f 43 → f 75 → False):= fun t11 t12 t43 t75 => upper 11 12 43 75 (by decide) t11 t12 t43 t75
  have p607 : (f 3 → f 11 → f 27 → f 43 → False):= fun t3 t11 t27 t43 => upper 11 3 27 43 (by decide) t11 t3 t27 t43
  have p610 : (f 11 → f 27 → f 43 → f 75 → False):= fun t11 t27 t43 t75 => upper 11 27 43 75 (by decide) t11 t27 t43 t75
  have p611 : (¬f 3 → ¬f 9 → f 11 → ¬f 15 → ¬f 27 → ¬f 43 → ¬f 75 → ¬f 139 → False):= fun n3 n9 n11 n15 n27 n43 n75 n139 => lowFive 10 2 8 14 26 42 11 (by decide +kernel) n11 n75 n139 n3 n9 n15 n27 n43
  have p620 : (f 11 → f 12 → f 43 → f 44 → False):= square 11 12 43 44 (by unfold near; decide)
  have p621 : (f 11 → f 12 → f 75 → f 76 → False):= square 11 12 75 76 (by unfold near; decide)
  have p625 : (f 11 → f 27 → f 43 → f 59 → False):= square 11 27 43 59 (by unfold near; decide)
  have p628 : (f 129 → f 139 → False):= exclude 0 10 (by decide +kernel)
  have p665 : (f 4 → f 12 → f 28 → f 76 → False):= fun t4 t12 t28 t76 => upper 12 4 28 76 (by decide) t12 t4 t28 t76
  have p668 : (¬f 4 → ¬f 10 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n4 n10 n12 n16 n28 n44 n76 n140 => lowFive 11 3 9 15 27 43 10 (by decide +kernel) n12 n76 n140 n4 n10 n16 n28 n44
  have p669 : (¬f 4 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n4 n11 n12 n16 n28 n44 n76 n140 => lowFive 11 3 10 15 27 43 9 (by decide +kernel) n12 n76 n140 n4 n11 n16 n28 n44
  have p670 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n4 n10 n11 n12 n28 n44 n76 n140 => lowFive 11 3 9 10 27 43 15 (by decide +kernel) n12 n76 n140 n4 n10 n11 n28 n44
  have p671 : (¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n10 n11 n12 n16 n28 n44 n76 n140 => lowFive 11 9 10 15 27 43 3 (by decide +kernel) n12 n76 n140 n10 n11 n16 n28 n44
  have p672 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n4 n10 n11 n12 n16 n44 n76 n140 => lowFive 11 3 9 10 15 43 27 (by decide +kernel) n12 n76 n140 n4 n10 n11 n16 n44
  have p673 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 76 → ¬f 140 → False):= fun n4 n10 n11 n12 n16 n28 n76 n140 => lowFive 11 3 9 10 15 27 43 (by decide +kernel) n12 n76 n140 n4 n10 n11 n16 n28
  have p674 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 140 → False):= fun n4 n10 n11 n12 n16 n28 n44 n140 => lowSix 11 3 9 10 15 27 43 (by decide +kernel) n12 n140 n4 n10 n11 n16 n28 n44
  have p682 : (f 131 → f 140 → False):= exclude 2 11 (by decide +kernel)
  have p684 : (f 136 → f 140 → False):= exclude 7 11 (by decide +kernel)
  have p699 : (f 14 → f 29 → False):= fun t14 t29 => upper 13 14 29 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t29 (alt 12 (by simp) (by decide))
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
  have p731 : (f 14 → f 78 → False):= fun n14 n78 => square 13 14 77 78 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n14 (alt 12 (by simp) (by decide)) n78
  have p734 : (f 15 → f 79 → False):= fun n15 n79 => square 13 15 77 79 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n15 (alt 12 (by simp) (by decide)) n79
  have p736 : (f 29 → f 93 → False):= fun n29 n93 => square 13 29 77 93 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n29 (alt 12 (by simp) (by decide)) n93
  have p737 : (f 45 → f 109 → False):= fun n45 n109 => square 13 45 77 109 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n45 (alt 12 (by simp) (by decide)) n109
  have p738 : (f 129 → f 141 → False):= exclude 0 12 (by decide +kernel)
  have p749 : (f 6 → f 10 → f 14 → False):= fun t6 t10 t14 => upper 14 6 10 13 (by decide) t14 t6 t10 (basePin 12 (by simp) (by decide))
  have p750 : (f 10 → f 14 → f 30 → False):= fun t10 t14 t30 => upper 14 10 13 30 (by decide) t14 t10 (basePin 12 (by simp) (by decide)) t30
  have p753 : (f 6 → f 14 → f 30 → False):= fun t6 t14 t30 => upper 14 6 13 30 (by decide) t14 t6 (basePin 12 (by simp) (by decide)) t30
  have p779 : (¬f 6 → ¬f 10 → f 14 → ¬f 16 → ¬f 30 → ¬f 46 → ¬f 78 → ¬f 142 → False):= fun n6 n10 n14 n16 n30 n46 n78 n142 => lowFive 13 5 9 15 29 45 12 (by decide +kernel) n14 n78 n142 n6 n10 n16 n30 n46
  have p814 : (f 11 → f 15 → f 31 → False):= fun t11 t15 t31 => upper 15 11 13 31 (by decide) t15 t11 (basePin 12 (by simp) (by decide)) t31
  have p817 : (f 7 → f 15 → f 31 → False):= fun t7 t15 t31 => upper 15 7 13 31 (by decide) t15 t7 (basePin 12 (by simp) (by decide)) t31
  have p862 : (f 15 → f 16 → f 32 → False):= fun t15 t16 t32 => upper 16 8 15 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t15 t32
  have p872 : (f 14 → f 16 → f 32 → False):= fun t14 t16 t32 => upper 16 8 14 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t14 t32
  have p878 : (f 12 → f 16 → f 32 → False):= fun t12 t16 t32 => upper 16 8 12 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t32
  have p879 : (f 12 → f 16 → f 48 → False):= fun t12 t16 t48 => upper 16 8 12 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t48
  have p884 : (f 16 → f 32 → f 48 → False):= fun t16 t32 t48 => upper 16 8 32 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t32 t48
  have p985 : (f 18 → f 20 → f 22 → f 26 → False):= fun t18 t20 t22 t26 => upper 18 20 22 26 (by decide) t18 t20 t22 t26
  have p989 : (f 2 → f 18 → f 20 → f 26 → False):= fun t2 t18 t20 t26 => upper 18 2 20 26 (by decide) t18 t2 t20 t26
  have p990 : (f 18 → f 20 → f 26 → f 50 → False):= fun t18 t20 t26 t50 => upper 18 20 26 50 (by decide) t18 t20 t26 t50
  have p991 : (f 18 → f 20 → f 26 → f 82 → False):= fun t18 t20 t26 t82 => upper 18 20 26 82 (by decide) t18 t20 t26 t82
  have p995 : (f 2 → f 18 → f 22 → f 26 → False):= fun t2 t18 t22 t26 => upper 18 2 22 26 (by decide) t18 t2 t22 t26
  have p997 : (f 18 → f 22 → f 26 → f 82 → False):= fun t18 t22 t26 t82 => upper 18 22 26 82 (by decide) t18 t22 t26 t82
  have p1006 : (¬f 2 → ¬f 17 → f 18 → ¬f 22 → ¬f 26 → ¬f 50 → ¬f 82 → ¬f 146 → False):= fun n2 n17 n18 n22 n26 n50 n82 n146 => lowFive 17 1 16 21 25 49 19 (by decide +kernel) n18 n82 n146 n2 n17 n22 n26 n50
  have p1007 : (¬f 2 → ¬f 17 → f 18 → ¬f 20 → ¬f 26 → ¬f 50 → ¬f 82 → ¬f 146 → False):= fun n2 n17 n18 n20 n26 n50 n82 n146 => lowFive 17 1 16 19 25 49 21 (by decide +kernel) n18 n82 n146 n2 n17 n20 n26 n50
  have p1022 : (f 129 → f 146 → False):= exclude 0 17 (by decide +kernel)
  have p1024 : (f 134 → f 146 → False):= exclude 5 17 (by decide +kernel)
  have p1035 : (f 19 → f 20 → f 23 → f 27 → False):= fun t19 t20 t23 t27 => upper 19 20 23 27 (by decide) t19 t20 t23 t27
  have p1038 : (f 19 → f 20 → f 23 → f 83 → False):= fun t19 t20 t23 t83 => upper 19 20 23 83 (by decide) t19 t20 t23 t83
  have p1039 : (f 3 → f 19 → f 20 → f 27 → False):= fun t3 t19 t20 t27 => upper 19 3 20 27 (by decide) t19 t3 t20 t27
  have p1040 : (f 19 → f 20 → f 27 → f 51 → False):= fun t19 t20 t27 t51 => upper 19 20 27 51 (by decide) t19 t20 t27 t51
  have p1041 : (f 19 → f 20 → f 27 → f 83 → False):= fun t19 t20 t27 t83 => upper 19 20 27 83 (by decide) t19 t20 t27 t83
  have p1055 : (f 3 → f 19 → f 23 → f 27 → False):= fun t3 t19 t23 t27 => upper 19 3 23 27 (by decide) t19 t3 t23 t27
  have p1056 : (f 19 → f 23 → f 27 → f 51 → False):= fun t19 t23 t27 t51 => upper 19 23 27 51 (by decide) t19 t23 t27 t51
  have p1057 : (f 19 → f 23 → f 27 → f 83 → False):= fun t19 t23 t27 t83 => upper 19 23 27 83 (by decide) t19 t23 t27 t83
  have p1061 : (f 3 → f 19 → f 27 → f 51 → False):= fun t3 t19 t27 t51 => upper 19 3 27 51 (by decide) t19 t3 t27 t51
  have p1065 : (¬f 3 → ¬f 17 → f 19 → ¬f 23 → ¬f 27 → ¬f 51 → ¬f 83 → ¬f 147 → False):= fun n3 n17 n19 n23 n27 n51 n83 n147 => lowFive 18 2 16 22 26 50 19 (by decide +kernel) n19 n83 n147 n3 n17 n23 n27 n51
  have p1082 : (f 129 → f 147 → False):= exclude 0 18 (by decide +kernel)
  have p1115 : (f 18 → f 20 → f 52 → f 84 → False):= fun t18 t20 t52 t84 => upper 20 18 52 84 (by decide) t20 t18 t52 t84
  have p1124 : (f 20 → f 28 → f 52 → f 84 → False):= fun t20 t28 t52 t84 => upper 20 28 52 84 (by decide) t20 t28 t52 t84
  have p1126 : (¬f 4 → ¬f 18 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False):= fun n4 n18 n20 n24 n28 n52 n84 n148 => lowFive 19 3 17 23 27 51 18 (by decide +kernel) n20 n84 n148 n4 n18 n24 n28 n52
  have p1127 : (¬f 4 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False):= fun n4 n19 n20 n24 n28 n52 n84 n148 => lowFive 19 3 18 23 27 51 17 (by decide +kernel) n20 n84 n148 n4 n19 n24 n28 n52
  have p1129 : (¬f 4 → ¬f 18 → ¬f 19 → f 20 → ¬f 24 → ¬f 52 → ¬f 84 → ¬f 148 → False):= fun n4 n18 n19 n20 n24 n52 n84 n148 => lowFive 19 3 17 18 23 51 27 (by decide +kernel) n20 n84 n148 n4 n18 n19 n24 n52
  have p1130 : (¬f 18 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False):= fun n18 n19 n20 n24 n28 n52 n84 n148 => lowFive 19 17 18 23 27 51 3 (by decide +kernel) n20 n84 n148 n18 n19 n24 n28 n52
  have p1131 : (¬f 4 → ¬f 18 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 84 → ¬f 148 → False):= fun n4 n18 n19 n20 n24 n28 n84 n148 => lowFive 19 3 17 18 23 27 51 (by decide +kernel) n20 n84 n148 n4 n18 n19 n24 n28
  have p1144 : (f 140 → f 148 → False):= exclude 11 19 (by decide +kernel)
  have p1183 : (¬f 5 → ¬f 17 → f 21 → ¬f 23 → ¬f 29 → ¬f 53 → ¬f 85 → ¬f 149 → False):= fun n5 n17 n21 n23 n29 n53 n85 n149 => lowFive 20 4 16 22 28 52 21 (by decide +kernel) n21 n85 n149 n5 n17 n23 n29 n53
  have p1184 : (¬f 5 → ¬f 17 → f 21 → ¬f 22 → ¬f 29 → ¬f 53 → ¬f 85 → ¬f 149 → False):= fun n5 n17 n21 n22 n29 n53 n85 n149 => lowFive 20 4 16 21 28 52 22 (by decide +kernel) n21 n85 n149 n5 n17 n22 n29 n53
  have p1200 : (f 129 → f 149 → False):= exclude 0 20 (by decide +kernel)
  have p1222 : (f 6 → f 21 → f 22 → f 54 → False):= fun t6 t21 t22 t54 => upper 22 6 21 54 (by decide) t22 t6 t21 t54
  have p1236 : (f 18 → f 22 → f 30 → f 54 → False):= fun t18 t22 t30 t54 => upper 22 18 30 54 (by decide) t22 t18 t30 t54
  have p1243 : (f 22 → f 30 → f 54 → f 86 → False):= fun t22 t30 t54 t86 => upper 22 30 54 86 (by decide) t22 t30 t54 t86
  have p1245 : (¬f 6 → ¬f 18 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False):= fun n6 n18 n22 n24 n30 n54 n86 n150 => lowFive 21 5 17 23 29 53 20 (by decide +kernel) n22 n86 n150 n6 n18 n24 n30 n54
  have p1247 : (¬f 6 → ¬f 21 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False):= fun n6 n21 n22 n24 n30 n54 n86 n150 => lowFive 21 5 20 23 29 53 17 (by decide +kernel) n22 n86 n150 n6 n21 n24 n30 n54
  have p1248 : (¬f 6 → ¬f 18 → ¬f 21 → f 22 → ¬f 24 → ¬f 54 → ¬f 86 → ¬f 150 → False):= fun n6 n18 n21 n22 n24 n54 n86 n150 => lowFive 21 5 17 20 23 53 29 (by decide +kernel) n22 n86 n150 n6 n18 n21 n24 n54
  have p1249 : (¬f 18 → ¬f 21 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False):= fun n18 n21 n22 n24 n30 n54 n86 n150 => lowFive 21 17 20 23 29 53 5 (by decide +kernel) n22 n86 n150 n18 n21 n24 n30 n54
  have p1263 : (f 140 → f 150 → False):= exclude 11 21 (by decide +kernel)
  have p1267 : (f 148 → f 150 → False):= exclude 19 21 (by decide +kernel)
  have p1288 : (f 21 → f 23 → f 31 → f 55 → False):= fun t21 t23 t31 t55 => upper 23 21 31 55 (by decide) t23 t21 t31 t55
  have p1290 : (f 7 → f 21 → f 23 → f 55 → False):= fun t7 t21 t23 t55 => upper 23 7 21 55 (by decide) t23 t7 t21 t55
  have p1294 : (f 19 → f 23 → f 31 → f 55 → False):= fun t19 t23 t31 t55 => upper 23 19 31 55 (by decide) t23 t19 t31 t55
  have p1299 : (f 7 → f 23 → f 31 → f 55 → False):= fun t7 t23 t31 t55 => upper 23 7 31 55 (by decide) t23 t7 t31 t55
  have p1301 : (f 23 → f 31 → f 55 → f 87 → False):= fun t23 t31 t55 t87 => upper 23 31 55 87 (by decide) t23 t31 t55 t87
  have p1304 : (¬f 7 → ¬f 19 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → ¬f 151 → False):= fun n7 n19 n23 n24 n31 n55 n87 n151 => lowFive 22 6 18 23 30 54 20 (by decide +kernel) n23 n87 n151 n7 n19 n24 n31 n55
  have p1305 : (¬f 7 → ¬f 21 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → ¬f 151 → False):= fun n7 n21 n23 n24 n31 n55 n87 n151 => lowFive 22 6 20 23 30 54 18 (by decide +kernel) n23 n87 n151 n7 n21 n24 n31 n55
  have p1321 : (f 140 → f 151 → False):= exclude 11 22 (by decide +kernel)
  have p1325 : (f 148 → f 151 → False):= exclude 19 22 (by decide +kernel)
  have p1358 : (f 24 → f 32 → f 56 → False):= fun t24 t32 t56 => upper 24 8 32 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t32 t56
  have p1383 : (f 25 → f 26 → f 27 → f 29 → False):= fun t25 t26 t27 t29 => upper 25 26 27 29 (by decide) t25 t26 t27 t29
  have p1386 : (f 25 → f 26 → f 27 → f 57 → False):= fun t25 t26 t27 t57 => upper 25 26 27 57 (by decide) t25 t26 t27 t57
  have p1387 : (f 25 → f 26 → f 27 → f 89 → False):= fun t25 t26 t27 t89 => upper 25 26 27 89 (by decide) t25 t26 t27 t89
  have p1453 : (f 10 → f 25 → f 26 → f 30 → False):= fun t10 t25 t26 t30 => upper 26 10 25 30 (by decide) t26 t10 t25 t30
  have p1472 : (f 10 → f 18 → f 26 → f 30 → False):= fun t10 t18 t26 t30 => upper 26 10 18 30 (by decide) t26 t10 t18 t30
  have p1475 : (f 10 → f 26 → f 30 → f 58 → False):= fun t10 t26 t30 t58 => upper 26 10 30 58 (by decide) t26 t10 t30 t58
  have p1476 : (f 10 → f 26 → f 30 → f 90 → False):= fun t10 t26 t30 t90 => upper 26 10 30 90 (by decide) t26 t10 t30 t90
  have p1478 : (f 10 → f 18 → f 26 → f 58 → False):= fun t10 t18 t26 t58 => upper 26 10 18 58 (by decide) t26 t10 t18 t58
  have p1482 : (¬f 10 → ¬f 18 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False):= fun n10 n18 n26 n28 n30 n58 n90 n154 => lowFive 25 9 17 27 29 57 24 (by decide +kernel) n26 n90 n154 n10 n18 n28 n30 n58
  have p1485 : (¬f 10 → ¬f 25 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False):= fun n10 n25 n26 n28 n30 n58 n90 n154 => lowFive 25 9 24 27 29 57 17 (by decide +kernel) n26 n90 n154 n10 n25 n28 n30 n58
  have p1486 : (¬f 18 → ¬f 25 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False):= fun n18 n25 n26 n28 n30 n58 n90 n154 => lowFive 25 17 24 27 29 57 9 (by decide +kernel) n26 n90 n154 n18 n25 n28 n30 n58
  have p1500 : (f 140 → f 154 → False):= exclude 11 25 (by decide +kernel)
  have p1522 : (f 19 → f 25 → f 27 → f 31 → False):= fun t19 t25 t27 t31 => upper 27 19 25 31 (by decide) t27 t19 t25 t31
  have p1523 : (f 11 → f 25 → f 27 → f 31 → False):= fun t11 t25 t27 t31 => upper 27 11 25 31 (by decide) t27 t11 t25 t31
  have p1524 : (f 25 → f 27 → f 31 → f 59 → False):= fun t25 t27 t31 t59 => upper 27 25 31 59 (by decide) t27 t25 t31 t59
  have p1525 : (f 25 → f 27 → f 31 → f 91 → False):= fun t25 t27 t31 t91 => upper 27 25 31 91 (by decide) t27 t25 t31 t91
  have p1532 : (f 11 → f 19 → f 27 → f 31 → False):= fun t11 t19 t27 t31 => upper 27 11 19 31 (by decide) t27 t11 t19 t31
  have p1533 : (f 19 → f 27 → f 31 → f 59 → False):= fun t19 t27 t31 t59 => upper 27 19 31 59 (by decide) t27 t19 t31 t59
  have p1543 : (¬f 11 → ¬f 19 → f 27 → ¬f 28 → ¬f 31 → ¬f 59 → ¬f 91 → ¬f 155 → False):= fun n11 n19 n27 n28 n31 n59 n91 n155 => lowFive 26 10 18 27 30 58 24 (by decide +kernel) n27 n91 n155 n11 n19 n28 n31 n59
  have p1544 : (¬f 11 → ¬f 19 → ¬f 25 → f 27 → ¬f 28 → ¬f 59 → ¬f 91 → ¬f 155 → False):= fun n11 n19 n25 n27 n28 n59 n91 n155 => lowFive 26 10 18 24 27 58 30 (by decide +kernel) n27 n91 n155 n11 n19 n25 n28 n59
  have p1545 : (¬f 11 → ¬f 25 → f 27 → ¬f 28 → ¬f 31 → ¬f 59 → ¬f 91 → ¬f 155 → False):= fun n11 n25 n27 n28 n31 n59 n91 n155 => lowFive 26 10 24 27 30 58 18 (by decide +kernel) n27 n91 n155 n11 n25 n28 n31 n59
  have p1549 : (f 27 → f 28 → f 31 → f 32 → False):= square 27 28 31 32 (by unfold near; decide)
  have p1568 : (f 26 → f 27 → f 28 → f 32 → False):= fun t26 t27 t28 t32 => upper 28 26 27 32 (by decide) t28 t26 t27 t32
  have p1573 : (f 20 → f 27 → f 28 → f 32 → False):= fun t20 t27 t28 t32 => upper 28 20 27 32 (by decide) t28 t20 t27 t32
  have p1574 : (f 12 → f 27 → f 28 → f 32 → False):= fun t12 t27 t28 t32 => upper 28 12 27 32 (by decide) t28 t12 t27 t32
  have p1575 : (f 27 → f 28 → f 32 → f 60 → False):= fun t27 t28 t32 t60 => upper 28 27 32 60 (by decide) t28 t27 t32 t60
  have p1577 : (f 12 → f 20 → f 27 → f 28 → False):= fun t12 t20 t27 t28 => upper 28 12 20 27 (by decide) t28 t12 t20 t27
  have p1583 : (f 20 → f 26 → f 28 → f 32 → False):= fun t20 t26 t28 t32 => upper 28 20 26 32 (by decide) t28 t20 t26 t32
  have p1584 : (f 12 → f 26 → f 28 → f 32 → False):= fun t12 t26 t28 t32 => upper 28 12 26 32 (by decide) t28 t12 t26 t32
  have p1585 : (f 26 → f 28 → f 32 → f 60 → False):= fun t26 t28 t32 t60 => upper 28 26 32 60 (by decide) t28 t26 t32 t60
  have p1593 : (f 12 → f 20 → f 28 → f 32 → False):= fun t12 t20 t28 t32 => upper 28 12 20 32 (by decide) t28 t12 t20 t32
  have p1594 : (f 20 → f 28 → f 32 → f 60 → False):= fun t20 t28 t32 t60 => upper 28 20 32 60 (by decide) t28 t20 t32 t60
  have p1595 : (f 20 → f 28 → f 32 → f 92 → False):= fun t20 t28 t32 t92 => upper 28 20 32 92 (by decide) t28 t20 t32 t92
  have p1596 : (f 12 → f 28 → f 32 → f 60 → False):= fun t12 t28 t32 t60 => upper 28 12 32 60 (by decide) t28 t12 t32 t60
  have p1597 : (f 12 → f 28 → f 32 → f 92 → False):= fun t12 t28 t32 t92 => upper 28 12 32 92 (by decide) t28 t12 t32 t92
  have p1598 : (f 28 → f 32 → f 60 → f 92 → False):= fun t28 t32 t60 t92 => upper 28 32 60 92 (by decide) t28 t32 t60 t92
  have p1605 : (¬f 12 → ¬f 20 → ¬f 26 → ¬f 27 → f 28 → ¬f 60 → ¬f 92 → ¬f 156 → False):= fun n12 n20 n26 n27 n28 n60 n92 n156 => lowFive 27 11 19 25 26 59 31 (by decide +kernel) n28 n92 n156 n12 n20 n26 n27 n60
  have p1611 : (f 28 → f 32 → f 92 → f 96 → False):= square 28 32 92 96 (by unfold near; decide)
  have p1613 : (f 129 → f 156 → False):= exclude 0 27 (by decide +kernel)
  have p1628 : (f 29 → f 30 → f 31 → False):= fun t29 t30 t31 => upper 29 13 30 31 (by decide) t29 (basePin 12 (by simp) (by decide)) t30 t31
  have p1688 : (f 26 → f 29 → f 30 → f 32 → False):= fun t26 t29 t30 t32 => upper 30 26 29 32 (by decide) t30 t26 t29 t32
  have p1691 : (f 29 → f 30 → f 32 → f 62 → False):= fun t29 t30 t32 t62 => upper 30 29 32 62 (by decide) t30 t29 t32 t62
  have p1703 : (f 22 → f 26 → f 30 → f 32 → False):= fun t22 t26 t30 t32 => upper 30 22 26 32 (by decide) t30 t22 t26 t32
  have p1704 : (f 14 → f 26 → f 30 → f 32 → False):= fun t14 t26 t30 t32 => upper 30 14 26 32 (by decide) t30 t14 t26 t32
  have p1705 : (f 26 → f 30 → f 32 → f 62 → False):= fun t26 t30 t32 t62 => upper 30 26 32 62 (by decide) t30 t26 t32 t62
  have p1706 : (f 26 → f 30 → f 32 → f 94 → False):= fun t26 t30 t32 t94 => upper 30 26 32 94 (by decide) t30 t26 t32 t94
  have p1708 : (f 22 → f 30 → f 32 → f 62 → False):= fun t22 t30 t32 t62 => upper 30 22 32 62 (by decide) t30 t22 t32 t62
  have p1709 : (f 22 → f 30 → f 32 → f 94 → False):= fun t22 t30 t32 t94 => upper 30 22 32 94 (by decide) t30 t22 t32 t94
  have p1710 : (f 14 → f 30 → f 32 → f 62 → False):= fun t14 t30 t32 t62 => upper 30 14 32 62 (by decide) t30 t14 t32 t62
  have p1712 : (f 30 → f 32 → f 62 → f 94 → False):= fun t30 t32 t62 t94 => upper 30 32 62 94 (by decide) t30 t32 t62 t94
  have p1714 : (f 22 → f 26 → f 30 → f 62 → False):= fun t22 t26 t30 t62 => upper 30 22 26 62 (by decide) t30 t22 t26 t62
  have p1724 : (¬f 14 → ¬f 22 → ¬f 26 → ¬f 29 → f 30 → ¬f 62 → ¬f 94 → ¬f 158 → False):= fun n14 n22 n26 n29 n30 n62 n94 n158 => lowFive 29 13 21 25 28 61 31 (by decide +kernel) n30 n94 n158 n14 n22 n26 n29 n62
  have p1730 : (f 30 → f 32 → f 62 → f 64 → False):= square 30 32 62 64 (by unfold near; decide)
  have p1731 : (f 30 → f 32 → f 94 → f 96 → False):= square 30 32 94 96 (by unfold near; decide)
  have p1733 : (f 129 → f 158 → False):= exclude 0 29 (by decide +kernel)
  have p1747 : (f 27 → f 29 → f 31 → f 32 → False):= fun t27 t29 t31 t32 => upper 31 27 29 32 (by decide) t31 t27 t29 t32
  have p1748 : (f 23 → f 29 → f 31 → f 32 → False):= fun t23 t29 t31 t32 => upper 31 23 29 32 (by decide) t31 t23 t29 t32
  have p1752 : (f 23 → f 27 → f 31 → f 32 → False):= fun t23 t27 t31 t32 => upper 31 23 27 32 (by decide) t31 t23 t27 t32
  have p1753 : (f 15 → f 27 → f 31 → f 32 → False):= fun t15 t27 t31 t32 => upper 31 15 27 32 (by decide) t31 t15 t27 t32
  have p1754 : (f 27 → f 31 → f 32 → f 63 → False):= fun t27 t31 t32 t63 => upper 31 27 32 63 (by decide) t31 t27 t32 t63
  have p1755 : (f 27 → f 31 → f 32 → f 95 → False):= fun t27 t31 t32 t95 => upper 31 27 32 95 (by decide) t31 t27 t32 t95
  have p1757 : (f 23 → f 31 → f 32 → f 63 → False):= fun t23 t31 t32 t63 => upper 31 23 32 63 (by decide) t31 t23 t32 t63
  have p1782 : (¬f 15 → ¬f 23 → ¬f 27 → ¬f 29 → f 31 → ¬f 63 → ¬f 95 → ¬f 159 → False):= fun n15 n23 n27 n29 n31 n63 n95 n159 => lowFive 30 14 22 26 28 62 31 (by decide +kernel) n31 n95 n159 n15 n23 n27 n29 n63
  have p1790 : (f 31 → f 32 → f 95 → f 96 → False):= square 31 32 95 96 (by unfold near; decide)
  have p1792 : (f 129 → f 159 → False):= exclude 0 30 (by decide +kernel)
  have p1798 : (f 141 → f 159 → False):= exclude 12 30 (by decide +kernel)
  have p1807 : (f 28 → f 30 → f 31 → f 32 → False):= fun t28 t30 t31 t32 => upper 32 28 30 31 (by decide) t32 t28 t30 t31
  have p1811 : (f 30 → f 31 → f 32 → f 96 → False):= fun t30 t31 t32 t96 => upper 32 30 31 96 (by decide) t32 t30 t31 t96
  have p1815 : (f 28 → f 31 → f 32 → f 96 → False):= fun t28 t31 t32 t96 => upper 32 28 31 96 (by decide) t32 t28 t31 t96
  have p1820 : (f 16 → f 31 → f 32 → f 96 → False):= fun t16 t31 t32 t96 => upper 32 16 31 96 (by decide) t32 t16 t31 t96
  have p1821 : (f 31 → f 32 → f 64 → f 96 → False):= fun t31 t32 t64 t96 => upper 32 31 64 96 (by decide) t32 t31 t64 t96
  have p1825 : (f 28 → f 30 → f 32 → f 96 → False):= fun t28 t30 t32 t96 => upper 32 28 30 96 (by decide) t32 t28 t30 t96
  have p1831 : (f 30 → f 32 → f 64 → f 96 → False):= fun t30 t32 t64 t96 => upper 32 30 64 96 (by decide) t32 t30 t64 t96
  have p1835 : (f 16 → f 28 → f 32 → f 64 → False):= fun t16 t28 t32 t64 => upper 32 16 28 64 (by decide) t32 t16 t28 t64
  have p1837 : (f 28 → f 32 → f 64 → f 96 → False):= fun t28 t32 t64 t96 => upper 32 28 64 96 (by decide) t32 t28 t64 t96
  have p1841 : (f 16 → f 32 → f 64 → f 96 → False):= fun t16 t32 t64 t96 => upper 32 16 64 96 (by decide) t32 t16 t64 t96
  have p1842 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n28 n30 n32 n64 n96 n160 => lowFive 31 15 23 27 29 63 30 (by decide +kernel) n32 n96 n160 n16 n24 n28 n30 n64
  have p1843 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n28 n31 n32 n64 n96 n160 => lowFive 31 15 23 27 30 63 29 (by decide +kernel) n32 n96 n160 n16 n24 n28 n31 n64
  have p1844 : (¬f 16 → ¬f 24 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n30 n31 n32 n64 n96 n160 => lowFive 31 15 23 29 30 63 27 (by decide +kernel) n32 n96 n160 n16 n24 n30 n31 n64
  have p1846 : (¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n24 n28 n30 n31 n32 n64 n96 n160 => lowFive 31 23 27 29 30 63 15 (by decide +kernel) n32 n96 n160 n24 n28 n30 n31 n64
  have p1847 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n28 n30 n31 n32 n96 n160 => lowFive 31 15 23 27 29 30 63 (by decide +kernel) n32 n96 n160 n16 n24 n28 n30 n31
  have p1848 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 160 → False):= fun n16 n24 n28 n30 n31 n32 n64 n160 => lowSix 31 15 23 27 29 30 63 (by decide +kernel) n32 n160 n16 n24 n28 n30 n31 n64
  have p1855 : (f 140 → f 160 → False):= exclude 11 31 (by decide +kernel)
  have p1859 : (f 148 → f 160 → False):= exclude 19 31 (by decide +kernel)
  have p1860 : (f 150 → f 160 → False):= exclude 21 31 (by decide +kernel)
  have p1862 : (f 154 → f 160 → False):= exclude 25 31 (by decide +kernel)
  have p1953 : (f 34 → f 36 → f 38 → f 42 → False):= fun t34 t36 t38 t42 => upper 34 36 38 42 (by decide) t34 t36 t38 t42
  have p1954 : (f 34 → f 36 → f 38 → f 50 → False):= fun t34 t36 t38 t50 => upper 34 36 38 50 (by decide) t34 t36 t38 t50
  have p1955 : (f 2 → f 34 → f 36 → f 38 → False):= fun t2 t34 t36 t38 => upper 34 2 36 38 (by decide) t34 t2 t36 t38
  have p1957 : (f 34 → f 36 → f 42 → f 50 → False):= fun t34 t36 t42 t50 => upper 34 36 42 50 (by decide) t34 t36 t42 t50
  have p1958 : (f 2 → f 34 → f 36 → f 42 → False):= fun t2 t34 t36 t42 => upper 34 2 36 42 (by decide) t34 t2 t36 t42
  have p1974 : (¬f 2 → ¬f 33 → f 34 → ¬f 38 → ¬f 42 → ¬f 50 → ¬f 98 → ¬f 162 → False):= fun n2 n33 n34 n38 n42 n50 n98 n162 => lowFive 33 1 32 37 41 49 35 (by decide +kernel) n34 n98 n162 n2 n33 n38 n42 n50
  have p1975 : (¬f 2 → ¬f 33 → f 34 → ¬f 36 → ¬f 42 → ¬f 50 → ¬f 98 → ¬f 162 → False):= fun n2 n33 n34 n36 n42 n50 n98 n162 => lowFive 33 1 32 35 41 49 37 (by decide +kernel) n34 n98 n162 n2 n33 n36 n42 n50
  have p1990 : (f 129 → f 162 → False):= exclude 0 33 (by decide +kernel)
  have p1996 : (f 141 → f 162 → False):= exclude 12 33 (by decide +kernel)
  have p2011 : (f 35 → f 36 → f 39 → f 43 → False):= fun t35 t36 t39 t43 => upper 35 36 39 43 (by decide) t35 t36 t39 t43
  have p2012 : (f 35 → f 36 → f 39 → f 51 → False):= fun t35 t36 t39 t51 => upper 35 36 39 51 (by decide) t35 t36 t39 t51
  have p2013 : (f 3 → f 35 → f 36 → f 39 → False):= fun t3 t35 t36 t39 => upper 35 3 36 39 (by decide) t35 t3 t36 t39
  have p2015 : (f 35 → f 36 → f 43 → f 51 → False):= fun t35 t36 t43 t51 => upper 35 36 43 51 (by decide) t35 t36 t43 t51
  have p2016 : (f 3 → f 35 → f 36 → f 43 → False):= fun t3 t35 t36 t43 => upper 35 3 36 43 (by decide) t35 t3 t36 t43
  have p2041 : (¬f 3 → ¬f 33 → f 35 → ¬f 39 → ¬f 43 → ¬f 51 → ¬f 99 → ¬f 163 → False):= fun n3 n33 n35 n39 n43 n51 n99 n163 => lowFive 34 2 32 38 42 50 35 (by decide +kernel) n35 n99 n163 n3 n33 n39 n43 n51
  have p2049 : (f 35 → f 36 → f 43 → f 44 → False):= square 35 36 43 44 (by unfold near; decide)
  have p2058 : (f 129 → f 163 → False):= exclude 0 34 (by decide +kernel)
  have p2077 : (f 34 → f 35 → f 36 → f 52 → False):= fun t34 t35 t36 t52 => upper 36 34 35 52 (by decide) t36 t34 t35 t52
  have p2087 : (f 4 → f 35 → f 36 → f 52 → False):= fun t4 t35 t36 t52 => upper 36 4 35 52 (by decide) t36 t4 t35 t52
  have p2089 : (f 4 → f 35 → f 36 → f 100 → False):= fun t4 t35 t36 t100 => upper 36 4 35 100 (by decide) t36 t4 t35 t100
  have p2097 : (f 4 → f 34 → f 36 → f 52 → False):= fun t4 t34 t36 t52 => upper 36 4 34 52 (by decide) t36 t4 t34 t52
  have p2106 : (f 4 → f 36 → f 44 → f 52 → False):= fun t4 t36 t44 t52 => upper 36 4 44 52 (by decide) t36 t4 t44 t52
  have p2110 : (¬f 4 → ¬f 34 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False):= fun n4 n34 n36 n40 n44 n52 n100 n164 => lowFive 35 3 33 39 43 51 34 (by decide +kernel) n36 n100 n164 n4 n34 n40 n44 n52
  have p2111 : (¬f 4 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False):= fun n4 n35 n36 n40 n44 n52 n100 n164 => lowFive 35 3 34 39 43 51 33 (by decide +kernel) n36 n100 n164 n4 n35 n40 n44 n52
  have p2113 : (¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 52 → ¬f 100 → ¬f 164 → False):= fun n4 n34 n35 n36 n40 n52 n100 n164 => lowFive 35 3 33 34 39 51 43 (by decide +kernel) n36 n100 n164 n4 n34 n35 n40 n52
  have p2114 : (¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 100 → ¬f 164 → False):= fun n4 n34 n35 n36 n40 n44 n100 n164 => lowFive 35 3 33 34 39 43 51 (by decide +kernel) n36 n100 n164 n4 n34 n35 n40 n44
  have p2115 : (¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False):= fun n34 n35 n36 n40 n44 n52 n100 n164 => lowFive 35 33 34 39 43 51 3 (by decide +kernel) n36 n100 n164 n34 n35 n40 n44 n52
  have p2116 : (¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 164 → False):= fun n4 n34 n35 n36 n40 n44 n52 n164 => lowSix 35 3 33 34 39 43 51 (by decide +kernel) n36 n164 n4 n34 n35 n40 n44 n52
  have p2126 : (f 136 → f 164 → False):= exclude 7 35 (by decide +kernel)
  have p2128 : (f 140 → f 164 → False):= exclude 11 35 (by decide +kernel)
  have p2132 : (f 148 → f 164 → False):= exclude 19 35 (by decide +kernel)
  have p2133 : (f 150 → f 164 → False):= exclude 21 35 (by decide +kernel)
  have p2134 : (f 151 → f 164 → False):= exclude 22 35 (by decide +kernel)
  have p2135 : (f 154 → f 164 → False):= exclude 25 35 (by decide +kernel)
  have p2136 : (f 155 → f 164 → False):= exclude 26 35 (by decide +kernel)
  have p2138 : (f 160 → f 164 → False):= exclude 31 35 (by decide +kernel)
  have p2141 : (f 37 → f 38 → f 39 → f 45 → False):= fun t37 t38 t39 t45 => upper 37 38 39 45 (by decide) t37 t38 t39 t45
  have p2142 : (f 37 → f 38 → f 39 → f 53 → False):= fun t37 t38 t39 t53 => upper 37 38 39 53 (by decide) t37 t38 t39 t53
  have p2175 : (¬f 5 → ¬f 33 → f 37 → ¬f 39 → ¬f 45 → ¬f 53 → ¬f 101 → ¬f 165 → False):= fun n5 n33 n37 n39 n45 n53 n101 n165 => lowFive 36 4 32 38 44 52 37 (by decide +kernel) n37 n101 n165 n5 n33 n39 n45 n53
  have p2176 : (¬f 5 → ¬f 33 → f 37 → ¬f 38 → ¬f 45 → ¬f 53 → ¬f 101 → ¬f 165 → False):= fun n5 n33 n37 n38 n45 n53 n101 n165 => lowFive 36 4 32 37 44 52 38 (by decide +kernel) n37 n101 n165 n5 n33 n38 n45 n53
  have p2192 : (f 129 → f 165 → False):= exclude 0 36 (by decide +kernel)
  have p2198 : (f 141 → f 165 → False):= exclude 12 36 (by decide +kernel)
  have p2215 : (f 34 → f 37 → f 38 → f 46 → False):= fun t34 t37 t38 t46 => upper 38 34 37 46 (by decide) t38 t34 t37 t46
  have p2216 : (f 34 → f 37 → f 38 → f 54 → False):= fun t34 t37 t38 t54 => upper 38 34 37 54 (by decide) t38 t34 t37 t54
  have p2217 : (f 6 → f 34 → f 37 → f 38 → False):= fun t6 t34 t37 t38 => upper 38 6 34 37 (by decide) t38 t6 t34 t37
  have p2219 : (f 37 → f 38 → f 46 → f 54 → False):= fun t37 t38 t46 t54 => upper 38 37 46 54 (by decide) t38 t37 t46 t54
  have p2222 : (f 6 → f 37 → f 38 → f 54 → False):= fun t6 t37 t38 t54 => upper 38 6 37 54 (by decide) t38 t6 t37 t54
  have p2235 : (f 34 → f 38 → f 46 → f 54 → False):= fun t34 t38 t46 t54 => upper 38 34 46 54 (by decide) t38 t34 t46 t54
  have p2238 : (f 6 → f 34 → f 38 → f 54 → False):= fun t6 t34 t38 t54 => upper 38 6 34 54 (by decide) t38 t6 t34 t54
  have p2241 : (f 6 → f 38 → f 46 → f 54 → False):= fun t6 t38 t46 t54 => upper 38 6 46 54 (by decide) t38 t6 t46 t54
  have p2245 : (¬f 6 → ¬f 34 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n6 n34 n38 n40 n46 n54 n102 n166 => lowFive 37 5 33 39 45 53 36 (by decide +kernel) n38 n102 n166 n6 n34 n40 n46 n54
  have p2247 : (¬f 6 → ¬f 37 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n6 n37 n38 n40 n46 n54 n102 n166 => lowFive 37 5 36 39 45 53 33 (by decide +kernel) n38 n102 n166 n6 n37 n40 n46 n54
  have p2248 : (¬f 6 → ¬f 34 → ¬f 37 → f 38 → ¬f 40 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n6 n34 n37 n38 n40 n54 n102 n166 => lowFive 37 5 33 36 39 53 45 (by decide +kernel) n38 n102 n166 n6 n34 n37 n40 n54
  have p2249 : (¬f 6 → ¬f 34 → ¬f 37 → f 38 → ¬f 40 → ¬f 46 → ¬f 102 → ¬f 166 → False):= fun n6 n34 n37 n38 n40 n46 n102 n166 => lowFive 37 5 33 36 39 45 53 (by decide +kernel) n38 n102 n166 n6 n34 n37 n40 n46
  have p2250 : (¬f 34 → ¬f 37 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n34 n37 n38 n40 n46 n54 n102 n166 => lowFive 37 33 36 39 45 53 5 (by decide +kernel) n38 n102 n166 n34 n37 n40 n46 n54
  have p2251 : (¬f 6 → ¬f 34 → ¬f 37 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 166 → False):= fun n6 n34 n37 n38 n40 n46 n54 n166 => lowSix 37 5 33 36 39 45 53 (by decide +kernel) n38 n166 n6 n34 n37 n40 n46 n54
  have p2263 : (f 140 → f 166 → False):= exclude 11 37 (by decide +kernel)
  have p2275 : (f 164 → f 166 → False):= exclude 35 37 (by decide +kernel)
  have p2292 : (f 35 → f 37 → f 39 → f 55 → False):= fun t35 t37 t39 t55 => upper 39 35 37 55 (by decide) t39 t35 t37 t55
  have p2293 : (f 7 → f 35 → f 37 → f 39 → False):= fun t7 t35 t37 t39 => upper 39 7 35 37 (by decide) t39 t7 t35 t37
  have p2295 : (f 37 → f 39 → f 47 → f 55 → False):= fun t37 t39 t47 t55 => upper 39 37 47 55 (by decide) t39 t37 t47 t55
  have p2296 : (f 7 → f 37 → f 39 → f 47 → False):= fun t7 t37 t39 t47 => upper 39 7 37 47 (by decide) t39 t7 t37 t47
  have p2298 : (f 7 → f 37 → f 39 → f 55 → False):= fun t7 t37 t39 t55 => upper 39 7 37 55 (by decide) t39 t7 t37 t55
  have p2301 : (f 35 → f 39 → f 47 → f 55 → False):= fun t35 t39 t47 t55 => upper 39 35 47 55 (by decide) t39 t35 t47 t55
  have p2304 : (f 7 → f 35 → f 39 → f 55 → False):= fun t7 t35 t39 t55 => upper 39 7 35 55 (by decide) t39 t7 t35 t55
  have p2305 : (f 35 → f 39 → f 55 → f 103 → False):= fun t35 t39 t55 t103 => upper 39 35 55 103 (by decide) t39 t35 t55 t103
  have p2307 : (f 7 → f 39 → f 47 → f 55 → False):= fun t7 t39 t47 t55 => upper 39 7 47 55 (by decide) t39 t7 t47 t55
  have p2312 : (¬f 7 → ¬f 35 → f 39 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 103 → ¬f 167 → False):= fun n7 n35 n39 n40 n47 n55 n103 n167 => lowFive 38 6 34 39 46 54 36 (by decide +kernel) n39 n103 n167 n7 n35 n40 n47 n55
  have p2313 : (¬f 7 → ¬f 37 → f 39 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 103 → ¬f 167 → False):= fun n7 n37 n39 n40 n47 n55 n103 n167 => lowFive 38 6 36 39 46 54 34 (by decide +kernel) n39 n103 n167 n7 n37 n40 n47 n55
  have p2314 : (¬f 7 → ¬f 35 → ¬f 37 → f 39 → ¬f 40 → ¬f 55 → ¬f 103 → ¬f 167 → False):= fun n7 n35 n37 n39 n40 n55 n103 n167 => lowFive 38 6 34 36 39 54 46 (by decide +kernel) n39 n103 n167 n7 n35 n37 n40 n55
  have p2315 : (¬f 7 → ¬f 35 → ¬f 37 → f 39 → ¬f 40 → ¬f 47 → ¬f 103 → ¬f 167 → False):= fun n7 n35 n37 n39 n40 n47 n103 n167 => lowFive 38 6 34 36 39 46 54 (by decide +kernel) n39 n103 n167 n7 n35 n37 n40 n47
  have p2316 : (¬f 35 → ¬f 37 → f 39 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 103 → ¬f 167 → False):= fun n35 n37 n39 n40 n47 n55 n103 n167 => lowFive 38 34 36 39 46 54 6 (by decide +kernel) n39 n103 n167 n35 n37 n40 n47 n55
  have p2329 : (f 140 → f 167 → False):= exclude 11 38 (by decide +kernel)
  have p2341 : (f 164 → f 167 → False):= exclude 35 38 (by decide +kernel)
  have p2353 : (f 39 → f 40 → f 48 → False):= fun t39 t40 t48 => upper 40 8 39 48 (by decide) t40 (basePin 7 (by simp) (by decide)) t39 t48
  have p2355 : (f 39 → f 40 → f 56 → False):= fun t39 t40 t56 => upper 40 8 39 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t39 t56
  have p2360 : (f 36 → f 38 → f 40 → False):= fun t36 t38 t40 => upper 40 8 36 38 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t38
  have p2363 : (f 38 → f 40 → f 48 → False):= fun t38 t40 t48 => upper 40 8 38 48 (by decide) t40 (basePin 7 (by simp) (by decide)) t38 t48
  have p2365 : (f 38 → f 40 → f 56 → False):= fun t38 t40 t56 => upper 40 8 38 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t38 t56
  have p2371 : (f 36 → f 40 → f 56 → False):= fun t36 t40 t56 => upper 40 8 36 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t56
  have p2374 : (f 40 → f 48 → f 56 → False):= fun t40 t48 t56 => upper 40 8 48 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t48 t56
  have p2407 : (f 41 → f 42 → f 43 → f 45 → False):= fun t41 t42 t43 t45 => upper 41 42 43 45 (by decide) t41 t42 t43 t45
  have p2409 : (f 41 → f 42 → f 43 → f 57 → False):= fun t41 t42 t43 t57 => upper 41 42 43 57 (by decide) t41 t42 t43 t57
  have p2443 : (¬f 9 → ¬f 33 → f 41 → ¬f 42 → ¬f 45 → ¬f 57 → ¬f 105 → ¬f 169 → False):= fun n9 n33 n41 n42 n45 n57 n105 n169 => lowFive 40 8 32 41 44 56 42 (by decide +kernel) n41 n105 n169 n9 n33 n42 n45 n57
  have p2459 : (f 129 → f 169 → False):= exclude 0 40 (by decide +kernel)
  have p2465 : (f 141 → f 169 → False):= exclude 12 40 (by decide +kernel)
  have p2469 : (f 149 → f 169 → False):= exclude 20 40 (by decide +kernel)
  have p2489 : (f 10 → f 34 → f 41 → f 42 → False):= fun t10 t34 t41 t42 => upper 42 10 34 41 (by decide) t42 t10 t34 t41
  have p2505 : (f 10 → f 34 → f 42 → f 46 → False):= fun t10 t34 t42 t46 => upper 42 10 34 46 (by decide) t42 t10 t34 t46
  have p2514 : (¬f 10 → ¬f 34 → f 42 → ¬f 44 → ¬f 46 → ¬f 58 → ¬f 106 → ¬f 170 → False):= fun n10 n34 n42 n44 n46 n58 n106 n170 => lowFive 41 9 33 43 45 57 40 (by decide +kernel) n42 n106 n170 n10 n34 n44 n46 n58
  have p2516 : (¬f 10 → ¬f 34 → ¬f 41 → f 42 → ¬f 44 → ¬f 58 → ¬f 106 → ¬f 170 → False):= fun n10 n34 n41 n42 n44 n58 n106 n170 => lowFive 41 9 33 40 43 57 45 (by decide +kernel) n42 n106 n170 n10 n34 n41 n44 n58
  have p2518 : (¬f 10 → ¬f 34 → ¬f 41 → f 42 → ¬f 44 → ¬f 46 → ¬f 106 → ¬f 170 → False):= fun n10 n34 n41 n42 n44 n46 n106 n170 => lowFive 41 9 33 40 43 45 57 (by decide +kernel) n42 n106 n170 n10 n34 n41 n44 n46
  have p2519 : (¬f 34 → ¬f 41 → f 42 → ¬f 44 → ¬f 46 → ¬f 58 → ¬f 106 → ¬f 170 → False):= fun n34 n41 n42 n44 n46 n58 n106 n170 => lowFive 41 33 40 43 45 57 9 (by decide +kernel) n42 n106 n170 n34 n41 n44 n46 n58
  have p2521 : (f 42 → f 44 → f 46 → f 48 → False):= square 42 44 46 48 (by unfold near; decide)
  have p2532 : (f 140 → f 170 → False):= exclude 11 41 (by decide +kernel)
  have p2544 : (f 164 → f 170 → False):= exclude 35 41 (by decide +kernel)
  have p2562 : (f 35 → f 41 → f 43 → f 47 → False):= fun t35 t41 t43 t47 => upper 43 35 41 47 (by decide) t43 t35 t41 t47
  have p2567 : (f 11 → f 35 → f 41 → f 43 → False):= fun t11 t35 t41 t43 => upper 43 11 35 41 (by decide) t43 t11 t35 t41
  have p2573 : (f 11 → f 35 → f 43 → f 47 → False):= fun t11 t35 t43 t47 => upper 43 11 35 47 (by decide) t43 t11 t35 t47
  have p2574 : (f 35 → f 43 → f 47 → f 107 → False):= fun t35 t43 t47 t107 => upper 43 35 47 107 (by decide) t43 t35 t47 t107
  have p2578 : (f 11 → f 35 → f 43 → f 59 → False):= fun t11 t35 t43 t59 => upper 43 11 35 59 (by decide) t43 t11 t35 t59
  have p2582 : (¬f 11 → ¬f 35 → ¬f 41 → f 43 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False):= fun n11 n35 n41 n43 n47 n59 n107 n171 => lowFive 42 10 34 40 46 58 43 (by decide +kernel) n43 n107 n171 n11 n35 n41 n47 n59
  have p2583 : (¬f 11 → ¬f 35 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False):= fun n11 n35 n43 n44 n47 n59 n107 n171 => lowFive 42 10 34 43 46 58 40 (by decide +kernel) n43 n107 n171 n11 n35 n44 n47 n59
  have p2584 : (¬f 11 → ¬f 35 → ¬f 41 → f 43 → ¬f 44 → ¬f 59 → ¬f 107 → ¬f 171 → False):= fun n11 n35 n41 n43 n44 n59 n107 n171 => lowFive 42 10 34 40 43 58 46 (by decide +kernel) n43 n107 n171 n11 n35 n41 n44 n59
  have p2585 : (¬f 11 → ¬f 41 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False):= fun n11 n41 n43 n44 n47 n59 n107 n171 => lowFive 42 10 40 43 46 58 34 (by decide +kernel) n43 n107 n171 n11 n41 n44 n47 n59
  have p2586 : (¬f 11 → ¬f 35 → ¬f 41 → f 43 → ¬f 44 → ¬f 47 → ¬f 107 → ¬f 171 → False):= fun n11 n35 n41 n43 n44 n47 n107 n171 => lowFive 42 10 34 40 43 46 58 (by decide +kernel) n43 n107 n171 n11 n35 n41 n44 n47
  have p2587 : (¬f 35 → ¬f 41 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False):= fun n35 n41 n43 n44 n47 n59 n107 n171 => lowFive 42 34 40 43 46 58 10 (by decide +kernel) n43 n107 n171 n35 n41 n44 n47 n59
  have p2588 : (¬f 11 → ¬f 35 → ¬f 41 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 171 → False):= fun n11 n35 n41 n43 n44 n47 n59 n171 => lowSix 42 10 34 40 43 46 58 (by decide +kernel) n43 n171 n11 n35 n41 n44 n47 n59
  have p2589 : (f 43 → f 44 → f 47 → f 48 → False):= square 43 44 47 48 (by unfold near; decide)
  have p2593 : (f 43 → f 47 → f 107 → f 111 → False):= square 43 47 107 111 (by unfold near; decide)
  have p2600 : (f 140 → f 171 → False):= exclude 11 42 (by decide +kernel)
  have p2605 : (f 150 → f 171 → False):= exclude 21 42 (by decide +kernel)
  have p2607 : (f 154 → f 171 → False):= exclude 25 42 (by decide +kernel)
  have p2612 : (f 164 → f 171 → False):= exclude 35 42 (by decide +kernel)
  have p2616 : (f 42 → f 43 → f 44 → f 48 → False):= fun t42 t43 t44 t48 => upper 44 42 43 48 (by decide) t44 t42 t43 t48
  have p2617 : (f 36 → f 42 → f 43 → f 44 → False):= fun t36 t42 t43 t44 => upper 44 36 42 43 (by decide) t44 t36 t42 t43
  have p2618 : (f 42 → f 43 → f 44 → f 60 → False):= fun t42 t43 t44 t60 => upper 44 42 43 60 (by decide) t44 t42 t43 t60
  have p2619 : (f 12 → f 42 → f 43 → f 44 → False):= fun t12 t42 t43 t44 => upper 44 12 42 43 (by decide) t44 t12 t42 t43
  have p2621 : (f 36 → f 43 → f 44 → f 48 → False):= fun t36 t43 t44 t48 => upper 44 36 43 48 (by decide) t44 t36 t43 t48
  have p2622 : (f 43 → f 44 → f 48 → f 60 → False):= fun t43 t44 t48 t60 => upper 44 43 48 60 (by decide) t44 t43 t48 t60
  have p2623 : (f 12 → f 43 → f 44 → f 48 → False):= fun t12 t43 t44 t48 => upper 44 12 43 48 (by decide) t44 t12 t43 t48
  have p2626 : (f 12 → f 36 → f 43 → f 44 → False):= fun t12 t36 t43 t44 => upper 44 12 36 43 (by decide) t44 t12 t36 t43
  have p2631 : (f 36 → f 42 → f 44 → f 48 → False):= fun t36 t42 t44 t48 => upper 44 36 42 48 (by decide) t44 t36 t42 t48
  have p2632 : (f 42 → f 44 → f 48 → f 60 → False):= fun t42 t44 t48 t60 => upper 44 42 48 60 (by decide) t44 t42 t48 t60
  have p2633 : (f 12 → f 42 → f 44 → f 48 → False):= fun t12 t42 t44 t48 => upper 44 12 42 48 (by decide) t44 t12 t42 t48
  have p2634 : (f 42 → f 44 → f 48 → f 108 → False):= fun t42 t44 t48 t108 => upper 44 42 48 108 (by decide) t44 t42 t48 t108
  have p2635 : (f 36 → f 42 → f 44 → f 60 → False):= fun t36 t42 t44 t60 => upper 44 36 42 60 (by decide) t44 t36 t42 t60
  have p2637 : (f 36 → f 42 → f 44 → f 108 → False):= fun t36 t42 t44 t108 => upper 44 36 42 108 (by decide) t44 t36 t42 t108
  have p2642 : (f 12 → f 36 → f 44 → f 48 → False):= fun t12 t36 t44 t48 => upper 44 12 36 48 (by decide) t44 t12 t36 t48
  have p2644 : (f 12 → f 44 → f 48 → f 60 → False):= fun t12 t44 t48 t60 => upper 44 12 48 60 (by decide) t44 t12 t48 t60
  have p2647 : (f 12 → f 36 → f 44 → f 60 → False):= fun t12 t36 t44 t60 => upper 44 12 36 60 (by decide) t44 t12 t36 t60
  have p2651 : (¬f 12 → ¬f 36 → ¬f 42 → f 44 → ¬f 48 → ¬f 60 → ¬f 108 → ¬f 172 → False):= fun n12 n36 n42 n44 n48 n60 n108 n172 => lowFive 43 11 35 41 47 59 42 (by decide +kernel) n44 n108 n172 n12 n36 n42 n48 n60
  have p2667 : (f 141 → f 172 → False):= exclude 12 43 (by decide +kernel)
  have p2710 : (f 41 → f 45 → f 61 → False):= fun t41 t45 t61 => upper 45 13 41 61 (by decide) t45 (basePin 12 (by simp) (by decide)) t41 t61
  have p2713 : (f 37 → f 45 → f 61 → False):= fun t37 t45 t61 => upper 45 13 37 61 (by decide) t45 (basePin 12 (by simp) (by decide)) t37 t61
  have p2752 : (f 42 → f 45 → f 46 → f 48 → False):= fun t42 t45 t46 t48 => upper 46 42 45 48 (by decide) t46 t42 t45 t48
  have p2757 : (f 38 → f 42 → f 45 → f 46 → False):= fun t38 t42 t45 t46 => upper 46 38 42 45 (by decide) t46 t38 t42 t45
  have p2761 : (f 38 → f 45 → f 46 → f 62 → False):= fun t38 t45 t46 t62 => upper 46 38 45 62 (by decide) t46 t38 t45 t62
  have p2767 : (f 38 → f 42 → f 46 → f 48 → False):= fun t38 t42 t46 t48 => upper 46 38 42 48 (by decide) t46 t38 t42 t48
  have p2768 : (f 42 → f 46 → f 48 → f 62 → False):= fun t42 t46 t48 t62 => upper 46 42 48 62 (by decide) t46 t42 t48 t62
  have p2769 : (f 14 → f 42 → f 46 → f 48 → False):= fun t14 t42 t46 t48 => upper 46 14 42 48 (by decide) t46 t14 t42 t48
  have p2770 : (f 42 → f 46 → f 48 → f 110 → False):= fun t42 t46 t48 t110 => upper 46 42 48 110 (by decide) t46 t42 t48 t110
  have p2771 : (f 38 → f 46 → f 48 → f 62 → False):= fun t38 t46 t48 t62 => upper 46 38 48 62 (by decide) t46 t38 t48 t62
  have p2773 : (f 38 → f 46 → f 48 → f 110 → False):= fun t38 t46 t48 t110 => upper 46 38 48 110 (by decide) t46 t38 t48 t110
  have p2775 : (f 46 → f 48 → f 62 → f 110 → False):= fun t46 t48 t62 t110 => upper 46 48 62 110 (by decide) t46 t48 t62 t110
  have p2777 : (f 38 → f 42 → f 46 → f 62 → False):= fun t38 t42 t46 t62 => upper 46 38 42 62 (by decide) t46 t38 t42 t62
  have p2778 : (f 14 → f 38 → f 42 → f 46 → False):= fun t14 t38 t42 t46 => upper 46 14 38 42 (by decide) t46 t14 t38 t42
  have p2779 : (f 38 → f 42 → f 46 → f 110 → False):= fun t38 t42 t46 t110 => upper 46 38 42 110 (by decide) t46 t38 t42 t110
  have p2781 : (f 42 → f 46 → f 62 → f 110 → False):= fun t42 t46 t62 t110 => upper 46 42 62 110 (by decide) t46 t42 t62 t110
  have p2783 : (f 14 → f 38 → f 46 → f 62 → False):= fun t14 t38 t46 t62 => upper 46 14 38 62 (by decide) t46 t14 t38 t62
  have p2784 : (f 38 → f 46 → f 62 → f 110 → False):= fun t38 t46 t62 t110 => upper 46 38 62 110 (by decide) t46 t38 t62 t110
  have p2794 : (f 46 → f 48 → f 62 → f 64 → False):= square 46 48 62 64 (by unfold near; decide)
  have p2819 : (f 43 → f 45 → f 47 → f 48 → False):= fun t43 t45 t47 t48 => upper 47 43 45 48 (by decide) t47 t43 t45 t48
  have p2824 : (f 39 → f 43 → f 47 → f 48 → False):= fun t39 t43 t47 t48 => upper 47 39 43 48 (by decide) t47 t39 t43 t48
  have p2825 : (f 43 → f 47 → f 48 → f 63 → False):= fun t43 t47 t48 t63 => upper 47 43 48 63 (by decide) t47 t43 t48 t63
  have p2826 : (f 15 → f 43 → f 47 → f 48 → False):= fun t15 t43 t47 t48 => upper 47 15 43 48 (by decide) t47 t15 t43 t48
  have p2827 : (f 43 → f 47 → f 48 → f 111 → False):= fun t43 t47 t48 t111 => upper 47 43 48 111 (by decide) t47 t43 t48 t111
  have p2828 : (f 39 → f 47 → f 48 → f 63 → False):= fun t39 t47 t48 t63 => upper 47 39 48 63 (by decide) t47 t39 t48 t63
  have p2829 : (f 15 → f 39 → f 47 → f 48 → False):= fun t15 t39 t47 t48 => upper 47 15 39 48 (by decide) t47 t15 t39 t48
  have p2830 : (f 39 → f 47 → f 48 → f 111 → False):= fun t39 t47 t48 t111 => upper 47 39 48 111 (by decide) t47 t39 t48 t111
  have p2832 : (f 47 → f 48 → f 63 → f 111 → False):= fun t47 t48 t63 t111 => upper 47 48 63 111 (by decide) t47 t48 t63 t111
  have p2834 : (f 39 → f 43 → f 45 → f 47 → False):= fun t39 t43 t45 t47 => upper 47 39 43 45 (by decide) t47 t39 t43 t45
  have p2844 : (f 39 → f 43 → f 47 → f 63 → False):= fun t39 t43 t47 t63 => upper 47 39 43 63 (by decide) t47 t39 t43 t63
  have p2846 : (f 39 → f 43 → f 47 → f 111 → False):= fun t39 t43 t47 t111 => upper 47 39 43 111 (by decide) t47 t39 t43 t111
  have p2848 : (f 43 → f 47 → f 63 → f 111 → False):= fun t43 t47 t63 t111 => upper 47 43 63 111 (by decide) t47 t43 t63 t111
  have p2891 : (f 46 → f 47 → f 48 → f 112 → False):= fun t46 t47 t48 t112 => upper 48 46 47 112 (by decide) t48 t46 t47 t112
  have p2911 : (f 16 → f 46 → f 48 → f 112 → False):= fun t16 t46 t48 t112 => upper 48 16 46 112 (by decide) t48 t16 t46 t112
  have p2922 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False):= fun n16 n40 n44 n46 n48 n64 n112 n176 => lowFive 47 15 39 43 45 63 46 (by decide +kernel) n48 n112 n176 n16 n40 n44 n46 n64
  have p2923 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 47 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False):= fun n16 n40 n44 n47 n48 n64 n112 n176 => lowFive 47 15 39 43 46 63 45 (by decide +kernel) n48 n112 n176 n16 n40 n44 n47 n64
  have p2924 : (¬f 16 → ¬f 40 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False):= fun n16 n40 n46 n47 n48 n64 n112 n176 => lowFive 47 15 39 45 46 63 43 (by decide +kernel) n48 n112 n176 n16 n40 n46 n47 n64
  have p2926 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 112 → ¬f 176 → False):= fun n16 n40 n44 n46 n47 n48 n112 n176 => lowFive 47 15 39 43 45 46 63 (by decide +kernel) n48 n112 n176 n16 n40 n44 n46 n47
  have p2927 : (¬f 40 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False):= fun n40 n44 n46 n47 n48 n64 n112 n176 => lowFive 47 39 43 45 46 63 15 (by decide +kernel) n48 n112 n176 n40 n44 n46 n47 n64
  have p2928 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 176 → False):= fun n16 n40 n44 n46 n47 n48 n64 n176 => lowSix 47 15 39 43 45 46 63 (by decide +kernel) n48 n176 n16 n40 n44 n46 n47 n64
  have p2930 : (f 130 → f 176 → False):= exclude 1 47 (by decide +kernel)
  have p2931 : (f 131 → f 176 → False):= exclude 2 47 (by decide +kernel)
  have p2933 : (f 136 → f 176 → False):= exclude 7 47 (by decide +kernel)
  have p2935 : (f 140 → f 176 → False):= exclude 11 47 (by decide +kernel)
  have p2939 : (f 148 → f 176 → False):= exclude 19 47 (by decide +kernel)
  have p2940 : (f 150 → f 176 → False):= exclude 21 47 (by decide +kernel)
  have p2941 : (f 151 → f 176 → False):= exclude 22 47 (by decide +kernel)
  have p2942 : (f 154 → f 176 → False):= exclude 25 47 (by decide +kernel)
  have p2943 : (f 155 → f 176 → False):= exclude 26 47 (by decide +kernel)
  have p2945 : (f 160 → f 176 → False):= exclude 31 47 (by decide +kernel)
  have p2947 : (f 164 → f 176 → False):= exclude 35 47 (by decide +kernel)
  have p2948 : (f 166 → f 176 → False):= exclude 37 47 (by decide +kernel)
  have p2949 : (f 167 → f 176 → False):= exclude 38 47 (by decide +kernel)
  have p2950 : (f 170 → f 176 → False):= exclude 41 47 (by decide +kernel)
  have p2951 : (f 171 → f 176 → False):= exclude 42 47 (by decide +kernel)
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
  have p3007 : (f 134 → f 177 → False):= exclude 5 48 (by decide +kernel)
  have p3011 : (f 141 → f 177 → False):= exclude 12 48 (by decide +kernel)
  have p3025 : (f 169 → f 177 → False):= exclude 40 48 (by decide +kernel)
  have p3029 : (f 50 → f 52 → f 54 → False):= fun t50 t52 t54 => upper 50 49 52 54 (by decide) t50 (basePin 48 (by simp) (by decide)) t52 t54
  have p3031 : (f 34 → f 50 → f 52 → False):= fun t34 t50 t52 => upper 50 34 49 52 (by decide) t50 t34 (basePin 48 (by simp) (by decide)) t52
  have p3041 : (f 18 → f 34 → f 50 → False):= fun t18 t34 t50 => upper 50 18 34 49 (by decide) t50 t18 t34 (basePin 48 (by simp) (by decide))
  have p3101 : (f 51 → f 52 → f 55 → False):= fun t51 t52 t55 => upper 51 49 52 55 (by decide) t51 (basePin 48 (by simp) (by decide)) t52 t55
  have p3103 : (f 35 → f 51 → f 52 → False):= fun t35 t51 t52 => upper 51 35 49 52 (by decide) t51 t35 (basePin 48 (by simp) (by decide)) t52
  have p3117 : (f 35 → f 51 → f 55 → False):= fun t35 t51 t55 => upper 51 35 49 55 (by decide) t51 t35 (basePin 48 (by simp) (by decide)) t55
  have p3137 : (¬f 19 → ¬f 35 → f 51 → ¬f 52 → ¬f 55 → ¬f 59 → ¬f 115 → ¬f 179 → False):= fun n19 n35 n51 n52 n55 n59 n115 n179 => lowFive 50 18 34 51 54 58 48 (by decide +kernel) n51 n115 n179 n19 n35 n52 n55 n59
  have p3150 : (f 131 → f 179 → False):= exclude 2 50 (by decide +kernel)
  have p3180 : (f 36 → f 51 → f 52 → f 56 → False):= fun t36 t51 t52 t56 => upper 52 36 51 56 (by decide) t52 t36 t51 t56
  have p3190 : (f 36 → f 50 → f 52 → f 56 → False):= fun t36 t50 t52 t56 => upper 52 36 50 56 (by decide) t52 t36 t50 t56
  have p3191 : (f 20 → f 50 → f 52 → f 56 → False):= fun t20 t50 t52 t56 => upper 52 20 50 56 (by decide) t52 t20 t50 t56
  have p3199 : (f 36 → f 52 → f 56 → f 60 → False):= fun t36 t52 t56 t60 => upper 52 36 56 60 (by decide) t52 t36 t56 t60
  have p3200 : (f 20 → f 52 → f 56 → f 60 → False):= fun t20 t52 t56 t60 => upper 52 20 56 60 (by decide) t52 t20 t56 t60
  have p3201 : (f 52 → f 56 → f 60 → f 116 → False):= fun t52 t56 t60 t116 => upper 52 56 60 116 (by decide) t52 t56 t60 t116
  have p3202 : (f 20 → f 36 → f 52 → f 56 → False):= fun t20 t36 t52 t56 => upper 52 20 36 56 (by decide) t52 t20 t36 t56
  have p3203 : (f 36 → f 52 → f 56 → f 116 → False):= fun t36 t52 t56 t116 => upper 52 36 56 116 (by decide) t52 t36 t56 t116
  have p3204 : (f 20 → f 52 → f 56 → f 116 → False):= fun t20 t52 t56 t116 => upper 52 20 56 116 (by decide) t52 t20 t56 t116
  have p3205 : (f 20 → f 36 → f 52 → f 60 → False):= fun t20 t36 t52 t60 => upper 52 20 36 60 (by decide) t52 t20 t36 t60
  have p3208 : (f 20 → f 36 → f 52 → f 116 → False):= fun t20 t36 t52 t116 => upper 52 20 36 116 (by decide) t52 t20 t36 t116
  have p3211 : (¬f 20 → ¬f 36 → ¬f 50 → ¬f 51 → f 52 → ¬f 60 → ¬f 116 → ¬f 180 → False):= fun n20 n36 n50 n51 n52 n60 n116 n180 => lowFive 51 19 35 49 50 59 55 (by decide +kernel) n52 n116 n180 n20 n36 n50 n51 n60
  have p3218 : (f 52 → f 60 → f 116 → f 124 → False):= square 52 60 116 124 (by unfold near; decide)
  have p3219 : (f 129 → f 180 → False):= exclude 0 51 (by decide +kernel)
  have p3244 : (f 53 → f 54 → f 55 → False):= fun t53 t54 t55 => upper 53 49 54 55 (by decide) t53 (basePin 48 (by simp) (by decide)) t54 t55
  have p3250 : (f 37 → f 53 → f 54 → False):= fun t37 t53 t54 => upper 53 37 49 54 (by decide) t53 t37 (basePin 48 (by simp) (by decide)) t54
  have p3259 : (f 53 → f 55 → f 61 → False):= fun t53 t55 t61 => upper 53 49 55 61 (by decide) t53 (basePin 48 (by simp) (by decide)) t55 t61
  have p3260 : (f 37 → f 53 → f 55 → False):= fun t37 t53 t55 => upper 53 37 49 55 (by decide) t53 t37 (basePin 48 (by simp) (by decide)) t55
  have p3269 : (f 37 → f 53 → f 61 → False):= fun t37 t53 t61 => upper 53 37 49 61 (by decide) t53 t37 (basePin 48 (by simp) (by decide)) t61
  have p3272 : (f 21 → f 37 → f 53 → False):= fun t21 t37 t53 => upper 53 21 37 49 (by decide) t53 t21 t37 (basePin 48 (by simp) (by decide))
  have p3319 : (f 53 → f 54 → f 56 → f 62 → False):= fun t53 t54 t56 t62 => upper 54 53 56 62 (by decide) t54 t53 t56 t62
  have p3320 : (f 38 → f 53 → f 54 → f 56 → False):= fun t38 t53 t54 t56 => upper 54 38 53 56 (by decide) t54 t38 t53 t56
  have p3321 : (f 22 → f 53 → f 54 → f 56 → False):= fun t22 t53 t54 t56 => upper 54 22 53 56 (by decide) t54 t22 t53 t56
  have p3333 : (f 50 → f 54 → f 56 → f 62 → False):= fun t50 t54 t56 t62 => upper 54 50 56 62 (by decide) t54 t50 t56 t62
  have p3334 : (f 38 → f 50 → f 54 → f 56 → False):= fun t38 t50 t54 t56 => upper 54 38 50 56 (by decide) t54 t38 t50 t56
  have p3335 : (f 22 → f 50 → f 54 → f 56 → False):= fun t22 t50 t54 t56 => upper 54 22 50 56 (by decide) t54 t22 t50 t56
  have p3337 : (f 38 → f 54 → f 56 → f 62 → False):= fun t38 t54 t56 t62 => upper 54 38 56 62 (by decide) t54 t38 t56 t62
  have p3338 : (f 22 → f 54 → f 56 → f 62 → False):= fun t22 t54 t56 t62 => upper 54 22 56 62 (by decide) t54 t22 t56 t62
  have p3339 : (f 54 → f 56 → f 62 → f 118 → False):= fun t54 t56 t62 t118 => upper 54 56 62 118 (by decide) t54 t56 t62 t118
  have p3340 : (f 22 → f 38 → f 54 → f 56 → False):= fun t22 t38 t54 t56 => upper 54 22 38 56 (by decide) t54 t22 t38 t56
  have p3341 : (f 38 → f 54 → f 56 → f 118 → False):= fun t38 t54 t56 t118 => upper 54 38 56 118 (by decide) t54 t38 t56 t118
  have p3342 : (f 22 → f 54 → f 56 → f 118 → False):= fun t22 t54 t56 t118 => upper 54 22 56 118 (by decide) t54 t22 t56 t118
  have p3349 : (f 22 → f 38 → f 54 → f 62 → False):= fun t22 t38 t54 t62 => upper 54 22 38 62 (by decide) t54 t22 t38 t62
  have p3354 : (¬f 22 → ¬f 38 → ¬f 50 → ¬f 53 → f 54 → ¬f 62 → ¬f 118 → ¬f 182 → False):= fun n22 n38 n50 n53 n54 n62 n118 n182 => lowFive 53 21 37 49 52 61 55 (by decide +kernel) n54 n118 n182 n22 n38 n50 n53 n62
  have p3363 : (f 129 → f 182 → False):= exclude 0 53 (by decide +kernel)
  have p3391 : (f 39 → f 53 → f 55 → f 56 → False):= fun t39 t53 t55 t56 => upper 55 39 53 56 (by decide) t55 t39 t53 t56
  have p3392 : (f 23 → f 53 → f 55 → f 56 → False):= fun t23 t53 t55 t56 => upper 55 23 53 56 (by decide) t55 t23 t53 t56
  have p3395 : (f 39 → f 51 → f 55 → f 56 → False):= fun t39 t51 t55 t56 => upper 55 39 51 56 (by decide) t55 t39 t51 t56
  have p3398 : (f 39 → f 55 → f 56 → f 63 → False):= fun t39 t55 t56 t63 => upper 55 39 56 63 (by decide) t55 t39 t56 t63
  have p3399 : (f 23 → f 55 → f 56 → f 63 → False):= fun t23 t55 t56 t63 => upper 55 23 56 63 (by decide) t55 t23 t56 t63
  have p3400 : (f 55 → f 56 → f 63 → f 119 → False):= fun t55 t56 t63 t119 => upper 55 56 63 119 (by decide) t55 t56 t63 t119
  have p3401 : (f 23 → f 39 → f 55 → f 56 → False):= fun t23 t39 t55 t56 => upper 55 23 39 56 (by decide) t55 t23 t39 t56
  have p3402 : (f 39 → f 55 → f 56 → f 119 → False):= fun t39 t55 t56 t119 => upper 55 39 56 119 (by decide) t55 t39 t56 t119
  have p3403 : (f 23 → f 55 → f 56 → f 119 → False):= fun t23 t55 t56 t119 => upper 55 23 56 119 (by decide) t55 t23 t56 t119
  have p3417 : (f 23 → f 39 → f 51 → f 55 → False):= fun t23 t39 t51 t55 => upper 55 23 39 51 (by decide) t55 t23 t39 t51
  have p3431 : (f 55 → f 56 → f 63 → f 64 → False):= square 55 56 63 64 (by unfold near; decide)
  have p3461 : (f 52 → f 54 → f 55 → f 56 → False):= fun t52 t54 t55 t56 => upper 56 52 54 55 (by decide) t56 t52 t54 t55
  have p3462 : (f 54 → f 55 → f 56 → f 64 → False):= fun t54 t55 t56 t64 => upper 56 54 55 64 (by decide) t56 t54 t55 t64
  have p3466 : (f 52 → f 55 → f 56 → f 64 → False):= fun t52 t55 t56 t64 => upper 56 52 55 64 (by decide) t56 t52 t55 t64
  have p3476 : (f 52 → f 54 → f 56 → f 64 → False):= fun t52 t54 t56 t64 => upper 56 52 54 64 (by decide) t56 t52 t54 t64
  have p3496 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n24 n40 n52 n54 n56 n64 n120 n184 => lowFive 55 23 39 51 53 63 54 (by decide +kernel) n56 n120 n184 n24 n40 n52 n54 n64
  have p3497 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 55 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n24 n40 n52 n55 n56 n64 n120 n184 => lowFive 55 23 39 51 54 63 53 (by decide +kernel) n56 n120 n184 n24 n40 n52 n55 n64
  have p3498 : (¬f 24 → ¬f 40 → ¬f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n24 n40 n54 n55 n56 n64 n120 n184 => lowFive 55 23 39 53 54 63 51 (by decide +kernel) n56 n120 n184 n24 n40 n54 n55 n64
  have p3499 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 120 → ¬f 184 → False):= fun n24 n40 n52 n54 n55 n56 n120 n184 => lowFive 55 23 39 51 53 54 63 (by decide +kernel) n56 n120 n184 n24 n40 n52 n54 n55
  have p3500 : (¬f 24 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n24 n52 n54 n55 n56 n64 n120 n184 => lowFive 55 23 51 53 54 63 39 (by decide +kernel) n56 n120 n184 n24 n52 n54 n55 n64
  have p3507 : (f 136 → f 184 → False):= exclude 7 55 (by decide +kernel)
  have p3509 : (f 140 → f 184 → False):= exclude 11 55 (by decide +kernel)
  have p3510 : (f 142 → f 184 → False):= exclude 13 55 (by decide +kernel)
  have p3513 : (f 148 → f 184 → False):= exclude 19 55 (by decide +kernel)
  have p3514 : (f 150 → f 184 → False):= exclude 21 55 (by decide +kernel)
  have p3515 : (f 151 → f 184 → False):= exclude 22 55 (by decide +kernel)
  have p3516 : (f 154 → f 184 → False):= exclude 25 55 (by decide +kernel)
  have p3517 : (f 155 → f 184 → False):= exclude 26 55 (by decide +kernel)
  have p3519 : (f 160 → f 184 → False):= exclude 31 55 (by decide +kernel)
  have p3521 : (f 164 → f 184 → False):= exclude 35 55 (by decide +kernel)
  have p3522 : (f 166 → f 184 → False):= exclude 37 55 (by decide +kernel)
  have p3523 : (f 167 → f 184 → False):= exclude 38 55 (by decide +kernel)
  have p3524 : (f 170 → f 184 → False):= exclude 41 55 (by decide +kernel)
  have p3525 : (f 171 → f 184 → False):= exclude 42 55 (by decide +kernel)
  have p3527 : (f 176 → f 184 → False):= exclude 47 55 (by decide +kernel)
  have p3529 : (f 179 → f 184 → False):= exclude 50 55 (by decide +kernel)
  have p3532 : (f 57 → f 58 → f 59 → False):= fun t57 t58 t59 => upper 57 49 58 59 (by decide) t57 (basePin 48 (by simp) (by decide)) t58 t59
  have p3536 : (f 57 → f 58 → f 61 → False):= fun t57 t58 t61 => upper 57 49 58 61 (by decide) t57 (basePin 48 (by simp) (by decide)) t58 t61
  have p3546 : (f 57 → f 59 → f 61 → False):= fun t57 t59 t61 => upper 57 49 59 61 (by decide) t57 (basePin 48 (by simp) (by decide)) t59 t61
  have p3556 : (f 41 → f 57 → f 61 → False):= fun t41 t57 t61 => upper 57 41 49 61 (by decide) t57 t41 (basePin 48 (by simp) (by decide)) t61
  have p3557 : (f 25 → f 57 → f 61 → False):= fun t25 t57 t61 => upper 57 25 49 61 (by decide) t57 t25 (basePin 48 (by simp) (by decide)) t61
  have p3569 : (¬f 25 → ¬f 41 → f 57 → ¬f 58 → ¬f 59 → ¬f 61 → ¬f 121 → ¬f 185 → False):= fun n25 n41 n57 n58 n59 n61 n121 n185 => lowFive 56 24 40 57 58 60 48 (by decide +kernel) n57 n121 n185 n25 n41 n58 n59 n61
  have p3596 : (f 164 → f 185 → False):= exclude 35 56 (by decide +kernel)
  have p3602 : (f 176 → f 185 → False):= exclude 47 56 (by decide +kernel)
  have p3609 : (f 42 → f 57 → f 58 → f 60 → False):= fun t42 t57 t58 t60 => upper 58 42 57 60 (by decide) t58 t42 t57 t60
  have p3610 : (f 26 → f 57 → f 58 → f 60 → False):= fun t26 t57 t58 t60 => upper 58 26 57 60 (by decide) t58 t26 t57 t60
  have p3613 : (f 42 → f 57 → f 58 → f 62 → False):= fun t42 t57 t58 t62 => upper 58 42 57 62 (by decide) t58 t42 t57 t62
  have p3614 : (f 26 → f 57 → f 58 → f 62 → False):= fun t26 t57 t58 t62 => upper 58 26 57 62 (by decide) t58 t26 t57 t62
  have p3619 : (f 26 → f 42 → f 57 → f 58 → False):= fun t26 t42 t57 t58 => upper 58 26 42 57 (by decide) t58 t26 t42 t57
  have p3623 : (f 42 → f 58 → f 60 → f 62 → False):= fun t42 t58 t60 t62 => upper 58 42 60 62 (by decide) t58 t42 t60 t62
  have p3624 : (f 26 → f 58 → f 60 → f 62 → False):= fun t26 t58 t60 t62 => upper 58 26 60 62 (by decide) t58 t26 t60 t62
  have p3629 : (f 26 → f 42 → f 58 → f 60 → False):= fun t26 t42 t58 t60 => upper 58 26 42 60 (by decide) t58 t26 t42 t60
  have p3632 : (f 42 → f 50 → f 58 → f 62 → False):= fun t42 t50 t58 t62 => upper 58 42 50 62 (by decide) t58 t42 t50 t62
  have p3633 : (f 26 → f 50 → f 58 → f 62 → False):= fun t26 t50 t58 t62 => upper 58 26 50 62 (by decide) t58 t26 t50 t62
  have p3635 : (f 26 → f 42 → f 58 → f 62 → False):= fun t26 t42 t58 t62 => upper 58 26 42 62 (by decide) t58 t26 t42 t62
  have p3636 : (f 42 → f 58 → f 62 → f 122 → False):= fun t42 t58 t62 t122 => upper 58 42 62 122 (by decide) t58 t42 t62 t122
  have p3637 : (f 26 → f 58 → f 62 → f 122 → False):= fun t26 t58 t62 t122 => upper 58 26 62 122 (by decide) t58 t26 t62 t122
  have p3641 : (f 26 → f 42 → f 58 → f 122 → False):= fun t26 t42 t58 t122 => upper 58 26 42 122 (by decide) t58 t26 t42 t122
  have p3644 : (¬f 26 → ¬f 42 → ¬f 50 → ¬f 57 → f 58 → ¬f 60 → ¬f 122 → ¬f 186 → False):= fun n26 n42 n50 n57 n58 n60 n122 n186 => lowFive 57 25 41 49 56 59 61 (by decide +kernel) n58 n122 n186 n26 n42 n50 n57 n60
  have p3650 : (f 58 → f 60 → f 122 → f 124 → False):= square 58 60 122 124 (by unfold near; decide)
  have p3652 : (f 129 → f 186 → False):= exclude 0 57 (by decide +kernel)
  have p3676 : (f 177 → f 186 → False):= exclude 48 57 (by decide +kernel)
  have p3682 : (f 43 → f 57 → f 59 → f 60 → False):= fun t43 t57 t59 t60 => upper 59 43 57 60 (by decide) t59 t43 t57 t60
  have p3692 : (f 27 → f 43 → f 59 → f 60 → False):= fun t27 t43 t59 t60 => upper 59 27 43 60 (by decide) t59 t27 t43 t60
  have p3694 : (f 27 → f 59 → f 60 → f 123 → False):= fun t27 t59 t60 t123 => upper 59 27 60 123 (by decide) t59 t27 t60 t123
  have p3702 : (f 27 → f 43 → f 57 → f 59 → False):= fun t27 t43 t57 t59 => upper 59 27 43 57 (by decide) t59 t27 t43 t57
  have p3711 : (f 27 → f 43 → f 51 → f 59 → False):= fun t27 t43 t51 t59 => upper 59 27 43 51 (by decide) t59 t27 t43 t51
  have p3714 : (f 27 → f 43 → f 59 → f 123 → False):= fun t27 t43 t59 t123 => upper 59 27 43 123 (by decide) t59 t27 t43 t123
  have p3777 : (f 44 → f 58 → f 60 → f 124 → False):= fun t44 t58 t60 t124 => upper 60 44 58 124 (by decide) t60 t44 t58 t124
  have p3786 : (f 44 → f 52 → f 60 → f 124 → False):= fun t44 t52 t60 t124 => upper 60 44 52 124 (by decide) t60 t44 t52 t124
  have p3787 : (f 28 → f 52 → f 60 → f 124 → False):= fun t28 t52 t60 t124 => upper 60 28 52 124 (by decide) t60 t28 t52 t124
  have p3795 : (¬f 28 → ¬f 44 → ¬f 52 → ¬f 58 → ¬f 59 → f 60 → ¬f 64 → ¬f 188 → False):= fun n28 n44 n52 n58 n59 n60 n64 n188 => lowSix 59 27 43 51 57 58 63 (by decide +kernel) n60 n188 n28 n44 n52 n58 n59 n64
  have p3802 : (f 140 → f 188 → False):= exclude 11 59 (by decide +kernel)
  have p3814 : (f 164 → f 188 → False):= exclude 35 59 (by decide +kernel)
  have p3818 : (f 171 → f 188 → False):= exclude 42 59 (by decide +kernel)
  have p3820 : (f 176 → f 188 → False):= exclude 47 59 (by decide +kernel)
  have p3824 : (f 184 → f 188 → False):= exclude 55 59 (by decide +kernel)
  have p3826 : (f 57 → f 61 → f 62 → f 63 → False):= fun t57 t61 t62 t63 => upper 61 57 62 63 (by decide) t61 t57 t62 t63
  have p3827 : (f 53 → f 61 → f 62 → f 63 → False):= fun t53 t61 t62 t63 => upper 61 53 62 63 (by decide) t61 t53 t62 t63
  have p3828 : (f 45 → f 61 → f 62 → f 63 → False):= fun t45 t61 t62 t63 => upper 61 45 62 63 (by decide) t61 t45 t62 t63
  have p3829 : (f 29 → f 61 → f 62 → f 63 → False):= fun t29 t61 t62 t63 => upper 61 29 62 63 (by decide) t61 t29 t62 t63
  have p3834 : (f 57 → f 61 → f 62 → f 125 → False):= fun t57 t61 t62 t125 => upper 61 57 62 125 (by decide) t61 t57 t62 t125
  have p3839 : (f 45 → f 61 → f 62 → f 125 → False):= fun t45 t61 t62 t125 => upper 61 45 62 125 (by decide) t61 t45 t62 t125
  have p3861 : (¬f 29 → ¬f 45 → ¬f 53 → ¬f 57 → f 61 → ¬f 63 → ¬f 125 → ¬f 189 → False):= fun n29 n45 n53 n57 n61 n63 n125 n189 => lowFive 60 28 44 52 56 62 61 (by decide +kernel) n61 n125 n189 n29 n45 n53 n57 n63
  have p3863 : (¬f 29 → ¬f 45 → ¬f 53 → f 61 → ¬f 62 → ¬f 63 → ¬f 125 → ¬f 189 → False):= fun n29 n45 n53 n61 n62 n63 n125 n189 => lowFive 60 28 44 52 61 62 56 (by decide +kernel) n61 n125 n189 n29 n45 n53 n62 n63
  have p3871 : (f 129 → f 189 → False):= exclude 0 60 (by decide +kernel)
  have p3877 : (f 141 → f 189 → False):= exclude 12 60 (by decide +kernel)
  have p3891 : (f 169 → f 189 → False):= exclude 40 60 (by decide +kernel)
  have p3934 : (f 30 → f 54 → f 62 → f 126 → False):= fun t30 t54 t62 t126 => upper 62 30 54 126 (by decide) t62 t30 t54 t126
  have p3936 : (¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n46 n54 n58 n62 n64 n126 n190 => lowFive 61 29 45 53 57 63 60 (by decide +kernel) n62 n126 n190 n30 n46 n54 n58 n64
  have p3938 : (¬f 30 → ¬f 46 → ¬f 54 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n46 n54 n61 n62 n64 n126 n190 => lowFive 61 29 45 53 60 63 57 (by decide +kernel) n62 n126 n190 n30 n46 n54 n61 n64
  have p3939 : (¬f 30 → ¬f 46 → ¬f 58 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n46 n58 n61 n62 n64 n126 n190 => lowFive 61 29 45 57 60 63 53 (by decide +kernel) n62 n126 n190 n30 n46 n58 n61 n64
  have p3940 : (¬f 30 → ¬f 54 → ¬f 58 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n54 n58 n61 n62 n64 n126 n190 => lowFive 61 29 53 57 60 63 45 (by decide +kernel) n62 n126 n190 n30 n54 n58 n61 n64
  have p3941 : (¬f 46 → ¬f 54 → ¬f 58 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n46 n54 n58 n61 n62 n64 n126 n190 => lowFive 61 45 53 57 60 63 29 (by decide +kernel) n62 n126 n190 n46 n54 n58 n61 n64
  have p3949 : (f 140 → f 190 → False):= exclude 11 61 (by decide +kernel)
  have p3959 : (f 160 → f 190 → False):= exclude 31 61 (by decide +kernel)
  have p3961 : (f 164 → f 190 → False):= exclude 35 61 (by decide +kernel)
  have p3965 : (f 171 → f 190 → False):= exclude 42 61 (by decide +kernel)
  have p3967 : (f 176 → f 190 → False):= exclude 47 61 (by decide +kernel)
  have p3971 : (f 184 → f 190 → False):= exclude 55 61 (by decide +kernel)
  have p3995 : (f 55 → f 61 → f 63 → f 127 → False):= fun t55 t61 t63 t127 => upper 63 55 61 127 (by decide) t63 t55 t61 t127
  have p3997 : (f 47 → f 61 → f 63 → f 127 → False):= fun t47 t61 t63 t127 => upper 63 47 61 127 (by decide) t63 t47 t61 t127
  have p3998 : (f 31 → f 61 → f 63 → f 127 → False):= fun t31 t61 t63 t127 => upper 63 31 61 127 (by decide) t63 t31 t61 t127
  have p4007 : (f 31 → f 55 → f 63 → f 127 → False):= fun t31 t55 t63 t127 => upper 63 31 55 127 (by decide) t63 t31 t55 t127
  have p4049 : (f 56 → f 62 → f 63 → f 64 → False):= fun t56 t62 t63 t64 => upper 64 56 62 63 (by decide) t64 t56 t62 t63
  have p4051 : (f 32 → f 62 → f 63 → f 64 → False):= fun t32 t62 t63 t64 => upper 64 32 62 63 (by decide) t64 t32 t62 t63
  have p4058 : (f 32 → f 56 → f 63 → f 64 → False):= fun t32 t56 t63 t64 => upper 64 32 56 63 (by decide) t64 t32 t56 t63
  have p4063 : (f 56 → f 60 → f 62 → f 64 → False):= fun t56 t60 t62 t64 => upper 64 56 60 62 (by decide) t64 t56 t60 t62
  have p4065 : (f 32 → f 60 → f 62 → f 64 → False):= fun t32 t60 t62 t64 => upper 64 32 60 62 (by decide) t64 t32 t60 t62
  have p4067 : (f 48 → f 56 → f 62 → f 64 → False):= fun t48 t56 t62 t64 => upper 64 48 56 62 (by decide) t64 t48 t56 t62
  have p4068 : (f 32 → f 56 → f 62 → f 64 → False):= fun t32 t56 t62 t64 => upper 64 32 56 62 (by decide) t64 t32 t56 t62
  have p4074 : (f 32 → f 56 → f 60 → f 64 → False):= fun t32 t56 t60 t64 => upper 64 32 56 60 (by decide) t64 t32 t56 t60
  have p4079 : (f 32 → f 48 → f 56 → f 64 → False):= fun t32 t48 t56 t64 => upper 64 32 48 56 (by decide) t64 t32 t48 t56
  have p4135 : (f 66 → f 97 → False):= fun t66 t97 => upper 65 1 66 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t66 t97
  have p4145 : (f 67 → f 97 → False):= fun t67 t97 => upper 65 1 67 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t97
  have p4307 : (f 68 → f 76 → f 84 → False):= fun t68 t76 t84 => upper 68 72 76 84 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t84
  have p4308 : (f 68 → f 76 → f 100 → False):= fun t68 t76 t100 => upper 68 72 76 100 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t100
  have p4310 : (f 68 → f 84 → f 100 → False):= fun t68 t84 t100 => upper 68 72 84 100 (by decide) t68 (alt 7 (by simp) (by decide)) t84 t100
  have p4401 : (f 70 → f 78 → f 86 → False):= fun t70 t78 t86 => upper 70 72 78 86 (by decide) t70 (alt 7 (by simp) (by decide)) t78 t86
  have p4402 : (f 70 → f 78 → f 102 → False):= fun t70 t78 t102 => upper 70 72 78 102 (by decide) t70 (alt 7 (by simp) (by decide)) t78 t102
  have p4404 : (f 70 → f 86 → f 102 → False):= fun t70 t86 t102 => upper 70 72 86 102 (by decide) t70 (alt 7 (by simp) (by decide)) t86 t102
  have p4418 : (¬f 6 → ¬f 66 → ¬f 69 → f 70 → ¬f 78 → ¬f 86 → ¬f 102 → False):= fun n6 n66 n69 n70 n78 n86 n102 => sideFive 5 1 4 13 21 37 7 (by decide +kernel) n70 n6 n66 n69 n78 n86 n102
  have p4439 : (f 71 → f 79 → f 87 → False):= fun t71 t79 t87 => upper 71 72 79 87 (by decide) t71 (alt 7 (by simp) (by decide)) t79 t87
  have p4440 : (f 71 → f 79 → f 103 → False):= fun t71 t79 t103 => upper 71 72 79 103 (by decide) t71 (alt 7 (by simp) (by decide)) t79 t103
  have p4442 : (f 71 → f 87 → f 103 → False):= fun t71 t87 t103 => upper 71 72 87 103 (by decide) t71 (alt 7 (by simp) (by decide)) t87 t103
  have p4465 : (¬f 7 → ¬f 67 → ¬f 69 → f 71 → ¬f 79 → ¬f 87 → ¬f 103 → False):= fun n7 n67 n69 n71 n79 n87 n103 => sideFive 6 2 4 14 22 38 7 (by decide +kernel) n71 n7 n67 n69 n79 n87 n103
  have p4482 : (f 70 → f 71 → False):= fun t70 t71 => upper 72 8 70 71 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t71
  have p4486 : (f 68 → f 71 → False):= fun t68 t71 => upper 72 8 68 71 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t71
  have p4489 : (f 71 → f 80 → False):= fun t71 t80 => upper 72 8 71 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t80
  have p4491 : (f 71 → f 88 → False):= fun t71 t88 => upper 72 8 71 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t88
  have p4492 : (f 71 → f 104 → False):= fun t71 t104 => upper 72 8 71 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t104
  have p4496 : (f 68 → f 70 → False):= fun t68 t70 => upper 72 8 68 70 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t70
  have p4499 : (f 70 → f 80 → False):= fun t70 t80 => upper 72 8 70 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t80
  have p4501 : (f 70 → f 88 → False):= fun t70 t88 => upper 72 8 70 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t88
  have p4502 : (f 70 → f 104 → False):= fun t70 t104 => upper 72 8 70 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t104
  have p4505 : (f 68 → f 80 → False):= fun t68 t80 => upper 72 8 68 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t80
  have p4507 : (f 68 → f 88 → False):= fun t68 t88 => upper 72 8 68 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t88
  have p4508 : (f 68 → f 104 → False):= fun t68 t104 => upper 72 8 68 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t104
  have p4510 : (f 80 → f 88 → False):= fun t80 t88 => upper 72 8 80 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t80 t88
  have p4511 : (f 80 → f 104 → False):= fun t80 t104 => upper 72 8 80 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t80 t104
  have p4512 : (f 88 → f 104 → False):= fun t88 t104 => upper 72 8 88 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t88 t104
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
  have p4598 : (f 10 → f 74 → f 76 → f 90 → False):= fun t10 t74 t76 t90 => upper 74 10 76 90 (by decide) t74 t10 t76 t90
  have p4599 : (f 10 → f 74 → f 76 → f 106 → False):= fun t10 t74 t76 t106 => upper 74 10 76 106 (by decide) t74 t10 t76 t106
  have p4603 : (f 74 → f 78 → f 90 → f 106 → False):= fun t74 t78 t90 t106 => upper 74 78 90 106 (by decide) t74 t78 t90 t106
  have p4609 : (f 10 → f 74 → f 90 → f 106 → False):= fun t10 t74 t90 t106 => upper 74 10 90 106 (by decide) t74 t10 t90 t106
  have p4611 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 78 → ¬f 90 → ¬f 106 → False):= fun n10 n66 n73 n74 n78 n90 n106 => sideFive 9 1 8 13 25 41 11 (by decide +kernel) n74 n10 n66 n73 n78 n90 n106
  have p4612 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 76 → ¬f 90 → ¬f 106 → False):= fun n10 n66 n73 n74 n76 n90 n106 => sideFive 9 1 8 11 25 41 13 (by decide +kernel) n74 n10 n66 n73 n76 n90 n106
  have p4614 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 76 → ¬f 78 → ¬f 106 → False):= fun n10 n66 n73 n74 n76 n78 n106 => sideFive 9 1 8 11 13 41 25 (by decide +kernel) n74 n10 n66 n73 n76 n78 n106
  have p4615 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 76 → ¬f 78 → ¬f 90 → False):= fun n10 n66 n73 n74 n76 n78 n90 => sideFive 9 1 8 11 13 25 41 (by decide +kernel) n74 n10 n66 n73 n76 n78 n90
  have p4619 : (f 74 → f 76 → f 106 → f 108 → False):= square 74 76 106 108 (by unfold near; decide)
  have p4622 : (f 74 → f 90 → f 106 → f 122 → False):= square 74 90 106 122 (by unfold near; decide)
  have p4629 : (f 75 → f 76 → f 79 → f 91 → False):= fun t75 t76 t79 t91 => upper 75 76 79 91 (by decide) t75 t76 t79 t91
  have p4630 : (f 75 → f 76 → f 79 → f 107 → False):= fun t75 t76 t79 t107 => upper 75 76 79 107 (by decide) t75 t76 t79 t107
  have p4635 : (f 75 → f 76 → f 91 → f 107 → False):= fun t75 t76 t91 t107 => upper 75 76 91 107 (by decide) t75 t76 t91 t107
  have p4636 : (f 11 → f 75 → f 76 → f 91 → False):= fun t11 t75 t76 t91 => upper 75 11 76 91 (by decide) t75 t11 t76 t91
  have p4637 : (f 11 → f 75 → f 76 → f 107 → False):= fun t11 t75 t76 t107 => upper 75 11 76 107 (by decide) t75 t11 t76 t107
  have p4657 : (f 11 → f 75 → f 91 → f 107 → False):= fun t11 t75 t91 t107 => upper 75 11 91 107 (by decide) t75 t11 t91 t107
  have p4658 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 79 → ¬f 91 → ¬f 107 → False):= fun n11 n67 n73 n75 n79 n91 n107 => sideFive 10 2 8 14 26 42 11 (by decide +kernel) n75 n11 n67 n73 n79 n91 n107
  have p4660 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 76 → ¬f 91 → ¬f 107 → False):= fun n11 n67 n73 n75 n76 n91 n107 => sideFive 10 2 8 11 26 42 14 (by decide +kernel) n75 n11 n67 n73 n76 n91 n107
  have p4662 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 76 → ¬f 79 → ¬f 107 → False):= fun n11 n67 n73 n75 n76 n79 n107 => sideFive 10 2 8 11 14 42 26 (by decide +kernel) n75 n11 n67 n73 n76 n79 n107
  have p4663 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 76 → ¬f 79 → ¬f 91 → False):= fun n11 n67 n73 n75 n76 n79 n91 => sideFive 10 2 8 11 14 26 42 (by decide +kernel) n75 n11 n67 n73 n76 n79 n91
  have p4666 : (f 75 → f 76 → f 91 → f 92 → False):= square 75 76 91 92 (by unfold near; decide)
  have p4675 : (f 12 → f 74 → f 75 → f 76 → False):= fun t12 t74 t75 t76 => upper 76 12 74 75 (by decide) t76 t12 t74 t75
  have p4682 : (f 12 → f 68 → f 75 → f 76 → False):= fun t12 t68 t75 t76 => upper 76 12 68 75 (by decide) t76 t12 t68 t75
  have p4684 : (f 12 → f 75 → f 76 → f 92 → False):= fun t12 t75 t76 t92 => upper 76 12 75 92 (by decide) t76 t12 t75 t92
  have p4694 : (f 12 → f 74 → f 76 → f 92 → False):= fun t12 t74 t76 t92 => upper 76 12 74 92 (by decide) t76 t12 t74 t92
  have p4706 : (¬f 12 → ¬f 68 → ¬f 74 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n12 n68 n74 n76 n80 n92 n108 => sideFive 11 3 9 15 27 43 10 (by decide +kernel) n76 n12 n68 n74 n80 n92 n108
  have p4707 : (¬f 12 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n12 n68 n75 n76 n80 n92 n108 => sideFive 11 3 10 15 27 43 9 (by decide +kernel) n76 n12 n68 n75 n80 n92 n108
  have p4710 : (¬f 12 → ¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 108 → False):= fun n12 n68 n74 n75 n76 n80 n108 => sideFive 11 3 9 10 15 43 27 (by decide +kernel) n76 n12 n68 n74 n75 n80 n108
  have p4711 : (¬f 12 → ¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → False):= fun n12 n68 n74 n75 n76 n80 n92 => sideFive 11 3 9 10 15 27 43 (by decide +kernel) n76 n12 n68 n74 n75 n80 n92
  have p4712 : (¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n68 n74 n75 n76 n80 n92 n108 => sideSix 11 3 9 10 15 27 43 (by decide +kernel) n76 n68 n74 n75 n80 n92 n108
  have p4715 : (f 76 → f 92 → f 108 → f 124 → False):= square 76 92 108 124 (by unfold near; decide)
  have p4720 : (f 78 → f 79 → False):= fun t78 t79 => upper 77 13 78 79 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t79
  have p4730 : (f 78 → f 109 → False):= fun t78 t109 => upper 77 13 78 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t109
  have p4739 : (f 79 → f 93 → False):= fun t79 t93 => upper 77 13 79 93 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t79 t93
  have p4740 : (f 79 → f 109 → False):= fun t79 t109 => upper 77 13 79 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t79 t109
  have p4750 : (f 93 → f 109 → False):= fun t93 t109 => upper 77 13 93 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t93 t109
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
  have p4769 : (f 70 → f 74 → f 78 → False):= fun t70 t74 t78 => upper 78 70 74 77 (by decide) t78 t70 t74 (alt 12 (by simp) (by decide))
  have p4770 : (f 74 → f 78 → f 94 → False):= fun t74 t78 t94 => upper 78 74 77 94 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t94
  have p4771 : (f 74 → f 78 → f 110 → False):= fun t74 t78 t110 => upper 78 74 77 110 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t110
  have p4776 : (f 78 → f 94 → f 110 → False):= fun t78 t94 t110 => upper 78 77 94 110 (by decide) t78 (alt 12 (by simp) (by decide)) t94 t110
  have p4799 : (¬f 14 → ¬f 70 → ¬f 74 → f 78 → ¬f 80 → ¬f 94 → ¬f 110 → False):= fun n14 n70 n74 n78 n80 n94 n110 => sideFive 13 5 9 15 29 45 12 (by decide +kernel) n78 n14 n70 n74 n80 n94 n110
  have p4824 : (f 71 → f 75 → f 79 → False):= fun t71 t75 t79 => upper 79 71 75 77 (by decide) t79 t71 t75 (alt 12 (by simp) (by decide))
  have p4825 : (f 75 → f 79 → f 95 → False):= fun t75 t79 t95 => upper 79 75 77 95 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t95
  have p4826 : (f 75 → f 79 → f 111 → False):= fun t75 t79 t111 => upper 79 75 77 111 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t111
  have p4831 : (f 79 → f 95 → f 111 → False):= fun t79 t95 t111 => upper 79 77 95 111 (by decide) t79 (alt 12 (by simp) (by decide)) t95 t111
  have p4845 : (¬f 15 → ¬f 71 → ¬f 75 → f 79 → ¬f 80 → ¬f 95 → ¬f 111 → False):= fun n15 n71 n75 n79 n80 n95 n111 => sideFive 14 6 10 15 30 46 12 (by decide +kernel) n79 n15 n71 n75 n80 n95 n111
  have p4859 : (f 76 → f 79 → f 80 → False):= fun t76 t79 t80 => upper 80 72 76 79 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t79
  have p4863 : (f 79 → f 80 → f 96 → False):= fun t79 t80 t96 => upper 80 72 79 96 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t96
  have p4864 : (f 79 → f 80 → f 112 → False):= fun t79 t80 t112 => upper 80 72 79 112 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t112
  have p4869 : (f 76 → f 78 → f 80 → False):= fun t76 t78 t80 => upper 80 72 76 78 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t78
  have p4873 : (f 78 → f 80 → f 96 → False):= fun t78 t80 t96 => upper 80 72 78 96 (by decide) t80 (alt 7 (by simp) (by decide)) t78 t96
  have p4874 : (f 78 → f 80 → f 112 → False):= fun t78 t80 t112 => upper 80 72 78 112 (by decide) t80 (alt 7 (by simp) (by decide)) t78 t112
  have p4879 : (f 76 → f 80 → f 96 → False):= fun t76 t80 t96 => upper 80 72 76 96 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t96
  have p4880 : (f 76 → f 80 → f 112 → False):= fun t76 t80 t112 => upper 80 72 76 112 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t112
  have p4885 : (f 80 → f 96 → f 112 → False):= fun t80 t96 t112 => upper 80 72 96 112 (by decide) t80 (alt 7 (by simp) (by decide)) t96 t112
  have p4964 : (f 82 → f 84 → f 86 → f 90 → False):= fun t82 t84 t86 t90 => upper 82 84 86 90 (by decide) t82 t84 t86 t90
  have p4967 : (f 18 → f 82 → f 84 → f 86 → False):= fun t18 t82 t84 t86 => upper 82 18 84 86 (by decide) t82 t18 t84 t86
  have p4970 : (f 18 → f 82 → f 84 → f 90 → False):= fun t18 t82 t84 t90 => upper 82 18 84 90 (by decide) t82 t18 t84 t90
  have p4976 : (f 18 → f 82 → f 86 → f 90 → False):= fun t18 t82 t86 t90 => upper 82 18 86 90 (by decide) t82 t18 t86 t90
  have p4985 : (¬f 18 → ¬f 66 → ¬f 81 → f 82 → ¬f 86 → ¬f 90 → ¬f 114 → False):= fun n18 n66 n81 n82 n86 n90 n114 => sideFive 17 1 16 21 25 49 19 (by decide +kernel) n82 n18 n66 n81 n86 n90 n114
  have p4986 : (¬f 18 → ¬f 66 → ¬f 81 → f 82 → ¬f 84 → ¬f 90 → ¬f 114 → False):= fun n18 n66 n81 n82 n84 n90 n114 => sideFive 17 1 16 19 25 49 21 (by decide +kernel) n82 n18 n66 n81 n84 n90 n114
  have p4994 : (f 82 → f 86 → f 90 → f 94 → False):= square 82 86 90 94 (by unfold near; decide)
  have p5002 : (f 83 → f 84 → f 87 → f 91 → False):= fun t83 t84 t87 t91 => upper 83 84 87 91 (by decide) t83 t84 t87 t91
  have p5005 : (f 19 → f 83 → f 84 → f 87 → False):= fun t19 t83 t84 t87 => upper 83 19 84 87 (by decide) t83 t19 t84 t87
  have p5008 : (f 19 → f 83 → f 84 → f 91 → False):= fun t19 t83 t84 t91 => upper 83 19 84 91 (by decide) t83 t19 t84 t91
  have p5024 : (f 19 → f 83 → f 87 → f 91 → False):= fun t19 t83 t87 t91 => upper 83 19 87 91 (by decide) t83 t19 t87 t91
  have p5032 : (¬f 19 → ¬f 67 → ¬f 81 → f 83 → ¬f 87 → ¬f 91 → ¬f 115 → False):= fun n19 n67 n81 n83 n87 n91 n115 => sideFive 18 2 16 22 26 50 19 (by decide +kernel) n83 n19 n67 n81 n87 n91 n115
  have p5034 : (¬f 19 → ¬f 67 → ¬f 81 → f 83 → ¬f 84 → ¬f 91 → ¬f 115 → False):= fun n19 n67 n81 n83 n84 n91 n115 => sideFive 18 2 16 19 26 50 22 (by decide +kernel) n83 n19 n67 n81 n84 n91 n115
  have p5035 : (¬f 19 → ¬f 67 → ¬f 81 → f 83 → ¬f 84 → ¬f 87 → ¬f 115 → False):= fun n19 n67 n81 n83 n84 n87 n115 => sideFive 18 2 16 19 22 50 26 (by decide +kernel) n83 n19 n67 n81 n84 n87 n115
  have p5048 : (f 82 → f 83 → f 84 → f 116 → False):= fun t82 t83 t84 t116 => upper 84 82 83 116 (by decide) t84 t82 t83 t116
  have p5049 : (f 20 → f 82 → f 83 → f 84 → False):= fun t20 t82 t83 t84 => upper 84 20 82 83 (by decide) t84 t20 t82 t83
  have p5079 : (f 20 → f 68 → f 84 → f 116 → False):= fun t20 t68 t84 t116 => upper 84 20 68 116 (by decide) t84 t20 t68 t116
  have p5080 : (¬f 20 → ¬f 68 → ¬f 82 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False):= fun n20 n68 n82 n84 n88 n92 n116 => sideFive 19 3 17 23 27 51 18 (by decide +kernel) n84 n20 n68 n82 n88 n92 n116
  have p5081 : (¬f 20 → ¬f 68 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False):= fun n20 n68 n83 n84 n88 n92 n116 => sideFive 19 3 18 23 27 51 17 (by decide +kernel) n84 n20 n68 n83 n88 n92 n116
  have p5082 : (¬f 20 → ¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 92 → ¬f 116 → False):= fun n20 n68 n82 n83 n84 n92 n116 => sideFive 19 3 17 18 27 51 23 (by decide +kernel) n84 n20 n68 n82 n83 n92 n116
  have p5084 : (¬f 20 → ¬f 82 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False):= fun n20 n82 n83 n84 n88 n92 n116 => sideFive 19 17 18 23 27 51 3 (by decide +kernel) n84 n20 n82 n83 n88 n92 n116
  have p5085 : (¬f 20 → ¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → False):= fun n20 n68 n82 n83 n84 n88 n92 => sideFive 19 3 17 18 23 27 51 (by decide +kernel) n84 n20 n68 n82 n83 n88 n92
  have p5091 : (f 85 → f 86 → f 87 → f 93 → False):= fun t85 t86 t87 t93 => upper 85 86 87 93 (by decide) t85 t86 t87 t93
  have p5125 : (¬f 21 → ¬f 69 → ¬f 81 → f 85 → ¬f 87 → ¬f 93 → ¬f 117 → False):= fun n21 n69 n81 n85 n87 n93 n117 => sideFive 20 4 16 22 28 52 21 (by decide +kernel) n85 n21 n69 n81 n87 n93 n117
  have p5143 : (f 82 → f 85 → f 86 → f 94 → False):= fun t82 t85 t86 t94 => upper 86 82 85 94 (by decide) t86 t82 t85 t94
  have p5162 : (f 22 → f 86 → f 88 → f 118 → False):= fun t22 t86 t88 t118 => upper 86 22 88 118 (by decide) t86 t22 t88 t118
  have p5173 : (¬f 22 → ¬f 70 → ¬f 82 → f 86 → ¬f 88 → ¬f 94 → ¬f 118 → False):= fun n22 n70 n82 n86 n88 n94 n118 => sideFive 21 5 17 23 29 53 20 (by decide +kernel) n86 n22 n70 n82 n88 n94 n118
  have p5175 : (¬f 22 → ¬f 70 → ¬f 85 → f 86 → ¬f 88 → ¬f 94 → ¬f 118 → False):= fun n22 n70 n85 n86 n88 n94 n118 => sideFive 21 5 20 23 29 53 17 (by decide +kernel) n86 n22 n70 n85 n88 n94 n118
  have p5176 : (¬f 22 → ¬f 70 → ¬f 82 → ¬f 85 → f 86 → ¬f 88 → ¬f 118 → False):= fun n22 n70 n82 n85 n86 n88 n118 => sideFive 21 5 17 20 23 53 29 (by decide +kernel) n86 n22 n70 n82 n85 n88 n118
  have p5178 : (¬f 22 → ¬f 70 → ¬f 82 → ¬f 85 → f 86 → ¬f 88 → ¬f 94 → False):= fun n22 n70 n82 n85 n86 n88 n94 => sideFive 21 5 17 20 23 29 53 (by decide +kernel) n86 n22 n70 n82 n85 n88 n94
  have p5200 : (f 83 → f 85 → f 87 → f 119 → False):= fun t83 t85 t87 t119 => upper 87 83 85 119 (by decide) t87 t83 t85 t119
  have p5219 : (¬f 23 → ¬f 71 → ¬f 83 → f 87 → ¬f 88 → ¬f 95 → ¬f 119 → False):= fun n23 n71 n83 n87 n88 n95 n119 => sideFive 22 6 18 23 30 54 20 (by decide +kernel) n87 n23 n71 n83 n88 n95 n119
  have p5220 : (¬f 23 → ¬f 71 → ¬f 85 → f 87 → ¬f 88 → ¬f 95 → ¬f 119 → False):= fun n23 n71 n85 n87 n88 n95 n119 => sideFive 22 6 20 23 30 54 18 (by decide +kernel) n87 n23 n71 n85 n88 n95 n119
  have p5223 : (¬f 23 → ¬f 71 → ¬f 83 → ¬f 85 → f 87 → ¬f 88 → ¬f 95 → False):= fun n23 n71 n83 n85 n87 n88 n95 => sideFive 22 6 18 20 23 30 54 (by decide +kernel) n87 n23 n71 n83 n85 n88 n95
  have p5230 : (f 86 → f 87 → f 88 → False):= fun t86 t87 t88 => upper 88 72 86 87 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t87
  have p5234 : (f 84 → f 87 → f 88 → False):= fun t84 t87 t88 => upper 88 72 84 87 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t87
  have p5237 : (f 87 → f 88 → f 96 → False):= fun t87 t88 t96 => upper 88 72 87 96 (by decide) t88 (alt 7 (by simp) (by decide)) t87 t96
  have p5244 : (f 84 → f 86 → f 88 → False):= fun t84 t86 t88 => upper 88 72 84 86 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t86
  have p5247 : (f 86 → f 88 → f 96 → False):= fun t86 t88 t96 => upper 88 72 86 96 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t96
  have p5253 : (f 84 → f 88 → f 96 → False):= fun t84 t88 t96 => upper 88 72 84 96 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t96
  have p5271 : (f 89 → f 90 → f 91 → f 93 → False):= fun t89 t90 t91 t93 => upper 89 90 91 93 (by decide) t89 t90 t91 t93
  have p5306 : (¬f 25 → ¬f 73 → ¬f 81 → f 89 → ¬f 91 → ¬f 93 → ¬f 121 → False):= fun n25 n73 n81 n89 n91 n93 n121 => sideFive 24 8 16 26 28 56 25 (by decide +kernel) n89 n25 n73 n81 n91 n93 n121
  have p5307 : (¬f 25 → ¬f 73 → ¬f 81 → f 89 → ¬f 90 → ¬f 93 → ¬f 121 → False):= fun n25 n73 n81 n89 n90 n93 n121 => sideFive 24 8 16 25 28 56 26 (by decide +kernel) n89 n25 n73 n81 n90 n93 n121
  have p5308 : (¬f 25 → ¬f 73 → ¬f 81 → f 89 → ¬f 90 → ¬f 91 → ¬f 121 → False):= fun n25 n73 n81 n89 n90 n91 n121 => sideFive 24 8 16 25 26 56 28 (by decide +kernel) n89 n25 n73 n81 n90 n91 n121
  have p5326 : (f 89 → f 90 → f 94 → f 122 → False):= fun t89 t90 t94 t122 => upper 90 89 94 122 (by decide) t90 t89 t94 t122
  have p5344 : (f 74 → f 82 → f 90 → f 94 → False):= fun t74 t82 t90 t94 => upper 90 74 82 94 (by decide) t90 t74 t82 t94
  have p5345 : (f 82 → f 90 → f 94 → f 122 → False):= fun t82 t90 t94 t122 => upper 90 82 94 122 (by decide) t90 t82 t94 t122
  have p5347 : (f 74 → f 90 → f 94 → f 122 → False):= fun t74 t90 t94 t122 => upper 90 74 94 122 (by decide) t90 t74 t94 t122
  have p5350 : (f 74 → f 82 → f 90 → f 122 → False):= fun t74 t82 t90 t122 => upper 90 74 82 122 (by decide) t90 t74 t82 t122
  have p5354 : (¬f 26 → ¬f 74 → ¬f 82 → f 90 → ¬f 92 → ¬f 94 → ¬f 122 → False):= fun n26 n74 n82 n90 n92 n94 n122 => sideFive 25 9 17 27 29 57 24 (by decide +kernel) n90 n26 n74 n82 n92 n94 n122
  have p5357 : (¬f 26 → ¬f 74 → ¬f 89 → f 90 → ¬f 92 → ¬f 94 → ¬f 122 → False):= fun n26 n74 n89 n90 n92 n94 n122 => sideFive 25 9 24 27 29 57 17 (by decide +kernel) n90 n26 n74 n89 n92 n94 n122
  have p5358 : (¬f 26 → ¬f 82 → ¬f 89 → f 90 → ¬f 92 → ¬f 94 → ¬f 122 → False):= fun n26 n82 n89 n90 n92 n94 n122 => sideFive 25 17 24 27 29 57 9 (by decide +kernel) n90 n26 n82 n89 n92 n94 n122
  have p5359 : (¬f 26 → ¬f 74 → ¬f 82 → ¬f 89 → f 90 → ¬f 92 → ¬f 94 → False):= fun n26 n74 n82 n89 n90 n92 n94 => sideFive 25 9 17 24 27 29 57 (by decide +kernel) n90 n26 n74 n82 n89 n92 n94
  have p5362 : (f 90 → f 92 → f 122 → f 124 → False):= square 90 92 122 124 (by unfold near; decide)
  have p5377 : (f 27 → f 75 → f 91 → f 92 → False):= fun t27 t75 t91 t92 => upper 91 27 75 92 (by decide) t91 t27 t75 t92
  have p5393 : (f 27 → f 75 → f 91 → f 95 → False):= fun t27 t75 t91 t95 => upper 91 27 75 95 (by decide) t91 t27 t75 t95
  have p5395 : (f 75 → f 83 → f 91 → f 123 → False):= fun t75 t83 t91 t123 => upper 91 75 83 123 (by decide) t91 t75 t83 t123
  have p5396 : (f 27 → f 75 → f 83 → f 91 → False):= fun t27 t75 t83 t91 => upper 91 27 75 83 (by decide) t91 t27 t75 t83
  have p5397 : (f 27 → f 83 → f 91 → f 123 → False):= fun t27 t83 t91 t123 => upper 91 27 83 123 (by decide) t91 t27 t83 t123
  have p5400 : (¬f 27 → ¬f 75 → ¬f 83 → f 91 → ¬f 92 → ¬f 95 → ¬f 123 → False):= fun n27 n75 n83 n91 n92 n95 n123 => sideFive 26 10 18 27 30 58 24 (by decide +kernel) n91 n27 n75 n83 n92 n95 n123
  have p5402 : (¬f 27 → ¬f 75 → ¬f 89 → f 91 → ¬f 92 → ¬f 95 → ¬f 123 → False):= fun n27 n75 n89 n91 n92 n95 n123 => sideFive 26 10 24 27 30 58 18 (by decide +kernel) n91 n27 n75 n89 n92 n95 n123
  have p5403 : (¬f 27 → ¬f 83 → ¬f 89 → f 91 → ¬f 92 → ¬f 95 → ¬f 123 → False):= fun n27 n83 n89 n91 n92 n95 n123 => sideFive 26 18 24 27 30 58 10 (by decide +kernel) n91 n27 n83 n89 n92 n95 n123
  have p5412 : (f 90 → f 91 → f 92 → f 124 → False):= fun t90 t91 t92 t124 => upper 92 90 91 124 (by decide) t92 t90 t91 t124
  have p5416 : (f 91 → f 92 → f 96 → f 124 → False):= fun t91 t92 t96 t124 => upper 92 91 96 124 (by decide) t92 t91 t96 t124
  have p5418 : (f 76 → f 84 → f 91 → f 92 → False):= fun t76 t84 t91 t92 => upper 92 76 84 91 (by decide) t92 t76 t84 t91
  have p5419 : (f 84 → f 91 → f 92 → f 124 → False):= fun t84 t91 t92 t124 => upper 92 84 91 124 (by decide) t92 t84 t91 t124
  have p5421 : (f 76 → f 91 → f 92 → f 124 → False):= fun t76 t91 t92 t124 => upper 92 76 91 124 (by decide) t92 t76 t91 t124
  have p5423 : (f 28 → f 91 → f 92 → f 124 → False):= fun t28 t91 t92 t124 => upper 92 28 91 124 (by decide) t92 t28 t91 t124
  have p5426 : (f 90 → f 92 → f 96 → f 124 → False):= fun t90 t92 t96 t124 => upper 92 90 96 124 (by decide) t92 t90 t96 t124
  have p5429 : (f 84 → f 90 → f 92 → f 124 → False):= fun t84 t90 t92 t124 => upper 92 84 90 124 (by decide) t92 t84 t90 t124
  have p5431 : (f 76 → f 90 → f 92 → f 124 → False):= fun t76 t90 t92 t124 => upper 92 76 90 124 (by decide) t92 t76 t90 t124
  have p5434 : (f 76 → f 84 → f 92 → f 96 → False):= fun t76 t84 t92 t96 => upper 92 76 84 96 (by decide) t92 t76 t84 t96
  have p5435 : (f 84 → f 92 → f 96 → f 124 → False):= fun t84 t92 t96 t124 => upper 92 84 96 124 (by decide) t92 t84 t96 t124
  have p5437 : (f 76 → f 92 → f 96 → f 124 → False):= fun t76 t92 t96 t124 => upper 92 76 96 124 (by decide) t92 t76 t96 t124
  have p5439 : (f 28 → f 92 → f 96 → f 124 → False):= fun t28 t92 t96 t124 => upper 92 28 96 124 (by decide) t92 t28 t96 t124
  have p5440 : (f 76 → f 84 → f 92 → f 124 → False):= fun t76 t84 t92 t124 => upper 92 76 84 124 (by decide) t92 t76 t84 t124
  have p5442 : (f 28 → f 84 → f 92 → f 124 → False):= fun t28 t84 t92 t124 => upper 92 28 84 124 (by decide) t92 t28 t84 t124
  have p5443 : (f 28 → f 76 → f 92 → f 124 → False):= fun t28 t76 t92 t124 => upper 92 28 76 124 (by decide) t92 t28 t76 t124
  have p5458 : (f 89 → f 93 → f 94 → False):= fun t89 t93 t94 => upper 93 77 89 94 (by decide) t93 (alt 12 (by simp) (by decide)) t89 t94
  have p5461 : (f 85 → f 93 → f 94 → False):= fun t85 t93 t94 => upper 93 77 85 94 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t94
  have p5464 : (f 93 → f 94 → f 125 → False):= fun t93 t94 t125 => upper 93 77 94 125 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t125
  have p5471 : (f 85 → f 93 → f 95 → False):= fun t85 t93 t95 => upper 93 77 85 95 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t95
  have p5480 : (f 89 → f 93 → f 125 → False):= fun t89 t93 t125 => upper 93 77 89 125 (by decide) t93 (alt 12 (by simp) (by decide)) t89 t125
  have p5483 : (f 85 → f 93 → f 125 → False):= fun t85 t93 t125 => upper 93 77 85 125 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t125
  have p5491 : (¬f 29 → ¬f 85 → ¬f 89 → f 93 → ¬f 94 → ¬f 95 → ¬f 125 → False):= fun n29 n85 n89 n93 n94 n95 n125 => sideFive 28 20 24 29 30 60 12 (by decide +kernel) n93 n29 n85 n89 n94 n95 n125
  have p5497 : (f 90 → f 93 → f 94 → f 96 → False):= fun t90 t93 t94 t96 => upper 94 90 93 96 (by decide) t94 t90 t93 t96
  have p5498 : (f 86 → f 93 → f 94 → f 96 → False):= fun t86 t93 t94 t96 => upper 94 86 93 96 (by decide) t94 t86 t93 t96
  have p5500 : (f 93 → f 94 → f 96 → f 126 → False):= fun t93 t94 t96 t126 => upper 94 93 96 126 (by decide) t94 t93 t96 t126
  have p5501 : (f 30 → f 93 → f 94 → f 96 → False):= fun t30 t93 t94 t96 => upper 94 30 93 96 (by decide) t94 t30 t93 t96
  have p5504 : (f 90 → f 93 → f 94 → f 126 → False):= fun t90 t93 t94 t126 => upper 94 90 93 126 (by decide) t94 t90 t93 t126
  have p5507 : (f 86 → f 93 → f 94 → f 126 → False):= fun t86 t93 t94 t126 => upper 94 86 93 126 (by decide) t94 t86 t93 t126
  have p5511 : (f 30 → f 93 → f 94 → f 126 → False):= fun t30 t93 t94 t126 => upper 94 30 93 126 (by decide) t94 t30 t93 t126
  have p5512 : (f 86 → f 90 → f 94 → f 96 → False):= fun t86 t90 t94 t96 => upper 94 86 90 96 (by decide) t94 t86 t90 t96
  have p5513 : (f 78 → f 90 → f 94 → f 96 → False):= fun t78 t90 t94 t96 => upper 94 78 90 96 (by decide) t94 t78 t90 t96
  have p5514 : (f 90 → f 94 → f 96 → f 126 → False):= fun t90 t94 t96 t126 => upper 94 90 96 126 (by decide) t94 t90 t96 t126
  have p5516 : (f 78 → f 86 → f 94 → f 96 → False):= fun t78 t86 t94 t96 => upper 94 78 86 96 (by decide) t94 t78 t86 t96
  have p5517 : (f 86 → f 94 → f 96 → f 126 → False):= fun t86 t94 t96 t126 => upper 94 86 96 126 (by decide) t94 t86 t96 t126
  have p5519 : (f 78 → f 94 → f 96 → f 126 → False):= fun t78 t94 t96 t126 => upper 94 78 96 126 (by decide) t94 t78 t96 t126
  have p5523 : (f 86 → f 90 → f 94 → f 126 → False):= fun t86 t90 t94 t126 => upper 94 86 90 126 (by decide) t94 t86 t90 t126
  have p5527 : (f 30 → f 90 → f 94 → f 126 → False):= fun t30 t90 t94 t126 => upper 94 30 90 126 (by decide) t94 t30 t90 t126
  have p5528 : (f 78 → f 86 → f 94 → f 126 → False):= fun t78 t86 t94 t126 => upper 94 78 86 126 (by decide) t94 t78 t86 t126
  have p5530 : (f 30 → f 86 → f 94 → f 126 → False):= fun t30 t86 t94 t126 => upper 94 30 86 126 (by decide) t94 t30 t86 t126
  have p5540 : (f 91 → f 93 → f 95 → f 96 → False):= fun t91 t93 t95 t96 => upper 95 91 93 96 (by decide) t95 t91 t93 t96
  have p5543 : (f 93 → f 95 → f 96 → f 127 → False):= fun t93 t95 t96 t127 => upper 95 93 96 127 (by decide) t95 t93 t96 t127
  have p5546 : (f 79 → f 91 → f 95 → f 96 → False):= fun t79 t91 t95 t96 => upper 95 79 91 96 (by decide) t95 t79 t91 t96
  have p5547 : (f 91 → f 95 → f 96 → f 127 → False):= fun t91 t95 t96 t127 => upper 95 91 96 127 (by decide) t95 t91 t96 t127
  have p5550 : (f 87 → f 95 → f 96 → f 127 → False):= fun t87 t95 t96 t127 => upper 95 87 96 127 (by decide) t95 t87 t96 t127
  have p5552 : (f 79 → f 95 → f 96 → f 127 → False):= fun t79 t95 t96 t127 => upper 95 79 96 127 (by decide) t95 t79 t96 t127
  have p5554 : (f 31 → f 95 → f 96 → f 127 → False):= fun t31 t95 t96 t127 => upper 95 31 96 127 (by decide) t95 t31 t96 t127
  have p5557 : (f 91 → f 93 → f 95 → f 127 → False):= fun t91 t93 t95 t127 => upper 95 91 93 127 (by decide) t95 t91 t93 t127
  have p5560 : (f 87 → f 93 → f 95 → f 127 → False):= fun t87 t93 t95 t127 => upper 95 87 93 127 (by decide) t95 t87 t93 t127
  have p5564 : (f 31 → f 93 → f 95 → f 127 → False):= fun t31 t93 t95 t127 => upper 95 31 93 127 (by decide) t95 t31 t93 t127
  have p5565 : (f 79 → f 87 → f 91 → f 95 → False):= fun t79 t87 t91 t95 => upper 95 79 87 91 (by decide) t95 t79 t87 t91
  have p5566 : (f 87 → f 91 → f 95 → f 127 → False):= fun t87 t91 t95 t127 => upper 95 87 91 127 (by decide) t95 t87 t91 t127
  have p5569 : (f 31 → f 79 → f 91 → f 95 → False):= fun t31 t79 t91 t95 => upper 95 31 79 91 (by decide) t95 t31 t79 t91
  have p5570 : (f 31 → f 91 → f 95 → f 127 → False):= fun t31 t91 t95 t127 => upper 95 31 91 127 (by decide) t95 t31 t91 t127
  have p5571 : (f 79 → f 87 → f 95 → f 127 → False):= fun t79 t87 t95 t127 => upper 95 79 87 127 (by decide) t95 t79 t87 t127
  have p5573 : (f 31 → f 87 → f 95 → f 127 → False):= fun t31 t87 t95 t127 => upper 95 31 87 127 (by decide) t95 t31 t87 t127
  have p5587 : (f 32 → f 94 → f 95 → f 96 → False):= fun t32 t94 t95 t96 => upper 96 32 94 95 (by decide) t96 t32 t94 t95
  have p5596 : (f 32 → f 80 → f 95 → f 96 → False):= fun t32 t80 t95 t96 => upper 96 32 80 95 (by decide) t96 t32 t80 t95
  have p5601 : (f 32 → f 92 → f 94 → f 96 → False):= fun t32 t92 t94 t96 => upper 96 32 92 94 (by decide) t96 t32 t92 t94
  have p5606 : (f 32 → f 80 → f 94 → f 96 → False):= fun t32 t80 t94 t96 => upper 96 32 80 94 (by decide) t96 t32 t80 t94
  have p5610 : (f 32 → f 88 → f 92 → f 96 → False):= fun t32 t88 t92 t96 => upper 96 32 88 92 (by decide) t96 t32 t88 t92
  have p5624 : (¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False):= fun n80 n88 n92 n94 n95 n96 n128 => sideSix 31 15 23 27 29 30 63 (by decide +kernel) n96 n80 n88 n92 n94 n95 n128
  have p5637 : (f 97 → f 98 → False):= fun t97 t98 => upper 97 65 98 113 (by decide) t97 (alt 0 (by simp) (by decide)) t98 (alt 48 (by simp) (by decide))
  have p5647 : (f 97 → f 99 → False):= fun t97 t99 => upper 97 65 99 113 (by decide) t97 (alt 0 (by simp) (by decide)) t99 (alt 48 (by simp) (by decide))
  have p5653 : (f 97 → f 101 → False):= fun t97 t101 => upper 97 65 101 113 (by decide) t97 (alt 0 (by simp) (by decide)) t101 (alt 48 (by simp) (by decide))
  have p5656 : (f 97 → f 105 → False):= fun t97 t105 => upper 97 65 105 113 (by decide) t97 (alt 0 (by simp) (by decide)) t105 (alt 48 (by simp) (by decide))
  have p5659 : (f 33 → f 97 → False):= fun t33 t97 => upper 97 33 65 113 (by decide) t97 t33 (alt 0 (by simp) (by decide)) (alt 48 (by simp) (by decide))
  have p5800 : (f 36 → f 100 → f 104 → f 108 → False):= fun t36 t100 t104 t108 => upper 100 36 104 108 (by decide) t100 t36 t104 t108
  have p5802 : (f 36 → f 100 → f 104 → f 116 → False):= fun t36 t100 t104 t116 => upper 100 36 104 116 (by decide) t100 t36 t104 t116
  have p5805 : (f 36 → f 100 → f 108 → f 116 → False):= fun t36 t100 t108 t116 => upper 100 36 108 116 (by decide) t100 t36 t108 t116
  have p5810 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 108 → ¬f 116 → False):= fun n36 n68 n98 n99 n100 n108 n116 => sideFive 35 3 33 34 43 51 39 (by decide +kernel) n100 n36 n68 n98 n99 n108 n116
  have p5811 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 116 → False):= fun n36 n68 n98 n99 n100 n104 n116 => sideFive 35 3 33 34 39 51 43 (by decide +kernel) n100 n36 n68 n98 n99 n104 n116
  have p5812 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → False):= fun n36 n68 n98 n99 n100 n104 n108 => sideFive 35 3 33 34 39 43 51 (by decide +kernel) n100 n36 n68 n98 n99 n104 n108
  have p5813 : (¬f 36 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False):= fun n36 n98 n99 n100 n104 n108 n116 => sideFive 35 33 34 39 43 51 3 (by decide +kernel) n100 n36 n98 n99 n104 n108 n116
  have p5814 : (¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False):= fun n68 n98 n99 n100 n104 n108 n116 => sideSix 35 3 33 34 39 43 51 (by decide +kernel) n100 n68 n98 n99 n104 n108 n116
  have p5817 : (f 100 → f 108 → f 116 → f 124 → False):= square 100 108 116 124 (by unfold near; decide)
  have p5887 : (f 38 → f 102 → f 104 → f 110 → False):= fun t38 t102 t104 t110 => upper 102 38 104 110 (by decide) t102 t38 t104 t110
  have p5902 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 110 → ¬f 118 → False):= fun n38 n70 n98 n101 n102 n110 n118 => sideFive 37 5 33 36 45 53 39 (by decide +kernel) n102 n38 n70 n98 n101 n110 n118
  have p5904 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 118 → False):= fun n38 n70 n98 n101 n102 n104 n118 => sideFive 37 5 33 36 39 53 45 (by decide +kernel) n102 n38 n70 n98 n101 n104 n118
  have p5905 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → False):= fun n38 n70 n98 n101 n102 n104 n110 => sideFive 37 5 33 36 39 45 53 (by decide +kernel) n102 n38 n70 n98 n101 n104 n110
  have p5906 : (¬f 38 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False):= fun n38 n98 n101 n102 n104 n110 n118 => sideFive 37 33 36 39 45 53 5 (by decide +kernel) n102 n38 n98 n101 n104 n110 n118
  have p5907 : (¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False):= fun n70 n98 n101 n102 n104 n110 n118 => sideSix 37 5 33 36 39 45 53 (by decide +kernel) n102 n70 n98 n101 n104 n110 n118
  have p5910 : (f 102 → f 110 → f 118 → f 126 → False):= square 102 110 118 126 (by unfold near; decide)
  have p5946 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 111 → ¬f 119 → False):= fun n39 n71 n99 n101 n103 n111 n119 => sideFive 38 6 34 36 46 54 39 (by decide +kernel) n103 n39 n71 n99 n101 n111 n119
  have p5949 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 119 → False):= fun n39 n71 n99 n101 n103 n104 n119 => sideFive 38 6 34 36 39 54 46 (by decide +kernel) n103 n39 n71 n99 n101 n104 n119
  have p5950 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → False):= fun n39 n71 n99 n101 n103 n104 n111 => sideFive 38 6 34 36 39 46 54 (by decide +kernel) n103 n39 n71 n99 n101 n104 n111
  have p5951 : (¬f 39 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False):= fun n39 n99 n101 n103 n104 n111 n119 => sideFive 38 34 36 39 46 54 6 (by decide +kernel) n103 n39 n99 n101 n104 n111 n119
  have p5952 : (¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False):= fun n71 n99 n101 n103 n104 n111 n119 => sideSix 38 6 34 36 39 46 54 (by decide +kernel) n103 n71 n99 n101 n104 n111 n119
  have p5955 : (f 103 → f 111 → f 119 → f 127 → False):= square 103 111 119 127 (by unfold near; decide)
  have p5959 : (f 102 → f 103 → f 104 → False):= fun t102 t103 t104 => upper 104 72 102 103 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t103
  have p5963 : (f 100 → f 103 → f 104 → False):= fun t100 t103 t104 => upper 104 72 100 103 (by decide) t104 (alt 7 (by simp) (by decide)) t100 t103
  have p5966 : (f 103 → f 104 → f 112 → False):= fun t103 t104 t112 => upper 104 72 103 112 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t112
  have p5973 : (f 100 → f 102 → f 104 → False):= fun t100 t102 t104 => upper 104 72 100 102 (by decide) t104 (alt 7 (by simp) (by decide)) t100 t102
  have p5976 : (f 102 → f 104 → f 112 → False):= fun t102 t104 t112 => upper 104 72 102 112 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t112
  have p5982 : (f 100 → f 104 → f 112 → False):= fun t100 t104 t112 => upper 104 72 100 112 (by decide) t104 (alt 7 (by simp) (by decide)) t100 t112
  have p5996 : (¬f 40 → ¬f 100 → ¬f 102 → ¬f 103 → f 104 → ¬f 112 → ¬f 120 → False):= fun n40 n100 n102 n103 n104 n112 n120 => sideFive 39 35 37 38 47 55 7 (by decide +kernel) n104 n40 n100 n102 n103 n112 n120
  have p6064 : (f 74 → f 106 → f 108 → f 110 → False):= fun t74 t106 t108 t110 => upper 106 74 108 110 (by decide) t106 t74 t108 t110
  have p6065 : (f 42 → f 106 → f 108 → f 110 → False):= fun t42 t106 t108 t110 => upper 106 42 108 110 (by decide) t106 t42 t108 t110
  have p6069 : (f 74 → f 106 → f 108 → f 122 → False):= fun t74 t106 t108 t122 => upper 106 74 108 122 (by decide) t106 t74 t108 t122
  have p6075 : (f 74 → f 106 → f 110 → f 122 → False):= fun t74 t106 t110 t122 => upper 106 74 110 122 (by decide) t106 t74 t110 t122
  have p6076 : (f 42 → f 106 → f 110 → f 122 → False):= fun t42 t106 t110 t122 => upper 106 42 110 122 (by decide) t106 t42 t110 t122
  have p6077 : (f 42 → f 74 → f 106 → f 110 → False):= fun t42 t74 t106 t110 => upper 106 42 74 110 (by decide) t106 t42 t74 t110
  have p6081 : (f 42 → f 74 → f 106 → f 122 → False):= fun t42 t74 t106 t122 => upper 106 42 74 122 (by decide) t106 t42 t74 t122
  have p6083 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 110 → ¬f 122 → False):= fun n42 n74 n98 n105 n106 n110 n122 => sideFive 41 9 33 40 45 57 43 (by decide +kernel) n106 n42 n74 n98 n105 n110 n122
  have p6084 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 122 → False):= fun n42 n74 n98 n105 n106 n108 n122 => sideFive 41 9 33 40 43 57 45 (by decide +kernel) n106 n42 n74 n98 n105 n108 n122
  have p6086 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → False):= fun n42 n74 n98 n105 n106 n108 n110 => sideFive 41 9 33 40 43 45 57 (by decide +kernel) n106 n42 n74 n98 n105 n108 n110
  have p6087 : (¬f 42 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → ¬f 122 → False):= fun n42 n98 n105 n106 n108 n110 n122 => sideFive 41 33 40 43 45 57 9 (by decide +kernel) n106 n42 n98 n105 n108 n110 n122
  have p6090 : (f 106 → f 108 → f 122 → f 124 → False):= square 106 108 122 124 (by unfold near; decide)
  have p6106 : (f 43 → f 75 → f 107 → f 108 → False):= fun t43 t75 t107 t108 => upper 107 43 75 108 (by decide) t107 t43 t75 t108
  have p6122 : (f 43 → f 75 → f 107 → f 111 → False):= fun t43 t75 t107 t111 => upper 107 43 75 111 (by decide) t107 t43 t75 t111
  have p6126 : (f 43 → f 75 → f 107 → f 123 → False):= fun t43 t75 t107 t123 => upper 107 43 75 123 (by decide) t107 t43 t75 t123
  have p6127 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 111 → ¬f 123 → False):= fun n43 n75 n99 n105 n107 n111 n123 => sideFive 42 10 34 40 46 58 43 (by decide +kernel) n107 n43 n75 n99 n105 n111 n123
  have p6129 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 123 → False):= fun n43 n75 n99 n105 n107 n108 n123 => sideFive 42 10 34 40 43 58 46 (by decide +kernel) n107 n43 n75 n99 n105 n108 n123
  have p6131 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → False):= fun n43 n75 n99 n105 n107 n108 n111 => sideFive 42 10 34 40 43 46 58 (by decide +kernel) n107 n43 n75 n99 n105 n108 n111
  have p6132 : (¬f 43 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → ¬f 123 → False):= fun n43 n99 n105 n107 n108 n111 n123 => sideFive 42 34 40 43 46 58 10 (by decide +kernel) n107 n43 n99 n105 n108 n111 n123
  have p6133 : (¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → ¬f 123 → False):= fun n75 n99 n105 n107 n108 n111 n123 => sideSix 42 10 34 40 43 46 58 (by decide +kernel) n107 n75 n99 n105 n108 n111 n123
  have p6135 : (f 107 → f 108 → f 123 → f 124 → False):= square 107 108 123 124 (by unfold near; decide)
  have p6136 : (f 107 → f 111 → f 123 → f 127 → False):= square 107 111 123 127 (by unfold near; decide)
  have p6137 : (f 106 → f 107 → f 108 → f 112 → False):= fun t106 t107 t108 t112 => upper 108 106 107 112 (by decide) t108 t106 t107 t112
  have p6138 : (f 100 → f 106 → f 107 → f 108 → False):= fun t100 t106 t107 t108 => upper 108 100 106 107 (by decide) t108 t100 t106 t107
  have p6139 : (f 106 → f 107 → f 108 → f 124 → False):= fun t106 t107 t108 t124 => upper 108 106 107 124 (by decide) t108 t106 t107 t124
  have p6143 : (f 107 → f 108 → f 112 → f 124 → False):= fun t107 t108 t112 t124 => upper 108 107 112 124 (by decide) t108 t107 t112 t124
  have p6146 : (f 100 → f 107 → f 108 → f 124 → False):= fun t100 t107 t108 t124 => upper 108 100 107 124 (by decide) t108 t100 t107 t124
  have p6149 : (f 76 → f 107 → f 108 → f 124 → False):= fun t76 t107 t108 t124 => upper 108 76 107 124 (by decide) t108 t76 t107 t124
  have p6152 : (f 100 → f 106 → f 108 → f 112 → False):= fun t100 t106 t108 t112 => upper 108 100 106 112 (by decide) t108 t100 t106 t112
  have p6153 : (f 106 → f 108 → f 112 → f 124 → False):= fun t106 t108 t112 t124 => upper 108 106 112 124 (by decide) t108 t106 t112 t124
  have p6154 : (f 76 → f 106 → f 108 → f 112 → False):= fun t76 t106 t108 t112 => upper 108 76 106 112 (by decide) t108 t76 t106 t112
  have p6156 : (f 100 → f 106 → f 108 → f 124 → False):= fun t100 t106 t108 t124 => upper 108 100 106 124 (by decide) t108 t100 t106 t124
  have p6159 : (f 76 → f 106 → f 108 → f 124 → False):= fun t76 t106 t108 t124 => upper 108 76 106 124 (by decide) t108 t76 t106 t124
  have p6160 : (f 44 → f 106 → f 108 → f 124 → False):= fun t44 t106 t108 t124 => upper 108 44 106 124 (by decide) t108 t44 t106 t124
  have p6162 : (f 100 → f 108 → f 112 → f 124 → False):= fun t100 t108 t112 t124 => upper 108 100 112 124 (by decide) t108 t100 t112 t124
  have p6163 : (f 76 → f 100 → f 108 → f 112 → False):= fun t76 t100 t108 t112 => upper 108 76 100 112 (by decide) t108 t76 t100 t112
  have p6165 : (f 76 → f 108 → f 112 → f 124 → False):= fun t76 t108 t112 t124 => upper 108 76 112 124 (by decide) t108 t76 t112 t124
  have p6166 : (f 44 → f 108 → f 112 → f 124 → False):= fun t44 t108 t112 t124 => upper 108 44 112 124 (by decide) t108 t44 t112 t124
  have p6168 : (f 76 → f 100 → f 108 → f 124 → False):= fun t76 t100 t108 t124 => upper 108 76 100 124 (by decide) t108 t76 t100 t124
  have p6169 : (f 44 → f 100 → f 108 → f 124 → False):= fun t44 t100 t108 t124 => upper 108 44 100 124 (by decide) t108 t44 t100 t124
  have p6176 : (¬f 44 → ¬f 76 → ¬f 100 → ¬f 106 → ¬f 107 → f 108 → ¬f 112 → False):= fun n44 n76 n100 n106 n107 n108 n112 => sideFive 43 11 35 41 42 47 59 (by decide +kernel) n108 n44 n76 n100 n106 n107 n112
  have p6183 : (f 109 → f 110 → f 111 → False):= fun t109 t110 t111 => upper 109 77 110 111 (by decide) t109 (alt 12 (by simp) (by decide)) t110 t111
  have p6192 : (f 109 → f 110 → f 125 → False):= fun t109 t110 t125 => upper 109 77 110 125 (by decide) t109 (alt 12 (by simp) (by decide)) t110 t125
  have p6202 : (f 109 → f 111 → f 125 → False):= fun t109 t111 t125 => upper 109 77 111 125 (by decide) t109 (alt 12 (by simp) (by decide)) t111 t125
  have p6220 : (¬f 45 → ¬f 101 → ¬f 105 → f 109 → ¬f 110 → ¬f 111 → ¬f 125 → False):= fun n45 n101 n105 n109 n110 n111 n125 => sideFive 44 36 40 45 46 60 12 (by decide +kernel) n109 n45 n101 n105 n110 n111 n125
  have p6225 : (f 106 → f 109 → f 110 → f 112 → False):= fun t106 t109 t110 t112 => upper 110 106 109 112 (by decide) t110 t106 t109 t112
  have p6226 : (f 102 → f 109 → f 110 → f 112 → False):= fun t102 t109 t110 t112 => upper 110 102 109 112 (by decide) t110 t102 t109 t112
  have p6227 : (f 109 → f 110 → f 112 → f 126 → False):= fun t109 t110 t112 t126 => upper 110 109 112 126 (by decide) t110 t109 t112 t126
  have p6230 : (f 102 → f 106 → f 109 → f 110 → False):= fun t102 t106 t109 t110 => upper 110 102 106 109 (by decide) t110 t102 t106 t109
  have p6231 : (f 106 → f 109 → f 110 → f 126 → False):= fun t106 t109 t110 t126 => upper 110 106 109 126 (by decide) t110 t106 t109 t126
  have p6234 : (f 102 → f 109 → f 110 → f 126 → False):= fun t102 t109 t110 t126 => upper 110 102 109 126 (by decide) t110 t102 t109 t126
  have p6240 : (f 102 → f 106 → f 110 → f 112 → False):= fun t102 t106 t110 t112 => upper 110 102 106 112 (by decide) t110 t102 t106 t112
  have p6241 : (f 106 → f 110 → f 112 → f 126 → False):= fun t106 t110 t112 t126 => upper 110 106 112 126 (by decide) t110 t106 t112 t126
  have p6242 : (f 78 → f 106 → f 110 → f 112 → False):= fun t78 t106 t110 t112 => upper 110 78 106 112 (by decide) t110 t78 t106 t112
  have p6243 : (f 46 → f 106 → f 110 → f 112 → False):= fun t46 t106 t110 t112 => upper 110 46 106 112 (by decide) t110 t46 t106 t112
  have p6244 : (f 102 → f 110 → f 112 → f 126 → False):= fun t102 t110 t112 t126 => upper 110 102 112 126 (by decide) t110 t102 t112 t126
  have p6245 : (f 78 → f 102 → f 110 → f 112 → False):= fun t78 t102 t110 t112 => upper 110 78 102 112 (by decide) t110 t78 t102 t112
  have p6247 : (f 78 → f 110 → f 112 → f 126 → False):= fun t78 t110 t112 t126 => upper 110 78 112 126 (by decide) t110 t78 t112 t126
  have p6248 : (f 46 → f 110 → f 112 → f 126 → False):= fun t46 t110 t112 t126 => upper 110 46 112 126 (by decide) t110 t46 t112 t126
  have p6250 : (f 102 → f 106 → f 110 → f 126 → False):= fun t102 t106 t110 t126 => upper 110 102 106 126 (by decide) t110 t102 t106 t126
  have p6251 : (f 78 → f 102 → f 106 → f 110 → False):= fun t78 t102 t106 t110 => upper 110 78 102 106 (by decide) t110 t78 t102 t106
  have p6252 : (f 46 → f 102 → f 106 → f 110 → False):= fun t46 t102 t106 t110 => upper 110 46 102 106 (by decide) t110 t46 t102 t106
  have p6253 : (f 78 → f 106 → f 110 → f 126 → False):= fun t78 t106 t110 t126 => upper 110 78 106 126 (by decide) t110 t78 t106 t126
  have p6254 : (f 46 → f 106 → f 110 → f 126 → False):= fun t46 t106 t110 t126 => upper 110 46 106 126 (by decide) t110 t46 t106 t126
  have p6256 : (f 78 → f 102 → f 110 → f 126 → False):= fun t78 t102 t110 t126 => upper 110 78 102 126 (by decide) t110 t78 t102 t126
  have p6257 : (f 46 → f 102 → f 110 → f 126 → False):= fun t46 t102 t110 t126 => upper 110 46 102 126 (by decide) t110 t46 t102 t126
  have p6260 : (¬f 46 → ¬f 78 → ¬f 102 → ¬f 106 → f 110 → ¬f 112 → ¬f 126 → False):= fun n46 n78 n102 n106 n110 n112 n126 => sideFive 45 13 37 41 47 61 44 (by decide +kernel) n110 n46 n78 n102 n106 n112 n126
  have p6262 : (¬f 46 → ¬f 78 → ¬f 102 → ¬f 109 → f 110 → ¬f 112 → ¬f 126 → False):= fun n46 n78 n102 n109 n110 n112 n126 => sideFive 45 13 37 44 47 61 41 (by decide +kernel) n110 n46 n78 n102 n109 n112 n126
  have p6263 : (¬f 46 → ¬f 78 → ¬f 106 → ¬f 109 → f 110 → ¬f 112 → ¬f 126 → False):= fun n46 n78 n106 n109 n110 n112 n126 => sideFive 45 13 41 44 47 61 37 (by decide +kernel) n110 n46 n78 n106 n109 n112 n126
  have p6265 : (¬f 46 → ¬f 102 → ¬f 106 → ¬f 109 → f 110 → ¬f 112 → ¬f 126 → False):= fun n46 n102 n106 n109 n110 n112 n126 => sideFive 45 37 41 44 47 61 13 (by decide +kernel) n110 n46 n102 n106 n109 n112 n126
  have p6270 : (f 109 → f 111 → f 112 → f 127 → False):= fun t109 t111 t112 t127 => upper 111 109 112 127 (by decide) t111 t109 t112 t127
  have p6274 : (f 107 → f 111 → f 112 → f 127 → False):= fun t107 t111 t112 t127 => upper 111 107 112 127 (by decide) t111 t107 t112 t127
  have p6275 : (f 79 → f 107 → f 111 → f 112 → False):= fun t79 t107 t111 t112 => upper 111 79 107 112 (by decide) t111 t79 t107 t112
  have p6277 : (f 103 → f 111 → f 112 → f 127 → False):= fun t103 t111 t112 t127 => upper 111 103 112 127 (by decide) t111 t103 t112 t127
  have p6278 : (f 79 → f 103 → f 111 → f 112 → False):= fun t79 t103 t111 t112 => upper 111 79 103 112 (by decide) t111 t79 t103 t112
  have p6280 : (f 79 → f 111 → f 112 → f 127 → False):= fun t79 t111 t112 t127 => upper 111 79 112 127 (by decide) t111 t79 t112 t127
  have p6281 : (f 47 → f 111 → f 112 → f 127 → False):= fun t47 t111 t112 t127 => upper 111 47 112 127 (by decide) t111 t47 t112 t127
  have p6284 : (f 107 → f 109 → f 111 → f 127 → False):= fun t107 t109 t111 t127 => upper 111 107 109 127 (by decide) t111 t107 t109 t127
  have p6287 : (f 103 → f 109 → f 111 → f 127 → False):= fun t103 t109 t111 t127 => upper 111 103 109 127 (by decide) t111 t103 t109 t127
  have p6293 : (f 103 → f 107 → f 111 → f 127 → False):= fun t103 t107 t111 t127 => upper 111 103 107 127 (by decide) t111 t103 t107 t127
  have p6296 : (f 79 → f 107 → f 111 → f 127 → False):= fun t79 t107 t111 t127 => upper 111 79 107 127 (by decide) t111 t79 t107 t127
  have p6297 : (f 47 → f 107 → f 111 → f 127 → False):= fun t47 t107 t111 t127 => upper 111 47 107 127 (by decide) t111 t47 t107 t127
  have p6299 : (f 79 → f 103 → f 111 → f 127 → False):= fun t79 t103 t111 t127 => upper 111 79 103 127 (by decide) t111 t79 t103 t127
  have p6300 : (f 47 → f 103 → f 111 → f 127 → False):= fun t47 t103 t111 t127 => upper 111 47 103 127 (by decide) t111 t47 t103 t127
  have p6307 : (¬f 47 → ¬f 79 → ¬f 103 → ¬f 107 → ¬f 109 → f 111 → ¬f 112 → False):= fun n47 n79 n103 n107 n109 n111 n112 => sideFive 46 14 38 42 44 47 62 (by decide +kernel) n111 n47 n79 n103 n107 n109 n112
  have p6311 : (f 108 → f 110 → f 111 → f 112 → False):= fun t108 t110 t111 t112 => upper 112 108 110 111 (by decide) t112 t108 t110 t111
  have p6312 : (f 104 → f 110 → f 111 → f 112 → False):= fun t104 t110 t111 t112 => upper 112 104 110 111 (by decide) t112 t104 t110 t111
  have p6313 : (f 110 → f 111 → f 112 → f 128 → False):= fun t110 t111 t112 t128 => upper 112 110 111 128 (by decide) t112 t110 t111 t128
  have p6315 : (f 48 → f 110 → f 111 → f 112 → False):= fun t48 t110 t111 t112 => upper 112 48 110 111 (by decide) t112 t48 t110 t111
  have p6319 : (f 48 → f 108 → f 111 → f 112 → False):= fun t48 t108 t111 t112 => upper 112 48 108 111 (by decide) t112 t48 t108 t111
  have p6326 : (f 104 → f 108 → f 110 → f 112 → False):= fun t104 t108 t110 t112 => upper 112 104 108 110 (by decide) t112 t104 t108 t110
  have p6329 : (f 48 → f 108 → f 110 → f 112 → False):= fun t48 t108 t110 t112 => upper 112 48 108 110 (by decide) t112 t48 t108 t110
  have p6330 : (f 104 → f 110 → f 112 → f 128 → False):= fun t104 t110 t112 t128 => upper 112 104 110 128 (by decide) t112 t104 t110 t128
  have p6332 : (f 48 → f 104 → f 110 → f 112 → False):= fun t48 t104 t110 t112 => upper 112 48 104 110 (by decide) t112 t48 t104 t110
  have p6334 : (f 48 → f 110 → f 112 → f 128 → False):= fun t48 t110 t112 t128 => upper 112 48 110 128 (by decide) t112 t48 t110 t128
  have p6335 : (f 48 → f 80 → f 110 → f 112 → False):= fun t48 t80 t110 t112 => upper 112 48 80 110 (by decide) t112 t48 t80 t110
  have p6338 : (f 48 → f 104 → f 108 → f 112 → False):= fun t48 t104 t108 t112 => upper 112 48 104 108 (by decide) t112 t48 t104 t108
  have p6346 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → f 112 → ¬f 128 → False):= fun n48 n80 n104 n108 n110 n112 n128 => sideFive 47 15 39 43 45 63 46 (by decide +kernel) n112 n48 n80 n104 n108 n110 n128
  have p6347 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 111 → f 112 → ¬f 128 → False):= fun n48 n80 n104 n108 n111 n112 n128 => sideFive 47 15 39 43 46 63 45 (by decide +kernel) n112 n48 n80 n104 n108 n111 n128
  have p6348 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False):= fun n48 n80 n104 n110 n111 n112 n128 => sideFive 47 15 39 45 46 63 43 (by decide +kernel) n112 n48 n80 n104 n110 n111 n128
  have p6349 : (¬f 48 → ¬f 80 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False):= fun n48 n80 n108 n110 n111 n112 n128 => sideFive 47 15 43 45 46 63 39 (by decide +kernel) n112 n48 n80 n108 n110 n111 n128
  have p6351 : (¬f 48 → ¬f 104 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False):= fun n48 n104 n108 n110 n111 n112 n128 => sideFive 47 39 43 45 46 63 15 (by decide +kernel) n112 n48 n104 n108 n110 n111 n128
  have p6352 : (¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False):= fun n80 n104 n108 n110 n111 n112 n128 => sideSix 47 15 39 43 45 46 63 (by decide +kernel) n112 n80 n104 n108 n110 n111 n128
  have p6366 : (f 97 → f 114 → False):= fun t97 t114 => upper 113 49 97 114 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t114
  have p6376 : (f 97 → f 115 → False):= fun t97 t115 => upper 113 49 97 115 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t115
  have p6382 : (f 97 → f 117 → False):= fun t97 t117 => upper 113 49 97 117 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t117
  have p6385 : (f 97 → f 121 → False):= fun t97 t121 => upper 113 49 97 121 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t121
  have p6522 : (f 84 → f 100 → f 116 → f 124 → False):= fun t84 t100 t116 t124 => upper 116 84 100 124 (by decide) t116 t84 t100 t124
  have p6523 : (f 52 → f 100 → f 116 → f 124 → False):= fun t52 t100 t116 t124 => upper 116 52 100 124 (by decide) t116 t52 t100 t124
  have p6524 : (f 52 → f 84 → f 116 → f 124 → False):= fun t52 t84 t116 t124 => upper 116 52 84 124 (by decide) t116 t52 t84 t124
  have p6529 : (¬f 52 → ¬f 84 → ¬f 100 → ¬f 114 → ¬f 115 → f 116 → ¬f 120 → False):= fun n52 n84 n100 n114 n115 n116 n120 => sideFive 51 19 35 49 50 55 59 (by decide +kernel) n116 n52 n84 n100 n114 n115 n120
  have p6610 : (f 86 → f 102 → f 118 → f 126 → False):= fun t86 t102 t118 t126 => upper 118 86 102 126 (by decide) t118 t86 t102 t126
  have p6611 : (f 54 → f 102 → f 118 → f 126 → False):= fun t54 t102 t118 t126 => upper 118 54 102 126 (by decide) t118 t54 t102 t126
  have p6612 : (f 54 → f 86 → f 118 → f 126 → False):= fun t54 t86 t118 t126 => upper 118 54 86 126 (by decide) t118 t54 t86 t126
  have p6615 : (¬f 54 → ¬f 86 → ¬f 102 → ¬f 114 → ¬f 117 → f 118 → ¬f 126 → False):= fun n54 n86 n102 n114 n117 n118 n126 => sideFive 53 21 37 49 52 61 55 (by decide +kernel) n118 n54 n86 n102 n114 n117 n126
  have p6617 : (¬f 54 → ¬f 86 → ¬f 102 → ¬f 114 → ¬f 117 → f 118 → ¬f 120 → False):= fun n54 n86 n102 n114 n117 n118 n120 => sideFive 53 21 37 49 52 55 61 (by decide +kernel) n118 n54 n86 n102 n114 n117 n120
  have p6618 : (¬f 54 → ¬f 86 → ¬f 114 → ¬f 117 → f 118 → ¬f 120 → ¬f 126 → False):= fun n54 n86 n114 n117 n118 n120 n126 => sideFive 53 21 49 52 55 61 37 (by decide +kernel) n118 n54 n86 n114 n117 n120 n126
  have p6619 : (¬f 54 → ¬f 102 → ¬f 114 → ¬f 117 → f 118 → ¬f 120 → ¬f 126 → False):= fun n54 n102 n114 n117 n118 n120 n126 => sideFive 53 37 49 52 55 61 21 (by decide +kernel) n118 n54 n102 n114 n117 n120 n126
  have p6653 : (f 87 → f 103 → f 119 → f 127 → False):= fun t87 t103 t119 t127 => upper 119 87 103 127 (by decide) t119 t87 t103 t127
  have p6654 : (f 55 → f 103 → f 119 → f 127 → False):= fun t55 t103 t119 t127 => upper 119 55 103 127 (by decide) t119 t55 t103 t127
  have p6655 : (f 55 → f 87 → f 119 → f 127 → False):= fun t55 t87 t119 t127 => upper 119 55 87 127 (by decide) t119 t55 t87 t127
  have p6656 : (f 55 → f 87 → f 103 → f 119 → False):= fun t55 t87 t103 t119 => upper 119 55 87 103 (by decide) t119 t55 t87 t103
  have p6660 : (¬f 55 → ¬f 87 → ¬f 103 → ¬f 115 → ¬f 117 → f 119 → ¬f 120 → False):= fun n55 n87 n103 n115 n117 n119 n120 => sideFive 54 22 38 50 52 55 62 (by decide +kernel) n119 n55 n87 n103 n115 n117 n120
  have p6768 : (f 106 → f 122 → f 124 → f 126 → False):= fun t106 t122 t124 t126 => upper 122 106 124 126 (by decide) t122 t106 t124 t126
  have p6769 : (f 90 → f 122 → f 124 → f 126 → False):= fun t90 t122 t124 t126 => upper 122 90 124 126 (by decide) t122 t90 t124 t126
  have p6770 : (f 58 → f 122 → f 124 → f 126 → False):= fun t58 t122 t124 t126 => upper 122 58 124 126 (by decide) t122 t58 t124 t126
  have p6774 : (f 90 → f 106 → f 122 → f 124 → False):= fun t90 t106 t122 t124 => upper 122 90 106 124 (by decide) t122 t90 t106 t124
  have p6775 : (f 58 → f 106 → f 122 → f 124 → False):= fun t58 t106 t122 t124 => upper 122 58 106 124 (by decide) t122 t58 t106 t124
  have p6776 : (f 58 → f 90 → f 122 → f 124 → False):= fun t58 t90 t122 t124 => upper 122 58 90 124 (by decide) t122 t58 t90 t124
  have p6788 : (¬f 58 → ¬f 90 → ¬f 106 → ¬f 114 → ¬f 121 → f 122 → ¬f 126 → False):= fun n58 n90 n106 n114 n121 n122 n126 => sideFive 57 25 41 49 56 61 59 (by decide +kernel) n122 n58 n90 n106 n114 n121 n126
  have p6801 : (f 107 → f 123 → f 124 → f 127 → False):= fun t107 t123 t124 t127 => upper 123 107 124 127 (by decide) t123 t107 t124 t127
  have p6802 : (f 91 → f 123 → f 124 → f 127 → False):= fun t91 t123 t124 t127 => upper 123 91 124 127 (by decide) t123 t91 t124 t127
  have p6803 : (f 59 → f 123 → f 124 → f 127 → False):= fun t59 t123 t124 t127 => upper 123 59 124 127 (by decide) t123 t59 t124 t127
  have p6807 : (f 91 → f 107 → f 123 → f 124 → False):= fun t91 t107 t123 t124 => upper 123 91 107 124 (by decide) t123 t91 t107 t124
  have p6837 : (f 123 → f 124 → f 127 → f 128 → False):= square 123 124 127 128 (by unfold near; decide)
  have p6839 : (f 116 → f 122 → f 123 → f 124 → False):= fun t116 t122 t123 t124 => upper 124 116 122 123 (by decide) t124 t116 t122 t123
  have p6841 : (f 92 → f 122 → f 123 → f 124 → False):= fun t92 t122 t123 t124 => upper 124 92 122 123 (by decide) t124 t92 t122 t123
  have p6842 : (f 60 → f 122 → f 123 → f 124 → False):= fun t60 t122 t123 t124 => upper 124 60 122 123 (by decide) t124 t60 t122 t123
  have p6847 : (f 108 → f 116 → f 123 → f 124 → False):= fun t108 t116 t123 t124 => upper 124 108 116 123 (by decide) t124 t108 t116 t123
  have p6849 : (f 60 → f 116 → f 123 → f 124 → False):= fun t60 t116 t123 t124 => upper 124 60 116 123 (by decide) t124 t60 t116 t123
  have p6850 : (f 92 → f 108 → f 123 → f 124 → False):= fun t92 t108 t123 t124 => upper 124 92 108 123 (by decide) t124 t92 t108 t123
  have p6851 : (f 60 → f 108 → f 123 → f 124 → False):= fun t60 t108 t123 t124 => upper 124 60 108 123 (by decide) t124 t60 t108 t123
  have p6853 : (f 116 → f 122 → f 124 → f 128 → False):= fun t116 t122 t124 t128 => upper 124 116 122 128 (by decide) t124 t116 t122 t128
  have p6856 : (f 60 → f 122 → f 124 → f 128 → False):= fun t60 t122 t124 t128 => upper 124 60 122 128 (by decide) t124 t60 t122 t128
  have p6857 : (f 108 → f 116 → f 122 → f 124 → False):= fun t108 t116 t122 t124 => upper 124 108 116 122 (by decide) t124 t108 t116 t122
  have p6858 : (f 92 → f 116 → f 122 → f 124 → False):= fun t92 t116 t122 t124 => upper 124 92 116 122 (by decide) t124 t92 t116 t122
  have p6859 : (f 60 → f 116 → f 122 → f 124 → False):= fun t60 t116 t122 t124 => upper 124 60 116 122 (by decide) t124 t60 t116 t122
  have p6860 : (f 92 → f 108 → f 122 → f 124 → False):= fun t92 t108 t122 t124 => upper 124 92 108 122 (by decide) t124 t92 t108 t122
  have p6861 : (f 60 → f 108 → f 122 → f 124 → False):= fun t60 t108 t122 t124 => upper 124 60 108 122 (by decide) t124 t60 t108 t122
  have p6869 : (f 92 → f 108 → f 116 → f 124 → False):= fun t92 t108 t116 t124 => upper 124 92 108 116 (by decide) t124 t92 t108 t116
  have p6870 : (f 60 → f 108 → f 116 → f 124 → False):= fun t60 t108 t116 t124 => upper 124 60 108 116 (by decide) t124 t60 t108 t116
  have p6871 : (f 60 → f 92 → f 116 → f 124 → False):= fun t60 t92 t116 t124 => upper 124 60 92 116 (by decide) t124 t60 t92 t116
  have p6872 : (f 60 → f 92 → f 108 → f 124 → False):= fun t60 t92 t108 t124 => upper 124 60 92 108 (by decide) t124 t60 t92 t108
  have p6873 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n116 n122 n124 n128 => sideFive 59 27 43 51 57 63 58 (by decide +kernel) n124 n60 n92 n108 n116 n122 n128
  have p6874 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n116 n123 n124 n128 => sideFive 59 27 43 51 58 63 57 (by decide +kernel) n124 n60 n92 n108 n116 n123 n128
  have p6875 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → False):= fun n60 n92 n108 n116 n122 n123 n124 => sideFive 59 27 43 51 57 58 63 (by decide +kernel) n124 n60 n92 n108 n116 n122 n123
  have p6876 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n122 n123 n124 n128 => sideFive 59 27 43 57 58 63 51 (by decide +kernel) n124 n60 n92 n108 n122 n123 n128
  have p6877 : (¬f 60 → ¬f 92 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n116 n122 n123 n124 n128 => sideFive 59 27 51 57 58 63 43 (by decide +kernel) n124 n60 n92 n116 n122 n123 n128
  have p6878 : (¬f 60 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n108 n116 n122 n123 n124 n128 => sideFive 59 43 51 57 58 63 27 (by decide +kernel) n124 n60 n108 n116 n122 n123 n128
  have p6879 : (¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n92 n108 n116 n122 n123 n124 n128 => sideSix 59 27 43 51 57 58 63 (by decide +kernel) n124 n92 n108 n116 n122 n123 n128
  have p6882 : (f 109 → f 125 → f 126 → f 127 → False):= fun t109 t125 t126 t127 => upper 125 109 126 127 (by decide) t125 t109 t126 t127
  have p6883 : (f 93 → f 125 → f 126 → f 127 → False):= fun t93 t125 t126 t127 => upper 125 93 126 127 (by decide) t125 t93 t126 t127
  have p6884 : (f 61 → f 125 → f 126 → f 127 → False):= fun t61 t125 t126 t127 => upper 125 61 126 127 (by decide) t125 t61 t126 t127
  have p6904 : (f 61 → f 93 → f 125 → f 127 → False):= fun t61 t93 t125 t127 => upper 125 61 93 127 (by decide) t125 t61 t93 t127
  have p6916 : (¬f 61 → ¬f 93 → ¬f 109 → ¬f 117 → ¬f 121 → f 125 → ¬f 126 → False):= fun n61 n93 n109 n117 n121 n125 n126 => sideFive 60 28 44 52 56 61 62 (by decide +kernel) n125 n61 n93 n109 n117 n121 n126
  have p6922 : (f 125 → f 126 → f 127 → f 128 → False):= square 125 126 127 128 (by unfold near; decide)
  have p6929 : (f 110 → f 122 → f 125 → f 126 → False):= fun t110 t122 t125 t126 => upper 126 110 122 125 (by decide) t126 t110 t122 t125
  have p6931 : (f 62 → f 122 → f 125 → f 126 → False):= fun t62 t122 t125 t126 => upper 126 62 122 125 (by decide) t126 t62 t122 t125
  have p6933 : (f 94 → f 118 → f 125 → f 126 → False):= fun t94 t118 t125 t126 => upper 126 94 118 125 (by decide) t126 t94 t118 t125
  have p6935 : (f 94 → f 110 → f 125 → f 126 → False):= fun t94 t110 t125 t126 => upper 126 94 110 125 (by decide) t126 t94 t110 t125
  have p6945 : (f 94 → f 110 → f 126 → f 128 → False):= fun t94 t110 t126 t128 => upper 126 94 110 128 (by decide) t126 t94 t110 t128
  have p6948 : (f 110 → f 118 → f 122 → f 126 → False):= fun t110 t118 t122 t126 => upper 126 110 118 122 (by decide) t126 t110 t118 t122
  have p6951 : (f 94 → f 110 → f 122 → f 126 → False):= fun t94 t110 t122 t126 => upper 126 94 110 122 (by decide) t126 t94 t110 t122
  have p6952 : (f 62 → f 110 → f 122 → f 126 → False):= fun t62 t110 t122 t126 => upper 126 62 110 122 (by decide) t126 t62 t110 t122
  have p6953 : (f 62 → f 94 → f 122 → f 126 → False):= fun t62 t94 t122 t126 => upper 126 62 94 122 (by decide) t126 t62 t94 t122
  have p6957 : (f 62 → f 94 → f 110 → f 126 → False):= fun t62 t94 t110 t126 => upper 126 62 94 110 (by decide) t126 t62 t94 t110
  have p6958 : (¬f 62 → ¬f 94 → ¬f 110 → ¬f 118 → ¬f 122 → f 126 → ¬f 128 → False):= fun n62 n94 n110 n118 n122 n126 n128 => sideFive 61 29 45 53 57 63 60 (by decide +kernel) n126 n62 n94 n110 n118 n122 n128
  have p6959 : (¬f 62 → ¬f 94 → ¬f 110 → ¬f 118 → ¬f 122 → ¬f 125 → f 126 → False):= fun n62 n94 n110 n118 n122 n125 n126 => sideFive 61 29 45 53 57 60 63 (by decide +kernel) n126 n62 n94 n110 n118 n122 n125
  have p6960 : (¬f 62 → ¬f 94 → ¬f 110 → ¬f 118 → ¬f 125 → f 126 → ¬f 128 → False):= fun n62 n94 n110 n118 n125 n126 n128 => sideFive 61 29 45 53 60 63 57 (by decide +kernel) n126 n62 n94 n110 n118 n125 n128
  have p6961 : (¬f 62 → ¬f 94 → ¬f 110 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False):= fun n62 n94 n110 n122 n125 n126 n128 => sideFive 61 29 45 57 60 63 53 (by decide +kernel) n126 n62 n94 n110 n122 n125 n128
  have p6962 : (¬f 62 → ¬f 94 → ¬f 118 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False):= fun n62 n94 n118 n122 n125 n126 n128 => sideFive 61 29 53 57 60 63 45 (by decide +kernel) n126 n62 n94 n118 n122 n125 n128
  have p6981 : (f 111 → f 123 → f 125 → f 127 → False):= fun t111 t123 t125 t127 => upper 127 111 123 125 (by decide) t127 t111 t123 t125
  have p6987 : (f 95 → f 111 → f 125 → f 127 → False):= fun t95 t111 t125 t127 => upper 127 95 111 125 (by decide) t127 t95 t111 t125
  have p6990 : (f 111 → f 119 → f 123 → f 127 → False):= fun t111 t119 t123 t127 => upper 127 111 119 123 (by decide) t127 t111 t119 t123
  have p6991 : (f 95 → f 119 → f 123 → f 127 → False):= fun t95 t119 t123 t127 => upper 127 95 119 123 (by decide) t127 t95 t119 t123
  have p6993 : (f 95 → f 111 → f 123 → f 127 → False):= fun t95 t111 t123 t127 => upper 127 95 111 123 (by decide) t127 t95 t111 t123
  have p6994 : (f 63 → f 111 → f 123 → f 127 → False):= fun t63 t111 t123 t127 => upper 127 63 111 123 (by decide) t127 t63 t111 t123
  have p6996 : (f 95 → f 111 → f 119 → f 127 → False):= fun t95 t111 t119 t127 => upper 127 95 111 119 (by decide) t127 t95 t111 t119
  have p7000 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 119 → ¬f 123 → ¬f 125 → f 127 → False):= fun n63 n95 n111 n119 n123 n125 n127 => sideFive 62 30 46 54 58 60 63 (by decide +kernel) n127 n63 n95 n111 n119 n123 n125
  have p7001 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 119 → ¬f 123 → f 127 → ¬f 128 → False):= fun n63 n95 n111 n119 n123 n127 n128 => sideFive 62 30 46 54 58 63 60 (by decide +kernel) n127 n63 n95 n111 n119 n123 n128
  have p7002 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 119 → ¬f 125 → f 127 → ¬f 128 → False):= fun n63 n95 n111 n119 n125 n127 n128 => sideFive 62 30 46 54 60 63 58 (by decide +kernel) n127 n63 n95 n111 n119 n125 n128
  have p7003 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 123 → ¬f 125 → f 127 → ¬f 128 → False):= fun n63 n95 n111 n123 n125 n127 n128 => sideFive 62 30 46 58 60 63 54 (by decide +kernel) n127 n63 n95 n111 n123 n125 n128
  have p7004 : (¬f 63 → ¬f 95 → ¬f 119 → ¬f 123 → ¬f 125 → f 127 → ¬f 128 → False):= fun n63 n95 n119 n123 n125 n127 n128 => sideFive 62 30 54 58 60 63 46 (by decide +kernel) n127 n63 n95 n119 n123 n125 n128
  have p7007 : (f 124 → f 126 → f 127 → f 128 → False):= fun t124 t126 t127 t128 => upper 128 124 126 127 (by decide) t128 t124 t126 t127
  have p7009 : (f 112 → f 126 → f 127 → f 128 → False):= fun t112 t126 t127 t128 => upper 128 112 126 127 (by decide) t128 t112 t126 t127
  have p7010 : (f 96 → f 126 → f 127 → f 128 → False):= fun t96 t126 t127 t128 => upper 128 96 126 127 (by decide) t128 t96 t126 t127
  have p7013 : (f 112 → f 124 → f 127 → f 128 → False):= fun t112 t124 t127 t128 => upper 128 112 124 127 (by decide) t128 t112 t124 t127
  have p7014 : (f 96 → f 124 → f 127 → f 128 → False):= fun t96 t124 t127 t128 => upper 128 96 124 127 (by decide) t128 t96 t124 t127
  have p7015 : (f 64 → f 124 → f 127 → f 128 → False):= fun t64 t124 t127 t128 => upper 128 64 124 127 (by decide) t128 t64 t124 t127
  have p7019 : (f 96 → f 112 → f 127 → f 128 → False):= fun t96 t112 t127 t128 => upper 128 96 112 127 (by decide) t128 t96 t112 t127
  have p7024 : (f 96 → f 124 → f 126 → f 128 → False):= fun t96 t124 t126 t128 => upper 128 96 124 126 (by decide) t128 t96 t124 t126
  have p7029 : (f 96 → f 112 → f 126 → f 128 → False):= fun t96 t112 t126 t128 => upper 128 96 112 126 (by decide) t128 t96 t112 t126
  have p7035 : (f 96 → f 112 → f 124 → f 128 → False):= fun t96 t112 t124 t128 => upper 128 96 112 124 (by decide) t128 t96 t112 t124
  have p7036 : (f 64 → f 112 → f 124 → f 128 → False):= fun t64 t112 t124 t128 => upper 128 64 112 124 (by decide) t128 t64 t112 t124
  have p7618 : (f 10 → f 32 → f 43 → f 74 → f 96 → f 107 → False):= triple 9 31 42 (by decide +kernel)
  have p7622 : (f 10 → f 32 → f 48 → f 74 → f 96 → f 112 → False):= triple 9 31 47 (by decide +kernel)
  have p7695 : (f 10 → f 36 → f 60 → f 74 → f 100 → f 124 → False):= triple 9 35 59 (by decide +kernel)
  have p7727 : (f 10 → f 38 → f 48 → f 74 → f 102 → f 112 → False):= triple 9 37 47 (by decide +kernel)
  have p7850 : (f 10 → f 48 → f 60 → f 74 → f 112 → f 124 → False):= triple 9 47 59 (by decide +kernel)
  have p8325 : (f 11 → f 32 → f 48 → f 75 → f 96 → f 112 → False):= triple 10 31 47 (by decide +kernel)
  have p8503 : (f 11 → f 43 → f 60 → f 75 → f 107 → f 124 → False):= triple 10 42 59 (by decide +kernel)
  have p8693 : (f 12 → f 20 → f 32 → f 76 → f 84 → f 96 → False):= triple 11 19 31 (by decide +kernel)
  have p8879 : (f 12 → f 27 → f 36 → f 76 → f 91 → f 100 → False):= triple 11 26 35 (by decide +kernel)
  have p8938 : (f 12 → f 30 → f 43 → f 76 → f 94 → f 107 → False):= triple 11 29 42 (by decide +kernel)
  have p8981 : (f 12 → f 32 → f 36 → f 76 → f 96 → f 100 → False):= triple 11 31 35 (by decide +kernel)
  have p8987 : (f 12 → f 32 → f 43 → f 76 → f 96 → f 107 → False):= triple 11 31 42 (by decide +kernel)
  have p8991 : (f 12 → f 32 → f 48 → f 76 → f 96 → f 112 → False):= triple 11 31 47 (by decide +kernel)
  have p8992 : (f 12 → f 32 → f 52 → f 76 → f 96 → f 116 → False):= triple 11 31 51 (by decide +kernel)
  have p8994 : (f 12 → f 32 → f 55 → f 76 → f 96 → f 119 → False):= triple 11 31 54 (by decide +kernel)
  have p8998 : (f 12 → f 32 → f 60 → f 76 → f 96 → f 124 → False):= triple 11 31 59 (by decide +kernel)
  have p9057 : (f 12 → f 36 → f 48 → f 76 → f 100 → f 112 → False):= triple 11 35 47 (by decide +kernel)
  have p9064 : (f 12 → f 36 → f 60 → f 76 → f 100 → f 124 → False):= triple 11 35 59 (by decide +kernel)
  have p9161 : (f 12 → f 43 → f 47 → f 76 → f 107 → f 111 → False):= triple 11 42 46 (by decide +kernel)
  have p9162 : (f 12 → f 43 → f 48 → f 76 → f 107 → f 112 → False):= triple 11 42 47 (by decide +kernel)
  have p9169 : (f 12 → f 43 → f 60 → f 76 → f 107 → f 124 → False):= triple 11 42 59 (by decide +kernel)
  have p9208 : (f 12 → f 47 → f 60 → f 76 → f 111 → f 124 → False):= triple 11 46 59 (by decide +kernel)
  have p9219 : (f 12 → f 48 → f 60 → f 76 → f 112 → f 124 → False):= triple 11 47 59 (by decide +kernel)
  have p9616 : (f 18 → f 32 → f 42 → f 82 → f 96 → f 106 → False):= triple 17 31 41 (by decide +kernel)
  have p10216 : (f 19 → f 32 → f 48 → f 83 → f 96 → f 112 → False):= triple 18 31 47 (by decide +kernel)
  have p10735 : (f 20 → f 30 → f 60 → f 84 → f 94 → f 124 → False):= triple 19 29 59 (by decide +kernel)
  have p10760 : (f 20 → f 31 → f 60 → f 84 → f 95 → f 124 → False):= triple 19 30 59 (by decide +kernel)
  have p10767 : (f 20 → f 32 → f 36 → f 84 → f 96 → f 100 → False):= triple 19 31 35 (by decide +kernel)
  have p10773 : (f 20 → f 32 → f 43 → f 84 → f 96 → f 107 → False):= triple 19 31 42 (by decide +kernel)
  have p10784 : (f 20 → f 32 → f 60 → f 84 → f 96 → f 124 → False):= triple 19 31 59 (by decide +kernel)
  have p11056 : (f 20 → f 60 → f 62 → f 84 → f 124 → f 126 → False):= triple 19 59 61 (by decide +kernel)
  have p11378 : (f 21 → f 36 → f 60 → f 85 → f 100 → f 124 → False):= triple 20 35 59 (by decide +kernel)
  have p11413 : (f 21 → f 38 → f 55 → f 85 → f 102 → f 119 → False):= triple 20 37 54 (by decide +kernel)
  have p11801 : (f 22 → f 32 → f 48 → f 86 → f 96 → f 112 → False):= triple 21 31 47 (by decide +kernel)
  have p11874 : (f 22 → f 36 → f 60 → f 86 → f 100 → f 124 → False):= triple 21 35 59 (by decide +kernel)
  have p12266 : (f 23 → f 32 → f 48 → f 87 → f 96 → f 112 → False):= triple 22 31 47 (by decide +kernel)
  have p13481 : (f 27 → f 32 → f 43 → f 91 → f 96 → f 107 → False):= triple 26 31 42 (by decide +kernel)
  have p13485 : (f 27 → f 32 → f 48 → f 91 → f 96 → f 112 → False):= triple 26 31 47 (by decide +kernel)
  have p13492 : (f 27 → f 32 → f 60 → f 91 → f 96 → f 124 → False):= triple 26 31 59 (by decide +kernel)
  have p13656 : (f 27 → f 43 → f 48 → f 91 → f 107 → f 112 → False):= triple 26 42 47 (by decide +kernel)
  have p13663 : (f 27 → f 43 → f 60 → f 91 → f 107 → f 124 → False):= triple 26 42 59 (by decide +kernel)
  have p14161 : (f 30 → f 32 → f 48 → f 94 → f 96 → f 112 → False):= triple 29 31 47 (by decide +kernel)
  have p14168 : (f 30 → f 32 → f 60 → f 94 → f 96 → f 124 → False):= triple 29 31 59 (by decide +kernel)
  have p14227 : (f 30 → f 36 → f 48 → f 94 → f 100 → f 112 → False):= triple 29 35 47 (by decide +kernel)
  have p14389 : (f 30 → f 48 → f 60 → f 94 → f 112 → f 124 → False):= triple 29 47 59 (by decide +kernel)
  have p14798 : (f 32 → f 36 → f 42 → f 96 → f 100 → f 106 → False):= triple 31 35 41 (by decide +kernel)
  have p14799 : (f 32 → f 36 → f 43 → f 96 → f 100 → f 107 → False):= triple 31 35 42 (by decide +kernel)
  have p14803 : (f 32 → f 36 → f 48 → f 96 → f 100 → f 112 → False):= triple 31 35 47 (by decide +kernel)
  have p14810 : (f 32 → f 36 → f 60 → f 96 → f 100 → f 124 → False):= triple 31 35 59 (by decide +kernel)
  have p14812 : (f 32 → f 36 → f 62 → f 96 → f 100 → f 126 → False):= triple 31 35 61 (by decide +kernel)
  have p14842 : (f 32 → f 38 → f 48 → f 96 → f 102 → f 112 → False):= triple 31 37 47 (by decide +kernel)
  have p14893 : (f 32 → f 42 → f 48 → f 96 → f 106 → f 112 → False):= triple 31 41 47 (by decide +kernel)
  have p14894 : (f 32 → f 42 → f 52 → f 96 → f 106 → f 116 → False):= triple 31 41 51 (by decide +kernel)
  have p14908 : (f 32 → f 43 → f 48 → f 96 → f 107 → f 112 → False):= triple 31 42 47 (by decide +kernel)
  have p14915 : (f 32 → f 43 → f 60 → f 96 → f 107 → f 124 → False):= triple 31 42 59 (by decide +kernel)
  have p14942 : (f 32 → f 46 → f 60 → f 96 → f 110 → f 124 → False):= triple 31 45 59 (by decide +kernel)
  have p14947 : (f 32 → f 47 → f 48 → f 96 → f 111 → f 112 → False):= triple 31 46 47 (by decide +kernel)
  have p14959 : (f 32 → f 48 → f 52 → f 96 → f 112 → f 116 → False):= triple 31 47 51 (by decide +kernel)
  have p14960 : (f 32 → f 48 → f 54 → f 96 → f 112 → f 118 → False):= triple 31 47 53 (by decide +kernel)
  have p14961 : (f 32 → f 48 → f 55 → f 96 → f 112 → f 119 → False):= triple 31 47 54 (by decide +kernel)
  have p14965 : (f 32 → f 48 → f 60 → f 96 → f 112 → f 124 → False):= triple 31 47 59 (by decide +kernel)
  have p14967 : (f 32 → f 48 → f 62 → f 96 → f 112 → f 126 → False):= triple 31 47 61 (by decide +kernel)
  have p14968 : (f 32 → f 48 → f 63 → f 96 → f 112 → f 127 → False):= triple 31 47 62 (by decide +kernel)
  have p14984 : (f 32 → f 54 → f 60 → f 96 → f 118 → f 124 → False):= triple 31 53 59 (by decide +kernel)
  have p14992 : (f 32 → f 55 → f 60 → f 96 → f 119 → f 124 → False):= triple 31 54 59 (by decide +kernel)
  have p15015 : (f 32 → f 60 → f 61 → f 96 → f 124 → f 125 → False):= triple 31 59 60 (by decide +kernel)
  have p15016 : (f 32 → f 60 → f 62 → f 96 → f 124 → f 126 → False):= triple 31 59 61 (by decide +kernel)
  have p15017 : (f 32 → f 60 → f 63 → f 96 → f 124 → f 127 → False):= triple 31 59 62 (by decide +kernel)
  have p15594 : (f 36 → f 42 → f 60 → f 100 → f 106 → f 124 → False):= triple 35 41 59 (by decide +kernel)
  have p15659 : (f 36 → f 48 → f 60 → f 100 → f 112 → f 124 → False):= triple 35 47 59 (by decide +kernel)
  have p16534 : (f 43 → f 48 → f 60 → f 107 → f 112 → f 124 → False):= triple 42 47 59 (by decide +kernel)
  have p16584 : (f 43 → f 60 → f 61 → f 107 → f 124 → f 125 → False):= triple 42 59 60 (by decide +kernel)
  have p16843 : (f 48 → f 54 → f 60 → f 112 → f 118 → f 124 → False):= triple 47 53 59 (by decide +kernel)
  have p16875 : (f 48 → f 60 → f 62 → f 112 → f 124 → f 126 → False):= triple 47 59 61 (by decide +kernel)
  have p16876 : (f 48 → f 60 → f 63 → f 112 → f 124 → f 127 → False):= triple 47 59 62 (by decide +kernel)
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
  have p17240 : (¬f 22 → ¬f 86 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 21 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 21 (by decide) lo hi)
  have p17242 : (¬f 22 → ¬f 38 → ¬f 86 → ¬f 102 → False):= pair 21 37 (by decide +kernel)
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
  have p17322 : (¬f 62 → f 97 → ¬f 126 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 61 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 61 (by decide) lo hi)
  have p17335 : (¬f 38 → ¬f 42 → ¬f 102 → ¬f 106 → False):= pair 37 41 (by decide +kernel)
  have p17340 : (¬f 38 → ¬f 62 → ¬f 102 → ¬f 126 → False):= pair 37 61 (by decide +kernel)
  have p17391 : (¬f 4 → ¬f 68 → ¬(3 ∉ w) → False):= fun a b n => n (absent 3 (by decide) a b)
  have p17393 : ((3 ∉ w) → ¬ce 2 1 → False):= fun u h => h (advanceE 1 0 (by decide) u (Nat.zero_le _))
  have p17412 : (¬f 6 → ¬f 70 → ¬(5 ∉ w) → False):= fun a b n => n (absent 5 (by decide) a b)
  have p17413 : (ce 2 1 → ¬ce 3 1 → False):= fun u h => h (stayE 2 1 (by decide) u)
  have p17414 : ((5 ∉ w) → ¬ce 3 1 → False):= fun u h => h (advanceE 2 0 (by decide) u (Nat.zero_le _))
  have p17433 : (¬f 7 → ¬f 71 → ¬(6 ∉ w) → False):= fun a b n => n (absent 6 (by decide) a b)
  have p17434 : (ce 3 1 → ¬ce 4 1 → False):= fun u h => h (stayE 3 1 (by decide) u)
  have p17437 : ((6 ∉ w) → ce 3 1 → ¬ce 4 2 → False):= fun m u h => h (advanceE 3 1 (by decide) m u)
  have p17455 : (ce 4 1 → ¬ce 5 1 → False):= fun u h => h (stayE 4 1 (by decide) u)
  have p17457 : (ce 4 2 → ¬ce 5 2 → False):= fun u h => h (stayE 4 2 (by decide) u)
  have p17475 : (¬f 11 → ¬f 75 → ¬(10 ∉ w) → False):= fun a b n => n (absent 10 (by decide) a b)
  have p17476 : (ce 5 1 → ¬ce 6 1 → False):= fun u h => h (stayE 5 1 (by decide) u)
  have p17478 : (ce 5 2 → ¬ce 6 2 → False):= fun u h => h (stayE 5 2 (by decide) u)
  have p17479 : ((10 ∉ w) → ce 5 1 → ¬ce 6 2 → False):= fun m u h => h (advanceE 5 1 (by decide) m u)
  have p17497 : (ce 6 1 → ¬ce 7 1 → False):= fun u h => h (stayE 6 1 (by decide) u)
  have p17499 : (ce 6 2 → ¬ce 7 2 → False):= fun u h => h (stayE 6 2 (by decide) u)
  have p17517 : (¬f 16 → ¬f 80 → ¬(15 ∉ w) → False):= fun a b n => n (absent 15 (by decide) a b)
  have p17521 : ((15 ∉ w) → ce 7 1 → ¬ce 8 2 → False):= fun m u h => h (advanceE 7 1 (by decide) m u)
  have p17523 : ((15 ∉ w) → ce 7 2 → ¬ce 8 3 → False):= fun m u h => h (advanceE 7 2 (by decide) m u)
  have p17538 : (¬f 18 → ¬f 82 → ¬(17 ∉ w) → False):= fun a b n => n (absent 17 (by decide) a b)
  have p17541 : (ce 8 2 → ¬ce 9 2 → False):= fun u h => h (stayE 8 2 (by decide) u)
  have p17543 : (ce 8 3 → ¬ce 9 3 → False):= fun u h => h (stayE 8 3 (by decide) u)
  have p17544 : ((17 ∉ w) → ce 8 2 → ¬ce 9 3 → False):= fun m u h => h (advanceE 8 2 (by decide) m u)
  have p17562 : (ce 9 2 → ¬ce 10 2 → False):= fun u h => h (stayE 9 2 (by decide) u)
  have p17564 : (ce 9 3 → ¬ce 10 3 → False):= fun u h => h (stayE 9 3 (by decide) u)
  have p17580 : (¬f 21 → ¬f 85 → ¬(20 ∉ w) → False):= fun a b n => n (absent 20 (by decide) a b)
  have p17583 : (ce 10 2 → ¬ce 11 2 → False):= fun u h => h (stayE 10 2 (by decide) u)
  have p17585 : (ce 10 3 → ¬ce 11 3 → False):= fun u h => h (stayE 10 3 (by decide) u)
  have p17586 : ((20 ∉ w) → ce 10 2 → ¬ce 11 3 → False):= fun m u h => h (advanceE 10 2 (by decide) m u)
  have p17601 : (¬f 24 → ¬f 88 → ¬(23 ∉ w) → False):= fun a b n => n (absent 23 (by decide) a b)
  have p17607 : ((23 ∉ w) → ce 11 2 → ¬ce 12 3 → False):= fun m u h => h (advanceE 11 2 (by decide) m u)
  have p17609 : ((23 ∉ w) → ce 11 3 → ¬ce 12 4 → False):= fun m u h => h (advanceE 11 3 (by decide) m u)
  have p17622 : (¬f 25 → ¬f 89 → ¬(24 ∉ w) → False):= fun a b n => n (absent 24 (by decide) a b)
  have p17627 : (ce 12 3 → ¬ce 13 3 → False):= fun u h => h (stayE 12 3 (by decide) u)
  have p17629 : (ce 12 4 → ¬ce 13 4 → False):= fun u h => h (stayE 12 4 (by decide) u)
  have p17630 : ((24 ∉ w) → ce 12 3 → ¬ce 13 4 → False):= fun m u h => h (advanceE 12 3 (by decide) m u)
  have p17632 : ((24 ∉ w) → ce 12 4 → ¬ce 13 5 → False):= fun m u h => h (advanceE 12 4 (by decide) m u)
  have p17643 : (¬f 28 → ¬f 92 → ¬(27 ∉ w) → False):= fun a b n => n (absent 27 (by decide) a b)
  have p17651 : ((27 ∉ w) → ce 13 3 → ¬ce 14 4 → False):= fun m u h => h (advanceE 13 3 (by decide) m u)
  have p17652 : (ce 13 5 → ¬ce 14 5 → False):= fun u h => h (stayE 13 5 (by decide) u)
  have p17653 : ((27 ∉ w) → ce 13 4 → ¬ce 14 5 → False):= fun m u h => h (advanceE 13 4 (by decide) m u)
  have p17671 : (ce 14 4 → ¬ce 15 4 → False):= fun u h => h (stayE 14 4 (by decide) u)
  have p17673 : (ce 14 5 → ¬ce 15 5 → False):= fun u h => h (stayE 14 5 (by decide) u)
  have p17685 : (¬f 31 → ¬f 95 → ¬(30 ∉ w) → False):= fun a b n => n (absent 30 (by decide) a b)
  have p17692 : (ce 15 4 → ¬ce 16 4 → False):= fun u h => h (stayE 15 4 (by decide) u)
  have p17694 : (ce 15 5 → ¬ce 16 5 → False):= fun u h => h (stayE 15 5 (by decide) u)
  have p17695 : ((30 ∉ w) → ce 15 4 → ¬ce 16 5 → False):= fun m u h => h (advanceE 15 4 (by decide) m u)
  have p17697 : ((30 ∉ w) → ce 15 5 → ¬ce 16 6 → False):= fun m u h => h (advanceE 15 5 (by decide) m u)
  have p17706 : (¬f 34 → ¬f 98 → ¬(33 ∉ w) → False):= fun a b n => n (absent 33 (by decide) a b)
  have p17713 : (ce 16 4 → ¬ce 17 4 → False):= fun u h => h (stayE 16 4 (by decide) u)
  have p17715 : (ce 16 5 → ¬ce 17 5 → False):= fun u h => h (stayE 16 5 (by decide) u)
  have p17716 : ((33 ∉ w) → ce 16 4 → ¬ce 17 5 → False):= fun m u h => h (advanceE 16 4 (by decide) m u)
  have p17717 : (ce 16 6 → ¬ce 17 6 → False):= fun u h => h (stayE 16 6 (by decide) u)
  have p17718 : ((33 ∉ w) → ce 16 5 → ¬ce 17 6 → False):= fun m u h => h (advanceE 16 5 (by decide) m u)
  have p17727 : (¬f 35 → ¬f 99 → ¬(34 ∉ w) → False):= fun a b n => n (absent 34 (by decide) a b)
  have p17736 : (ce 17 5 → ¬ce 18 5 → False):= fun u h => h (stayE 17 5 (by decide) u)
  have p17737 : ((34 ∉ w) → ce 17 4 → ¬ce 18 5 → False):= fun m u h => h (advanceE 17 4 (by decide) m u)
  have p17738 : (ce 17 6 → ¬ce 18 6 → False):= fun u h => h (stayE 17 6 (by decide) u)
  have p17739 : ((34 ∉ w) → ce 17 5 → ¬ce 18 6 → False):= fun m u h => h (advanceE 17 5 (by decide) m u)
  have p17741 : ((34 ∉ w) → ce 17 6 → ¬ce 18 7 → False):= fun m u h => h (advanceE 17 6 (by decide) m u)
  have p17748 : (¬f 37 → ¬f 101 → ¬(36 ∉ w) → False):= fun a b n => n (absent 36 (by decide) a b)
  have p17757 : (ce 18 5 → ¬ce 19 5 → False):= fun u h => h (stayE 18 5 (by decide) u)
  have p17759 : (ce 18 6 → ¬ce 19 6 → False):= fun u h => h (stayE 18 6 (by decide) u)
  have p17760 : ((36 ∉ w) → ce 18 5 → ¬ce 19 6 → False):= fun m u h => h (advanceE 18 5 (by decide) m u)
  have p17761 : (ce 18 7 → ¬ce 19 7 → False):= fun u h => h (stayE 18 7 (by decide) u)
  have p17762 : ((36 ∉ w) → ce 18 6 → ¬ce 19 7 → False):= fun m u h => h (advanceE 18 6 (by decide) m u)
  have p17769 : (¬f 40 → ¬f 104 → ¬(39 ∉ w) → False):= fun a b n => n (absent 39 (by decide) a b)
  have p17781 : ((39 ∉ w) → ce 19 5 → ¬ce 20 6 → False):= fun m u h => h (advanceE 19 5 (by decide) m u)
  have p17782 : (ce 19 7 → ¬ce 20 7 → False):= fun u h => h (stayE 19 7 (by decide) u)
  have p17783 : ((39 ∉ w) → ce 19 6 → ¬ce 20 7 → False):= fun m u h => h (advanceE 19 6 (by decide) m u)
  have p17785 : ((39 ∉ w) → ce 19 7 → ¬ce 20 8 → False):= fun m u h => h (advanceE 19 7 (by decide) m u)
  have p17790 : (¬f 41 → ¬f 105 → ¬(40 ∉ w) → False):= fun a b n => n (absent 40 (by decide) a b)
  have p17801 : (ce 20 6 → ¬ce 21 6 → False):= fun u h => h (stayE 20 6 (by decide) u)
  have p17803 : (ce 20 7 → ¬ce 21 7 → False):= fun u h => h (stayE 20 7 (by decide) u)
  have p17804 : ((40 ∉ w) → ce 20 6 → ¬ce 21 7 → False):= fun m u h => h (advanceE 20 6 (by decide) m u)
  have p17805 : (ce 20 8 → ¬ce 21 8 → False):= fun u h => h (stayE 20 8 (by decide) u)
  have p17806 : ((40 ∉ w) → ce 20 7 → ¬ce 21 8 → False):= fun m u h => h (advanceE 20 7 (by decide) m u)
  have p17811 : (¬f 44 → ¬f 108 → ¬(43 ∉ w) → False):= fun a b n => n (absent 43 (by decide) a b)
  have p17825 : ((43 ∉ w) → ce 21 6 → ¬ce 22 7 → False):= fun m u h => h (advanceE 21 6 (by decide) m u)
  have p17827 : ((43 ∉ w) → ce 21 7 → ¬ce 22 8 → False):= fun m u h => h (advanceE 21 7 (by decide) m u)
  have p17829 : ((43 ∉ w) → ce 21 8 → ¬ce 22 9 → False):= fun m u h => h (advanceE 21 8 (by decide) m u)
  have p17832 : (¬f 46 → ¬f 110 → ¬(45 ∉ w) → False):= fun a b n => n (absent 45 (by decide) a b)
  have p17845 : (ce 22 7 → ¬ce 23 7 → False):= fun u h => h (stayE 22 7 (by decide) u)
  have p17847 : (ce 22 8 → ¬ce 23 8 → False):= fun u h => h (stayE 22 8 (by decide) u)
  have p17849 : (ce 22 9 → ¬ce 23 9 → False):= fun u h => h (stayE 22 9 (by decide) u)
  have p17850 : ((45 ∉ w) → ce 22 8 → ¬ce 23 9 → False):= fun m u h => h (advanceE 22 8 (by decide) m u)
  have p17866 : (ce 23 7 → ¬ce 24 7 → False):= fun u h => h (stayE 23 7 (by decide) u)
  have p17868 : (ce 23 8 → ¬ce 24 8 → False):= fun u h => h (stayE 23 8 (by decide) u)
  have p17870 : (ce 23 9 → ¬ce 24 9 → False):= fun u h => h (stayE 23 9 (by decide) u)
  have p17887 : (ce 24 7 → ¬ce 25 7 → False):= fun u h => h (stayE 24 7 (by decide) u)
  have p17889 : (ce 24 8 → ¬ce 25 8 → False):= fun u h => h (stayE 24 8 (by decide) u)
  have p17891 : (ce 24 9 → ¬ce 25 9 → False):= fun u h => h (stayE 24 9 (by decide) u)
  have p17895 : (¬f 52 → ¬f 116 → ¬(51 ∉ w) → False):= fun a b n => n (absent 51 (by decide) a b)
  have p17908 : (ce 25 7 → ¬ce 26 7 → False):= fun u h => h (stayE 25 7 (by decide) u)
  have p17910 : (ce 25 8 → ¬ce 26 8 → False):= fun u h => h (stayE 25 8 (by decide) u)
  have p17911 : ((51 ∉ w) → ce 25 7 → ¬ce 26 8 → False):= fun m u h => h (advanceE 25 7 (by decide) m u)
  have p17912 : (ce 25 9 → ¬ce 26 9 → False):= fun u h => h (stayE 25 9 (by decide) u)
  have p17913 : ((51 ∉ w) → ce 25 8 → ¬ce 26 9 → False):= fun m u h => h (advanceE 25 8 (by decide) m u)
  have p17916 : (¬f 54 → ¬f 118 → ¬(53 ∉ w) → False):= fun a b n => n (absent 53 (by decide) a b)
  have p17932 : ((53 ∉ w) → ce 26 7 → ¬ce 27 8 → False):= fun m u h => h (advanceE 26 7 (by decide) m u)
  have p17933 : (ce 26 9 → ¬ce 27 9 → False):= fun u h => h (stayE 26 9 (by decide) u)
  have p17934 : ((53 ∉ w) → ce 26 8 → ¬ce 27 9 → False):= fun m u h => h (advanceE 26 8 (by decide) m u)
  have p17936 : ((53 ∉ w) → ce 26 9 → ¬ce 27 10 → False):= fun m u h => h (advanceE 26 9 (by decide) m u)
  have p17952 : (ce 27 8 → ¬ce 28 8 → False):= fun u h => h (stayE 27 8 (by decide) u)
  have p17954 : (ce 27 9 → ¬ce 28 9 → False):= fun u h => h (stayE 27 9 (by decide) u)
  have p17956 : (ce 27 10 → ¬ce 28 10 → False):= fun u h => h (stayE 27 10 (by decide) u)
  have p17973 : (ce 28 8 → ¬ce 29 8 → False):= fun u h => h (stayE 28 8 (by decide) u)
  have p17975 : (ce 28 9 → ¬ce 29 9 → False):= fun u h => h (stayE 28 9 (by decide) u)
  have p17977 : (ce 28 10 → ¬ce 29 10 → False):= fun u h => h (stayE 28 10 (by decide) u)
  have p17994 : (ce 29 8 → ¬ce 30 8 → False):= fun u h => h (stayE 29 8 (by decide) u)
  have p17996 : (ce 29 9 → ¬ce 30 9 → False):= fun u h => h (stayE 29 9 (by decide) u)
  have p17998 : (ce 29 10 → ¬ce 30 10 → False):= fun u h => h (stayE 29 10 (by decide) u)
  have p18000 : (¬f 61 → ¬f 125 → ¬(60 ∉ w) → False):= fun a b n => n (absent 60 (by decide) a b)
  have p18017 : (ce 30 9 → ¬ce 31 9 → False):= fun u h => h (stayE 30 9 (by decide) u)
  have p18018 : ((60 ∉ w) → ce 30 8 → ¬ce 31 9 → False):= fun m u h => h (advanceE 30 8 (by decide) m u)
  have p18019 : (ce 30 10 → ¬ce 31 10 → False):= fun u h => h (stayE 30 10 (by decide) u)
  have p18021 : (¬f 64 → ¬f 128 → ¬(63 ∉ w) → False):= fun a b n => n (absent 63 (by decide) a b)
  have p18040 : (ce 31 10 → ¬ce 32 10 → False):= fun u h => h (stayE 31 10 (by decide) u)
  have p18041 : ((63 ∉ w) → ce 31 9 → ¬ce 32 10 → False):= fun m u h => h (advanceE 31 9 (by decide) m u)
  have p18042 : ce 32 10 → False:= tooManyE
  have p18043 : (¬f 2 → ¬f 66 → ¬(1 ∉ w) → False):= fun a b n => n (absent 1 (by decide) a b)
  have p18045 : (1 ∉ w) → ¬c 1 1 → False:= fun u h => h (advance 0 0 (by decide) u (Nat.zero_le _))
  have p18064 : (¬f 3 → ¬f 67 → ¬(2 ∉ w) → False):= fun a b n => n (absent 2 (by decide) a b)
  have p18065 : (c 1 1 → ¬c 2 1 → False):= fun u h => h (stay 1 1 (by decide) u)
  have p18068 : ((2 ∉ w) → c 1 1 → ¬c 2 2 → False):= fun m u h => h (advance 1 1 (by decide) m u)
  have p18085 : (¬f 5 → ¬f 69 → ¬(4 ∉ w) → False):= fun a b n => n (absent 4 (by decide) a b)
  have p18089 : ((4 ∉ w) → c 2 1 → ¬c 3 2 → False):= fun m u h => h (advance 2 1 (by decide) m u)
  have p18091 : ((4 ∉ w) → c 2 2 → ¬c 3 3 → False):= fun m u h => h (advance 2 2 (by decide) m u)
  have p18109 : (c 3 2 → ¬c 4 2 → False):= fun u h => h (stay 3 2 (by decide) u)
  have p18111 : (c 3 3 → ¬c 4 3 → False):= fun u h => h (stay 3 3 (by decide) u)
  have p18127 : (¬f 9 → ¬f 73 → ¬(8 ∉ w) → False):= fun a b n => n (absent 8 (by decide) a b)
  have p18133 : ((8 ∉ w) → c 4 2 → ¬c 5 3 → False):= fun m u h => h (advance 4 2 (by decide) m u)
  have p18135 : ((8 ∉ w) → c 4 3 → ¬c 5 4 → False):= fun m u h => h (advance 4 3 (by decide) m u)
  have p18153 : (c 5 3 → ¬c 6 3 → False):= fun u h => h (stay 5 3 (by decide) u)
  have p18155 : (c 5 4 → ¬c 6 4 → False):= fun u h => h (stay 5 4 (by decide) u)
  have p18169 : (¬f 14 → ¬f 78 → ¬(13 ∉ w) → False):= fun a b n => n (absent 13 (by decide) a b)
  have p18174 : (c 6 3 → ¬c 7 3 → False):= fun u h => h (stay 6 3 (by decide) u)
  have p18176 : (c 6 4 → ¬c 7 4 → False):= fun u h => h (stay 6 4 (by decide) u)
  have p18177 : ((13 ∉ w) → c 6 3 → ¬c 7 4 → False):= fun m u h => h (advance 6 3 (by decide) m u)
  have p18179 : ((13 ∉ w) → c 6 4 → ¬c 7 5 → False):= fun m u h => h (advance 6 4 (by decide) m u)
  have p18190 : (¬f 15 → ¬f 79 → ¬(14 ∉ w) → False):= fun a b n => n (absent 14 (by decide) a b)
  have p18195 : (c 7 3 → ¬c 8 3 → False):= fun u h => h (stay 7 3 (by decide) u)
  have p18197 : (c 7 4 → ¬c 8 4 → False):= fun u h => h (stay 7 4 (by decide) u)
  have p18198 : ((14 ∉ w) → c 7 3 → ¬c 8 4 → False):= fun m u h => h (advance 7 3 (by decide) m u)
  have p18199 : (c 7 5 → ¬c 8 5 → False):= fun u h => h (stay 7 5 (by decide) u)
  have p18200 : ((14 ∉ w) → c 7 4 → ¬c 8 5 → False):= fun m u h => h (advance 7 4 (by decide) m u)
  have p18202 : ((14 ∉ w) → c 7 5 → ¬c 8 6 → False):= fun m u h => h (advance 7 5 (by decide) m u)
  have p18211 : (¬f 17 → ¬f 81 → ¬(16 ∉ w) → False):= fun a b n => n (absent 16 (by decide) a b)
  have p18219 : ((16 ∉ w) → c 8 3 → ¬c 9 4 → False):= fun m u h => h (advance 8 3 (by decide) m u)
  have p18221 : ((16 ∉ w) → c 8 4 → ¬c 9 5 → False):= fun m u h => h (advance 8 4 (by decide) m u)
  have p18223 : ((16 ∉ w) → c 8 5 → ¬c 9 6 → False):= fun m u h => h (advance 8 5 (by decide) m u)
  have p18225 : ((16 ∉ w) → c 8 6 → ¬c 9 7 → False):= fun m u h => h (advance 8 6 (by decide) m u)
  have p18239 : (c 9 4 → ¬c 10 4 → False):= fun u h => h (stay 9 4 (by decide) u)
  have p18241 : (c 9 5 → ¬c 10 5 → False):= fun u h => h (stay 9 5 (by decide) u)
  have p18243 : (c 9 6 → ¬c 10 6 → False):= fun u h => h (stay 9 6 (by decide) u)
  have p18245 : (c 9 7 → ¬c 10 7 → False):= fun u h => h (stay 9 7 (by decide) u)
  have p18260 : (c 10 4 → ¬c 11 4 → False):= fun u h => h (stay 10 4 (by decide) u)
  have p18262 : (c 10 5 → ¬c 11 5 → False):= fun u h => h (stay 10 5 (by decide) u)
  have p18264 : (c 10 6 → ¬c 11 6 → False):= fun u h => h (stay 10 6 (by decide) u)
  have p18266 : (c 10 7 → ¬c 11 7 → False):= fun u h => h (stay 10 7 (by decide) u)
  have p18281 : (c 11 4 → ¬c 12 4 → False):= fun u h => h (stay 11 4 (by decide) u)
  have p18283 : (c 11 5 → ¬c 12 5 → False):= fun u h => h (stay 11 5 (by decide) u)
  have p18285 : (c 11 6 → ¬c 12 6 → False):= fun u h => h (stay 11 6 (by decide) u)
  have p18287 : (c 11 7 → ¬c 12 7 → False):= fun u h => h (stay 11 7 (by decide) u)
  have p18302 : (c 12 4 → ¬c 13 4 → False):= fun u h => h (stay 12 4 (by decide) u)
  have p18304 : (c 12 5 → ¬c 13 5 → False):= fun u h => h (stay 12 5 (by decide) u)
  have p18306 : (c 12 6 → ¬c 13 6 → False):= fun u h => h (stay 12 6 (by decide) u)
  have p18308 : (c 12 7 → ¬c 13 7 → False):= fun u h => h (stay 12 7 (by decide) u)
  have p18323 : (c 13 4 → ¬c 14 4 → False):= fun u h => h (stay 13 4 (by decide) u)
  have p18325 : (c 13 5 → ¬c 14 5 → False):= fun u h => h (stay 13 5 (by decide) u)
  have p18327 : (c 13 6 → ¬c 14 6 → False):= fun u h => h (stay 13 6 (by decide) u)
  have p18329 : (c 13 7 → ¬c 14 7 → False):= fun u h => h (stay 13 7 (by decide) u)
  have p18337 : (¬f 29 → ¬f 93 → ¬(28 ∉ w) → False):= fun a b n => n (absent 28 (by decide) a b)
  have p18346 : (c 14 5 → ¬c 15 5 → False):= fun u h => h (stay 14 5 (by decide) u)
  have p18347 : ((28 ∉ w) → c 14 4 → ¬c 15 5 → False):= fun m u h => h (advance 14 4 (by decide) m u)
  have p18350 : (c 14 7 → ¬c 15 7 → False):= fun u h => h (stay 14 7 (by decide) u)
  have p18351 : ((28 ∉ w) → c 14 6 → ¬c 15 7 → False):= fun m u h => h (advance 14 6 (by decide) m u)
  have p18367 : (c 15 5 → ¬c 16 5 → False):= fun u h => h (stay 15 5 (by decide) u)
  have p18371 : (c 15 7 → ¬c 16 7 → False):= fun u h => h (stay 15 7 (by decide) u)
  have p18388 : (c 16 5 → ¬c 17 5 → False):= fun u h => h (stay 16 5 (by decide) u)
  have p18392 : (c 16 7 → ¬c 17 7 → False):= fun u h => h (stay 16 7 (by decide) u)
  have p18409 : (c 17 5 → ¬c 18 5 → False):= fun u h => h (stay 17 5 (by decide) u)
  have p18413 : (c 17 7 → ¬c 18 7 → False):= fun u h => h (stay 17 7 (by decide) u)
  have p18430 : (c 18 5 → ¬c 19 5 → False):= fun u h => h (stay 18 5 (by decide) u)
  have p18434 : (c 18 7 → ¬c 19 7 → False):= fun u h => h (stay 18 7 (by decide) u)
  have p18451 : (c 19 5 → ¬c 20 5 → False):= fun u h => h (stay 19 5 (by decide) u)
  have p18455 : (c 19 7 → ¬c 20 7 → False):= fun u h => h (stay 19 7 (by decide) u)
  have p18472 : (c 20 5 → ¬c 21 5 → False):= fun u h => h (stay 20 5 (by decide) u)
  have p18476 : (c 20 7 → ¬c 21 7 → False):= fun u h => h (stay 20 7 (by decide) u)
  have p18493 : (c 21 5 → ¬c 22 5 → False):= fun u h => h (stay 21 5 (by decide) u)
  have p18497 : (c 21 7 → ¬c 22 7 → False):= fun u h => h (stay 21 7 (by decide) u)
  have p18505 : (¬f 45 → ¬f 109 → ¬(44 ∉ w) → False):= fun a b n => n (absent 44 (by decide) a b)
  have p18517 : ((44 ∉ w) → c 22 5 → ¬c 23 6 → False):= fun m u h => h (advance 22 5 (by decide) m u)
  have p18518 : (c 22 7 → ¬c 23 7 → False):= fun u h => h (stay 22 7 (by decide) u)
  have p18537 : (c 23 6 → ¬c 24 6 → False):= fun u h => h (stay 23 6 (by decide) u)
  have p18539 : (c 23 7 → ¬c 24 7 → False):= fun u h => h (stay 23 7 (by decide) u)
  have p18547 : (¬f 50 → ¬f 114 → ¬(49 ∉ w) → False):= fun a b n => n (absent 49 (by decide) a b)
  have p18561 : ((49 ∉ w) → c 24 6 → ¬c 25 7 → False):= fun m u h => h (advance 24 6 (by decide) m u)
  have p18563 : ((49 ∉ w) → c 24 7 → ¬c 25 8 → False):= fun m u h => h (advance 24 7 (by decide) m u)
  have p18568 : (¬f 51 → ¬f 115 → ¬(50 ∉ w) → False):= fun a b n => n (absent 50 (by decide) a b)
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
  have p202073 : (f 32 → f 97 → ¬f 120 → f 124 → f 127 → False):= by
    intro h32 h97 h120 h124 h127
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
    have h5 : ¬f 5:= fun tmp => p17074 tmp h97
    have h69 : ¬f 69:= fun tmp => p17076 tmp h97
    have h9 : ¬f 9:= fun tmp => p17139 tmp h97
    have h73 : ¬f 73:= fun tmp => p17141 tmp h97
    have h17 : ¬f 17:= fun tmp => p17195 tmp h97
    have h81 : ¬f 81:= fun tmp => p17197 tmp h97
    have h56 : f 56:= Classical.byContradiction (fun tmp => p17318 tmp h97 h120)
    have h650 : ¬ce 32 10:= fun tmp => p18042 tmp
    have h261 : (4 ∉ w):= Classical.byContradiction (fun tmp => p18085 h5 h69 tmp)
    have h265 : (8 ∉ w):= Classical.byContradiction (fun tmp => p18127 h9 h73 tmp)
    have h273 : (16 ∉ w):= Classical.byContradiction (fun tmp => p18211 h17 h81 tmp)
    have h980 : ¬c 32 10:= fun tmp => p18715 tmp
    have h24 : ¬f 24:= fun tmp => p1358 tmp h32 h56
    have h640 : ¬ce 31 10:= fun tmp => p18040 tmp h650
    have h970 : ¬c 31 10:= fun tmp => p18713 tmp h980
    have h630 : ¬ce 30 10:= fun tmp => p18019 tmp h640
    have h960 : ¬c 30 10:= fun tmp => p18692 tmp h970
    have h620 : ¬ce 29 10:= fun tmp => p17998 tmp h630
    have h950 : ¬c 29 10:= fun tmp => p18671 tmp h960
    have h610 : ¬ce 28 10:= fun tmp => p17977 tmp h620
    have h940 : ¬c 28 10:= fun tmp => p18650 tmp h950
    have h600 : ¬ce 27 10:= fun tmp => p17956 tmp h610
    have h930 : ¬c 27 10:= fun tmp => p18629 tmp h940
    let F:= fun n : Nat => if n < 257 then f n else if n < 321 then n-257 ∉ w else if n < 651 then ce ((n-321)/10) ((n-321)%10+1) else c ((n-651)/10) ((n-651)%10+1)
    have v117:= L3 F 4 6 258 (fun u0 u1 u2 => p50 u0 u1 h5 h9 h17 h33 u2)
    have v2892:= L3 F 5 9 69 p75
    have v4876:= L3 F 5 13 21 p77
    have v15005:= L3 F 5 37 69 p84
    have v12936:= L7 F 5 8 12 20 36 68 260 (fun u0 u1 u2 u3 u4 u5 u6 => p107 u0 u1 u2 u3 u4 u5 h66 u6)
    have v8800:= L3 F 7 23 71 p149
    have v1214:= L7 F 7 8 14 22 38 70 262 (fun u0 u1 u2 u3 u4 u5 u6 => p165 u0 u1 u2 u3 u4 u5 h67 u6)
    have v819:= L3 F 7 9 25 p192
    have v222:= L3 F 7 9 73 p194
    have v820:= L3 F 5 9 25 p202
    have v14236:= L3 F 5 9 41 p203
    have v223:= L3 F 5 9 73 p204
    have v257:= L3 F 9 25 41 p212
    have v40:= L3 F 9 25 73 p213
    have v148:= L3 F 9 41 73 p215
    have v73:= L2 F 9 137 p232
    have v360:= L3 F 5 13 77 p316
    have v1496:= L3 F 13 29 77 p319
    have v136:= L3 F 13 45 77 p321
    have v747:= L7 F 4 13 28 44 76 140 268 (fun u0 u1 u2 u3 u4 u5 u6 => p335 u0 h5 u1 u2 u3 u4 u5 u6)
    have v500:= L2 F 13 141 p344
    have v1433:= L2 F 259 269 p351
    have v6659:= L3 F 7 15 47 p359
    have v364:= L3 F 7 15 79 p360
    have v911:= L3 F 15 31 79 p363
    have v294:= L3 F 15 47 79 p365
    have v9664:= L7 F 6 15 30 46 78 142 270 (fun u0 u1 u2 u3 u4 u5 u6 => p388 u0 h5 u1 u2 u3 u4 u5 u6)
    have v263:= L2 F 15 143 p398
    have v9681:= L2 F 259 271 p405
    have v3656:= L2 F 13 15 p412
    have v337:= L2 F 9 15 p416
    have v508:= L2 F 15 33 p419
    have v234:= L2 F 9 13 p426
    have v311:= L2 F 13 33 p429
    have v309:= L2 F 9 33 p435
    have v627:= L2 F 9 81 p438
    have v1006:= L2 F 33 81 p441
    have v345:= L6 F 8 12 14 32 80 272 (fun u0 u1 u2 u3 u4 u5 => p449 u0 u1 u2 u3 h24 u4 u5)
    have v385:= L2 F 33 161 p452
    have v1023:= L2 F 81 209 p455
    have v1337:= L4 F 21 25 29 53 p536
    have v1965:= L4 F 21 25 29 85 p537
    have v927:= L4 F 5 21 25 53 p539
    have v800:= L4 F 5 21 25 85 p540
    have v286:= L4 F 21 25 53 85 p542
    have v614:= L4 F 21 25 53 149 p543
    have v469:= L4 F 21 25 85 149 p544
    have v1480:= L4 F 21 29 53 85 p548
    have v1619:= L4 F 21 29 85 149 p550
    have v867:= L4 F 5 21 53 85 p551
    have v343:= L4 F 21 53 85 149 p554
    have v6760:= L4 F 21 53 85 117 p569
    have v754:= L4 F 23 25 31 87 p583
    have v10501:= L4 F 7 23 25 55 p585
    have v388:= L4 F 7 23 25 87 p586
    have v38:= L4 F 23 25 55 87 p588
    have v527:= L4 F 23 25 55 151 p589
    have v473:= L4 F 23 25 87 151 p590
    have v5728:= L4 F 7 23 55 87 p607
    have v7191:= L4 F 23 55 87 151 p610
    have v12982:= L7 F 6 23 30 54 86 150 278 (fun u0 u1 u2 u3 u4 u5 u6 => p611 u0 h9 u1 u2 u3 u4 u5 u6)
    have v16573:= L4 F 23 25 87 89 p620
    have v12996:= L4 F 23 25 151 153 p621
    have v3036:= L4 F 23 55 87 119 p625
    have v12983:= L2 F 259 279 p628
    have v6127:= L4 F 9 25 57 153 p665
    have v119:= L8 F 8 20 25 32 56 88 152 280 p668
    have v51:= L8 F 8 22 25 32 56 88 152 280 p669
    have v8226:= L8 F 8 20 22 25 56 88 152 280 p670
    have v6380:= L8 F 20 22 25 32 56 88 152 280 p671
    have v733:= L8 F 8 20 22 25 32 88 152 280 p672
    have v921:= L8 F 8 20 22 25 32 56 152 280 p673
    have v204:= L8 F 8 20 22 25 32 56 88 280 p674
    have v10495:= L2 F 263 281 p682
    have v12943:= L2 F 273 281 p684
    have v7134:= L2 F 29 59 p699
    have v405:= L5 F 28 30 58 90 282 (fun u0 u1 u2 u3 u4 => p727 h5 h9 u0 u1 u2 u3 u4)
    have v658:= L2 F 29 157 p731
    have v1160:= L2 F 31 159 p734
    have v285:= L2 F 59 187 p736
    have v1065:= L2 F 91 219 p737
    have v1067:= L2 F 259 283 p738
    have v1290:= L3 F 13 21 29 p749
    have v2176:= L3 F 21 29 61 p750
    have v1001:= L3 F 13 29 61 p753
    have v1085:= L8 F 12 20 29 32 60 92 156 284 p779
    have v6453:= L3 F 23 31 63 p814
    have v15560:= L3 F 15 31 63 p817
    have v828:= L2 F 31 33 (fun u0 u1 => p862 u0 u1 h32)
    have v506:= L2 F 29 33 (fun u0 u1 => p872 u0 u1 h32)
    have v26:= L2 F 25 33 (fun u0 u1 => p878 u0 u1 h32)
    have v41:= L3 F 25 33 97 p879
    have v9:= L2 F 33 97 (fun u0 u1 => p884 u0 h32 u1)
    have v411:= L4 F 37 41 45 53 p985
    have v14238:= L4 F 5 37 41 53 p989
    have v1282:= L4 F 37 41 53 101 p990
    have v1219:= L4 F 37 41 53 165 p991
    have v12238:= L4 F 5 37 45 53 p995
    have v1233:= L4 F 37 45 53 165 p997
    have v16759:= L7 F 4 37 44 52 100 164 292 (fun u0 u1 u2 u3 u4 u5 u6 => p1006 u0 h17 u1 u2 u3 u4 u5 u6)
    have v10841:= L7 F 4 37 40 52 100 164 292 (fun u0 u1 u2 u3 u4 u5 u6 => p1007 u0 h17 u1 u2 u3 u4 u5 u6)
    have v1381:= L2 F 259 293 p1022
    have v12975:= L2 F 269 293 p1024
    have v521:= L4 F 39 41 47 55 p1035
    have v1670:= L4 F 39 41 47 167 p1038
    have v917:= L4 F 7 39 41 55 p1039
    have v1281:= L4 F 39 41 55 103 p1040
    have v1154:= L4 F 39 41 55 167 p1041
    have v10498:= L4 F 7 39 47 55 p1055
    have v13803:= L4 F 39 47 55 103 p1056
    have v1198:= L4 F 39 47 55 167 p1057
    have v1104:= L4 F 7 39 55 103 p1061
    have v7112:= L7 F 6 39 46 54 102 166 294 (fun u0 u1 u2 u3 u4 u5 u6 => p1065 u0 h17 u1 u2 u3 u4 u5 u6)
    have v12964:= L2 F 259 295 p1082
    have v14004:= L4 F 37 41 105 169 p1115
    have v11784:= L4 F 41 57 105 169 p1124
    have v288:= L7 F 8 36 41 56 104 168 296 (fun u0 u1 u2 u3 u4 u5 u6 => p1126 u0 u1 u2 h24 u3 u4 u5 u6)
    have v250:= L7 F 8 38 41 56 104 168 296 (fun u0 u1 u2 u3 u4 u5 u6 => p1127 u0 u1 u2 h24 u3 u4 u5 u6)
    have v4662:= L7 F 8 36 38 41 104 168 296 (fun u0 u1 u2 u3 u4 u5 u6 => p1129 u0 u1 u2 u3 h24 u4 u5 u6)
    have v7717:= L7 F 36 38 41 56 104 168 296 (fun u0 u1 u2 u3 u4 u5 u6 => p1130 u0 u1 u2 h24 u3 u4 u5 u6)
    have v14221:= L7 F 8 36 38 41 56 168 296 (fun u0 u1 u2 u3 u4 u5 u6 => p1131 u0 u1 u2 u3 h24 u4 u5 u6)
    have v480:= L2 F 281 297 p1144
    have v952:= L6 F 43 46 58 106 170 298 (fun u0 u1 u2 u3 u4 u5 => p1183 h5 h17 u0 u1 u2 u3 u4 u5)
    have v4648:= L6 F 43 44 58 106 170 298 (fun u0 u1 u2 u3 u4 u5 => p1184 h5 h17 u0 u1 u2 u3 u4 u5)
    have v12965:= L2 F 259 299 p1200
    have v8122:= L4 F 13 43 45 109 p1222
    have v2306:= L4 F 37 45 61 109 p1236
    have v5934:= L4 F 45 61 109 173 p1243
    have v370:= L7 F 12 36 45 60 108 172 300 (fun u0 u1 u2 u3 u4 u5 u6 => p1245 u0 u1 u2 h24 u3 u4 u5 u6)
    have v953:= L7 F 12 42 45 60 108 172 300 (fun u0 u1 u2 u3 u4 u5 u6 => p1247 u0 u1 u2 h24 u3 u4 u5 u6)
    have v1175:= L7 F 12 36 42 45 108 172 300 (fun u0 u1 u2 u3 u4 u5 u6 => p1248 u0 u1 u2 u3 h24 u4 u5 u6)
    have v12819:= L7 F 36 42 45 60 108 172 300 (fun u0 u1 u2 u3 u4 u5 u6 => p1249 u0 u1 u2 h24 u3 u4 u5 u6)
    have v10503:= L2 F 281 301 p1263
    have v1481:= L2 F 297 301 p1267
    have v875:= L4 F 43 47 63 111 p1288
    have v869:= L4 F 15 43 47 111 p1290
    have v2275:= L4 F 39 47 63 111 p1294
    have v9665:= L4 F 15 47 63 111 p1299
    have v6421:= L4 F 47 63 111 175 p1301
    have v1222:= L7 F 14 38 47 62 110 174 302 (fun u0 u1 u2 u3 u4 u5 u6 => p1304 u0 u1 u2 h24 u3 u4 u5 u6)
    have v1137:= L7 F 14 42 47 62 110 174 302 (fun u0 u1 u2 u3 u4 u5 u6 => p1305 u0 u1 u2 h24 u3 u4 u5 u6)
    have v1139:= L2 F 281 303 p1321
    have v12926:= L2 F 297 303 p1325
    have v3784:= L4 F 51 53 55 59 p1383
    have v401:= L4 F 51 53 55 115 p1386
    have v8551:= L4 F 51 53 55 179 p1387
    have v1172:= L4 F 21 51 53 61 p1453
    have v8225:= L4 F 21 37 53 61 p1472
    have v3015:= L4 F 21 53 61 117 p1475
    have v9998:= L4 F 21 53 61 181 p1476
    have v3017:= L4 F 21 37 53 117 p1478
    have v693:= L8 F 20 36 53 56 60 116 180 308 p1482
    have v568:= L8 F 20 50 53 56 60 116 180 308 p1485
    have v1027:= L8 F 36 50 53 56 60 116 180 308 p1486
    have v14881:= L2 F 281 309 p1500
    have v6589:= L4 F 39 51 55 63 p1522
    have v556:= L4 F 23 51 55 63 p1523
    have v1112:= L4 F 51 55 63 119 p1524
    have v2915:= L4 F 51 55 63 183 p1525
    have v2344:= L4 F 23 39 55 63 p1532
    have v14220:= L4 F 39 55 63 119 p1533
    have v3786:= L8 F 22 38 55 56 62 118 182 310 p1543
    have v1061:= L8 F 22 38 50 55 56 118 182 310 p1544
    have v1091:= L8 F 22 50 55 56 62 118 182 310 p1545
    have v783:= L3 F 55 57 63 (fun u0 u1 u2 => p1549 u0 u1 u2 h32)
    have v313:= L3 F 53 55 57 (fun u0 u1 u2 => p1568 u0 u1 u2 h32)
    have v304:= L3 F 41 55 57 (fun u0 u1 u2 => p1573 u0 u1 u2 h32)
    have v49:= L3 F 25 55 57 (fun u0 u1 u2 => p1574 u0 u1 u2 h32)
    have v956:= L3 F 55 57 121 (fun u0 u1 u2 => p1575 u0 u1 h32 u2)
    have v1148:= L4 F 25 41 55 57 p1577
    have v495:= L3 F 41 53 57 (fun u0 u1 u2 => p1583 u0 u1 u2 h32)
    have v141:= L3 F 25 53 57 (fun u0 u1 u2 => p1584 u0 u1 u2 h32)
    have v419:= L3 F 53 57 121 (fun u0 u1 u2 => p1585 u0 u1 h32 u2)
    have v145:= L3 F 25 41 57 (fun u0 u1 u2 => p1593 u0 u1 u2 h32)
    have v438:= L3 F 41 57 121 (fun u0 u1 u2 => p1594 u0 u1 h32 u2)
    have v436:= L3 F 41 57 185 (fun u0 u1 u2 => p1595 u0 u1 h32 u2)
    have v655:= L3 F 25 57 121 (fun u0 u1 u2 => p1596 u0 u1 h32 u2)
    have v810:= L3 F 25 57 185 (fun u0 u1 u2 => p1597 u0 u1 h32 u2)
    have v12524:= L3 F 57 121 185 (fun u0 u1 u2 => p1598 u0 h32 u1 u2)
    have v6114:= L8 F 24 40 52 54 57 120 184 312 p1605
    have v885:= L3 F 57 185 193 (fun u0 u1 u2 => p1611 u0 h32 u1 u2)
    have v12966:= L2 F 259 313 p1613
    have v497:= L3 F 59 61 63 p1628
    have v1182:= L3 F 53 59 61 (fun u0 u1 u2 => p1688 u0 u1 u2 h32)
    have v15370:= L3 F 59 61 125 (fun u0 u1 u2 => p1691 u0 u1 h32 u2)
    have v862:= L3 F 45 53 61 (fun u0 u1 u2 => p1703 u0 u1 u2 h32)
    have v15484:= L3 F 29 53 61 (fun u0 u1 u2 => p1704 u0 u1 u2 h32)
    have v37:= L3 F 53 61 125 (fun u0 u1 u2 => p1705 u0 u1 h32 u2)
    have v492:= L3 F 53 61 189 (fun u0 u1 u2 => p1706 u0 u1 h32 u2)
    have v173:= L3 F 45 61 125 (fun u0 u1 u2 => p1708 u0 u1 h32 u2)
    have v5968:= L3 F 45 61 189 (fun u0 u1 u2 => p1709 u0 u1 h32 u2)
    have v648:= L3 F 29 61 125 (fun u0 u1 u2 => p1710 u0 u1 h32 u2)
    have v470:= L3 F 61 125 189 (fun u0 u1 u2 => p1712 u0 h32 u1 u2)
    have v9328:= L4 F 45 53 61 125 p1714
    have v1020:= L8 F 28 44 52 58 61 124 188 316 p1724
    have v8507:= L3 F 61 125 129 (fun u0 u1 u2 => p1730 u0 h32 u1 u2)
    have v246:= L3 F 61 189 193 (fun u0 u1 u2 => p1731 u0 h32 u1 u2)
    have v12967:= L2 F 259 317 p1733
    have v569:= L3 F 55 59 63 (fun u0 u1 u2 => p1747 u0 u1 u2 h32)
    have v15368:= L3 F 47 59 63 (fun u0 u1 u2 => p1748 u0 u1 u2 h32)
    have v410:= L3 F 47 55 63 (fun u0 u1 u2 => p1752 u0 u1 u2 h32)
    have v369:= L3 F 31 55 63 (fun u0 u1 u2 => p1753 u0 u1 u2 h32)
    have v505:= L3 F 55 63 127 (fun u0 u1 u2 => p1754 u0 u1 h32 u2)
    have v393:= L3 F 55 63 191 (fun u0 u1 u2 => p1755 u0 u1 h32 u2)
    have v3119:= L3 F 47 63 127 (fun u0 u1 u2 => p1757 u0 u1 h32 u2)
    have v717:= L8 F 30 46 54 58 63 126 190 318 p1782
    have v901:= L3 F 63 191 193 (fun u0 u1 u2 => p1790 u0 h32 u1 u2)
    have v6429:= L2 F 259 319 p1792
    have v12991:= L2 F 283 319 p1798
    have v12814:= L3 F 57 61 63 (fun u0 u1 u2 => p1807 u0 u1 u2 h32)
    have v14262:= L3 F 61 63 193 (fun u0 u1 u2 => p1811 u0 u1 h32 u2)
    have v12107:= L3 F 57 63 193 (fun u0 u1 u2 => p1815 u0 u1 h32 u2)
    have v3801:= L3 F 33 63 193 (fun u0 u1 u2 => p1820 u0 u1 h32 u2)
    have v779:= L3 F 63 129 193 (fun u0 u1 u2 => p1821 u0 h32 u1 u2)
    have v1399:= L3 F 57 61 193 (fun u0 u1 u2 => p1825 u0 u1 h32 u2)
    have v15297:= L3 F 61 129 193 (fun u0 u1 u2 => p1831 u0 h32 u1 u2)
    have v7890:= L3 F 33 57 129 (fun u0 u1 u2 => p1835 u0 u1 h32 u2)
    have v6923:= L3 F 57 129 193 (fun u0 u1 u2 => p1837 u0 h32 u1 u2)
    have v1229:= L3 F 33 129 193 (fun u0 u1 u2 => p1841 u0 h32 u1 u2)
    have v39:= L6 F 32 56 60 128 192 320 (fun u0 u1 u2 u3 u4 u5 => p1842 u0 h24 u1 u2 h32 u3 u4 u5)
    have v105:= L6 F 32 56 62 128 192 320 (fun u0 u1 u2 u3 u4 u5 => p1843 u0 h24 u1 u2 h32 u3 u4 u5)
    have v300:= L6 F 32 60 62 128 192 320 (fun u0 u1 u2 u3 u4 u5 => p1844 u0 h24 u1 u2 h32 u3 u4 u5)
    have v827:= L6 F 56 60 62 128 192 320 (fun u0 u1 u2 u3 u4 u5 => p1846 h24 u0 u1 u2 h32 u3 u4 u5)
    have v14544:= L6 F 32 56 60 62 192 320 (fun u0 u1 u2 u3 u4 u5 => p1847 u0 h24 u1 u2 u3 h32 u4 u5)
    have v238:= L6 F 32 56 60 62 128 320 (fun u0 u1 u2 u3 u4 u5 => p1848 u0 h24 u1 u2 u3 h32 u4 u5)
    have v178:= L2 F 281 321 p1855
    have v8350:= L2 F 297 321 p1859
    have v13788:= L2 F 301 321 p1860
    have v1161:= L2 F 309 321 p1862
    have v35:= L4 F 69 73 77 85 p1953
    have v1300:= L4 F 69 73 77 101 p1954
    have v454:= L4 F 5 69 73 77 p1955
    have v504:= L4 F 69 73 85 101 p1957
    have v221:= L4 F 5 69 73 85 p1958
    have v14999:= L6 F 4 69 76 84 100 324 (fun u0 u1 u2 u3 u4 u5 => p1974 u0 h33 u1 u2 u3 u4 h98 u5)
    have v2885:= L6 F 4 69 72 84 100 324 (fun u0 u1 u2 u3 u4 u5 => p1975 u0 h33 u1 u2 u3 u4 h98 u5)
    have v15002:= L2 F 259 325 p1990
    have v2888:= L2 F 283 325 p1996
    have v20:= L4 F 71 73 79 87 p2011
    have v3863:= L4 F 71 73 79 103 p2012
    have v496:= L4 F 7 71 73 79 p2013
    have v7652:= L4 F 71 73 87 103 p2015
    have v284:= L4 F 7 71 73 87 p2016
    have v1042:= L6 F 6 71 78 86 102 326 (fun u0 u1 u2 u3 u4 u5 => p2041 u0 h33 u1 u2 u3 u4 h99 u5)
    have v836:= L4 F 71 73 87 89 p2049
    have v6612:= L2 F 259 327 p2058
    have v5738:= L4 F 69 71 73 105 p2077
    have v1191:= L4 F 9 71 73 105 p2087
    have v2592:= L4 F 9 71 73 201 p2089
    have v1197:= L4 F 9 69 73 105 p2097
    have v1192:= L4 F 9 73 89 105 p2106
    have v249:= L8 F 8 68 73 80 88 104 200 328 p2110
    have v167:= L8 F 8 70 73 80 88 104 200 328 p2111
    have v1097:= L8 F 8 68 70 73 80 104 200 328 p2113
    have v139:= L8 F 8 68 70 73 80 88 200 328 p2114
    have v254:= L8 F 68 70 73 80 88 104 200 328 p2115
    have v142:= L8 F 8 68 70 73 80 88 104 328 p2116
    have v10489:= L2 F 273 329 p2126
    have v121:= L2 F 281 329 p2128
    have v507:= L2 F 297 329 p2132
    have v15292:= L2 F 301 329 p2133
    have v6920:= L2 F 303 329 p2134
    have v3595:= L2 F 309 329 p2135
    have v3593:= L2 F 311 329 p2136
    have v326:= L2 F 321 329 p2138
    have v826:= L4 F 75 77 79 91 p2141
    have v679:= L4 F 75 77 79 107 p2142
    have v692:= L5 F 75 78 90 106 330 (fun u0 u1 u2 u3 u4 => p2175 h5 h33 u0 u1 u2 u3 h101 u4)
    have v667:= L5 F 75 76 90 106 330 (fun u0 u1 u2 u3 u4 => p2176 h5 h33 u0 u1 u2 u3 h101 u4)
    have v12968:= L2 F 259 331 p2192
    have v3873:= L2 F 283 331 p2198
    have v7923:= L4 F 69 75 77 93 p2215
    have v6335:= L4 F 69 75 77 109 p2216
    have v3657:= L4 F 13 69 75 77 p2217
    have v681:= L4 F 75 77 93 109 p2219
    have v1760:= L4 F 13 75 77 109 p2222
    have v14996:= L4 F 69 77 93 109 p2235
    have v9687:= L4 F 13 69 77 109 p2238
    have v1134:= L4 F 13 77 93 109 p2241
    have v241:= L8 F 12 68 77 80 92 108 204 332 p2245
    have v368:= L8 F 12 74 77 80 92 108 204 332 p2247
    have v833:= L8 F 12 68 74 77 80 108 204 332 p2248
    have v1052:= L8 F 12 68 74 77 80 92 204 332 p2249
    have v586:= L8 F 68 74 77 80 92 108 204 332 p2250
    have v6228:= L8 F 12 68 74 77 80 92 108 332 p2251
    have v1138:= L2 F 281 333 p2263
    have v292:= L2 F 329 333 p2275
    have v559:= L4 F 71 75 79 111 p2292
    have v8783:= L4 F 15 71 75 79 p2293
    have v699:= L4 F 75 79 95 111 p2295
    have v3654:= L4 F 15 75 79 95 p2296
    have v1225:= L4 F 15 75 79 111 p2298
    have v13466:= L4 F 71 79 95 111 p2301
    have v653:= L4 F 15 71 79 111 p2304
    have v2406:= L4 F 71 79 111 207 p2305
    have v1157:= L4 F 15 79 95 111 p2307
    have v237:= L8 F 14 70 79 80 94 110 206 334 p2312
    have v6338:= L8 F 14 74 79 80 94 110 206 334 p2313
    have v683:= L8 F 14 70 74 79 80 110 206 334 p2314
    have v822:= L8 F 14 70 74 79 80 94 206 334 p2315
    have v680:= L8 F 70 74 79 80 94 110 206 334 p2316
    have v15259:= L2 F 281 335 p2329
    have v406:= L2 F 329 335 p2341
    have v6508:= L3 F 79 81 97 p2353
    have v247:= L2 F 79 81 (fun u0 u1 => p2355 u0 u1 h56)
    have v352:= L3 F 73 77 81 p2360
    have v817:= L3 F 77 81 97 p2363
    have v89:= L2 F 77 81 (fun u0 u1 => p2365 u0 u1 h56)
    have v25:= L2 F 73 81 (fun u0 u1 => p2371 u0 u1 h56)
    have v8:= L2 F 81 97 (fun u0 u1 => p2374 u0 u1 h56)
    have v715:= L4 F 83 85 87 91 p2407
    have v147:= L4 F 83 85 87 115 p2409
    have v579:= L5 F 83 84 90 114 338 (fun u0 u1 u2 u3 u4 => p2443 h9 h33 u0 u1 u2 u3 h105 u4)
    have v925:= L2 F 259 339 p2459
    have v3956:= L2 F 283 339 p2465
    have v1455:= L2 F 299 339 p2469
    have v7125:= L4 F 21 69 83 85 p2489
    have v13637:= L4 F 21 69 85 93 p2505
    have v551:= L8 F 20 68 85 88 92 116 212 340 p2514
    have v15550:= L8 F 20 68 82 85 88 116 212 340 p2516
    have v701:= L8 F 20 68 82 85 88 92 212 340 p2518
    have v307:= L8 F 68 82 85 88 92 116 212 340 p2519
    have v1029:= L4 F 85 89 93 97 p2521
    have v4630:= L2 F 281 341 p2532
    have v451:= L2 F 329 341 p2544
    have v1236:= L4 F 71 83 87 95 p2562
    have v5608:= L4 F 23 71 83 87 p2567
    have v798:= L4 F 23 71 87 95 p2573
    have v8680:= L4 F 71 87 95 215 p2574
    have v7650:= L4 F 23 71 87 119 p2578
    have v1096:= L8 F 22 70 82 87 94 118 214 342 p2582
    have v373:= L8 F 22 70 87 88 94 118 214 342 p2583
    have v3132:= L8 F 22 70 82 87 88 118 214 342 p2584
    have v813:= L8 F 22 82 87 88 94 118 214 342 p2585
    have v558:= L8 F 22 70 82 87 88 94 214 342 p2586
    have v371:= L8 F 70 82 87 88 94 118 214 342 p2587
    have v6965:= L8 F 22 70 82 87 88 94 118 342 p2588
    have v4978:= L4 F 87 89 95 97 p2589
    have v9637:= L4 F 87 95 215 223 p2593
    have v466:= L2 F 281 343 p2600
    have v14224:= L2 F 301 343 p2605
    have v5261:= L2 F 309 343 p2607
    have v344:= L2 F 329 343 p2612
    have v265:= L4 F 85 87 89 97 p2616
    have v101:= L4 F 73 85 87 89 p2617
    have v379:= L4 F 85 87 89 121 p2618
    have v381:= L4 F 25 85 87 89 p2619
    have v220:= L4 F 73 87 89 97 p2621
    have v859:= L4 F 87 89 97 121 p2622
    have v123:= L4 F 25 87 89 97 p2623
    have v233:= L4 F 25 73 87 89 p2626
    have v46:= L4 F 73 85 89 97 p2631
    have v553:= L4 F 85 89 97 121 p2632
    have v443:= L4 F 25 85 89 97 p2633
    have v168:= L4 F 85 89 97 217 p2634
    have v426:= L4 F 73 85 89 121 p2635
    have v631:= L4 F 73 85 89 217 p2637
    have v355:= L4 F 25 73 89 97 p2642
    have v920:= L4 F 25 89 97 121 p2644
    have v896:= L4 F 25 73 89 121 p2647
    have v3866:= L8 F 24 72 84 89 96 120 216 344 p2651
    have v3871:= L2 F 283 345 p2667
    have v1095:= L3 F 83 91 123 p2710
    have v567:= L3 F 75 91 123 p2713
    have v1076:= L4 F 85 91 93 97 p2752
    have v15572:= L4 F 77 85 91 93 p2757
    have v3962:= L4 F 77 91 93 125 p2761
    have v67:= L4 F 77 85 93 97 p2767
    have v68:= L4 F 85 93 97 125 p2768
    have v16877:= L4 F 29 85 93 97 p2769
    have v155:= L4 F 85 93 97 221 p2770
    have v271:= L4 F 77 93 97 125 p2771
    have v1245:= L4 F 77 93 97 221 p2773
    have v7186:= L4 F 93 97 125 221 p2775
    have v524:= L4 F 77 85 93 125 p2777
    have v15570:= L4 F 29 77 85 93 p2778
    have v575:= L4 F 77 85 93 221 p2779
    have v382:= L4 F 85 93 125 221 p2781
    have v7960:= L4 F 29 77 93 125 p2783
    have v3728:= L4 F 77 93 125 221 p2784
    have v14963:= L4 F 93 97 125 129 p2794
    have v491:= L4 F 87 91 95 97 p2819
    have v70:= L4 F 79 87 95 97 p2824
    have v1003:= L4 F 87 95 97 127 p2825
    have v651:= L4 F 31 87 95 97 p2826
    have v604:= L4 F 87 95 97 223 p2827
    have v1291:= L4 F 79 95 97 127 p2828
    have v13648:= L4 F 31 79 95 97 p2829
    have v503:= L4 F 79 95 97 223 p2830
    have v7519:= L4 F 95 97 127 223 p2832
    have v1090:= L4 F 79 87 91 95 p2834
    have v7269:= L4 F 79 87 95 127 p2844
    have v988:= L4 F 79 87 95 223 p2846
    have v7271:= L4 F 87 95 127 223 p2848
    have v4260:= L4 F 93 95 97 225 p2891
    have v4261:= L4 F 33 93 97 225 p2911
    have v47:= L8 F 32 80 88 92 97 128 224 352 p2922
    have v159:= L8 F 32 80 88 94 97 128 224 352 p2923
    have v464:= L8 F 32 80 92 94 97 128 224 352 p2924
    have v1498:= L8 F 32 80 88 92 94 97 224 352 p2926
    have v5651:= L8 F 80 88 92 94 97 128 224 352 p2927
    have v92:= L8 F 32 80 88 92 94 97 128 352 p2928
    have v12937:= L2 F 261 353 p2930
    have v12941:= L2 F 263 353 p2931
    have v752:= L2 F 273 353 p2933
    have v22:= L2 F 281 353 p2935
    have v153:= L2 F 297 353 p2939
    have v517:= L2 F 301 353 p2940
    have v8135:= L2 F 303 353 p2941
    have v751:= L2 F 309 353 p2942
    have v1173:= L2 F 311 353 p2943
    have v61:= L2 F 321 353 p2945
    have v72:= L2 F 329 353 p2947
    have v472:= L2 F 333 353 p2948
    have v372:= L2 F 335 353 p2949
    have v305:= L2 F 341 353 p2950
    have v187:= L2 F 343 353 p2951
    have v10513:= L2 F 107 115 p2980
    have v296:= L5 F 100 102 106 114 354 (fun u0 u1 u2 u3 u4 => p2994 h17 h33 u0 u1 u2 u3 u4)
    have v528:= L2 F 259 355 p3005
    have v9340:= L2 F 269 355 p3007
    have v843:= L2 F 283 355 p3011
    have v13812:= L2 F 339 355 p3025
    have v1189:= L3 F 101 105 109 p3029
    have v6323:= L3 F 69 101 105 p3031
    have v15007:= L3 F 37 69 101 p3041
    have v468:= L3 F 103 105 111 p3101
    have v6337:= L3 F 71 103 105 p3103
    have v548:= L3 F 71 103 111 p3117
    have v1110:= L7 F 38 70 103 104 110 118 358 (fun u0 u1 u2 u3 u4 u5 u6 => p3137 u0 u1 u2 u3 u4 u5 h115 u6)
    have v13799:= L2 F 263 359 p3150
    have v259:= L3 F 73 103 105 (fun u0 u1 u2 => p3180 u0 u1 u2 h56)
    have v207:= L3 F 73 101 105 (fun u0 u1 u2 => p3190 u0 u1 u2 h56)
    have v2769:= L3 F 41 101 105 (fun u0 u1 u2 => p3191 u0 u1 u2 h56)
    have v57:= L3 F 73 105 121 (fun u0 u1 u2 => p3199 u0 u1 h56 u2)
    have v720:= L3 F 41 105 121 (fun u0 u1 u2 => p3200 u0 u1 h56 u2)
    have v1047:= L3 F 105 121 233 (fun u0 u1 u2 => p3201 u0 h56 u1 u2)
    have v36:= L3 F 41 73 105 (fun u0 u1 u2 => p3202 u0 u1 u2 h56)
    have v177:= L3 F 73 105 233 (fun u0 u1 u2 => p3203 u0 u1 h56 u2)
    have v762:= L3 F 41 105 233 (fun u0 u1 u2 => p3204 u0 u1 h56 u2)
    have v15175:= L4 F 41 73 105 121 p3205
    have v9330:= L4 F 41 73 105 233 p3208
    have v6318:= L8 F 40 72 100 102 105 120 232 360 p3211
    have v12585:= L3 F 105 121 233 (fun u0 u1 u2 => p3218 u0 u1 u2 h124)
    have v12971:= L2 F 259 361 p3219
    have v7094:= L3 F 107 109 111 p3244
    have v1184:= L3 F 75 107 109 p3250
    have v1326:= L3 F 107 111 123 p3259
    have v1168:= L3 F 75 107 111 p3260
    have v1106:= L3 F 75 107 123 p3269
    have v1136:= L3 F 43 75 107 p3272
    have v1151:= L3 F 107 109 125 (fun u0 u1 u2 => p3319 u0 u1 h56 u2)
    have v687:= L3 F 77 107 109 (fun u0 u1 u2 => p3320 u0 u1 u2 h56)
    have v6272:= L3 F 45 107 109 (fun u0 u1 u2 => p3321 u0 u1 u2 h56)
    have v945:= L3 F 101 109 125 (fun u0 u1 u2 => p3333 u0 u1 h56 u2)
    have v329:= L3 F 77 101 109 (fun u0 u1 u2 => p3334 u0 u1 u2 h56)
    have v1028:= L3 F 45 101 109 (fun u0 u1 u2 => p3335 u0 u1 u2 h56)
    have v69:= L3 F 77 109 125 (fun u0 u1 u2 => p3337 u0 u1 h56 u2)
    have v125:= L3 F 45 109 125 (fun u0 u1 u2 => p3338 u0 u1 h56 u2)
    have v205:= L3 F 109 125 237 (fun u0 u1 u2 => p3339 u0 h56 u1 u2)
    have v33:= L3 F 45 77 109 (fun u0 u1 u2 => p3340 u0 u1 u2 h56)
    have v213:= L3 F 77 109 237 (fun u0 u1 u2 => p3341 u0 u1 h56 u2)
    have v1202:= L3 F 45 109 237 (fun u0 u1 u2 => p3342 u0 u1 h56 u2)
    have v509:= L4 F 45 77 109 125 p3349
    have v5937:= L8 F 44 76 100 106 109 124 236 364 p3354
    have v12972:= L2 F 259 365 p3363
    have v315:= L3 F 79 107 111 (fun u0 u1 u2 => p3391 u0 u1 u2 h56)
    have v5584:= L3 F 47 107 111 (fun u0 u1 u2 => p3392 u0 u1 u2 h56)
    have v227:= L3 F 79 103 111 (fun u0 u1 u2 => p3395 u0 u1 u2 h56)
    have v339:= L3 F 79 111 127 (fun u0 u1 u2 => p3398 u0 u1 h56 u2)
    have v2342:= L3 F 47 111 127 (fun u0 u1 u2 => p3399 u0 u1 h56 u2)
    have v1035:= L3 F 111 127 239 (fun u0 u1 u2 => p3400 u0 h56 u1 u2)
    have v27:= L3 F 47 79 111 (fun u0 u1 u2 => p3401 u0 u1 u2 h56)
    have v52:= L3 F 79 111 239 (fun u0 u1 u2 => p3402 u0 u1 h56 u2)
    have v510:= L3 F 47 111 239 (fun u0 u1 u2 => p3403 u0 u1 h56 u2)
    have v13805:= L4 F 47 79 103 111 p3417
    have v7089:= L3 F 111 127 129 (fun u0 u1 u2 => p3431 u0 h56 u1 u2)
    have v462:= L3 F 105 109 111 (fun u0 u1 u2 => p3461 u0 u1 u2 h56)
    have v829:= L3 F 109 111 129 (fun u0 u1 u2 => p3462 u0 u1 h56 u2)
    have v1132:= L3 F 105 111 129 (fun u0 u1 u2 => p3466 u0 u1 h56 u2)
    have v4563:= L3 F 105 109 129 (fun u0 u1 u2 => p3476 u0 u1 h56 u2)
    have v14:= L5 F 80 104 108 128 368 (fun u0 u1 u2 u3 u4 => p3496 h24 u0 u1 u2 h56 u3 h120 u4)
    have v34:= L5 F 80 104 110 128 368 (fun u0 u1 u2 u3 u4 => p3497 h24 u0 u1 u2 h56 u3 h120 u4)
    have v48:= L5 F 80 108 110 128 368 (fun u0 u1 u2 u3 u4 => p3498 h24 u0 u1 u2 h56 u3 h120 u4)
    have v270:= L5 F 80 104 108 110 368 (fun u0 u1 u2 u3 u4 => p3499 h24 u0 u1 u2 u3 h56 h120 u4)
    have v1004:= L5 F 104 108 110 128 368 (fun u0 u1 u2 u3 u4 => p3500 h24 u0 u1 u2 h56 u3 h120 u4)
    have v691:= L2 F 273 369 p3507
    have v64:= L2 F 281 369 p3509
    have v1069:= L2 F 285 369 p3510
    have v182:= L2 F 297 369 p3513
    have v1140:= L2 F 301 369 p3514
    have v1410:= L2 F 303 369 p3515
    have v672:= L2 F 309 369 p3516
    have v3826:= L2 F 311 369 p3517
    have v120:= L2 F 321 369 p3519
    have v31:= L2 F 329 369 p3521
    have v310:= L2 F 333 369 p3522
    have v544:= L2 F 335 369 p3523
    have v743:= L2 F 341 369 p3524
    have v543:= L2 F 343 369 p3525
    have v17:= L2 F 353 369 p3527
    have v3891:= L2 F 359 369 p3529
    have v811:= L3 F 115 117 119 p3532
    have v1298:= L3 F 115 117 123 p3536
    have v12725:= L3 F 115 119 123 p3546
    have v1036:= L3 F 83 115 123 p3556
    have v4864:= L3 F 51 115 123 p3557
    have v1432:= L7 F 50 82 115 116 118 122 370 (fun u0 u1 u2 u3 u4 u5 u6 => p3569 u0 u1 u2 u3 u4 u5 h121 u6)
    have v12963:= L2 F 329 371 p3596
    have v12961:= L2 F 353 371 p3602
    have v1014:= L4 F 85 115 117 121 p3609
    have v5978:= L4 F 53 115 117 121 p3610
    have v12753:= L4 F 85 115 117 125 p3613
    have v572:= L4 F 53 115 117 125 p3614
    have v835:= L4 F 53 85 115 117 p3619
    have v299:= L4 F 85 117 121 125 p3623
    have v561:= L4 F 53 117 121 125 p3624
    have v15693:= L4 F 53 85 117 121 p3629
    have v10844:= L4 F 85 101 117 125 p3632
    have v670:= L4 F 53 101 117 125 p3633
    have v319:= L4 F 53 85 117 125 p3635
    have v160:= L4 F 85 117 125 245 p3636
    have v3725:= L4 F 53 117 125 245 p3637
    have v5588:= L4 F 53 85 117 245 p3641
    have v8780:= L8 F 52 84 100 114 117 120 244 372 p3644
    have v1075:= L3 F 117 121 245 (fun u0 u1 u2 => p3650 u0 u1 u2 h124)
    have v8797:= L2 F 259 373 p3652
    have v9746:= L2 F 355 373 p3676
    have v805:= L4 F 87 115 119 121 p3682
    have v445:= L4 F 55 87 119 121 p3692
    have v7250:= L4 F 55 119 121 247 p3694
    have v367:= L4 F 55 87 115 119 p3702
    have v1111:= L4 F 55 87 103 119 p3711
    have v778:= L4 F 55 87 119 247 p3714
    have v842:= L3 F 89 117 121 (fun u0 u1 u2 => p3777 u0 u1 u2 h124)
    have v4060:= L3 F 89 105 121 (fun u0 u1 u2 => p3786 u0 u1 u2 h124)
    have v1166:= L3 F 57 105 121 (fun u0 u1 u2 => p3787 u0 u1 u2 h124)
    have v289:= L8 F 56 88 104 116 118 121 128 376 p3795
    have v1502:= L2 F 281 377 p3802
    have v763:= L2 F 329 377 p3814
    have v13166:= L2 F 343 377 p3818
    have v557:= L2 F 353 377 p3820
    have v664:= L2 F 369 377 p3824
    have v7044:= L4 F 115 123 125 127 p3826
    have v7042:= L4 F 107 123 125 127 p3827
    have v7040:= L4 F 91 123 125 127 p3828
    have v7038:= L4 F 59 123 125 127 p3829
    have v872:= L4 F 115 123 125 251 p3834
    have v3633:= L4 F 91 123 125 251 p3839
    have v1082:= L8 F 58 90 106 114 123 126 250 378 p3861
    have v3566:= L8 F 58 90 106 123 124 126 250 378 p3863
    have v12974:= L2 F 259 379 p3871
    have v3187:= L2 F 283 379 p3877
    have v14076:= L2 F 339 379 p3891
    have v1185:= L4 F 61 109 125 253 p3934
    have v43:= L8 F 60 92 108 116 125 128 252 380 p3936
    have v341:= L8 F 60 92 108 122 125 128 252 380 p3938
    have v716:= L8 F 60 92 116 122 125 128 252 380 p3939
    have v1272:= L8 F 60 108 116 122 125 128 252 380 p3940
    have v2407:= L8 F 92 108 116 122 125 128 252 380 p3941
    have v615:= L2 F 281 381 p3949
    have v531:= L2 F 321 381 p3959
    have v713:= L2 F 329 381 p3961
    have v10612:= L2 F 343 381 p3965
    have v118:= L2 F 353 381 p3967
    have v84:= L2 F 369 381 p3971
    have v1093:= L3 F 111 123 127 (fun u0 u1 u2 => p3995 u0 u1 u2 h127)
    have v3609:= L3 F 95 123 127 (fun u0 u1 u2 => p3997 u0 u1 u2 h127)
    have v16730:= L3 F 63 123 127 (fun u0 u1 u2 => p3998 u0 u1 u2 h127)
    have v1165:= L3 F 63 111 127 (fun u0 u1 u2 => p4007 u0 u1 u2 h127)
    have v8234:= L3 F 125 127 129 (fun u0 u1 u2 => p4049 h56 u0 u1 u2)
    have v13793:= L3 F 125 127 129 (fun u0 u1 u2 => p4051 h32 u0 u1 u2)
    have v312:= L2 F 127 129 (fun u0 u1 => p4058 h32 h56 u0 u1)
    have v13171:= L3 F 121 125 129 (fun u0 u1 u2 => p4063 h56 u0 u1 u2)
    have v1248:= L3 F 121 125 129 (fun u0 u1 u2 => p4065 h32 u0 u1 u2)
    have v14906:= L3 F 97 125 129 (fun u0 u1 u2 => p4067 u0 h56 u1 u2)
    have v19:= L2 F 125 129 (fun u0 u1 => p4068 h32 h56 u0 u1)
    have v193:= L2 F 121 129 (fun u0 u1 => p4074 h32 h56 u0 u1)
    have v23:= L2 F 97 129 (fun u0 u1 => p4079 h32 u0 h56 u1)
    have v75:= L3 F 137 153 169 p4307
    have v328:= L3 F 137 153 201 p4308
    have v235:= L3 F 137 169 201 p4310
    have v890:= L3 F 141 157 173 p4401
    have v735:= L3 F 141 157 205 p4402
    have v113:= L3 F 141 173 205 p4404
    have v1478:= L5 F 12 141 156 172 204 (fun u0 u1 u2 u3 u4 => p4418 u0 h66 h69 u1 u2 u3 u4)
    have v376:= L3 F 143 159 175 p4439
    have v433:= L3 F 143 159 207 p4440
    have v547:= L3 F 143 175 207 p4442
    have v16770:= L5 F 14 143 158 174 206 (fun u0 u1 u2 u3 u4 => p4465 u0 h67 h69 u1 u2 u3 u4)
    have v210:= L2 F 141 143 p4482
    have v161:= L2 F 137 143 p4486
    have v224:= L2 F 143 161 p4489
    have v844:= L2 F 143 177 p4491
    have v99:= L2 F 143 209 p4492
    have v154:= L2 F 137 141 p4496
    have v253:= L2 F 141 161 p4499
    have v412:= L2 F 141 177 p4501
    have v93:= L2 F 141 209 p4502
    have v422:= L2 F 137 161 p4505
    have v694:= L2 F 137 177 p4507
    have v79:= L2 F 137 209 p4508
    have v591:= L2 F 161 177 p4510
    have v124:= L2 F 161 209 p4511
    have v174:= L2 F 177 209 p4512
    have v7990:= L6 F 136 140 142 160 176 208 p4519
    have v583:= L4 F 149 153 157 213 p4592
    have v898:= L4 F 149 153 181 213 p4597
    have v1084:= L4 F 21 149 153 181 p4598
    have v448:= L4 F 21 149 153 213 p4599
    have v15065:= L4 F 149 157 181 213 p4603
    have v1250:= L4 F 21 149 181 213 p4609
    have v450:= L5 F 20 149 156 180 212 (fun u0 u1 u2 u3 u4 => p4611 u0 h66 h73 u1 u2 u3 u4)
    have v1231:= L5 F 20 149 152 180 212 (fun u0 u1 u2 u3 u4 => p4612 u0 h66 h73 u1 u2 u3 u4)
    have v14856:= L5 F 20 149 152 156 212 (fun u0 u1 u2 u3 u4 => p4614 u0 h66 h73 u1 u2 u3 u4)
    have v611:= L5 F 20 149 152 156 180 (fun u0 u1 u2 u3 u4 => p4615 u0 h66 h73 u1 u2 u3 u4)
    have v16973:= L4 F 149 153 213 217 p4619
    have v1241:= L4 F 149 181 213 245 p4622
    have v705:= L4 F 151 153 159 183 p4629
    have v592:= L4 F 151 153 159 215 p4630
    have v818:= L4 F 151 153 183 215 p4635
    have v16921:= L4 F 23 151 153 183 p4636
    have v3821:= L4 F 23 151 153 215 p4637
    have v1216:= L4 F 23 151 183 215 p4657
    have v157:= L5 F 22 151 158 182 214 (fun u0 u1 u2 u3 u4 => p4658 u0 h67 h73 u1 u2 u3 u4)
    have v11144:= L5 F 22 151 152 182 214 (fun u0 u1 u2 u3 u4 => p4660 u0 h67 h73 u1 u2 u3 u4)
    have v10442:= L5 F 22 151 152 158 214 (fun u0 u1 u2 u3 u4 => p4662 u0 h67 h73 u1 u2 u3 u4)
    have v895:= L5 F 22 151 152 158 182 (fun u0 u1 u2 u3 u4 => p4663 u0 h67 h73 u1 u2 u3 u4)
    have v14917:= L4 F 151 153 183 185 p4666
    have v904:= L4 F 25 149 151 153 p4675
    have v13995:= L4 F 25 137 151 153 p4682
    have v8520:= L4 F 25 151 153 185 p4684
    have v16510:= L4 F 25 149 153 185 p4694
    have v90:= L7 F 24 136 148 153 160 184 216 p4706
    have v60:= L7 F 24 136 150 153 160 184 216 p4707
    have v834:= L7 F 24 136 148 150 153 160 216 p4710
    have v785:= L7 F 24 136 148 150 153 160 184 p4711
    have v589:= L7 F 136 148 150 153 160 184 216 p4712
    have v662:= L3 F 153 185 217 (fun u0 u1 u2 => p4715 u0 u1 u2 h124)
    have v590:= L2 F 157 159 p4720
    have v3717:= L2 F 157 219 p4730
    have v690:= L2 F 159 187 p4739
    have v854:= L2 F 159 219 p4740
    have v1066:= L2 F 187 219 p4750
    have v50:= L4 F 156 158 186 218 (fun u0 u1 u2 u3 => p4757 h69 h73 u0 u1 u2 u3)
    have v612:= L3 F 141 149 157 p4769
    have v922:= L3 F 149 157 189 p4770
    have v404:= L3 F 149 157 221 p4771
    have v501:= L3 F 157 189 221 p4776
    have v887:= L7 F 28 140 148 157 160 188 220 p4799
    have v1297:= L3 F 143 151 159 p4824
    have v696:= L3 F 151 159 191 p4825
    have v402:= L3 F 151 159 223 p4826
    have v7178:= L3 F 159 191 223 p4831
    have v580:= L7 F 30 142 150 159 160 190 222 p4845
    have v1158:= L3 F 153 159 161 p4859
    have v1232:= L3 F 159 161 193 p4863
    have v731:= L3 F 159 161 225 p4864
    have v1842:= L3 F 153 157 161 p4869
    have v888:= L3 F 157 161 193 p4873
    have v449:= L3 F 157 161 225 p4874
    have v150:= L3 F 153 161 193 p4879
    have v62:= L3 F 153 161 225 p4880
    have v29:= L3 F 161 193 225 p4885
    have v100:= L4 F 165 169 173 181 p4964
    have v709:= L4 F 37 165 169 173 p4967
    have v601:= L4 F 37 165 169 181 p4970
    have v498:= L4 F 37 165 173 181 p4976
    have v6974:= L4 F 36 165 172 180 (fun u0 u1 u2 u3 => p4985 u0 h66 h81 u1 u2 u3 h114)
    have v14934:= L4 F 36 165 168 180 (fun u0 u1 u2 u3 => p4986 u0 h66 h81 u1 u2 u3 h114)
    have v12274:= L4 F 165 173 181 189 p4994
    have v138:= L4 F 167 169 175 183 p5002
    have v5407:= L4 F 39 167 169 175 p5005
    have v6560:= L4 F 39 167 169 183 p5008
    have v518:= L4 F 39 167 175 183 p5024
    have v11334:= L4 F 38 167 174 182 (fun u0 u1 u2 u3 => p5032 u0 h67 h81 u1 u2 u3 h115)
    have v1153:= L4 F 38 167 168 182 (fun u0 u1 u2 u3 => p5034 u0 h67 h81 u1 u2 u3 h115)
    have v1669:= L4 F 38 167 168 174 (fun u0 u1 u2 u3 => p5035 u0 h67 h81 u1 u2 u3 h115)
    have v1503:= L4 F 165 167 169 233 p5048
    have v6416:= L4 F 41 165 167 169 p5049
    have v10742:= L4 F 41 137 169 233 p5079
    have v190:= L7 F 40 136 164 169 176 184 232 p5080
    have v77:= L7 F 40 136 166 169 176 184 232 p5081
    have v2728:= L7 F 40 136 164 166 169 184 232 p5082
    have v596:= L7 F 40 164 166 169 176 184 232 p5084
    have v455:= L7 F 40 136 164 166 169 176 184 p5085
    have v407:= L4 F 171 173 175 187 p5091
    have v797:= L4 F 42 171 174 186 (fun u0 u1 u2 u3 => p5125 u0 h69 h81 u1 u2 u3 h117)
    have v1121:= L4 F 165 171 173 189 p5143
    have v9586:= L4 F 45 173 177 237 p5162
    have v169:= L7 F 44 140 164 173 176 188 236 p5173
    have v394:= L7 F 44 140 170 173 176 188 236 p5175
    have v7119:= L7 F 44 140 164 170 173 176 236 p5176
    have v874:= L7 F 44 140 164 170 173 176 188 p5178
    have v850:= L4 F 167 171 175 239 p5200
    have v197:= L7 F 46 142 166 175 176 190 238 p5219
    have v695:= L7 F 46 142 170 175 176 190 238 p5220
    have v15654:= L7 F 46 142 166 170 175 176 190 p5223
    have v457:= L3 F 173 175 177 p5230
    have v564:= L3 F 169 175 177 p5234
    have v610:= L3 F 175 177 193 p5237
    have v202:= L3 F 169 173 177 p5244
    have v231:= L3 F 173 177 193 p5247
    have v279:= L3 F 169 177 193 p5253
    have v417:= L4 F 179 181 183 187 p5271
    have v864:= L4 F 50 179 182 186 (fun u0 u1 u2 u3 => p5306 u0 h73 h81 u1 u2 u3 h121)
    have v9958:= L4 F 50 179 180 186 (fun u0 u1 u2 u3 => p5307 u0 h73 h81 u1 u2 u3 h121)
    have v1053:= L4 F 50 179 180 182 (fun u0 u1 u2 u3 => p5308 u0 h73 h81 u1 u2 u3 h121)
    have v10907:= L4 F 179 181 189 245 p5326
    have v10840:= L4 F 149 165 181 189 p5344
    have v1387:= L4 F 165 181 189 245 p5345
    have v1396:= L4 F 149 181 189 245 p5347
    have v511:= L4 F 149 165 181 245 p5350
    have v724:= L7 F 52 148 164 181 184 188 244 p5354
    have v868:= L7 F 52 148 178 181 184 188 244 p5357
    have v1242:= L7 F 52 164 178 181 184 188 244 p5358
    have v865:= L7 F 52 148 164 178 181 184 188 p5359
    have v4793:= L3 F 181 185 245 (fun u0 u1 u2 => p5362 u0 u1 u2 h124)
    have v7998:= L4 F 55 151 183 185 p5377
    have v1223:= L4 F 55 151 183 191 p5393
    have v7523:= L4 F 151 167 183 247 p5395
    have v565:= L4 F 55 151 167 183 p5396
    have v13325:= L4 F 55 167 183 247 p5397
    have v719:= L7 F 54 150 166 183 184 190 246 p5400
    have v718:= L7 F 54 150 178 183 184 190 246 p5402
    have v1002:= L7 F 54 166 178 183 184 190 246 p5403
    have v397:= L3 F 181 183 185 (fun u0 u1 u2 => p5412 u0 u1 u2 h124)
    have v321:= L3 F 183 185 193 (fun u0 u1 u2 => p5416 u0 u1 u2 h124)
    have v10793:= L4 F 153 169 183 185 p5418
    have v151:= L3 F 169 183 185 (fun u0 u1 u2 => p5419 u0 u1 u2 h124)
    have v162:= L3 F 153 183 185 (fun u0 u1 u2 => p5421 u0 u1 u2 h124)
    have v8737:= L3 F 57 183 185 (fun u0 u1 u2 => p5423 u0 u1 u2 h124)
    have v255:= L3 F 181 185 193 (fun u0 u1 u2 => p5426 u0 u1 u2 h124)
    have v335:= L3 F 169 181 185 (fun u0 u1 u2 => p5429 u0 u1 u2 h124)
    have v493:= L3 F 153 181 185 (fun u0 u1 u2 => p5431 u0 u1 u2 h124)
    have v722:= L4 F 153 169 185 193 p5434
    have v42:= L3 F 169 185 193 (fun u0 u1 u2 => p5435 u0 u1 u2 h124)
    have v132:= L3 F 153 185 193 (fun u0 u1 u2 => p5437 u0 u1 u2 h124)
    have v938:= L3 F 57 185 193 (fun u0 u1 u2 => p5439 u0 u1 u2 h124)
    have v131:= L3 F 153 169 185 (fun u0 u1 u2 => p5440 u0 u1 u2 h124)
    have v461:= L3 F 57 169 185 (fun u0 u1 u2 => p5442 u0 u1 u2 h124)
    have v918:= L3 F 57 153 185 (fun u0 u1 u2 => p5443 u0 u1 u2 h124)
    have v1479:= L3 F 179 187 189 p5458
    have v732:= L3 F 171 187 189 p5461
    have v1414:= L3 F 187 189 251 p5464
    have v4649:= L3 F 171 187 191 p5471
    have v1578:= L3 F 179 187 251 p5480
    have v1277:= L3 F 171 187 251 p5483
    have v12895:= L7 F 58 170 178 187 188 190 250 p5491
    have v729:= L4 F 181 187 189 193 p5497
    have v272:= L4 F 173 187 189 193 p5498
    have v707:= L4 F 187 189 193 253 p5500
    have v1210:= L4 F 61 187 189 193 p5501
    have v5161:= L4 F 181 187 189 253 p5504
    have v576:= L4 F 173 187 189 253 p5507
    have v1512:= L4 F 61 187 189 253 p5511
    have v629:= L4 F 173 181 189 193 p5512
    have v7009:= L4 F 157 181 189 193 p5513
    have v232:= L4 F 181 189 193 253 p5514
    have v7069:= L4 F 157 173 189 193 p5516
    have v179:= L4 F 173 189 193 253 p5517
    have v599:= L4 F 157 189 193 253 p5519
    have v361:= L4 F 173 181 189 253 p5523
    have v5679:= L4 F 61 181 189 253 p5527
    have v1362:= L4 F 157 173 189 253 p5528
    have v287:= L4 F 61 173 189 253 p5530
    have v14933:= L4 F 183 187 191 193 p5540
    have v1247:= L3 F 187 191 193 (fun u0 u1 u2 => p5543 u0 u1 u2 h127)
    have v14931:= L4 F 159 183 191 193 p5546
    have v126:= L3 F 183 191 193 (fun u0 u1 u2 => p5547 u0 u1 u2 h127)
    have v87:= L3 F 175 191 193 (fun u0 u1 u2 => p5550 u0 u1 u2 h127)
    have v893:= L3 F 159 191 193 (fun u0 u1 u2 => p5552 u0 u1 u2 h127)
    have v1276:= L3 F 63 191 193 (fun u0 u1 u2 => p5554 u0 u1 u2 h127)
    have v545:= L3 F 183 187 191 (fun u0 u1 u2 => p5557 u0 u1 u2 h127)
    have v440:= L3 F 175 187 191 (fun u0 u1 u2 => p5560 u0 u1 u2 h127)
    have v16594:= L3 F 63 187 191 (fun u0 u1 u2 => p5564 u0 u1 u2 h127)
    have v10005:= L4 F 159 175 183 191 p5565
    have v332:= L3 F 175 183 191 (fun u0 u1 u2 => p5566 u0 u1 u2 h127)
    have v9960:= L4 F 63 159 183 191 p5569
    have v471:= L3 F 63 183 191 (fun u0 u1 u2 => p5570 u0 u1 u2 h127)
    have v1369:= L3 F 159 175 191 (fun u0 u1 u2 => p5571 u0 u1 u2 h127)
    have v331:= L3 F 63 175 191 (fun u0 u1 u2 => p5573 u0 u1 u2 h127)
    have v398:= L3 F 189 191 193 (fun u0 u1 u2 => p5587 h32 u0 u1 u2)
    have v1403:= L3 F 161 191 193 (fun u0 u1 u2 => p5596 h32 u0 u1 u2)
    have v14299:= L3 F 185 189 193 (fun u0 u1 u2 => p5601 h32 u0 u1 u2)
    have v8036:= L3 F 161 189 193 (fun u0 u1 u2 => p5606 h32 u0 u1 u2)
    have v13021:= L3 F 177 185 193 (fun u0 u1 u2 => p5610 h32 u0 u1 u2)
    have v21:= L7 F 160 176 184 188 190 193 256 p5624
    have v1927:= L4 F 73 201 209 217 p5800
    have v1797:= L4 F 73 201 209 233 p5802
    have v799:= L4 F 73 201 217 233 p5805
    have v8991:= L5 F 72 136 201 216 232 (fun u0 u1 u2 u3 u4 => p5810 u0 u1 h98 h99 u2 u3 u4)
    have v877:= L5 F 72 136 201 208 232 (fun u0 u1 u2 u3 u4 => p5811 u0 u1 h98 h99 u2 u3 u4)
    have v252:= L5 F 72 136 201 208 216 (fun u0 u1 u2 u3 u4 => p5812 u0 u1 h98 h99 u2 u3 u4)
    have v1308:= L5 F 72 201 208 216 232 (fun u0 u1 u2 u3 u4 => p5813 u0 h98 h99 u1 u2 u3 u4)
    have v546:= L5 F 136 201 208 216 232 (fun u0 u1 u2 u3 u4 => p5814 u0 h98 h99 u1 u2 u3 u4)
    have v555:= L3 F 201 217 233 (fun u0 u1 u2 => p5817 u0 u1 u2 h124)
    have v2399:= L4 F 77 205 209 221 p5887
    have v5174:= L5 F 76 140 205 220 236 (fun u0 u1 u2 u3 u4 => p5902 u0 u1 h98 h101 u2 u3 u4)
    have v176:= L5 F 76 140 205 208 236 (fun u0 u1 u2 u3 u4 => p5904 u0 u1 h98 h101 u2 u3 u4)
    have v181:= L5 F 76 140 205 208 220 (fun u0 u1 u2 u3 u4 => p5905 u0 u1 h98 h101 u2 u3 u4)
    have v1122:= L5 F 76 205 208 220 236 (fun u0 u1 u2 u3 u4 => p5906 u0 h98 h101 u1 u2 u3 u4)
    have v1051:= L5 F 140 205 208 220 236 (fun u0 u1 u2 u3 u4 => p5907 u0 h98 h101 u1 u2 u3 u4)
    have v1493:= L4 F 205 221 237 253 p5910
    have v1368:= L5 F 78 142 207 222 238 (fun u0 u1 u2 u3 u4 => p5946 u0 u1 h99 h101 u2 u3 u4)
    have v303:= L5 F 78 142 207 208 238 (fun u0 u1 u2 u3 u4 => p5949 u0 u1 h99 h101 u2 u3 u4)
    have v323:= L5 F 78 142 207 208 222 (fun u0 u1 u2 u3 u4 => p5950 u0 u1 h99 h101 u2 u3 u4)
    have v10457:= L5 F 78 207 208 222 238 (fun u0 u1 u2 u3 u4 => p5951 u0 h99 h101 u1 u2 u3 u4)
    have v1187:= L5 F 142 207 208 222 238 (fun u0 u1 u2 u3 u4 => p5952 u0 h99 h101 u1 u2 u3 u4)
    have v14921:= L3 F 207 223 239 (fun u0 u1 u2 => p5955 u0 u1 u2 h127)
    have v266:= L3 F 205 207 209 p5959
    have v212:= L3 F 201 207 209 p5963
    have v106:= L3 F 207 209 225 p5966
    have v186:= L3 F 201 205 209 p5973
    have v83:= L3 F 205 209 225 p5976
    have v85:= L3 F 201 209 225 p5982
    have v2401:= L6 F 80 200 204 206 209 224 (fun u0 u1 u2 u3 u4 u5 => p5996 u0 u1 u2 u3 u4 u5 h120)
    have v725:= L4 F 149 213 217 221 p6064
    have v375:= L4 F 85 213 217 221 p6065
    have v7109:= L4 F 149 213 217 245 p6069
    have v403:= L4 F 149 213 221 245 p6075
    have v684:= L4 F 85 213 221 245 p6076
    have v669:= L4 F 85 149 213 221 p6077
    have v853:= L4 F 85 149 213 245 p6081
    have v425:= L5 F 84 148 213 220 244 (fun u0 u1 u2 u3 u4 => p6083 u0 u1 h98 h105 u2 u3 u4)
    have v95:= L5 F 84 148 213 216 244 (fun u0 u1 u2 u3 u4 => p6084 u0 u1 h98 h105 u2 u3 u4)
    have v175:= L5 F 84 148 213 216 220 (fun u0 u1 u2 u3 u4 => p6086 u0 u1 h98 h105 u2 u3 u4)
    have v135:= L5 F 84 213 216 220 244 (fun u0 u1 u2 u3 u4 => p6087 u0 h98 h105 u1 u2 u3 u4)
    have v244:= L3 F 213 217 245 (fun u0 u1 u2 => p6090 u0 u1 u2 h124)
    have v12312:= L4 F 87 151 215 217 p6106
    have v2426:= L4 F 87 151 215 223 p6122
    have v2772:= L4 F 87 151 215 247 p6126
    have v883:= L5 F 86 150 215 222 246 (fun u0 u1 u2 u3 u4 => p6127 u0 u1 h99 h105 u2 u3 u4)
    have v338:= L5 F 86 150 215 216 246 (fun u0 u1 u2 u3 u4 => p6129 u0 u1 h99 h105 u2 u3 u4)
    have v1243:= L5 F 86 150 215 216 222 (fun u0 u1 u2 u3 u4 => p6131 u0 u1 h99 h105 u2 u3 u4)
    have v185:= L5 F 86 215 216 222 246 (fun u0 u1 u2 u3 u4 => p6132 u0 h99 h105 u1 u2 u3 u4)
    have v477:= L5 F 150 215 216 222 246 (fun u0 u1 u2 u3 u4 => p6133 u0 h99 h105 u1 u2 u3 u4)
    have v946:= L3 F 215 217 247 (fun u0 u1 u2 => p6135 u0 u1 u2 h124)
    have v13359:= L3 F 215 223 247 (fun u0 u1 u2 => p6136 u0 u1 u2 h127)
    have v180:= L4 F 213 215 217 225 p6137
    have v11716:= L4 F 201 213 215 217 p6138
    have v91:= L3 F 213 215 217 (fun u0 u1 u2 => p6139 u0 u1 u2 h124)
    have v195:= L3 F 215 217 225 (fun u0 u1 u2 => p6143 u0 u1 u2 h124)
    have v236:= L3 F 201 215 217 (fun u0 u1 u2 => p6146 u0 u1 u2 h124)
    have v248:= L3 F 153 215 217 (fun u0 u1 u2 => p6149 u0 u1 u2 h124)
    have v1407:= L4 F 201 213 217 225 p6152
    have v88:= L3 F 213 217 225 (fun u0 u1 u2 => p6153 u0 u1 u2 h124)
    have v166:= L4 F 153 213 217 225 p6154
    have v262:= L3 F 201 213 217 (fun u0 u1 u2 => p6156 u0 u1 u2 h124)
    have v96:= L3 F 153 213 217 (fun u0 u1 u2 => p6159 u0 u1 u2 h124)
    have v350:= L3 F 89 213 217 (fun u0 u1 u2 => p6160 u0 u1 u2 h124)
    have v76:= L3 F 201 217 225 (fun u0 u1 u2 => p6162 u0 u1 u2 h124)
    have v6534:= L4 F 153 201 217 225 p6163
    have v55:= L3 F 153 217 225 (fun u0 u1 u2 => p6165 u0 u1 u2 h124)
    have v622:= L3 F 89 217 225 (fun u0 u1 u2 => p6166 u0 u1 u2 h124)
    have v198:= L3 F 153 201 217 (fun u0 u1 u2 => p6168 u0 u1 u2 h124)
    have v8514:= L3 F 89 201 217 (fun u0 u1 u2 => p6169 u0 u1 u2 h124)
    have v954:= L7 F 88 152 200 212 214 217 224 p6176
    have v282:= L3 F 219 221 223 p6183
    have v423:= L3 F 219 221 251 p6192
    have v11596:= L3 F 219 223 251 p6202
    have v16355:= L5 F 90 219 220 222 250 (fun u0 u1 u2 u3 u4 => p6220 u0 h101 h105 u1 u2 u3 u4)
    have v316:= L4 F 213 219 221 225 p6225
    have v358:= L4 F 205 219 221 225 p6226
    have v520:= L4 F 219 221 225 253 p6227
    have v856:= L4 F 205 213 219 221 p6230
    have v467:= L4 F 213 219 221 253 p6231
    have v396:= L4 F 205 219 221 253 p6234
    have v110:= L4 F 205 213 221 225 p6240
    have v114:= L4 F 213 221 225 253 p6241
    have v256:= L4 F 157 213 221 225 p6242
    have v269:= L4 F 93 213 221 225 p6243
    have v219:= L4 F 205 221 225 253 p6244
    have v357:= L4 F 157 205 221 225 p6245
    have v342:= L4 F 157 221 225 253 p6247
    have v306:= L4 F 93 221 225 253 p6248
    have v347:= L4 F 205 213 221 253 p6250
    have v1147:= L4 F 157 205 213 221 p6251
    have v7182:= L4 F 93 205 213 221 p6252
    have v416:= L4 F 157 213 221 253 p6253
    have v7400:= L4 F 93 213 221 253 p6254
    have v333:= L4 F 157 205 221 253 p6256
    have v674:= L4 F 93 205 221 253 p6257
    have v6729:= L7 F 92 156 204 212 221 224 252 p6260
    have v703:= L7 F 92 156 204 218 221 224 252 p6262
    have v823:= L7 F 92 156 212 218 221 224 252 p6263
    have v3716:= L7 F 92 204 212 218 221 224 252 p6265
    have v290:= L3 F 219 223 225 (fun u0 u1 u2 => p6270 u0 u1 u2 h127)
    have v128:= L3 F 215 223 225 (fun u0 u1 u2 => p6274 u0 u1 u2 h127)
    have v7224:= L4 F 159 215 223 225 p6275
    have v66:= L3 F 207 223 225 (fun u0 u1 u2 => p6277 u0 u1 u2 h127)
    have v16214:= L4 F 159 207 223 225 p6278
    have v63:= L3 F 159 223 225 (fun u0 u1 u2 => p6280 u0 u1 u2 h127)
    have v201:= L3 F 95 223 225 (fun u0 u1 u2 => p6281 u0 u1 u2 h127)
    have v552:= L3 F 215 219 223 (fun u0 u1 u2 => p6284 u0 u1 u2 h127)
    have v910:= L3 F 207 219 223 (fun u0 u1 u2 => p6287 u0 u1 u2 h127)
    have v442:= L3 F 207 215 223 (fun u0 u1 u2 => p6293 u0 u1 u2 h127)
    have v791:= L3 F 159 215 223 (fun u0 u1 u2 => p6296 u0 u1 u2 h127)
    have v602:= L3 F 95 215 223 (fun u0 u1 u2 => p6297 u0 u1 u2 h127)
    have v400:= L3 F 159 207 223 (fun u0 u1 u2 => p6299 u0 u1 u2 h127)
    have v812:= L3 F 95 207 223 (fun u0 u1 u2 => p6300 u0 u1 u2 h127)
    have v2683:= L7 F 94 158 206 214 218 223 224 p6307
    have v937:= L4 F 217 221 223 225 p6311
    have v15681:= L4 F 209 221 223 225 p6312
    have v16034:= L4 F 221 223 225 257 p6313
    have v485:= L4 F 97 221 223 225 p6315
    have v1411:= L4 F 97 217 223 225 p6319
    have v936:= L4 F 209 217 221 225 p6326
    have v758:= L4 F 97 217 221 225 p6329
    have v13417:= L4 F 209 221 225 257 p6330
    have v459:= L4 F 97 209 221 225 p6332
    have v1267:= L4 F 97 221 225 257 p6334
    have v9236:= L4 F 97 161 221 225 p6335
    have v12168:= L4 F 97 209 217 225 p6338
    have v78:= L7 F 96 160 208 216 220 225 256 p6346
    have v44:= L7 F 96 160 208 216 222 225 256 p6347
    have v318:= L7 F 96 160 208 220 222 225 256 p6348
    have v346:= L7 F 96 160 216 220 222 225 256 p6349
    have v1239:= L7 F 96 208 216 220 222 225 256 p6351
    have v317:= L7 F 160 208 216 220 222 225 256 p6352
    have v134:= L3 F 169 201 233 (fun u0 u1 u2 => p6522 u0 u1 u2 h124)
    have v420:= L3 F 105 201 233 (fun u0 u1 u2 => p6523 u0 u1 u2 h124)
    have v240:= L3 F 105 169 233 (fun u0 u1 u2 => p6524 u0 u1 u2 h124)
    have v258:= L4 F 104 168 200 233 (fun u0 u1 u2 u3 => p6529 u0 u1 u2 h114 h115 u3 h120)
    have v659:= L4 F 173 205 237 253 p6610
    have v14809:= L4 F 109 205 237 253 p6611
    have v14807:= L4 F 109 173 237 253 p6612
    have v1477:= L5 F 108 172 204 237 252 (fun u0 u1 u2 u3 u4 => p6615 u0 u1 u2 h114 h117 u3 u4)
    have v14799:= L4 F 108 172 204 237 (fun u0 u1 u2 u3 => p6617 u0 u1 u2 h114 h117 u3 h120)
    have v230:= L4 F 108 172 237 252 (fun u0 u1 u2 u3 => p6618 u0 u1 h114 h117 u2 h120 u3)
    have v1238:= L4 F 108 204 237 252 (fun u0 u1 u2 u3 => p6619 u0 u1 h114 h117 u2 h120 u3)
    have v324:= L3 F 175 207 239 (fun u0 u1 u2 => p6653 u0 u1 u2 h127)
    have v196:= L3 F 111 207 239 (fun u0 u1 u2 => p6654 u0 u1 u2 h127)
    have v378:= L3 F 111 175 239 (fun u0 u1 u2 => p6655 u0 u1 u2 h127)
    have v10007:= L4 F 111 175 207 239 p6656
    have v6106:= L4 F 110 174 206 239 (fun u0 u1 u2 u3 => p6660 u0 u1 u2 h115 h117 u3 h120)
    have v71:= L3 F 213 245 253 (fun u0 u1 u2 => p6768 u0 u1 h124 u2)
    have v98:= L3 F 181 245 253 (fun u0 u1 u2 => p6769 u0 u1 h124 u2)
    have v349:= L3 F 117 245 253 (fun u0 u1 u2 => p6770 u0 u1 h124 u2)
    have v188:= L3 F 181 213 245 (fun u0 u1 u2 => p6774 u0 u1 u2 h124)
    have v149:= L3 F 117 213 245 (fun u0 u1 u2 => p6775 u0 u1 u2 h124)
    have v6755:= L3 F 117 181 245 (fun u0 u1 u2 => p6776 u0 u1 u2 h124)
    have v314:= L5 F 116 180 212 245 252 (fun u0 u1 u2 u3 u4 => p6788 u0 u1 u2 h114 h121 u3 u4)
    have v32:= L2 F 215 247 (fun u0 u1 => p6801 u0 u1 h124 h127)
    have v30:= L2 F 183 247 (fun u0 u1 => p6802 u0 u1 h124 h127)
    have v215:= L2 F 119 247 (fun u0 u1 => p6803 u0 u1 h124 h127)
    have v685:= L3 F 183 215 247 (fun u0 u1 u2 => p6807 u0 u1 u2 h124)
    have v9280:= L2 F 247 257 (fun u0 u1 => p6837 u0 h124 h127 u1)
    have v816:= L3 F 233 245 247 (fun u0 u1 u2 => p6839 u0 u1 u2 h124)
    have v1279:= L3 F 185 245 247 (fun u0 u1 u2 => p6841 u0 u1 u2 h124)
    have v903:= L3 F 121 245 247 (fun u0 u1 u2 => p6842 u0 u1 u2 h124)
    have v1315:= L3 F 217 233 247 (fun u0 u1 u2 => p6847 u0 u1 u2 h124)
    have v14753:= L3 F 121 233 247 (fun u0 u1 u2 => p6849 u0 u1 u2 h124)
    have v4657:= L3 F 185 217 247 (fun u0 u1 u2 => p6850 u0 u1 u2 h124)
    have v1415:= L3 F 121 217 247 (fun u0 u1 u2 => p6851 u0 u1 u2 h124)
    have v1309:= L3 F 233 245 257 (fun u0 u1 u2 => p6853 u0 u1 h124 u2)
    have v814:= L3 F 121 245 257 (fun u0 u1 u2 => p6856 u0 u1 h124 u2)
    have v1228:= L3 F 217 233 245 (fun u0 u1 u2 => p6857 u0 u1 u2 h124)
    have v802:= L3 F 185 233 245 (fun u0 u1 u2 => p6858 u0 u1 u2 h124)
    have v540:= L3 F 121 233 245 (fun u0 u1 u2 => p6859 u0 u1 u2 h124)
    have v1286:= L3 F 185 217 245 (fun u0 u1 u2 => p6860 u0 u1 u2 h124)
    have v673:= L3 F 121 217 245 (fun u0 u1 u2 => p6861 u0 u1 u2 h124)
    have v1217:= L3 F 185 217 233 (fun u0 u1 u2 => p6869 u0 u1 u2 h124)
    have v14755:= L3 F 121 217 233 (fun u0 u1 u2 => p6870 u0 u1 u2 h124)
    have v1418:= L3 F 121 185 233 (fun u0 u1 u2 => p6871 u0 u1 u2 h124)
    have v1416:= L3 F 121 185 217 (fun u0 u1 u2 => p6872 u0 u1 u2 h124)
    have v94:= L6 F 120 184 216 232 244 256 (fun u0 u1 u2 u3 u4 u5 => p6873 u0 u1 u2 u3 u4 h124 u5)
    have v74:= L6 F 120 184 216 232 246 256 (fun u0 u1 u2 u3 u4 u5 => p6874 u0 u1 u2 u3 u4 h124 u5)
    have v906:= L6 F 120 184 216 232 244 246 (fun u0 u1 u2 u3 u4 u5 => p6875 u0 u1 u2 u3 u4 u5 h124)
    have v129:= L6 F 120 184 216 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6876 u0 u1 u2 u3 u4 h124 u5)
    have v163:= L6 F 120 184 232 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6877 u0 u1 u2 u3 u4 h124 u5)
    have v9482:= L6 F 120 216 232 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6878 u0 u1 u2 u3 u4 h124 u5)
    have v1793:= L6 F 184 216 232 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6879 u0 u1 u2 u3 u4 h124 u5)
    have v366:= L3 F 219 251 253 (fun u0 u1 u2 => p6882 u0 u1 u2 h127)
    have v189:= L3 F 187 251 253 (fun u0 u1 u2 => p6883 u0 u1 u2 h127)
    have v3575:= L3 F 123 251 253 (fun u0 u1 u2 => p6884 u0 u1 u2 h127)
    have v1083:= L3 F 123 187 251 (fun u0 u1 u2 => p6904 u0 u1 u2 h127)
    have v613:= L5 F 122 186 218 251 252 (fun u0 u1 u2 u3 u4 => p6916 u0 u1 u2 h117 h121 u3 u4)
    have v9590:= L3 F 251 253 257 (fun u0 u1 u2 => p6922 u0 u1 h127 u2)
    have v1367:= L4 F 221 245 251 253 p6929
    have v5493:= L4 F 125 245 251 253 p6931
    have v8644:= L4 F 189 237 251 253 p6933
    have v616:= L4 F 189 221 251 253 p6935
    have v1316:= L4 F 189 221 253 257 p6945
    have v4510:= L4 F 221 237 245 253 p6948
    have v700:= L4 F 189 221 245 253 p6951
    have v1100:= L4 F 125 221 245 253 p6952
    have v13102:= L4 F 125 189 245 253 p6953
    have v13108:= L4 F 125 189 221 253 p6957
    have v208:= L7 F 124 188 220 236 244 253 256 p6958
    have v9589:= L7 F 124 188 220 236 244 250 253 p6959
    have v322:= L7 F 124 188 220 236 250 253 256 p6960
    have v515:= L7 F 124 188 220 244 250 253 256 p6961
    have v348:= L7 F 124 188 236 244 250 253 256 p6962
    have v1155:= L3 F 223 247 251 (fun u0 u1 u2 => p6981 u0 u1 u2 h127)
    have v886:= L3 F 191 223 251 (fun u0 u1 u2 => p6987 u0 u1 u2 h127)
    have v1129:= L3 F 223 239 247 (fun u0 u1 u2 => p6990 u0 u1 u2 h127)
    have v16369:= L3 F 191 239 247 (fun u0 u1 u2 => p6991 u0 u1 u2 h127)
    have v476:= L3 F 191 223 247 (fun u0 u1 u2 => p6993 u0 u1 u2 h127)
    have v3607:= L3 F 127 223 247 (fun u0 u1 u2 => p6994 u0 u1 u2 h127)
    have v8148:= L3 F 191 223 239 (fun u0 u1 u2 => p6996 u0 u1 u2 h127)
    have v6101:= L6 F 126 190 222 238 246 250 (fun u0 u1 u2 u3 u4 u5 => p7000 u0 u1 u2 u3 u4 u5 h127)
    have v214:= L6 F 126 190 222 238 246 256 (fun u0 u1 u2 u3 u4 u5 => p7001 u0 u1 u2 u3 u4 h127 u5)
    have v409:= L6 F 126 190 222 238 250 256 (fun u0 u1 u2 u3 u4 u5 => p7002 u0 u1 u2 u3 u4 h127 u5)
    have v432:= L6 F 126 190 222 246 250 256 (fun u0 u1 u2 u3 u4 u5 => p7003 u0 u1 u2 u3 u4 h127 u5)
    have v226:= L6 F 126 190 238 246 250 256 (fun u0 u1 u2 u3 u4 u5 => p7004 u0 u1 u2 u3 u4 h127 u5)
    have v65:= L2 F 253 257 (fun u0 u1 => p7007 h124 u0 h127 u1)
    have v12791:= L3 F 225 253 257 (fun u0 u1 u2 => p7009 u0 u1 h127 u2)
    have v45:= L3 F 193 253 257 (fun u0 u1 u2 => p7010 u0 u1 h127 u2)
    have v18:= L2 F 225 257 (fun u0 u1 => p7013 u0 h124 h127 u1)
    have v260:= L2 F 193 257 (fun u0 u1 => p7014 u0 h124 h127 u1)
    have v218:= L2 F 129 257 (fun u0 u1 => p7015 u0 h124 h127 u1)
    have v13065:= L3 F 193 225 257 (fun u0 u1 u2 => p7019 u0 u1 h127 u2)
    have v1324:= L3 F 193 253 257 (fun u0 u1 u2 => p7024 u0 h124 u1 u2)
    have v7007:= L4 F 193 225 253 257 p7029
    have v280:= L3 F 193 225 257 (fun u0 u1 u2 => p7035 u0 u1 h124 u2)
    have v8589:= L3 F 129 225 257 (fun u0 u1 u2 => p7036 u0 u1 h124 u2)
    have v10687:= L5 F 21 87 149 193 215 (fun u0 u1 u2 u3 u4 => p7618 u0 h32 u1 u2 u3 u4)
    have v944:= L5 F 21 97 149 193 225 (fun u0 u1 u2 u3 u4 => p7622 u0 h32 u1 u2 u3 u4)
    have v6576:= L5 F 21 73 121 149 201 (fun u0 u1 u2 u3 u4 => p7695 u0 u1 u2 u3 u4 h124)
    have v15436:= L6 F 21 77 97 149 205 225 p7727
    have v4588:= L5 F 21 97 121 149 225 (fun u0 u1 u2 u3 u4 => p7850 u0 u1 u2 u3 u4 h124)
    have v14403:= L5 F 23 97 151 193 225 (fun u0 u1 u2 u3 u4 => p8325 u0 h32 u1 u2 u3 u4)
    have v7208:= L5 F 23 87 121 151 215 (fun u0 u1 u2 u3 u4 => p8503 u0 u1 u2 u3 u4 h124)
    have v10717:= L5 F 25 41 153 169 193 (fun u0 u1 u2 u3 u4 => p8693 u0 u1 h32 u2 u3 u4)
    have v15590:= L6 F 25 55 73 153 183 201 p8879
    have v9612:= L6 F 25 61 87 153 189 215 p8938
    have v7424:= L5 F 25 73 153 193 201 (fun u0 u1 u2 u3 u4 => p8981 u0 h32 u1 u2 u3 u4)
    have v7435:= L5 F 25 87 153 193 215 (fun u0 u1 u2 u3 u4 => p8987 u0 h32 u1 u2 u3 u4)
    have v623:= L5 F 25 97 153 193 225 (fun u0 u1 u2 u3 u4 => p8991 u0 h32 u1 u2 u3 u4)
    have v8911:= L5 F 25 105 153 193 233 (fun u0 u1 u2 u3 u4 => p8992 u0 h32 u1 u2 u3 u4)
    have v13308:= L5 F 25 111 153 193 239 (fun u0 u1 u2 u3 u4 => p8994 u0 h32 u1 u2 u3 u4)
    have v618:= L4 F 25 121 153 193 (fun u0 u1 u2 u3 => p8998 u0 h32 u1 u2 u3 h124)
    have v15230:= L6 F 25 73 97 153 201 225 p9057
    have v7658:= L5 F 25 73 121 153 201 (fun u0 u1 u2 u3 u4 => p9064 u0 u1 u2 u3 u4 h124)
    have v8935:= L6 F 25 87 95 153 215 223 p9161
    have v1305:= L6 F 25 87 97 153 215 225 p9162
    have v1253:= L5 F 25 87 121 153 215 (fun u0 u1 u2 u3 u4 => p9169 u0 u1 u2 u3 u4 h124)
    have v8740:= L5 F 25 95 121 153 223 (fun u0 u1 u2 u3 u4 => p9208 u0 u1 u2 u3 u4 h124)
    have v15217:= L5 F 25 97 121 153 225 (fun u0 u1 u2 u3 u4 => p9219 u0 u1 u2 u3 u4 h124)
    have v10535:= L5 F 37 85 165 193 213 (fun u0 u1 u2 u3 u4 => p9616 u0 h32 u1 u2 u3 u4)
    have v12112:= L5 F 39 97 167 193 225 (fun u0 u1 u2 u3 u4 => p10216 u0 h32 u1 u2 u3 u4)
    have v3063:= L5 F 41 61 121 169 189 (fun u0 u1 u2 u3 u4 => p10735 u0 u1 u2 u3 u4 h124)
    have v3066:= L5 F 41 63 121 169 191 (fun u0 u1 u2 u3 u4 => p10760 u0 u1 u2 u3 u4 h124)
    have v1270:= L5 F 41 73 169 193 201 (fun u0 u1 u2 u3 u4 => p10767 u0 h32 u1 u2 u3 u4)
    have v10735:= L5 F 41 87 169 193 215 (fun u0 u1 u2 u3 u4 => p10773 u0 h32 u1 u2 u3 u4)
    have v1490:= L4 F 41 121 169 193 (fun u0 u1 u2 u3 => p10784 u0 h32 u1 u2 u3 h124)
    have v3110:= L5 F 41 121 125 169 253 (fun u0 u1 u2 u3 u4 => p11056 u0 u1 u2 u3 h124 u4)
    have v1905:= L5 F 43 73 121 171 201 (fun u0 u1 u2 u3 u4 => p11378 u0 u1 u2 u3 u4 h124)
    have v10208:= L6 F 43 77 111 171 205 239 p11413
    have v11400:= L5 F 45 97 173 193 225 (fun u0 u1 u2 u3 u4 => p11801 u0 h32 u1 u2 u3 u4)
    have v16814:= L5 F 45 73 121 173 201 (fun u0 u1 u2 u3 u4 => p11874 u0 u1 u2 u3 u4 h124)
    have v4222:= L5 F 47 97 175 193 225 (fun u0 u1 u2 u3 u4 => p12266 u0 h32 u1 u2 u3 u4)
    have v8977:= L5 F 55 87 183 193 215 (fun u0 u1 u2 u3 u4 => p13481 u0 h32 u1 u2 u3 u4)
    have v4244:= L5 F 55 97 183 193 225 (fun u0 u1 u2 u3 u4 => p13485 u0 h32 u1 u2 u3 u4)
    have v8152:= L4 F 55 121 183 193 (fun u0 u1 u2 u3 => p13492 u0 h32 u1 u2 u3 h124)
    have v9633:= L6 F 55 87 97 183 215 225 p13656
    have v7206:= L5 F 55 87 121 183 215 (fun u0 u1 u2 u3 u4 => p13663 u0 u1 u2 u3 u4 h124)
    have v11510:= L5 F 61 97 189 193 225 (fun u0 u1 u2 u3 u4 => p14161 u0 h32 u1 u2 u3 u4)
    have v12614:= L4 F 61 121 189 193 (fun u0 u1 u2 u3 => p14168 u0 h32 u1 u2 u3 h124)
    have v5453:= L6 F 61 73 97 189 201 225 p14227
    have v16424:= L5 F 61 97 121 189 225 (fun u0 u1 u2 u3 u4 => p14389 u0 u1 u2 u3 u4 h124)
    have v10550:= L5 F 73 85 193 201 213 (fun u0 u1 u2 u3 u4 => p14798 h32 u0 u1 u2 u3 u4)
    have v8289:= L5 F 73 87 193 201 215 (fun u0 u1 u2 u3 u4 => p14799 h32 u0 u1 u2 u3 u4)
    have v523:= L5 F 73 97 193 201 225 (fun u0 u1 u2 u3 u4 => p14803 h32 u0 u1 u2 u3 u4)
    have v488:= L4 F 73 121 193 201 (fun u0 u1 u2 u3 => p14810 h32 u0 u1 u2 u3 h124)
    have v13138:= L5 F 73 125 193 201 253 (fun u0 u1 u2 u3 u4 => p14812 h32 u0 u1 u2 u3 u4)
    have v1448:= L5 F 77 97 193 205 225 (fun u0 u1 u2 u3 u4 => p14842 h32 u0 u1 u2 u3 u4)
    have v626:= L5 F 85 97 193 213 225 (fun u0 u1 u2 u3 u4 => p14893 h32 u0 u1 u2 u3 u4)
    have v10564:= L5 F 85 105 193 213 233 (fun u0 u1 u2 u3 u4 => p14894 h32 u0 u1 u2 u3 u4)
    have v585:= L5 F 87 97 193 215 225 (fun u0 u1 u2 u3 u4 => p14908 h32 u0 u1 u2 u3 u4)
    have v897:= L4 F 87 121 193 215 (fun u0 u1 u2 u3 => p14915 h32 u0 u1 u2 u3 h124)
    have v957:= L4 F 93 121 193 221 (fun u0 u1 u2 u3 => p14942 h32 u0 u1 u2 u3 h124)
    have v1108:= L5 F 95 97 193 223 225 (fun u0 u1 u2 u3 u4 => p14947 h32 u0 u1 u2 u3 u4)
    have v482:= L5 F 97 105 193 225 233 (fun u0 u1 u2 u3 u4 => p14959 h32 u0 u1 u2 u3 u4)
    have v1447:= L5 F 97 109 193 225 237 (fun u0 u1 u2 u3 u4 => p14960 h32 u0 u1 u2 u3 u4)
    have v697:= L5 F 97 111 193 225 239 (fun u0 u1 u2 u3 u4 => p14961 h32 u0 u1 u2 u3 u4)
    have v428:= L4 F 97 121 193 225 (fun u0 u1 u2 u3 => p14965 h32 u0 u1 u2 u3 h124)
    have v13533:= L5 F 97 125 193 225 253 (fun u0 u1 u2 u3 u4 => p14967 h32 u0 u1 u2 u3 u4)
    have v12188:= L4 F 97 127 193 225 (fun u0 u1 u2 u3 => p14968 h32 u0 u1 u2 u3 h127)
    have v993:= L4 F 109 121 193 237 (fun u0 u1 u2 u3 => p14984 h32 u0 u1 u2 u3 h124)
    have v1255:= L4 F 111 121 193 239 (fun u0 u1 u2 u3 => p14992 h32 u0 u1 u2 u3 h124)
    have v900:= L4 F 121 123 193 251 (fun u0 u1 u2 u3 => p15015 h32 u0 u1 u2 h124 u3)
    have v1488:= L4 F 121 125 193 253 (fun u0 u1 u2 u3 => p15016 h32 u0 u1 u2 h124 u3)
    have v1417:= L3 F 121 127 193 (fun u0 u1 u2 => p15017 h32 u0 u1 u2 h124 h127)
    have v6578:= L5 F 73 85 121 201 213 (fun u0 u1 u2 u3 u4 => p15594 u0 u1 u2 u3 u4 h124)
    have v16434:= L5 F 73 97 121 201 225 (fun u0 u1 u2 u3 u4 => p15659 u0 u1 u2 u3 u4 h124)
    have v8721:= L5 F 87 97 121 215 225 (fun u0 u1 u2 u3 u4 => p16534 u0 u1 u2 u3 u4 h124)
    have v7203:= L5 F 87 121 123 215 251 (fun u0 u1 u2 u3 u4 => p16584 u0 u1 u2 u3 h124 u4)
    have v16432:= L5 F 97 109 121 225 237 (fun u0 u1 u2 u3 u4 => p16843 u0 u1 u2 u3 u4 h124)
    have v16457:= L5 F 97 121 125 225 253 (fun u0 u1 u2 u3 u4 => p16875 u0 u1 u2 u3 h124 u4)
    have v16455:= L4 F 97 121 127 225 (fun u0 u1 u2 u3 => p16876 u0 u1 u2 u3 h124 h127)
    have v3:= L2 F 24 152 (fun u0 u1 => p17171 u0 u1 h97)
    have v2:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
    have v7:= L2 F 44 172 (fun u0 u1 => p17240 u0 u1 h97)
    have v14797:= L4 F 44 76 172 204 p17242
    have v16:= L2 F 46 174 (fun u0 u1 => p17255 u0 u1 h97)
    have v5:= L2 F 52 180 (fun u0 u1 => p17269 u0 u1 h97)
    have v6:= L2 F 54 182 (fun u0 u1 => p17282 u0 u1 h97)
    have v15:= L2 F 72 200 (fun u0 u1 => p17306 u0 h97 u1)
    have v11:= L2 F 76 204 (fun u0 u1 => p17308 u0 h97 u1)
    have v13:= L2 F 78 206 (fun u0 u1 => p17310 u0 h97 u1)
    have v10:= L2 F 84 212 (fun u0 u1 => p17312 u0 h97 u1)
    have v12:= L2 F 86 214 (fun u0 u1 => p17314 u0 h97 u1)
    have v4:= L2 F 96 224 (fun u0 u1 => p17316 u0 h97 u1)
    have v1:= L2 F 124 252 (fun u0 u1 => p17322 u0 h97 u1)
    have v14800:= L4 F 76 84 204 212 p17335
    have v7181:= L4 F 76 124 204 252 p17340
    have v12793:= L3 F 8 136 520 p17391
    have v12794:= L2 F 521 682 p17393
    have v962:= L3 F 12 140 524 p17412
    have v12799:= L2 F 683 702 p17413
    have v963:= L2 F 525 702 p17414
    have v12898:= L3 F 14 142 526 p17433
    have v967:= L2 F 703 722 p17434
    have v12816:= L3 F 527 703 724 p17437
    have v968:= L2 F 723 742 p17455
    have v12820:= L2 F 725 744 p17457
    have v13994:= L3 F 22 150 534 p17475
    have v765:= L2 F 743 762 p17476
    have v12801:= L2 F 745 764 p17478
    have v14000:= L3 F 535 743 764 p17479
    have v766:= L2 F 763 782 p17497
    have v1420:= L2 F 765 784 p17499
    have v773:= L3 F 32 160 544 p17517
    have v767:= L3 F 545 783 804 p17521
    have v1423:= L3 F 545 785 806 p17523
    have v14008:= L3 F 36 164 548 p17538
    have v768:= L2 F 805 824 p17541
    have v1424:= L2 F 807 826 p17543
    have v14013:= L3 F 549 805 826 p17544
    have v769:= L2 F 825 844 p17562
    have v1425:= L2 F 827 846 p17564
    have v1456:= L3 F 42 170 554 p17580
    have v638:= L2 F 845 864 p17583
    have v1426:= L2 F 847 866 p17585
    have v1457:= L3 F 555 845 866 p17586
    have v538:= L2 F 176 560 (fun u0 u1 => p17601 h24 u0 u1)
    have v537:= L3 F 561 865 886 p17607
    have v770:= L3 F 561 867 888 p17609
    have v774:= L3 F 50 178 562 p17622
    have v639:= L2 F 887 906 p17627
    have v970:= L2 F 889 908 p17629
    have v969:= L3 F 563 887 908 p17630
    have v12835:= L3 F 563 889 910 p17632
    have v643:= L3 F 56 184 568 p17643
    have v640:= L3 F 569 907 928 p17651
    have v12839:= L2 F 911 930 p17652
    have v971:= L3 F 569 909 930 p17653
    have v641:= L2 F 929 948 p17671
    have v771:= L2 F 931 950 p17673
    have v1465:= L3 F 62 190 574 p17685
    have v972:= L2 F 949 968 p17692
    have v12852:= L2 F 951 970 p17694
    have v1462:= L3 F 575 949 970 p17695
    have v1461:= L3 F 575 951 972 p17697
    have v775:= L2 F 68 580 (fun u0 u1 => p17706 u0 h98 u1)
    have v1474:= L2 F 969 988 p17713
    have v1460:= L2 F 971 990 p17715
    have v12851:= L3 F 581 969 990 p17716
    have v1463:= L2 F 973 992 p17717
    have v973:= L3 F 581 971 992 p17718
    have v644:= L2 F 70 582 (fun u0 u1 => p17727 u0 h99 u1)
    have v12856:= L2 F 991 1010 p17736
    have v1473:= L3 F 583 989 1010 p17737
    have v12857:= L2 F 993 1012 p17738
    have v1459:= L3 F 583 991 1012 p17739
    have v975:= L3 F 583 993 1014 p17741
    have v645:= L2 F 74 586 (fun u0 u1 => p17748 u0 h101 u1)
    have v1472:= L2 F 1011 1030 p17757
    have v1458:= L2 F 1013 1032 p17759
    have v1428:= L3 F 587 1011 1032 p17760
    have v976:= L2 F 1015 1034 p17761
    have v974:= L3 F 587 1013 1034 p17762
    have v776:= L3 F 80 208 592 p17769
    have v1471:= L3 F 593 1031 1052 p17781
    have v12862:= L2 F 1035 1054 p17782
    have v772:= L3 F 593 1033 1054 p17783
    have v978:= L3 F 593 1035 1056 p17785
    have v777:= L2 F 82 594 (fun u0 u1 => p17790 u0 h105 u1)
    have v1470:= L2 F 1053 1072 p17801
    have v1429:= L2 F 1055 1074 p17803
    have v14085:= L3 F 595 1053 1074 p17804
    have v979:= L2 F 1057 1076 p17805
    have v977:= L3 F 595 1055 1076 p17806
    have v642:= L3 F 88 216 600 p17811
    have v1469:= L3 F 601 1073 1094 p17825
    have v980:= L3 F 601 1075 1096 p17827
    have v981:= L3 F 601 1077 1098 p17829
    have v12907:= L3 F 92 220 604 p17832
    have v1468:= L2 F 1095 1114 p17845
    have v1430:= L2 F 1097 1116 p17847
    have v982:= L2 F 1099 1118 p17849
    have v12865:= L3 F 605 1097 1118 p17850
    have v1467:= L2 F 1115 1134 p17866
    have v1421:= L2 F 1117 1136 p17868
    have v964:= L2 F 1119 1138 p17870
    have v1466:= L2 F 1135 1154 p17887
    have v1422:= L2 F 1137 1156 p17889
    have v965:= L2 F 1139 1158 p17891
    have v1431:= L3 F 104 232 616 p17895
    have v14116:= L2 F 1155 1174 p17908
    have v14092:= L2 F 1157 1176 p17910
    have v13872:= L3 F 617 1155 1176 p17911
    have v983:= L2 F 1159 1178 p17912
    have v12868:= L3 F 617 1157 1178 p17913
    have v1476:= L3 F 108 236 620 p17916
    have v14114:= L3 F 621 1175 1196 p17932
    have v12870:= L2 F 1179 1198 p17933
    have v1464:= L3 F 621 1177 1198 p17934
    have v1475:= L2 F 621 1179 (fun u0 u1 => p17936 u0 u1 h600)
    have v14112:= L2 F 1197 1216 p17952
    have v984:= L2 F 1199 1218 p17954
    have v14110:= L2 F 1217 1236 p17973
    have v985:= L2 F 1219 1238 p17975
    have v14108:= L2 F 1237 1256 p17994
    have v986:= L2 F 1239 1258 p17996
    have v14096:= L3 F 122 250 634 p18000
    have v966:= L2 F 1259 1278 p18017
    have v14100:= L3 F 635 1257 1278 p18018
    have v960:= L3 F 128 256 640 p18021
    have v961:= L2 F 641 1279 (fun u0 u1 => p18041 u0 u1 h650)
    have v689:= L2 F 4 516 (fun u0 u1 => p18043 u0 h66 u1)
    have v688:= L2 F 517 1322 p18045
    have v934:= L2 F 6 518 (fun u0 u1 => p18064 u0 h67 u1)
    have v3689:= L2 F 1323 1342 p18065
    have v933:= L3 F 519 1323 1344 p18068
    have v3687:= L2 F 1343 1364 (fun u0 u1 => p18089 h261 u0 u1)
    have v932:= L2 F 1345 1366 (fun u0 u1 => p18091 h261 u0 u1)
    have v3685:= L2 F 1365 1384 p18109
    have v931:= L2 F 1367 1386 p18111
    have v3683:= L2 F 1385 1406 (fun u0 u1 => p18133 h265 u0 u1)
    have v930:= L2 F 1387 1408 (fun u0 u1 => p18135 h265 u0 u1)
    have v3681:= L2 F 1407 1426 p18153
    have v929:= L2 F 1409 1428 p18155
    have v892:= L3 F 28 156 540 p18169
    have v7152:= L2 F 1427 1446 p18174
    have v12876:= L2 F 1429 1448 p18176
    have v7151:= L3 F 541 1427 1448 p18177
    have v1335:= L3 F 541 1429 1450 p18179
    have v734:= L3 F 30 158 542 p18190
    have v7148:= L2 F 1447 1466 p18195
    have v7155:= L2 F 1449 1468 p18197
    have v7147:= L3 F 543 1447 1468 p18198
    have v10065:= L2 F 1451 1470 p18199
    have v12877:= L3 F 543 1449 1470 p18200
    have v1334:= L3 F 543 1451 1472 p18202
    have v7144:= L2 F 1467 1488 (fun u0 u1 => p18219 h273 u0 u1)
    have v7157:= L2 F 1469 1490 (fun u0 u1 => p18221 h273 u0 u1)
    have v1342:= L2 F 1471 1492 (fun u0 u1 => p18223 h273 u0 u1)
    have v1343:= L2 F 1473 1494 (fun u0 u1 => p18225 h273 u0 u1)
    have v7141:= L2 F 1489 1508 p18239
    have v7159:= L2 F 1491 1510 p18241
    have v1341:= L2 F 1493 1512 p18243
    have v1344:= L2 F 1495 1514 p18245
    have v7138:= L2 F 1509 1528 p18260
    have v7161:= L2 F 1511 1530 p18262
    have v1340:= L2 F 1513 1532 p18264
    have v1345:= L2 F 1515 1534 p18266
    have v7135:= L2 F 1529 1548 p18281
    have v7163:= L2 F 1531 1550 p18283
    have v1339:= L2 F 1533 1552 p18285
    have v1346:= L2 F 1535 1554 p18287
    have v7131:= L2 F 1549 1568 p18302
    have v7165:= L2 F 1551 1570 p18304
    have v1181:= L2 F 1553 1572 p18306
    have v1347:= L2 F 1555 1574 p18308
    have v7128:= L2 F 1569 1588 p18323
    have v7167:= L2 F 1571 1590 p18325
    have v1373:= L2 F 1573 1592 p18327
    have v1348:= L2 F 1575 1594 p18329
    have v891:= L3 F 58 186 570 p18337
    have v7169:= L2 F 1591 1610 p18346
    have v7129:= L3 F 571 1589 1610 p18347
    have v1349:= L2 F 1595 1614 p18350
    have v1338:= L3 F 571 1593 1614 p18351
    have v3677:= L2 F 1611 1630 p18367
    have v1350:= L2 F 1615 1634 p18371
    have v3675:= L2 F 1631 1650 p18388
    have v1351:= L2 F 1635 1654 p18392
    have v3673:= L2 F 1651 1670 p18409
    have v1352:= L2 F 1655 1674 p18413
    have v3671:= L2 F 1671 1690 p18430
    have v1353:= L2 F 1675 1694 p18434
    have v3669:= L2 F 1691 1710 p18451
    have v1354:= L2 F 1695 1714 p18455
    have v3667:= L2 F 1711 1730 p18472
    have v1355:= L2 F 1715 1734 p18476
    have v3665:= L2 F 1731 1750 p18493
    have v1356:= L2 F 1735 1754 p18497
    have v3628:= L3 F 90 218 602 p18505
    have v3624:= L3 F 603 1751 1772 p18517
    have v1357:= L2 F 1755 1774 p18518
    have v3625:= L2 F 1773 1792 p18537
    have v1183:= L2 F 1775 1794 p18539
    have v905:= L2 F 100 612 (fun u0 u1 => p18547 u0 h114 u1)
    have v3627:= L3 F 613 1793 1814 p18561
    have v1358:= L3 F 613 1795 1816 p18563
    have v839:= L2 F 102 614 (fun u0 u1 => p18568 u0 h115 u1)
    have v3631:= L3 F 615 1815 1836 p18584
    have v1359:= L3 F 615 1817 1838 p18586
    have v840:= L2 F 106 618 (fun u0 u1 => p18589 u0 h117 u1)
    have v10518:= L2 F 1839 1858 p18606
    have v3635:= L3 F 619 1837 1858 p18607
    have v1372:= L2 F 619 1839 (fun u0 u1 => p18609 u0 u1 h930)
    have v1101:= L2 F 1859 1878 p18627
    have v1103:= L2 F 114 626 (fun u0 u1 => p18631 u0 h121 u1)
    have v1102:= L2 F 627 1879 (fun u0 u1 => p18651 u0 u1 h950)
    have v884:= R v176 v113 70
    have v924:= R v11 (R v7 (R v884 v186 104) 86) 102
    have v1365:= R (R (R (R v15 v924 100) v205 118) v125 22) v69 38
    have v711:= R v34 (R v48 (R v1365 v57 36) 54) 52
    have v1022:= R v252 v328 68
    have v1209:= R v450 v343 10
    have v362:= R (R v34 v247 40) v339 55
    have v104:= R v296 (R v117 v528 129) 177
    have v744:= R v250 v521 19
    have v277:= R v175 (R v135 v1241 122) 74
    have v1094:= R (R v288 v14236 4) v14238 18
    have v203:= R (R v12 v7191 43) v3821 107
    have v1377:= R (R v455 v100 82) v202 88
    have v1171:= R (R v16 v5407 87) v1198 23
    have v837:= R (R (R v785 (R v60 (R v450 v16973 106) 108) 74) v150 80) v722 92
    have v831:= R v4 (R v47 (R (R v10 v551 42) v305 170) 176) 48
    have v878:= R v190 v100 82
    have v939:= R (R v6 (R v3 v16921 76) 91) v203 27
    have v172:= R (R v50 v893 79) v1247 93
    have v723:= R v21 v172 95
    have v1482:= R v723 v232 94
    have v1273:= R v7990 v113 70
    have v789:= R v47 (R v551 v305 170) 176
    have v1186:= R v1273 v202 88
    have v851:= R v105 v505 31
    have v1118:= R v14 v17 184
    have v1208:= R (R v169 v659 118) v113 70
    have v860:= R v1243 (R v338 v13359 123) 111
    have v1492:= R (R v14797 v213 38) v1202 22
    have v53:= R (R v1492 v14807 86) v14809 102
    have v603:= R (R v74 v32 123) v248 108
    have v1293:= R (R v129 v188 122) v255 92
    have v1264:= R v50 v189 93
    have v1206:= R v249 v35 34
    have v1099:= R v43 v173 30
    have v1336:= R v1099 v509 54
    have v380:= R (R (R (R (R v43 v3725 58) v1100 126) v3728 46) v69 54) v37 30
    have v1296:= R (R v47 v817 40) v271 46
    have v1244:= R (R (R (R v14800 v1245 38) v674 102) v155 42) v7400 106
    have v1500:= R (R (R (R v204 v1148 28) v38 11) v257 4) v41 16
    have v486:= R (R v50 v599 78) v707 93
    have v915:= R (R (R (R v159 (R v48 v17 184) 176) v27 55) v70 47) v8 40
    have v1015:= R (R v74 v236 108) v32 123
    have v1203:= R v159 v22 176
    have v387:= R (R (R (R v51 v1203 140) v70 47) v38 11) v6508 40
    have v726:= R (R v1222 v27 55) v294 7
    have v1205:= R v51 v38 11
    have v909:= R v1206 v46 44
    have v1048:= R v117 v6612 129
    have v1371:= R v1214 v6659 7
    have v894:= R v129 v32 123
    have v989:= R (R v159 v66 112) v812 47
    have v574:= R v119 v286 10
    have v1318:= R v288 v36 52
    have v619:= R (R v50 v888 78) v1232 79
    have v122:= R v7 (R v5 (R v6974 v1233 18) 26) 22
    have v852:= R (R v7 v1233 22) v709 86
    have v430:= R v39 v173 30
    have v474:= R (R (R v21 v179 94) v7007 128) v231 88
    have v519:= R (R v50 v7009 78) v729 93
    have v788:= R (R v78 v110 110) v166 108
    have v418:= R (R (R v43 (R v47 v118 176) 190) v9 16) v37 30
    have v730:= R v296 (R v405 v843 141) 177
    have v431:= R v405 (R v117 v1067 129) 141
    have v1105:= R (R (R v368 (R v241 (R (R v431 v454 2) v567 45) 34) 37) v311 6) v1006 40
    have v1450:= R (R v887 v7069 94) v890 70
    have v1237:= R v14 v84 184
    have v748:= R v169 v1238 118
    have v1258:= R v14 (R v270 v7089 55) 64
    have v184:= R v14 (R v34 v7094 55) 54
    have v737:= R v270 (R v167 v31 164) 184
    have v1199:= R v163 v98 122
    have v273:= R v1199 v335 92
    have v1361:= R v163 (R v74 v7109 108) 122
    have v1295:= R v611 v612 78
    have v533:= R (R v1205 v123 44) v41 16
    have v889:= R (R v318 v63 111) v731 80
    have v1311:= R v7119 (R v169 v732 94) 85
    have v759:= R (R v167 v496 35) v222 4
    have v245:= R v1206 v352 40
    have v56:= R (R (R (R v7181 v7182 102) v1244 126) v1245 38) v7186 62
    have v1249:= R v185 v128 111
    have v399:= R v1249 v32 123
    have v736:= R v895 v527 11
    have v913:= R v185 (R v338 (R v736 v7224 79) 75) 111
    have v738:= R v4 (R (R v10 (R (R (R (R v894 v18 128) v335 92) v188 122) v180 108) 106) (R v10 (R (R v277 (R (R (R (R (R v95 (R (R (R (R (R v1 (R (R (R v119 (R (R (R v105 (R (R (R (R (R v185 (R v477 (R v432 (R (R (R v895 (R (R v613 v690 93) v7203 61) 79) v7206 91) v7208 11) 125) 75) 43) v128 111) v32 123) v393 95) v505 63) 31) v18 128) v178 160) 140) v1248 64) v26 16) 62) v896 44) (R v4 (R v399 v897 43) 112) 96) v898 76) v1250 10) 74) v188 122) v49 28) v316 109) v114 126) 110) v180 108) 106) 60) 112
    have v1254:= R (R v611 v62 76) v449 78
    have v1442:= R v204 v26 16
    have v1262:= R v477 v128 111
    have v1284:= R v380 v1237 190
    have v456:= R (R (R v11 (R v1284 v69 54) 38) v110 102) v19 64
    have v879:= R v5 (R (R v611 v904 76) v614 10) 26
    have v1257:= R v1 v380 62
    have v144:= R v1239 (R v346 v124 80) 104
    have v1259:= R v10 (R (R v1 (R (R (R (R (R v39 (R (R (R v204 (R (R v175 (R (R v11 v380 38) v110 102) 110) v614 74) 10) v531 190) v178 140) 160) v8589 64) v280 96) v26 16) v37 30) 62) v71 126) 106
    have v1269:= R v15 (R (R v252 v235 68) v85 104) 100
    have v745:= R v10 (R v4 (R (R v1269 (R v10 (R v4 (R (R (R (R (R v10 (R v4 (R (R v1262 v32 123) v180 108) 112) 106) (R (R v10 (R v4 (R (R (R v10 (R v95 (R v135 (R v879 v256 78) 110) 74) 106) (R (R (R (R v5 (R v10 (R v4 (R (R (R (R (R v4 (R (R v144 (R (R v1 (R v4 (R (R (R v11 (R (R (R v1 (R (R v51 (R (R v1257 v19 64) v615 190) 140) v26 16) 62) (R (R v74 (R v456 v240 52) 116) v8520 92) 76) v352 40) 38) v110 102) v180 108) 112) 62) v71 126) 110) v180 108) 112) v128 111) v1259 128) v49 28) v180 108) 112) 106) 26) v738 90) v527 11) v32 123) 122) v180 108) 112) 106) v738 90) 75) (R (R v5 (R v10 (R v4 (R (R (R (R (R v175 (R v95 (R (R (R v1 (R v11 (R (R (R (R v1262 (R (R (R v185 (R (R v51 (R v380 v615 190) 140) v1253 76) 43) v128 111) v527 11) 75) v1248 64) v26 16) v903 123) 38) 62) v110 102) v114 126) 122) 110) (R (R v4 (R v5 (R (R (R v10 (R (R (R v135 (R (R v346 v128 111) v814 128) 122) (R v5 (R (R v4 (R (R (R v611 (R v399 v1253 43) 76) v256 78) v180 108) 112) v614 10) 26) 110) v180 108) 106) v1254 80) v614 10) 26) 112) v738 90) 74) v896 44) v49 28) v180 108) 112) 106) 26) v738 90) 60) (R v399 v233 43) 44) v180 108) 112) 106) 36) v180 108) 112) 106
    have v746:= R v4 (R v10 (R (R v4 (R v15 (R (R (R v252 (R (R v44 v128 111) v422 80) 68) v180 108) v85 104) 100) 112) v18 128) 106) 112
    have v97:= R (R v5 v614 26) v1250 90
    have v530:= R v611 v97 10
    have v1280:= R v144 v128 111
    have v1283:= R (R v2 (R v10 (R v135 (R (R v175 (R (R (R v5 (R (R v1 (R (R (R v39 (R (R (R (R v288 (R v250 (R (R v568 (R (R (R (R (R v117 (R (R v296 v528 177) v401 57) 129) v917 3) v1281 51) v1282 50) v184 53) 25) v1094 2) 19) 18) v120 184) v1161 154) v8350 148) 160) v19 64) v37 30) 62) v97 10) 26) v149 58) v71 126) 74) v277 90) 122) 106) 20) v26 16
    have v165:= R (R (R v1 (R v11 v69 38) 62) v110 102) v114 126
    have v1287:= R v14 v64 184
    have v1288:= R v51 v1287 140
    have v620:= R v10 (R (R v175 v530 74) v277 90) 106
    have v281:= R v10 (R v4 (R (R (R v746 (R (R v2 (R (R (R v10 (R v4 (R (R (R (R (R v1283 (R (R (R v1 (R v11 (R (R (R (R v14 (R (R (R v105 (R v39 (R v288 (R (R (R (R (R v16 (R v5 (R v7 (R (R (R (R (R v169 (R v44 v93 104) 70) v498 82) (R (R (R v7 (R v430 v26 16) 22) v457 86) v610 96) 88) v18 128) v128 111) 86) 90) 87) v470 94) v173 22) v37 26) v410 23) 18) 30) 31) v182 148) v120 160) 184) v1238 118) v69 54) v19 64) 38) 62) v110 102) v114 126) 110) v26 16) (R v10 (R v4 (R (R (R (R v4 (R (R v10 (R (R v1280 (R v4 (R (R v746 (R (R v2 (R (R v10 (R (R (R (R v399 (R (R v74 (R v258 v8289 100) 116) (R (R (R v913 v897 43) v8152 91) v618 76) 60) 43) v32 123) (R v10 (R v4 (R (R v1 (R (R v11 (R (R (R (R (R v746 (R (R v2 (R (R (R (R (R (R (R v5 (R (R v95 (R (R (R (R v338 (R v913 v7998 91) 75) (R (R (R (R (R (R v44 (R v214 (R (R (R v13 (R (R v737 v52 55) v20 35) 39) v85 100) v106 103) 119) 104) v172 95) v128 111) (R (R v1258 (R (R (R (R v43 (R v8226 (R v288 v8225 18) 10) 30) v182 148) v64 140) v84 190) 184) v8234 64) 63) v38 11) v233 44) 43) v1279 123) v149 58) 122) v530 74) 26) v132 76) v255 90) v49 28) v180 108) v25 40) v36 52) 20) v745 84) 36) v280 128) v269 46) v316 109) v69 54) 38) v110 102) 62) v114 126) 112) 106) 92) v180 108) 106) v36 52) 20) v745 84) 36) v280 128) 112) 110) v180 108) 106) v280 128) 112) (R v1280 v256 110) 78) v280 128) v180 108) 112) 106) 96) v49 28) v180 108) 112) 106) v25 40) v36 52) 20) v745 84) 36) (R (R (R v620 (R (R v2 (R v746 (R (R (R (R (R (R (R (R v1 (R (R v399 (R (R (R v399 (R v1288 v233 44) 43) v25 40) v38 11) 43) v19 64) 62) v165 54) v114 126) v180 108) v385 16) v62 76) v36 52) v49 28) 36) 20) v745 84) 110) v62 76) v449 78) 80) v180 108) 112) 106
    have v460:= R v1 (R (R (R v5 (R (R v39 (R v43 v531 190) 160) v37 30) 26) v149 58) v188 90) 62
    have v838:= R v2 v744 20
    have v1292:= R v185 v602 111
    have v320:= R v281 v23 48
    have v857:= R (R (R (R v47 (R v11 v817 38) 40) v347 102) v114 112) v56 46
    have v1294:= R v338 v527 75
    have v441:= R (R v51 (R v1294 v533 43) 11) v41 16
    have v750:= R v281 (R (R (R v10 (R (R (R (R v10 (R (R (R (R v47 (R v159 (R (R v135 (R (R v175 (R (R (R (R v1 (R (R v11 (R (R v181 (R (R v13 (R (R v185 v70 43) v503 111) 39) v266 103) 104) (R (R v1295 (R (R v477 v8740 111) v879 75) 76) v612 78) 70) 102) v1296 38) 62) v97 10) v903 123) v71 126) 74) v277 90) 122) v56 110) 47) 46) v41 16) v8 40) v91 108) 106) v920 44) (R v399 v8721 43) 112) v91 108) 106) (R (R (R v10 (R (R (R (R (R v10 (R (R (R v95 (R (R v119 v618 76) v97 10) 74) v41 16) v91 108) 106) v920 44) (R (R v441 v618 76) v903 123) 122) v49 28) v91 108) 106) v920 44) v22 140) 176) v320 64) 48
    have v1307:= R (R v338 (R v477 (R (R (R (R (R v204 v1203 140) v8935 47) v123 44) v38 11) v1305 112) 111) 43) v41 16
    have v108:= R v2 v190 84
    have v1435:= R v11 v181 102
    have v217:= R v11 (R v181 v83 104) 102
    have v1124:= R v159 (R v92 (R v217 v271 38) 46) 112
    have v1310:= R (R (R v185 (R v477 (R v736 v8977 91) 75) 43) v32 123) v602 111
    have v617:= R v15 (R (R v252 v694 68) v174 104) 100
    have v882:= R v736 v1223 91
    have v484:= R v8991 (R v1308 v79 104) 68
    have v424:= R v281 (R v10 (R (R (R (R (R v135 (R (R v175 (R (R (R v1 (R (R (R v620 (R (R (R (R (R (R (R v119 (R v1124 v22 176) 140) v41 16) (R (R (R v15 (R (R v484 (R (R (R (R v21 (R v338 v882 75) 95) v1309 128) v816 123) v802 92) 116) v617 88) 100) v123 43) v355 36) 44) v1310 47) v922 94) v888 80) v590 79) 78) v1295 70) (R (R (R (R (R v1307 v32 123) v904 75) v8 40) v91 108) v97 10) 76) 62) v97 10) v71 126) 74) v277 90) 122) v49 28) v320 64) v8 40) v91 108) 106) 48
    have v1312:= R v530 v404 78
    have v1314:= R v10 (R (R (R (R v95 v1312 74) v802 122) v132 76) v255 90) 106
    have v625:= R v10 (R (R v281 (R (R v15 (R (R (R v10 (R (R v424 (R v281 (R (R v15 (R v484 (R (R (R v2 (R (R (R (R (R (R (R (R v281 (R (R v15 (R v10 (R (R v484 (R (R (R v424 (R (R (R (R (R v21 (R (R v10 (R (R (R (R v860 v882 75) (R (R v1243 v7178 111) v696 75) 79) v123 43) v91 108) 106) (R (R (R v252 (R (R v11 (R (R v894 (R (R (R (R v703 (R (R v338 (R v185 (R (R v50 v282 109) v592 79) 111) 75) v1066 93) 109) v816 123) v71 126) v91 108) 122) (R v15 (R v484 (R (R v10 (R (R (R v95 (R v1 (R (R (R v5 v1284 26) v69 54) v188 90) 62) 122) v416 126) v404 74) 106) v420 52) 116) 100) 78) 38) v186 102) 104) v623 112) v328 68) 76) 95) v320 64) v8 40) v750 60) v56 46) 110) v123 43) v617 88) 116) v91 108) 106) 100) v355 36) 48) (R (R (R v95 (R (R (R (R v5 (R v1 (R v338 (R v185 (R (R (R v50 (R (R v7 (R (R (R v14 (R v288 v182 148) 184) v411 18) v125 54) 22) v272 86) 93) v282 109) v402 79) 111) 75) 62) 26) v816 123) v71 126) v188 90) 122) (R (R v894 v403 122) v91 108) 74) v501 78) 94) v49 28) v320 64) v8 40) v750 60) v123 43) v420 52) 20) v134 84) v1314 92) 116) 100) v355 36) 48) 110) v91 108) 106) v260 128) (R (R v252 v124 104) v422 68) 80) 100) v355 36) 48) v91 108) 106
    have v1317:= R (R v10 (R v281 (R v424 (R (R (R (R (R (R (R (R (R v47 (R (R v441 v32 123) v22 140) 176) v150 76) v9236 112) v49 28) v41 16) v320 64) v8 40) v91 108) v56 46) 110) 48) 106) v625 44
    have v594:= R v2 v77 84
    have v841:= R (R (R (R v617 (R v2 (R v7 (R v16 (R (R (R (R (R (R v14 (R (R (R v4662 (R v370 v234 6) 4) v182 148) v1140 150) 184) v521 19) v411 18) v125 54) v9328 30) v9330 52) 23) 22) 20) 36) v610 87) v231 86) v279 84
    have v206:= R v13 v323 103
    have v170:= R (R (R (R v11 (R v7 (R v884 v266 104) 86) 102) v205 118) v125 22) v69 38
    have v1321:= R v10 (R v424 (R (R (R (R v281 (R v10 (R (R (R v95 (R (R (R v424 (R (R (R (R (R (R v1 (R (R v5 (R (R (R (R (R (R v74 (R (R v21 (R (R (R v238 (R (R (R (R v441 (R v47 v623 112) 76) v61 176) v178 140) v41 16) 160) v37 30) v901 31) 95) v841 88) 116) v32 123) v41 16) v8 40) v91 108) v56 46) 26) v188 90) 62) v71 126) v260 128) (R (R (R (R (R (R v441 (R (R v92 (R v47 (R v1310 (R (R (R v913 (R v477 (R (R v206 v1297 71) v70 39) 75) 43) v459 104) v485 111) 79) 112) 47) v22 176) 140) v1279 123) v132 76) v321 91) v41 16) v8 40) 92) v56 46) v1317 80) 110) v750 60) v320 64) 122) v625 44) v91 108) 106) 48) v49 28) (R (R v10 (R (R (R (R v129 (R v9482 v1314 116) 92) v260 128) v32 123) v91 108) 106) v403 122) 74) v750 60) 110) 106
    have v453:= R v288 v411 18
    have v1056:= R v2 (R (R v7 v453 22) v272 86) 20
    have v1322:= R (R (R (R (R v477 (R v13 (R (R v323 (R v895 v1297 79) 71) v527 11) 103) 75) v9633 91) v1305 76) v459 104) v70 39
    have v809:= R v303 v547 71
    have v1331:= R v281 (R v10 (R (R (R (R (R v424 (R (R (R v1321 (R (R (R (R v185 (R v338 (R (R (R (R v47 (R v50 (R (R (R (R (R (R (R v1 (R v7 (R v95 (R (R v43 v149 58) v125 54) 122) 22) 62) v879 74) v1210 30) v272 86) v707 126) v118 190) v519 90) 93) 176) v402 79) v282 109) v485 112) 75) 111) v32 123) (R (R (R v10 (R v281 (R v424 (R (R (R (R (R (R (R v92 (R v47 (R v1322 v9637 111) 112) 47) (R (R v424 (R v1321 (R (R (R (R v10 (R v281 (R (R (R (R (R (R (R (R v441 (R v204 (R (R (R (R v95 (R (R (R v1 (R v43 (R (R (R (R v11 (R v7 (R (R (R (R v176 (R v50 (R (R v589 v592 75) v79 68) 79) 104) v272 93) v113 70) v856 109) 86) 102) v205 118) v125 22) v69 38) 54) 62) v149 58) v71 126) 122) v97 74) v9612 30) v132 92) 10) 76) v22 140) v118 190) v49 28) v41 16) v91 108) v320 64) v56 46) 48) 106) v625 44) v1317 80) v501 78) 94) 110) v38 11) 176) v41 16) v320 64) v8 40) v91 108) v56 46) 110) 48) 106) v625 44) v32 123) 43) v501 78) 94) v625 44) v56 46) 110) v41 16) v320 64) v8 40) v91 108) 106) 48
    have v928:= R v39 v37 30
    have v1329:= R (R (R (R v5 (R v1 v928 62) 26) v71 126) v188 90) v61 160
    have v1330:= R (R (R (R (R v921 v1294 11) v533 43) (R (R v1307 v904 75) v97 10) 76) v97 10) v41 16
    have v1149:= R (R v464 v602 47) v485 112
    have v1332:= R v39 v178 160
    have v130:= R v15 v484 100
    have v588:= R v105 v410 31
    have v1398:= R (R v409 v552 111) v423 125
    have v365:= R v15 v252 100
    have v1364:= R v47 (R (R v175 v56 110) v97 74) 46
    have v216:= R v10457 (R v1368 v99 71) 104
    have v1018:= R v50 v440 93
    have v1370:= R v7 v100 86
    have v392:= R v345 v752 136
    have v268:= R v16 (R v11334 v1198 19) 23
    have v111:= R v10 (R (R (R (R v281 (R v10 (R (R (R (R (R (R (R (R v135 (R (R v175 (R (R v5 (R v1330 (R v1 (R v1332 v37 30) 62) 140) 26) v71 126) 74) v277 90) 122) (R (R (R (R v185 (R (R v92 (R v47 v1322 112) 47) v123 44) 43) v1149 111) v56 46) v41 16) 110) (R (R v281 (R v10 (R (R (R (R (R (R (R (R v95 v1329 122) v1330 74) v22 140) v49 28) v41 16) v320 64) v8 40) v91 108) 106) 48) v1331 96) 176) v49 28) v41 16) v320 64) v8 40) v91 108) 106) 48) v1331 96) v32 123) (R (R (R v15 (R v2 (R (R v484 v134 116) v11716 108) 84) 100) v257 20) v40 36) 4) 106
    have v1404:= R v130 v262 108
    have v194:= R v15 (R v1404 v134 116) 100
    have v112:= R (R (R v2 (R v10 v194 106) 84) v257 20) v40 36
    have v845:= R v4 (R v15 (R (R v10 (R (R v252 (R (R v130 (R v135 (R v78 v1309 128) 122) 116) v422 80) 68) v1407 108) 106) v85 104) 100) 112
    have v943:= R (R (R v921 v1287 140) v19 64) v26 16
    have v384:= R v15 (R v4 (R (R v10 (R (R v252 (R (R v2 (R (R (R v130 (R (R (R v12 (R (R (R v845 (R (R (R (R v1 (R v11 (R (R (R v95 (R v943 v97 10) 74) (R v4 (R (R v1 (R (R v5 v456 26) v188 90) 62) v114 126) 112) 122) v89 40) 38) 62) v165 54) v110 102) v114 126) 110) v762 52) v38 11) 43) v111 107) v112 4) 116) v328 76) v1148 28) 20) v235 84) 68) v1407 108) 106) v85 104) 112) 100
    have v577:= R v13 v66 103
    have v635:= R (R (R v318 v66 111) v13065 128) v106 104
    have v1443:= R v10 (R (R (R v5 (R v135 v1259 122) 26) v277 90) v88 108) 106
    have v429:= R v4 (R v10 (R (R (R v12 (R v384 (R (R (R (R v175 (R v135 (R (R (R (R (R v5 (R (R v1 (R (R (R v78 (R v144 (R (R (R v13 (R (R (R (R (R v167 (R (R (R (R (R (R (R v204 v1332 140) v37 30) v19 64) v26 16) (R v2 (R (R v12 (R (R (R v1361 (R (R v373 (R v1442 v466 140) 171) v778 59) 123) v42 92) v38 11) 43) v97 10) 84) 96) v177 116) v36 20) 52) (R (R v12 (R (R v1442 v121 140) v38 11) 43) v97 10) 164) v1023 40) v988 47) v20 35) 39) v106 103) v85 100) 111) 104) v1443 128) (R v4 (R v12 (R (R (R v78 (R v144 (R (R v13 (R (R (R (R (R v289 (R v373 v13166 171) 188) v988 47) v20 35) v13171 64) v57 52) 39) v106 103) 111) 104) v814 128) v445 59) 43) 112) 60) 62) v1254 80) 26) v149 58) v71 126) v97 10) v277 90) 122) 74) v38 11) v112 4) v233 44) 36) 43) v111 107) v88 108) 106) 112
    have v1445:= R v167 (R v14 v31 184) 164
    have v539:= R v384 (R v10 (R v4 (R v429 (R (R v11 (R (R v1 (R (R (R (R (R (R v12 (R (R (R (R (R (R (R (R (R (R (R (R v13 (R (R (R (R v11 (R (R v1 (R v10 (R (R (R (R v95 (R (R v204 (R (R (R (R v39 (R v167 (R v7 (R (R (R (R v748 (R v5 (R v2 v100 84) 90) 82) v36 20) v470 94) v37 26) 86) 52) 30) v430 22) v121 164) v178 160) 140) v97 10) 74) v460 122) v19 64) v26 16) 106) 62) v352 40) 38) (R (R v12 (R (R (R v1445 (R (R (R (R v12 (R (R (R (R (R (R v2 (R (R v94 (R v190 (R v77 (R v74 (R (R v122 (R (R v5 (R v268 (R v380 (R (R (R (R (R (R v238 (R v21 (R v51 (R v48 (R (R (R v695 v13308 119) v1121 85) v410 23) 55) 76) 94) 31) v84 184) v615 140) v531 160) v172 95) v37 30) 190) 87) 26) v13325 91) 86) v188 90) 123) 83) 82) 122) v42 92) 84) v177 116) v36 20) v57 60) v38 11) v233 44) 43) v352 40) v26 16) v19 64) 52) v19 64) v233 44) 43) v352 40) 96) v20 35) v165 54) 39) v13417 128) v106 103) v85 100) v174 88) v79 68) v93 70) v99 71) v124 80) v38 11) v112 4) v233 44) 43) v111 107) v88 108) v269 46) v316 109) v256 78) 62) v114 126) 38) v110 102) 110) 112) 106) 36
    have v1485:= R (R v2 v36 20) v279 84
    have v1057:= R v2 (R (R v16 (R (R (R v250 (R (R v270 (R v577 v27 39) 55) v182 184) 148) v521 19) v165 54) 23) v610 87) 20
    have v991:= R v4 (R (R (R v773 (R v10 (R (R (R (R v44 (R v384 (R v429 (R (R v11 (R (R v776 (R (R v1 (R (R (R (R (R v12 (R (R v642 (R (R (R (R (R v643 (R (R v50 (R (R (R (R v643 (R (R v4 (R (R (R v773 (R v10 (R (R (R (R v44 (R v384 (R v429 (R (R v11 (R (R v776 (R (R v1 (R (R (R (R v12 (R (R v642 (R (R v50 (R (R (R v21 (R (R (R (R (R v5 (R v7 (R (R (R v538 (R (R (R v962 (R v1476 (R v963 (R (R v967 (R (R v968 (R (R v765 (R (R v766 (R (R v767 (R (R v768 (R v769 (R v638 (R v537 (R v639 (R v640 (R v641 (R v972 (R v1474 (R (R v13 (R (R v644 (R v1473 (R v1472 (R v1471 (R v1470 (R v1469 (R v1468 (R v1467 (R v1466 (R (R v1465 (R (R v960 (R (R (R (R (R (R (R (R v1431 (R v1445 v134 100) 116) v13872 308) v1464 588) v984 599) v985 609) v986 619) v966 629) v961 639) 320) v779 64) 31) (R (R (R (R (R v12 (R (R v644 (R (R (R v638 (R v537 (R v639 (R v640 (R v641 (R (R (R v1462 (R (R v1460 (R (R (R v1459 (R v775 (R (R v1458 (R (R (R (R (R (R v772 (R v645 (R (R v774 (R (R (R (R (R (R v777 (R v1456 (R v579 (R (R (R (R v296 (R v117 (R v952 (R (R (R (R v1371 (R v1110 v13799 179) 131) v1111 59) v13803 19) v13805 55) 23) 3) 51) v1455 149) v925 129) v13812 177) 169) 21) 41) v401 57) v1457 277) v826 45) v679 53) v977 297) 25) v770 433) 37) 527) v969 281) v970 444) v1300 50) v454 2) v974 293) 516) v971 454) 34) 506) v771 465) v973 290) 495) v1461 475) 485) v38 11) v112 4) 474) 464) 453) 443) 432) v1463 486) v975 496) 291) v20 35) 43) v111 107) v976 507) v978 517) v979 528) 287) 577) 567) 557) 547) 536) 526) 515) 505) 291) v20 35) 39) v66 103) 494) 484) 474) 464) 453) 443) 432) 422) 412) v981 538) 402) v982 549) 391) v964 559) 381) v965 569) 371) v983 579) 361) v1475 589) 351) 310) 262) v1477 118) v1478 70) 280) v509 54) v136 6) 22) 26) v1479 89) v732 85) v272 86) v729 90) 94) v172 95) v285 29) 93) v112 4) 300) v233 44) 43) v111 107) v316 109) v256 78) 62) v114 126) 296) v352 40) 38) v110 102) 110) 36) 111) v280 128) v539 104) v88 108) 106) 272) v26 16) v29 80) 112) v279 88) 284) v42 92) (R (R v21 (R (R (R (R (R (R (R v5 (R v7 (R (R (R (R (R v538 (R (R (R v962 (R v1476 (R (R v963 (R (R v13 (R v967 (R (R (R v968 (R (R v644 (R v765 (R (R v766 (R (R v767 (R (R v768 (R v769 (R v638 (R v537 (R v639 (R v640 (R v641 (R v972 (R v1474 (R v1473 (R v1472 (R v1471 (R v1470 (R v1469 (R v1468 (R v1467 (R v1466 (R v14116 (R v14114 (R v14112 (R v14110 (R v14108 (R (R v1465 (R (R v960 (R (R (R (R (R v14096 (R (R (R (R (R (R (R (R (R (R (R (R v777 (R (R (R (R v579 (R v645 (R (R v1082 v679 53) v14076 189) 37) 169) v1036 57) v1095 45) v1428 293) 41) v772 516) v14085 297) v1429 527) v980 537) v1430 548) v1421 558) v1422 568) v14092 578) v1464 588) v984 599) v985 609) 61) v986 619) v14100 317) v966 629) v961 639) 320) v779 64) 31) (R v643 (R v765 (R v766 (R v767 (R v768 (R v769 (R v638 (R v537 (R v639 (R v640 (R v641 (R (R v12 (R (R v644 (R (R (R (R (R (R (R (R (R (R v1462 (R (R v1460 (R (R (R v1459 (R v775 (R (R (R v1458 (R (R (R (R v774 (R v772 (R v645 (R (R (R (R (R (R (R (R v1456 (R v777 (R (R (R v579 (R (R v14008 (R (R (R (R (R v117 (R v952 (R (R v190 (R (R (R (R (R v51 (R v1371 v10495 131) 140) v10498 19) v496 35) v10501 11) (R v13994 v13995 75) 76) 68) v14000 267) 23) 3) v14004 20) v1420 382) v1455 149) v925 129) 18) v1423 392) 169) v14013 274) v1424 403) 41) 21) v1425 413) v826 45) v679 53) v977 297) v401 57) v1457 277) v1426 423) 37) 527) 25) v770 433) v454 2) v974 293) 516) v969 281) v970 444) 34) 506) v971 454) v973 290) 495) v771 465) 485) v1461 475) v38 11) v112 4) v233 44) v1463 486) v975 496) v976 507) v978 517) v979 528) 291) v20 35) 43) v111 107) 474) 464) 453) 443) 432) 422) 412) 402) 391) 381) 284) 287) 628) 618) 608) 598) 587) 577) 567) 557) 547) 536) 526) 515) 505) 494) 484) 474) 464) 453) 443) 432) 422) 412) v981 538) 402) v982 549) 391) v964 559) 381) 291) v965 569) 371) v20 35) v983 579) 361) 39) v1475 589) 351) v66 103) 310) 262) v1477 118) v1478 70) 280) (R (R (R (R (R (R (R v105 (R v238 (R v21 v1210 94) 30) 96) (R (R (R (R v204 (R v1336 (R (R v370 v3015 30) v3017 18) 58) 10) v531 190) v13788 150) v178 140) 160) v13793 64) v505 31) v26 16) v136 6) v509 54) 63) v509 54) v136 6) v122 82) 22) 26) v1479 89) v1414 125) v732 85) v272 86) v729 90) v240 116) 94) v285 29) 52) v172 95) 93) v63 79) 284) v42 92) v279 88) v38 11) v112 4) 300) v233 44) 43) v111 107) v269 46) v316 109) v256 78) 62) v114 126) 296) v352 40) 38) v110 102) 110) 36) 111) v280 128) v539 104) v88 108) 106) 272) v26 16) v29 80) 112
    have v1494:= R (R v384 (R v10 (R v4 (R v429 (R (R v11 (R (R (R (R (R (R v44 (R (R (R v4 (R (R v10 (R (R (R (R v44 (R v577 (R (R v12 (R (R (R v4 (R v384 (R v429 (R (R (R v10 (R (R (R v44 (R (R (R (R (R (R (R (R (R (R (R (R (R v5 (R (R v95 (R (R v204 (R (R v373 (R (R v1293 v778 123) v445 60) 59) v466 171) 140) v97 10) 74) v188 122) 90) (R v1 (R (R v2 (R (R v11 (R (R (R v50 (R v21 (R (R v7 (R (R (R (R v370 (R v1318 v1481 148) 150) v411 18) v509 54) v136 6) 22) v272 86) 94) 93) v172 95) v63 79) 38) v29 80) 20) v37 30) 62) 26) v988 47) v20 35) v233 44) v114 126) v110 102) v316 109) v256 78) v26 16) (R (R v10 (R (R v1 (R (R (R (R v5 (R v51 (R (R (R v238 v19 64) v178 160) v37 30) 140) 26) v132 76) v255 90) v233 44) 62) v114 126) 106) v26 16) 92) (R (R (R v4 (R (R v10 (R (R (R (R v44 (R v429 (R (R v11 (R (R v1 (R (R (R (R v12 (R v384 (R (R (R (R (R (R (R (R (R (R v13 (R v50 (R (R (R v21 (R (R (R v5 (R v51 (R (R (R v95 v380 122) v615 190) v530 74) 140) 26) v132 76) v255 90) 92) (R v2 (R v12 (R (R (R v5 (R v7 (R (R (R (R v370 (R (R (R v14221 (R v373 v14220 59) 19) v14224 171) v1481 148) 150) v411 18) v509 54) v136 6) 22) 26) v272 86) v729 90) 43) 20) 94) v20 35) 93) 39) v63 79) v66 103) v201 47) v14262 30) v393 95) v779 64) v38 11) v112 4) v233 44) 36) 43) v111 107) v316 109) v256 78) 62) v114 126) 38) v110 102) 110) 111) v280 128) v539 104) v88 108) 106) v29 80) 112) v26 16) v991 84) 31) v991 84) 111) v280 128) v88 108) 106) v29 80) v539 104) 110) 36) 112) v112 4) v38 11) 43) v111 107) 39) 111) v280 128) v539 104) v88 108) 106) v29 80) 112) (R v1057 v1485 52) 88) v991 84) 111) v280 128) v29 80) v112 4) v88 108) v352 40) 38) v110 102) 110) 112) 106) 36) v539 104
    have v152:= R (R (R (R (R v384 (R v10 (R v4 (R v429 (R (R v11 (R (R (R v1 (R (R (R (R v12 (R (R (R (R v2 (R (R (R (R (R v14 (R v95 (R (R v204 v97 10) v64 140) 74) 184) v460 122) v36 52) v19 64) v165 54) 20) v38 11) v112 4) v233 44) 43) v111 107) v88 108) v269 46) 62) v114 126) v352 40) 38) v110 102) 110) 112) 106) 36) v26 16) v1494 96) (R (R (R v384 (R v10 (R v4 (R v429 (R (R v11 (R (R (R v1 (R (R (R (R v12 (R (R (R (R (R (R (R v95 (R (R v204 (R (R (R v39 (R v14 (R (R (R (R v5 (R (R v94 v335 92) v18 128) 90) v57 60) v240 116) v37 26) 52) 30) v64 184) v178 160) 140) v97 10) 74) v460 122) v19 64) v165 54) v38 11) v112 4) v233 44) 43) v111 107) v88 108) v269 46) 62) v114 126) v352 40) 38) v110 102) 110) 112) 106) 36) v26 16) v1494 96) 84) v49 28
    have v535:= R v13 (R v216 (R (R (R v48 v14906 64) v170 54) v196 55) 119) 103
    have v1427:= R v13 (R v206 (R v303 v14921 119) 111) 103
    have v1497:= R v535 v604 111
    have v1434:= R v15 (R (R v877 v694 68) v174 104) 100
    have v414:= R (R v2 (R (R v1434 v762 116) v1485 36) 20) v279 84
    have v81:= R v10 (R (R (R v95 v898 74) v96 108) v188 122) 106
    have v1499:= R v10 (R v2 (R (R v2 (R v152 (R (R (R (R v12 (R (R (R (R (R v51 (R (R (R v10 (R (R (R v250 (R v288 (R (R (R v10 (R (R v425 (R v95 (R (R (R v47 v23 64) v88 112) v56 46) 108) 110) v8 40) 106) (R (R (R v277 (R (R (R v51 (R (R (R (R v47 (R v1 (R v943 v165 54) 62) 112) v857 126) v23 64) v22 176) 140) v41 16) v56 46) 110) (R (R (R (R v10 (R (R (R (R v15 (R v249 (R (R (R v117 (R (R v14999 (R (R v47 (R v14 v14996 54) 46) v23 64) 38) v15002 162) 129) v15005 2) v15007 50) 34) 36) v262 100) v88 112) v8 40) 106) v121 164) v22 176) v64 184) 108) v97 10) 74) v917 3) 18) 19) v8 40) v188 122) 106) v480 148) v22 176) 140) v81 76) v49 28) v123 44) v38 11) 43) v111 107) v112 4) v41 16) 48) 20) (R (R (R v15 v1404 100) v762 116) v36 36) 52) 20) 106
    have v458:= R v13 (R (R (R v1368 v989 111) v324 119) v547 71) 103
    have v781:= R v10 (R v152 (R (R (R (R v12 (R (R (R (R (R (R v51 (R (R (R (R (R (R v16 (R v458 (R (R v387 (R v92 (R (R v277 v56 110) v88 108) 46) 112) v70 47) 39) 87) v588 23) v23 64) (R v1499 (R v152 (R (R (R (R v12 (R (R (R (R (R v51 (R (R v10 (R (R (R (R (R v152 (R v1499 (R (R (R (R (R (R v12 (R (R (R (R (R v51 (R (R (R v10 (R (R (R v47 (R (R (R (R (R v425 (R v1 (R (R (R v515 (R (R v1482 v619 80) v189 93) 125) v232 94) v15065 78) 126) 74) (R (R (R (R v159 v1497 47) v387 39) v41 16) v123 44) 62) (R (R (R (R (R v1498 (R v159 (R (R v1 (R (R v515 v366 125) v232 94) 126) v14963 62) 64) 46) (R (R (R (R v16355 v1065 45) (R (R v1 v366 126) v535 62) 125) v604 111) v70 39) 47) (R (R (R (R (R (R v1498 (R v1 (R v535 v70 39) 62) 47) v282 111) v467 126) v56 46) v22 176) v64 184) 110) v22 176) v64 184) 109) v260 128) v56 110) 46) v8 40) v188 122) 106) v22 176) v64 184) 140) v81 76) v49 28) v123 44) v38 11) 43) v111 107) v112 4) v41 16) v23 64) v279 88) 84) 48) (R (R (R (R v277 (R v94 (R (R v14 v240 52) v165 54) 116) 110) v428 60) v280 128) v88 108) 112) v23 64) v8 40) v188 122) 106) v64 184) 140) v81 76) v49 28) v123 44) v38 11) 43) v111 107) v112 4) v41 16) 48) 84) 96) v22 176) v178 160) 140) v81 76) v38 11) v112 4) v41 16) v123 44) 43) v111 107) v49 28) v8 40) 48) 106
    have v1501:= R v47 v22 176
    have v780:= R (R v10 (R v95 (R v135 (R (R (R v204 v1501 140) v56 46) v97 10) 110) 74) 106) v41 16
    have v1504:= R v10 (R (R v152 (R (R (R (R v12 (R (R (R (R (R (R (R v2 (R v194 (R v780 (R (R (R v289 v57 52) (R (R v10 (R (R (R v204 v1364 10) v557 176) v1502 140) 106) v41 16) 188) v149 58) 122) 36) 84) (R (R v12 (R (R v10 (R v152 (R (R (R (R (R (R (R v12 (R v152 (R (R (R v10 (R v95 (R v135 (R (R (R v1500 v1501 140) v56 46) v97 10) 110) 74) 106) v41 16) v123 44) 48) 43) v111 107) (R (R (R v130 (R (R v289 (R (R (R v1500 v1364 10) v557 176) v1502 140) 188) v15175 52) 36) v540 116) v149 58) 122) v41 16) v123 44) v49 28) v8 40) 48) 106) v445 59) 43) v111 107) 20) v15217 112) v445 59) v38 11) v112 4) v123 44) 43) v111 107) v49 28) v8 40) 48) v96 108) 106
    have v1383:= R v252 v85 104
    have v846:= R v1383 v328 68
    have v870:= R v159 (R v458 v70 39) 47
    have v739:= R v13 v170 103
    have v499:= R v15 (R (R (R v167 (R v14 (R v739 v20 39) 54) 35) v17 184) v72 164) 36
    have v1454:= R (R v181 (R v323 v210 71) 70) v266 104
    have v275:= R v47 (R v159 (R (R (R (R (R v11 (R v13 v1454 103) 102) v604 111) v70 39) v56 110) v1296 38) 47) 46
    have v902:= R (R (R v2 (R v499 (R v288 (R v14 (R (R (R v924 v205 118) v69 38) v411 22) 54) 18) 100) 20) v153 148) v17 184
    have v171:= R v15 (R v167 v20 35) 36
    have v116:= R (R v130 v762 116) v36 36
    have v413:= R (R v373 v20 35) v70 47
    have v1505:= R (R v14 v739 54) v171 39
    have v158:= R v10 (R (R v135 v114 110) v71 122) 106
    have v1323:= R v13 v303 103
    have v1303:= R v1 (R v12 v499 43) 62
    have v647:= R (R v10 (R (R (R v152 (R (R (R (R v12 (R (R (R (R (R (R (R v10 (R (R (R v5 (R v152 (R (R (R (R v12 (R (R (R (R (R v2 (R (R v780 (R (R v1 (R v275 (R v902 v116 52) 176) 62) v71 126) 122) (R v152 (R v10 (R (R (R v15 (R v2 (R (R (R (R (R (R (R (R (R v1283 (R (R (R (R (R v94 v460 122) v165 54) v114 126) v1267 128) v56 46) 110) v623 96) v258 116) v36 52) v112 4) v41 16) v49 28) v8 40) v1504 60) 20) 36) (R v846 v15230 36) 100) v96 108) 106) 48) 112) 20) v38 11) v112 4) v41 16) v123 44) 43) v111 107) v49 28) v8 40) 48) 26) v781 90) v96 108) 106) (R v194 (R (R (R v780 (R (R v1 (R v275 (R (R v204 (R (R v175 (R (R v1329 (R (R v589 (R (R (R (R v12 (R v1303 (R (R (R v190 (R v77 (R v122 (R (R v268 (R v157 (R (R (R (R v703 (R v1186 (R (R v13 (R v413 (R (R v74 v260 128) v778 123) 59) 39) v266 103) 104) 102) v376 71) v854 109) v590 78) 79) 87) v565 91) 86) 83) 82) v116 20) v240 116) 52) 43) v187 171) v279 88) (R (R v12 (R (R (R v546 (R (R (R v157 (R (R v703 v854 109) v590 78) 79) v186 102) v15590 91) 104) v134 116) v38 11) 43) v75 68) 100) 75) v150 80) 96) v56 46) 110) v97 74) 10) v22 140) 176) 62) v71 126) 122) (R v152 (R (R v5 (R (R (R v12 (R (R (R (R v10 (R (R (R v1 (R (R (R (R v39 (R (R (R v204 (R (R v95 (R v175 (R (R v11 (R v1257 v114 126) 38) v110 102) 110) 122) v97 74) 10) v531 190) v178 140) 160) v37 30) v623 96) v41 16) 62) v158 126) v96 108) 106) v38 11) v112 4) v123 44) 43) v111 107) v49 28) 26) v781 90) 48) 112) v75 68) 36) 84) v1504 60) v38 11) v112 4) v41 16) v123 44) 43) v111 107) v49 28) v8 40) 48) v781 90) v96 108) 106) (R v152 v23 48) 64
    have v514:= R v1497 v70 39
    have v995:= R v2 (R v152 (R (R (R (R v12 (R (R (R (R v51 (R (R (R v10 (R (R (R v2 (R v152 (R (R (R (R v12 (R (R (R (R v51 (R (R (R (R v10 (R (R (R (R v14 (R v16 (R v870 (R (R (R v1 (R v620 (R v175 (R (R v217 v612 70) v69 38) 74) 78) 62) v165 110) v158 126) 112) 87) 54) v744 23) v116 52) v8 40) 106) v480 148) v22 176) v64 184) 140) v49 28) v123 44) v38 11) 43) v111 107) v112 4) v41 16) 48) 20) (R (R (R (R v15 (R v16 (R v744 v36 52) 23) 36) v870 87) v262 100) v88 112) 108) v8 40) 106) v480 148) v22 176) 140) v49 28) v123 44) v38 11) 43) v111 107) v112 4) v41 16) 48) 20
    have v1511:= R v995 v647 76
    have v446:= R (R (R v546 v85 104) v134 116) v235 68
    have v532:= R v10 (R v95 (R v135 v1312 110) 74) 106
    have v582:= R v13 (R (R v216 v476 111) v16369 119) 103
    have v1152:= R (R v172 v416 78) v467 109
    have v996:= R v152 (R (R v152 (R (R (R (R v12 (R (R (R (R (R v51 (R (R (R (R v10 (R (R (R v152 (R (R (R (R v12 (R (R (R (R (R v51 (R (R v10 (R (R v1 (R (R v135 v857 110) v71 122) 126) (R v10 (R v1511 (R v194 (R v152 (R (R (R (R v12 (R (R (R (R (R v51 (R (R (R (R v275 (R (R (R (R v1505 v121 164) v64 184) (R (R (R (R v13 (R (R (R v16 (R v48 (R (R v216 v989 111) v510 119) 55) 23) v458 87) v170 54) 103) (R v10 (R v1511 (R v194 (R v152 (R (R (R (R v12 (R (R (R (R (R v51 (R (R (R (R (R v413 (R v92 (R (R (R v74 v1443 128) v56 110) v778 123) 46) 59) v70 47) v8 40) v466 171) v22 176) 140) v647 76) v49 28) v123 44) v38 11) 43) v111 107) v112 4) v41 16) 48) 36) 84) 106) 39) v240 116) v57 60) 52) v446 100) 112) v8 40) v22 176) v64 184) 140) v647 76) v49 28) v123 44) v38 11) 43) v111 107) v112 4) v41 16) 48) 36) 84) 106) 62) 106) v22 176) 140) v647 76) v49 28) v123 44) v38 11) 43) v111 107) v112 4) v41 16) 48) (R (R (R (R v47 (R v159 (R (R v13 (R (R (R v1 (R v425 (R v216 (R (R (R v530 (R (R v48 (R v208 v53 118) 54) v922 94) 78) v196 55) v65 128) 119) 74) 126) v604 111) v56 110) 103) v275 62) 47) 46) v387 39) v244 122) v88 112) 108) v8 40) 106) v781 90) v22 176) v64 184) 140) v647 76) v49 28) v123 44) v38 11) 43) v111 107) v112 4) v41 16) 48) v23 64) 48
    have v1194:= R v5 v928 26
    have v137:= R v152 (R (R v996 (R v10 (R v152 (R (R (R (R v12 (R (R (R (R (R (R v1 (R (R v10 (R (R (R v780 v158 112) v8 40) v71 122) 106) (R (R (R (R v51 (R (R (R (R v16 (R v995 (R v588 v42 96) 84) 23) v458 87) v22 176) v178 160) 140) v387 39) v96 76) v88 112) 108) 126) (R v996 (R (R v152 (R (R (R v12 (R v10 (R (R v996 (R (R (R v12 (R v152 (R (R (R (R (R v51 (R v995 (R (R (R v1194 v335 90) v42 96) v178 160) 84) 140) v38 11) v112 4) v41 16) v123 44) 48) 43) v111 107) v49 28) 92) (R (R v10 (R (R (R (R (R (R (R v2 (R v95 (R v175 (R v5 (R (R (R (R v47 v902 176) v456 112) v56 46) v116 52) 26) 110) 122) 20) v493 90) v16510 74) v131 84) v41 16) v123 44) v8 40) 106) v96 108) 76) 106) 43) v111 107) v112 4) 48) v49 28) 92) 62) v38 11) v112 4) v41 16) v123 44) 43) v111 107) v49 28) v8 40) 48) 106) 92) v23 64) 48
    have v330:= R v15 v1022 100
    have v115:= R (R v330 v25 36) v1023 104
    have v1050:= R v13 v171 39
    have v665:= R (R v12 v445 43) (R (R v1249 v7250 123) v445 43) 107
    have v228:= R (R v130 v57 36) v1047 116
    have v1049:= R v78 (R v14 v165 54) 110
    have v54:= R v12 v399 107
    have v291:= R (R v1050 v106 103) v85 100
    have v251:= R v34 (R (R (R (R v13 (R v16 (R v809 v106 104) 87) 103) v1035 119) v2342 23) v362 39) 55
    have v1055:= R (R v4 v1049 112) (R (R v11 (R v14 v69 54) 38) v83 102) 104
    have v562:= R v4 (R (R (R (R v1055 v62 80) v115 40) v166 108) v18 128) 112
    have v1058:= R v4 (R (R v54 (R (R (R (R (R v562 (R (R (R (R v44 (R v78 (R (R (R (R (R (R v13 (R v50 (R v171 (R (R (R v21 v1056 94) v1057 88) v446 84) 100) 93) 39) v172 95) v256 78) v63 79) v66 103) v290 109) 110) 111) v291 104) v31 164) v182 148) 184) v132 92) v62 80) v115 40) v18 128) 43) v166 108) 112
    have v1059:= R v13 v216 103
    have v708:= R (R v1059 v1035 119) v339 39
    have v821:= R v2 (R v2728 (R v190 (R (R v268 v564 87) v565 91) 88) 83) 84
    have v1062:= R (R v157 (R v144 v402 111) 79) v403 110
    have v1063:= R (R v54 (R v74 (R v94 (R v1062 v2772 107) 122) 123) 43) v18 128
    have v1070:= R (R v3 (R (R v4 (R (R v10 (R (R (R v2 (R (R (R (R v90 (R v60 (R (R v821 (R v122 (R (R v77 (R v1063 v565 91) 83) v202 88) 86) 82) v203 11) 75) 74) v240 116) v131 92) v75 68) 84) v116 20) v166 108) 106) v62 80) 112) v81 90) 76) v137 12
    have v1072:= R v4 (R (R (R (R (R v3 (R v10 (R (R (R v1 (R (R v5 (R (R (R (R v562 (R v90 (R v60 (R (R (R (R (R (R (R (R (R v238 (R (R (R (R v135 (R v144 (R (R (R (R v568 (R v157 v2915 91) 25) v63 79) v128 107) v149 58) 111) 122) (R v1 (R (R (R v10 (R (R (R (R (R v341 (R v43 (R v11 (R (R v368 (R v241 (R (R (R v405 (R (R (R v117 (R v2885 v222 36) 3) v2888 162) v1067 129) 141) v2892 2) v567 45) 34) 37) v670 50) 38) 58) 61) (R (R v1085 v506 16) v658 78) 14) v110 102) v165 54) v269 46) 106) v234 6) v37 30) 62) 110) v569 29) v369 15) 31) v37 30) v203 11) v448 10) v672 154) v1069 142) v310 166) v84 190) v120 160) 75) 74) 184) v132 92) v62 80) v115 40) 26) v81 90) 62) v158 126) v166 108) 106) 76) v137 12) v1070 52) v73 68) v18 128) 112
    have v573:= R v4 (R (R (R v78 (R v217 v93 70) 104) v69 38) v165 110) 112
    have v581:= R (R v3 (R (R v5 (R (R v4 (R (R v3 (R v10 (R (R (R v1 (R (R (R v3 (R (R v5 (R v4 (R v10 (R (R (R (R (R v4 (R (R v3 (R v10 (R (R (R v1 (R (R v5 (R (R (R (R (R (R v4 (R (R v3 (R v10 (R (R (R v1 (R (R v5 (R (R (R (R v54 (R (R (R (R (R v39 (R (R v1505 v120 184) v326 164) 160) v37 30) (R v39 (R (R v1049 v120 184) v85 104) 160) 100) v37 30) v1058 96) 43) v18 128) v62 80) v115 40) 26) v81 90) 62) v158 126) v166 108) 106) 76) v137 12) 112) (R (R (R (R v39 (R v1055 v120 184) 160) v37 30) v1072 96) v18 128) 4) v1070 52) (R v4 (R (R v3 (R v10 (R (R (R v1 (R (R v5 (R (R (R (R (R (R v289 (R (R v14 (R (R (R v135 (R v11 (R (R v788 v83 104) v814 128) 102) 122) v69 38) v165 110) 54) v664 184) 188) v228 52) v561 58) v665 59) v62 80) v115 40) 26) v81 90) 62) v158 126) v166 108) 106) 76) v137 12) 112) 60) v62 80) v115 40) 26) v81 90) 62) v158 126) v166 108) 106) 76) v137 12) 112) (R (R (R v4 (R (R (R v1 (R (R (R v54 (R (R (R (R (R (R (R (R v14 (R (R (R (R (R v827 (R (R (R (R v44 (R v78 (R (R (R (R (R (R (R v11 (R v13 (R v50 (R v368 (R v43 (R v341 (R (R (R (R (R v405 (R v1082 v3187 189) 141) v1083 125) v572 57) v826 45) v679 53) 61) 58) 37) 93) 39) 38) v256 78) v269 46) v63 79) v66 103) v290 109) v788 102) 110) 111) v569 29) v505 63) v291 104) 31) v31 164) v310 166) v84 190) v120 160) 184) v37 30) v506 14) v828 15) v1058 96) v115 40) v311 6) v309 4) 43) v573 54) v18 128) 62) v62 80) v166 108) 112) (R (R (R v2 (R (R (R (R v90 (R v60 (R v74 (R v94 (R (R (R v1062 v30 91) v32 107) v203 11) 122) 123) 75) 74) v240 116) v131 92) v75 68) 84) v228 60) v116 20) 52) v18 128) 16) v62 80) v158 126) v166 108) 106) 112) 26) v81 90) 76) v137 12) v19 64) 62) v158 126) v166 108) 106) 76) v137 12) 112) v313 28) 26) v81 90) 76) v137 12
    have v1098:= R v5 (R v3 (R v50 (R v1056 (R (R v837 (R v157 v203 11) 75) v75 68) 84) 93) 76) 26
    have v1115:= R (R v5 v313 26) v81 90
    have v415:= R (R (R v3 (R v10 (R v4 (R (R (R v1 (R (R v4 (R (R v3 (R v10 (R (R (R v581 (R (R (R v4 (R (R v3 (R v10 (R (R (R v1 (R (R v5 (R v581 (R (R (R (R v54 (R (R (R v845 (R v135 (R v175 (R v144 (R v78 (R (R (R (R (R (R (R (R (R (R (R (R v50 (R v217 (R (R (R (R v14 (R (R (R (R (R v827 (R v39 (R v43 (R v568 (R (R (R (R (R (R (R v405 (R v1096 (R v579 v3956 169) 41) 141) v401 57) v556 11) v3962 45) v506 14) v1112 59) v369 15) 25) 46) 16) 31) v543 171) v672 154) v84 190) v120 160) 184) v37 30) (R v50 (R v4 (R (R v5 (R v3 (R (R (R (R (R v562 (R (R v60 (R v21 (R (R (R (R v693 (R v157 (R v7 (R (R (R (R v2 v455 84) v411 20) v565 83) v122 82) 22) 91) 18) v272 86) v203 11) v672 154) 94) 75) v37 30) 184) v172 95) v132 92) v166 108) v62 80) 76) 26) v18 128) 112) 93) 96) v285 29) 38) 93) v174 88) v79 68) v93 70) v63 79) v201 47) v290 109) v128 107) v583 78) v448 10) v149 58) v836 35) 104) 111) 74) 122) 36) (R v10 (R (R v3 (R v4 (R (R (R (R v1 (R (R (R v54 (R (R v5 (R v581 (R (R (R (R v11 (R (R (R v14 (R (R (R (R (R v827 (R v39 (R v43 (R v341 (R (R (R (R (R (R (R (R v368 (R (R (R v405 (R (R (R (R v296 (R v692 (R v3866 (R (R (R (R v1110 (R v1105 v1104 3) 19) v3863 35) v227 55) v1111 59) 36) 39) 51) v3871 172) v3873 165) v843 177) 141) v567 45) v1106 53) 37) v572 57) v670 50) v842 60) v506 14) v311 6) v569 29) v369 15) 61) 58) 16) 31) v3891 179) v310 166) v84 190) v120 160) 184) v37 30) (R v10 (R v4 (R (R v11 (R (R (R (R (R v3 (R (R (R (R v1 (R (R (R (R v5 (R v581 (R (R (R (R v562 (R (R (R (R (R (R (R v43 (R v341 (R v95 (R (R (R (R (R v94 (R v129 (R (R (R (R (R v21 (R (R (R v3 (R v10 (R v4 (R (R (R (R v581 (R (R v5 (R (R v1 (R (R v54 (R (R v562 (R (R (R (R (R (R (R v341 (R (R v43 (R (R v129 (R (R (R v1103 (R (R (R (R (R (R v94 (R (R v21 (R (R (R (R (R v905 (R v95 (R (R (R (R (R (R (R (R v11 (R (R v238 (R (R (R v16 (R v1098 (R (R (R (R v44 (R v580 (R (R (R (R v15 (R v13 (R (R v1097 (R (R v689 (R v688 (R v3689 (R v3687 (R v3685 (R v3683 (R v3681 (R (R (R (R (R (R (R (R (R (R v7152 (R (R v7148 (R (R v7144 (R v734 (R v7141 (R (R v7138 (R v892 (R v7135 (R (R v7131 (R v891 (R v7128 v7129 794) 285) 784) v7134 29) 774) 14) 764) v590 78) 754) 79) 744) v7147 271) 733) v7151 270) 723) v7155 724) v7157 734) v7159 745) v7161 755) v7163 765) v7165 775) v7167 785) v7169 795) (R v3677 (R v3675 (R v3673 (R v3671 (R v3669 (R v3667 (R v3665 (R (R (R v13 (R v1096 (R v237 (R (R v579 (R (R v117 v925 129) v364 3) 169) v1095 45) 7) 41) 39) (R (R v345 (R v683 v3657 37) 6) (R (R v368 v3654 37) v3656 6) 7) 47) (R (R (R (R v840 (R v409 (R v839 (R (R (R (R v3628 (R (R v3624 v3625 886) v3627 896) 301) v3631 907) v3633 45) v3635 918) 307) 125) 309) v227 51) v52 119) v315 53) 55) 875) 865) 855) 845) 835) 825) 815) 805) 713) 703) 692) 682) 671) 661) 258) v454 2) 34) v836 35) 39) 36) v203 11) v106 103) v85 100) 75) 104) v376 71) v63 111) v690 93) 79) 87) v369 15) v410 23) 31) v1072 4) 38) v110 102) v310 166) v182 148) v691 136) v31 164) v543 171) v448 10) 74) 306) v670 50) v32 107) v215 59) v30 91) 94) v841 88) 116) v172 95) v316 109) v256 78) v1101 929) v1102 939) 313) v572 57) (R v4 (R (R (R (R v238 v312 64) v37 30) v505 31) (R (R (R (R (R v44 (R (R (R v15 (R v13 (R v237 v836 35) 39) 36) v106 103) v85 100) 104) v508 7) v3607 111) v3609 47) v1093 55) 16) 112) 63) 123) v842 60) 58) v456 122) 61) v84 190) v37 30) v573 54) v269 46) v544 167) v120 160) 184) v132 92) 43) v18 128) 62) v158 126) 26) v81 90) 44) v115 40) v62 80) v166 108) 112) 106) 76) v137 12) (R (R (R (R (R (R v368 (R v1098 (R (R (R (R v44 (R (R (R v580 (R v15 (R (R v3786 (R v1091 (R (R v405 (R v1105 (R (R v296 v1104 51) v843 177) 3) 141) v3784 29) 25) 19) v203 11) 36) 75) v85 100) v99 71) 104) v63 111) v567 45) v1106 53) 79) 37) v506 14) v3801 31) v828 15) v309 4) v311 6) 16) 94) v30 91) v215 59) v32 107) v841 88) 123) 116) v448 10) v572 57) v670 50) v842 60) 74) 61) 58) v456 122) v182 148) v3826 155) v310 166) v84 190) v37 30) 184) v172 95) v132 92) v115 40) 44) 26) v81 90) v573 54) v18 128) 62) v158 126) v62 80) v166 108) 76) v137 12) v269 46) v256 78) v316 109) 38) v110 102) 112) 106) 96) 38) v110 102) v269 46) v115 40) 44) 26) v81 90) 43) v573 54) v18 128) 62) v158 126) v62 80) v166 108) 112) 76) v137 12) 106) 110) v573 54) 43) v18 128) v62 80) v115 40) 44) 26) v81 90) 62) v158 126) v166 108) 106) 76) v137 12) 112) (R (R (R v2 (R (R (R (R v90 (R v60 (R v821 (R (R v122 (R (R v77 (R (R v4 v1063 112) v565 91) 83) v202 88) 86) v203 11) 82) 75) 74) v240 116) v131 92) v75 68) 84) v116 20) v4060 60) 52) v62 80) 44) v81 90) v166 108) 106) 76) v137 12) 112) v19 64) 62) v158 126) v166 108) 112) 106) 76) v137 12) (R (R v3 v1115 76) v137 12) 28
    have v1119:= R (R (R v14 (R (R (R v238 (R v92 (R (R (R v16 v458 87) v70 39) v410 23) 47) 31) v17 176) v120 160) 184) v9 16) v8 40
    have v192:= R v15 v846 100
    have v698:= R (R (R v7 (R v11 (R v217 v113 70) 102) 86) v69 38) v125 22
    have v1123:= R (R (R v1122 v230 118) v113 86) v93 104
    have v1125:= R (R (R v1124 (R v11 v1123 102) 70) v271 38) v4260 47
    have v1274:= R v1 (R (R (R (R (R v43 (R v1125 v4261 16) 46) v17 176) v84 190) v8 40) v698 54) 62
    have v513:= R (R v3 (R (R (R v3 (R v10 (R (R (R v1 (R (R v5 (R v192 (R v415 (R (R v54 (R (R (R v135 (R v175 (R (R (R (R (R (R (R (R v39 (R v460 (R v1125 v61 176) 46) 160) v37 30) v9 16) (R v1 (R (R v3 (R v54 (R (R v5 (R (R (R v3 (R v192 (R (R (R (R (R (R v14 (R v48 (R (R (R (R (R v2 (R (R v837 (R v190 (R v77 (R (R v157 (R v122 (R v268 (R (R (R (R v695 (R v21 v1121 94) 85) v4222 23) v376 71) v696 95) 87) 86) 79) v203 11) 83) 82) 75) v75 68) 84) v697 119) v177 116) v414 88) v116 20) 55) 52) (R (R (R v5 (R (R (R (R (R v238 (R v568 (R (R (R (R v16 (R v458 v413 39) 87) v556 11) v1112 59) v410 23) 25) 31) v543 171) v672 154) v17 176) v120 160) 26) v220 44) v9 16) 184) v4244 91) v585 107) v8 40) v62 80) 36) 76) v37 30) v132 92) 26) v18 128) 43) 76) v698 54) 62) 96) v698 54) v583 78) v448 10) v149 58) 74) 122) (R v3 (R (R v192 (R v54 (R (R (R (R (R (R (R v39 (R (R (R v92 v514 47) v120 184) v61 176) 160) v37 30) v9 16) (R v3 (R (R (R (R (R (R v54 (R (R (R (R v330 (R (R v1119 v220 44) (R (R (R (R v2 (R v94 (R (R v90 v403 74) v75 68) 122) 84) v177 116) v228 60) v116 20) 52) 36) v459 104) v165 54) v56 46) 43) v166 108) v37 30) v132 92) v18 128) v62 80) 76) 96) v56 46) v8 40) v220 44) 43) 36) v166 108) 76) 110) v220 44) 43) v8 40) 48) 36) 26) v81 90) 62) v158 126) v166 108) 106) 76) v137 12) v1115 28) 76) v137 12
    have v593:= R v3 (R (R (R (R v2 (R (R (R v90 (R v94 v403 122) 74) v240 116) v75 68) 84) v228 60) v116 20) v96 108) 76
    have v1088:= R v185 v1149 111
    have v1150:= R v464 (R (R v12 (R v1088 v32 123) 107) v4978 43) 47
    have v595:= R (R v857 v1150 44) v56 46
    have v863:= R (R v11 (R (R v3 (R (R (R (R (R (R (R (R v14 (R (R v7 (R (R v21 v231 88) v179 94) 86) v33 22) 54) (R (R (R v595 v9 16) v17 176) v8 40) 184) v593 52) v1152 95) v132 92) v150 80) v8 40) v96 108) 76) v65 128) 38) v347 102
    have v858:= R v1153 v1154 19
    have v704:= R v12 (R v860 v592 75) 107
    have v1156:= R (R (R v580 (R (R v1059 v413 39) v203 11) 75) v1155 111) v215 59
    have v787:= R (R v167 v328 100) v73 4
    have v861:= R v3 (R v704 (R (R (R v13 (R v60 (R v787 v20 35) 68) 39) v402 75) v400 103) 43) 76
    have v516:= R v15 (R v1022 v186 104) 100
    have v706:= R v5174 (R v1122 v93 104) 70
    have v668:= R v12 (R (R (R v50 (R v185 v552 111) 109) v32 123) v704 79) 107
    have v146:= R v11 v706 102
    have v109:= R (R v146 v205 118) v69 38
    have v880:= R (R (R (R v146 (R (R v7 (R (R v322 (R (R v723 v231 88) v366 109) 125) v179 94) 86) v33 22) 38) v109 62) v53 118) v45 128
    have v86:= R v415 (R (R (R v3 (R (R v5 (R (R (R v3 (R (R v5 (R v10 (R (R (R v415 (R (R (R v135 (R v175 (R (R (R (R (R v1 (R (R (R (R (R v460 (R v39 (R (R (R (R v11 (R v693 (R v14 (R v516 (R v706 (R (R (R v230 (R v2 (R (R (R (R v190 v852 82) v202 88) v131 92) v75 68) 84) 86) v177 116) v116 20) 118) 36) 52) 18) 102) v120 184) v1161 154) v271 38) 160) 46) v37 30) v9 16) (R v1 (R (R v5 (R v3 (R (R (R (R (R (R (R (R v14 (R v48 (R (R (R (R v2 (R v194 (R (R v837 (R (R (R v74 (R v190 (R v77 (R (R (R v122 (R (R v268 (R v12 (R v157 (R v693 (R (R (R (R (R (R (R (R (R v409 v708 63) v1156 125) v5261 171) v402 111) v376 71) v1160 15) v220 44) v378 119) v87 95) 154) 79) 43) 87) v709 18) 86) v30 91) v32 107) 83) 82) 123) v203 11) v240 116) 75) v75 68) 36) 84) v414 88) v228 60) v116 20) 55) 52) (R v3 (R v1 (R (R (R v43 (R (R v11 (R v706 (R v230 (R (R (R (R (R (R (R v238 (R (R v21 v393 95) (R (R (R v1 (R (R (R v43 (R (R v11 (R v516 (R v706 (R v230 (R (R v668 (R v275 v220 44) 43) v272 93) 86) 118) 36) 102) v271 38) 46) v8 40) v96 108) 62) v84 190) v17 176) 94) 31) v9 16) v150 80) v132 92) v260 128) v120 160) v231 88) 86) 118) 102) v271 38) 46) v84 190) v109 54) 62) 76) 184) v37 30) v260 128) v132 92) v150 80) v8 40) v96 108) 76) 26) v109 54) 62) 96) v109 54) 62) v583 78) v448 10) v149 58) v71 126) 74) 122) (R (R v3 (R (R v5 (R v10 (R (R (R v415 (R (R (R v10 (R v415 (R (R (R v3 (R (R v5 (R (R (R (R v1 (R (R (R (R v39 (R (R v47 v1150 44) v61 176) 160) v37 30) v9 16) (R v1 (R v10 (R v415 (R (R (R v3 (R (R (R (R (R (R (R (R (R v34 (R v14 (R (R (R (R (R v13 (R v7 (R v11 (R (R (R (R (R (R (R (R v176 (R v21 (R (R (R (R (R v60 (R v15 (R v50 (R (R (R (R v214 (R v12 (R (R (R (R v413 (R v464 v187 176) 171) v220 44) v514 47) v215 59) 43) 123) v592 107) v402 111) v203 11) 79) 36) 75) v272 93) v9 16) v186 100) v79 68) 94) 104) v172 95) v113 70) v856 109) v1147 78) v231 88) v52 119) v339 63) 102) 86) 39) v205 118) v69 38) v125 22) v170 103) 54) 55) v593 52) (R (R (R v3 (R (R (R v1 (R v10 (R v415 (R (R (R (R (R (R (R (R (R v3 (R (R (R v5 (R v1 (R (R (R (R v10 (R v415 (R (R (R (R v43 (R (R (R v95 (R v94 (R v129 (R (R (R (R v12 (R (R v3 (R v15 (R v330 (R (R (R v60 (R v703 (R (R v157 v854 79) v203 11) 109) 75) v186 102) v328 68) 104) 100) 76) (R (R v1119 v177 52) v220 44) 36) 43) v30 91) v32 107) v583 78) 123) 116) 74) v561 60) v149 122) 58) v513 112) v96 108) v56 46) 48) 106) v37 30) v260 128) v132 92) 62) 26) v81 90) v150 80) 76) v137 12) v84 190) (R (R (R (R v7 (R v11 (R (R (R (R (R (R v176 (R v21 (R (R (R (R (R v60 (R v15 (R v47 (R v50 (R (R v12 v592 107) v220 43) 79) 44) 36) 75) v272 93) v9 16) v186 100) v79 68) 94) 104) v172 95) v113 70) v856 109) v1147 78) v231 88) 102) 86) v205 118) v69 38) v125 22) 54) v17 176) v8 40) v513 112) v96 108) v56 46) 48) 106) 62) v150 80) v132 92) 76) v137 12) v260 128) 184) v260 128) v132 92) v150 80) v8 40) v513 112) v96 108) 76) v137 12) v56 46) 48) 106) 62) 96) 62) v8 40) v513 112) v96 108) 26) v81 90) 76) v137 12) v56 46) 48) 106) (R (R (R (R (R (R (R v595 (R (R (R (R (R v105 (R (R v39 (R (R (R (R (R (R (R v16 (R v7 (R (R (R (R v16 (R (R (R (R (R v3 (R (R (R (R v14 (R v34 (R (R (R v348 (R (R v50 (R (R v197 (R v704 (R (R (R v15 (R (R (R v2 (R v60 (R (R v1153 v705 91) v1154 19) 75) 20) v328 68) v194 84) 100) (R v3 (R v704 (R (R v214 (R v1156 v32 107) 123) v861 111) 43) 76) 36) (R (R (R (R (R (R v129 (R v2 (R v858 v30 91) 20) 123) v194 84) v859 60) v220 36) v71 122) v65 128) 44) 43) 83) v376 71) 79) v189 93) 125) v378 119) v53 118) 55) 54) v593 52) v8 40) v96 108) 76) v71 122) v65 128) v467 109) v416 78) 87) (R (R (R v50 (R (R (R v348 (R v695 (R (R v48 v378 55) v53 54) 119) 118) v407 85) v189 125) 93) v1158 79) v224 71) 80) (R v16 (R (R (R (R v2 (R (R v14 (R v34 (R (R (R v348 (R (R v50 (R (R v197 v858 83) v376 71) 79) v189 93) 125) v378 119) v53 118) 55) 54) v116 52) 20) v131 84) v162 91) v65 128) 87) 92) v457 88) 86) 87) v492 94) v862 22) v37 62) v369 15) v393 95) v588 23) 30) v851 63) 31) v17 184) v187 171) v72 164) v61 160) 176) v9 16) v863 96) v416 78) v467 109) v65 128) v71 122) 126) v8 40) 48) v513 112) v96 108) 106) 26) v81 90) 76) v137 12) 110) v8 40) 48) v513 112) v96 108) 106) 26) v81 90) 76) v137 12) v313 28) 26) v81 90) 76) v137 12) v23 64) 48
    have v1374:= R (R (R v50 (R v21 v272 94) 93) v172 95) v63 79
    have v1313:= R v698 v165 110
    have v526:= R (R v157 v696 79) v1223 91
    have v792:= R v12 v185 107
    have v437:= R (R v157 v402 79) v203 11
    have v899:= R v1 (R (R (R (R (R v14 (R v129 (R (R v43 v561 58) v84 190) 60) 184) v456 122) v269 46) v165 54) v37 30) 62
    have v1251:= R (R v74 v228 60) v177 116
    have v1252:= R (R v899 v1251 52) v30 123
    have v278:= R v4 (R (R v10 (R v4 (R v192 (R (R (R v5 (R (R v6 (R (R v1252 v115 40) v162 92) 91) v86 27) 26) v81 90) v158 126) 36) 112) 106) v18 128) 112
    have v478:= R v10 (R (R v5 (R (R v6 (R (R (R v192 v1252 36) v115 40) v162 92) 91) v86 27) 26) v81 90) 106
    have v264:= R v12 (R (R v12 v860 107) v818 75) 107
    have v1256:= R v176 v205 118
    have v1260:= R (R v1 (R v10 (R v278 (R (R (R (R (R v6 (R v264 (R (R v15 (R v130 (R v330 (R (R (R (R v11 (R v13 (R (R (R v464 v1118 176) v70 47) v69 54) 39) 38) v212 103) v420 52) v516 102) 104) 116) 100) (R (R v6 (R v264 (R (R (R (R v5 (R v1 (R (R v10 (R v278 (R (R (R (R (R (R v275 (R (R (R (R v10 (R v278 (R (R v1 (R (R v6 (R v264 (R (R (R (R v275 (R (R (R (R v5 (R (R (R (R (R v6 (R v264 (R (R v1 (R v278 (R (R (R v5 (R (R (R v10 (R (R (R v2 (R (R v2 (R (R (R v275 v902 176) v220 44) v148 4) 20) v495 28) 20) (R (R v6 (R (R (R (R v5 (R v1 (R (R v10 (R v278 (R (R (R (R (R (R (R v90 (R v12 (R (R (R v275 (R v129 (R (R (R (R v711 (R (R (R v238 (R v39 (R v716 (R (R (R v226 v900 125) v1255 119) v901 95) 61) 96) 31) v561 58) v419 28) 55) v17 184) v118 190) v61 160) 60) 176) v220 44) v403 122) 43) 74) (R (R (R v60 v10793 92) v75 68) v818 75) 107) v75 68) v115 40) v162 92) v9 16) v56 46) 48) 106) v37 30) 62) 26) v81 90) v478 112) v30 123) 91) v86 27) 84) v593 52) 106) v115 40) v162 92) 26) v81 90) v9 16) 48) 62) v478 112) 43) 91) v86 27) (R (R (R (R v39 (R v74 (R (R (R v1303 v8911 52) v7424 100) v7435 107) 116) 96) (R v928 v618 96) 60) v40 4) v141 28) 12) v162 92) v37 30) 26) v81 90) v30 123) v61 160) 176) v478 112) v115 40) v220 44) 43) 91) v86 27) 62) v9 16) 48) 106) (R (R (R (R v39 (R (R v129 (R (R (R v43 (R v11 v1256 102) 54) v380 38) v149 58) 122) v419 60) 28) v150 96) v124 104) v253 70) 80) v118 190) v61 160) 176) v220 44) v115 40) v162 92) v9 16) v56 46) 48) 106) v37 30) 62) 26) v81 90) v478 112) v30 123) 43) 91) v86 27) 36) 43) 91) v86 27) v115 40) v9 16) v56 46) 48) 106) 62) v478 112
    have v740:= R v1258 (R v739 v362 39) 54
    have v1261:= R (R v464 v1291 47) v17 176
    have v741:= R v10 (R v278 (R (R (R (R v1 (R (R v1260 (R (R v15 (R v130 (R v330 (R (R (R v740 (R v13 v1261 39) 184) v212 103) v420 52) 104) 116) 100) (R v1260 (R (R (R v5 (R v1 (R (R v10 (R v278 (R (R (R (R v6 (R (R (R (R v464 (R (R (R v12 (R v792 v685 123) 107) v7519 111) (R (R v5651 v1003 47) v220 44) 43) 47) (R (R (R (R v740 (R (R (R (R v94 (R v43 (R (R (R v11 (R v7 (R (R (R v2 (R (R v10 (R (R v6 (R (R (R v94 (R (R v74 (R (R v5 (R v593 (R (R v39 (R (R v589 (R v594 v7523 83) 75) v279 88) 96) v141 28) 12) 26) v81 90) 123) v403 74) 122) v228 60) v162 92) 91) v86 27) 106) v75 68) 84) v116 20) (R (R (R v176 v124 104) v113 70) v205 118) 80) 86) 102) v125 22) v380 38) 54) 122) (R (R v94 v561 60) v149 122) 58) v228 60) v177 116) 52) v17 184) v118 190) v61 160) 176) v115 40) v162 92) 91) v86 27) v9 16) v56 46) 48) 106) v37 30) 62) 26) v81 90) v478 112) 63) 36) 63) v478 112) 62) v115 40) v9 16) v56 46) 48) 106
    have v1263:= R v10 (R v741 (R (R v11 (R (R v278 (R (R (R v595 (R (R (R v6 (R (R (R (R v129 (R (R v14 (R (R v7 (R (R (R (R (R v264 (R (R (R v5 (R (R (R (R (R (R v95 (R (R (R (R (R (R v10 (R v741 (R (R v11 (R (R v278 (R (R (R v595 (R (R (R v6 (R (R (R (R v129 (R (R v14 (R (R (R v264 (R (R (R v5 (R (R (R (R (R (R (R v39 (R v105 (R (R (R v348 (R (R v50 (R (R (R (R v60 (R v580 v161 71) 68) v861 111) v705 75) v1160 15) 79) v189 93) 125) v471 95) v492 94) 31) 30) v863 96) v467 109) v416 78) v61 160) v72 164) v419 28) 26) v81 90) v859 44) 43) v53 118) v69 62) 54) v228 52) 60) v30 123) v71 122) v162 92) 91) v86 27) v17 184) 176) v9 16) v158 112) 48) v115 40) 38) v347 102) 126) 106) (R v39 (R (R (R (R (R v394 (R v348 (R v208 (R (R v50 v423 109) v1277 93) 110) 125) 85) v492 94) v1158 79) v591 88) v253 70) 30) 80) v863 96) (R (R (R v204 (R v167 (R v249 (R (R (R (R (R v117 (R v289 (R (R v296 v5978 57) v528 177) 58) 129) v454 2) v7650 59) v7652 51) v388 3) 34) 35) 11) v7658 100) v40 4) 12) v416 78) v448 10) 74) v61 160) v22 140) v557 188) v72 164) v419 28) 26) v81 90) v859 44) 43) v184 53) v53 118) v69 62) v329 50) 86) v33 22) 54) v228 52) 60) v30 123) v71 122) v162 92) 91) v86 27) v17 184) 176) v9 16) v158 112) 48) v115 40) 38) v347 102) 126) 106
    have v295:= R (R v94 v228 60) v177 116
    have v1268:= R v10 (R v278 (R (R (R (R v741 (R (R (R v10 (R v741 (R (R v11 (R (R (R v278 (R (R (R v5 (R (R v6 (R (R (R v595 (R (R (R (R v129 (R (R (R v14 (R v34 (R (R (R v7 (R (R v15 (R (R (R v330 (R v2 (R (R (R (R v13 (R (R (R v16 (R (R v197 (R v226 (R (R (R v7717 (R v169 v1219 82) 18) v616 94) v518 19) 125) 83) v332 95) 87) v27 23) v52 119) 39) v212 103) v93 70) v99 71) 20) 104) v617 88) v194 84) 100) v1263 36) 86) v33 22) v53 118) 55) 54) v419 28) v228 52) 60) v17 184) v153 148) v30 123) 176) v115 40) v162 92) 91) v86 27) 26) v81 90) v9 16) 48) v71 122) v158 112) 38) v347 102) 126) 106) (R (R v15 (R v130 (R v330 (R (R (R v13 (R v362 v1261 184) 39) v212 103) v420 52) 104) 116) 100) v1263 36) 63) v158 112) 126) v115 40) v9 16) v56 46) 48) 106
    have v1266:= R v197 v138 83
    have v907:= R v14 (R v34 (R (R (R (R (R v11 (R v7 (R v13 (R (R (R (R (R v176 (R v16 (R v1266 v99 71) 87) 104) v27 23) v52 119) v202 88) v113 70) 39) 86) 102) v170 103) v125 22) v69 38) v205 118) 55) 54
    have v914:= R v1268 (R v278 (R (R (R v5 (R (R v10 (R (R (R v1 (R (R (R v15 (R (R v130 (R (R (R v2 (R v11 (R (R (R v39 (R v14 v120 184) 160) v69 54) v495 28) 38) 20) v420 52) v516 102) 116) v194 84) 100) (R (R v5 (R v1268 (R (R v1 (R (R (R v6 (R v264 (R (R (R v278 (R (R v10 (R (R (R (R (R (R v47 (R (R (R (R v39 (R v300 (R (R (R (R (R v2 (R (R v907 (R (R v906 (R (R (R (R v90 (R v43 (R v11 (R (R v1256 v124 104) v253 70) 102) 54) 80) v380 38) v149 58) v403 74) 122) v177 116) 52) v75 68) 84) v471 95) v495 20) v141 12) v419 60) 31) 28) v17 184) v118 190) v61 160) 176) v220 44) v115 40) v162 92) v9 16) v56 46) 106) v1267 112) 48) v260 96) v30 123) 43) 91) v86 27) v37 30) 62) v65 126) 128) 26) v81 90) 36) v37 30) 62) v65 126) v260 96) 106) v115 40) 26) v81 90) v9 16) 48) 128
    have v742:= R (R (R v1 (R v4 v158 112) 126) v23 48) v19 62
    have v1271:= R v237 (R v680 (R (R v1097 v7923 34) v337 4) 37) 7
    have v1164:= R v546 v328 68
    have v191:= R (R v74 v30 123) v18 128
    have v354:= R (R v5 (R (R v10 (R (R (R v135 (R (R (R v1 (R (R (R (R v15 (R v845 (R v130 (R (R (R v11 (R v14 (R (R v43 v84 190) v271 46) 184) 38) v420 52) v516 102) 116) 48) 100) (R (R (R v10 (R v135 (R (R v1 (R (R (R v5 (R (R (R (R v6 (R v264 (R (R (R (R v4 (R (R (R v6 (R v264 (R (R (R v10 (R v135 (R (R (R (R v5 (R v1 (R (R (R (R v175 (R (R (R v4 (R v1 (R (R (R (R v54 (R (R v346 (R v78 (R v13 (R (R (R (R (R (R (R v50 (R v217 (R (R (R v14 (R (R (R (R v43 (R v1272 (R (R v226 (R v1271 v52 55) 119) v1083 125) 61) 46) v31 164) v544 167) v84 190) 184) v1251 52) v545 95) 38) 93) v20 35) v85 100) v93 70) v290 109) v63 79) v201 47) 39) 104) 111) (R (R v1239 v66 111) v106 104) 103) 43) v30 123) v18 128) v109 54) 62) 112) (R (R v4 (R v1 (R (R v78 (R (R (R (R (R v217 (R v13 (R (R (R v48 (R (R (R (R v43 (R v1272 (R v237 (R (R v1271 (R (R (R (R (R (R (R v730 v7038 29) v7040 45) v7042 53) v7044 57) v259 51) v207 50) v911 15) 52) v7960 14) 7) 61) 46) v31 164) v544 167) v84 190) 184) v20 35) v339 55) 39) 38) v106 103) v85 100) v93 70) (R v4 (R (R (R v44 (R v13 v106 103) 104) v7269 39) v7271 111) 112) 47) 104) v109 54) 62) 112) v18 128) 63) v583 78) 74) v162 92) v62 80) v37 30) 62) 26) v81 90) v149 58) v71 126) 122) 106) v914 110) v742 64) 43) 91) v86 27) v115 40) 112) (R (R (R (R v275 (R v418 (R (R (R v14 (R v11 (R v146 (R (R (R v230 (R v2 (R (R (R (R v594 (R v181 (R (R (R v16 (R v13 v915 39) 23) v266 103) v138 87) 104) 83) v75 68) v113 70) v202 88) 84) 86) v116 20) v177 116) 118) 102) 52) v271 38) v17 184) 46) 176) (R v1 (R (R (R v14 (R (R v191 v228 60) v177 116) 52) v1274 184) v109 54) 62) 112) v220 44) v9 16) 48) v115 40) v162 92) 43) 91) v86 27) v149 58) v37 30) 26) v81 90) v109 54) 62) v71 126) 122) 106) v914 110) v742 64) 36) v109 54) v37 30) 62) v149 58) v71 126) 122) v914 110) v742 64) 106) v115 40) 26) v81 90
    have v1409:= R v1 (R (R v11 (R v146 (R v230 (R (R v181 (R (R v1050 v266 103) v186 100) 104) v113 70) 86) 118) 102) v109 54) 62
    have v439:= R (R (R v16 (R v695 v407 85) 87) v27 23) v52 119
    have v408:= R v1266 v332 95
    have v336:= R v4 (R (R v47 (R (R v34 (R (R (R v16 v408 87) v27 23) v52 119) 55) v17 184) 176) v9 16) 48
    have v1301:= R v10 (R (R v11 (R (R (R v1 (R (R v3 (R v5 (R v532 v456 122) 26) 12) v354 76) 62) v114 126) v89 40) 38) v110 102) 106
    have v1299:= R v43 (R v341 (R v8780 v1298 57) 61) 58
    have v1302:= R v119 (R v921 (R (R v12 (R (R v338 v1216 75) v685 123) 107) v16573 43) 11) 44
    have v1304:= R (R (R v2 (R (R v191 v240 116) v151 92) 84) v228 60) v116 20
    have v650:= R v16 (R v2 (R v1669 v1670 19) 20) 23
    have v624:= R (R v10 (R v175 (R (R v3 (R v620 (R (R v217 (R (R (R (R v5 (R v135 (R (R v6 (R (R (R v1 (R (R v1 (R (R (R (R (R (R v14 v1304 52) (R (R (R v39 (R v238 (R v43 (R (R (R (R (R v21 (R v78 v174 104) 88) v271 48) v901 95) v321 92) v280 128) 46) 31) 96) v84 190) v120 160) 184) v141 28) v37 30) v26 16) v89 40) 62) v1313 54) 62) v149 58) v158 126) 91) v86 27) 122) 26) v277 90) v449 80) v922 94) 38) v612 70) 78) 12) v354 76) 74) 106) (R (R v6 (R (R (R v3 (R (R v10 (R (R v11 (R (R (R (R v6 (R v14 (R (R v1301 (R (R v95 (R (R (R (R v2 (R (R v1302 v257 4) v145 28) 20) v194 84) (R v10 (R (R v3 (R v1301 (R (R v95 (R (R (R v6 (R (R (R v11 (R (R (R v14 (R (R (R (R (R (R (R (R v1 (R (R (R (R (R (R (R (R v733 v898 76) v97 10) (R v119 (R (R (R (R v2 (R (R v249 (R v167 (R (R (R (R v117 (R (R v1299 (R (R (R v7 (R (R (R v1242 (R v748 (R (R (R (R (R v50 (R v368 (R v345 (R (R v13 (R v206 v16214 111) 103) v8783 39) 7) 37) 79) v210 71) v93 104) v500 6) v417 93) 70) 89) v100 82) v202 88) 86) v470 94) v173 22) 30) v8797 186) 129) v8800 3) v1300 50) v454 2) 35) 34) v446 100) 84) v141 26) v655 60) v145 20) 28) 11) (R (R v3 (R (R v10 (R (R (R (R (R v6 (R (R (R v12 (R (R v185 (R (R (R (R (R v11 (R (R (R (R v129 (R v5 v188 90) 122) v899 26) v114 126) v89 40) 38) v110 102) (R (R (R v532 v460 122) v397 90) v8737 28) 92) (R v10 (R (R v11 (R (R (R (R v6 (R (R (R v5 v899 26) v1293 90) v321 92) 91) v86 27) v114 126) v89 40) 38) v110 102) 106) 96) v16034 128) 111) v685 123) 107) v896 60) v233 43) 91) v86 27) v269 46) v165 54) v114 126) 106) v26 16) 12) v354 76) 44) v40 4) v269 46) v256 78) v316 109) 62) v114 126) v26 16) v84 190) v64 140) v310 166) v691 136) v31 164) 184) v165 54) v89 40) 38) v110 102) v397 92) 91) v86 27) v97 10) 74) v188 122) 90) 12) v354 76) 106) 36) v97 10) 74) v188 122) 90) v64 140) 184) 91) v86 27) v165 54) v89 40) 38) v110 102) 106) v26 16) 12) v354 76) v1304 52) 91) v86 27) 110
    have v923:= R v4 (R (R v47 (R (R v12 (R v1088 v685 123) 107) v123 43) 44) v41 16) 48
    have v804:= R v4 (R (R (R (R v34 (R v14 (R (R (R (R (R v11 (R v7 (R v13 (R (R v176 (R (R (R (R (R v16 (R (R (R v2 (R v197 (R (R v250 v518 19) v145 28) 83) 20) v332 95) v336 84) 87) v174 88) v99 71) v27 23) v52 119) 104) v113 70) 39) 86) 102) v170 103) v125 22) v205 118) v69 38) 54) 55) v8 40) v40 4) v355 44) 48
    have v1218:= R v16 (R v303 v510 119) 23
    have v200:= R (R (R v924 v125 22) v205 118) v69 38
    have v855:= R (R v6 (R (R v3 (R (R v4 (R (R v10 (R (R v923 (R (R (R (R v14 (R (R v15 (R (R v2 (R (R (R (R v1 (R (R v95 (R v1302 v97 10) 74) v71 122) 126) v200 62) v257 4) v145 28) 20) v194 84) 100) (R (R v6 (R (R v3 (R (R v4 (R (R v10 (R (R v923 (R (R v34 (R v14 (R (R (R (R (R (R (R v1 (R (R (R (R v532 (R v95 (R v11 (R (R (R (R v119 (R v7 (R (R (R v2 (R (R (R v169 (R (R (R (R v455 (R (R (R v13 v1218 103) v138 87) v336 39) 83) v210 71) v154 68) v93 104) 70) v100 82) v202 88) 84) v361 94) v145 20) 86) 28) v33 22) v97 10) v397 92) 38) 74) 90) v53 118) v347 102) v71 122) 126) v804 62) v355 44) v40 4) v41 16) v22 140) v153 148) 54) 55) v17 184) 176) v56 46) 106) v8 40) 48) v624 112) 12) v354 76) 91) v86 27) 36) 54) v41 16) v22 140) v17 184) 176) v56 46) 106) v8 40) 48) v624 112) 12) v354 76) 91) v86 27
    have v1146:= R v747 (R v296 v9340 177) 134
    have v1320:= R v181 (R v190 v79 68) 104
    have v283:= R (R (R v10 (R v135 (R (R v1 (R (R v175 (R (R v3 (R v620 (R (R (R (R (R v5 (R (R v4 (R (R (R (R v6 (R (R (R (R v14 (R (R v2 (R v194 (R (R (R (R (R (R v119 (R v693 v14881 154) 140) (R v418 (R v119 (R (R (R (R (R v11 (R v39 (R v1320 (R (R (R v2 (R v7 (R v1318 v411 18) 22) 20) v231 86) v279 84) 88) 96) 102) v480 148) v178 160) v271 38) v852 82) 140) 46) 18) v355 44) v40 4) v240 116) v151 92) 36) 84) v116 20) 52) (R v1 (R v3 (R (R (R (R v43 (R (R v11 (R v181 (R (R v15 (R (R v119 v355 44) v40 4) 36) v186 100) 104) 102) v271 38) 46) v64 140) v84 190) v41 16) 12) 62) 184) v141 28) v37 30) 91) v86 27) v8 40) v41 16) 48) v624 112) 26) v277 90) v149 58) v97 10) v612 70) 78) 12) v354 76) 74) v109 54) 62) v71 126) 122) 106) (R (R v6 (R (R v3 (R (R v4 (R (R v10 (R (R v923 (R (R (R (R (R (R v855 (R (R v2 (R v194 (R (R (R (R (R (R (R v855 (R (R v2 (R (R v6 (R (R v10 (R v194 (R (R (R v6 (R (R v3 (R (R v4 (R (R v10 (R (R v855 (R (R v2 (R v194 (R (R (R (R (R (R v1 (R v4 (R v3 (R v10 (R v5 (R v532 (R v418 v149 58) 122) 26) 106) 12) 48) 62) (R (R v295 (R v906 v9280 123) 128) v188 122) 90) v228 60) v151 92) v240 116) v355 44) 36) 84) v116 20) 52) v56 46) 106) v8 40) 48) v624 112) 12) v354 76) 91) v86 27) (R (R v295 v65 128) v71 122) 126) 36) 106) v151 92) 91) v86 27) 84) v116 20) 52) (R (R v3 (R v10 (R v2 (R v194 (R (R (R v6 (R (R v1 (R (R (R (R (R (R v11 (R v7 (R v13 (R (R (R v176 (R (R v594 (R v190 (R (R (R (R v16 (R v5 (R v532 (R (R (R (R (R v345 (R v1027 (R v119 (R v716 (R (R (R v1146 v4864 57) v1290 14) v4876 2) 61) 10) 25) 6) v149 58) v141 28) v37 30) v294 7) 122) 26) 23) v709 18) v100 90) v138 87) 82) 83) v79 68) 104) v113 70) v202 88) 39) 86) 102) v1151 53) v170 103) v125 22) v205 118) v69 38) 62) v151 92) 91) v86 27) v40 4) 36) 84) 106) 12) (R (R (R (R v532 (R v295 (R v11 (R (R (R v7 (R (R (R v169 (R v190 v154 68) 70) v100 82) v202 88) 86) v33 22) v1316 94) 38) 128) 90) v53 118) v347 102) v71 122) 126) 54) v355 44) v259 51) v207 50) v240 116) v151 92) 36) 84) v116 20) 52) v41 16) v118 190) v22 140) v752 136) v751 154) 176) v56 46) 106) v8 40) 48) v624 112) 12) v354 76) 91) v86 27) 110) v742 64
    have v608:= R (R v724 v361 94) v100 82
    have v1325:= R v5 v608 90
    have v534:= R v10 (R v283 (R (R (R v3 (R (R v4 (R (R (R (R v47 (R (R (R (R (R (R (R v15 (R (R (R v12 (R (R (R v6 (R v167 (R v249 (R (R v14 (R (R v34 (R (R v1 (R (R (R (R (R v11 (R (R (R (R v7 (R v345 (R v117 (R (R (R (R (R (R (R v51 (R v105 (R (R v9664 v9665 23) v754 15) 31) 11) v61 160) v22 140) v263 71) (R (R (R (R v2 v1325 84) v141 26) v810 92) v145 20) 28) (R v7 (R v1 (R (R (R (R (R (R (R (R v21 (R (R v50 v14931 79) v14933 93) 95) v231 88) v179 94) (R v348 (R (R v619 (R v394 v1277 85) 93) v253 70) 125) 80) v179 94) v231 88) v1324 128) v321 92) 126) 86) 96) v9681 135) 129) 7) 86) v454 2) v9687 6) v33 22) 38) v53 118) v347 102) v416 78) v467 109) 126) v284 3) 55) v804 62) 54) v171 39) 34) 35) 91) v86 27) v244 122) 43) v91 107) v40 4) 36) v262 100) v725 74) v752 136) v153 148) v72 164) v17 184) 176) v56 46) v8 40) v41 16) 48) v88 112) 12) v96 76) v350 44) 108) 106
    have v607:= R v1 (R v3 (R v4 (R (R v47 (R (R (R (R (R v418 (R v119 (R v51 (R v341 (R (R (R (R v104 v1326 53) v388 3) v927 2) v572 57) 61) 11) 10) 58) v37 30) v141 28) v118 190) v22 140) 176) v41 16) 48) 12) 62
    have v1327:= R (R v724 v629 94) v100 82
    have v1213:= R v1299 (R v43 (R v341 (R (R (R v296 v1298 57) v1326 53) v9746 177) 61) 58) 186
    have v1207:= R v16 v138 87
    have v1328:= R v163 v30 123
    have v1333:= R (R v6 (R v283 (R v10 (R (R v15 (R v534 (R (R v2 (R (R (R (R (R (R v534 (R (R (R v6 (R v283 (R v10 (R (R v15 (R (R v2 (R (R (R (R (R v3 (R (R v4 (R (R (R (R v47 (R (R (R v12 (R v1 (R (R v1 (R (R v6 (R v283 (R v10 (R (R v15 (R v534 (R (R v2 (R (R (R (R (R (R (R v3 (R (R v4 (R (R (R (R v47 (R (R (R (R (R (R v12 (R (R v48 (R (R v5 (R (R v7 (R v1213 v173 30) 22) v1327 86) 90) v607 26) 55) v244 122) 43) v91 107) v40 4) v725 74) v118 190) v17 184) 176) v56 46) v8 40) v41 16) 48) v88 112) 12) v96 76) v350 44) v57 60) v207 50) v259 51) v151 92) 84) v36 20) 52) 36) v262 100) 106) 108) 91) v86 27) 62) (R (R (R (R (R (R v11 (R v7 (R v13 (R (R v176 (R (R (R (R v237 (R v77 (R v1207 v294 23) 83) 7) v79 68) v20 35) v70 47) 104) v113 70) 39) 86) 102) v170 103) v125 22) v205 118) v69 38) v462 55) 54) 62) 43) v91 107) v372 167) 176) v56 46) v8 40) v41 16) 48) v88 112) 12) v96 76) v350 44) v177 116) v151 92) 84) v36 20) 36) v262 100) 106) 108) 91) v86 27) v414 88) 52) (R v1328 v1324 128) 126) v244 122) v57 60) v177 116) v151 92) 84) v36 20) 52) 36) v262 100) 106) 108) 91) v86 27
    have v881:= R v1 v1213 62
    have v606:= R v5 v100 90
    have v630:= R v10 (R v283 (R (R (R v3 (R (R v4 (R (R (R (R v47 (R (R (R v15 (R (R (R v12 (R (R (R v6 (R (R v534 (R (R (R (R (R (R v2 (R v905 (R v839 (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R v6 (R v283 (R v10 (R (R v15 (R v534 (R (R v2 (R (R (R (R v4 (R (R (R v12 (R (R v3 (R (R v1 (R (R v1 (R (R v6 (R v283 (R v10 (R (R v15 (R v534 (R (R v2 (R (R (R (R (R (R (R v3 (R (R v4 (R (R (R (R v47 (R (R (R (R (R (R v12 (R (R v48 (R (R v5 (R v881 (R (R (R v7 (R v724 v100 82) 86) v470 94) v173 22) 30) 90) v607 26) 55) v244 122) 43) v91 107) v40 4) v725 74) v118 190) v17 184) 176) v56 46) v8 40) v41 16) 48) v88 112) 12) v96 76) v350 44) v57 60) v207 50) v259 51) v151 92) 84) v36 20) 52) 36) v262 100) 106) 108) 91) v86 27) 62) (R (R (R (R (R v11 (R v7 (R v13 (R (R v176 (R (R (R (R (R v4 (R (R v159 (R (R v39 (R (R (R v7 (R v5 (R v878 v202 88) 90) 86) v37 26) v173 22) 30) v61 160) 176) v9 16) 48) (R v190 (R v606 v141 26) 82) 28) v79 68) v70 47) v202 88) 104) v113 70) 39) 86) 102) v170 103) v125 22) v205 118) v69 38) 54) 62) v350 44) 12) v96 76) 43) v91 107) v8 40) 48) v88 112) v177 116) v151 92) 84) v36 20) 52) 36) v262 100) 106) 108) 91) v86 27) v1333 96) (R (R (R (R v11 (R (R v11 (R v6 (R (R (R (R (R (R v3 (R (R (R v48 (R (R v6 (R (R (R (R v3 (R v5 (R (R v119 (R v51 (R v39 (R v105 (R (R (R (R (R (R (R v689 (R v892 (R v934 (R v688 (R v933 (R v932 (R v931 (R v930 (R v929 (R v1335 (R (R v734 (R (R (R (R v718 v30 123) v9958 89) v9960 95) v690 93) 79) v1334 271) 725) 714) 704) 693) 683) 672) 661) 259) 270) 258) v754 15) v388 3) v473 75) v1172 25) v1337 14) v927 2) 31) 30) 11) 10) v141 28) 26) 12) v61 160) v22 140) v151 92) 91) (R (R (R v7 (R (R (R (R v345 v136 6) v817 40) (R v368 (R (R (R v13 (R (R (R (R (R v7 (R (R v724 (R v868 (R (R (R v1175 (R v50 (R (R v16 (R (R (R v197 v10005 95) v10007 119) v138 83) 87) v869 23) 79) 21) v417 93) v601 18) 89) 82) (R (R v1328 v1316 128) v151 92) 94) 22) v608 86) v151 92) v263 71) (R (R v1218 v564 87) v174 104) 88) 103) v1225 39) v263 71) 37) 7) v136 6) 22) v608 86) (R (R (R (R v119 (R v39 v9998 30) 10) v141 28) v61 160) v22 140) 26) 90) 55) v8 40) v41 16) 12) v472 166) v752 136) v517 150) v17 184) v151 92) 91) 38) (R (R v7 (R v1325 (R (R (R (R (R (R (R (R (R (R v3 (R (R v119 (R v51 (R v39 (R (R (R (R (R (R v689 (R v892 (R v934 (R v688 (R v933 (R v932 (R v931 (R v930 (R v929 (R v1335 (R v10065 (R (R v1342 (R v734 (R v1341 (R (R v1340 (R v891 (R v1339 (R (R v1181 v1373 786) v1338 796) 776) 285) 766) v690 93) 756) 79) 746) v1334 271) 735) 725) 714) 704) 693) 683) 672) 661) 259) 270) 258) v1182 29) v754 15) v388 3) v1337 14) v927 2) 30) 11) 10) v141 28) 12) v61 160) v22 140) v1343 736) v1344 747) v1345 757) v1346 767) v1347 777) v1348 787) v1349 797) 26) 86) v33 22) 54) 38) v347 102) v416 78) v467 109) 126) v1333 96) v1343 736) v1344 747) v1345 757) v1346 767) v1347 777) v1348 787) v1349 797) v1350 807) v1351 817) v1352 827) v1353 837) v1354 847) v1355 857) v1356 867) v1357 877) v1183 887) v1358 897) v1359 908) v151 92) 307) 306) 84) v259 51) v207 50) v177 116) v57 60) v36 20) 52) (R v10518 (R (R v1101 (R v840 (R (R v1103 v10513 57) v1102 313) 53) 939) v1372 309) 929) 919) 91) v86 27) v244 122) 43) v91 107) v40 4) 36) v262 100) v725 74) 176) v56 46) v8 40) v41 16) 48) v88 112) 12) v96 76) v350 44) 108) 106
    have v267:= R (R (R v163 v260 128) v30 123) v321 92
    have v755:= R (R (R (R v14 (R (R (R (R v733 (R v159 (R v167 v798 35) 47) 11) v31 164) v17 176) v64 140) 184) v8 40) v41 16) v40 4
    have v1366:= R (R v216 v196 119) v66 111
    have v1005:= R v13 v1366 103
    have v1078:= R v169 v100 82
    have v225:= R v13 (R v34 v1366 55) 103
    have v935:= R v225 v171 39
    have v0:= R v10 (R v283 (R (R v4 v88 112) (R (R v10 (R v283 (R (R (R (R v425 (R (R v10 (R v283 (R (R v3 (R (R (R v425 (R (R (R v4 (R (R v12 (R (R v15 (R (R (R v6 (R v755 (R (R (R (R v2 (R (R (R v283 (R v10 (R (R v15 (R (R (R (R v3 (R v4 (R (R v12 (R (R (R v425 (R (R v755 (R (R v2 (R (R (R (R (R (R (R v1 (R v275 (R (R (R (R v119 (R v48 (R (R (R v283 (R v10 (R (R v3 (R (R (R v425 (R (R (R v15 (R (R (R (R v4 (R (R (R v12 (R (R v1 (R v275 (R (R v119 (R (R v5 (R (R v48 (R (R (R v6 (R v755 (R (R v2 (R (R (R (R (R (R (R v881 (R (R v11 (R v146 (R v230 (R (R v1320 v113 70) v100 82) 86) 118) 102) v271 38) 46) (R v283 (R v10 (R (R v3 (R (R (R v425 (R (R (R v15 (R (R (R (R v4 (R (R (R v12 (R (R v1 (R v275 (R (R v119 (R (R v5 (R (R v48 (R (R v6 (R v755 (R (R v2 (R (R (R (R (R v7 (R (R (R v1242 (R v865 v1241 74) 122) (R v190 (R v596 (R (R (R (R (R (R v748 (R v874 (R v16 (R v181 (R v797 (R (R v1323 v915 39) v10208 119) 21) 38) 23) 85) 102) v138 87) v154 70) v161 71) v79 104) v417 93) 83) 68) 89) v100 82) 86) v470 94) v173 22) v177 116) v151 92) 84) v36 20) 52) 91) v86 27) 55) v17 184) 90) v141 26) 28) v22 140) 176) 62) v8 40) 43) v91 107) v41 16) 48) v88 112) v350 44) v40 4) 36) v262 100) v97 10) 74) v630 110) v244 122) 12) v96 76) 106) 108) 30) v57 60) v177 116) v207 50) v259 51) v151 92) 84) v36 20) 52) 91) v86 27) v118 190) 55) v17 184) 90) v141 26) 28) v22 140) 176) 62) v8 40) 43) v91 107) v41 16) 48) v88 112) v350 44) v40 4) 36) v262 100) v97 10) 74) v630 110) v244 122) 12) v96 76) 106) 108) (R (R v7 (R (R (R v146 (R v881 v271 46) 38) v173 30) v230 118) 22) v202 86) 88) v141 26) 55) 28) v17 184) v22 140) v118 190) 176) 62) v8 40) v41 16) v40 4) v57 60) v207 50) v259 51) 84) v36 20) 52) v97 10) 74) v630 110) v244 122) 43) v91 107) 48) 12) v350 44) v88 112) v96 76) 36) v262 100) 106) 108) (R (R v1361 v30 123) v65 128) 126) v151 92) 84) v177 116) v57 60) v36 20) 52) 91) v86 27) v350 44) 36) v262 100) 43) v91 107) 48) v88 112) v97 10) 74) v630 110) v244 122) 12) v96 76) 108) 106) (R (R v1 (R (R v146 (R (R v7 (R (R v208 (R v9589 v9590 125) 128) (R v3 (R (R v530 v1362 78) v361 90) 12) 94) 86) v33 22) 38) v53 118) 126) v109 62) 54) 74) v630 110) v244 122) v96 76) 108) 106) v23 64) 48) 108) 106
    have v301:= R v13 (R v216 v66 111) 103
    have v782:= R v12 (R v3 (R v10442 v473 11) 12) 43
    have v1201:= R v11 v176 102
    have v444:= R v2 v288 20
    have v434:= R v2 (R v5 (R v14934 v1219 18) 26) 20
    have v786:= R v39 v862 30
    have v998:= R v39 v492 30
    have v941:= R (R v21 (R v718 v10907 89) 94) v126 95
    have v1019:= R (R v348 v576 94) v189 125
    have v654:= R (R (R v2 v250 20) v518 19) v138 84
    have v876:= R v117 v6429 129
    have v340:= R v15 v877 100
    have v133:= R v4 v47 48
    have v598:= R v318 (R (R v50 v290 109) v889 79) 111
    have v1170:= R v122 v179 86
    have v1438:= R v2 (R (R (R v21 (R v190 v1170 82) 94) v79 68) v124 80) 84
    have v702:= R v345 v10489 136
    have v1375:= R (R v15 (R v4 (R (R v1 (R v0 (R (R v5 (R (R (R v11 (R (R (R v44 v1374 111) v358 109) v83 104) 102) (R (R (R (R v43 v1237 190) v524 46) v69 54) v25 40) 38) v319 58) 26) v629 90) 42) 62) v29 80) 112) 36) v501 78
    have v487:= R (R v15 (R (R v4 (R (R v1 (R (R v0 (R v54 (R (R (R v7 (R (R v14 (R (R (R (R v44 v577 111) v171 39) v291 104) v31 164) 184) v125 54) 22) v1375 86) v101 44) 43) 42) v19 64) 62) v29 80) 112) v25 40) 36) v246 30
    have v1376:= R v51 (R (R v935 v64 184) v121 164) 140
    have v756:= R v15 (R (R v0 (R (R (R (R v3 (R v12 (R v1376 v38 11) 43) 12) v195 107) v55 76) v631 44) 42) v25 40) 36
    have v1079:= R v0 (R v15 (R (R (R (R v935 v120 184) v326 164) v25 40) v101 44) 36) 42
    have v1378:= R (R (R (R v455 (R v129 (R v450 v511 90) 122) 82) v10687 10) v32 123) v268 83
    have v1379:= R v6 (R (R v4 (R (R (R (R v6 (R (R v4 (R (R v1 (R (R (R v54 (R (R v21 (R (R (R (R (R v238 (R (R (R v5 (R v7 (R v1377 (R (R (R (R v44 (R v169 (R (R (R v1374 (R v748 v357 102) 78) v205 54) v282 109) 118) 111) v154 70) v79 104) v100 82) 68) 86) 90) v173 22) v37 26) 30) v1079 160) v268 83) v87 87) v393 31) 95) v487 94) 43) v756 108) v19 64) 62) v29 80) 112) v42 92) 27) (R (R v3 (R (R (R v54 (R (R v90 (R v60 (R v21 (R (R (R (R v526 v1378 107) v87 87) v203 11) v404 78) 95) 75) 74) v487 94) 43) v75 68) v55 108) 76) v26 12) 16) (R v6 (R (R v4 (R (R (R (R v3 (R v5 (R (R (R (R v90 (R v60 (R v21 (R (R (R v526 (R (R (R v455 (R v129 v511 122) 82) v32 123) v268 83) 107) v87 87) v203 11) 95) 75) 74) v487 94) v75 68) v55 108) 90) 76) v313 26) v49 12) v29 80) 112) v42 92) 27) 28) v29 80) 112) v42 92) 27
    have v632:= R (R v756 (R v3 v26 12) 16) v55 76
    have v1380:= R (R v43 (R v5 v319 26) 58) v519 90
    have v633:= R v1 (R v0 (R v1380 v246 30) 42) 62
    have v490:= R v838 v304 28
    have v481:= R v2 (R (R (R v6 (R v16 v490 23) 27) v87 87) v126 91) 20
    have v1382:= R v0 (R v1 (R (R v4 (R (R (R (R v258 (R (R (R (R v54 (R v44 (R (R (R (R v13 (R (R v14 (R (R (R (R (R (R v21 (R (R (R (R v3 (R v5 (R (R v574 v381 44) v26 16) 26) 12) v938 28) v255 90) v132 76) 92) v481 95) v633 94) v182 148) v64 140) v84 190) 184) v247 40) 39) v66 103) v63 79) v282 109) 111) 43) v200 54) v85 104) v76 108) 100) (R v0 (R v1 (R (R v4 (R (R (R (R (R v15 (R (R (R (R v15 (R (R (R v1 (R (R v4 (R (R (R v0 (R v6 (R v1379 (R (R (R (R v54 (R (R (R (R v21 (R (R (R v16 (R (R (R v3 (R (R (R v51 v26 16) (R v16 (R (R (R v225 v726 39) v64 184) v1139 151) 23) 140) v38 11) 12) (R (R v60 (R v526 v203 11) 75) v10717 12) 76) v521 19) 23) v87 87) v393 31) 95) v10735 107) v101 44) v487 94) 43) v632 108) v304 28) v10742 68) 20) 27) 42) v19 64) v29 80) 112) (R v4 (R (R (R v0 (R (R (R (R (R (R (R (R v54 (R v11 (R (R v14 (R (R (R (R (R v2 (R v258 (R (R (R v44 (R (R (R v3 (R v50 (R (R (R (R v119 (R v51 (R v444 (R (R (R (R v5 (R v6 (R (R (R v865 v417 89) v519 94) v255 92) 91) 90) v10535 82) v38 27) v286 26) 18) 11) 10) v145 28) v381 44) v26 16) 93) 12) v63 79) v192 76) 111) v10550 36) v85 104) 100) 20) (R (R v0 (R v194 (R (R v245 v101 44) v446 100) 36) 42) v88 108) 84) v31 164) v182 148) v64 140) 184) v89 40) 38) 43) v10564 52) v316 109) v110 102) v256 78) v88 108) v1313 54) v669 74) 42) v19 64) v29 80) 112) 106) 62) v42 92) v25 40) 36) v134 100) (R (R v907 (R v21 (R (R (R (R v487 (R (R (R (R (R v167 (R (R v12 (R (R v11 (R v13 (R v206 (R (R (R v1380 v433 79) v170 54) v358 109) 71) 103) 102) v20 39) 43) v245 38) 35) v936 104) v937 111) v195 107) v631 44) 108) v246 30) v31 164) v84 190) 94) 184) v126 95) 91) v25 40) 36) v134 100) v42 92) v19 64) v29 80) 112) v382 46) 62) 42) 84) v19 64) v29 80) 112) v382 46) 62) 42
    have v28:= R (R v15 v420 100) v177 36
    have v634:= R v4 (R (R v1382 (R (R (R v2 (R v258 (R (R v1383 v76 108) v148 36) 100) 20) (R (R v1382 (R (R (R (R v4 (R (R v0 (R (R (R v15 (R (R (R (R (R v3 (R v117 (R (R (R v54 (R v90 (R v60 (R (R (R (R (R v21 (R (R (R (R v6 (R v157 v1378 107) 27) v87 87) v893 79) v126 91) 95) (R v0 (R v1 (R (R (R (R (R v7 (R (R v14 (R (R (R v43 (R v370 (R (R (R v10841 (R v5 v10840 90) 82) v10844 50) v319 26) 18) 58) v1140 150) v84 190) 184) v125 54) 22) v1375 86) v246 30) v19 64) v382 46) 62) 42) 94) v939 11) v404 78) v669 106) 75) 74) 43) v1381 146) v55 108) 129) 76) v223 2) v222 3) v148 20) v40 12) 36) v134 100) v42 92) 42) v29 80) 112) v234 6) v73 68) v627 40) 4) v28 52) 84) v73 68) 4) v28 52) 112
    have v940:= R v15 (R (R (R v4 (R (R v1 (R (R v0 (R v74 (R v54 (R (R (R v21 (R (R v582 (R v16 (R v171 (R (R v34 v31 184) v27 55) 164) 23) 39) v87 87) 95) v101 44) v487 94) 43) 123) 42) v19 64) 62) v29 80) 112) v634 116) v25 40) 36
    have v103:= R v446 v76 108
    have v1385:= R v4 (R (R (R (R v0 (R v1 (R (R v4 (R (R v15 (R v940 (R (R (R v12 (R (R v0 (R (R v940 (R (R v4 (R v1 (R (R v6 (R v1379 (R v632 v304 28) 20) 27) v19 64) 62) 112) v375 106) 108) v42 92) 42) (R (R v21 (R (R (R v15 (R (R v1 (R (R v0 (R v907 (R v267 (R (R (R (R (R v43 v739 54) v171 39) v160 58) v31 164) v84 190) 122) 184) 42) v19 64) 62) v25 40) 36) v398 95) v246 30) 94) v126 95) 91) 43) v195 107) v631 44) 108) 36) v29 80) 112) v382 46) 62) 42) v634 116) v42 92) v103 100) 112
    have v1386:= R (R v314 v511 90) v160 58
    have v1389:= R (R (R v1 (R v0 (R (R (R v3 (R v2 (R (R (R v94 (R v108 (R v90 (R v1386 v684 106) 74) 82) 122) v55 108) v722 92) 84) 76) v148 20) v40 12) 42) 62) v29 80) v73 68
    have v82:= R v15 (R v130 v76 108) 100
    have v164:= R (R (R (R v7 (R v11 v884 102) 86) v125 22) v69 38) v205 118
    have v1388:= R v1 (R (R v2 (R (R v0 (R (R (R (R (R (R (R (R v3 (R (R v12 (R v0 (R v1 (R (R (R v6 (R (R (R (R v51 (R (R (R (R v238 (R v43 (R v48 (R (R (R (R (R v16 (R v5 (R (R v409 (R (R v519 (R v580 v376 71) 79) v423 109) 125) v378 119) 90) 87) v319 26) v369 15) v410 23) v505 63) 55) 58) 31) v64 184) v615 190) v178 160) 140) v11144 75) v38 11) v49 28) 27) v19 64) v382 46) 62) 42) 43) v26 16) 12) v398 95) v246 30) (R (R v267 (R (R v314 (R v43 (R (R (R v190 (R v48 (R (R (R v206 (R v214 v52 119) 39) v708 63) v161 71) 55) 68) v84 184) v1387 82) 190) 90) v160 58) 122) v30 123) 91) v246 30) v398 95) v19 64) v382 46) 42) v42 92) 84) v164 54) 62
    have v1395:= R v4 (R (R v1 (R (R v0 (R (R v82 (R (R (R (R (R v0 (R v1 (R (R v4 (R (R (R (R v2 (R (R (R v2 (R (R v4 (R (R v1 (R (R v0 (R v15 (R (R (R v15 (R (R v4 (R v1 (R (R v0 (R v54 (R v940 (R (R (R (R (R v6 (R v3 (R (R v1376 v26 16) v38 11) 12) 27) v938 28) v132 76) v321 91) v101 44) 92) 43) 42) v19 64) 62) 112) v25 40) 36) (R (R (R (R (R v3 (R v12 (R (R (R (R v6 (R (R (R (R v267 (R v21 (R (R v314 (R (R v941 (R v7 (R (R v1288 v125 54) v473 11) 22) 75) v629 86) 90) v160 58) 94) 122) v321 92) v30 123) v126 95) 91) v632 27) v145 28) v26 16) 43) 12) v195 107) v55 76) v375 106) v631 44) 108) v25 40) 36) 42) v19 64) 62) v29 80) 112) v634 116) 20) v1385 84) (R (R (R (R (R v1308 (R v54 (R v44 (R v3 (R (R (R (R (R (R (R v14 (R (R (R (R (R v51 (R (R (R v21 (R v6 v321 91) 92) v38 27) v481 95) 11) v633 94) v182 148) v64 140) v84 190) 184) v145 28) v26 16) v63 79) v282 109) v101 44) v25 40) 12) 111) 43) 36) v1164 76) v200 54) v85 104) v76 108) 100) 20) v1385 84) v19 64) v29 80) 112) v382 46) 62) 42) v634 116) (R (R v2 (R (R (R v4 (R v82 (R (R v2 (R (R (R v1 (R v0 (R v295 (R v74 (R (R (R (R v6 (R v314 (R (R v21 (R (R (R (R v44 (R v77 v79 68) 104) v268 83) v476 111) v87 87) 95) (R v2 (R v4 (R (R (R v190 (R (R v44 (R (R v519 v63 79) v282 109) 111) v79 104) 68) v1387 82) v29 80) 112) 84) 94) 90) 27) v160 58) v684 106) v191 91) 123) 122) 42) 62) v29 80) v42 92) 84) v36 20) 36) 112) (R (R (R (R (R (R (R v3 (R v12 (R (R (R (R v21 (R (R (R v6 (R v16 (R (R (R (R v77 (R v51 (R (R (R v206 (R v48 v27 55) 39) v64 184) v161 71) 140) 68) v38 11) v49 28) v268 83) 23) 27) v87 87) v126 91) 95) v1388 94) v164 54) v26 16) 43) 12) v936 104) v937 111) v195 107) v55 76) v375 106) v631 44) 108) v42 92) 84) v36 20) 52) v1389 4) v25 40) 36) v634 116) 42) v19 64) 62) v29 80) 112
    have v942:= R v4 (R v0 (R v54 (R v78 (R (R v291 (R v15 v101 36) 44) v85 100) 104) 43) 42) 112
    have v1390:= R v12 v171 43
    have v749:= R v4 (R v942 (R (R (R v1390 v195 107) v76 100) v622 44) 108) 112
    have v757:= R v0 (R (R (R (R v217 (R v15 (R (R v241 v35 34) v524 46) 36) 38) v83 102) v85 100) v93 70) 42
    have v1391:= R v3 (R v15 v40 36) 12
    have v1392:= R (R v1391 v76 100) v55 76
    have v1394:= R (R (R v4 (R (R v14 (R (R (R v749 (R (R (R v78 v1392 108) v757 104) v234 6) 4) v31 164) v310 166) 184) v19 64) 112) v109 54) v247 40
    have v1393:= R (R (R v6 (R v16 (R (R (R (R v51 (R v48 v64 184) 140) v27 55) v38 11) v49 28) 23) 27) v87 87) v126 91
    have v140:= R v1 (R v0 (R v4 (R (R (R (R v13 (R v1394 (R (R v82 (R (R v2 (R (R (R v1 (R v4 (R (R (R (R v13 (R v1394 (R (R v82 (R (R v2 (R (R (R (R (R (R (R v4 (R v82 (R (R (R v13 (R v1 (R v0 (R v54 (R v78 (R v144 (R (R v74 (R (R (R (R (R (R (R v217 (R v21 (R (R (R v633 (R v139 v713 164) 190) v35 34) v524 46) 94) 38) v476 95) v290 109) v63 79) v93 70) v101 44) v20 35) 123) v446 100) 111) 104) 43) 42) 62) 39) v635 103) v29 80) 36) 112) v42 92) (R (R (R (R (R (R v3 (R v12 (R (R (R v21 v1393 95) (R v4 (R (R (R v13 (R v82 (R v12 (R (R v3 (R (R v1 (R v0 (R (R (R v318 (R (R (R (R (R v5 (R (R (R (R (R v119 (R (R v163 (R (R v6 (R (R v373 v38 11) v215 59) 27) v466 171) 123) v267 91) 140) v314 122) v286 10) v319 58) v141 28) 26) v519 90) v290 109) v201 47) v889 79) 111) (R v1 (R v0 (R (R v217 (R (R (R v139 (R (R (R v43 (R v757 (R (R (R v5 (R v7 v629 86) 90) v136 22) v319 26) 6) 58) v292 166) v713 190) 164) v35 34) v524 46) 38) v93 70) 42) 62) 104) v246 30) 42) 62) v26 16) 12) v20 35) 43) 36) 39) v635 103) v29 80) 112) 94) v26 16) 43) 12) v195 107) v88 106) v76 100) v622 44) v55 76) 108) v19 64) v109 54) v247 40) v42 92) 84) v36 20) 36) v28 116) 52) 39) v635 103) v1395 110) v29 80) 112) 62) (R (R (R v108 (R v3 (R (R v90 (R v295 (R v1386 v853 106) 122) 74) v55 108) 76) 82) v40 12) v73 68) 4) v42 92) 84) v36 20) 36) v28 116) 52) 39) v635 103) v1395 110) v29 80) 112) 42) 62
    have v1397:= R v140 (R v0 (R (R v54 (R (R v1 (R (R (R (R (R (R (R (R (R v14 (R (R (R (R (R v92 (R (R v13 (R v206 (R (R (R (R (R v345 (R v365 (R (R v167 (R (R v249 (R (R (R v11 (R (R (R (R v176 (R v117 (R (R (R v230 (R (R v21 (R (R v747 (R (R (R (R v3 v943 12) v1290 10) v938 28) v132 76) 14) v11400 22) 92) v1433 134) 86) v633 94) v172 95) 129) 118) v358 109) v357 78) v221 2) 102) v798 11) v284 3) 34) v245 38) 35) v523 100) 36) 6) v433 79) v210 70) v263 7) v161 68) 71) 103) v70 39) 47) v31 164) v691 136) v17 176) v84 190) 184) v19 64) v9 16) v68 46) v8 40) v29 80) v485 111) v164 54) v459 104) 62) v265 44) 43) v758 108) 42) 48
    have v383:= R v140 (R (R v1 (R v0 (R (R (R (R (R (R (R (R (R v54 (R (R (R (R (R v140 (R (R v54 (R v0 (R (R v1 (R (R (R (R (R (R (R (R v1397 (R (R (R v2 (R (R v74 (R (R v21 (R (R v582 (R v16 (R (R (R v48 (R v92 v17 176) 184) v27 55) v70 47) 23) 39) v87 87) 95) (R v140 (R v1397 (R (R v82 (R (R (R v2 (R (R v295 (R v0 (R (R v1 (R (R v314 (R v54 (R (R (R (R (R (R (R v1388 (R (R (R v90 v75 68) v623 12) v1396 74) 76) v8 40) v29 80) v485 111) v459 104) v265 44) v585 107) 43) 90) v160 58) 62) v626 106) 42) 122) v42 92) 84) v116 20) v758 108) 36) v482 116) 52) 48) 94) 123) v42 92) 84) v116 20) v482 116) 52) v19 64) v9 16) v68 46) v8 40) v29 80) v164 54) v459 104) 62) v265 44) 42) 43) v758 108) 48) (R (R v365 (R v1389 (R (R (R (R v258 (R v3 (R v14 (R (R v90 (R (R (R v60 (R (R (R v92 (R (R v450 (R (R v13 (R v206 (R (R v157 (R (R (R v21 (R (R (R v43 (R (R v129 v6755 122) v299 60) 58) v68 46) v11510 30) 94) v30 123) v126 95) 91) v433 79) 71) 103) v70 39) 90) v939 11) 47) v944 10) v404 78) 75) v17 176) v84 190) 74) v42 92) 184) 76) 84) v482 52) v40 12) v523 100) 116) 36) v73 68) 4) v585 107) v265 44) v164 54) 43) v459 104) v485 111) v758 108) v29 80) v626 106) v19 64) v9 16) v68 46) 42) 62) v8 40) 48
    have v494:= R v0 (R v133 (R v464 (R (R v12 (R v1292 v32 123) 107) v265 43) 47) 44) 42
    have v636:= R v140 (R (R v1 (R (R (R v14 v1365 54) (R (R v140 (R (R v1 (R v0 (R (R (R (R (R v47 (R (R (R v14 (R v34 (R (R (R (R (R (R (R v164 (R v13 (R (R v249 (R v7 (R (R (R (R (R (R v12 (R (R v16 (R (R v117 (R (R v226 (R (R (R (R v613 (R v296 v872 57) 61) v1398 109) v439 93) v528 177) 125) v87 95) 129) v32 123) 87) v221 2) 107) v52 119) v27 23) v227 51) v759 3) v99 71) 86) 34) v499 43) 39) 104) v945 50) v125 22) v200 100) v170 103) v740 63) v184 53) 55) 54) v17 184) v72 164) 176) v46 44) v19 64) v9 16) v68 46) 42) 62) v8 40) 48) v383 112) 36) v19 64) 62) v8 40) 48
    have v1400:= R v12 (R v1 (R v0 (R (R (R (R v43 (R (R v21 (R (R v582 (R v16 v915 23) 39) v87 87) 95) v246 94) 30) v19 64) v9 16) v68 46) 42) 62) 43
    have v760:= R (R (R v164 (R v7 (R (R v1078 v629 94) v93 70) 86) 104) v125 22) v205 118
    have v761:= R (R v140 (R (R v1 (R v0 (R (R (R (R v494 (R (R (R (R v636 (R (R (R v130 (R v2 (R (R (R v295 (R v74 (R (R (R (R (R v314 (R v6 (R v12 (R (R v43 (R v1400 (R (R (R v3 v533 12) v150 76) v1399 28) 80) 30) v760 54) 43) 27) 90) v32 107) v30 91) v160 58) v684 106) 123) 122) v42 92) v46 44) 84) 36) v116 20) v28 116) 52) v17 184) v22 140) v118 190) 176) v19 64) v9 16) v68 46) 42) 62) v8 40) 48) v383 112
    have v1401:= R v409 v52 119
    have v1402:= R (R v1 (R v0 (R (R (R (R (R v47 (R (R (R (R (R (R (R v341 (R v823 (R (R (R (R v535 v1401 39) v423 125) v282 111) v1093 63) 109) 61) v501 78) v246 30) v398 95) v375 106) v118 190) v17 184) 176) v168 44) v9 16) v19 64) v68 46) 42) 62) v8 40
    have v947:= R v2 (R (R v1 (R v0 (R (R (R (R (R v47 (R (R v48 (R (R v21 (R (R (R v6 (R v16 (R (R (R (R v77 (R v13 (R (R v303 v161 71) v79 104) 103) 68) v510 119) v27 39) v268 83) 23) 27) v87 87) v126 91) 95) v1402 94) 55) v17 184) 176) v168 44) v9 16) v19 64) v68 46) 42) 62) v8 40) 84
    have v948:= R v2 (R (R v0 (R (R (R v1 (R (R (R v164 (R (R v13 (R (R v5 (R v108 (R (R (R (R (R (R v163 (R v6 (R (R (R (R v12 (R v413 (R v238 (R v1027 v556 25) 31) 11) 43) v313 28) v215 59) v946 107) 27) 123) v267 91) v314 122) v852 18) v37 30) v319 58) 82) 26) v79 68) 39) v760 90) 104) v170 103) v19 64) 62) v9 16) v168 44) 42) v42 92) 84
    have v949:= R v140 (R (R v1 (R v0 (R (R (R (R (R v761 (R (R v47 (R (R v636 (R (R (R (R (R (R (R v2 (R (R (R v48 (R v947 (R (R (R v823 (R (R (R v535 (R v1401 v708 63) 39) v423 125) v282 111) 109) v1403 95) v888 78) 80) 55) v948 54) v42 92) 84) v36 20) v375 106) v61 160) v751 154) v187 171) v28 116) 52) v17 184) 176) v168 44) 108) v383 112) v9 16) v19 64) v68 46) 42) 62) v8 40) 48
    have v1405:= R (R v340 v124 104) v422 68
    have v950:= R (R v140 (R (R v1 (R v0 (R (R (R (R v761 (R (R v47 (R (R v636 (R (R (R (R v140 (R (R v1 (R v0 (R (R (R (R (R v761 (R (R v47 (R (R v636 (R (R v15 (R (R v48 (R (R (R v12 (R (R v3 (R (R (R (R v2 (R (R (R (R (R v51 (R v5 (R v6 (R (R (R (R v267 v941 122) v30 123) v255 92) v473 75) 91) 90) 11) v533 27) v607 26) v145 28) v2769 50) 20) (R v140 (R (R v761 (R v1 (R (R v15 (R (R (R (R v0 (R (R (R (R v47 (R (R v48 (R (R (R v12 (R (R v3 (R v636 (R (R (R (R v947 (R v21 (R (R (R v6 v533 27) v126 91) v11784 28) 95) 20) v42 92) v22 140) v28 116) 52) 12) v198 76) 43) v236 107) v1402 94) 55) v17 184) 176) v168 44) v9 16) v68 46) 42) v8 40) v19 64) v200 54) 100) v949 36) 62) 108) v383 112) 48) 84) v22 140) v28 116) 12) v198 76) 43) v236 107) v468 51) 55) v200 54) 100) v949 36) 52) v17 184) 176) v168 44) 108) v383 112) v9 16) v19 64) v68 46) 42) 62) v8 40) 48) v1405 80) v949 36) v28 116) 52) v17 184) 176) v168 44) 108) v19 64) v9 16) v68 46) 42) 62) v8 40) 48) v383 112
    have v1221:= R v950 (R (R v140 (R (R v1 (R v0 (R (R (R (R (R (R (R v0 (R (R (R (R v494 (R (R v14 (R v34 (R (R (R v164 (R v13 (R v15 (R (R (R (R (R v16 (R v3 (R v2 (R (R (R (R v21 (R v90 (R v5 (R (R v1209 v669 106) v501 78) 26) 74) 94) v760 90) v722 92) v87 95) 84) 76) 87) v148 20) v40 12) v27 23) v124 80) 36) 39) 104) v200 100) v170 103) 55) 54) v17 184) 176) v19 64) v9 16) v68 46) 42) v8 40) v73 68) (R (R (R v47 (R (R (R (R (R (R v14 (R v34 (R (R (R (R (R (R (R v164 (R v13 (R v15 (R v7 (R (R (R (R (R (R (R (R v16 (R v948 (R v117 (R (R (R (R (R v226 (R v296 (R (R v613 v872 61) v423 109) 57) 125) v439 93) v528 177) v1315 123) v87 95) 129) 116) 87) v223 2) v148 20) v759 3) v52 119) v27 23) v227 51) v99 71) 86) 36) 39) 104) v945 50) v125 22) v200 100) v170 103) v740 63) v184 53) 55) 54) v17 184) v187 171) v72 164) v751 154) v61 160) 176) v168 44) v375 106) 108) v19 64) v9 16) v68 46) 42) 62) v8 40) 48) v383 112) 4
    have v1408:= R (R (R (R v1 (R v0 (R (R (R v130 (R v2 (R (R (R (R (R v3 (R v295 (R (R (R (R v90 (R v831 (R v314 v1084 90) 10) 74) v160 58) v684 106) v150 80) 122) 76) v42 92) v1197 34) v40 12) v46 44) 84) 36) v116 20) v68 46) 42) 62) v8 40) v73 68) v28 116
    have v571:= R v15 (R v340 v186 104) 100
    have v1220:= R v3 v150 76
    have v356:= R v1 (R v0 (R v140 (R (R (R (R (R v950 (R (R v1221 (R (R v1408 (R (R (R v6729 (R v3716 v3717 109) 78) (R v571 (R (R (R v140 (R (R v1 (R v0 (R (R (R (R (R v950 (R v1221 (R v1408 (R (R v47 (R (R (R (R (R (R (R (R v3 (R v2 (R (R v947 v722 92) v948 54) 84) 76) v148 20) v40 12) v28 116) v375 106) v61 160) v751 154) v187 171) 176) v168 44) 108) 52) 4) v383 112) v9 16) v19 64) v68 46) 42) 62) v8 40) 48) v1220 80) v40 12) 36) 102) v375 106) 108) v28 116) 52) v73 68) 4) v383 112) v19 64) v9 16) v68 46) 48) 42) 62
    have v1109:= R v317 v1108 111
    have v1285:= R v0 (R (R (R (R (R v14 (R (R (R v92 (R v1109 v291 104) 47) v31 164) v17 176) 184) v9 16) v8 40) v29 80) v265 44) 42
    have v951:= R v15 (R v1 (R (R (R v0 (R v14 (R (R v1409 v245 38) v31 164) 184) 42) v19 64) v109 54) 62) 36
    have v536:= R (R v140 (R v1 (R (R v140 (R (R v1 (R (R (R (R v0 (R (R (R (R (R (R v1 (R (R (R v140 (R (R v0 (R (R (R (R v54 (R (R v1285 (R (R (R v82 (R v2 (R (R v295 (R v74 (R (R (R v48 (R (R v92 (R (R v43 (R (R v21 (R (R v582 (R v16 v27 23) 39) v87 87) 95) v246 94) 30) v118 190) 176) v514 47) 55) (R v140 (R v0 (R (R (R (R (R v1 (R (R (R (R (R v1274 (R v92 (R (R (R v21 v582 95) v70 39) v246 94) 47) 30) v17 176) v19 64) v9 16) v68 46) 62) v8 40) v356 110) v29 80) v265 44) 42) 48) 184) v160 58) 123) 122) v42 92) 84) 36) v116 20) v482 116) 52) v265 44) 43) v19 64) v9 16) v68 46) 42) v8 40) 48) v109 54) v356 110) 62) v29 80) (R (R (R (R (R (R (R v3 (R v15 (R v12 (R v951 (R (R (R v2 (R (R (R v48 (R (R v535 (R (R v92 (R (R (R (R (R (R v16 (R v139 (R (R (R v558 (R v733 v7125 10) 41) (R v214 (R (R v6 v30 91) v38 27) 123) 11) v87 95) 34) 87) v187 171) v72 164) v22 140) v20 35) v27 23) 176) v697 119) 39) v514 47) 55) (R v2 (R v15 (R v3 (R (R v0 (R (R (R (R (R v92 (R (R v13 (R (R v206 (R v216 (R v16 (R (R (R (R (R v77 (R v217 (R (R (R v1222 (R v139 (R (R v51 v798 11) v12107 28) 35) 31) v35 34) v12112 19) 38) 83) v697 55) v210 70) v263 7) v161 68) 23) 119) 71) v458 87) 103) v70 39) 47) v31 164) v1410 151) v17 176) v64 140) 42) v9 16) 12) 36) 84) 184) v42 92) 84) v36 20) v482 116) 52) 43) 36) 12) v12168 104) v1411 111) v195 107) v76 100) v622 44) v55 76) 108) v19 64) v9 16) v68 46) 42) v8 40) v109 54) v356 110) 62) v12188 63) 48) (R (R (R (R (R (R (R v0 (R (R (R (R v54 (R (R (R (R v14 (R (R (R (R v92 (R v82 (R v2 (R (R (R (R (R v3 (R v60 (R (R v317 (R v6 v437 27) 111) v191 91) 75) 76) v757 104) v42 92) v40 12) v472 166) 84) 36) 176) v116 20) v482 116) v514 47) 52) (R (R v0 (R (R (R (R (R (R v92 v1109 47) v757 104) v17 176) v310 166) v9 16) v68 46) 42) v29 80) 184) v585 107) v265 44) 43) v19 64) v9 16) v68 46) 42) v8 40) v109 54) v29 80) v234 6) v73 68) v1392 108) 4) 62) 48) v356 110
    have v637:= R (R v1 (R (R (R v140 (R (R v0 (R (R (R (R v494 (R (R (R v14 (R (R (R v130 (R v2 (R (R (R v295 (R v74 (R (R (R (R v43 (R v5 (R (R v1400 (R v7 (R v878 v422 68) 86) 80) v173 22) 90) 30) v418 26) v32 107) v160 58) 123) 122) v42 92) v46 44) 84) 36) v116 20) v28 116) 52) v17 184) v118 190) 176) v19 64) v9 16) v68 46) 42) v8 40) 48) v109 54) v356 110) 62) v536 112
    have v243:= R v6 v268 27
    have v353:= R (R v243 v87 87) v126 91
    have v1412:= R v21 v353 95
    have v955:= R v2 (R (R v140 (R (R v1 (R (R (R (R v0 (R (R (R (R v637 (R (R v47 (R (R v14 (R (R (R (R v77 (R v108 (R v1412 (R v1 (R (R (R v0 (R (R v43 (R (R v5 (R (R (R v7 (R (R v370 (R v146 v136 38) 6) v230 118) 22) v601 18) v12274 86) 90) v319 26) 58) v246 30) 42) v19 64) v109 54) 62) 94) 82) 83) v118 190) v517 150) v28 116) 52) v17 184) 176) v168 44) 108) v536 112) v9 16) v68 46) 42) v19 64) v109 54) v356 110) 62) v8 40) 48) v42 92) 84
    have v395:= R v533 v49 28
    have v1413:= R v140 (R (R v1 (R (R (R (R v0 (R (R (R (R v637 (R (R v47 (R (R v14 (R (R (R (R (R v15 (R (R (R v3 (R v12 (R (R v6 (R (R (R v267 (R (R v43 (R (R v21 v1405 80) v246 94) 30) v160 58) 122) v321 92) v126 95) 91) v395 27) 43) 12) v236 107) v198 76) 100) (R v140 (R (R v1 (R (R (R (R v0 (R (R (R (R v637 (R (R v47 (R (R v14 (R v48 (R (R (R (R (R (R v2 (R (R (R v140 (R (R v1 (R (R (R (R v0 (R (R (R (R v637 (R (R v47 (R (R v14 (R (R v2 (R (R (R v48 (R (R (R (R v955 (R (R (R (R v12 (R (R (R v163 (R (R v43 (R v314 (R (R (R v21 (R v7 (R (R (R (R v6 (R v596 v268 83) 27) v100 82) v87 87) v126 91) 86) 95) v173 22) v246 94) 90) 30) v160 58) 122) v946 123) v91 106) 107) (R v3 (R v1 (R v0 (R (R (R (R v47 (R (R (R v5 (R (R v6 (R (R v267 (R v941 (R (R v954 v12312 107) v244 106) 75) 122) v30 123) 91) v395 27) 90) v607 26) v22 140) 176) v168 44) v9 16) v68 46) 42) 62) 12) 43) v235 100) v75 76) 68) v118 190) v28 116) v468 51) 55) v207 50) v42 92) 84) v36 20) 52) v17 184) 176) v168 44) 108) v536 112) v9 16) v68 46) 42) v19 64) v109 54) v356 110) 62) v8 40) 48) (R (R (R v108 (R (R v12 (R (R (R v163 (R (R v43 (R v314 (R v1370 v173 22) 90) 30) v160 58) 122) v946 123) v91 106) 107) (R v3 (R v1 (R v0 (R (R (R v47 (R (R (R (R (R v6 (R v5 (R v267 (R (R (R v7 v1099 22) v160 58) v100 86) 122) 90) 91) v607 26) v395 27) v118 190) v22 140) 176) v9 16) v68 46) 42) 62) 12) 43) 82) v150 76) v422 68) 80) v42 92) 84) v36 20) v207 50) v118 190) v28 116) v468 51) 55) 52) v17 184) 176) v168 44) 108) v536 112) v9 16) v68 46) 42) v19 64) v109 54) v356 110) 62) v8 40) 48) 36) v118 190) v22 140) v28 116) 52) v17 184) 176) v168 44) 108) v536 112) v9 16) v68 46) 42) v19 64) v109 54) v356 110) 62) v8 40) 48
    have v427:= R v1 (R (R v0 (R v140 (R (R (R (R (R (R (R v637 (R (R v47 (R (R v14 (R (R v1413 (R (R (R v15 (R v340 (R (R (R v3 (R v955 v257 20) 12) v124 80) v198 76) 104) 100) (R v1413 (R (R (R (R v955 v1220 80) v40 12) v148 20) v73 68) 4) 36) v73 68) 4) v28 116) 52) v17 184) 176) v168 44) 108) v536 112) v109 54) v356 110) v8 40) v68 46) v9 16) 48) 42) v19 64) 62
    have v676:= R (R v935 v664 184) v763 164
    have v764:= R (R (R v6 (R v289 v956 28) 27) (R (R v6 v126 91) v445 27) 59) v126 91
    have v1419:= R v4 (R (R v0 (R v1 (R v427 (R (R (R (R v15 (R v82 (R (R (R (R (R (R v54 (R v78 (R v44 (R (R (R (R (R (R v13 (R (R v14 (R (R (R (R v21 v764 95) v633 94) v664 188) v84 190) 184) v247 40) 39) v66 103) v63 79) v282 109) v957 46) v379 44) 111) 110) 43) v12585 52) v1418 92) v200 54) v85 104) v76 108) 116) 100) (R v427 (R (R v4 (R (R v0 (R v1 (R (R (R (R (R (R (R (R v427 (R (R (R (R v0 (R (R v4 (R v1 (R (R (R v54 (R (R (R v1 (R (R v427 (R v0 (R (R (R (R v4 (R v54 (R (R (R (R (R v951 (R (R v21 v487 94) v29 80) 110) v764 95) v676 188) v488 100) v25 40) 43) 112) v57 52) v426 44) v299 58) 42) 60) v19 64) 62) (R (R (R v6 (R v289 v665 59) 27) v12524 28) v321 91) 92) v676 188) 43) v19 64) v299 58) 62) 112) v426 44) 42) v25 40) v57 52) v488 100) 60) (R (R (R (R v12 (R v951 (R (R (R (R v432 (R v21 (R (R (R v613 v1414 93) v900 61) v423 109) 94) 125) v764 95) v937 111) v676 188) 110) 43) v195 107) v1415 123) v1416 92) 108) v488 100) v57 52) v25 40) v426 44) v19 64) v299 58) 62) 42) v29 80) 112) v1417 63) 60) 36) v19 64) v299 58) 60) 62) 42) v29 80) 112
    have v211:= R (R v164 (R v11 v83 102) 104) v69 38
    have v390:= R v1 (R (R v0 (R (R (R v11 (R v217 v1123 70) 102) v382 110) v524 38) 42) v211 54) 62
    have v239:= R (R (R v15 (R v3 (R v846 v76 108) 76) 100) v257 12) v148 36
    have v958:= R v15 v103 100
    have v959:= R v4 (R v1419 (R (R v2 (R v958 (R v427 (R v4 (R v1419 (R (R v2 (R (R (R (R v1 (R (R (R v0 (R (R (R (R (R (R v3 (R v14 (R (R (R (R v54 (R v43 (R (R v21 v12614 94) v764 95) 30) 43) v664 188) v84 190) v55 108) 184) 76) v57 52) v40 12) v426 44) v19 64) v299 58) 42) v29 80) v211 54) 62) v390 46) v627 40) v42 92) 84) v239 20) 4) 112) 60) 36) 84) v239 20) 4) 112
    have v987:= R v1 (R (R v0 (R v427 (R (R v959 (R (R (R (R (R (R (R v959 (R (R v427 (R v0 (R (R v1 (R (R (R (R (R (R v47 (R (R (R (R (R v15 (R (R (R v43 (R v14 (R v5 (R (R (R v228 (R (R (R v7 (R (R (R v2 (R v1327 (R v3 (R v119 v469 10) 12) 74) 84) v198 76) v673 122) 86) v255 92) v720 20) 108) v173 22) v1399 28) 90) 52) 30) v418 26) v200 54) 100) (R v427 (R v1 (R v959 (R (R (R v0 (R (R (R (R (R v47 (R (R v711 (R (R (R (R (R v14 (R (R v109 (R (R (R v164 (R v12 (R v13 (R v7 (R (R (R (R v16 (R (R (R (R v226 (R v613 v900 61) 125) v1398 109) v439 93) v87 95) 87) v27 23) v32 123) v99 71) 86) 39) 107) 104) v125 22) v170 103) 110) v499 43) 54) v488 100) v57 52) v1417 63) v1255 119) 55) v17 184) 176) v428 112) v553 44) v9 16) v68 46) 42) v19 64) v8 40) 48) 62) 60) 36) v17 184) v22 140) v118 190) 176) v428 112) v19 64) v299 58) v9 16) v68 46) 62) v553 44) 42) 60) v8 40) 48) (R v47 (R (R (R (R (R (R v15 (R (R (R v43 (R v14 (R v5 (R (R (R (R (R v7 (R v2 v878 84) 86) v255 92) v720 20) v1047 116) v173 22) 90) 52) 30) v418 26) v200 54) 100) (R v1 (R (R v711 (R v0 (R (R (R (R (R (R v2 (R v117 (R v14 (R (R (R (R (R (R v5 (R v13 (R (R (R (R v289 (R v716 (R v296 v12725 57) 61) 59) v227 51) v37 30) v419 28) 39) 26) v945 50) v170 103) v528 177) v760 90) v184 53) 54) 129) 84) v57 52) v223 2) v222 3) v148 20) v299 58) 42) 55) v19 64) 62) 36) v17 184) v557 188) v118 190) v73 68) 176) 4) v428 112) v8 40) v553 44) v68 46) v9 16) 48) v299 58) 60) 42) v19 64) 62
    have v727:= R v635 v29 80
    have v795:= R v966 (R v960 v961 320) 639
    have v1013:= R (R (R v12793 v12794 260) v12799 341) v967 351
    have v1012:= R v968 (R v765 v766 381) 371
    have v1045:= R v12820 (R v12801 v1420 382) 372
    have v1011:= R v769 v638 422
    have v1043:= R v1425 v1426 423
    have v1038:= R v12862 v1429 527
    have v1040:= R (R v964 v965 569) v983 579
    have v793:= R v12870 v984 599
    have v794:= R v985 v986 619
    have v1046:= R v12898 (R (R v962 v963 262) v12816 351) 263
    have v1016:= R v773 (R v767 v768 402) 272
    have v1044:= R v773 (R v1423 v1424 403) 272
    have v1017:= R v643 (R v971 v771 465) 284
    have v790:= R v775 (R v12852 v973 485) 290
    have v1037:= R v645 (R v12857 v974 506) 293
    have v512:= R v345 v12943 136
    have v359:= R v345 v691 136
    have v1135:= R v117 v12965 129
    have v1021:= R v117 v12967 129
    have v447:= R v117 v12968 129
    have v999:= R v747 (R v117 v1433 129) 134
    have v502:= R (R v6 v6560 91) v1171 27
    have v156:= R v3 (R v939 v12996 12) 76
    have v656:= R v15 (R (R v877 v154 68) v93 104) 100
    have v549:= R v6 (R v2 v858 20) 27
    have v58:= R v0 (R (R v54 v101 43) v622 108) 42
    have v377:= R v15 (R v1434 (R v617 v555 108) 116) 100
    have v1436:= R (R (R v0 (R (R v1435 v382 110) v524 38) 42) v174 104) v412 70
    have v102:= R (R v1 (R (R v0 (R v987 (R (R (R (R (R (R v7 (R (R (R (R (R v1 (R v987 (R (R (R v2 (R v377 (R (R v1 (R v987 (R (R v7 (R (R (R v2 (R (R v16 (R (R (R (R (R (R v0 (R (R (R (R v14 (R v7 v125 22) 54) v231 86) (R (R (R v43 (R (R (R v6 (R (R v267 (R v129 (R v258 v799 100) 108) 116) v30 123) 91) v490 27) v160 122) 58) v182 148) v84 190) 184) v25 40) 42) v19 64) v414 52) v13021 92) v164 54) v174 104) 23) v610 87) 20) v279 84) v173 30) 22) v231 86) 88) 62) v148 4) 36) 20) v279 84) v1436 46) 88) 62) (R (R v43 (R (R v14 (R v1201 v89 38) 40) v84 184) 190) v299 58) 60) v1436 46) v173 30) v230 118) 22) v164 54) v414 52) v231 86) v412 70) v174 104) 88) 42) v19 64) 62) v260 128
    have v1437:= R (R v11 (R (R (R v13 v727 103) v749 39) v219 110) 102) v245 38
    have v1440:= R v4 (R (R (R (R (R v0 (R v14 (R v1437 v31 164) 184) 42) v45 128) v25 40) v29 80) v58 44) 112
    have v1234:= R (R v51 v49 28) v38 11
    have v274:= R v1234 v26 16
    have v1230:= R (R v94 (R v6 (R (R (R v3 (R v12 v274 43) 12) v195 107) v55 76) 27) 108) v267 91
    have v1439:= R v4 (R (R (R v21 (R (R (R (R v598 v1438 104) v232 90) v599 78) v707 93) 94) v45 128) v29 80) 112
    have v1227:= R v54 (R v942 (R v44 (R (R (R v11 (R v13 (R (R v142 v20 35) v35 34) 39) 38) v66 103) v219 102) 111) 110) 43
    have v1441:= R v4 (R (R (R (R (R v0 (R v1440 (R v14 (R (R (R v1227 v31 164) v85 104) v76 108) 184) 100) 42) v45 128) v25 40) v29 80) v58 44) 112
    have v475:= R v11 (R v146 v219 110) 102
    have v1224:= R (R v102 (R (R v0 (R (R (R v34 (R v225 (R (R v16 (R (R v21 (R (R (R (R v3 (R v5 (R v574 v26 16) 26) 12) v255 90) v132 76) v885 28) 92) v87 95) 87) v27 23) 39) 55) v31 184) v121 140) 42) v45 128) 126) v29 80
    have v728:= R v4 (R (R (R (R v102 (R (R v0 (R v1441 (R (R v475 (R (R (R v7 (R (R (R v142 (R v249 (R (R (R v54 (R v44 (R v577 v20 39) 111) 43) v85 104) v76 108) 100) 35) v1224 164) v179 94) 86) v35 34) v33 22) 38) v53 118) 54) 42) v45 128) 126) v25 40) v29 80) v58 44) 112
    have v609:= R v0 (R (R (R v3 (R v5 v574 26) 12) v255 90) v132 76) 42
    have v1226:= R (R v0 (R (R (R (R (R v11 (R (R (R (R v241 (R v7 v136 22) 6) v474 86) v35 34) v172 95) 38) v342 78) v219 102) v306 46) v520 109) 42) v29 80
    have v1444:= R v4 (R (R (R (R v0 (R (R v4 (R (R (R (R v0 v1437 42) v45 128) v29 80) v58 44) 112) (R (R v1227 v85 104) v76 108) 100) 42) v45 128) v29 80) v58 44) 112
    have v522:= R (R v172 v342 78) v520 109
    have v1446:= R (R (R (R v1226 (R (R (R v21 (R v1230 v700 122) 94) v1138 140) v522 95) 166) v45 128) v29 80) v58 44
    have v421:= R (R v102 (R (R v0 (R v4 (R (R (R (R v4 (R (R (R (R v102 (R (R v728 (R (R (R (R v1444 (R (R (R (R v4 (R (R (R (R (R v0 (R (R (R (R v270 (R (R (R (R v13 (R (R v16 (R (R (R v21 (R v7 (R (R (R v598 (R (R (R v217 (R (R (R v702 (R v833 v1225 37) 7) v136 6) v35 34) 38) v83 102) v93 70) 104) v599 78) v707 93) 22) 94) v474 86) v87 95) 87) v27 23) 39) v727 103) v1226 110) v609 92) 55) v31 184) v292 166) v121 140) 42) v45 128) v25 40) v29 80) v58 44) 112) (R (R (R v475 (R (R v7 (R (R v474 (R (R (R v16 (R v6 (R (R (R v322 (R v208 (R v13 (R (R v726 (R v318 (R v346 (R (R (R (R v2 (R v77 v1171 83) 84) v1228 116) v79 68) v521 20) 108) 104) 19) v886 111) 39) 122) 125) v727 103) v522 110) 27) 23) v126 91) v87 87) 95) v179 94) 86) v33 22) 38) v53 118) v609 92) 54) v6920 151) v121 140) 164) v779 31) v6923 28) v1229 16) 64) v45 128) 126) v25 40) v29 80) v58 44) 112) (R (R (R v2 (R (R (R (R v1439 (R (R (R (R (R (R v77 (R (R (R (R v318 (R v78 (R v598 (R v3 (R (R (R (R (R v887 (R v1231 v469 10) 74) v273 90) v658 14) v88 106) v476 123) 12) 78) 108) 111) v75 76) v154 70) v79 104) 68) v243 83) v126 91) v87 87) v1247 93) v398 94) 95) v1446 110) (R v2 (R v4 (R (R (R (R v475 (R (R v7 (R (R v474 (R (R (R (R (R v322 (R v77 (R (R v318 v79 104) v886 111) 68) 125) v243 83) v522 110) v126 91) v87 87) 95) v179 94) 86) v33 22) 38) v53 118) v45 128) v29 80) 112) 84) 54) v42 92) 84) v36 20) v28 116) 52) (R v4 (R (R (R v102 (R (R (R (R v1440 (R (R (R v2 (R (R (R (R (R v94 (R v74 (R (R (R v21 (R v144 v476 111) 95) v1100 110) v13102 94) 123) 122) v45 128) v29 80) (R (R (R v3 (R v12 (R (R (R (R v13 (R v1439 v1393 95) 39) v727 103) (R (R (R (R (R v723 v342 78) v13108 94) v520 109) v45 128) v29 80) 110) v26 16) 43) 12) v195 107) v55 76) 108) v42 92) 84) v36 20) v28 116) 52) v211 54) v13138 100) v19 64) 126) v25 40) v58 44) 112) 62) v29 80) 112) 42) v45 128) 126) v25 40
    have v1449:= R (R (R v0 (R (R (R (R v102 (R (R (R v0 (R (R (R v11 (R (R (R v181 (R (R (R v54 (R v317 (R v577 v171 39) 111) 43) (R (R (R v206 v1390 39) v195 107) v1411 111) 108) v210 71) 70) v219 110) v83 104) 102) v245 38) v46 44) 42) (R (R v1224 (R v14 (R (R (R v7 (R v475 v33 38) 22) v1447 118) v179 86) 54) 94) v31 184) 164) v45 128) 126) v25 40) v23 64) v46 44) 42) v523 100) v29 80
    have v529:= R v421 (R v102 (R (R v0 (R (R (R (R v1449 (R (R (R v2 (R (R (R v421 (R v1449 (R (R v2 (R (R (R (R (R (R v102 (R (R v0 (R (R (R v48 (R (R v301 (R (R v16 (R (R (R v21 (R v7 (R (R (R (R v217 (R v108 v154 68) 70) v122 82) (R (R (R (R (R (R (R (R v139 (R (R v241 v136 6) v292 166) 164) (R (R (R v586 (R v92 v472 176) 166) v13466 47) v559 37) 35) v1448 102) v35 34) v67 46) v46 44) v9 16) v523 100) 38) v232 90) 22) 94) v474 86) v87 95) 87) v27 23) 39) v697 119) 55) (R v2 (R (R v0 (R (R (R (R (R (R (R (R (R (R v1230 (R (R (R v5 (R (R v11 (R v475 (R v217 (R (R (R v108 v122 82) v154 68) v659 86) 70) 118) 102) (R v0 (R (R (R (R v307 (R v92 (R v551 (R v139 (R (R (R v12 (R v54 (R v3 v248 76) 108) 107) v286 12) v1236 43) 35) 10) 47) 41) v35 34) v67 46) v46 44) 42) 38) 26) v98 90) v349 58) 122) v31 164) v17 176) v743 170) v64 140) v45 128) v46 44) v9 16) v523 100) v626 106) 42) v42 92) 84) 184) v1446 110) 42) v45 128) 126) v25 40) v23 64) v29 80) v28 116) v42 92) 84) v36 20) 52) 48) (R (R v475 (R (R v7 (R (R v474 (R (R (R (R (R v880 (R v208 (R v77 (R (R v1450 (R (R (R v1231 v944 10) v75 76) v98 90) 74) v658 14) 68) 122) 78) v243 83) v522 110) v126 91) v87 87) 95) v179 94) 86) v33 22) 38) v1447 118) 54) v42 92) 84) v36 20) v28 116) 52) v626 106) v13533 62) v29 80) 42) v45 128) 126) 48
    have v1451:= R v954 v75 76
    have v1275:= R v108 (R (R v1451 v375 106) v32 107) 68
    have v1452:= R v77 (R v108 (R (R v21 (R v1170 v232 90) 94) v353 95) 82) 83
    have v1453:= R (R v2 (R (R (R (R (R (R v2 (R (R (R (R v0 (R (R v2 (R (R (R v13 (R (R v216 (R (R (R (R (R v21 (R (R (R (R (R (R v74 (R v77 v1451 68) 108) v243 83) v476 123) v126 91) v87 87) (R (R v21 v45 128) v1152 95) 106) 95) v486 94) v442 107) v400 79) v282 109) 111) v196 119) 103) v45 128) v42 92) 84) (R (R (R (R v16 (R (R v21 (R (R (R (R (R (R v226 (R v295 v1275 108) 123) v122 82) v700 122) v616 125) v179 86) v232 90) 94) v87 95) 87) v339 63) v52 119) v27 23) 39) 42) v45 128) v28 116) v42 92) 84) v36 20) (R v1452 v235 68) 100) v45 128) v28 116) v42 92) 84) v36 20
    have v183:= R (R (R v574 v443 44) v41 16) v141 28
    have v525:= R v11 (R v13 (R v1454 v989 111) 103) 102
    have v657:= R v0 (R (R (R v14 (R (R (R (R v133 (R v159 (R (R v525 (R (R (R (R v0 (R v249 (R v167 (R (R (R (R (R v12 (R (R (R v1292 v8680 43) (R v883 (R (R v3 (R v733 (R (R v6 (R v12 (R (R v117 (R v12982 v12983 139) 129) v1216 75) 107) 91) v527 27) 11) 12) v248 76) 75) 108) v32 123) 107) v171 43) v759 3) v13637 10) v221 2) 35) 34) 42) (R (R v12 (R (R v185 v236 108) v32 123) 107) v70 43) 100) v13648 15) v503 111) 39) v67 38) 47) 46) v31 164) v17 176) v64 140) 184) v25 40) v46 44) 42
    have v1033:= R v5 (R v3 v183 12) 26
    have v1176:= R (R v0 (R (R (R v133 (R v159 (R (R v525 (R (R (R v12 (R (R v185 (R (R v1033 v248 76) v273 90) 108) v32 123) 107) v503 111) v70 43) 39) v67 38) 47) 46) v17 176) v64 140) 42) v9 16
    have v1265:= R v2 (R (R (R (R v13 (R (R v2 (R (R (R v13 (R (R v216 (R (R (R (R (R v21 (R (R (R v77 (R v163 (R v74 (R (R v954 v71 106) v75 76) 108) 122) 68) v476 123) v353 83) 95) v486 94) v442 107) v400 79) v910 109) 111) v196 119) 103) v45 128) v42 92) 84) (R (R v216 (R (R (R (R v77 (R v1412 v486 94) 83) v400 79) v910 109) v235 68) 111) v196 119) 100) 103) (R v2 (R (R (R (R (R v0 (R (R (R (R v16 (R (R v21 (R (R (R v5 (R (R v596 (R v108 (R (R (R v6 (R v3 (R (R v183 (R (R (R v12 (R v159 (R (R v214 v32 123) v602 111) 47) 107) v22 176) v387 43) 140) v313 28) 12) 27) v75 76) v138 91) 68) 83) v122 82) 26) v179 86) v232 90) 94) v87 95) 87) v339 63) v52 119) v27 23) 42) v45 128) v23 64) v9 16) v42 92) 84) 39) v45 128) v42 92) 84
    have v1278:= R (R v421 (R (R v0 (R (R (R (R v102 (R (R (R v657 (R (R (R v2 (R (R (R v48 (R v1265 (R (R (R (R v77 (R (R v13 (R v303 v196 119) 103) (R (R v3 (R (R (R (R (R (R (R (R (R v16 (R (R v6 (R (R (R (R v12 (R (R v883 (R v226 (R (R v619 v189 93) v552 109) 125) 111) v32 123) 107) v387 43) v736 75) v49 28) 27) v138 91) 87) v339 63) v52 119) v27 23) v45 128) v23 64) v9 16) v1403 95) v1232 79) 12) v150 76) 39) 83) v124 104) v422 68) v224 71) 80) 55) v1176 184) v42 92) 84) v36 20) v28 116) 52) (R (R v421 (R (R v0 (R (R (R (R v102 (R (R (R v133 (R (R (R v14 (R v48 (R (R (R v2 (R v1453 (R (R v3 (R (R v5 (R (R v273 (R (R (R v6 (R v12 v395 43) 27) v32 107) v267 91) 123) v98 122) 90) v183 26) 12) v150 76) 80) 84) v36 20) v28 116) 55) 52) v17 184) v22 140) 176) v155 46) v45 128) 126) v25 40) v23 64) v46 44) 42) v9 16) 48) v529 112) 110) v45 128) 126) v25 40) v23 64) v46 44) 42) v9 16) 48) v529 112
    have v1025:= R v0 (R (R (R v11 (R v12 (R (R (R (R v214 (R v226 (R v1264 v791 79) 125) 111) v32 123) v396 109) v333 78) 107) 102) v171 43) v245 38) 42
    have v908:= R v2 (R v1265 v134 116) 84
    have v912:= R (R (R v5 (R v7 (R v453 v495 28) 22) 26) v179 86) v232 90
    have v479:= R v609 v885 28
    have v990:= R (R (R v0 (R (R (R (R (R v3 (R (R v5 (R (R v348 (R (R v619 v423 109) v189 93) 125) v98 122) 90) v183 26) 12) v164 62) v8036 94) v150 76) v124 104) 42) v45 128) v53 118
    have v1145:= R v7 v606 86
    have v721:= R v102 (R (R v0 (R (R v421 (R (R (R (R (R v1278 (R (R (R (R v146 (R (R (R (R v7 (R v133 (R (R (R v208 (R v322 (R (R (R (R (R (R (R v789 (R v5 (R (R (R (R v880 v1450 78) v1480 14) v343 74) v619 80) 26) 10) v366 109) v189 93) v98 90) v349 58) v71 106) v479 92) 125) 122) v22 140) v179 94) 176) 86) v35 34) v67 46) v33 22) 38) v109 62) (R v1278 (R (R v421 (R (R v0 (R (R (R (R v102 (R (R (R v133 (R (R (R (R (R (R (R v0 (R v421 (R (R (R (R (R v133 (R (R v34 (R (R (R (R (R v102 (R (R (R v13 (R (R v216 (R (R (R (R v21 (R v481 (R v172 (R (R v11 (R v909 (R v908 v1270 20) 100) 38) v333 102) 78) 84) 95) v486 94) v400 79) v910 109) 111) v196 119) 103) (R (R (R v0 (R v421 (R (R (R (R (R v133 (R (R v34 (R (R (R (R (R v102 (R (R (R (R (R v16 (R (R v1025 (R v21 (R v908 (R v912 v1270 84) 20) 94) 100) v87 95) 87) v52 119) v27 23) v362 63) v45 128) 126) v153 148) v72 164) v479 92) v22 140) 55) v17 184) 176) v155 46) v23 64) v9 16) v46 44) 48) 42) v529 112) v25 40) 39) v45 128) 126) v153 148) v72 164) v479 92) v22 140) 55) v17 184) 176) v155 46) v23 64) v9 16) v46 44) 48) 42) v529 112) v25 40) (R (R (R (R v2 (R (R v21 (R (R (R v77 (R v13 (R (R (R v323 (R v303 v8148 119) 111) v161 71) v79 104) 103) 68) (R v2 (R (R (R (R v0 (R (R (R (R v16 (R v77 (R v596 (R (R v1137 (R (R v392 (R v3 (R (R v1145 v183 26) v8122 22) 12) 6) v75 76) 21) v294 7) 82) 68) 23) v353 83) v87 87) v1276 31) 42) v9 16) v22 140) v8135 151) 84) 39) v353 83) 95) (R (R v2 (R (R (R (R (R (R v2 (R (R (R v0 (R (R (R (R (R v295 (R v163 v1275 123) 108) v122 82) v700 122) v179 86) v232 90) 42) v45 128) v28 116) 84) v36 20) (R (R v108 v235 68) v122 82) 100) v179 86) v232 90) v28 116) 84) v36 20) 94) 84) v1453 55) v36 20) v28 116) 52) v990 80) v479 92) v22 140) 176) v155 46) v45 128) 126) v25 40) v23 64) v46 44) 42) v9 16) 48) v529 112) 54) 110) v53 118) 54) v529 112) v9 16) v46 44) v23 64) 48) v25 40) 42) v45 128) 126
    have v483:= R v15 (R (R v0 (R v4 (R (R v82 (R (R (R (R (R (R v54 (R v365 (R v44 (R (R v78 (R v2 (R v3 (R (R (R (R (R (R (R (R (R v50 (R v21 (R (R (R v609 (R v5 (R v6 (R (R (R (R (R v7 (R v16 (R v15654 v407 85) 87) 86) v744 23) v453 22) v480 148) v549 83) 27) 26) 140) v321 91) v255 90) 92) 93) v486 94) v381 44) v26 16) v145 28) v522 95) v342 78) v63 79) v161 71) 12) 20) 110) (R (R (R v318 v290 111) v520 110) v12791 128) 109) 111) 68) 43) v330 76) v134 84) v28 52) v85 104) v76 108) 116) v29 80) 112) 42) v45 128) 100
    have v916:= R v21 v912 94
    have v605:= R v102 (R v483 (R (R (R (R v15 (R (R v0 (R (R v82 (R (R (R (R (R v54 (R v365 (R (R (R (R (R v317 (R v217 (R (R (R v92 (R v1285 (R (R (R (R (R (R v7 v474 86) v481 95) v479 92) v33 22) v153 148) v22 140) 54) 176) v67 46) v1108 47) 38) 111) (R v0 (R (R v2 (R (R (R (R (R (R (R v206 (R (R v92 (R (R (R v916 v479 92) v153 148) v22 140) 176) v70 47) 39) v522 95) v306 46) v485 111) v45 128) v9 16) v29 80) 20) v265 44) 42) 110) v154 70) v161 71) v265 44) 68) 43) v134 84) v482 52) v85 104) v76 108) 116) v29 80) 42) v45 128) 100) v23 64) v9 16) v8 40) 48) 126
    have v1289:= R v916 v481 95
    have v621:= R v483 (R (R (R (R v15 (R (R v0 (R (R (R (R v484 (R v3 (R v494 (R (R (R (R (R (R v2 v1289 20) v153 148) v132 92) v150 80) v134 84) v28 52) 176) 76) 116) v1029 46) v443 12) v8514 108) 42) v45 128) 100) v23 64) v9 16) v8 40) 48
    have v663:= R (R (R v0 (R v21 (R (R (R v14 v880 54) (R (R v133 (R v159 (R (R v146 (R v525 (R (R (R (R (R v12 (R v432 v32 123) 107) v1291 63) v503 111) v70 43) v8644 125) 39) 118) v67 38) 47) 46) v17 176) 184) v599 78) 94) 42) v45 128) v8 40
    have v646:= R (R v0 (R (R (R (R (R v609 (R v5 (R (R v2 (R (R (R (R v133 (R v7 (R (R v11 v1208 102) v67 38) 86) 46) v453 22) v22 176) v480 148) 20) v434 82) 26) 140) v42 84) v255 90) v14299 94) v885 28) 42) v9 16
    have v351:= R v15 (R (R (R v365 (R v340 v555 116) 108) v124 104) v422 68) 100
    have v1306:= R (R v525 v70 39) v67 38
    have v992:= R v102 (R v0 (R (R v15 (R v483 (R (R (R (R (R (R (R (R (R v102 (R (R (R v483 (R (R (R (R (R v102 (R (R (R (R v483 (R (R (R (R (R v0 (R v663 (R (R (R (R (R v16 (R v6 (R (R v2 (R v481 (R (R (R (R (R v133 (R v525 v67 38) 46) v726 39) v12926 151) v153 176) v521 19) 148) 20) (R (R v15 (R (R (R v130 (R (R v77 (R v340 (R (R v12 (R (R (R v3 (R v13 v387 39) 12) v212 103) v304 28) 43) v198 76) 104) 20) v1015 107) 108) v235 68) v134 116) 100) v9 16) 84) 27) 23) v353 83) v126 91) v87 87) v1276 31) 95) 42) v45 128) v23 64) v9 16) v8 40) 48) v621 44) v605 112) v721 36) 126) (R v102 (R (R (R (R v483 (R (R (R (R v15 (R (R v0 (R (R v133 (R (R (R (R (R v14 (R v34 (R (R v908 (R (R v21 (R v481 (R (R (R (R v16 (R v340 (R (R v13 v212 103) v27 39) 104) 23) v235 68) v134 116) v87 87) 84) 95) (R v15 (R (R v912 (R v7 (R (R (R (R v11 v571 102) v33 38) v235 68) v134 116) 22) 84) v179 86) 100) 94) 20) v990 80) 55) 54) v479 92) v17 184) v153 148) v22 140) 176) v155 46) 42) v45 128) 100) v23 64) v9 16) v8 40) 48) v621 44) v605 112) v721 36) 126) 110) v646 92) v23 64) v8 40) 48) v621 44) v605 112) 126) v351 80) v721 36) (R (R v130 (R (R (R v12 (R (R v3 (R v0 (R (R (R v6 (R v5 (R v267 v98 122) 90) 91) v183 26) v395 27) 42) 12) (R (R v133 (R v159 (R v1306 v1244 110) 47) 46) v22 176) 140) 43) v198 76) v236 107) 108) v28 116) 52) v621 44) v605 112) v8 40) v9 16) v23 64) 48) 100) v721 36) 42) 126
    have v391:= R (R v1269 v58 36) v622 108
    have v1077:= R v450 (R v5 v343 26) 10
    have v1484:= R v958 v40 36
    have v628:= R (R v4 (R (R v2 (R (R (R v4 (R (R (R v3 (R (R v90 (R v60 (R (R (R v144 (R (R (R (R (R v157 (R v21 v126 95) 91) v486 94) v128 107) v63 79) v290 109) 111) (R (R (R v0 (R (R (R (R v1077 v1482 90) v342 78) v114 106) v520 109) 42) v45 128) v29 80) 110) v156 11) 75) 74) v55 108) 76) v45 128) v29 80) 112) v1484 12) v42 92) 84) v239 20) 112) v73 68
    have v1483:= R (R v450 v232 90) v599 78
    have v753:= R v628 (R (R (R v2 (R (R (R v0 (R (R (R (R v3 (R (R v90 (R v54 (R v60 (R (R (R (R (R v21 (R (R v157 v126 91) v893 79) 95) v1483 94) v14403 11) v585 107) v944 10) 75) 43) 74) v55 108) 76) v45 128) v29 80) v626 106) 42) v1484 12) v42 92) 84) v239 20) v73 68) 48
    have v926:= R v3 (R (R v2 (R (R v0 (R (R v133 (R (R v14 (R v34 (R (R v3 (R (R v2 (R (R (R v21 (R (R (R (R v7 (R (R (R v190 (R v11 (R (R (R v486 (R (R v90 (R v785 (R (R (R v432 v708 63) v402 111) v1315 123) 75) 108) (R (R v5 (R v0 (R v1483 v343 10) 42) 26) v232 90) 74) 79) v396 109) v347 106) 102) 116) v33 38) v122 82) 22) v616 125) v179 86) v232 90) 94) v45 128) v42 92) 84) v150 80) 76) (R (R (R v16 (R v6 (R (R (R v13 (R v216 (R (R (R v172 (R (R v785 v404 74) v437 75) 78) v442 107) v282 109) 111) 103) v510 119) v27 39) 27) 23) v126 91) v87 87) 95) 55) 54) v17 184) 176) v155 46) 42) v42 92) 84) v150 80) 76
    have v873:= R v11 (R v146 v659 118) 102
    have v807:= R v0 (R v133 (R v159 v1306 47) 46) 42
    have v1486:= R (R v15 (R (R v2 (R (R v340 (R v77 (R (R v21 (R v1438 v232 90) 94) v353 95) 83) 104) v134 116) 84) v45 128) 100) v351 80
    have v1487:= R (R v15 (R v628 (R (R (R (R (R v0 (R v1486 (R (R v3 (R (R v252 (R (R (R (R v11 (R v13 (R (R v494 (R (R v14 (R v34 (R (R (R v7 (R v16 (R (R v21 v87 95) v179 94) 87) 86) v27 23) v33 22) 55) 54) v17 184) 176) v67 46) 39) 38) v212 103) v516 102) v116 52) 104) v198 108) 76) v257 12) 20) 42) v45 128) v73 68) v309 16) v627 40) 48) 100) v351 80
    have v541:= R v102 (R v992 (R v628 (R (R (R (R v1487 (R (R (R v3 (R v2 v257 20) 12) v42 84) v132 76) 92) (R v992 (R (R v102 (R (R (R (R v2 (R v3 (R (R (R (R v992 (R (R v3 (R (R (R v2 (R (R v102 (R v628 (R v0 (R (R (R (R (R (R (R (R (R v663 (R (R (R (R v6 (R v77 (R v455 (R (R v3 (R v0 (R (R v60 (R v90 (R (R v526 (R (R v129 (R (R (R (R v5 (R v122 (R (R v873 (R (R v789 v35 34) v67 46) 38) v343 10) 86) 26) v98 90) v349 58) v71 106) 122) v32 123) 107) v156 11) 74) 75) v46 44) 42) 76) (R (R (R v12 (R v807 (R (R v14 (R (R v208 v109 62) v53 118) 54) v17 184) 176) 43) v248 107) v1228 122) 108) 82) 116) 27) v353 83) v126 91) v398 94) 95) v926 110) v45 128) v73 68) v309 16) v627 40) v23 64) v753 112) v46 44) 42) 48) 126) v42 92) 84) v148 20) v150 80) 76) v40 12) 4) (R v1452 v28 116) 52) v150 80) v42 92) 76) 84) v40 12) v148 20) v45 128) 126) v73 68) 4) 36) v753 112) v23 64) 48) 4) 126
    have v796:= R v0 (R (R v245 (R v133 v72 176) 164) v67 46) 42
    have v1489:= R v146 v993 118
    have v1491:= R v541 (R (R v102 (R v0 (R (R v483 (R (R (R (R (R (R (R v15 (R v2 (R (R v1486 v235 68) v42 92) 84) 100) (R (R (R (R (R v1289 v45 128) (R (R (R v133 (R v14 (R (R v1489 v67 38) v957 110) 54) 46) v182 184) v153 176) 148) v646 92) v1490 84) v720 52) 20) v8 40) v9 16) v621 44) v351 80) v605 112) 48) (R v541 (R (R v102 (R v0 (R (R (R (R (R v728 (R (R (R (R (R (R v11 (R (R (R v102 (R v541 (R (R (R v728 (R (R v0 (R (R (R (R (R (R (R (R v2 (R v102 (R v541 (R (R (R v728 (R (R v0 (R (R (R (R (R (R (R v657 (R v663 (R (R (R (R v208 (R v77 v540 116) 122) v353 83) v398 94) v993 118) 95) 54) v45 128) v1488 62) v9 16) v646 92) v428 112) v426 44) 42) v25 40) 48) v57 52) v193 64) 60) 126) 84) (R (R v926 (R v133 (R (R (R (R (R (R v5 (R v11 (R (R (R v723 v396 109) v333 78) v232 94) 102) 90) v909 38) v183 26) v72 164) v22 140) v618 76) 176) 12) v155 46) 110) v45 128) v488 100) v9 16) v646 92) v428 112) v426 44) 42) v25 40) 48) v57 52) v193 64) 60) 126) (R (R (R v657 v1489 54) (R (R (R v0 (R (R (R (R v133 (R (R v916 v153 148) v172 95) 176) v396 109) v333 78) v155 46) 42) v45 128) v9 16) 110) v1490 84) 20) (R v11 (R (R (R v181 (R (R v102 (R v0 (R (R v133 (R (R (R v14 v990 54) v17 184) v22 140) 176) v155 46) 42) 126) v9 16) 110) v124 104) v253 70) 102) 80) 102) v796 38) (R (R (R (R v0 (R (R (R (R (R (R v133 (R (R v1435 v67 38) v957 110) 46) (R (R (R (R (R (R (R v0 (R (R (R (R v14 (R v11 (R v176 v993 118) 102) 54) v909 38) v17 184) v72 164) 42) v193 64) v57 52) v488 100) v25 40) v79 104) v154 70) 176) v154 70) v79 104) v193 64) v426 44) 42) v25 40) v9 16) v428 112) 68) v646 92) v428 112) v9 16) 48) v25 40) v426 44) v488 100) v57 52) 42) 126) v193 64) 60) 36) 42) 126) v193 64) 60
    have v994:= R v541 (R (R v102 (R v1491 (R (R (R v1487 (R (R v130 v1416 108) v1418 116) 92) (R v541 (R v0 (R v102 (R v1491 (R v628 (R (R (R (R (R (R (R (R (R (R (R (R v2 (R v3 (R (R (R (R v663 (R (R (R (R v6 (R v77 (R (R (R (R v515 (R v60 (R (R (R v792 (R v526 v897 107) 43) v156 11) v886 111) 75) 125) v14753 123) v14755 108) v540 122) 116) 27) v353 83) v126 91) v398 94) 95) v150 80) v42 92) v926 110) 76) 84) v40 12) v148 20) v57 52) v45 128) v193 64) v1488 62) v73 68) v309 16) v627 40) v753 112) v553 44) 48) 4) 126) 42) 60) 36) v753 112) 4) 126) v193 64) 60
    have v127:= R v11 (R v176 (R v181 v1493 110) 118) 102
    have v1117:= R v4 (R v0 (R (R (R v14 (R v133 v17 176) 184) v67 46) v33 54) 42) 48
    have v59:= R v102 (R v994 (R (R (R v127 (R (R (R v7 (R (R v0 (R v377 (R (R v4 (R (R (R v1117 v46 44) v9 16) v23 64) 48) (R v994 (R v377 (R (R (R v2 (R (R (R v16 (R (R v7 (R (R (R (R v102 (R (R v11 (R v181 v219 110) 102) (R (R (R (R v994 (R v377 (R (R (R (R v2 (R (R (R v7 (R (R v102 (R v0 (R (R (R v1441 (R v14 (R (R (R (R (R (R v241 (R v249 v234 4) 6) v31 164) v310 166) v1448 102) v523 100) v67 46) 184) 48) v35 34) v33 54) 42) 126) v414 52) 22) v231 86) v148 4) 20) v279 84) v25 40) v58 44) 36) 88) (R (R (R (R v1444 (R (R (R v702 (R v953 (R v270 v869 55) 21) 7) v31 184) v15292 150) 164) v23 48) v1229 16) v15297 30) 64) v136 6) v33 54) 38) 126) v174 104) v412 70) v414 52) 22) v231 86) 23) v610 87) v148 4) 20) v279 84) v25 40) 36) 88) 112) 36) 42) v414 52) 22) v231 86) v89 40) 38) v412 70) v174 104) 88) 126
    have v1506:= R (R (R v719 (R v650 v518 87) 83) v471 95) v30 123
    have v1133:= R v701 v1236 41
    have v1507:= R (R v2 (R (R (R (R (R (R v0 (R (R (R v3 (R v241 (R (R (R (R v90 (R (R v54 (R (R v254 (R (R v13 (R (R v317 (R v44 (R (R v92 (R v1133 v15436 10) 47) v110 106) 48) 110) v66 111) 103) v20 39) 35) v446 100) 43) v83 104) 74) v55 108) v131 92) v62 80) 102) 76) v35 34) v40 12) 42) v18 128) v234 6) v73 68) v309 16) v391 44) 84) v239 20
    have v143:= R (R (R v1 (R (R (R v14 (R (R (R (R (R (R (R (R (R v0 (R (R v15 (R v82 (R (R (R v54 (R (R v2 (R v3 (R (R (R (R v105 (R v39 (R v250 (R v51 (R (R (R (R v5 (R v6 (R v1506 v397 92) 91) 90) v473 75) v38 27) v37 26) 11) 19) 30) 31) v381 44) v145 28) v26 16) 12) 20) v192 76) 43) v134 84) v76 108) 116) 100) (R (R (R (R (R v0 (R (R (R v245 (R v142 (R (R (R v54 (R (R (R v13 (R v301 (R (R (R v206 (R v16 (R (R (R v44 (R (R v92 (R v359 (R (R (R (R (R v431 (R (R v300 v15368 31) v15370 30) 29) v1496 14) v360 2) v491 45) v651 15) 6) 47) v9 16) 48) v263 7) v224 80) 23) 71) v324 87) v66 111) 119) 103) v284 3) v20 39) 43) v76 108) v85 104) 35) 100) v58 44) v35 34) 42) v18 128) v120 160) v17 176) v31 164) 36) 42) v120 160) v64 140) v182 148) (R (R v2 (R v958 v1507 36) 84) v239 20) 4) v31 164) v17 176) v310 166) v743 170) 184) v211 54) v390 46) 62) v59 96) v89 40
    have v1508:= R (R v730 v147 57) v715 45
    have v293:= R (R v16 (R v7 (R v439 (R (R v394 v210 70) v407 85) 71) 86) 87) v27 23
    have v1509:= R (R (R (R v214 (R v44 (R (R v6 v632 27) v30 91) 108) 123) v731 80) v63 111) v18 128
    have v229:= R (R v50 v342 78) v520 109
    have v334:= R (R v229 v1369 79) v440 93
    have v849:= R (R (R (R (R (R v197 (R v409 (R (R (R v169 (R v94 v1503 116) 82) v1367 122) v616 94) 125) 83) v15681 111) v936 108) v93 70) v99 71) v18 128
    have v560:= R (R (R v229 (R v409 v63 111) 79) v616 125) v576 93
    have v806:= R (R v16 (R v7 (R (R (R (R (R (R (R v229 (R (R (R v214 (R v44 (R (R (R v6 (R v3 v49 12) 27) v55 76) v30 91) 108) 123) v731 80) v63 111) 79) v293 93) v560 94) v849 104) v334 95) v18 128) v52 119) 86) 87) v27 23
    have v1039:= R (R (R v300 (R v5 (R (R v208 v98 122) v287 94) 90) 30) v313 26) v783 31
    have v1510:= R (R v143 (R (R (R (R v0 (R v245 (R (R (R v14 (R v34 (R (R v225 (R (R (R (R (R (R v7 (R v16 (R (R (R (R v0 (R v245 (R (R v34 (R v225 (R (R v16 (R v14 (R (R v7 (R (R (R (R (R v143 (R (R (R (R (R (R (R (R (R v105 (R v39 (R (R (R (R (R (R v7 (R (R v16 (R (R (R v0 (R (R (R (R v208 (R v322 (R (R (R (R (R v551 (R v5 (R v50 (R (R (R (R v887 v890 70) v449 80) v1480 14) v343 74) 78) 26) 10) v366 109) v98 90) v349 58) v71 106) 125) 122) v229 110) v1509 79) (R v7 (R (R (R v16 (R (R (R v0 (R (R (R v197 (R v169 (R (R (R (R v6 (R v5 (R (R (R (R v54 (R v94 (R (R (R v307 v1508 41) v349 58) v71 106) 122) 43) v15484 14) v756 108) v369 15) 26) 27) v100 90) v1503 116) v138 91) 82) 83) v93 70) v99 71) 42) v18 128) v331 95) 87) v497 29) v287 94) 86) 104) 42) v18 128) v331 95) 87) v287 94) 86) (R (R (R (R (R v208 (R v702 (R (R (R (R (R (R v5 (R v431 (R (R v730 (R (R v717 (R v15550 (R (R v54 v147 43) v756 108) 41) 27) v867 10) 57) (R v405 v12991 141) 159) 2) 26) v15560 15) v364 3) v98 90) v349 58) v71 106) 7) 122) v1134 6) v575 110) v15570 14) v15572 45) 46) v293 93) v287 94) v497 29) v331 95) 30) 31) v59 96) v18 128) v35 34) v326 160) v451 170) v184 53) v251 63) v53 118) 126) v211 62) v329 50) v227 51) v52 119) 86) v33 22) 54) 87) v27 23) 39) 55) v31 184) 164) 42) v58 44) v89 40) (R (R (R v6 (R (R (R (R v214 (R v719 (R v197 (R (R (R v782 (R (R (R v78 v55 108) v99 104) v224 80) 76) v128 107) v63 79) 71) 75) 111) v332 95) v138 83) v30 123) 91) v1039 27) v806 110) 28) 87) 86) v27 23) v52 119) v33 22) v211 62) v53 118) 39) v251 63) 55) 54) v31 184) v326 160) 164) 42) v59 96) v18 128) v89 40) 126) v58 44
    have v824:= R (R v16 (R v7 (R (R (R v0 (R (R (R (R v229 (R (R (R v214 (R (R (R (R v6 (R v44 (R (R (R v289 (R v169 (R v606 v15693 26) 82) 58) v93 70) v956 28) 104) 27) v1415 108) v215 59) v30 91) 123) v731 80) v63 111) 79) v293 93) v560 94) v334 95) 42) v18 128) v52 119) 86) 87) v27 23
    have v1007:= R (R (R v0 (R v2 (R (R v245 (R (R v34 (R v225 (R (R v16 (R v14 (R (R v7 (R (R v143 (R (R (R (R (R (R (R v1510 (R (R (R (R v16 (R v7 (R (R v105 (R v39 (R (R (R (R v208 (R v322 (R (R (R (R (R v144 (R v289 (R (R (R v50 (R v6 (R (R (R v78 (R v594 v79 68) 104) v654 83) v449 80) 91) 78) v665 27) v63 79) 59) 111) v366 109) v540 116) v1075 58) v673 108) 125) 122) v293 93) v287 94) v331 95) 30) 31) v18 128) 86) 87) v27 23) (R (R (R (R v6 (R v5 (R v3 (R (R v1377 v75 68) v138 83) 76) 90) 91) v655 12) v419 26) v956 27) 28) v824 110) 60) v59 96) v326 160) v763 188) v507 148) v251 63) v53 118) 126) v211 62) 86) v33 22) 54) 87) v27 23) 39) 55) v31 184) 164) v103 100) 84) 42) v58 44) v89 40
    have v24:= R v12 (R v54 v195 108) 107
    have v563:= R v0 (R (R (R v15 v245 36) v103 100) v391 44) 42
    have v1360:= R (R (R (R (R v431 v491 45) v651 15) v285 29) v1496 14) v360 2
    have v542:= R (R (R v24 (R (R v0 (R (R (R v245 (R v142 (R (R (R (R (R v13 (R (R v323 (R (R (R (R v317 (R v44 (R v359 (R v229 (R (R v92 v1360 47) v306 46) 93) 6) 48) 110) v433 79) v263 7) v224 80) 71) v66 111) 103) v284 3) v20 39) v76 108) v291 104) 35) 100) v58 44) v35 34) 42) v18 128) 43) v17 176) v31 164
    have v1009:= R v129 v98 122
    have v1089:= R v1009 v30 123
    have v652:= R v24 (R (R v0 (R (R (R (R (R (R (R (R v24 (R (R v0 (R (R v2 (R (R v15 (R (R (R v3 (R (R (R v51 (R v119 (R (R (R v6 (R v5 v1089 90) 91) v286 26) v38 27) 10) 11) v381 44) v145 28) 12) v192 76) v76 108) 100) v542 36) 20) v563 84) 42) v18 128) 43) v64 140) v31 164) (R (R (R v2 (R (R (R v15 (R (R (R (R (R v3 (R (R v254 (R (R (R (R v13 (R (R (R v317 (R v44 (R (R (R v92 (R v1052 (R v1507 (R (R v692 v1184 53) v491 45) 54) 37) 47) v219 102) v306 46) 48) 110) v106 104) v66 111) 103) v20 39) v55 108) v62 80) 35) v447 165) 76) v35 34) v222 3) v223 2) v40 12) 36) v103 100) v391 44) 84) v239 20) v234 6) 4) v31 164) v17 176) v310 166) v743 170) 42) v18 128) 43
    have v327:= R (R v92 v70 47) v67 46
    have v1495:= R v197 (R v549 v30 91) 83
    have v489:= R (R v16 (R v7 (R (R (R (R (R (R v229 (R (R (R v214 v1495 123) v376 71) v63 111) 79) v293 93) v560 94) v334 95) v18 128) v52 119) 86) 87) v27 23
    have v1024:= R v50 (R v439 v440 95) 93
    have v1071:= R v143 (R (R v24 (R (R (R v0 (R (R v14 (R v34 (R (R (R v225 (R (R (R (R (R (R (R (R v143 (R (R v14 (R (R v7 (R (R (R v225 (R (R v34 (R v24 (R (R (R v0 (R (R v15 (R (R (R (R (R (R v2 (R (R v3 (R v78 (R (R (R v327 (R (R (R v105 (R v39 (R v51 (R v119 (R (R (R (R (R (R (R v1020 v1021 158) v1965 14) v800 2) v388 3) v287 94) v497 29) v183 26) 10) 11) 30) 31) v22 140) v61 160) 176) v381 44) v145 28) 48) 12) v489 110) 20) v192 76) v103 84) v76 108) v85 104) v351 80) 100) (R (R v143 (R (R v34 (R v225 (R (R v16 (R v14 (R (R v7 (R (R (R v24 (R (R v0 (R (R (R (R v142 (R (R (R (R v0 (R v24 (R (R v143 (R (R v225 (R (R (R (R v142 (R (R (R v1007 (R (R (R v34 (R (R v16 (R v14 (R (R (R (R (R (R (R (R (R (R (R (R v94 (R v74 (R v144 (R v6 (R (R (R (R v5 (R v322 v998 94) 26) v304 28) v1155 125) v98 90) 27) 111) 123) 122) v191 91) v18 128) (R (R v3 (R (R v51 (R v119 (R v105 (R v39 (R (R (R (R (R (R (R v717 v876 159) v497 29) v331 95) v800 2) v754 15) v388 3) v632 27) 30) 31) 10) 11) v145 28) 12) v55 76) 108) v489 110) v258 116) v1510 84) v59 96) v251 63) v53 118) v211 62) v33 22) 54) 87) v27 23) 55) v326 160) v121 140) 20) v327 48) v72 176) 164) v20 35) v35 34) v58 44) 39) v652 184) 126) v89 40) 43) 42) (R (R (R (R (R (R v78 (R v144 (R (R (R v1024 v290 109) v449 78) v224 71) 111) 80) v889 79) v489 110) v103 84) v76 108) v85 104) 100) v327 48) v72 176) 164) v20 35) v58 44) v35 34) 42) v18 128) 43) v251 63) v53 118) 86) v33 22) 54) 87) v27 23) 39) 55) v652 184) 126) v89 40) 36) 42) v59 96) v18 128) 43) 55) v251 63) 39) v53 118) v211 62) 86) v33 22) 54) v652 184) 126) v89 40) (R (R (R v2 (R (R (R v15 (R (R (R (R (R (R v3 (R (R v104 (R v254 (R (R (R (R (R (R (R (R v60 (R v90 (R (R (R (R v144 (R (R v558 v201 47) v128 107) 111) (R (R (R v16 (R v7 (R (R (R v0 (R (R (R (R (R v701 (R (R v105 (R v39 (R (R (R v1020 v497 29) v343 26) v2176 14) 30) 31) v560 94) 10) v806 28) v334 95) v306 46) v114 106) 42) v18 128) v52 119) 86) 87) v27 23) v391 44) 110) v156 11) v327 48) 74) 75) v344 171) v72 176) v451 170) v326 160) v147 41) v55 108) v62 80) 164) 57) v1021 158) 76) v20 35) v35 34) v222 3) v223 2) v40 12) 36) v103 100) v391 44) 84) v239 20) v73 68) 4) v227 51) v33 22) v329 50) v211 62) v53 118) 39) v251 63) v184 53) 55) 54) v652 184) 42) v59 96) v18 128) 43) v89 40) 126
    have v1240:= R v157 v408 91
    have v1054:= R (R (R v1240 v128 107) v63 79) v99 71
    have v1212:= R v3 (R (R (R v78 (R v144 (R (R (R (R (R v60 (R (R (R v157 v191 91) v156 11) v258 116) 75) v128 107) v63 79) v85 100) v79 68) 111) 104) v18 128) v55 108) 76
    have v1064:= R v34 (R (R (R v489 v33 22) v53 118) v251 63) 55
    have v671:= R (R (R (R v0 (R (R (R v24 (R (R v142 (R (R (R v241 v1064 54) v31 184) v292 166) 164) v20 35) 43) v89 40) v35 34) 42) v58 44) v306 46) v219 102
    have v1068:= R v13 (R (R v44 v106 104) v66 111) 103
    have v463:= R v143 (R (R v1071 (R (R (R (R (R (R v3 (R (R v192 (R (R v1212 (R v1068 v671 39) 110) (R v1071 (R (R v3 (R (R (R (R (R v143 (R (R (R v563 (R (R (R v60 (R v14 (R v34 (R (R v225 (R (R (R (R (R (R v16 (R (R v78 (R v144 v1054 111) 104) (R (R v16 (R v7 (R (R (R (R (R (R (R (R (R v229 v293 93) v1509 79) v560 94) v849 104) v806 28) v334 95) v18 128) v103 100) v52 119) 86) 87) v27 23) 110) 87) v27 23) v52 119) v33 22) v53 118) v156 11) 39) v251 63) 55) 54) 75) v31 184) v75 68) 164) v18 128) v89 40) 126) v385 80) v309 4) v9 48) v55 108) 76) v26 12) 16) 84) 36) v55 108) 76) v26 12) v9 48) v309 4) v311 6) v385 80) 16) v18 128) 126
    have v1514:= R v0 (R v24 (R v463 (R (R v143 (R (R (R (R (R v563 (R v15 (R (R (R (R v1007 (R v14 (R v34 (R (R v225 (R (R (R (R (R (R (R v105 (R v39 (R (R v16 (R (R (R (R v208 (R v322 (R (R (R (R v144 (R v289 (R (R (R v50 (R v6 (R (R (R v78 (R v197 v99 71) 104) v138 83) v449 80) 91) 78) v665 27) v63 79) 59) 111) v366 109) v1075 58) v673 108) 125) 122) v293 93) v3063 94) v3066 95) 87) v824 110) 30) 31) v27 23) v52 119) v33 22) v53 118) v3110 62) v438 28) 39) v251 63) 55) 54) 20) v31 184) v1079 160) v676 188) 36) 164) v103 100) v59 96) v18 128) v89 40) 126) v379 44) 60) 43) 42
    have v1513:= R (R (R v671 (R v14 (R v34 (R (R (R v489 v53 118) v136 22) v251 63) 55) 54) 6) v542 184) v89 40
    have v1144:= R (R v144 (R (R (R v169 (R v50 v890 78) 70) v63 79) v434 82) 111) v366 109
    have v1120:= R v143 (R (R (R (R v13 (R v225 (R (R (R v323 (R (R (R v15 (R v44 v76 108) 100) v224 80) v542 36) 71) v106 104) v66 111) 184) 103) (R (R v463 (R (R (R (R v15 (R (R (R v78 v76 108) v85 104) v351 80) 100) (R v2 (R (R v0 (R v24 (R (R v143 (R (R (R (R (R (R (R v14 (R v34 (R v142 (R (R (R (R (R (R v7 (R v16 (R v105 (R v39 (R (R (R v208 (R v322 (R (R (R v1144 v98 90) v673 108) v293 93) 125) 122) v331 95) v287 94) 30) 31) 87) 86) v326 160) v27 23) v33 22) v211 62) v53 118) 164) 55) 54) v20 35) v542 184) v35 34) v59 96) v18 128) v89 40) 126) v379 44) 43) 42) v438 28) 20) 36) (R v463 (R (R v2 (R (R v0 (R v24 (R (R v143 (R (R (R (R (R v15 (R (R v82 (R (R (R (R v44 (R (R (R v229 (R (R v14 v1064 54) (R v3 (R v0 (R (R (R v39 (R v51 (R v119 (R (R (R (R (R v6 (R v5 (R v868 v417 89) 90) 91) v469 74) v286 26) v38 27) v1512 94) 10) 11) 30) v64 140) v120 160) 42) 12) 184) 93) v63 79) v192 76) 111) v540 122) v76 108) v85 104) 116) v351 80) 100) v1513 36) v59 96) v18 128) v89 40) 126) v379 44) 43) 42) v438 28) 20) v1514 84) 60) 110) v18 128) 60) v1514 84) 39) v18 128) v89 40) 126
    have v1515:= R (R v16 (R (R v3 (R (R v0 (R v24 (R (R (R (R (R v60 (R v346 (R v78 (R v1054 v156 11) 104) 111) 75) v824 110) v75 68) v18 128) v379 44) 43) 42) v55 108) 76) v52 119) 87) v27 23
    have v784:= R v15 (R v365 v76 108) 100
    have v1141:= R v463 (R v143 (R (R (R (R v1120 (R (R (R v3 (R (R v1068 (R v0 (R v1120 (R (R v3 (R (R v192 (R (R (R (R v24 (R v463 (R (R v143 (R (R (R (R v142 (R (R (R (R v14 (R v34 (R (R (R (R (R (R v16 (R (R v2 (R (R (R v346 (R v78 (R v250 (R (R (R (R (R v60 (R (R v157 (R (R v197 v518 83) v332 95) 91) v156 11) 75) v79 68) v99 71) v128 107) v63 79) 19) 104) 111) v438 28) v671 110) 20) v1515 84) 87) v27 23) v52 119) v33 22) v53 118) v251 63) 55) 54) v31 184) v507 148) v763 188) 164) v20 35) v18 128) v89 40) 126) v379 44) 60) 43) v385 80) v311 6) v35 34) 36) v55 108) 76) v26 12) 16) 42) 39) v55 108) 76) v26 12) v385 80) 16) v18 128) (R (R (R v13 (R v225 (R (R (R v323 (R (R v784 v161 68) v542 36) 71) v106 104) v66 111) 184) 103) (R v143 (R (R (R (R v0 (R v24 (R (R (R (R (R v327 (R (R (R (R (R v171 (R v14 (R v34 (R v2 (R (R (R (R (R (R v130 (R (R v39 (R (R v208 v16424 94) v540 122) 30) v489 110) 116) v438 28) v33 22) v16432 118) v16434 36) v76 108) 20) 55) 54) 100) v563 84) v17 184) v72 164) v61 160) 176) v59 96) v18 128) v89 40) v379 44) 43) 42) v9 16) v16455 63) v16457 62) 126) 39) v9 16) 48) v89 40) 126) 60
    have v600:= R v143 (R (R v24 (R (R v0 (R v463 (R (R v1141 (R (R (R (R v2 (R (R v15 (R (R (R v3 (R (R (R v90 (R (R v13 (R v225 (R (R (R (R (R (R v317 (R v44 (R v254 (R (R (R (R v92 v1133 47) v4588 10) v306 46) v114 106) 35) 48) 110) v31 164) v17 176) v743 170) v106 104) v66 111) 184) 103) (R v1141 (R (R v2 (R (R v15 (R (R v3 (R (R v0 (R (R (R v24 (R v463 (R (R v143 (R (R (R v254 (R (R (R (R (R v14 (R v34 (R (R (R v1515 v33 22) v53 118) v251 63) 55) 54) v327 48) v31 184) v72 176) v763 188) 164) v20 35) v89 40) 126) v379 44) 60) 43) v309 16) v35 34) 42) v62 80) 76) v40 12) 36) v103 100) 84) v239 20) 4) 39) 74) v55 108) v62 80) 76) v35 34) v40 12) 36) v103 100) 84) v239 20) v309 16) v73 68) 4) v379 44) 60) 42) v18 128) 43) v89 40) 126
    have v325:= R (R (R (R v6 (R v3 v1205 12) 27) v131 76) v151 91) v461 28
    have v435:= R v0 (R v3 (R (R v51 (R v119 (R (R (R v6 (R v5 v397 90) 91) v286 26) v38 27) 10) 11) v381 44) 12) 42
    have v302:= R (R v2 (R (R v1391 v131 76) v103 100) 84) v239 20
    have v386:= R v24 (R (R v600 (R (R (R v13 (R v225 (R v301 (R (R (R (R (R v16 (R (R v2 (R (R (R v6 (R (R v3 (R v435 v26 16) 12) v162 76) 91) v490 27) v436 28) 20) v563 84) 23) v31 164) v182 148) v64 140) v324 87) 119) 184) 103) (R v600 (R (R v143 (R (R v24 (R (R (R v0 (R (R v600 (R (R v143 (R (R v24 (R (R v0 (R (R v600 (R v143 (R (R v24 (R (R (R (R v15 (R (R (R (R (R v44 (R v78 (R (R v2 (R (R v229 (R (R v435 (R (R (R v105 (R v39 (R v14 (R v34 (R (R (R (R v293 v33 22) v53 118) v1512 94) v16594 95) 55) 54) 30) 31) v64 184) v178 160) 140) v436 28) 93) v63 79) 20) v192 76) 110) 111) v103 84) v76 108) v85 104) v351 80) 100) (R v600 (R v143 (R (R v24 (R (R (R v0 (R (R (R (R (R v14 (R v34 (R v142 (R (R (R (R (R (R (R v7 (R v16 (R (R v2 (R (R (R v105 (R v39 (R (R (R v208 (R v322 (R (R (R v1144 v4793 90) v1286 108) v293 93) 125) 122) v287 94) v331 95) 30) 31) v436 28) v1513 110) 20) v325 84) 87) 86) v121 140) v326 160) v27 23) v33 22) v211 62) v53 118) 164) 55) 54) v20 35) v542 184) v58 44) v35 34) 42) v59 96) v18 128) 43) v89 40) 126) 92) 36) v59 96) v18 128) 43) v89 40) 126) 92) (R (R (R (R v3 (R (R (R (R (R v2 (R v192 (R v5 (R (R (R (R (R (R v142 (R v346 (R v78 (R (R (R (R (R (R (R v14 (R v7 (R (R (R v169 (R v50 v1362 78) 94) v1311 93) v53 118) 86) 54) v453 22) v93 70) v63 79) v290 109) v31 184) v507 148) 104) 111) 164) v671 110) v20 35) v58 44) v35 34) v434 82) 26) 36) 20) v918 28) v493 90) v662 108) v131 84) 76) v26 12) v311 6) v385 80) 16) 42) v18 128) 43) v89 40) 126) v302 4) 92) (R (R (R v327 (R (R (R (R (R (R (R v171 (R v14 (R v34 (R (R v2 (R (R (R (R (R (R (R v435 (R v39 (R v1164 (R v192 (R (R v208 v802 122) v5453 94) 36) 116) 30) 76) v489 110) v436 28) v33 22) v211 62) v53 118) v76 108) 20) v251 63) 55) 54) 100) v291 104) v325 84) v17 184) v72 164) v22 140) v61 160) 176) v265 44) v9 16) 48) 42) v59 96) v18 128) 43) v89 40) 126) v302 4) 92) 39) v302 4) 92) v89 40) 43
    have v209:= R (R v1 (R v475 v53 118) 126) v211 62
    have v997:= R v24 (R (R v171 v103 100) v391 44) 43
    have v1114:= R (R (R v444 (R v39 (R (R (R v5 (R (R v16759 (R (R v117 v1381 129) (R (R v359 v364 7) (R v747 v12975 134) 6) 3) 146) v498 82) 90) v648 14) v37 26) 30) 18) v120 160) v182 148
    have v1000:= R v6 (R v129 v30 123) 91
    have v649:= R v39 (R (R v999 v648 14) v430 22) 30
    have v389:= R (R (R v44 (R v3 v55 76) 108) v26 12) v9 48
    have v1008:= R v14 (R v1004 (R v1005 v247 39) 55) 40
    have v199:= R (R v0 (R (R v24 (R (R v11 (R (R (R (R (R (R v11 (R (R v24 (R (R (R v0 (R (R v13 (R v301 (R (R (R v323 (R (R (R (R (R (R (R v1004 (R (R v181 (R (R v1 (R (R (R (R v50 (R (R v784 (R (R (R (R (R (R (R (R (R (R v359 (R v11 (R (R v181 (R (R (R v50 (R (R (R v16 (R v24 (R (R (R (R v44 (R v92 (R (R (R (R (R v1 (R v0 (R v249 (R v167 (R (R (R v649 (R v431 (R (R v43 (R v300 (R (R (R v1000 v783 27) v160 122) v299 60) 31) 58) v1001 30) 14) 28) v284 3) v221 2) 35) 34) 42) 62) (R (R v2 (R (R (R v6 (R (R (R v432 (R v1002 v1578 89) 125) v545 95) v30 123) 91) v490 27) v650 83) 20) v103 84) 100) v491 45) v651 15) v1003 63) 47) 48) (R (R v11 (R (R v181 (R (R (R v50 (R (R v1 (R v24 (R v0 (R (R (R (R v3 (R (R v249 (R v167 (R (R (R v649 (R (R (R v6 (R v5 (R (R (R v718 v417 89) v545 95) v30 123) 90) 91) v141 26) v49 27) 28) v284 3) v221 2) 35) 34) v782 75) 12) v76 100) v195 107) v55 76) 42) 43) 62) v127 126) 93) v357 78) v358 109) 110) v83 104) 102) v58 44) 108) v58 44) v18 128) 43) 23) v127 126) v285 29) 93) v357 78) v358 109) 110) v83 104) 102) 6) v120 160) v84 190) v17 176) v182 148) v31 164) (R (R (R (R (R v3 (R (R v90 (R v44 (R v92 (R (R (R v431 (R (R (R v1085 v1069 142) v1619 10) v648 30) 14) v491 45) v651 15) 47) 48) 74) v55 108) 76) v222 3) v223 2) v40 12) v234 6) 4) v389 16) v58 44) v25 40) 36) v285 29) 93) v357 78) v358 109) v390 46) 62) v17 176) 110) v127 126) 184) v433 79) v210 70) v263 7) v161 68) v224 80) v196 55) 71) v324 87) v66 111) 119) 103) (R (R (R v11 (R (R v24 (R (R v0 (R (R v14 (R (R (R (R (R (R (R (R v14 (R (R (R (R (R v11 (R (R v24 (R (R v0 (R (R (R (R (R v14 (R (R (R (R (R v24 (R (R v0 (R (R v2 (R (R v15 (R (R (R v3 (R (R (R v51 (R (R v250 (R v105 (R (R v6 v1506 91) v473 75) 31) 19) v38 27) 11) v381 44) v145 28) 12) v192 76) v76 108) 100) (R (R (R (R v14 (R (R (R v11 (R (R v24 (R (R v0 (R (R (R v171 (R v142 (R (R (R (R (R (R (R v14 (R (R v24 (R (R v171 (R (R v11 (R (R (R (R v0 (R (R (R (R v14 (R (R (R v24 (R (R v142 (R (R v171 (R (R (R v2 (R (R (R v11 (R (R (R (R v1 (R (R v1409 (R (R (R (R v176 (R v230 (R (R v0 (R (R (R v24 (R (R v142 (R (R (R v171 (R (R (R v2 (R v11 (R (R (R v1114 (R (R (R (R (R v6 (R v5 (R v3 (R (R (R (R v90 (R v129 (R v44 (R (R v1273 v186 104) (R (R (R (R (R (R v16770 (R v874 (R v50 v407 93) 85) 87) v263 7) v66 103) v63 79) v511 82) v1396 94) 71) 111) 122) 74) v328 68) v62 80) v30 123) 76) 90) 91) v145 12) v495 26) v438 60) v304 27) 28) v18 128) v83 104) 102) 20) v997 84) v76 108) 100) v221 2) v504 50) 34) v20 35) 43) v58 44) v31 164) 42) (R (R (R v430 (R v43 (R (R v1000 v160 122) v304 27) 58) 28) v173 30) v16814 60) 22) 86) 118) (R v1 (R (R (R (R (R (R (R v44 (R v359 (R v7 (R (R (R (R (R (R v430 (R v50 (R (R v16 (R v341 (R v300 (R (R (R (R v717 v16730 63) v440 95) v285 29) v304 27) 31) 61) 87) v876 159) 93) 28) v173 30) v911 15) v294 23) v364 3) v63 79) 22) 7) 111) v113 86) v500 6) v253 80) v83 104) v120 160) v84 190) 62) 70) v357 78) v358 109) 110) v390 46) 62) v59 96) v18 128) v83 104) 102) v120 160) v84 190) 20) v997 84) v76 108) 100) v221 2) 34) v20 35) 43) v58 44) v31 164) 184) v209 54) v386 38) v247 40) 42) (R (R v127 (R v942 v253 80) 70) v219 110) 126) v18 128) v83 104) 102) v76 108) 100) v58 44) 43) v31 164) 184) v247 40) v209 54) v386 38) (R (R v92 (R (R v390 (R (R (R v127 (R (R (R (R v317 (R v359 (R (R (R (R (R v50 (R v431 v285 29) 93) v911 15) v364 3) v63 79) v290 109) 7) 111) v735 78) v500 6) v253 80) 70) v16877 14) v155 110) 126) v1076 45) 46) v70 47) 48) v221 2) v76 108) 34) 100) v20 35) v58 44) 42) v18 128) 43) v83 104) 102) v17 176) v31 164) 184) v247 40) v209 54) v386 38) 36) 20) v997 84) 42) v59 96) 43) v120 160) v64 140) v182 148) v31 164) 184) v247 40) v209 54) v386 38) (R (R (R (R v2 (R (R (R v15 (R (R (R (R (R v3 (R v254 (R (R (R v60 (R (R (R (R v44 (R v317 (R (R v92 v155 46) v70 47) 110) 48) (R (R v0 (R (R (R (R v237 (R v558 (R (R (R v104 v147 57) v227 51) v315 53) 41) 55) v66 103) v201 47) v128 107) 42) v247 40) 111) v156 11) v504 50) 75) v55 108) v62 80) 34) 76) v20 35) v223 2) v40 12) v759 3) 36) v103 100) v391 44) 84) v239 20) v337 7) v73 68) 4) 42) v18 128) 43) v83 104) 102) v544 167) v17 176) v31 164) v543 171) 184) v247 40) v209 54) v386 38) (R (R (R (R (R (R (R (R v749 (R v3 (R (R (R (R v192 (R v44 (R (R (R (R (R (R (R v142 (R (R v50 (R v237 (R (R v60 (R (R (R (R (R v558 v1508 41) v156 11) v227 51) v315 53) v285 29) 75) v504 50) 55) 93) v787 68) 34) v66 103) v201 47) v128 107) v63 79) v20 35) v58 44) 111) 36) v55 108) v357 78) v358 109) 76) 110) v26 12) v506 14) v828 15) v9 48) v508 7) v309 4) v385 80) 16) v543 171) v31 164) v544 167) 184) v247 40) 42) v18 128) 43) v83 104) 102) v209 54) v386 38) 39) 42) v59 96) v18 128) 43) v83 104) 102) v209 54) v386 38) (R (R v1008 (R (R (R (R v24 (R (R (R (R (R v2 (R (R v435 (R v39 (R (R v5 (R (R (R (R (R v7 (R v1 v1208 126) 86) v492 94) v37 62) v786 22) v434 82) 26) v493 90) 30) 76) v436 28) 20) v120 160) v64 140) (R v325 v391 44) 84) v64 140) 43) v302 4) (R (R (R (R (R v389 (R v3 (R (R (R (R (R (R (R v13 (R v192 (R v78 (R v5 (R v6 (R (R (R (R (R v167 (R (R (R (R v834 v6534 108) v62 80) v1209 74) v787 68) 100) v437 75) v357 78) v58 44) v20 35) 27) 26) 110) 36) 39) v788 106) v162 91) v493 90) v662 108) v66 103) v128 107) 76) 111) v26 12) v9 48) v1006 40) v385 80) 16) v31 164) 184) v302 4) 92) v209 54) v83 104) 102) v386 38) 43) v18 128) 42) v59 96
    have v80:= R v4 (R v0 (R v133 (R v494 v168 108) 44) 42) 48
    have v1010:= R (R (R v5 v1009 90) v438 60) v495 26
    have v550:= R (R v546 v235 68) v134 116
    have v554:= R v16 (R v2 (R v6 (R (R (R v197 (R v105 v331 31) 95) v304 28) v549 83) 27) 20) 87
    have v803:= R (R v4 (R (R (R (R v0 (R (R v80 (R (R (R (R (R v14 (R v34 (R (R (R (R (R v1 (R v7 (R (R (R v15 (R (R v15 (R v7 (R (R v0 (R v130 (R (R v2 (R (R (R v252 (R v3 (R (R (R (R v5 (R v444 (R (R v169 v498 82) v361 94) 18) 90) v145 28) v154 70) v183 26) 12) 68) v330 76) (R v2 (R (R (R (R v13 (R (R (R v16 (R v554 (R (R (R v197 (R v654 v1010 28) 83) v332 95) v30 123) 91) 87) v27 23) v52 119) 39) v212 103) v99 71) v65 128) 20) 104) 20) v134 84) 116) 42) v9 16) 86) 100) (R (R (R (R v3 (R (R v12 (R (R v5 (R (R (R (R v6 (R v169 (R (R (R (R v163 (R v2 (R v288 v655 28) 20) 60) v498 18) v100 84) v30 123) 82) 91) v361 94) v98 122) v395 27) 90) v656 70) 43) v183 26) 12) v555 116) v236 107) v198 76) 108) 100) (R (R v1 (R (R (R v7 (R (R v4 (R (R (R v0 (R (R v80 (R (R (R (R (R v796 (R v142 (R (R v4 (R (R (R v0 (R (R v80 (R (R (R (R v142 (R (R v796 (R (R v1 (R (R (R (R (R (R (R (R (R (R (R (R (R v12 (R (R v792 (R (R (R (R v13 (R (R (R (R (R (R v16 (R v392 (R (R (R v104 (R (R (R (R (R (R (R v2 (R v16 (R (R (R v3 (R (R (R v250 (R v6 (R v7112 v518 83) 91) 19) v441 27) v145 28) 12) v22 140) v153 148) 87) 20) (R (R (R v2 (R v7 (R (R (R v6 (R v1013 (R (R v1012 (R v250 (R v105 (R v39 (R (R v1016 (R (R (R (R v1011 (R (R v774 (R v538 (R v537 v969 443) 280) 281) (R v864 v293 93) 89) 432) v287 94) v393 95) v6589 25) 412) v1017 454) 30) 31) 19) 391) v304 28) 361) 27) v328 68) v264 91) 86) 20) (R (R (R (R v197 v1018 95) v1842 78) v224 71) v549 83) 80) v264 91) 76) v550 84) v790 475) v1037 496) (R v776 (R v978 v979 528) 296) 517) (R (R v4 (R v0 (R (R (R (R (R (R v1015 (R v1793 (R (R (R (R v789 (R v5 (R (R (R v3 v90 76) v6576 74) v286 12) 26) 10) v98 90) v6578 106) v1014 58) 122) 60) v1797 116) v79 68) v124 80) v65 128) v46 44) 42) 48) v32 123) 104) 57) (R v117 v12964 129) 147) v360 2) 6) 87) v496 3) v653 7) v559 37) v27 23) v52 119) 39) v791 79) v552 109) v442 103) 111) v32 123) 107) (R (R v0 (R (R (R (R (R (R v13 (R (R (R v303 (R (R (R (R (R v1013 (R v546 (R v392 (R v16 (R v1012 (R (R (R (R v1016 (R v2 (R v104 (R v1011 (R (R (R (R v538 (R v537 v639 443) 280) (R v6 (R (R (R (R (R (R v643 (R v640 v641 464) 284) v1010 28) (R v775 (R v972 v12851 484) 290) 474) (R v645 (R v12856 v1428 505) 293) 495) v30 123) (R v777 (R v776 (R v772 v977 527) 296) 297) 516) 91) 453) v147 41) v490 27) 432) 57) 20) 412) v1760 37) v360 2) v134 84) 391) 23) 6) 116) 361) v547 87) v263 7) v161 68) v224 80) 71) v196 119) v212 104) 103) v284 3) v20 39) v153 148) v65 128) v35 34) 42) v548 51) 43) (R v642 (R v981 v982 549) 300) 538) v61 160) v153 148) v213 118) v329 50) v33 22) v1040 559) v793 589) v794 609) v795 629) v65 128) 126) v69 62) 100) v548 51) 35) v35 34) v46 44) v72 164) 176) v67 46) 42) v9 16) v8 40) 48) (R (R (R (R (R v3 (R (R v12 (R v5 (R (R (R (R (R v13 (R v6 (R (R (R (R v303 (R v163 (R (R (R v394 (R v797 v1905 21) 85) v547 87) v210 70) 60) 71) v30 123) v196 119) v1019 93) 91) 103) v361 94) v98 122) v395 27) v20 39) 90) 43) v183 26) 12) v236 107) v799 116) v198 76) v1927 104) 108) 35) 100) v46 44) v35 34) v22 140) v72 164) 176) v67 46) 42) v8 40) v9 16) 48) v213 118) 86) v33 22) v65 128) 126) v69 62) 36) v65 128) 86) 126) v33 22) v69 62) v213 118) v184 53) 55) 54) v17 184) v153 148) v22 140) v61 160) 176) v67 46) 42) v59 96) v9 16) v8 40) 48) v199 112
    have v660:= R v4 (R v0 (R (R (R v1 (R v657 (R v146 v53 118) 54) 126) v155 110) v68 62) 42) 48
    have v1026:= R (R v34 (R v14 (R (R v0 (R (R v164 (R (R (R v249 (R v167 (R (R (R (R v7 (R v13 (R (R (R (R v12 (R (R v392 (R (R v185 (R (R (R v16 (R v999 (R v1024 v658 78) 14) 87) v791 79) v552 109) 111) v32 123) 6) v27 23) 107) v496 3) v653 7) v221 2) 39) 86) v93 70) v99 71) v499 43) 35) 34) v170 103) v125 22) 104) v200 100) 42) v72 164) 54) 55) v17 184
    have v801:= R (R v34 (R (R (R (R v1025 (R v16 (R v1018 v1369 79) 87) 95) v27 23) v52 119) v362 63) 55) v65 128
    have v363:= R v11 (R v13 (R (R (R v127 (R v303 v210 71) 70) v196 119) v266 104) 103) 102
    have v1031:= R v11 (R v15 (R (R v4 (R v0 (R v80 (R (R (R (R (R v365 (R v12 v236 107) 108) v807 43) (R v11 (R (R v181 v154 70) v79 104) 102) 68) v1029 44) v155 110) 46) 42) 48) v186 104) 100) 102
    have v1030:= R v365 v555 108
    have v661:= R (R v4 (R (R (R (R v11 (R (R v15 (R (R v1031 (R (R v14 (R (R v1 (R v127 (R (R v656 v1030 116) v154 68) 70) 126) v200 62) 54) v17 184) 176) v186 104) 100) (R (R v11 (R (R v4 (R (R (R (R v0 (R (R (R v80 (R (R (R (R (R v14 (R v34 (R (R (R (R v4 (R (R (R (R (R v80 (R (R v34 (R v14 (R (R (R (R v0 (R (R v11 (R (R (R v1 (R (R (R v146 (R (R (R v363 (R (R (R (R v801 (R v16 (R (R v127 (R (R (R (R v2 (R v554 (R (R (R v214 (R v226 (R v197 (R (R (R v1264 v861 79) v11596 109) (R v654 v145 28) 12) 83) 125) 111) v332 95) v30 123) 91) 20) v210 71) v253 80) v550 84) 70) v186 104) 87) 100) v27 23) v52 119) v362 63) 39) v333 78) v396 109) 110) v53 118) v65 128) 126) v1026 62) v59 96) 102) v46 44) 42) v61 160) v153 148) v72 164) 54) 55) v17 184) 176) v660 46) v803 38) v9 16) v8 40) 48) v199 112) (R (R v1 (R (R (R v363 (R v146 (R (R (R (R v801 (R (R (R (R (R v127 (R v3 (R (R v12 (R (R (R v5 (R (R (R v392 (R v7 (R (R v6 (R v142 (R (R (R (R (R v163 (R v104 (R (R (R v289 v805 59) v1014 58) v655 28) 57) 60) v221 2) v30 123) v1028 50) v364 3) 34) 91) v98 122) 22) 7) v20 35) v395 27) 90) v113 86) v500 6) 43) v183 26) 12) 70) v236 107) v799 116) v198 76) v186 104) 100) v333 78) v396 109) v227 51) 110) 39) v53 118) v65 128) 126) (R v4 (R (R (R v34 (R v14 (R (R (R (R v0 (R (R (R (R v164 (R (R v249 (R v167 (R (R (R v13 (R (R (R (R v12 (R v392 (R (R v649 (R v3 (R (R v6 v49 27) v804 91) 12) 28) v248 76) 6) 107) v496 3) v653 7) v221 2) 39) v93 70) v499 43) 35) 34) v170 103) 104) v200 100) v9 16) v46 44) 42) v61 160) v153 148) v72 164) 54) 55) v17 184) v8 40) 48) 62) 108) v184 53) 55) 54) v17 184) v72 164) v557 188) v22 140) 176) v660 46) v46 44) 42) v59 96) v9 16) v8 40) 48) v199 112) 102) v803 38) 36) 102) v803 38) v9 16) v8 40) 48) v199 112
    have v1032:= R v434 v498 90
    have v1034:= R v7 (R v2 (R (R v105 (R v39 (R v250 (R v444 (R (R (R v16 (R (R (R (R v169 (R (R v554 (R v197 v654 83) 91) v210 71) 70) v1032 82) v331 95) v378 119) 87) v2275 23) v287 94) 18) 19) 30) 31) v436 28) 20) 86
    have v1162:= R (R v1033 v335 90) v131 76
    have v808:= R v661 (R (R v4 (R (R (R (R v0 (R (R v80 (R (R (R (R (R v14 (R v34 (R (R (R (R v1 (R v1034 v1162 84) 126) v33 22) v69 62) v213 118) 55) 54) v17 184) v153 148) v22 140) v61 160) 176) v67 46) 42) v59 96) v9 16) v8 40) 48) v199 112) 92
    have v308:= R (R v4 (R (R (R v661 (R (R v11 (R (R v15 (R v1031 (R (R (R v14 (R (R v1 (R v127 (R (R v656 (R v365 v1217 108) 116) v154 68) 70) 126) v200 62) 54) v17 184) v186 104) 176) 100) (R (R v661 (R (R v4 (R (R (R (R v0 (R (R (R v80 (R (R (R (R (R (R v4 (R (R (R (R (R v80 (R (R v34 (R v14 (R (R (R (R v0 (R (R v11 (R v661 (R (R (R v1 (R v363 (R (R v146 (R (R (R v801 (R (R (R v2 (R v1034 (R (R v288 (R v39 v2306 30) 18) v436 28) 22) 20) v550 84) v186 104) 100) v333 78) v396 109) 110) v53 118) 39) 126) v1026 62) v59 96) 92) 102) v46 44) 42) v61 160) v153 148) v72 164) 54) 55) v17 184) 176) v660 46) v808 38) v9 16) v8 40) 48) v199 112) (R (R v3 (R (R (R v51 (R v5 (R v105 (R (R (R v6 (R v2 (R v250 v2344 19) 20) 27) v335 84) v397 91) 31) 90) 11) v810 28) v183 26) 12) v662 76) 108) v153 148) v22 140) v61 160) 176) v660 46) v46 44) 42) v59 96) v9 16) v8 40) 48) v199 112) 92) v808 38) 36) 102) v808 38) 92) v9 16) v8 40) 48) v199 112
    have v1041:= R (R (R v129 (R v307 v71 106) 122) v811 58) v805 60
    have v1060:= R (R v4 (R (R (R v0 (R (R v80 (R (R v14 (R (R v7 (R (R v1 (R (R (R v34 (R (R (R v308 (R (R (R (R (R (R (R v2 (R v3 (R (R v308 (R (R v2 (R (R (R (R v4 (R v0 (R (R (R (R (R (R v80 (R (R v14 (R (R v1 (R (R (R (R (R (R v7 (R (R (R v34 (R (R (R (R (R v308 (R (R (R (R (R v3 (R (R v4 (R v0 (R (R (R (R (R (R v80 (R (R v14 (R (R v1 (R (R (R (R (R (R v34 (R (R (R (R (R (R (R v254 (R (R v104 (R (R (R v13 (R v1042 (R (R v216 (R (R v303 (R (R (R (R (R v60 (R (R v157 (R v813 (R v1041 v30 123) 59) 91) v156 11) 75) v224 80) v400 79) v442 107) v812 47) 71) v147 41) 111) v196 119) 43) 103) (R v0 (R (R v7 (R (R (R (R v16 (R v1052 (R (R v1051 (R (R v668 (R (R v293 v440 95) v576 94) 93) v333 78) 110) v113 70) 102) 87) v559 37) v20 43) v27 23) 86) v35 34) 42) 39) (R v308 (R (R (R (R v4 (R (R (R v0 (R (R v80 (R (R (R v14 (R (R v34 (R (R (R (R v254 (R (R v104 (R (R (R v3 (R (R v2 (R (R v1 (R (R (R v7 (R (R (R (R (R (R (R (R (R (R (R (R v60 (R v1046 (R (R v1045 (R v1044 (R v1043 (R (R v538 (R v770 v970 444) 280) (R (R v13 (R v1042 (R (R v216 (R (R (R (R v813 (R v1041 v215 123) 59) v812 47) v2426 107) v147 41) 111) v196 119) 43) 103) (R (R (R (R (R (R v1 (R v0 (R v4 (R (R (R (R (R (R (R v2401 (R v6 (R (R (R (R v1017 (R (R v790 v1037 496) v1038 517) 475) (R v12907 (R v642 (R v980 v12865 548) 300) 302) 537) v1039 28) v2399 110) 27) 102) v336 91) v559 37) v2406 103) v9 16) v8 40) v67 46) 48) 42) 126) v1040 559) v793 589) v794 609) v795 629) v99 71) 39) 454) 433) 413) 392) v156 11) 362) 75) v93 70) v99 71) v124 80) v59 96) v234 6) v73 68) v337 7) v61 160) v305 170) v187 171) v213 118) 86) v33 22) v65 128) 126) v69 62) 84) v148 20) 76) v40 12) v1048 163) 57) v548 51) 35) v46 44) v72 164) v35 34) 55) v329 50) 54) v184 53) v17 184) 176) v67 46) 42) v9 16) v8 40) 48) v199 112) v223 2) v222 3) 4) 104) 57) v548 51) 35) v234 6) v73 68) v305 170) v472 166) v72 164) v187 171) 55) v184 53) v213 118) v329 50) v33 22) v65 128) 126) v69 62) 54) v17 184) 176) v67 46) v9 16) v8 40) v35 34) v46 44) 42) 48) v199 112) 76) v40 12) v1048 163) v222 3) v223 2) 4) (R (R (R v550 (R (R v108 (R (R (R (R (R (R (R v1046 (R v13 (R (R v5 (R v1045 (R (R (R (R v1044 (R v104 (R v6 (R (R v1043 (R (R (R (R v774 (R v538 (R v770 v12835 444) 280) 281) v1053 89) (R v12839 v771 465) 455) v401 25) 433) v790 475) 27) 57) 413) (R v644 (R v975 v976 507) 291) 496) v336 91) v227 51) 392) 26) v1038 517) 39) 362) v100 90) (R v642 (R v980 v1430 548) 300) 537) v212 103) v93 70) v99 71) v124 80) 82) (R v1431 (R (R v1421 v1422 568) v12868 578) 308) 558) 104) v134 116) v2592 35) 100) v234 6) v73 68) v337 7) 55) v184 53) v329 50) 86) v33 22) v793 589) v794 609) v795 629) v65 128) 126) v69 62) 54) v17 184) 176) v67 46) v9 16) v8 40) v35 34) v46 44) 42) 48) v199 112) v223 2) v222 3) 84) v148 20) 4) (R (R (R (R v254 (R v12 (R (R v104 (R (R v701 (R v307 (R (R (R v5 (R v608 v1084 74) 90) v6760 26) v349 122) 58) 10) v147 41) 57) v548 51) 43) 35) v96 106) v248 107) v198 100) 108) 76) 84) v222 3) v223 2) v40 12) v148 20) v46 44) v35 34) 4) v305 170) v72 164) 55) v184 53) v329 50) 126) v69 62) 86) v33 22) 54) v17 184) 176) v67 46) 42) v9 16) v8 40) 48) v199 112
    have v666:= R (R (R v2 (R v3 v131 76) 84) v40 12) v148 20
    have v570:= R v308 (R (R (R v4 (R (R (R (R v0 (R (R v80 (R (R (R (R v14 (R v34 (R (R (R (R (R v4 (R (R (R v0 (R (R v80 (R (R v14 (R (R v7 (R (R v1 (R (R (R (R v34 (R (R (R v308 (R (R (R (R v15 (R (R (R (R (R v15 (R (R v4 (R (R (R v0 (R (R v80 (R (R v14 (R (R v1 (R (R v34 (R (R v308 (R (R (R v130 (R v252 (R (R (R (R v2 (R v13 (R (R (R (R (R v3 (R v60 (R v16 (R v554 (R (R (R v264 (R (R (R v214 (R v226 (R (R v2683 v366 109) v70 47) 125) 111) v705 79) v818 107) 43) v30 123) v332 95) 91) 87) 75) 76) v27 23) v52 119) v362 63) v257 12) 39) 20) v212 103) v99 71) v134 84) 104) 116) v59 96) v73 68) 4) v61 160) 55) v65 128) 126) v69 62) 54) v17 184) 176) v67 46) 42) v9 16) v8 40) 48) v199 112) 100) v351 80) v1060 36) (R (R (R (R v3 (R v340 (R v12 (R (R (R (R (R (R v2 (R v77 (R v108 (R v13 (R (R (R (R (R v5 (R v104 (R v6 (R (R (R (R v1061 v367 59) v38 11) v401 25) v141 28) 27) 57) 26) v336 91) v227 51) v100 90) v502 19) 39) 82) 83) 84) v212 103) v99 71) v819 3) v820 2) v257 20) 43) 104) 12) v236 107) v555 116) v198 76) 108) (R v15 (R (R v7 (R (R v0 (R (R (R (R (R v130 (R v12 (R v3 (R (R (R (R v330 (R v2 (R v129 (R v6 (R (R (R (R v5 (R (R v169 v998 94) v434 82) 26) v304 28) v98 90) v93 70) 27) 122) 20) 104) v264 91) v32 123) v134 84) 76) 107) 116) v443 12) v265 43) v168 108) v553 60) 42) v9 16) 86) v65 128) 100) 44) 100) v1060 36) v59 96) v73 68) 4) v61 160) v1173 155) 55) v184 53) v213 118) v329 50) 126) v69 62) 86) v33 22) 54) v17 184) 176) v67 46) 42) v9 16) v8 40) 48) v199 112) (R (R v15 (R (R (R v15 (R (R v130 (R v252 (R (R (R (R v2 (R v13 (R (R (R (R v3 (R v554 v162 91) 76) v27 23) v52 119) v257 12) 39) 20) v212 103) v99 71) v134 84) 104) 116) v73 68) 100) v666 36) (R (R (R (R (R v340 (R v3 (R v12 (R (R (R (R (R (R v13 (R v2 (R (R (R (R v104 (R v6 (R (R (R v813 v367 59) v38 11) v147 41) 27) 57) v70 47) v336 91) v227 51) 84) 39) v819 3) v820 2) v257 20) v212 103) v99 71) 43) 12) 104) v236 107) v662 76) v1217 116) v168 44) 108) 100) v666 36) 92) v329 50) v184 53) 55) 54) v17 184) v187 171) v61 160) 176) v67 46) 42) v59 96) v9 16) v8 40) 48) v199 112) v73 68) 4
    have v566:= R (R (R v12 (R v185 v32 123) 107) v503 111) v70 43
    have v1073:= R v6965 v367 59
    have v1235:= R v12 (R v668 (R (R (R v226 v440 95) v189 125) v32 123) 93) 107
    have v1074:= R v4 (R v0 (R v80 (R v159 (R (R v525 v566 39) v155 110) 47) 46) 42) 48
    have v1092:= R (R v1073 v147 41) v20 35
    have v825:= R v4 (R v0 (R v80 (R v807 v155 110) 46) 42) 48
    have v1177:= R (R v371 v367 59) v147 41
    have v675:= R v15 (R v571 (R v1030 v186 104) 116) 100
    have v242:= R v308 (R (R (R v11 (R v675 (R (R (R v11 (R v308 (R (R (R v4 (R (R (R v0 (R (R (R (R (R (R v2 (R v3 (R (R (R (R v11 (R (R (R v4 (R (R (R (R v0 (R (R v1074 (R (R (R v34 (R v14 (R (R v308 (R (R v3 (R (R v2 (R (R (R v11 (R (R (R v1 (R (R v363 (R (R v127 (R (R (R (R (R (R v146 (R (R (R (R (R v16 (R (R v60 (R v7 (R (R (R (R v6 (R v104 (R v1235 v1092 43) 57) 27) v1028 50) v156 11) v336 91) 22) 75) v674 46) 87) v113 86) v735 78) v210 71) v253 80) 110) v27 23) v52 119) v227 51) v362 63) v566 47) 70) v53 118) 39) v65 128) 126) v164 62) v73 68) 102) v223 2) v222 3) 84) v148 20) 76) v40 12) 4) v187 171) 54) 55) v184 53) v17 184) 176) v46 44) 42) v570 38) v9 16) v8 40) 48) v199 112) (R (R v308 (R (R (R (R (R v3 (R (R v2 (R (R v4 (R v0 (R (R (R v11 (R (R (R (R (R (R (R (R v60 (R v90 (R v13 (R (R (R v159 (R (R (R (R (R v14 (R v34 (R (R (R (R (R (R v16 (R (R v4 (R v13 (R (R (R v0 (R v1 (R (R v109 (R (R (R v823 (R (R (R v668 (R (R v822 v20 35) v667 37) 43) v1065 45) v1066 93) 109) v404 78) v669 106) 110) v68 46) 62) 42) v8 40) v566 47) 39) 48) (R (R (R v146 (R (R (R (R v6 (R v1235 (R v13 (R (R v0 (R (R v254 (R v822 (R (R v667 (R v104 (R v1073 v715 41) 57) 45) v504 50) 37) 34) v20 35) 42) v447 165) 39) 43) 27) v336 91) v333 78) v674 46) 110) v53 118) v65 128) 126) 87) v27 23) v52 119) v227 51) v362 63) v184 53) 55) 54) v17 184) v187 171) v72 164) v372 167) 176) v566 47) v156 11) 39) 74) 75) v266 103) v99 71) v124 80) v9 16) v8 40) v73 68) v337 7) 102) v570 38) v46 44) 42) 48) v199 112) 84) v148 20) 76) v40 12) v447 165) v222 3) v223 2) 4) v186 100) 104) 102) v570 38) (R (R (R v12 (R (R v825 (R (R (R (R v14 (R v34 (R (R (R v1 (R v363 (R (R v127 (R (R (R (R v146 (R (R v254 (R (R (R (R v104 (R v6 v1177 27) 57) v336 91) v504 50) v674 46) 34) v210 71) 110) v227 51) v20 35) v70 47) 70) v53 118) 39) 126) v164 62) v184 53) 55) 54) v17 184) v187 171) v72 164) 176) (R v12 (R v4 (R v0 (R (R v11 (R (R (R (R (R v13 (R (R (R v159 (R (R (R (R v822 (R (R v667 (R (R (R (R v558 (R v371 (R v6 v3036 27) 59) 11) v336 91) v715 41) v1076 46) 45) v184 53) 37) v17 184) v187 171) v372 167) 176) v20 35) v70 47) 39) v266 103) v99 71) v9 16) v8 40) 102) v46 44) 42) 48) 43) 104) 43) v248 107) v198 100) 108) v447 165) 76) 84) v222 3) v223 2) v40 12) v148 20) v46 44) 42) v9 16) v8 40) 48) v199 112) v337 7) 4) 102) v570 38) v666 92) 36) 102) v570 38) v73 68) 4
    have v1384:= R (R v3132 v367 59) v147 41
    have v578:= R v0 v1077 42
    have v678:= R v1078 v361 94
    have v1080:= R (R v129 (R (R v551 v349 58) v71 106) 122) v30 123
    have v677:= R v5 (R v4 (R v0 (R v60 (R v90 (R (R (R (R v144 (R (R (R v157 v1080 91) v128 107) v63 79) 111) (R v0 (R v5 (R (R (R v450 v165 106) v342 78) v343 10) 26) 42) 110) v343 10) v156 11) 74) 75) 42) 112) 26
    have v1081:= R (R v4 (R v24 (R (R v1 (R (R (R v0 (R v5 (R v677 (R (R (R v204 (R (R v6 v1080 91) v38 27) 11) v286 10) v141 28) 12) 26) 42) v218 128) v193 60) 126) v19 62) 43) 112) v23 48
    have v832:= R v6 (R (R v373 (R (R v214 v215 123) v526 95) 59) v437 111) 27
    have v686:= R v4 (R (R (R v144 (R v214 v334 95) 110) v32 123) v128 111) 112
    have v847:= R v60 (R v832 v156 11) 75
    have v452:= R v0 (R v6 (R v847 (R (R (R v204 (R (R v589 v469 74) v832 75) 10) v38 11) v49 28) 12) 27) 42
    have v1246:= R v452 (R v191 (R v258 v408 84) 116) 91
    have v374:= R v574 v141 28
    have v682:= R v0 (R v3 (R (R v5 (R (R v129 (R (R v6 v1234 27) v30 91) 123) v98 122) 90) v374 26) 12) 42
    have v830:= R v0 (R (R v242 (R (R v4 (R (R (R v24 (R (R v1 (R (R (R (R (R (R (R (R (R v291 (R v13 (R (R (R (R (R (R (R v242 (R (R v4 (R v24 (R (R v13 (R (R (R (R v291 (R (R (R (R (R (R (R (R (R (R v1 (R (R (R (R v0 (R v682 (R (R v242 (R (R v4 (R v24 (R (R v13 (R (R (R (R v291 (R (R (R (R (R (R (R (R (R (R (R v0 (R (R (R v1 (R (R (R (R (R v586 (R v737 (R (R (R (R v16 (R v1246 v686 107) 87) v27 23) v52 119) v699 47) 55) 37) (R v242 (R (R v1 (R (R (R (R (R v7 (R v1081 (R (R (R v94 v258 116) v678 84) v98 122) 90) 86) v33 22) v213 118) v218 128) v193 60) 126) v19 62) 64) 54) v218 128) v193 60) v312 63) 126) v19 62) v35 34) 42) v124 80) v99 71) v93 70) v79 68) v83 102) v85 100) v121 140) v451 170) v292 166) v344 171) 164) v25 40) v58 44) v20 35) 39) v106 103) 43) 112) v23 48) 64) (R (R v144 (R (R (R (R v270 (R v680 v681 37) 54) (R (R (R v16 v1246 87) v27 23) v52 119) 55) v201 47) v128 107) 111) v575 110) 46) 76) 42) v218 128) v193 60) v312 63) 126) v19 62) v124 80) v99 71) v79 68) v85 100) v121 140) v406 167) v344 171) v31 184) 164) v25 40) v58 44) v20 35) 39) v106 103) 43) 112) v23 48) 64) (R (R (R (R (R v3 (R (R v3 (R v4 (R v24 (R v13 (R (R v0 (R (R (R (R v270 (R v683 (R (R (R (R v7 (R v677 (R (R (R v169 (R v444 v498 18) 82) v678 84) v361 94) 90) 86) v681 46) v33 22) v213 118) 37) 54) v25 40) v58 44) v35 34) 42) v20 35) 39) 43) 112) 76) (R (R (R (R v241 (R v16 (R (R (R v144 (R (R v16 (R (R (R (R v4 (R v60 (R v1212 (R v1240 v156 11) 84) 75) 112) v124 80) v99 71) v79 68) 87) v63 79) 111) v686 107) v575 110) 87) 46) v27 23) v52 119) v829 54) 55) 76) v26 12) v7890 28) v508 7) v311 6) 16) v31 184) v507 148) v406 167) v292 166) v451 170) 39) 164) v106 103) v83 102) v79 68) v93 70) v124 80) v218 128) v193 60) v312 63) 126) v19 62) 43) v25 40) v58 44) 112) v23 48) 64) v35 34) 42
    have v1086:= R v206 (R v44 v224 80) 71
    have v1087:= R v142 (R (R v13 (R v1086 v66 111) 103) v20 39) 35
    have v919:= R v242 (R (R v4 (R (R v1 (R (R (R (R (R v0 (R (R v242 (R (R v4 (R (R (R v24 (R (R v1 (R (R (R (R (R v3 (R (R v682 (R v1087 v121 164) 140) v26 16) 12) (R (R v0 (R (R v242 (R (R v4 (R (R (R v24 (R (R v1 (R (R (R (R v44 (R v78 (R (R (R (R (R (R (R v229 (R v13 (R (R (R v142 (R (R (R (R (R v0 (R (R (R v242 (R (R v4 (R (R v24 (R (R (R (R v44 (R (R v13 (R (R v142 (R (R (R (R (R (R v1 (R v78 (R (R v229 (R (R (R v270 (R v237 (R (R (R (R (R v7 (R v16 (R v1019 (R (R (R (R v394 (R v1081 v154 68) 70) v98 90) v407 85) v576 94) 122) 87) 86) v294 23) v508 16) v33 22) v213 118) 7) 54) v201 47) v575 46) 93) v63 79) 110) 126) v19 62) v121 140) v451 170) v406 167) v31 184) 164) v20 35) 39) v66 103) 111) v62 80) v830 104) v218 128) 43) v58 44) 112) v23 48) 64) v25 40) v35 34) 42) (R (R (R (R v241 (R v16 (R (R (R (R v7 (R v226 (R v439 (R (R v452 v161 68) v30 91) 71) 123) 86) v334 95) v136 22) v311 16) 87) 6) v27 23) v52 119) v829 54) 55) v344 171) v292 166) v121 140) 164) v20 35) v189 125) 39) 93) v575 46) v219 102) v66 103) v201 47) v128 107) v63 79) 110) 111) v62 80) v218 128) v312 63) 126) v19 62) 43) v25 40) v58 44) 112) v23 48) 64) v35 34) 42) v830 104) 76) v830 104) v218 128) v193 60) 126) v19 62) 43) v25 40) v58 44) 112) v23 48) 64) v35 34) 42) (R (R (R (R (R (R v2 (R v3 (R (R v60 (R v90 (R (R (R v44 (R v78 (R (R (R (R (R v157 (R v578 v1089 90) 91) v114 106) v342 78) v128 107) v63 79) 110) 111) (R v3 (R v4 (R (R v60 (R (R (R v0 (R (R (R (R v24 (R (R (R (R (R v13 (R (R v254 (R (R (R (R v4 (R (R (R v0 (R (R (R v24 (R (R v13 (R (R v254 (R (R (R (R (R v3 (R (R v270 (R v683 (R (R (R (R v7 (R v677 v678 90) 86) v681 46) v33 22) v213 118) 37) 54) v62 80) 76) v93 70) v451 170) v406 167) v31 184) 164) v20 35) 39) v106 103) 43) v58 44) v35 34) 42) v25 40) v103 100) 112) (R (R (R (R v833 (R v16 (R (R (R v832 v686 107) v699 47) v408 91) 87) 37) v27 23) v52 119) v829 54) 55) v344 171) v292 166) 164) v20 35) 39) v106 103) v83 102) v99 71) v218 128) 43) v25 40) v58 44) v35 34) 42) v103 100) v156 11) 75) v62 80) 112) 76) 104) v156 11) 74) 75) v62 80) 76) 84) v40 12) v239 20) v337 7) v73 68) v234 6) 4) v218 128) v193 60) v312 63) 126) v19 62) 112) v23 48) 64
    have v1128:= R v144 v201 111
    have v1215:= R (R v127 (R v78 v253 80) 70) v219 110
    have v1107:= R v242 (R (R v4 (R (R v1 (R (R (R v11 (R v1215 v83 104) 102) (R v242 (R (R v4 (R (R (R v24 (R (R v0 (R (R v919 (R (R (R v3 (R (R (R v435 (R (R v1087 v291 104) v121 164) 140) v810 28) v26 16) 12) (R v242 (R (R v4 (R v919 (R (R v0 (R (R (R (R v24 (R (R v1 (R (R (R (R (R (R (R v2 (R v5 (R v6 (R (R v44 (R v78 (R (R (R v229 (R v13 (R (R (R v142 (R (R (R (R v7 (R v16 (R (R (R (R (R v12895 v285 29) (R v1053 v8551 25) 89) v334 95) v576 94) v407 85) 87) 86) v838 23) v453 22) v507 148) 164) v20 35) v189 125) 39) 93) v66 103) v63 79) 110) 111) (R v919 (R (R (R (R v6 (R (R (R v5 (R v2 (R (R v242 (R (R v4 (R (R (R (R (R v24 (R (R v1 (R (R (R v0 (R (R (R (R (R (R v291 (R v13 (R (R (R (R v250 (R v444 (R (R (R (R (R (R (R v16 (R (R v737 (R (R (R v104 (R (R v197 (R (R (R v371 (R v1128 v334 110) 47) v367 59) v147 41) 95) v686 107) 57) v52 119) v315 53) 55) (R v7 (R (R (R (R (R v6 (R v5 (R v1 (R v0 (R (R (R v169 (R v104 (R (R (R (R (R (R (R v1432 v12963 185) (R v568 (R (R (R (R v834 (R (R v1092 (R v1091 (R (R v3566 v569 29) v1090 45) 31) 47) v156 11) 75) v343 74) v286 12) v3575 125) 10) 61) v401 25) v835 58) v367 59) v147 41) v287 30) 57) 94) v687 53) v213 118) 42) 126) 26) 27) v3593 155) v3595 154) v344 171) (R v117 v12974 129) 189) 86) 54) 87) v1282 50) v1281 51) v917 3) v838 23) v453 22) v1094 2) 18) 19) v20 35) v344 171) v507 148) 39) 164) v85 100) v106 103) v79 68) v93 70) v99 71) 42) v218 128) v312 63) 126) v19 62) 43) v25 40) v58 44) v302 4) v62 80) 112) v23 48) 64) v918 28) 20) 26) v434 82) v493 90) 27) v549 83) v162 91) v131 84) 92) 104) 27) 26) 20) v162 91) v918 28) v493 90) v131 84) v62 80) v218 128) 126) v19 62) 43) v25 40) v58 44) v35 34) 42) v302 4) 92) 112) v23 48) 64) 76) v302 4) 92) v35 34) 42) v218 128) 43) v25 40) v58 44) 112) v23 48) 64) 38) v218 128) 126) v19 62) 112) v23 48) 64
    have v1319:= R v5 (R v3 (R v1 (R v0 (R (R (R v1 (R (R (R v208 (R v7 v361 86) 94) v33 22) v213 118) 126) (R v7 (R (R v608 (R v14856 v469 10) 74) v342 78) 86) 110) v33 22) 42) 126) 12) 90
    have v1211:= R v6 (R (R (R v16 (R v408 (R (R (R (R v719 v782 75) v376 79) v138 83) v332 95) 71) 87) v27 23) v52 119) 91
    have v1143:= R v1005 v1211 39
    have v1126:= R v0 (R v3 (R (R (R v682 v435 92) v26 16) v381 44) 12) 42
    have v815:= R v242 (R (R (R (R (R (R v1 (R v4 (R v24 (R (R v15 (R (R (R (R (R v44 (R v78 (R v784 (R (R v2 (R (R (R (R (R (R (R v3 (R (R v229 (R v13 (R v11 (R (R (R (R v1126 (R (R (R v444 (R v270 (R (R (R v7 (R v1311 v1032 82) 86) v33 22) v213 118) 54) 18) v64 184) v480 148) 140) (R (R (R v16 (R (R v226 v1495 123) v440 95) 87) v27 23) v52 119) 55) v247 40) v189 125) 38) 39) 93) v145 28) 12) v154 70) v161 71) v73 4) v219 102) v66 103) v63 79) 20) v192 76) 68) 110) 111) v103 84) v76 108) v85 104) v351 80) 100) (R v242 (R (R v4 (R v24 (R (R v1 (R (R (R (R (R v1107 (R (R (R v3 (R (R (R v11 (R (R (R (R v127 (R (R (R v318 (R v598 (R (R (R v13 (R (R v749 (R v737 (R (R (R (R (R v16 (R v6 (R (R v226 v30 123) v332 95) 91) 87) v274 27) v27 23) v52 119) v121 140) 55) 164) v20 35) 39) v189 125) v66 103) 93) 111) v735 78) v253 80) 70) v219 110) v83 104) v209 54) 102) (R v242 (R (R v4 (R v1107 (R (R v3 (R (R (R (R (R (R (R (R v24 (R (R v1 (R (R (R v0 (R v245 (R (R (R (R v5 (R (R (R v6 (R (R (R v163 (R v258 (R (R v270 v1143 55) v1319 54) 84) 116) v397 92) v30 123) 91) v274 27) v98 122) 90) v374 26) v31 184) v121 140) 164) 42) v218 128) v193 60) 126) v19 62) 43) v25 40) v58 44) v88 106) v195 107) v76 100) v40 4) v26 16) 12) v55 76) 108) 112) v23 48) 64) 38) v40 4) 12) v76 100) v55 76) 108) v58 44) v25 40) v218 128) v312 63) 126) v19 62) 43) 112) v23 48) 64) 36) 43) 112) 126) v23 48) v19 62) v312 63) v193 60) v218 128) 64
    have v584:= R (R (R v13 (R v323 v66 111) 103) v174 104) v844 71
    have v1113:= R v142 (R v254 (R (R v2 v103 84) v239 20) 100) 4
    have v1116:= R (R v1323 v27 39) v510 119
    have v107:= R v0 (R v815 (R (R (R v377 (R (R (R v4 (R (R (R (R v11 (R (R v181 (R v1 (R (R (R v80 v1118 176) v164 54) v155 46) 62) 110) v127 126) 102) (R v377 (R v0 (R v4 (R (R (R (R (R (R (R v80 (R v7 (R (R (R v34 (R v16 v1116 23) 55) v457 87) v17 184) 86) 176) v1117 22) v67 46) v174 104) v844 71) v25 40) v46 44) 48) 42) 36) 38) v9 16) v23 64) 48) (R v815 (R v377 (R (R (R (R (R v0 (R v24 (R (R v584 (R (R (R v11 (R (R (R v176 (R v181 (R v1 (R v230 (R (R (R (R (R (R (R (R v1008 (R v16 (R (R v2 (R (R (R (R v171 (R v1113 (R (R (R (R (R v6 (R (R (R v3 (R (R v6 (R (R (R (R v834 (R v90 v14917 92) 75) (R v60 (R v578 (R (R v50 (R (R v1002 v545 95) v417 89) 93) v705 79) 90) 75) 74) v591 80) v694 68) 91) v162 92) 76) (R v2 (R (R v1114 v145 28) v26 16) 20) 12) v30 123) 91) v504 50) v221 2) v76 108) v490 27) 34) 100) v239 4) v31 164) v182 148) 20) v650 83) 23) 184) v9586 22) v202 84) v457 87) v19 64) v357 78) v358 109) v110 106) 86) 62) 110) 118) v127 126) v209 54) 102) (R v24 (R v815 (R v377 (R v584 (R (R (R (R (R v0 (R (R (R v1 (R v143 v19 64) 62) (R v1113 (R (R (R (R v584 (R (R (R (R (R (R (R (R v584 (R (R (R v34 (R v270 (R (R (R v44 (R v7 (R (R (R (R v237 (R v16 v294 23) 7) v457 87) v66 103) v201 47) 86) 111) v33 22) v23 48) 54) 64) v591 80) v174 104) 39) v406 167) v31 184) (R (R v16 (R (R v7 (R (R (R v14 (R (R v78 (R (R v241 v306 46) v219 102) 110) v23 48) 64) v136 6) v33 54) 22) v457 86) 87) v27 23) 55) v31 184) v292 166) v591 80) v174 104) 39) (R (R (R (R v3 (R (R (R (R (R v5 (R v6 (R (R (R (R (R v34 (R v270 (R (R (R (R v163 v258 116) v1319 84) v19 62) v193 60) 54) 64) (R (R v16 (R (R (R (R v7 (R v163 (R (R v14 v193 64) v33 54) 60) 22) v258 116) v457 86) v564 84) 87) v27 23) 55) v397 92) v30 123) v98 122) 91) 90) v274 27) v374 26) v26 16) v40 4) 12) v76 100) v55 76) v88 106) 108) v31 184) v121 140) 164) 126) v35 34) 42) v25 40) v18 128) v58 44) v20 35) 39) 36) 88) 43) 38) v20 35) 39) v58 44) 43) 42) v59 96) v174 104) v412 70) v25 40) 36) 88) 112) v25 40) 36) v412 70) v174 104) 88) 42
    have v1204:= R v1 (R v2 (R v0 (R (R (R v94 (R v108 (R (R (R v43 (R v7 (R v606 v37 26) 86) 30) v1336 22) v160 58) 82) 122) v75 68) v131 92) 42) 84) 62
    have v1179:= R v6 v274 27
    have v848:= R v0 (R v107 (R (R v82 (R (R (R v2 (R (R (R (R v24 (R (R (R v1 (R (R (R (R (R (R v139 (R (R v13 (R v301 (R (R (R v206 (R v48 (R (R (R (R (R (R (R v3 (R v1179 v191 91) 12) v325 92) v1204 76) v389 16) v64 140) v84 190) v224 80) 184) 71) v196 55) v66 111) 119) 103) v20 39) 35) (R v2 (R v0 (R v82 (R v24 (R (R (R (R (R (R v3 (R (R (R (R v6 v191 91) v325 92) v274 27) v26 16) 12) v1204 76) v121 140) v713 190) v18 128) v101 44) 43) 36) 42) 84) 164) (R v1 (R v0 (R v82 (R (R v2 (R (R (R (R (R (R v13 (R (R v139 (R (R (R (R v241 (R (R (R (R v7 (R v94 (R v108 (R (R (R v43 (R v5 v37 26) 30) v100 90) v160 58) 82) 122) 86) v325 92) v136 22) v311 16) 6) v292 166) v121 140) v713 190) 164) v20 35) 39) v106 103) v83 102) v79 68) v101 44) v103 100) 84) v35 34) 36) 42) 62) 104) v211 54) v19 64) v390 46) 62) v18 128) v101 44) 43) v57 60) v25 40) v103 100) 84) v36 20) v35 34) 36) v28 116) 52) 42
    have v1363:= R (R v0 (R v82 (R (R v24 (R (R v139 (R (R (R (R (R (R (R v74 (R (R (R v24 (R (R v0 (R (R v452 (R (R (R v346 (R v586 v306 46) 110) v699 37) v201 111) 47) v327 48) 42) v18 128) 43) (R (R (R v833 (R v847 v699 47) 37) v26 12) v311 6) 16) v32 107) 123) v131 92) v18 128) v121 140) v292 166) v72 176) v344 171) 164) v101 44) 43) v35 34) 36) 42) v103 100
    have v587:= R v3 (R v1126 (R (R v682 v461 92) v26 16) 28) 12
    have v1127:= R v13 (R (R (R v206 (R (R v301 (R (R v2 (R (R v77 v243 83) v191 91) 84) v324 87) 119) v161 68) 71) v66 111) v106 104) 103
    have v1130:= R v2 (R v0 (R v82 (R v24 (R (R (R v13 (R v301 (R (R (R (R v206 (R v16 (R (R (R v1127 (R v325 (R (R (R (R v6 v588 27) v178 160) v461 28) v151 91) 140) 92) v389 16) v224 80) 23) 71) v324 87) v106 104) v66 111) 119) 103) v18 128) v101 44) 43) 36) 42) 84
    have v1131:= R v13 (R (R v1086 v106 104) v66 111) 103
    have v1142:= R v107 (R (R v82 (R (R (R (R v0 (R (R v0 (R v107 (R (R v82 (R (R (R v2 (R (R (R (R v24 (R (R (R v848 (R (R v848 (R v0 (R v107 (R (R v82 (R (R (R v2 (R (R (R (R v24 (R (R (R (R (R v848 (R v0 (R v107 (R (R v82 (R (R (R v2 (R (R (R (R v24 (R (R (R (R v139 (R (R (R v48 (R v587 (R (R (R (R v77 (R v243 (R (R v301 (R (R (R (R v2 (R (R (R (R (R v94 (R (R v108 (R (R v1363 (R v122 (R (R (R v1051 v659 118) v113 70) v219 110) 86) 102) v98 90) 82) v191 91) 122) v75 68) v131 92) v62 80) v18 128) 84) (R v16 (R (R v0 (R v82 (R (R v24 (R (R v139 (R (R (R (R (R (R (R v6 (R (R v3 v274 12) v1363 76) 27) v408 91) v83 102) v79 68) v99 71) v124 80) v121 140) 164) v101 44) 43) v35 34) 36) 42) v103 100) 87) 104) v339 63) v27 23) 39) v378 119) 87) 83) v191 91) v75 68) v131 92) 76) 55) v31 184) v121 140) 164) (R v107 (R (R v82 (R (R v0 (R v24 (R (R (R (R (R v13 (R v301 (R (R (R (R v206 (R v48 (R (R (R (R (R v44 (R v317 (R (R v229 (R (R v92 (R v359 v1360 6) 47) v67 46) 93) v389 16) 110) 48) v17 176) v433 79) v263 7) v224 80) 184) 71) v196 55) v106 104) v66 111) 119) 103) v284 3) v20 39) v18 128) v101 44) 43) 42) v25 40) 36) v28 116) 52) 35) v18 128) v101 44) 43) v57 60) v25 40) v103 100) 84) v36 20) v35 34) 36) v28 116) 52) 42) 126) (R (R v1130 (R (R v139 (R (R (R (R (R (R (R v587 (R (R (R (R v94 (R v74 (R (R v77 (R (R (R v6 (R v5 (R (R (R (R v6 (R (R (R v24 (R (R v0 (R (R (R v44 (R (R v452 v1129 119) v201 47) 111) v851 63) v327 48) 42) v18 128) 43) v62 80) v32 107) 27) (R (R v389 (R v60 v437 75) 111) v26 12) 16) (R v5 (R v6 (R (R (R v24 (R v587 (R (R (R (R (R (R (R (R (R v243 (R v6 (R (R v24 (R v587 (R (R (R (R v7 (R v0 (R (R (R v105 (R v39 (R (R (R (R v394 (R (R v452 (R v1128 v849 110) 47) v850 119) 85) v287 94) v331 95) v851 63) 30) 31) v588 23) v327 48) 42) 86) v62 80) v131 92) v75 68) 76) 43) v18 128) 27) 87) v93 70) (R (R (R (R v683 (R v677 v681 46) 37) v26 12) v9 48) v508 7) 16) v106 103) v213 118) v33 22) v62 80) v131 92) v75 68) 76) 43) v18 128) v313 28) 27) 26) 104) v313 28) 26) 27) v32 107) v98 90) 83) v191 91) 123) 122) v75 68) v131 92) v62 80) 76) v344 171) v72 176) v406 167) v451 170) v121 140) v326 160) 164) v20 35) 39) v462 55) 54) v59 96) v18 128) v101 44) 43) v57 60) v25 40) v103 100) 84) v36 20) v35 34) 36) v28 116) 52) 42) 126) (R (R (R (R (R v1131 (R (R v139 (R (R (R (R (R v587 (R (R (R (R v94 (R v74 (R (R v108 (R v77 (R (R (R (R v6 (R v122 (R (R v78 (R v44 (R (R (R v589 v578 74) v437 75) v342 78) 111) 110) (R v243 (R (R (R (R v1131 (R v24 (R (R (R (R v346 (R (R v409 v1367 125) v334 95) 110) (R (R v237 (R v452 v508 16) 7) v201 47) 111) (R (R (R (R (R v346 (R (R (R (R v241 (R v394 v136 22) 6) v700 94) v4510 118) v306 46) 110) v850 85) v1129 111) v93 70) v83 102) 119) v106 103) 43) 39) v18 128) v62 80) v32 107) 87) 104) 86) 27) v32 107) v98 90) v71 106) 83) 82) v191 91) 123) 122) v75 68) v131 92) v62 80) 76) v344 171) v406 167) v292 166) v121 140) 164) v20 35) 39) v23 48) v312 63) v4563 54) v1132 55) 64) 126) v18 128) v101 44) 43) v57 60) v25 40) v103 100) 84) v36 20) v35 34) 36) v28 116) 52) 42) (R (R (R (R v94 (R v74 (R (R v108 (R v3 (R (R (R v90 (R v60 (R (R (R (R v578 (R v157 v590 79) 78) v156 11) v511 90) v853 106) 75) 74) v62 80) v32 107) 76) 82) v191 91) 123) 122) v40 12) v302 92) v73 68) 4) 42) v18 128) v57 60) v36 20) 36) v28 116) 52
    have v297:= R v107 (R (R v82 (R (R v2 (R (R (R (R (R v0 (R (R (R v0 (R v107 (R (R v82 (R (R (R v2 (R (R (R (R v24 (R (R (R v1142 (R (R (R v3 (R (R (R (R v139 (R (R (R (R (R (R v5 (R v6 (R (R (R v1 (R (R (R v48 v1143 55) v211 54) v19 64) 62) v273 126) v30 123) 91) 90) v325 92) v274 27) v374 26) v31 184) v121 140) 164) (R v1142 (R (R v3 (R (R v107 (R (R v82 (R (R (R v0 (R (R (R v2 (R (R (R (R v24 (R (R (R (R (R v13 (R v301 (R (R (R v323 (R (R (R (R (R (R (R (R v16 (R (R (R v48 (R (R (R (R v1 (R v318 (R (R (R v229 (R (R (R (R v6 (R (R v274 (R (R v594 (R (R (R v512 (R v1137 (R (R v586 (R (R (R (R v432 (R (R v4648 v4649 85) v1135 149) 95) v1136 53) v360 2) v136 22) 37) v4657 123) 21) 6) v1138 166) v1139 151) 92) v410 31) 140) v243 83) 27) (R (R v432 v545 95) v30 123) 91) v189 125) v285 29) 93) v306 46) v219 102) 110) 126) v23 48) v19 62) v312 63) 64) (R v3 (R (R v0 (R (R (R (R (R v1 (R v7 (R (R v5 (R v374 (R (R (R v512 (R (R (R v104 (R v701 v147 41) 57) v1134 46) v360 2) 6) v4630 170) v286 10) 140) 26) v678 90) 86) 126) v33 22) v687 53) v213 118) v211 62) 42) v26 16) 12) 54) (R (R (R v3 (R (R v2 (R v0 (R (R v359 (R (R (R (R v5 (R v190 v1370 82) 90) v136 22) v325 92) v374 26) 6) v64 140) 42) 84) v26 16) 12) v161 68) v263 7) 184) 23) v433 79) v210 70) v263 7) v161 68) v224 80) v324 87) v196 55) 71) v106 104) v66 111) 119) 103) v284 3) v20 39) v18 128) v101 44) 43) v25 40) v207 50) v259 51) 84) v36 20) v35 34) 42) v88 106) v40 4) 36) v28 116) 52) v26 16) 12) v55 76) 108) 35) v26 16) v40 4) 12) v195 107) v55 76) 108) v18 128) v101 44) 43) v57 60) v25 40) v103 100) 84) v36 20) v35 34) 36) v28 116) 52) 42) (R (R (R (R v584 (R (R (R v16 (R v7 (R (R (R (R (R v24 (R (R v0 (R (R (R v139 (R (R v702 (R v389 (R (R v237 v66 103) v201 47) 111) 16) v406 167) 164) v18 128) v101 44) 42) v20 35) 43) (R (R (R v3 (R (R v90 (R v60 (R v94 (R (R v6 (R v821 (R v122 v511 90) 82) 27) v191 91) 122) 75) 74) v55 108) 76) v40 12) v302 92) 4) v136 6) v294 7) v27 55) 22) 23) v202 86) v564 87) 39) v694 68) v174 104) v591 80) 88) v35 34) 42) v18 128) v57 60) v25 40) v103 100) 84) v36 20) 36) v28 116) 52
    have v465:= R (R v1145 v173 22) v37 26
    have v261:= R v39 (R v300 v783 31) 28
    have v1159:= R (R v11 (R (R v107 (R (R v82 (R (R v2 (R (R (R (R (R v108 (R v94 (R (R v107 (R (R v82 (R (R (R v2 (R (R (R v6 (R (R v74 (R (R v94 (R (R (R v24 (R (R (R v11 (R (R (R (R v0 (R (R (R v1 (R (R (R (R v43 (R (R (R (R v48 (R (R (R v261 (R (R v389 (R v847 v201 47) 111) v26 12) 16) v339 63) v52 119) 55) v84 184) v10612 171) v531 160) 190) v465 30) v160 58) v390 46) 62) v59 96) v101 44) 42) v25 40) v209 54) v83 104) 102) v297 38) v20 35) 43) v62 80) v75 68) 122) v32 107) 123) v18 128) 27) v191 91) v131 92) 84) v36 20) v57 60) 36) v28 116) 52) (R v127 (R (R v122 v113 86) v98 90) 70) 126) 122) 82) v75 68) v131 92) v18 128) v57 60) 84) v36 20) 36) v28 116) 52) v83 104) 102) v297 38
    have v1200:= R v1 v127 126
    have v1406:= R (R (R (R v325 (R v5 (R v6 (R (R (R v261 (R v7 (R (R v1200 v113 70) v37 62) 86) 30) v786 22) v178 160) 27) 26) 140) v461 28) v151 91) v335 90
    have v597:= R (R v11 (R (R (R (R (R v11 (R (R v107 (R (R v82 (R (R v2 (R (R v0 (R v24 (R (R (R v1130 (R (R v3 (R (R (R v3 (R (R v24 (R v107 (R (R v82 (R (R (R (R (R (R (R (R v0 (R (R (R (R v74 (R (R (R (R v6 (R v274 (R (R (R (R (R (R v105 (R (R v373 (R v261 (R v48 (R (R (R (R (R (R v730 (R v512 v1001 6) 14) v315 53) v1157 7) v1090 45) v369 15) v569 29) 55) 30) 47) v1384 57) 31) v64 184) v466 171) v178 160) v38 11) v49 28) 140) 27) v215 59) v32 107) v191 91) 123) v59 96) v18 128) v101 44) 42) v57 60) v25 40) v207 50) v259 51) v209 54) v297 38) v20 35) 36) v28 116) 52) 43) v26 16) 12) v1406 92) v26 16) 12) v1159 76) 39) v59 96) v101 44) 43) 42) v57 60) 84) v36 20) 36) v28 116) 52) v83 104) 102) v297 38) (R (R (R v1 v1215 126) v23 48) v19 62) 64) v18 128) v83 104) 102) v297 38
    have v276:= R v107 (R (R v82 (R (R v2 (R (R v11 (R (R (R (R (R v11 (R (R v107 (R (R v82 (R (R (R (R (R (R v11 (R (R (R v107 (R (R v82 (R (R (R v0 (R v24 (R (R (R v597 (R (R v3 (R (R (R v597 (R (R v3 (R (R (R v11 (R (R v107 (R (R v82 (R (R v2 (R v0 (R v24 (R (R (R (R v597 (R (R v3 (R (R (R (R v11 (R (R (R v107 (R (R v82 (R (R v2 (R (R (R v0 (R v24 (R (R (R (R v597 (R (R v3 (R (R (R v11 (R (R (R v107 (R (R v82 (R (R v2 (R (R v0 (R v24 (R (R (R v13 (R v301 (R (R (R v206 (R v48 (R (R (R (R v108 (R v176 (R (R v230 v606 86) v374 26) 118) 82) v64 140) v210 70) v161 68) 184) 71) v196 55) v66 111) 119) 103) (R (R v1 (R v597 (R (R v3 (R (R (R (R (R v107 (R (R v82 (R (R v2 (R (R (R (R (R (R v0 (R v24 (R (R (R (R (R (R v6 (R (R v163 (R (R (R v48 (R (R (R (R (R (R v43 (R v139 (R (R (R v108 (R v596 (R (R (R (R v16 (R v726 (R (R (R v359 (R v51 (R v649 v388 3) 11) 6) v12814 28) v294 7) 31) 23) v138 87) v502 19) v154 70) 83) 68) v221 2) v465 82) 34) 30) v31 164) v1410 151) v64 140) v84 190) v120 160) 184) v160 58) v1211 55) 122) v30 123) 91) (R (R v3 (R (R v11 (R (R v0 (R (R v274 (R (R (R (R (R (R (R (R (R v261 (R v139 (R v48 (R v7 (R (R (R (R (R (R v104 (R v512 v364 7) 3) v1146 6) v113 70) v315 53) v221 2) v648 14) 86) 55) 34) 30) v1384 57) v430 22) v64 184) v466 171) v121 164) v178 160) v38 11) v49 28) 140) v101 44) 42) v25 40) 102) v26 16) 12) v20 35) 27) v20 35) v59 96) v18 128) v101 44) 43) 42) v57 60) v25 40) v207 50) v259 51) v103 100) 84) v36 20) 36) v28 116) 52) v209 54) v297 38) v195 107) v26 16) 12) v55 76) 108) 62) v390 46) 39) v101 44) 43) 42) v25 40) 84) v36 20) 36) v28 116) 52) v209 54) v83 104) 102) v297 38) v26 16) 12) v55 76) 108) (R v127 (R (R (R (R v108 (R v122 (R v273 (R (R (R v6 (R v274 (R (R (R (R v512 (R v48 (R v363 (R (R v373 v1157 47) v20 35) 39) 55) 7) v64 184) v466 171) v38 11) 140) 27) v215 59) v30 91) 123) 90) 82) v113 86) v154 68) v500 6) 70) 126) v18 128) v101 44) 43) 42) v57 60) v25 40) 84) v36 20) 36) v28 116) 52) v209 54) v83 104) 102) v297 38) v195 107) v26 16) 12) v55 76) 108) v1406 92) v59 96) v101 44) 43) 42) 84) v36 20) 36) v28 116) 52) v83 104) 102) v297 38) v26 16) 12) v55 76) 108) (R (R (R (R v1 (R v127 (R (R (R (R (R (R (R v318 (R v598 (R v7 (R (R (R (R (R v13 (R (R (R v5 (R (R v374 (R (R v108 (R (R (R v512 (R v953 (R (R v370 (R v680 (R (R (R v515 (R (R (R (R v952 v732 85) v1135 149) v1136 53) v12238 2) 94) v364 3) v294 23) 37) 18) v1286 122) 21) 7) v15259 167) v10503 150) 92) v862 30) 140) v122 82) 26) (R (R v515 v5161 94) v98 122) 90) v20 35) 39) v189 125) v285 29) v66 103) v201 47) 22) 93) 111) v113 86) v735 78) v154 68) v500 6) v253 80) v219 110) 70) 126) v23 48) v19 62) v1132 55) 64) v26 16) 12) v55 76) 108) v18 128) v101 44) 43) 42) v25 40) v36 20) 36) v28 116) 52) v209 54) v83 104) 102) v297 38) (R (R (R (R v3 (R (R (R v1127 (R v74 (R (R v60 (R v1159 (R (R v6 (R (R v44 v23 48) v437 111) 27) v32 107) 64) 75) v191 91) 123) 39) v55 108) v62 80) 76) v40 12) v302 92) v73 68) 4) v18 128) v57 60) v36 20) 36) v28 116) 52) v83 104) 102) v297 38) (R (R (R (R v176 v230 118) v127 126) v202 86) v412 70) 88) v83 104) v209 54) 102) v297 38) 84) v36 20) 36) v28 116) 52
    have v710:= R v0 v1162 42
    have v1163:= R v1 (R v2 (R v0 (R v108 (R v77 (R (R v43 (R v300 (R (R (R v6 (R v5 (R (R (R (R v16 (R v7 (R v12819 v875 21) 22) 23) v601 18) v100 86) v138 87) 90) 91) v319 26) v261 27) 31) 58) v465 30) 83) 82) 42) 84) 62
    have v871:= R v2 (R (R v4 (R (R (R (R v107 (R (R (R v0 (R v1 (R (R v80 (R (R (R (R (R (R (R (R v11 (R (R v4 (R v2 (R (R (R (R v0 (R v1 (R (R v80 (R (R (R (R (R (R (R v107 (R (R (R v48 (R v1163 (R (R (R (R (R (R v176 (R v15 (R v230 (R (R v1427 (R v0 (R v3 (R (R v5 (R (R (R (R (R (R v16 (R (R v6 (R (R v261 (R v119 (R v51 (R (R v14544 (R v105 v8507 64) 30) (R (R (R (R (R v865 (R v864 v439 93) 89) v393 95) v556 25) v469 74) v470 94) 31) 11) 10) 30) v49 28) 27) v408 91) 87) v52 119) v27 23) v23 64) v9 16) v100 82) 90) v183 26) 12) 42) 39) v46 44) 86) 36) 118) v75 76) v235 100) v154 70) v161 71) v79 104) 68) 55) v59 96) v28 116) 52) v61 160) v118 190) v517 150) v17 184) v710 92) v22 140) 176) v68 46) 62) 42) v8 40) v9 16) v23 64) 84) 48) v276 112) 102) (R (R v4 (R v2 (R (R (R (R v0 (R v1 (R (R v80 (R (R (R (R (R (R (R v107 (R (R (R (R v48 (R (R v1 (R v2 (R v0 (R v108 (R (R v43 (R (R (R v6 (R v5 (R (R v7 (R (R v7 (R v2 (R v300 (R v370 (R v953 (R (R (R v455 v1207 83) v875 23) v601 82) 21) 18) 31) 84) 22) v136 6) 22) v100 86) 90) 91) v319 26) v261 27) 58) v465 30) 82) 42) 84) 62) (R (R (R (R v0 (R (R (R (R (R v15 (R (R (R (R v139 (R v1427 (R v0 (R (R (R v3 (R v1 (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R v12 (R v392 (R v16 (R (R (R (R v104 (R v6 (R (R (R v441 (R v2407 (R (R v307 v1036 41) v91 106) 61) 108) v49 28) v12753 58) 27) 57) v408 91) v360 2) v32 123) 87) 6) 107) v496 3) v52 119) v315 53) v27 23) v653 7) v20 43) v23 64) v9 16) v8 40) v68 46) v118 190) v22 140) v305 170) v69 54) 62) 12) v46 44) v35 34) 42) 39) 35) v35 34) v46 44) v207 50) 36) v75 76) v235 100) v161 71) v79 104) 42) v8 40) v72 164) v468 51) 68) 55) v69 54) v59 96) v28 116) 52) v61 160) v118 190) v517 150) v17 184) v710 92) v22 140) 176) v68 46) 62) 42) v8 40) v9 16) v23 64) 84) 48) v276 112) 38) (R (R v164 (R (R (R v109 (R (R (R (R (R v15 (R v13 (R v7 (R v108 (R v77 (R (R (R v39 (R (R v5 (R v6 (R (R (R (R v3 (R v16 (R (R (R v3 (R v0 (R v90 (R v906 (R (R v578 v404 78) v853 106) 122) 74) 42) 76) (R (R v12 (R (R v237 v20 35) v514 47) 43) v248 107) 108) v294 7) 23) 76) v138 87) v30 123) v141 12) 91) 26) v261 27) 28) v100 90) v465 30) 83) 82) 86) 39) 36) v79 68) v124 80) v711 60) v125 22) 110) v170 103) v200 100) 104) v462 55) 54) v710 92) v17 184) v372 167) v22 140) v61 160) 176) v68 46) 62) 42) v59 96) v28 116) 52) v23 64) v9 16) v8 40) 48) v276 112) 84
    have v1167:= R v0 (R (R v74 (R v60 (R (R (R (R v12 v413 43) v156 11) v215 59) v32 107) 75) 123) v46 44) 42
    have v866:= R (R (R v12 (R v139 v20 35) 43) v198 100) v248 107
    have v712:= R v0 (R (R (R (R (R v74 (R v1167 (R (R (R v12 (R v413 v38 11) 43) v215 59) v32 107) 12) 123) v866 108) v72 164) v187 171) v46 44) 42
    have v298:= R v15 (R v130 v198 108) 100
    have v1169:= R (R v104 v284 3) v147 57
    have v1174:= R v6 (R v4 (R v0 (R (R (R v80 (R (R (R (R (R v74 (R v94 (R (R (R (R (R (R (R v139 (R v12 (R v5 (R v831 (R v307 (R (R (R v1061 v5608 11) v1172 25) v313 28) 41) 10) 26) 43) 35) v349 58) v98 90) v71 106) v215 59) v32 107) v550 100) 122) 123) v65 128) v305 170) v1173 155) v72 164) 176) v9 16) v46 44) 42) 48) 27
    have v1178:= R (R (R v1214 v12941 131) v5728 11) v364 7
    have v714:= R (R v127 v124 104) v253 70
    have v1180:= R (R (R v12 v1179 43) v30 91) v32 107
    have v1188:= R (R v4 (R (R (R (R (R v0 (R (R (R (R (R v127 (R v15 (R v3 (R (R (R (R v80 (R (R (R v5 (R v273 v1180 123) 90) v183 26) v22 140) 176) v46 44) v57 60) v67 46) 12) 36) 38) v75 76) v235 100) v154 70) v79 104) 42) v28 116) v23 64) v9 16) v8 40) 48) v65 128
    have v1190:= R v3 v1180 12
    have v1193:= R v2 (R (R v4 (R (R (R (R (R v0 (R v871 (R (R v107 (R (R v2 (R v871 (R (R (R v4 (R (R (R (R (R (R v0 (R v108 (R v77 (R (R v871 (R (R v2 (R (R v4 (R (R (R (R v107 (R (R v0 (R v108 (R v77 (R (R (R v11 (R v675 (R (R (R (R v48 (R v363 (R (R (R (R (R v16 (R (R v6 (R (R (R v3 (R (R (R v12 (R (R (R v883 (R v214 (R v882 v696 79) 95) 75) (R (R (R v5 (R v159 (R v183 v22 140) 176) 26) v602 47) v273 90) 111) v32 123) 107) v387 43) v49 28) 12) (R v4 (R v0 (R v11 (R v675 (R (R (R (R (R (R (R (R (R (R v4 (R (R v1074 (R (R v12 v248 107) v870 43) 108) v8 40) 48) (R (R (R v6 (R v0 (R (R v712 (R (R (R (R (R v74 (R (R (R v12 v452 43) v32 107) v566 47) 123) v9 16) (R (R v12 (R (R (R v104 v1177 57) v1178 3) v70 47) 43) v248 107) 108) v221 2) v5738 35) 34) v46 44) 42) 27) v22 140) v187 171) 176) v28 116) v23 64) v9 16) v8 40) v57 60) v207 50) v259 51) v46 44) 36) 102) 42) 48) 76) v714 80) 27) v138 91) 87) v52 119) v315 53) v339 63) v27 23) 39) 55) (R v4 (R (R v0 (R (R v1176 (R v133 v155 46) 110) v17 176) 42) v9 16) 48) 184) v46 44) v57 60) 36) 102) (R (R (R v4 (R (R (R (R v107 (R (R v0 (R (R v80 (R (R (R (R (R v48 (R (R (R v3 (R (R (R v5 (R (R (R (R v7 (R (R v392 (R v370 (R v1175 (R (R (R (R v348 (R v515 (R (R v14799 v1492 54) v1493 102) 110) 118) (R v16 (R (R (R v6 (R (R v51 (R v105 (R v119 (R (R (R v868 v864 89) v469 74) v556 25) 10) 31) 11) v49 28) 27) v138 91) v189 93) 87) 125) v869 23) v5679 94) 21) 30) 7) v136 6) 22) v601 18) v100 86) v98 122) 90) v443 44) v183 26) 12) (R (R v4 (R (R (R (R v0 (R (R v80 (R (R (R (R (R (R v298 (R (R (R (R (R (R v6 (R v243 (R (R v261 (R (R v1174 (R (R v13 v809 103) v866 39) 108) v378 119) 30) (R (R v298 (R v6 (R v243 (R (R (R (R (R (R v0 (R (R (R (R (R (R (R (R (R v13 (R (R v216 (R (R v139 (R (R v586 (R v241 (R v12 (R (R (R (R (R v7 (R (R v104 (R (R v692 (R (R (R v5 (R (R (R (R v1432 v12961 185) v401 25) v835 58) v567 61) 26) v367 59) v147 41) 45) v100 90) 57) v447 165) 86) v284 3) v360 2) v136 22) v1168 53) 43) 6) 37) v442 107) 35) v266 102) 111) v212 100) 103) v712 39) v35 34) v46 44) v207 50) v57 60) v28 116) v8 40) v67 46) 42) v472 166) v72 164) v468 51) v124 80) v378 119) 87) 27) 36) v28 116) 104) 87) 27) (R v4 (R v0 (R v298 (R (R (R v80 (R (R (R (R (R (R (R v163 (R v74 (R v16 (R v5 (R (R (R (R (R (R v831 (R v307 (R v12 (R v139 (R v1169 v867 2) 35) 43) 41) 10) v5584 53) v198 100) v248 107) v5588 58) v244 106) 26) 23) 108) 122) v273 90) v138 87) v30 123) v65 128) v305 170) v72 164) 176) v8 40) v46 44) 36) 42) 48) 91) v35 34) v46 44) v207 50) v57 60) 36) v28 116) v65 128) v502 19) v61 160) v72 164) 176) v67 46) 42) v8 40) v9 16) v23 64) 48) v468 51) 76) (R (R (R (R v39 (R v300 (R (R (R (R v6 (R (R (R (R v163 (R v16 (R (R v226 v510 119) v5493 125) 23) 122) v471 95) v138 87) v30 123) 91) v1165 63) v1166 60) v261 27) 31) 28) v465 30) v28 116) v65 128) 62) 55) v17 184) v517 150) v22 140) v61 160) 176) v67 46) 42) v59 96) 52) v23 64) v9 16) v8 40) 48) v276 112) v65 128) 38) v502 19) 83) 82) 42) v28 116) 52) v23 64) v9 16) v8 40) 48) v276 112) 84) v65 128) 126) (R (R (R v3 (R (R (R v11 (R v146 (R (R v80 (R (R (R v5 (R (R v675 (R v273 v57 60) 36) v1190 123) 90) v183 26) v22 140) 176) v155 46) 110) 102) (R v3 (R v4 (R (R (R (R v0 (R (R (R v80 (R v7 (R (R (R v5 v183 26) v100 90) v22 140) 86) 176) v33 22) v67 46) 42) v23 64) v9 16) v8 40) 48) 12) 38) v443 44) 12) (R (R (R (R (R (R v4 (R (R (R (R (R v0 (R v298 (R (R (R (R v11 (R v146 (R (R v80 (R (R (R v12 (R (R (R v11 (R (R v146 (R (R (R (R (R (R (R v6 (R v243 (R v261 (R (R (R (R (R v12 (R (R v0 (R v298 (R (R v13 (R v712 (R (R (R v13 (R (R (R (R (R (R v0 (R (R (R v680 (R (R (R (R v667 (R v5937 (R v104 (R (R (R (R v122 (R v371 (R v273 v32 123) 107) 90) v367 59) v5934 86) v715 41) 57) 22) 45) v1184 53) (R v117 v12972 129) 182) v447 165) 37) v1178 3) v70 47) 42) v65 128) v53 118) v372 167) v187 171) v1185 62) 39) v221 2) v20 35) 34) 39) v46 44) 36) 42) v714 80) 43) v603 107) v65 128) (R (R (R (R v1187 (R (R (R v7 (R v122 (R v50 (R (R (R v348 v189 125) v98 122) v5968 94) 93) 90) 22) v400 79) v1186 86) 111) v266 104) v547 71) v324 119) 103) v1185 62) 30) 87) 27) v9 16) v65 128) v502 19) v714 80) v396 109) v333 78) 110) v53 118) 102) v61 160) (R (R (R (R v16 (R v122 (R (R v127 (R (R v13 (R (R (R v237 v294 7) v70 47) v20 35) 39) v266 103) 104) v113 70) 86) 23) v273 90) v138 87) v30 123) 91) 43) v603 107) v372 167) 176) v155 46) 110) 102) (R v4 (R v0 (R v298 (R (R (R (R (R (R (R (R (R (R (R v80 (R (R v7 (R (R (R (R (R (R (R v5 (R (R (R (R (R (R v4 (R (R v80 (R (R (R v0 (R v298 (R (R (R (R v6 (R v243 (R v261 (R (R (R (R v105 (R (R (R v1174 (R (R v13 (R v809 v324 119) 103) v866 39) 108) (R (R v7 (R v0 (R v298 (R (R (R (R (R v394 (R v13 (R (R (R (R v216 (R (R v139 (R (R (R (R v12 (R (R (R (R (R (R (R (R (R v689 v688 258) (R v934 v933 259) 661) (R v932 v931 683) 672) v930 693) v929 704) (R v734 (R v12876 v12877 724) 271) 714) (R v1342 v1341 746) 735) v284 3) (R v1340 v1339 766) 756) 43) v1181 776) v400 79) v442 107) 35) (R v891 (R v1373 v1338 796) 285) 786) 111) v212 100) v850 119) v407 93) 103) 85) v712 39) v93 70) v124 80) v46 44) 36) 42) 86) v72 164) 104) v369 15) 31) v492 94) v1182 29) v313 28) 30) 87) 27) v65 128) v502 19) v46 44) 36) 42) v61 160) v72 164) 176) v9 16) 48) (R (R v163 (R v74 (R (R (R (R (R v307 (R v12 (R v139 v1169 35) 43) 41) v198 100) v248 107) v349 58) v244 106) 108) 122) v30 123) 91) (R v0 (R (R (R v12936 v12937 130) v360 6) v867 10) 42) 2) (R v1350 v1351 817) 807) (R v1352 v1353 837) 827) (R v1354 v1355 857) 847) 26) (R v1356 v1357 877) 867) v709 18) v100 90) v1183 887) v72 164) v305 170) 86) (R v840 (R v839 (R v905 (R (R v1358 v1359 908) v1372 919) 306) 307) 309) 897) 176) v35 34) v33 22) v687 53) v67 46) v23 64) v9 16) v8 40) v65 128) v53 118) v46 44) 36) 42) 48) 38) v259 51) v57 60) 36) 42) v28 116) v23 64) v9 16) v8 40) 48) v65 128) v1188 68) v1189 50) v462 55) v53 118) 76) v53 118) 54) 83) 82) 42) v59 96) v28 116) v23 64) v9 16) v8 40) 48) v65 128) v1188 68) 126) 84) v276 112) 52) (R (R (R (R v710 (R v5 (R v3 (R (R (R (R (R v133 (R v7 (R (R v873 v67 38) v155 110) 86) 46) v786 22) v443 44) v22 176) v178 160) 12) 26) 140) v461 28) v131 76) v335 90) 92) 126) 42) v59 96) v23 64) v9 16) v8 40) 48) v276 112) 84
    have v1195:= R v0 (R (R (R v104 (R v7 (R (R (R v307 (R v5 v835 26) 58) v100 90) v147 41) 86) 57) v33 22) v687 53) 42
    have v1196:= R v13 (R v237 v70 47) 39
    exact finish (R v107 (R (R v4 (R (R (R (R (R (R v4 (R (R (R (R v107 (R (R (R v0 (R (R (R v4 (R (R (R (R v107 (R (R v0 (R v2 (R v1193 (R (R (R v2 (R (R v4 (R (R (R (R (R v0 (R v1 (R (R v80 (R (R (R (R v4 (R (R (R (R v0 (R v1 (R (R v80 (R (R (R (R (R v1193 (R (R v2 (R v107 (R (R (R v108 (R v77 (R (R (R v6 (R (R (R v3 (R (R v15 (R (R v48 v1163 55) v200 54) 100) v40 36) 12) (R (R v4 (R (R (R (R v0 (R v1 (R (R v80 (R (R (R v16 (R (R v300 (R (R v6 (R (R (R v107 (R v39 (R (R (R (R (R (R (R v298 (R (R (R (R (R (R (R (R v6114 (R (R v418 (R v716 (R (R (R (R v13 (R (R v237 (R v104 (R (R v6101 v872 125) v503 111) 57) 47) v6106 119) 39) v1151 53) v170 103) v462 55) 61) 54) v319 58) 26) (R v117 v12966 129) 156) v1191 35) v222 3) v223 2) v259 51) v207 50) v1192 44) 36) v6127 12) v28 116) v337 7) v118 190) v372 167) v1166 60) 28) 52) v30 123) v471 95) 91) v261 27) 31) (R v300 v3119 31) 63) 23) v59 96) v61 160) 176) v68 46) 62) 42) v8 40) v23 64) v9 16) 48) v276 112) 76) v138 87) 91) v261 27) v465 30) 83) 82) v59 96) v28 116) 52) 84) v73 68) 4) v61 160) v118 190) v517 150) v17 184) 176) v68 46) 62) 42) v8 40) v9 16) v23 64) 48) v276 112) (R (R v1194 v461 28) v335 90) 92) v61 160) 176) v68 46) 62) 42) v59 96) v23 64) v9 16) v8 40) 48) v276 112) 84) (R (R (R (R (R v2 (R v4 (R (R (R v0 (R v108 (R v77 (R (R v3 (R (R (R (R (R v15 (R (R v130 (R v340 (R (R v11 (R (R (R (R v12 (R v13 (R v80 (R (R (R (R (R (R (R (R v12 (R v11 (R (R (R v0 (R v48 (R v241 (R v368 (R (R (R (R (R v104 (R v6318 (R (R v371 v805 59) v147 41) 60) 57) v559 35) v6323 50) v315 53) v468 51) 37) 34) 55) 42) v28 116) (R v117 v12971 129) 180) 38) 43) (R (R (R v1196 (R v6338 (R (R v1195 v6335 34) v6337 51) 37) 35) v462 55) v1189 50) 54) v17 184) v187 171) v372 167) v472 166) v305 170) v70 47) 176) 39) 43) v67 46) v212 103) v236 107) 38) v194 106) 104) 108) v571 102) 100) v443 44) v819 3) v820 2) v40 36) 12) (R (R (R (R (R v4 (R (R (R v0 (R v298 (R (R (R (R (R (R (R (R (R (R (R v12 (R v825 (R (R (R (R (R (R (R (R (R v12 (R (R v0 (R v48 (R (R (R (R v12 (R v298 (R (R v0 (R (R (R (R v363 (R (R v1167 (R (R v104 (R (R (R v307 (R v371 v811 59) 58) v147 41) v96 106) 57) v70 47) 108) v315 53) 39) v714 80) v6228 38) (R v12 (R (R v0 (R (R v104 (R (R (R v371 (R (R (R v163 (R v74 (R v307 v244 106) 108) 122) v811 58) v215 123) 59) (R (R v692 v70 39) v491 45) 47) v147 41) 57) v1168 53) 42) v447 165) 43) 37) 42) v8 40) 36) 43) v603 107) v65 128) (R (R (R (R v363 (R v122 (R (R (R v273 (R v104 (R (R v371 v147 41) v215 59) 57) 123) v70 47) v315 53) 90) 39) v873 86) v67 38) v155 110) 46) 55) 42) v8 40) 43) v603 107) v65 128) (R (R (R v1196 (R (R v12 (R (R v0 (R v11 (R (R v127 (R (R (R v7 (R v122 (R (R v273 (R v104 (R (R (R (R v243 (R v371 (R (R v1187 v604 111) v324 119) 47) 87) v147 41) v215 59) v30 91) 57) 123) v6272 53) 90) 22) v113 86) v210 71) 70) v266 104) 102) 42) v65 128) 43) (R v1195 v67 46) 38) 103) (R (R v94 v71 122) v96 108) 106) v462 55) 54) v17 184) v187 171) v372 167) v472 166) v305 170) 176) 43) v603 107) v1191 35) v1197 34) v222 3) v223 2) v40 12) v259 51) v207 50) v1192 44) v57 60) 36) 42) v28 116) v8 40) 48) v234 6) v73 68) v337 7) v65 128) 76) 83) 82) 42) v28 116) v8 40) 48) 84) v234 6) v73 68) v337 7) (R (R (R (R (R (R v15 (R (R v130 (R v5 (R v6 (R v3 (R v11 (R (R (R (R (R v12 (R v80 (R (R v6380 v22 140) v38 11) 176) 43) v67 46) v286 10) v236 107) v168 44) 38) 12) 27) 26) 108) v571 102) 100) v461 28) v131 76) v151 91) v335 90) v666 36) 92) 126) v73 68) 4) 84) 42) v28 116) 52) v23 64) v9 16) v8 40) 48) v276 112) (R (R (R v116 (R v15 (R (R (R (R (R v3 (R v12 (R (R (R v825 (R (R (R (R v105 (R (R (R (R (R v119 (R v51 (R (R v5 (R v6 (R (R (R (R (R (R v719 (R v718 (R (R (R v1 (R v1199 v65 128) 126) (R (R (R (R v105 (R v6 (R (R v39 (R (R (R (R (R (R v48 (R v7 (R (R v717 (R (R (R v650 (R (R v874 v6416 82) v797 85) 84) v875 21) v6421 87) 23) v1165 63) 86) 55) v470 94) v430 22) v200 54) v8 40) v497 29) 30) v471 95) 91) 31) v9 16) v23 64) v59 96) 62) v417 93) 89) 83) v876 159) v471 95) v388 3) v473 75) v800 2) 91) 90) v6453 15) 11) 10) v435 92) v274 27) v374 26) v1190 123) 31) v17 184) v22 140) v61 160) 176) v145 28) v257 4) 43) 12) v236 107) v168 44) v298 76) v656 70) 100) 108) v36 36) v720 60) 20) 42) v59 96) v28 116) 52) v23 64) v9 16) v8 40) 48) v276 112) (R (R (R (R v377 (R (R v2 (R (R (R v16 (R v7 (R (R v80 (R (R (R v48 (R (R v1201 v1202 118) v33 38) 54) v1116 55) v17 184) 176) (R v0 (R (R v1200 v67 38) v68 62) 42) 46) 22) 23) v202 86) v564 87) 84) v36 20) 36) v412 70) v844 71) v174 104) 88) v8 40) v9 16) v23 64) 48) v276 112) 52)
  dsimp only
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact p202073
