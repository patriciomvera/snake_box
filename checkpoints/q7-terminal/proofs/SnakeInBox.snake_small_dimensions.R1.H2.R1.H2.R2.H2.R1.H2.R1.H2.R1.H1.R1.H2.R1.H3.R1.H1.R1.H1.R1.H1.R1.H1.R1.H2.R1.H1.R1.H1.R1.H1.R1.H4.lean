import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4:= by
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
  have p13 : (f 2 → f 3 → False):= fun t2 t3 => upper 1 2 3 65 (by decide) (basePin 0 (by simp) (by decide)) t2 t3 (alt 0 (by simp) (by decide))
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
  have p165 : (f 3 → ¬f 4 → ¬f 7 → ¬f 11 → ¬f 19 → ¬f 35 → ¬f 67 → ¬f 131 → False):= fun n3 n4 n7 n11 n19 n35 n67 n131 => lowFive 2 3 6 10 18 34 0 (by decide +kernel) n3 n67 n131 n4 n7 n11 n19 n35
  have p193 : (f 3 → f 4 → f 20 → False):= fun t3 t4 t20 => upper 4 3 8 20 (by decide) t4 t3 (basePin 7 (by simp) (by decide)) t20
  have p194 : (f 3 → f 4 → f 36 → False):= fun t3 t4 t36 => upper 4 3 8 36 (by decide) t4 t3 (basePin 7 (by simp) (by decide)) t36
  have p203 : (f 2 → f 4 → f 20 → False):= fun t2 t4 t20 => upper 4 2 8 20 (by decide) t4 t2 (basePin 7 (by simp) (by decide)) t20
  have p212 : (f 4 → f 12 → f 20 → False):= fun t4 t12 t20 => upper 4 8 12 20 (by decide) t4 (basePin 7 (by simp) (by decide)) t12 t20
  have p213 : (f 4 → f 12 → f 36 → False):= fun t4 t12 t36 => upper 4 8 12 36 (by decide) t4 (basePin 7 (by simp) (by decide)) t12 t36
  have p215 : (f 4 → f 20 → f 36 → False):= fun t4 t20 t36 => upper 4 8 20 36 (by decide) t4 (basePin 7 (by simp) (by decide)) t20 t36
  have p232 : (f 4 → f 68 → False):= fun n4 n68 => square 4 8 68 72 (by unfold near; decide) n4 (basePin 7 (by simp) (by decide)) n68 (alt 7 (by simp) (by decide))
  have p316 : (f 2 → f 6 → f 38 → False):= fun t2 t6 t38 => upper 6 2 8 38 (by decide) t6 t2 (basePin 7 (by simp) (by decide)) t38
  have p319 : (f 6 → f 14 → f 38 → False):= fun t6 t14 t38 => upper 6 8 14 38 (by decide) t6 (basePin 7 (by simp) (by decide)) t14 t38
  have p321 : (f 6 → f 22 → f 38 → False):= fun t6 t22 t38 => upper 6 8 22 38 (by decide) t6 (basePin 7 (by simp) (by decide)) t22 t38
  have p344 : (f 6 → f 70 → False):= fun n6 n70 => square 6 8 70 72 (by unfold near; decide) n6 (basePin 7 (by simp) (by decide)) n70 (alt 7 (by simp) (by decide))
  have p359 : (f 3 → f 7 → f 23 → False):= fun t3 t7 t23 => upper 7 3 8 23 (by decide) t7 t3 (basePin 7 (by simp) (by decide)) t23
  have p360 : (f 3 → f 7 → f 39 → False):= fun t3 t7 t39 => upper 7 3 8 39 (by decide) t7 t3 (basePin 7 (by simp) (by decide)) t39
  have p362 : (f 7 → f 15 → f 23 → False):= fun t7 t15 t23 => upper 7 8 15 23 (by decide) t7 (basePin 7 (by simp) (by decide)) t15 t23
  have p363 : (f 7 → f 15 → f 39 → False):= fun t7 t15 t39 => upper 7 8 15 39 (by decide) t7 (basePin 7 (by simp) (by decide)) t15 t39
  have p365 : (f 7 → f 23 → f 39 → False):= fun t7 t23 t39 => upper 7 8 23 39 (by decide) t7 (basePin 7 (by simp) (by decide)) t23 t39
  have p398 : (f 7 → f 71 → False):= fun n7 n71 => square 7 8 71 72 (by unfold near; decide) n7 (basePin 7 (by simp) (by decide)) n71 (alt 7 (by simp) (by decide))
  have p412 : (f 6 → f 7 → False):= fun t6 t7 => upper 8 6 7 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t7 (alt 7 (by simp) (by decide))
  have p419 : (f 7 → f 16 → False):= fun t7 t16 => upper 8 7 16 72 (by decide) (basePin 7 (by simp) (by decide)) t7 t16 (alt 7 (by simp) (by decide))
  have p421 : (f 7 → f 24 → False):= fun t7 t24 => upper 8 7 24 72 (by decide) (basePin 7 (by simp) (by decide)) t7 t24 (alt 7 (by simp) (by decide))
  have p429 : (f 6 → f 16 → False):= fun t6 t16 => upper 8 6 16 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t16 (alt 7 (by simp) (by decide))
  have p431 : (f 6 → f 24 → False):= fun t6 t24 => upper 8 6 24 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t24 (alt 7 (by simp) (by decide))
  have p435 : (f 4 → f 16 → False):= fun t4 t16 => upper 8 4 16 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t16 (alt 7 (by simp) (by decide))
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
  have p452 : (f 16 → f 80 → False):= fun n16 n80 => square 8 16 72 80 (by unfold near; decide) (basePin 7 (by simp) (by decide)) n16 (alt 7 (by simp) (by decide)) n80
  have p454 : (f 24 → f 88 → False):= fun n24 n88 => square 8 24 72 88 (by unfold near; decide) (basePin 7 (by simp) (by decide)) n24 (alt 7 (by simp) (by decide)) n88
  have p455 : (f 40 → f 104 → False):= fun n40 n104 => square 8 40 72 104 (by unfold near; decide) (basePin 7 (by simp) (by decide)) n40 (alt 7 (by simp) (by decide)) n104
  have p536 : (f 10 → f 12 → f 14 → f 26 → False):= fun t10 t12 t14 t26 => upper 10 12 14 26 (by decide) t10 t12 t14 t26
  have p542 : (f 10 → f 12 → f 26 → f 42 → False):= fun t10 t12 t26 t42 => upper 10 12 26 42 (by decide) t10 t12 t26 t42
  have p543 : (f 10 → f 12 → f 26 → f 74 → False):= fun t10 t12 t26 t74 => upper 10 12 26 74 (by decide) t10 t12 t26 t74
  have p554 : (f 10 → f 26 → f 42 → f 74 → False):= fun t10 t26 t42 t74 => upper 10 26 42 74 (by decide) t10 t26 t42 t74
  have p588 : (f 11 → f 12 → f 27 → f 43 → False):= fun t11 t12 t27 t43 => upper 11 12 27 43 (by decide) t11 t12 t27 t43
  have p589 : (f 11 → f 12 → f 27 → f 75 → False):= fun t11 t12 t27 t75 => upper 11 12 27 75 (by decide) t11 t12 t27 t75
  have p607 : (f 3 → f 11 → f 27 → f 43 → False):= fun t3 t11 t27 t43 => upper 11 3 27 43 (by decide) t11 t3 t27 t43
  have p610 : (f 11 → f 27 → f 43 → f 75 → False):= fun t11 t27 t43 t75 => upper 11 27 43 75 (by decide) t11 t27 t43 t75
  have p616 : (¬f 3 → ¬f 9 → f 11 → ¬f 12 → ¬f 15 → ¬f 27 → ¬f 75 → ¬f 139 → False):= fun n3 n9 n11 n12 n15 n27 n75 n139 => lowFive 10 2 8 11 14 26 42 (by decide +kernel) n11 n75 n139 n3 n9 n12 n15 n27
  have p621 : (f 11 → f 12 → f 75 → f 76 → False):= square 11 12 75 76 (by unfold near; decide)
  have p673 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 76 → ¬f 140 → False):= fun n4 n10 n11 n12 n16 n28 n76 n140 => lowFive 11 3 9 10 15 27 43 (by decide +kernel) n12 n76 n140 n4 n10 n11 n16 n28
  have p680 : (f 12 → f 44 → f 76 → f 108 → False):= square 12 44 76 108 (by unfold near; decide)
  have p690 : (f 14 → f 15 → False):= fun t14 t15 => upper 13 14 15 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t15 (alt 12 (by simp) (by decide))
  have p709 : (f 15 → f 29 → False):= fun t15 t29 => upper 13 15 29 77 (by decide) (basePin 12 (by simp) (by decide)) t15 t29 (alt 12 (by simp) (by decide))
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
  have p743 : (f 139 → f 141 → False):= exclude 10 12 (by decide +kernel)
  have p779 : (¬f 6 → ¬f 10 → f 14 → ¬f 16 → ¬f 30 → ¬f 46 → ¬f 78 → ¬f 142 → False):= fun n6 n10 n14 n16 n30 n46 n78 n142 => lowFive 13 5 9 15 29 45 12 (by decide +kernel) n14 n78 n142 n6 n10 n16 n30 n46
  have p834 : (¬f 7 → ¬f 11 → f 15 → ¬f 16 → ¬f 31 → ¬f 47 → ¬f 79 → ¬f 143 → False):= fun n7 n11 n15 n16 n31 n47 n79 n143 => lowFive 14 6 10 15 30 46 12 (by decide +kernel) n15 n79 n143 n7 n11 n16 n31 n47
  have p862 : (f 15 → f 16 → f 32 → False):= fun t15 t16 t32 => upper 16 8 15 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t15 t32
  have p863 : (f 15 → f 16 → f 48 → False):= fun t15 t16 t48 => upper 16 8 15 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t15 t48
  have p872 : (f 14 → f 16 → f 32 → False):= fun t14 t16 t32 => upper 16 8 14 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t14 t32
  have p873 : (f 14 → f 16 → f 48 → False):= fun t14 t16 t48 => upper 16 8 14 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t14 t48
  have p878 : (f 12 → f 16 → f 32 → False):= fun t12 t16 t32 => upper 16 8 12 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t32
  have p879 : (f 12 → f 16 → f 48 → False):= fun t12 t16 t48 => upper 16 8 12 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t48
  have p884 : (f 16 → f 32 → f 48 → False):= fun t16 t32 t48 => upper 16 8 32 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t32 t48
  have p985 : (f 18 → f 20 → f 22 → f 26 → False):= fun t18 t20 t22 t26 => upper 18 20 22 26 (by decide) t18 t20 t22 t26
  have p986 : (f 2 → f 18 → f 20 → f 22 → False):= fun t2 t18 t20 t22 => upper 18 2 20 22 (by decide) t18 t2 t20 t22
  have p987 : (f 18 → f 20 → f 22 → f 50 → False):= fun t18 t20 t22 t50 => upper 18 20 22 50 (by decide) t18 t20 t22 t50
  have p988 : (f 18 → f 20 → f 22 → f 82 → False):= fun t18 t20 t22 t82 => upper 18 20 22 82 (by decide) t18 t20 t22 t82
  have p989 : (f 2 → f 18 → f 20 → f 26 → False):= fun t2 t18 t20 t26 => upper 18 2 20 26 (by decide) t18 t2 t20 t26
  have p990 : (f 18 → f 20 → f 26 → f 50 → False):= fun t18 t20 t26 t50 => upper 18 20 26 50 (by decide) t18 t20 t26 t50
  have p991 : (f 18 → f 20 → f 26 → f 82 → False):= fun t18 t20 t26 t82 => upper 18 20 26 82 (by decide) t18 t20 t26 t82
  have p996 : (f 18 → f 22 → f 26 → f 50 → False):= fun t18 t22 t26 t50 => upper 18 22 26 50 (by decide) t18 t22 t26 t50
  have p997 : (f 18 → f 22 → f 26 → f 82 → False):= fun t18 t22 t26 t82 => upper 18 22 26 82 (by decide) t18 t22 t26 t82
  have p1035 : (f 19 → f 20 → f 23 → f 27 → False):= fun t19 t20 t23 t27 => upper 19 20 23 27 (by decide) t19 t20 t23 t27
  have p1036 : (f 3 → f 19 → f 20 → f 23 → False):= fun t3 t19 t20 t23 => upper 19 3 20 23 (by decide) t19 t3 t20 t23
  have p1038 : (f 19 → f 20 → f 23 → f 83 → False):= fun t19 t20 t23 t83 => upper 19 20 23 83 (by decide) t19 t20 t23 t83
  have p1039 : (f 3 → f 19 → f 20 → f 27 → False):= fun t3 t19 t20 t27 => upper 19 3 20 27 (by decide) t19 t3 t20 t27
  have p1040 : (f 19 → f 20 → f 27 → f 51 → False):= fun t19 t20 t27 t51 => upper 19 20 27 51 (by decide) t19 t20 t27 t51
  have p1041 : (f 19 → f 20 → f 27 → f 83 → False):= fun t19 t20 t27 t83 => upper 19 20 27 83 (by decide) t19 t20 t27 t83
  have p1042 : (f 3 → f 19 → f 20 → f 51 → False):= fun t3 t19 t20 t51 => upper 19 3 20 51 (by decide) t19 t3 t20 t51
  have p1044 : (f 19 → f 20 → f 51 → f 83 → False):= fun t19 t20 t51 t83 => upper 19 20 51 83 (by decide) t19 t20 t51 t83
  have p1057 : (f 19 → f 23 → f 27 → f 83 → False):= fun t19 t23 t27 t83 => upper 19 23 27 83 (by decide) t19 t23 t27 t83
  have p1061 : (f 3 → f 19 → f 27 → f 51 → False):= fun t3 t19 t27 t51 => upper 19 3 27 51 (by decide) t19 t3 t27 t51
  have p1091 : (f 18 → f 19 → f 20 → f 24 → False):= fun t18 t19 t20 t24 => upper 20 18 19 24 (by decide) t20 t18 t19 t24
  have p1126 : (¬f 4 → ¬f 18 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False):= fun n4 n18 n20 n24 n28 n52 n84 n148 => lowFive 19 3 17 23 27 51 18 (by decide +kernel) n20 n84 n148 n4 n18 n24 n28 n52
  have p1127 : (¬f 4 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False):= fun n4 n19 n20 n24 n28 n52 n84 n148 => lowFive 19 3 18 23 27 51 17 (by decide +kernel) n20 n84 n148 n4 n19 n24 n28 n52
  have p1131 : (¬f 4 → ¬f 18 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 84 → ¬f 148 → False):= fun n4 n18 n19 n20 n24 n28 n84 n148 => lowFive 19 3 17 18 23 27 51 (by decide +kernel) n20 n84 n148 n4 n18 n19 n24 n28
  have p1140 : (f 131 → f 148 → False):= exclude 2 19 (by decide +kernel)
  have p1142 : (f 136 → f 148 → False):= exclude 7 19 (by decide +kernel)
  have p1184 : (¬f 5 → ¬f 17 → f 21 → ¬f 22 → ¬f 29 → ¬f 53 → ¬f 85 → ¬f 149 → False):= fun n5 n17 n21 n22 n29 n53 n85 n149 => lowFive 20 4 16 21 28 52 22 (by decide +kernel) n21 n85 n149 n5 n17 n22 n29 n53
  have p1206 : (f 141 → f 149 → False):= exclude 12 20 (by decide +kernel)
  have p1215 : (f 18 → f 21 → f 22 → f 30 → False):= fun t18 t21 t22 t30 => upper 22 18 21 30 (by decide) t22 t18 t21 t30
  have p1236 : (f 18 → f 22 → f 30 → f 54 → False):= fun t18 t22 t30 t54 => upper 22 18 30 54 (by decide) t22 t18 t30 t54
  have p1245 : (¬f 6 → ¬f 18 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False):= fun n6 n18 n22 n24 n30 n54 n86 n150 => lowFive 21 5 17 23 29 53 20 (by decide +kernel) n22 n86 n150 n6 n18 n24 n30 n54
  have p1247 : (¬f 6 → ¬f 21 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False):= fun n6 n21 n22 n24 n30 n54 n86 n150 => lowFive 21 5 20 23 29 53 17 (by decide +kernel) n22 n86 n150 n6 n21 n24 n30 n54
  have p1250 : (¬f 6 → ¬f 18 → ¬f 21 → f 22 → ¬f 24 → ¬f 30 → ¬f 86 → ¬f 150 → False):= fun n6 n18 n21 n22 n24 n30 n86 n150 => lowFive 21 5 17 20 23 29 53 (by decide +kernel) n22 n86 n150 n6 n18 n21 n24 n30
  have p1267 : (f 148 → f 150 → False):= exclude 19 21 (by decide +kernel)
  have p1283 : (f 19 → f 21 → f 23 → f 31 → False):= fun t19 t21 t23 t31 => upper 23 19 21 31 (by decide) t23 t19 t21 t31
  have p1294 : (f 19 → f 23 → f 31 → f 55 → False):= fun t19 t23 t31 t55 => upper 23 19 31 55 (by decide) t23 t19 t31 t55
  have p1304 : (¬f 7 → ¬f 19 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → ¬f 151 → False):= fun n7 n19 n23 n24 n31 n55 n87 n151 => lowFive 22 6 18 23 30 54 20 (by decide +kernel) n23 n87 n151 n7 n19 n24 n31 n55
  have p1308 : (¬f 7 → ¬f 19 → ¬f 21 → f 23 → ¬f 24 → ¬f 31 → ¬f 87 → ¬f 151 → False):= fun n7 n19 n21 n23 n24 n31 n87 n151 => lowFive 22 6 18 20 23 30 54 (by decide +kernel) n23 n87 n151 n7 n19 n21 n24 n31
  have p1313 : (f 23 → f 31 → f 55 → f 63 → False):= square 23 31 55 63 (by unfold near; decide)
  have p1325 : (f 148 → f 151 → False):= exclude 19 22 (by decide +kernel)
  have p1333 : (f 20 → f 23 → f 24 → False):= fun t20 t23 t24 => upper 24 8 20 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t23
  have p1336 : (f 23 → f 24 → f 32 → False):= fun t23 t24 t32 => upper 24 8 23 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t32
  have p1339 : (f 23 → f 24 → f 56 → False):= fun t23 t24 t56 => upper 24 8 23 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t56
  have p1343 : (f 20 → f 22 → f 24 → False):= fun t20 t22 t24 => upper 24 8 20 22 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t22
  have p1346 : (f 22 → f 24 → f 32 → False):= fun t22 t24 t32 => upper 24 8 22 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t32
  have p1352 : (f 20 → f 24 → f 32 → False):= fun t20 t24 t32 => upper 24 8 20 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t32
  have p1355 : (f 20 → f 24 → f 56 → False):= fun t20 t24 t56 => upper 24 8 20 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t56
  have p1358 : (f 24 → f 32 → f 56 → False):= fun t24 t32 t56 => upper 24 8 32 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t32 t56
  have p1383 : (f 25 → f 26 → f 27 → f 29 → False):= fun t25 t26 t27 t29 => upper 25 26 27 29 (by decide) t25 t26 t27 t29
  have p1386 : (f 25 → f 26 → f 27 → f 57 → False):= fun t25 t26 t27 t57 => upper 25 26 27 57 (by decide) t25 t26 t27 t57
  have p1401 : (f 25 → f 27 → f 29 → f 89 → False):= fun t25 t27 t29 t89 => upper 25 27 29 89 (by decide) t25 t27 t29 t89
  have p1425 : (f 25 → f 26 → f 27 → f 28 → False):= square 25 26 27 28 (by unfold near; decide)
  have p1457 : (f 18 → f 25 → f 26 → f 58 → False):= fun t18 t25 t26 t58 => upper 26 18 25 58 (by decide) t26 t18 t25 t58
  have p1458 : (f 18 → f 25 → f 26 → f 90 → False):= fun t18 t25 t26 t90 => upper 26 18 25 90 (by decide) t26 t18 t25 t90
  have p1474 : (f 18 → f 26 → f 30 → f 90 → False):= fun t18 t26 t30 t90 => upper 26 18 30 90 (by decide) t26 t18 t30 t90
  have p1482 : (¬f 10 → ¬f 18 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False):= fun n10 n18 n26 n28 n30 n58 n90 n154 => lowFive 25 9 17 27 29 57 24 (by decide +kernel) n26 n90 n154 n10 n18 n28 n30 n58
  have p1483 : (¬f 10 → ¬f 18 → ¬f 25 → f 26 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False):= fun n10 n18 n25 n26 n30 n58 n90 n154 => lowFive 25 9 17 24 29 57 27 (by decide +kernel) n26 n90 n154 n10 n18 n25 n30 n58
  have p1485 : (¬f 10 → ¬f 25 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False):= fun n10 n25 n26 n28 n30 n58 n90 n154 => lowFive 25 9 24 27 29 57 17 (by decide +kernel) n26 n90 n154 n10 n25 n28 n30 n58
  have p1504 : (f 148 → f 154 → False):= exclude 19 25 (by decide +kernel)
  have p1505 : (f 150 → f 154 → False):= exclude 21 25 (by decide +kernel)
  have p1527 : (f 19 → f 25 → f 27 → f 59 → False):= fun t19 t25 t27 t59 => upper 27 19 25 59 (by decide) t27 t19 t25 t59
  have p1538 : (f 11 → f 19 → f 27 → f 59 → False):= fun t11 t19 t27 t59 => upper 27 11 19 59 (by decide) t27 t11 t19 t59
  have p1540 : (f 19 → f 27 → f 59 → f 91 → False):= fun t19 t27 t59 t91 => upper 27 19 59 91 (by decide) t27 t19 t59 t91
  have p1543 : (¬f 11 → ¬f 19 → f 27 → ¬f 28 → ¬f 31 → ¬f 59 → ¬f 91 → ¬f 155 → False):= fun n11 n19 n27 n28 n31 n59 n91 n155 => lowFive 26 10 18 27 30 58 24 (by decide +kernel) n27 n91 n155 n11 n19 n28 n31 n59
  have p1545 : (¬f 11 → ¬f 25 → f 27 → ¬f 28 → ¬f 31 → ¬f 59 → ¬f 91 → ¬f 155 → False):= fun n11 n25 n27 n28 n31 n59 n91 n155 => lowFive 26 10 24 27 30 58 18 (by decide +kernel) n27 n91 n155 n11 n25 n28 n31 n59
  have p1552 : (f 27 → f 31 → f 59 → f 63 → False):= square 27 31 59 63 (by unfold near; decide)
  have p1564 : (f 148 → f 155 → False):= exclude 19 26 (by decide +kernel)
  have p1568 : (f 26 → f 27 → f 28 → f 32 → False):= fun t26 t27 t28 t32 => upper 28 26 27 32 (by decide) t28 t26 t27 t32
  have p1569 : (f 20 → f 26 → f 27 → f 28 → False):= fun t20 t26 t27 t28 => upper 28 20 26 27 (by decide) t28 t20 t26 t27
  have p1570 : (f 12 → f 26 → f 27 → f 28 → False):= fun t12 t26 t27 t28 => upper 28 12 26 27 (by decide) t28 t12 t26 t27
  have p1571 : (f 26 → f 27 → f 28 → f 60 → False):= fun t26 t27 t28 t60 => upper 28 26 27 60 (by decide) t28 t26 t27 t60
  have p1573 : (f 20 → f 27 → f 28 → f 32 → False):= fun t20 t27 t28 t32 => upper 28 20 27 32 (by decide) t28 t20 t27 t32
  have p1574 : (f 12 → f 27 → f 28 → f 32 → False):= fun t12 t27 t28 t32 => upper 28 12 27 32 (by decide) t28 t12 t27 t32
  have p1575 : (f 27 → f 28 → f 32 → f 60 → False):= fun t27 t28 t32 t60 => upper 28 27 32 60 (by decide) t28 t27 t32 t60
  have p1577 : (f 12 → f 20 → f 27 → f 28 → False):= fun t12 t20 t27 t28 => upper 28 12 20 27 (by decide) t28 t12 t20 t27
  have p1581 : (f 12 → f 27 → f 28 → f 92 → False):= fun t12 t27 t28 t92 => upper 28 12 27 92 (by decide) t28 t12 t27 t92
  have p1583 : (f 20 → f 26 → f 28 → f 32 → False):= fun t20 t26 t28 t32 => upper 28 20 26 32 (by decide) t28 t20 t26 t32
  have p1584 : (f 12 → f 26 → f 28 → f 32 → False):= fun t12 t26 t28 t32 => upper 28 12 26 32 (by decide) t28 t12 t26 t32
  have p1585 : (f 26 → f 28 → f 32 → f 60 → False):= fun t26 t28 t32 t60 => upper 28 26 32 60 (by decide) t28 t26 t32 t60
  have p1595 : (f 20 → f 28 → f 32 → f 92 → False):= fun t20 t28 t32 t92 => upper 28 20 32 92 (by decide) t28 t20 t32 t92
  have p1648 : (f 29 → f 31 → f 61 → False):= fun t29 t31 t61 => upper 29 13 31 61 (by decide) t29 (basePin 12 (by simp) (by decide)) t31 t61
  have p1691 : (f 29 → f 30 → f 32 → f 62 → False):= fun t29 t30 t32 t62 => upper 30 29 32 62 (by decide) t30 t29 t32 t62
  have p1703 : (f 22 → f 26 → f 30 → f 32 → False):= fun t22 t26 t30 t32 => upper 30 22 26 32 (by decide) t30 t22 t26 t32
  have p1705 : (f 26 → f 30 → f 32 → f 62 → False):= fun t26 t30 t32 t62 => upper 30 26 32 62 (by decide) t30 t26 t32 t62
  have p1706 : (f 26 → f 30 → f 32 → f 94 → False):= fun t26 t30 t32 t94 => upper 30 26 32 94 (by decide) t30 t26 t32 t94
  have p1708 : (f 22 → f 30 → f 32 → f 62 → False):= fun t22 t30 t32 t62 => upper 30 22 32 62 (by decide) t30 t22 t32 t62
  have p1710 : (f 14 → f 30 → f 32 → f 62 → False):= fun t14 t30 t32 t62 => upper 30 14 32 62 (by decide) t30 t14 t32 t62
  have p1714 : (f 22 → f 26 → f 30 → f 62 → False):= fun t22 t26 t30 t62 => upper 30 22 26 62 (by decide) t30 t22 t26 t62
  have p1718 : (f 26 → f 30 → f 62 → f 94 → False):= fun t26 t30 t62 t94 => upper 30 26 62 94 (by decide) t30 t26 t62 t94
  have p1721 : (f 22 → f 30 → f 62 → f 94 → False):= fun t22 t30 t62 t94 => upper 30 22 62 94 (by decide) t30 t22 t62 t94
  have p1730 : (f 30 → f 32 → f 62 → f 64 → False):= square 30 32 62 64 (by unfold near; decide)
  have p1731 : (f 30 → f 32 → f 94 → f 96 → False):= square 30 32 94 96 (by unfold near; decide)
  have p1747 : (f 27 → f 29 → f 31 → f 32 → False):= fun t27 t29 t31 t32 => upper 31 27 29 32 (by decide) t31 t27 t29 t32
  have p1752 : (f 23 → f 27 → f 31 → f 32 → False):= fun t23 t27 t31 t32 => upper 31 23 27 32 (by decide) t31 t23 t27 t32
  have p1754 : (f 27 → f 31 → f 32 → f 63 → False):= fun t27 t31 t32 t63 => upper 31 27 32 63 (by decide) t31 t27 t32 t63
  have p1755 : (f 27 → f 31 → f 32 → f 95 → False):= fun t27 t31 t32 t95 => upper 31 27 32 95 (by decide) t31 t27 t32 t95
  have p1757 : (f 23 → f 31 → f 32 → f 63 → False):= fun t23 t31 t32 t63 => upper 31 23 32 63 (by decide) t31 t23 t32 t63
  have p1761 : (f 31 → f 32 → f 63 → f 95 → False):= fun t31 t32 t63 t95 => upper 31 32 63 95 (by decide) t31 t32 t63 t95
  have p1773 : (f 23 → f 27 → f 31 → f 63 → False):= fun t23 t27 t31 t63 => upper 31 23 27 63 (by decide) t31 t23 t27 t63
  have p1777 : (f 27 → f 31 → f 63 → f 95 → False):= fun t27 t31 t63 t95 => upper 31 27 63 95 (by decide) t31 t27 t63 t95
  have p1780 : (f 23 → f 31 → f 63 → f 95 → False):= fun t23 t31 t63 t95 => upper 31 23 63 95 (by decide) t31 t23 t63 t95
  have p1830 : (f 16 → f 30 → f 32 → f 96 → False):= fun t16 t30 t32 t96 => upper 32 16 30 96 (by decide) t32 t16 t30 t96
  have p1840 : (f 24 → f 32 → f 64 → f 96 → False):= fun t24 t32 t64 t96 => upper 32 24 64 96 (by decide) t32 t24 t64 t96
  have p1842 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n28 n30 n32 n64 n96 n160 => lowFive 31 15 23 27 29 63 30 (by decide +kernel) n32 n96 n160 n16 n24 n28 n30 n64
  have p1843 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n28 n31 n32 n64 n96 n160 => lowFive 31 15 23 27 30 63 29 (by decide +kernel) n32 n96 n160 n16 n24 n28 n31 n64
  have p1844 : (¬f 16 → ¬f 24 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n30 n31 n32 n64 n96 n160 => lowFive 31 15 23 29 30 63 27 (by decide +kernel) n32 n96 n160 n16 n24 n30 n31 n64
  have p1845 : (¬f 16 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n16 n28 n30 n31 n32 n64 n96 n160 => lowFive 31 15 27 29 30 63 23 (by decide +kernel) n32 n96 n160 n16 n28 n30 n31 n64
  have p1846 : (¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n24 n28 n30 n31 n32 n64 n96 n160 => lowFive 31 23 27 29 30 63 15 (by decide +kernel) n32 n96 n160 n24 n28 n30 n31 n64
  have p1847 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n28 n30 n31 n32 n96 n160 => lowFive 31 15 23 27 29 30 63 (by decide +kernel) n32 n96 n160 n16 n24 n28 n30 n31
  have p1848 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 160 → False):= fun n16 n24 n28 n30 n31 n32 n64 n160 => lowSix 31 15 23 27 29 30 63 (by decide +kernel) n32 n160 n16 n24 n28 n30 n31 n64
  have p1853 : (f 136 → f 160 → False):= exclude 7 31 (by decide +kernel)
  have p1855 : (f 140 → f 160 → False):= exclude 11 31 (by decide +kernel)
  have p1856 : (f 142 → f 160 → False):= exclude 13 31 (by decide +kernel)
  have p1857 : (f 143 → f 160 → False):= exclude 14 31 (by decide +kernel)
  have p1859 : (f 148 → f 160 → False):= exclude 19 31 (by decide +kernel)
  have p1860 : (f 150 → f 160 → False):= exclude 21 31 (by decide +kernel)
  have p1861 : (f 151 → f 160 → False):= exclude 22 31 (by decide +kernel)
  have p1862 : (f 154 → f 160 → False):= exclude 25 31 (by decide +kernel)
  have p1863 : (f 155 → f 160 → False):= exclude 26 31 (by decide +kernel)
  have p1953 : (f 34 → f 36 → f 38 → f 42 → False):= fun t34 t36 t38 t42 => upper 34 36 38 42 (by decide) t34 t36 t38 t42
  have p1955 : (f 2 → f 34 → f 36 → f 38 → False):= fun t2 t34 t36 t38 => upper 34 2 36 38 (by decide) t34 t2 t36 t38
  have p1981 : (f 34 → f 36 → f 42 → f 44 → False):= square 34 36 42 44 (by unfold near; decide)
  have p2011 : (f 35 → f 36 → f 39 → f 43 → False):= fun t35 t36 t39 t43 => upper 35 36 39 43 (by decide) t35 t36 t39 t43
  have p2012 : (f 35 → f 36 → f 39 → f 51 → False):= fun t35 t36 t39 t51 => upper 35 36 39 51 (by decide) t35 t36 t39 t51
  have p2013 : (f 3 → f 35 → f 36 → f 39 → False):= fun t3 t35 t36 t39 => upper 35 3 36 39 (by decide) t35 t3 t36 t39
  have p2015 : (f 35 → f 36 → f 43 → f 51 → False):= fun t35 t36 t43 t51 => upper 35 36 43 51 (by decide) t35 t36 t43 t51
  have p2016 : (f 3 → f 35 → f 36 → f 43 → False):= fun t3 t35 t36 t43 => upper 35 3 36 43 (by decide) t35 t3 t36 t43
  have p2018 : (f 3 → f 35 → f 36 → f 51 → False):= fun t3 t35 t36 t51 => upper 35 3 36 51 (by decide) t35 t3 t36 t51
  have p2084 : (f 35 → f 36 → f 44 → f 52 → False):= fun t35 t36 t44 t52 => upper 36 35 44 52 (by decide) t36 t35 t44 t52
  have p2094 : (f 34 → f 36 → f 44 → f 52 → False):= fun t34 t36 t44 t52 => upper 36 34 44 52 (by decide) t36 t34 t44 t52
  have p2100 : (f 36 → f 40 → f 44 → f 52 → False):= fun t36 t40 t44 t52 => upper 36 40 44 52 (by decide) t36 t40 t44 t52
  have p2113 : (¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 52 → ¬f 100 → ¬f 164 → False):= fun n4 n34 n35 n36 n40 n52 n100 n164 => lowFive 35 3 33 34 39 51 43 (by decide +kernel) n36 n100 n164 n4 n34 n35 n40 n52
  have p2129 : (f 142 → f 164 → False):= exclude 13 35 (by decide +kernel)
  have p2130 : (f 143 → f 164 → False):= exclude 14 35 (by decide +kernel)
  have p2132 : (f 148 → f 164 → False):= exclude 19 35 (by decide +kernel)
  have p2138 : (f 160 → f 164 → False):= exclude 31 35 (by decide +kernel)
  have p2141 : (f 37 → f 38 → f 39 → f 45 → False):= fun t37 t38 t39 t45 => upper 37 38 39 45 (by decide) t37 t38 t39 t45
  have p2142 : (f 37 → f 38 → f 39 → f 53 → False):= fun t37 t38 t39 t53 => upper 37 38 39 53 (by decide) t37 t38 t39 t53
  have p2216 : (f 34 → f 37 → f 38 → f 54 → False):= fun t34 t37 t38 t54 => upper 38 34 37 54 (by decide) t38 t34 t37 t54
  have p2245 : (¬f 6 → ¬f 34 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n6 n34 n38 n40 n46 n54 n102 n166 => lowFive 37 5 33 39 45 53 36 (by decide +kernel) n38 n102 n166 n6 n34 n40 n46 n54
  have p2247 : (¬f 6 → ¬f 37 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n6 n37 n38 n40 n46 n54 n102 n166 => lowFive 37 5 36 39 45 53 33 (by decide +kernel) n38 n102 n166 n6 n37 n40 n46 n54
  have p2249 : (¬f 6 → ¬f 34 → ¬f 37 → f 38 → ¬f 40 → ¬f 46 → ¬f 102 → ¬f 166 → False):= fun n6 n34 n37 n38 n40 n46 n102 n166 => lowFive 37 5 33 36 39 45 53 (by decide +kernel) n38 n102 n166 n6 n34 n37 n40 n46
  have p2250 : (¬f 34 → ¬f 37 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n34 n37 n38 n40 n46 n54 n102 n166 => lowFive 37 33 36 39 45 53 5 (by decide +kernel) n38 n102 n166 n34 n37 n40 n46 n54
  have p2261 : (f 136 → f 166 → False):= exclude 7 37 (by decide +kernel)
  have p2265 : (f 143 → f 166 → False):= exclude 14 37 (by decide +kernel)
  have p2267 : (f 148 → f 166 → False):= exclude 19 37 (by decide +kernel)
  have p2268 : (f 150 → f 166 → False):= exclude 21 37 (by decide +kernel)
  have p2269 : (f 151 → f 166 → False):= exclude 22 37 (by decide +kernel)
  have p2273 : (f 160 → f 166 → False):= exclude 31 37 (by decide +kernel)
  have p2275 : (f 164 → f 166 → False):= exclude 35 37 (by decide +kernel)
  have p2292 : (f 35 → f 37 → f 39 → f 55 → False):= fun t35 t37 t39 t55 => upper 39 35 37 55 (by decide) t39 t35 t37 t55
  have p2293 : (f 7 → f 35 → f 37 → f 39 → False):= fun t7 t35 t37 t39 => upper 39 7 35 37 (by decide) t39 t7 t35 t37
  have p2298 : (f 7 → f 37 → f 39 → f 55 → False):= fun t7 t37 t39 t55 => upper 39 7 37 55 (by decide) t39 t7 t37 t55
  have p2304 : (f 7 → f 35 → f 39 → f 55 → False):= fun t7 t35 t39 t55 => upper 39 7 35 55 (by decide) t39 t7 t35 t55
  have p2312 : (¬f 7 → ¬f 35 → f 39 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 103 → ¬f 167 → False):= fun n7 n35 n39 n40 n47 n55 n103 n167 => lowFive 38 6 34 39 46 54 36 (by decide +kernel) n39 n103 n167 n7 n35 n40 n47 n55
  have p2313 : (¬f 7 → ¬f 37 → f 39 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 103 → ¬f 167 → False):= fun n7 n37 n39 n40 n47 n55 n103 n167 => lowFive 38 6 36 39 46 54 34 (by decide +kernel) n39 n103 n167 n7 n37 n40 n47 n55
  have p2315 : (¬f 7 → ¬f 35 → ¬f 37 → f 39 → ¬f 40 → ¬f 47 → ¬f 103 → ¬f 167 → False):= fun n7 n35 n37 n39 n40 n47 n103 n167 => lowFive 38 6 34 36 39 46 54 (by decide +kernel) n39 n103 n167 n7 n35 n37 n40 n47
  have p2316 : (¬f 35 → ¬f 37 → f 39 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 103 → ¬f 167 → False):= fun n35 n37 n39 n40 n47 n55 n103 n167 => lowFive 38 34 36 39 46 54 6 (by decide +kernel) n39 n103 n167 n35 n37 n40 n47 n55
  have p2330 : (f 142 → f 167 → False):= exclude 13 38 (by decide +kernel)
  have p2333 : (f 148 → f 167 → False):= exclude 19 38 (by decide +kernel)
  have p2335 : (f 151 → f 167 → False):= exclude 22 38 (by decide +kernel)
  have p2339 : (f 160 → f 167 → False):= exclude 31 38 (by decide +kernel)
  have p2341 : (f 164 → f 167 → False):= exclude 35 38 (by decide +kernel)
  have p2342 : (f 166 → f 167 → False):= exclude 37 38 (by decide +kernel)
  have p2350 : (f 36 → f 39 → f 40 → False):= fun t36 t39 t40 => upper 40 8 36 39 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t39
  have p2360 : (f 36 → f 38 → f 40 → False):= fun t36 t38 t40 => upper 40 8 36 38 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t38
  have p2369 : (f 36 → f 40 → f 48 → False):= fun t36 t40 t48 => upper 40 8 36 48 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t48
  have p2371 : (f 36 → f 40 → f 56 → False):= fun t36 t40 t56 => upper 40 8 36 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t56
  have p2413 : (f 41 → f 42 → f 45 → f 57 → False):= fun t41 t42 t45 t57 => upper 41 42 45 57 (by decide) t41 t42 t45 t57
  have p2443 : (¬f 9 → ¬f 33 → f 41 → ¬f 42 → ¬f 45 → ¬f 57 → ¬f 105 → ¬f 169 → False):= fun n9 n33 n41 n42 n45 n57 n105 n169 => lowFive 40 8 32 41 44 56 42 (by decide +kernel) n41 n105 n169 n9 n33 n42 n45 n57
  have p2459 : (f 129 → f 169 → False):= exclude 0 40 (by decide +kernel)
  have p2521 : (f 42 → f 44 → f 46 → f 48 → False):= square 42 44 46 48 (by unfold near; decide)
  have p2559 : (f 11 → f 43 → f 44 → f 59 → False):= fun t11 t43 t44 t59 => upper 43 11 44 59 (by decide) t43 t11 t44 t59
  have p2560 : (f 43 → f 44 → f 59 → f 107 → False):= fun t43 t44 t59 t107 => upper 43 44 59 107 (by decide) t43 t44 t59 t107
  have p2582 : (¬f 11 → ¬f 35 → ¬f 41 → f 43 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False):= fun n11 n35 n41 n43 n47 n59 n107 n171 => lowFive 42 10 34 40 46 58 43 (by decide +kernel) n43 n107 n171 n11 n35 n41 n47 n59
  have p2589 : (f 43 → f 44 → f 47 → f 48 → False):= square 43 44 47 48 (by unfold near; decide)
  have p2617 : (f 36 → f 42 → f 43 → f 44 → False):= fun t36 t42 t43 t44 => upper 44 36 42 43 (by decide) t44 t36 t42 t43
  have p2620 : (f 42 → f 43 → f 44 → f 108 → False):= fun t42 t43 t44 t108 => upper 44 42 43 108 (by decide) t44 t42 t43 t108
  have p2621 : (f 36 → f 43 → f 44 → f 48 → False):= fun t36 t43 t44 t48 => upper 44 36 43 48 (by decide) t44 t36 t43 t48
  have p2623 : (f 12 → f 43 → f 44 → f 48 → False):= fun t12 t43 t44 t48 => upper 44 12 43 48 (by decide) t44 t12 t43 t48
  have p2625 : (f 36 → f 43 → f 44 → f 60 → False):= fun t36 t43 t44 t60 => upper 44 36 43 60 (by decide) t44 t36 t43 t60
  have p2626 : (f 12 → f 36 → f 43 → f 44 → False):= fun t12 t36 t43 t44 => upper 44 12 36 43 (by decide) t44 t12 t36 t43
  have p2631 : (f 36 → f 42 → f 44 → f 48 → False):= fun t36 t42 t44 t48 => upper 44 36 42 48 (by decide) t44 t36 t42 t48
  have p2633 : (f 12 → f 42 → f 44 → f 48 → False):= fun t12 t42 t44 t48 => upper 44 12 42 48 (by decide) t44 t12 t42 t48
  have p2635 : (f 36 → f 42 → f 44 → f 60 → False):= fun t36 t42 t44 t60 => upper 44 36 42 60 (by decide) t44 t36 t42 t60
  have p2636 : (f 12 → f 36 → f 42 → f 44 → False):= fun t12 t36 t42 t44 => upper 44 12 36 42 (by decide) t44 t12 t36 t42
  have p2637 : (f 36 → f 42 → f 44 → f 108 → False):= fun t36 t42 t44 t108 => upper 44 36 42 108 (by decide) t44 t36 t42 t108
  have p2641 : (f 36 → f 44 → f 48 → f 60 → False):= fun t36 t44 t48 t60 => upper 44 36 48 60 (by decide) t44 t36 t48 t60
  have p2642 : (f 12 → f 36 → f 44 → f 48 → False):= fun t12 t36 t44 t48 => upper 44 12 36 48 (by decide) t44 t12 t36 t48
  have p2646 : (f 12 → f 44 → f 48 → f 108 → False):= fun t12 t44 t48 t108 => upper 44 12 48 108 (by decide) t44 t12 t48 t108
  have p2647 : (f 12 → f 36 → f 44 → f 60 → False):= fun t12 t36 t44 t60 => upper 44 12 36 60 (by decide) t44 t12 t36 t60
  have p2710 : (f 41 → f 45 → f 61 → False):= fun t41 t45 t61 => upper 45 13 41 61 (by decide) t45 (basePin 12 (by simp) (by decide)) t41 t61
  have p2713 : (f 37 → f 45 → f 61 → False):= fun t37 t45 t61 => upper 45 13 37 61 (by decide) t45 (basePin 12 (by simp) (by decide)) t37 t61
  have p2722 : (¬f 37 → ¬f 41 → f 45 → ¬f 46 → ¬f 47 → ¬f 61 → ¬f 109 → ¬f 173 → False):= fun n37 n41 n45 n46 n47 n61 n109 n173 => lowFive 44 36 40 45 46 60 12 (by decide +kernel) n45 n109 n173 n37 n41 n46 n47 n61
  have p2748 : (f 166 → f 173 → False):= exclude 37 44 (by decide +kernel)
  have p2761 : (f 38 → f 45 → f 46 → f 62 → False):= fun t38 t45 t46 t62 => upper 46 38 45 62 (by decide) t46 t38 t45 t62
  have p2768 : (f 42 → f 46 → f 48 → f 62 → False):= fun t42 t46 t48 t62 => upper 46 42 48 62 (by decide) t46 t42 t48 t62
  have p2770 : (f 42 → f 46 → f 48 → f 110 → False):= fun t42 t46 t48 t110 => upper 46 42 48 110 (by decide) t46 t42 t48 t110
  have p2771 : (f 38 → f 46 → f 48 → f 62 → False):= fun t38 t46 t48 t62 => upper 46 38 48 62 (by decide) t46 t38 t48 t62
  have p2773 : (f 38 → f 46 → f 48 → f 110 → False):= fun t38 t46 t48 t110 => upper 46 38 48 110 (by decide) t46 t38 t48 t110
  have p2775 : (f 46 → f 48 → f 62 → f 110 → False):= fun t46 t48 t62 t110 => upper 46 48 62 110 (by decide) t46 t48 t62 t110
  have p2777 : (f 38 → f 42 → f 46 → f 62 → False):= fun t38 t42 t46 t62 => upper 46 38 42 62 (by decide) t46 t38 t42 t62
  have p2781 : (f 42 → f 46 → f 62 → f 110 → False):= fun t42 t46 t62 t110 => upper 46 42 62 110 (by decide) t46 t42 t62 t110
  have p2784 : (f 38 → f 46 → f 62 → f 110 → False):= fun t38 t46 t62 t110 => upper 46 38 62 110 (by decide) t46 t38 t62 t110
  have p2828 : (f 39 → f 47 → f 48 → f 63 → False):= fun t39 t47 t48 t63 => upper 47 39 48 63 (by decide) t47 t39 t48 t63
  have p2830 : (f 39 → f 47 → f 48 → f 111 → False):= fun t39 t47 t48 t111 => upper 47 39 48 111 (by decide) t47 t39 t48 t111
  have p2831 : (f 15 → f 47 → f 48 → f 63 → False):= fun t15 t47 t48 t63 => upper 47 15 48 63 (by decide) t47 t15 t48 t63
  have p2832 : (f 47 → f 48 → f 63 → f 111 → False):= fun t47 t48 t63 t111 => upper 47 48 63 111 (by decide) t47 t48 t63 t111
  have p2844 : (f 39 → f 43 → f 47 → f 63 → False):= fun t39 t43 t47 t63 => upper 47 39 43 63 (by decide) t47 t39 t43 t63
  have p2848 : (f 43 → f 47 → f 63 → f 111 → False):= fun t43 t47 t63 t111 => upper 47 43 63 111 (by decide) t47 t43 t63 t111
  have p2850 : (f 15 → f 39 → f 47 → f 63 → False):= fun t15 t39 t47 t63 => upper 47 15 39 63 (by decide) t47 t15 t39 t63
  have p2851 : (f 39 → f 47 → f 63 → f 111 → False):= fun t39 t47 t63 t111 => upper 47 39 63 111 (by decide) t47 t39 t63 t111
  have p2862 : (f 47 → f 48 → f 111 → f 112 → False):= square 47 48 111 112 (by unfold near; decide)
  have p2905 : (f 44 → f 46 → f 48 → f 112 → False):= fun t44 t46 t48 t112 => upper 48 44 46 112 (by decide) t48 t44 t46 t112
  have p2911 : (f 16 → f 46 → f 48 → f 112 → False):= fun t16 t46 t48 t112 => upper 48 16 46 112 (by decide) t48 t16 t46 t112
  have p2916 : (f 44 → f 48 → f 64 → f 112 → False):= fun t44 t48 t64 t112 => upper 48 44 64 112 (by decide) t48 t44 t64 t112
  have p2924 : (¬f 16 → ¬f 40 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False):= fun n16 n40 n46 n47 n48 n64 n112 n176 => lowFive 47 15 39 45 46 63 43 (by decide +kernel) n48 n112 n176 n16 n40 n46 n47 n64
  have p2936 : (f 142 → f 176 → False):= exclude 13 47 (by decide +kernel)
  have p2937 : (f 143 → f 176 → False):= exclude 14 47 (by decide +kernel)
  have p2939 : (f 148 → f 176 → False):= exclude 19 47 (by decide +kernel)
  have p2942 : (f 154 → f 176 → False):= exclude 25 47 (by decide +kernel)
  have p2943 : (f 155 → f 176 → False):= exclude 26 47 (by decide +kernel)
  have p2945 : (f 160 → f 176 → False):= exclude 31 47 (by decide +kernel)
  have p2957 : (f 50 → f 51 → False):= fun t50 t51 => upper 49 50 51 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t51 (alt 48 (by simp) (by decide))
  have p2961 : (f 50 → f 53 → False):= fun t50 t53 => upper 49 50 53 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t53 (alt 48 (by simp) (by decide))
  have p2964 : (f 50 → f 57 → False):= fun t50 t57 => upper 49 50 57 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t57 (alt 48 (by simp) (by decide))
  have p2974 : (f 51 → f 57 → False):= fun t51 t57 => upper 49 51 57 113 (by decide) (basePin 48 (by simp) (by decide)) t51 t57 (alt 48 (by simp) (by decide))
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
  have p3036 : (f 18 → f 50 → f 54 → False):= fun t18 t50 t54 => upper 50 18 49 54 (by decide) t50 t18 (basePin 48 (by simp) (by decide)) t54
  have p3039 : (f 18 → f 50 → f 58 → False):= fun t18 t50 t58 => upper 50 18 49 58 (by decide) t50 t18 (basePin 48 (by simp) (by decide)) t58
  have p3064 : (¬f 18 → ¬f 34 → f 50 → ¬f 52 → ¬f 54 → ¬f 58 → ¬f 114 → ¬f 178 → False):= fun n18 n34 n50 n52 n54 n58 n114 n178 => lowFive 49 17 33 51 53 57 48 (by decide +kernel) n50 n114 n178 n18 n34 n52 n54 n58
  have p3092 : (f 160 → f 178 → False):= exclude 31 49 (by decide +kernel)
  have p3118 : (f 19 → f 51 → f 55 → False):= fun t19 t51 t55 => upper 51 19 49 55 (by decide) t51 t19 (basePin 48 (by simp) (by decide)) t55
  have p3137 : (¬f 19 → ¬f 35 → f 51 → ¬f 52 → ¬f 55 → ¬f 59 → ¬f 115 → ¬f 179 → False):= fun n19 n35 n51 n52 n55 n59 n115 n179 => lowFive 50 18 34 51 54 58 48 (by decide +kernel) n51 n115 n179 n19 n35 n52 n55 n59
  have p3168 : (f 167 → f 179 → False):= exclude 38 50 (by decide +kernel)
  have p3186 : (f 20 → f 36 → f 51 → f 52 → False):= fun t20 t36 t51 t52 => upper 52 20 36 51 (by decide) t52 t20 t36 t51
  have p3196 : (f 20 → f 36 → f 50 → f 52 → False):= fun t20 t36 t50 t52 => upper 52 20 36 50 (by decide) t52 t20 t36 t50
  have p3199 : (f 36 → f 52 → f 56 → f 60 → False):= fun t36 t52 t56 t60 => upper 52 36 56 60 (by decide) t52 t36 t56 t60
  have p3201 : (f 52 → f 56 → f 60 → f 116 → False):= fun t52 t56 t60 t116 => upper 52 56 60 116 (by decide) t52 t56 t60 t116
  have p3202 : (f 20 → f 36 → f 52 → f 56 → False):= fun t20 t36 t52 t56 => upper 52 20 36 56 (by decide) t52 t20 t36 t56
  have p3204 : (f 20 → f 52 → f 56 → f 116 → False):= fun t20 t52 t56 t116 => upper 52 20 56 116 (by decide) t52 t20 t56 t116
  have p3205 : (f 20 → f 36 → f 52 → f 60 → False):= fun t20 t36 t52 t60 => upper 52 20 36 60 (by decide) t52 t20 t36 t60
  have p3208 : (f 20 → f 36 → f 52 → f 116 → False):= fun t20 t36 t52 t116 => upper 52 20 36 116 (by decide) t52 t20 t36 t116
  have p3217 : (f 52 → f 56 → f 116 → f 120 → False):= square 52 56 116 120 (by unfold near; decide)
  have p3249 : (f 53 → f 54 → f 61 → False):= fun t53 t54 t61 => upper 53 49 54 61 (by decide) t53 (basePin 48 (by simp) (by decide)) t54 t61
  have p3269 : (f 37 → f 53 → f 61 → False):= fun t37 t53 t61 => upper 53 37 49 61 (by decide) t53 t37 (basePin 48 (by simp) (by decide)) t61
  have p3281 : (¬f 21 → ¬f 37 → f 53 → ¬f 54 → ¬f 55 → ¬f 61 → ¬f 117 → ¬f 181 → False):= fun n21 n37 n53 n54 n55 n61 n117 n181 => lowFive 52 20 36 53 54 60 48 (by decide +kernel) n53 n117 n181 n21 n37 n54 n55 n61
  have p3310 : (f 166 → f 181 → False):= exclude 37 52 (by decide +kernel)
  have p3327 : (f 38 → f 53 → f 54 → f 62 → False):= fun t38 t53 t54 t62 => upper 54 38 53 62 (by decide) t54 t38 t53 t62
  have p3337 : (f 38 → f 54 → f 56 → f 62 → False):= fun t38 t54 t56 t62 => upper 54 38 56 62 (by decide) t54 t38 t56 t62
  have p3338 : (f 22 → f 54 → f 56 → f 62 → False):= fun t22 t54 t56 t62 => upper 54 22 56 62 (by decide) t54 t22 t56 t62
  have p3339 : (f 54 → f 56 → f 62 → f 118 → False):= fun t54 t56 t62 t118 => upper 54 56 62 118 (by decide) t54 t56 t62 t118
  have p3340 : (f 22 → f 38 → f 54 → f 56 → False):= fun t22 t38 t54 t56 => upper 54 22 38 56 (by decide) t54 t22 t38 t56
  have p3341 : (f 38 → f 54 → f 56 → f 118 → False):= fun t38 t54 t56 t118 => upper 54 38 56 118 (by decide) t54 t38 t56 t118
  have p3343 : (f 38 → f 50 → f 54 → f 62 → False):= fun t38 t50 t54 t62 => upper 54 38 50 62 (by decide) t54 t38 t50 t62
  have p3344 : (f 22 → f 50 → f 54 → f 62 → False):= fun t22 t50 t54 t62 => upper 54 22 50 62 (by decide) t54 t22 t50 t62
  have p3349 : (f 22 → f 38 → f 54 → f 62 → False):= fun t22 t38 t54 t62 => upper 54 22 38 62 (by decide) t54 t22 t38 t62
  have p3350 : (f 38 → f 54 → f 62 → f 118 → False):= fun t38 t54 t62 t118 => upper 54 38 62 118 (by decide) t54 t38 t62 t118
  have p3357 : (¬f 22 → ¬f 50 → ¬f 53 → f 54 → ¬f 56 → ¬f 62 → ¬f 118 → ¬f 182 → False):= fun n22 n50 n53 n54 n56 n62 n118 n182 => lowFive 53 21 49 52 55 61 37 (by decide +kernel) n54 n118 n182 n22 n50 n53 n56 n62
  have p3387 : (f 177 → f 182 → False):= exclude 48 53 (by decide +kernel)
  have p3398 : (f 39 → f 55 → f 56 → f 63 → False):= fun t39 t55 t56 t63 => upper 55 39 56 63 (by decide) t55 t39 t56 t63
  have p3399 : (f 23 → f 55 → f 56 → f 63 → False):= fun t23 t55 t56 t63 => upper 55 23 56 63 (by decide) t55 t23 t56 t63
  have p3400 : (f 55 → f 56 → f 63 → f 119 → False):= fun t55 t56 t63 t119 => upper 55 56 63 119 (by decide) t55 t56 t63 t119
  have p3401 : (f 23 → f 39 → f 55 → f 56 → False):= fun t23 t39 t55 t56 => upper 55 23 39 56 (by decide) t55 t23 t39 t56
  have p3408 : (f 39 → f 53 → f 55 → f 63 → False):= fun t39 t53 t55 t63 => upper 55 39 53 63 (by decide) t55 t39 t53 t63
  have p3411 : (f 23 → f 39 → f 53 → f 55 → False):= fun t23 t39 t53 t55 => upper 55 23 39 53 (by decide) t55 t23 t39 t53
  have p3414 : (f 39 → f 51 → f 55 → f 63 → False):= fun t39 t51 t55 t63 => upper 55 39 51 63 (by decide) t55 t39 t51 t63
  have p3415 : (f 23 → f 51 → f 55 → f 63 → False):= fun t23 t51 t55 t63 => upper 55 23 51 63 (by decide) t55 t23 t51 t63
  have p3417 : (f 23 → f 39 → f 51 → f 55 → False):= fun t23 t39 t51 t55 => upper 55 23 39 51 (by decide) t55 t23 t39 t51
  have p3420 : (f 23 → f 39 → f 55 → f 63 → False):= fun t23 t39 t55 t63 => upper 55 23 39 63 (by decide) t55 t23 t39 t63
  have p3421 : (f 39 → f 55 → f 63 → f 119 → False):= fun t39 t55 t63 t119 => upper 55 39 63 119 (by decide) t55 t39 t63 t119
  have p3422 : (f 23 → f 55 → f 63 → f 119 → False):= fun t23 t55 t63 t119 => upper 55 23 63 119 (by decide) t55 t23 t63 t119
  have p3432 : (f 55 → f 56 → f 119 → f 120 → False):= square 55 56 119 120 (by unfold near; decide)
  have p3479 : (f 52 → f 54 → f 56 → f 120 → False):= fun t52 t54 t56 t120 => upper 56 52 54 120 (by decide) t56 t52 t54 t120
  have p3491 : (f 24 → f 52 → f 56 → f 120 → False):= fun t24 t52 t56 t120 => upper 56 24 52 120 (by decide) t56 t24 t52 t120
  have p3502 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 184 → False):= fun n24 n40 n52 n54 n55 n56 n64 n184 => lowSix 55 23 39 51 53 54 63 (by decide +kernel) n56 n184 n24 n40 n52 n54 n55 n64
  have p3505 : (f 131 → f 184 → False):= exclude 2 55 (by decide +kernel)
  have p3511 : (f 143 → f 184 → False):= exclude 14 55 (by decide +kernel)
  have p3513 : (f 148 → f 184 → False):= exclude 19 55 (by decide +kernel)
  have p3514 : (f 150 → f 184 → False):= exclude 21 55 (by decide +kernel)
  have p3519 : (f 160 → f 184 → False):= exclude 31 55 (by decide +kernel)
  have p3522 : (f 166 → f 184 → False):= exclude 37 55 (by decide +kernel)
  have p3613 : (f 42 → f 57 → f 58 → f 62 → False):= fun t42 t57 t58 t62 => upper 58 42 57 62 (by decide) t58 t42 t57 t62
  have p3614 : (f 26 → f 57 → f 58 → f 62 → False):= fun t26 t57 t58 t62 => upper 58 26 57 62 (by decide) t58 t26 t57 t62
  have p3624 : (f 26 → f 58 → f 60 → f 62 → False):= fun t26 t58 t60 t62 => upper 58 26 60 62 (by decide) t58 t26 t60 t62
  have p3632 : (f 42 → f 50 → f 58 → f 62 → False):= fun t42 t50 t58 t62 => upper 58 42 50 62 (by decide) t58 t42 t50 t62
  have p3633 : (f 26 → f 50 → f 58 → f 62 → False):= fun t26 t50 t58 t62 => upper 58 26 50 62 (by decide) t58 t26 t50 t62
  have p3635 : (f 26 → f 42 → f 58 → f 62 → False):= fun t26 t42 t58 t62 => upper 58 26 42 62 (by decide) t58 t26 t42 t62
  have p3636 : (f 42 → f 58 → f 62 → f 122 → False):= fun t42 t58 t62 t122 => upper 58 42 62 122 (by decide) t58 t42 t62 t122
  have p3637 : (f 26 → f 58 → f 62 → f 122 → False):= fun t26 t58 t62 t122 => upper 58 26 62 122 (by decide) t58 t26 t62 t122
  have p3686 : (f 43 → f 59 → f 60 → f 63 → False):= fun t43 t59 t60 t63 => upper 59 43 60 63 (by decide) t59 t43 t60 t63
  have p3687 : (f 27 → f 59 → f 60 → f 63 → False):= fun t27 t59 t60 t63 => upper 59 27 60 63 (by decide) t59 t27 t60 t63
  have p3692 : (f 27 → f 43 → f 59 → f 60 → False):= fun t27 t43 t59 t60 => upper 59 27 43 60 (by decide) t59 t27 t43 t60
  have p3694 : (f 27 → f 59 → f 60 → f 123 → False):= fun t27 t59 t60 t123 => upper 59 27 60 123 (by decide) t59 t27 t60 t123
  have p3697 : (f 27 → f 57 → f 59 → f 63 → False):= fun t27 t57 t59 t63 => upper 59 27 57 63 (by decide) t59 t27 t57 t63
  have p3706 : (f 27 → f 51 → f 59 → f 63 → False):= fun t27 t51 t59 t63 => upper 59 27 51 63 (by decide) t59 t27 t51 t63
  have p3708 : (f 27 → f 43 → f 59 → f 63 → False):= fun t27 t43 t59 t63 => upper 59 27 43 63 (by decide) t59 t27 t43 t63
  have p3709 : (f 43 → f 59 → f 63 → f 123 → False):= fun t43 t59 t63 t123 => upper 59 43 63 123 (by decide) t59 t43 t63 t123
  have p3710 : (f 27 → f 59 → f 63 → f 123 → False):= fun t27 t59 t63 t123 => upper 59 27 63 123 (by decide) t59 t27 t63 t123
  have p3714 : (f 27 → f 43 → f 59 → f 123 → False):= fun t27 t43 t59 t123 => upper 59 27 43 123 (by decide) t59 t27 t43 t123
  have p3764 : (f 28 → f 52 → f 59 → f 60 → False):= fun t28 t52 t59 t60 => upper 60 28 52 59 (by decide) t60 t28 t52 t59
  have p3775 : (f 52 → f 58 → f 60 → f 124 → False):= fun t52 t58 t60 t124 => upper 60 52 58 124 (by decide) t60 t52 t58 t124
  have p3786 : (f 44 → f 52 → f 60 → f 124 → False):= fun t44 t52 t60 t124 => upper 60 44 52 124 (by decide) t60 t44 t52 t124
  have p3826 : (f 57 → f 61 → f 62 → f 63 → False):= fun t57 t61 t62 t63 => upper 61 57 62 63 (by decide) t61 t57 t62 t63
  have p3827 : (f 53 → f 61 → f 62 → f 63 → False):= fun t53 t61 t62 t63 => upper 61 53 62 63 (by decide) t61 t53 t62 t63
  have p3828 : (f 45 → f 61 → f 62 → f 63 → False):= fun t45 t61 t62 t63 => upper 61 45 62 63 (by decide) t61 t45 t62 t63
  have p3829 : (f 29 → f 61 → f 62 → f 63 → False):= fun t29 t61 t62 t63 => upper 61 29 62 63 (by decide) t61 t29 t62 t63
  have p3830 : (f 61 → f 62 → f 63 → f 125 → False):= fun t61 t62 t63 t125 => upper 61 62 63 125 (by decide) t61 t62 t63 t125
  have p3861 : (¬f 29 → ¬f 45 → ¬f 53 → ¬f 57 → f 61 → ¬f 63 → ¬f 125 → ¬f 189 → False):= fun n29 n45 n53 n57 n61 n63 n125 n189 => lowFive 60 28 44 52 56 62 61 (by decide +kernel) n61 n125 n189 n29 n45 n53 n57 n63
  have p3868 : (f 61 → f 62 → f 63 → f 64 → False):= square 61 62 63 64 (by unfold near; decide)
  have p3895 : (f 177 → f 189 → False):= exclude 48 60 (by decide +kernel)
  have p3906 : (f 54 → f 58 → f 61 → f 62 → False):= fun t54 t58 t61 t62 => upper 62 54 58 61 (by decide) t62 t54 t58 t61
  have p3936 : (¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n46 n54 n58 n62 n64 n126 n190 => lowFive 61 29 45 53 57 63 60 (by decide +kernel) n62 n126 n190 n30 n46 n54 n58 n64
  have p3937 : (¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → ¬f 61 → f 62 → ¬f 126 → ¬f 190 → False):= fun n30 n46 n54 n58 n61 n62 n126 n190 => lowFive 61 29 45 53 57 60 63 (by decide +kernel) n62 n126 n190 n30 n46 n54 n58 n61
  have p3938 : (¬f 30 → ¬f 46 → ¬f 54 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n46 n54 n61 n62 n64 n126 n190 => lowFive 61 29 45 53 60 63 57 (by decide +kernel) n62 n126 n190 n30 n46 n54 n61 n64
  have p3939 : (¬f 30 → ¬f 46 → ¬f 58 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n46 n58 n61 n62 n64 n126 n190 => lowFive 61 29 45 57 60 63 53 (by decide +kernel) n62 n126 n190 n30 n46 n58 n61 n64
  have p3940 : (¬f 30 → ¬f 54 → ¬f 58 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n54 n58 n61 n62 n64 n126 n190 => lowFive 61 29 53 57 60 63 45 (by decide +kernel) n62 n126 n190 n30 n54 n58 n61 n64
  have p3941 : (¬f 46 → ¬f 54 → ¬f 58 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n46 n54 n58 n61 n62 n64 n126 n190 => lowFive 61 45 53 57 60 63 29 (by decide +kernel) n62 n126 n190 n46 n54 n58 n61 n64
  have p3950 : (f 142 → f 190 → False):= exclude 13 61 (by decide +kernel)
  have p3953 : (f 148 → f 190 → False):= exclude 19 61 (by decide +kernel)
  have p3954 : (f 150 → f 190 → False):= exclude 21 61 (by decide +kernel)
  have p3956 : (f 154 → f 190 → False):= exclude 25 61 (by decide +kernel)
  have p3957 : (f 155 → f 190 → False):= exclude 26 61 (by decide +kernel)
  have p3959 : (f 160 → f 190 → False):= exclude 31 61 (by decide +kernel)
  have p3961 : (f 164 → f 190 → False):= exclude 35 61 (by decide +kernel)
  have p3962 : (f 166 → f 190 → False):= exclude 37 61 (by decide +kernel)
  have p3963 : (f 167 → f 190 → False):= exclude 38 61 (by decide +kernel)
  have p3965 : (f 171 → f 190 → False):= exclude 42 61 (by decide +kernel)
  have p3967 : (f 176 → f 190 → False):= exclude 47 61 (by decide +kernel)
  have p3970 : (f 181 → f 190 → False):= exclude 52 61 (by decide +kernel)
  have p3971 : (f 184 → f 190 → False):= exclude 55 61 (by decide +kernel)
  have p3975 : (f 55 → f 61 → f 63 → f 64 → False):= fun t55 t61 t63 t64 => upper 63 55 61 64 (by decide) t63 t55 t61 t64
  have p4009 : (¬f 31 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 61 → f 63 → ¬f 127 → ¬f 191 → False):= fun n31 n47 n55 n59 n61 n63 n127 n191 => lowFive 62 30 46 54 58 60 63 (by decide +kernel) n63 n127 n191 n31 n47 n55 n59 n61
  have p4010 : (¬f 31 → ¬f 47 → ¬f 55 → ¬f 59 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= fun n31 n47 n55 n59 n63 n64 n127 n191 => lowFive 62 30 46 54 58 63 60 (by decide +kernel) n63 n127 n191 n31 n47 n55 n59 n64
  have p4011 : (¬f 31 → ¬f 47 → ¬f 55 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= fun n31 n47 n55 n61 n63 n64 n127 n191 => lowFive 62 30 46 54 60 63 58 (by decide +kernel) n63 n127 n191 n31 n47 n55 n61 n64
  have p4012 : (¬f 31 → ¬f 47 → ¬f 59 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= fun n31 n47 n59 n61 n63 n64 n127 n191 => lowFive 62 30 46 58 60 63 54 (by decide +kernel) n63 n127 n191 n31 n47 n59 n61 n64
  have p4014 : (¬f 47 → ¬f 55 → ¬f 59 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= fun n47 n55 n59 n61 n63 n64 n127 n191 => lowFive 62 46 54 58 60 63 30 (by decide +kernel) n63 n127 n191 n47 n55 n59 n61 n64
  have p4022 : (f 140 → f 191 → False):= exclude 11 62 (by decide +kernel)
  have p4023 : (f 142 → f 191 → False):= exclude 13 62 (by decide +kernel)
  have p4024 : (f 143 → f 191 → False):= exclude 14 62 (by decide +kernel)
  have p4026 : (f 148 → f 191 → False):= exclude 19 62 (by decide +kernel)
  have p4028 : (f 151 → f 191 → False):= exclude 22 62 (by decide +kernel)
  have p4029 : (f 154 → f 191 → False):= exclude 25 62 (by decide +kernel)
  have p4030 : (f 155 → f 191 → False):= exclude 26 62 (by decide +kernel)
  have p4032 : (f 160 → f 191 → False):= exclude 31 62 (by decide +kernel)
  have p4034 : (f 164 → f 191 → False):= exclude 35 62 (by decide +kernel)
  have p4035 : (f 166 → f 191 → False):= exclude 37 62 (by decide +kernel)
  have p4036 : (f 167 → f 191 → False):= exclude 38 62 (by decide +kernel)
  have p4040 : (f 176 → f 191 → False):= exclude 47 62 (by decide +kernel)
  have p4044 : (f 184 → f 191 → False):= exclude 55 62 (by decide +kernel)
  have p4047 : (f 190 → f 191 → False):= exclude 61 62 (by decide +kernel)
  have p4048 : (f 60 → f 62 → f 63 → f 64 → False):= fun t60 t62 t63 t64 => upper 64 60 62 63 (by decide) t64 t60 t62 t63
  have p4049 : (f 56 → f 62 → f 63 → f 64 → False):= fun t56 t62 t63 t64 => upper 64 56 62 63 (by decide) t64 t56 t62 t63
  have p4050 : (f 48 → f 62 → f 63 → f 64 → False):= fun t48 t62 t63 t64 => upper 64 48 62 63 (by decide) t64 t48 t62 t63
  have p4051 : (f 32 → f 62 → f 63 → f 64 → False):= fun t32 t62 t63 t64 => upper 64 32 62 63 (by decide) t64 t32 t62 t63
  have p4054 : (f 48 → f 60 → f 63 → f 64 → False):= fun t48 t60 t63 t64 => upper 64 48 60 63 (by decide) t64 t48 t60 t63
  have p4055 : (f 32 → f 60 → f 63 → f 64 → False):= fun t32 t60 t63 t64 => upper 64 32 60 63 (by decide) t64 t32 t60 t63
  have p4057 : (f 48 → f 56 → f 63 → f 64 → False):= fun t48 t56 t63 t64 => upper 64 48 56 63 (by decide) t64 t48 t56 t63
  have p4058 : (f 32 → f 56 → f 63 → f 64 → False):= fun t32 t56 t63 t64 => upper 64 32 56 63 (by decide) t64 t32 t56 t63
  have p4060 : (f 32 → f 48 → f 63 → f 64 → False):= fun t32 t48 t63 t64 => upper 64 32 48 63 (by decide) t64 t32 t48 t63
  have p4063 : (f 56 → f 60 → f 62 → f 64 → False):= fun t56 t60 t62 t64 => upper 64 56 60 62 (by decide) t64 t56 t60 t62
  have p4064 : (f 48 → f 60 → f 62 → f 64 → False):= fun t48 t60 t62 t64 => upper 64 48 60 62 (by decide) t64 t48 t60 t62
  have p4065 : (f 32 → f 60 → f 62 → f 64 → False):= fun t32 t60 t62 t64 => upper 64 32 60 62 (by decide) t64 t32 t60 t62
  have p4067 : (f 48 → f 56 → f 62 → f 64 → False):= fun t48 t56 t62 t64 => upper 64 48 56 62 (by decide) t64 t48 t56 t62
  have p4068 : (f 32 → f 56 → f 62 → f 64 → False):= fun t32 t56 t62 t64 => upper 64 32 56 62 (by decide) t64 t32 t56 t62
  have p4070 : (f 32 → f 48 → f 62 → f 64 → False):= fun t32 t48 t62 t64 => upper 64 32 48 62 (by decide) t64 t32 t48 t62
  have p4073 : (f 48 → f 56 → f 60 → f 64 → False):= fun t48 t56 t60 t64 => upper 64 48 56 60 (by decide) t64 t48 t56 t60
  have p4076 : (f 32 → f 48 → f 60 → f 64 → False):= fun t32 t48 t60 t64 => upper 64 32 48 60 (by decide) t64 t32 t48 t60
  have p4079 : (f 32 → f 48 → f 56 → f 64 → False):= fun t32 t48 t56 t64 => upper 64 32 48 56 (by decide) t64 t32 t48 t56
  have p4135 : (f 66 → f 97 → False):= fun t66 t97 => upper 65 1 66 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t66 t97
  have p4145 : (f 67 → f 97 → False):= fun t67 t97 => upper 65 1 67 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t97
  have p4307 : (f 68 → f 76 → f 84 → False):= fun t68 t76 t84 => upper 68 72 76 84 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t84
  have p4308 : (f 68 → f 76 → f 100 → False):= fun t68 t76 t100 => upper 68 72 76 100 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t100
  have p4310 : (f 68 → f 84 → f 100 → False):= fun t68 t84 t100 => upper 68 72 84 100 (by decide) t68 (alt 7 (by simp) (by decide)) t84 t100
  have p4401 : (f 70 → f 78 → f 86 → False):= fun t70 t78 t86 => upper 70 72 78 86 (by decide) t70 (alt 7 (by simp) (by decide)) t78 t86
  have p4404 : (f 70 → f 86 → f 102 → False):= fun t70 t86 t102 => upper 70 72 86 102 (by decide) t70 (alt 7 (by simp) (by decide)) t86 t102
  have p4418 : (¬f 6 → ¬f 66 → ¬f 69 → f 70 → ¬f 78 → ¬f 86 → ¬f 102 → False):= fun n6 n66 n69 n70 n78 n86 n102 => sideFive 5 1 4 13 21 37 7 (by decide +kernel) n70 n6 n66 n69 n78 n86 n102
  have p4439 : (f 71 → f 79 → f 87 → False):= fun t71 t79 t87 => upper 71 72 79 87 (by decide) t71 (alt 7 (by simp) (by decide)) t79 t87
  have p4442 : (f 71 → f 87 → f 103 → False):= fun t71 t87 t103 => upper 71 72 87 103 (by decide) t71 (alt 7 (by simp) (by decide)) t87 t103
  have p4465 : (¬f 7 → ¬f 67 → ¬f 69 → f 71 → ¬f 79 → ¬f 87 → ¬f 103 → False):= fun n7 n67 n69 n71 n79 n87 n103 => sideFive 6 2 4 14 22 38 7 (by decide +kernel) n71 n7 n67 n69 n79 n87 n103
  have p4482 : (f 70 → f 71 → False):= fun t70 t71 => upper 72 8 70 71 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t71
  have p4486 : (f 68 → f 71 → False):= fun t68 t71 => upper 72 8 68 71 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t71
  have p4489 : (f 71 → f 80 → False):= fun t71 t80 => upper 72 8 71 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t80
  have p4491 : (f 71 → f 88 → False):= fun t71 t88 => upper 72 8 71 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t88
  have p4496 : (f 68 → f 70 → False):= fun t68 t70 => upper 72 8 68 70 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t70
  have p4499 : (f 70 → f 80 → False):= fun t70 t80 => upper 72 8 70 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t80
  have p4501 : (f 70 → f 88 → False):= fun t70 t88 => upper 72 8 70 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t88
  have p4502 : (f 70 → f 104 → False):= fun t70 t104 => upper 72 8 70 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t104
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
  have p4609 : (f 10 → f 74 → f 90 → f 106 → False):= fun t10 t74 t90 t106 => upper 74 10 90 106 (by decide) t74 t10 t90 t106
  have p4611 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 78 → ¬f 90 → ¬f 106 → False):= fun n10 n66 n73 n74 n78 n90 n106 => sideFive 9 1 8 13 25 41 11 (by decide +kernel) n74 n10 n66 n73 n78 n90 n106
  have p4615 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 76 → ¬f 78 → ¬f 90 → False):= fun n10 n66 n73 n74 n76 n78 n90 => sideFive 9 1 8 11 13 25 41 (by decide +kernel) n74 n10 n66 n73 n76 n78 n90
  have p4619 : (f 74 → f 76 → f 106 → f 108 → False):= square 74 76 106 108 (by unfold near; decide)
  have p4622 : (f 74 → f 90 → f 106 → f 122 → False):= square 74 90 106 122 (by unfold near; decide)
  have p4629 : (f 75 → f 76 → f 79 → f 91 → False):= fun t75 t76 t79 t91 => upper 75 76 79 91 (by decide) t75 t76 t79 t91
  have p4630 : (f 75 → f 76 → f 79 → f 107 → False):= fun t75 t76 t79 t107 => upper 75 76 79 107 (by decide) t75 t76 t79 t107
  have p4635 : (f 75 → f 76 → f 91 → f 107 → False):= fun t75 t76 t91 t107 => upper 75 76 91 107 (by decide) t75 t76 t91 t107
  have p4636 : (f 11 → f 75 → f 76 → f 91 → False):= fun t11 t75 t76 t91 => upper 75 11 76 91 (by decide) t75 t11 t76 t91
  have p4637 : (f 11 → f 75 → f 76 → f 107 → False):= fun t11 t75 t76 t107 => upper 75 11 76 107 (by decide) t75 t11 t76 t107
  have p4658 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 79 → ¬f 91 → ¬f 107 → False):= fun n11 n67 n73 n75 n79 n91 n107 => sideFive 10 2 8 14 26 42 11 (by decide +kernel) n75 n11 n67 n73 n79 n91 n107
  have p4663 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 76 → ¬f 79 → ¬f 91 → False):= fun n11 n67 n73 n75 n76 n79 n91 => sideFive 10 2 8 11 14 26 42 (by decide +kernel) n75 n11 n67 n73 n76 n79 n91
  have p4666 : (f 75 → f 76 → f 91 → f 92 → False):= square 75 76 91 92 (by unfold near; decide)
  have p4672 : (f 68 → f 74 → f 75 → f 76 → False):= fun t68 t74 t75 t76 => upper 76 68 74 75 (by decide) t76 t68 t74 t75
  have p4673 : (f 74 → f 75 → f 76 → f 92 → False):= fun t74 t75 t76 t92 => upper 76 74 75 92 (by decide) t76 t74 t75 t92
  have p4675 : (f 12 → f 74 → f 75 → f 76 → False):= fun t12 t74 t75 t76 => upper 76 12 74 75 (by decide) t76 t12 t74 t75
  have p4684 : (f 12 → f 75 → f 76 → f 92 → False):= fun t12 t75 t76 t92 => upper 76 12 75 92 (by decide) t76 t12 t75 t92
  have p4690 : (f 68 → f 74 → f 76 → f 92 → False):= fun t68 t74 t76 t92 => upper 76 68 74 92 (by decide) t76 t68 t74 t92
  have p4694 : (f 12 → f 74 → f 76 → f 92 → False):= fun t12 t74 t76 t92 => upper 76 12 74 92 (by decide) t76 t12 t74 t92
  have p4706 : (¬f 12 → ¬f 68 → ¬f 74 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n12 n68 n74 n76 n80 n92 n108 => sideFive 11 3 9 15 27 43 10 (by decide +kernel) n76 n12 n68 n74 n80 n92 n108
  have p4707 : (¬f 12 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n12 n68 n75 n76 n80 n92 n108 => sideFive 11 3 10 15 27 43 9 (by decide +kernel) n76 n12 n68 n75 n80 n92 n108
  have p4708 : (¬f 12 → ¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 92 → ¬f 108 → False):= fun n12 n68 n74 n75 n76 n92 n108 => sideFive 11 3 9 10 27 43 15 (by decide +kernel) n76 n12 n68 n74 n75 n92 n108
  have p4709 : (¬f 12 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n12 n74 n75 n76 n80 n92 n108 => sideFive 11 9 10 15 27 43 3 (by decide +kernel) n76 n12 n74 n75 n80 n92 n108
  have p4710 : (¬f 12 → ¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 108 → False):= fun n12 n68 n74 n75 n76 n80 n108 => sideFive 11 3 9 10 15 43 27 (by decide +kernel) n76 n12 n68 n74 n75 n80 n108
  have p4711 : (¬f 12 → ¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → False):= fun n12 n68 n74 n75 n76 n80 n92 => sideFive 11 3 9 10 15 27 43 (by decide +kernel) n76 n12 n68 n74 n75 n80 n92
  have p4712 : (¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n68 n74 n75 n76 n80 n92 n108 => sideSix 11 3 9 10 15 27 43 (by decide +kernel) n76 n68 n74 n75 n80 n92 n108
  have p4729 : (f 78 → f 93 → False):= fun t78 t93 => upper 77 13 78 93 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t93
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
  have p4770 : (f 74 → f 78 → f 94 → False):= fun t74 t78 t94 => upper 78 74 77 94 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t94
  have p4771 : (f 74 → f 78 → f 110 → False):= fun t74 t78 t110 => upper 78 74 77 110 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t110
  have p4774 : (f 70 → f 78 → f 110 → False):= fun t70 t78 t110 => upper 78 70 77 110 (by decide) t78 t70 (alt 12 (by simp) (by decide)) t110
  have p4776 : (f 78 → f 94 → f 110 → False):= fun t78 t94 t110 => upper 78 77 94 110 (by decide) t78 (alt 12 (by simp) (by decide)) t94 t110
  have p4825 : (f 75 → f 79 → f 95 → False):= fun t75 t79 t95 => upper 79 75 77 95 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t95
  have p4826 : (f 75 → f 79 → f 111 → False):= fun t75 t79 t111 => upper 79 75 77 111 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t111
  have p4828 : (f 71 → f 79 → f 95 → False):= fun t71 t79 t95 => upper 79 71 77 95 (by decide) t79 t71 (alt 12 (by simp) (by decide)) t95
  have p4829 : (f 71 → f 79 → f 111 → False):= fun t71 t79 t111 => upper 79 71 77 111 (by decide) t79 t71 (alt 12 (by simp) (by decide)) t111
  have p4831 : (f 79 → f 95 → f 111 → False):= fun t79 t95 t111 => upper 79 77 95 111 (by decide) t79 (alt 12 (by simp) (by decide)) t95 t111
  have p4859 : (f 76 → f 79 → f 80 → False):= fun t76 t79 t80 => upper 80 72 76 79 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t79
  have p4863 : (f 79 → f 80 → f 96 → False):= fun t79 t80 t96 => upper 80 72 79 96 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t96
  have p4864 : (f 79 → f 80 → f 112 → False):= fun t79 t80 t112 => upper 80 72 79 112 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t112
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
  have p5080 : (¬f 20 → ¬f 68 → ¬f 82 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False):= fun n20 n68 n82 n84 n88 n92 n116 => sideFive 19 3 17 23 27 51 18 (by decide +kernel) n84 n20 n68 n82 n88 n92 n116
  have p5081 : (¬f 20 → ¬f 68 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False):= fun n20 n68 n83 n84 n88 n92 n116 => sideFive 19 3 18 23 27 51 17 (by decide +kernel) n84 n20 n68 n83 n88 n92 n116
  have p5082 : (¬f 20 → ¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 92 → ¬f 116 → False):= fun n20 n68 n82 n83 n84 n92 n116 => sideFive 19 3 17 18 27 51 23 (by decide +kernel) n84 n20 n68 n82 n83 n92 n116
  have p5091 : (f 85 → f 86 → f 87 → f 93 → False):= fun t85 t86 t87 t93 => upper 85 86 87 93 (by decide) t85 t86 t87 t93
  have p5094 : (f 21 → f 85 → f 86 → f 87 → False):= fun t21 t85 t86 t87 => upper 85 21 86 87 (by decide) t85 t21 t86 t87
  have p5101 : (f 21 → f 85 → f 86 → f 93 → False):= fun t21 t85 t86 t93 => upper 85 21 86 93 (by decide) t85 t21 t86 t93
  have p5111 : (f 21 → f 85 → f 87 → f 93 → False):= fun t21 t85 t87 t93 => upper 85 21 87 93 (by decide) t85 t21 t87 t93
  have p5148 : (f 85 → f 86 → f 94 → f 118 → False):= fun t85 t86 t94 t118 => upper 86 85 94 118 (by decide) t86 t85 t94 t118
  have p5152 : (f 22 → f 85 → f 86 → f 118 → False):= fun t22 t85 t86 t118 => upper 86 22 85 118 (by decide) t86 t22 t85 t118
  have p5164 : (f 82 → f 86 → f 94 → f 118 → False):= fun t82 t86 t94 t118 => upper 86 82 94 118 (by decide) t86 t82 t94 t118
  have p5166 : (f 70 → f 82 → f 86 → f 118 → False):= fun t70 t82 t86 t118 => upper 86 70 82 118 (by decide) t86 t70 t82 t118
  have p5169 : (f 70 → f 86 → f 94 → f 118 → False):= fun t70 t86 t94 t118 => upper 86 70 94 118 (by decide) t86 t70 t94 t118
  have p5172 : (f 22 → f 70 → f 86 → f 118 → False):= fun t22 t70 t86 t118 => upper 86 22 70 118 (by decide) t86 t22 t70 t118
  have p5173 : (¬f 22 → ¬f 70 → ¬f 82 → f 86 → ¬f 88 → ¬f 94 → ¬f 118 → False):= fun n22 n70 n82 n86 n88 n94 n118 => sideFive 21 5 17 23 29 53 20 (by decide +kernel) n86 n22 n70 n82 n88 n94 n118
  have p5174 : (¬f 22 → ¬f 70 → ¬f 82 → ¬f 85 → f 86 → ¬f 94 → ¬f 118 → False):= fun n22 n70 n82 n85 n86 n94 n118 => sideFive 21 5 17 20 29 53 23 (by decide +kernel) n86 n22 n70 n82 n85 n94 n118
  have p5175 : (¬f 22 → ¬f 70 → ¬f 85 → f 86 → ¬f 88 → ¬f 94 → ¬f 118 → False):= fun n22 n70 n85 n86 n88 n94 n118 => sideFive 21 5 20 23 29 53 17 (by decide +kernel) n86 n22 n70 n85 n88 n94 n118
  have p5176 : (¬f 22 → ¬f 70 → ¬f 82 → ¬f 85 → f 86 → ¬f 88 → ¬f 118 → False):= fun n22 n70 n82 n85 n86 n88 n118 => sideFive 21 5 17 20 23 53 29 (by decide +kernel) n86 n22 n70 n82 n85 n88 n118
  have p5177 : (¬f 22 → ¬f 82 → ¬f 85 → f 86 → ¬f 88 → ¬f 94 → ¬f 118 → False):= fun n22 n82 n85 n86 n88 n94 n118 => sideFive 21 17 20 23 29 53 5 (by decide +kernel) n86 n22 n82 n85 n88 n94 n118
  have p5178 : (¬f 22 → ¬f 70 → ¬f 82 → ¬f 85 → f 86 → ¬f 88 → ¬f 94 → False):= fun n22 n70 n82 n85 n86 n88 n94 => sideFive 21 5 17 20 23 29 53 (by decide +kernel) n86 n22 n70 n82 n85 n88 n94
  have p5179 : (¬f 70 → ¬f 82 → ¬f 85 → f 86 → ¬f 88 → ¬f 94 → ¬f 118 → False):= fun n70 n82 n85 n86 n88 n94 n118 => sideSix 21 5 17 20 23 29 53 (by decide +kernel) n86 n70 n82 n85 n88 n94 n118
  have p5203 : (f 85 → f 87 → f 95 → f 119 → False):= fun t85 t87 t95 t119 => upper 87 85 95 119 (by decide) t87 t85 t95 t119
  have p5204 : (f 23 → f 85 → f 87 → f 95 → False):= fun t23 t85 t87 t95 => upper 87 23 85 95 (by decide) t87 t23 t85 t95
  have p5209 : (f 83 → f 87 → f 95 → f 119 → False):= fun t83 t87 t95 t119 => upper 87 83 95 119 (by decide) t87 t83 t95 t119
  have p5211 : (f 71 → f 83 → f 87 → f 119 → False):= fun t71 t83 t87 t119 => upper 87 71 83 119 (by decide) t87 t71 t83 t119
  have p5214 : (f 71 → f 87 → f 95 → f 119 → False):= fun t71 t87 t95 t119 => upper 87 71 95 119 (by decide) t87 t71 t95 t119
  have p5216 : (f 23 → f 87 → f 95 → f 119 → False):= fun t23 t87 t95 t119 => upper 87 23 95 119 (by decide) t87 t23 t95 t119
  have p5219 : (¬f 23 → ¬f 71 → ¬f 83 → f 87 → ¬f 88 → ¬f 95 → ¬f 119 → False):= fun n23 n71 n83 n87 n88 n95 n119 => sideFive 22 6 18 23 30 54 20 (by decide +kernel) n87 n23 n71 n83 n88 n95 n119
  have p5220 : (¬f 23 → ¬f 71 → ¬f 85 → f 87 → ¬f 88 → ¬f 95 → ¬f 119 → False):= fun n23 n71 n85 n87 n88 n95 n119 => sideFive 22 6 20 23 30 54 18 (by decide +kernel) n87 n23 n71 n85 n88 n95 n119
  have p5221 : (¬f 23 → ¬f 71 → ¬f 83 → ¬f 85 → f 87 → ¬f 88 → ¬f 119 → False):= fun n23 n71 n83 n85 n87 n88 n119 => sideFive 22 6 18 20 23 54 30 (by decide +kernel) n87 n23 n71 n83 n85 n88 n119
  have p5222 : (¬f 23 → ¬f 83 → ¬f 85 → f 87 → ¬f 88 → ¬f 95 → ¬f 119 → False):= fun n23 n83 n85 n87 n88 n95 n119 => sideFive 22 18 20 23 30 54 6 (by decide +kernel) n87 n23 n83 n85 n88 n95 n119
  have p5223 : (¬f 23 → ¬f 71 → ¬f 83 → ¬f 85 → f 87 → ¬f 88 → ¬f 95 → False):= fun n23 n71 n83 n85 n87 n88 n95 => sideFive 22 6 18 20 23 30 54 (by decide +kernel) n87 n23 n71 n83 n85 n88 n95
  have p5224 : (¬f 71 → ¬f 83 → ¬f 85 → f 87 → ¬f 88 → ¬f 95 → ¬f 119 → False):= fun n71 n83 n85 n87 n88 n95 n119 => sideSix 22 6 18 20 23 30 54 (by decide +kernel) n87 n71 n83 n85 n88 n95 n119
  have p5234 : (f 84 → f 87 → f 88 → False):= fun t84 t87 t88 => upper 88 72 84 87 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t87
  have p5237 : (f 87 → f 88 → f 96 → False):= fun t87 t88 t96 => upper 88 72 87 96 (by decide) t88 (alt 7 (by simp) (by decide)) t87 t96
  have p5240 : (f 87 → f 88 → f 120 → False):= fun t87 t88 t120 => upper 88 72 87 120 (by decide) t88 (alt 7 (by simp) (by decide)) t87 t120
  have p5247 : (f 86 → f 88 → f 96 → False):= fun t86 t88 t96 => upper 88 72 86 96 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t96
  have p5250 : (f 86 → f 88 → f 120 → False):= fun t86 t88 t120 => upper 88 72 86 120 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t120
  have p5253 : (f 84 → f 88 → f 96 → False):= fun t84 t88 t96 => upper 88 72 84 96 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t96
  have p5256 : (f 84 → f 88 → f 120 → False):= fun t84 t88 t120 => upper 88 72 84 120 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t120
  have p5259 : (f 88 → f 96 → f 120 → False):= fun t88 t96 t120 => upper 88 72 96 120 (by decide) t88 (alt 7 (by simp) (by decide)) t96 t120
  have p5306 : (¬f 25 → ¬f 73 → ¬f 81 → f 89 → ¬f 91 → ¬f 93 → ¬f 121 → False):= fun n25 n73 n81 n89 n91 n93 n121 => sideFive 24 8 16 26 28 56 25 (by decide +kernel) n89 n25 n73 n81 n91 n93 n121
  have p5307 : (¬f 25 → ¬f 73 → ¬f 81 → f 89 → ¬f 90 → ¬f 93 → ¬f 121 → False):= fun n25 n73 n81 n89 n90 n93 n121 => sideFive 24 8 16 25 28 56 26 (by decide +kernel) n89 n25 n73 n81 n90 n93 n121
  have p5312 : (¬f 73 → ¬f 81 → f 89 → ¬f 90 → ¬f 91 → ¬f 93 → ¬f 121 → False):= fun n73 n81 n89 n90 n91 n93 n121 => sideSix 24 8 16 25 26 28 56 (by decide +kernel) n89 n73 n81 n90 n91 n93 n121
  have p5347 : (f 74 → f 90 → f 94 → f 122 → False):= fun t74 t90 t94 t122 => upper 90 74 94 122 (by decide) t90 t74 t94 t122
  have p5350 : (f 74 → f 82 → f 90 → f 122 → False):= fun t74 t82 t90 t122 => upper 90 74 82 122 (by decide) t90 t74 t82 t122
  have p5358 : (¬f 26 → ¬f 82 → ¬f 89 → f 90 → ¬f 92 → ¬f 94 → ¬f 122 → False):= fun n26 n82 n89 n90 n92 n94 n122 => sideFive 25 17 24 27 29 57 9 (by decide +kernel) n90 n26 n82 n89 n92 n94 n122
  have p5359 : (¬f 26 → ¬f 74 → ¬f 82 → ¬f 89 → f 90 → ¬f 92 → ¬f 94 → False):= fun n26 n74 n82 n89 n90 n92 n94 => sideFive 25 9 17 24 27 29 57 (by decide +kernel) n90 n26 n74 n82 n89 n92 n94
  have p5377 : (f 27 → f 75 → f 91 → f 92 → False):= fun t27 t75 t91 t92 => upper 91 27 75 92 (by decide) t91 t27 t75 t92
  have p5384 : (f 83 → f 89 → f 91 → f 123 → False):= fun t83 t89 t91 t123 => upper 91 83 89 123 (by decide) t91 t83 t89 t123
  have p5386 : (f 75 → f 89 → f 91 → f 123 → False):= fun t75 t89 t91 t123 => upper 91 75 89 123 (by decide) t91 t75 t89 t123
  have p5389 : (f 75 → f 83 → f 91 → f 95 → False):= fun t75 t83 t91 t95 => upper 91 75 83 95 (by decide) t91 t75 t83 t95
  have p5392 : (f 75 → f 91 → f 95 → f 123 → False):= fun t75 t91 t95 t123 => upper 91 75 95 123 (by decide) t91 t75 t95 t123
  have p5393 : (f 27 → f 75 → f 91 → f 95 → False):= fun t27 t75 t91 t95 => upper 91 27 75 95 (by decide) t91 t27 t75 t95
  have p5394 : (f 27 → f 91 → f 95 → f 123 → False):= fun t27 t91 t95 t123 => upper 91 27 95 123 (by decide) t91 t27 t95 t123
  have p5395 : (f 75 → f 83 → f 91 → f 123 → False):= fun t75 t83 t91 t123 => upper 91 75 83 123 (by decide) t91 t75 t83 t123
  have p5396 : (f 27 → f 75 → f 83 → f 91 → False):= fun t27 t75 t83 t91 => upper 91 27 75 83 (by decide) t91 t27 t75 t83
  have p5398 : (f 27 → f 75 → f 91 → f 123 → False):= fun t27 t75 t91 t123 => upper 91 27 75 123 (by decide) t91 t27 t75 t123
  have p5403 : (¬f 27 → ¬f 83 → ¬f 89 → f 91 → ¬f 92 → ¬f 95 → ¬f 123 → False):= fun n27 n83 n89 n91 n92 n95 n123 => sideFive 26 18 24 27 30 58 10 (by decide +kernel) n91 n27 n83 n89 n92 n95 n123
  have p5404 : (¬f 27 → ¬f 75 → ¬f 83 → ¬f 89 → f 91 → ¬f 92 → ¬f 95 → False):= fun n27 n75 n83 n89 n91 n92 n95 => sideFive 26 10 18 24 27 30 58 (by decide +kernel) n91 n27 n75 n83 n89 n92 n95
  have p5412 : (f 90 → f 91 → f 92 → f 124 → False):= fun t90 t91 t92 t124 => upper 92 90 91 124 (by decide) t92 t90 t91 t124
  have p5415 : (f 76 → f 91 → f 92 → f 96 → False):= fun t76 t91 t92 t96 => upper 92 76 91 96 (by decide) t92 t76 t91 t96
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
  have p5440 : (f 76 → f 84 → f 92 → f 124 → False):= fun t76 t84 t92 t124 => upper 92 76 84 124 (by decide) t92 t76 t84 t124
  have p5443 : (f 28 → f 76 → f 92 → f 124 → False):= fun t28 t76 t92 t124 => upper 92 28 76 124 (by decide) t92 t28 t76 t124
  have p5449 : (¬f 28 → ¬f 76 → ¬f 84 → ¬f 90 → ¬f 91 → f 92 → ¬f 96 → False):= fun n28 n76 n84 n90 n91 n92 n96 => sideFive 27 11 19 25 26 31 59 (by decide +kernel) n92 n28 n76 n84 n90 n91 n96
  have p5454 : (f 93 → f 94 → f 95 → False):= fun t93 t94 t95 => upper 93 77 94 95 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t95
  have p5458 : (f 89 → f 93 → f 94 → False):= fun t89 t93 t94 => upper 93 77 89 94 (by decide) t93 (alt 12 (by simp) (by decide)) t89 t94
  have p5461 : (f 85 → f 93 → f 94 → False):= fun t85 t93 t94 => upper 93 77 85 94 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t94
  have p5464 : (f 93 → f 94 → f 125 → False):= fun t93 t94 t125 => upper 93 77 94 125 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t125
  have p5468 : (f 89 → f 93 → f 95 → False):= fun t89 t93 t95 => upper 93 77 89 95 (by decide) t93 (alt 12 (by simp) (by decide)) t89 t95
  have p5471 : (f 85 → f 93 → f 95 → False):= fun t85 t93 t95 => upper 93 77 85 95 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t95
  have p5474 : (f 93 → f 95 → f 125 → False):= fun t93 t95 t125 => upper 93 77 95 125 (by decide) t93 (alt 12 (by simp) (by decide)) t95 t125
  have p5477 : (f 85 → f 89 → f 93 → False):= fun t85 t89 t93 => upper 93 77 85 89 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t89
  have p5480 : (f 89 → f 93 → f 125 → False):= fun t89 t93 t125 => upper 93 77 89 125 (by decide) t93 (alt 12 (by simp) (by decide)) t89 t125
  have p5497 : (f 90 → f 93 → f 94 → f 96 → False):= fun t90 t93 t94 t96 => upper 94 90 93 96 (by decide) t94 t90 t93 t96
  have p5498 : (f 86 → f 93 → f 94 → f 96 → False):= fun t86 t93 t94 t96 => upper 94 86 93 96 (by decide) t94 t86 t93 t96
  have p5500 : (f 93 → f 94 → f 96 → f 126 → False):= fun t93 t94 t96 t126 => upper 94 93 96 126 (by decide) t94 t93 t96 t126
  have p5501 : (f 30 → f 93 → f 94 → f 96 → False):= fun t30 t93 t94 t96 => upper 94 30 93 96 (by decide) t94 t30 t93 t96
  have p5502 : (f 86 → f 90 → f 93 → f 94 → False):= fun t86 t90 t93 t94 => upper 94 86 90 93 (by decide) t94 t86 t90 t93
  have p5507 : (f 86 → f 93 → f 94 → f 126 → False):= fun t86 t93 t94 t126 => upper 94 86 93 126 (by decide) t94 t86 t93 t126
  have p5511 : (f 30 → f 93 → f 94 → f 126 → False):= fun t30 t93 t94 t126 => upper 94 30 93 126 (by decide) t94 t30 t93 t126
  have p5512 : (f 86 → f 90 → f 94 → f 96 → False):= fun t86 t90 t94 t96 => upper 94 86 90 96 (by decide) t94 t86 t90 t96
  have p5513 : (f 78 → f 90 → f 94 → f 96 → False):= fun t78 t90 t94 t96 => upper 94 78 90 96 (by decide) t94 t78 t90 t96
  have p5514 : (f 90 → f 94 → f 96 → f 126 → False):= fun t90 t94 t96 t126 => upper 94 90 96 126 (by decide) t94 t90 t96 t126
  have p5515 : (f 30 → f 90 → f 94 → f 96 → False):= fun t30 t90 t94 t96 => upper 94 30 90 96 (by decide) t94 t30 t90 t96
  have p5517 : (f 86 → f 94 → f 96 → f 126 → False):= fun t86 t94 t96 t126 => upper 94 86 96 126 (by decide) t94 t86 t96 t126
  have p5518 : (f 30 → f 86 → f 94 → f 96 → False):= fun t30 t86 t94 t96 => upper 94 30 86 96 (by decide) t94 t30 t86 t96
  have p5519 : (f 78 → f 94 → f 96 → f 126 → False):= fun t78 t94 t96 t126 => upper 94 78 96 126 (by decide) t94 t78 t96 t126
  have p5521 : (f 30 → f 94 → f 96 → f 126 → False):= fun t30 t94 t96 t126 => upper 94 30 96 126 (by decide) t94 t30 t96 t126
  have p5533 : (¬f 30 → ¬f 78 → ¬f 86 → ¬f 90 → ¬f 93 → f 94 → ¬f 126 → False):= fun n30 n78 n86 n90 n93 n94 n126 => sideFive 29 13 21 25 28 61 31 (by decide +kernel) n94 n30 n78 n86 n90 n93 n126
  have p5535 : (¬f 30 → ¬f 78 → ¬f 90 → ¬f 93 → f 94 → ¬f 96 → ¬f 126 → False):= fun n30 n78 n90 n93 n94 n96 n126 => sideFive 29 13 25 28 31 61 21 (by decide +kernel) n94 n30 n78 n90 n93 n96 n126
  have p5540 : (f 91 → f 93 → f 95 → f 96 → False):= fun t91 t93 t95 t96 => upper 95 91 93 96 (by decide) t95 t91 t93 t96
  have p5541 : (f 87 → f 93 → f 95 → f 96 → False):= fun t87 t93 t95 t96 => upper 95 87 93 96 (by decide) t95 t87 t93 t96
  have p5543 : (f 93 → f 95 → f 96 → f 127 → False):= fun t93 t95 t96 t127 => upper 95 93 96 127 (by decide) t95 t93 t96 t127
  have p5545 : (f 87 → f 91 → f 95 → f 96 → False):= fun t87 t91 t95 t96 => upper 95 87 91 96 (by decide) t95 t87 t91 t96
  have p5546 : (f 79 → f 91 → f 95 → f 96 → False):= fun t79 t91 t95 t96 => upper 95 79 91 96 (by decide) t95 t79 t91 t96
  have p5547 : (f 91 → f 95 → f 96 → f 127 → False):= fun t91 t95 t96 t127 => upper 95 91 96 127 (by decide) t95 t91 t96 t127
  have p5549 : (f 79 → f 87 → f 95 → f 96 → False):= fun t79 t87 t95 t96 => upper 95 79 87 96 (by decide) t95 t79 t87 t96
  have p5551 : (f 31 → f 87 → f 95 → f 96 → False):= fun t31 t87 t95 t96 => upper 95 31 87 96 (by decide) t95 t31 t87 t96
  have p5552 : (f 79 → f 95 → f 96 → f 127 → False):= fun t79 t95 t96 t127 => upper 95 79 96 127 (by decide) t95 t79 t96 t127
  have p5553 : (f 31 → f 79 → f 95 → f 96 → False):= fun t31 t79 t95 t96 => upper 95 31 79 96 (by decide) t95 t31 t79 t96
  have p5555 : (f 87 → f 91 → f 93 → f 95 → False):= fun t87 t91 t93 t95 => upper 95 87 91 93 (by decide) t95 t87 t91 t93
  have p5557 : (f 91 → f 93 → f 95 → f 127 → False):= fun t91 t93 t95 t127 => upper 95 91 93 127 (by decide) t95 t91 t93 t127
  have p5560 : (f 87 → f 93 → f 95 → f 127 → False):= fun t87 t93 t95 t127 => upper 95 87 93 127 (by decide) t95 t87 t93 t127
  have p5575 : (¬f 31 → ¬f 79 → ¬f 87 → ¬f 91 → ¬f 93 → f 95 → ¬f 127 → False):= fun n31 n79 n87 n91 n93 n95 n127 => sideFive 30 14 22 26 28 62 31 (by decide +kernel) n95 n31 n79 n87 n91 n93 n127
  have p5578 : (¬f 31 → ¬f 79 → ¬f 91 → ¬f 93 → f 95 → ¬f 96 → ¬f 127 → False):= fun n31 n79 n91 n93 n95 n96 n127 => sideFive 30 14 26 28 31 62 22 (by decide +kernel) n95 n31 n79 n91 n93 n96 n127
  have p5587 : (f 32 → f 94 → f 95 → f 96 → False):= fun t32 t94 t95 t96 => upper 96 32 94 95 (by decide) t96 t32 t94 t95
  have p5618 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → f 96 → ¬f 128 → False):= fun n32 n80 n88 n92 n94 n96 n128 => sideFive 31 15 23 27 29 63 30 (by decide +kernel) n96 n32 n80 n88 n92 n94 n128
  have p5619 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 95 → f 96 → ¬f 128 → False):= fun n32 n80 n88 n92 n95 n96 n128 => sideFive 31 15 23 27 30 63 29 (by decide +kernel) n96 n32 n80 n88 n92 n95 n128
  have p5621 : (¬f 32 → ¬f 80 → ¬f 92 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False):= fun n32 n80 n92 n94 n95 n96 n128 => sideFive 31 15 27 29 30 63 23 (by decide +kernel) n96 n32 n80 n92 n94 n95 n128
  have p5622 : (¬f 32 → ¬f 88 → ¬f 92 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False):= fun n32 n88 n92 n94 n95 n96 n128 => sideFive 31 23 27 29 30 63 15 (by decide +kernel) n96 n32 n88 n92 n94 n95 n128
  have p5624 : (¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False):= fun n80 n88 n92 n94 n95 n96 n128 => sideSix 31 15 23 27 29 30 63 (by decide +kernel) n96 n80 n88 n92 n94 n95 n128
  have p5637 : (f 97 → f 98 → False):= fun t97 t98 => upper 97 65 98 113 (by decide) t97 (alt 0 (by simp) (by decide)) t98 (alt 48 (by simp) (by decide))
  have p5647 : (f 97 → f 99 → False):= fun t97 t99 => upper 97 65 99 113 (by decide) t97 (alt 0 (by simp) (by decide)) t99 (alt 48 (by simp) (by decide))
  have p5653 : (f 97 → f 101 → False):= fun t97 t101 => upper 97 65 101 113 (by decide) t97 (alt 0 (by simp) (by decide)) t101 (alt 48 (by simp) (by decide))
  have p5656 : (f 97 → f 105 → False):= fun t97 t105 => upper 97 65 105 113 (by decide) t97 (alt 0 (by simp) (by decide)) t105 (alt 48 (by simp) (by decide))
  have p5659 : (f 33 → f 97 → False):= fun t33 t97 => upper 97 33 65 113 (by decide) t97 t33 (alt 0 (by simp) (by decide)) (alt 48 (by simp) (by decide))
  have p5810 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 108 → ¬f 116 → False):= fun n36 n68 n98 n99 n100 n108 n116 => sideFive 35 3 33 34 43 51 39 (by decide +kernel) n100 n36 n68 n98 n99 n108 n116
  have p5811 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 116 → False):= fun n36 n68 n98 n99 n100 n104 n116 => sideFive 35 3 33 34 39 51 43 (by decide +kernel) n100 n36 n68 n98 n99 n104 n116
  have p5812 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → False):= fun n36 n68 n98 n99 n100 n104 n108 => sideFive 35 3 33 34 39 43 51 (by decide +kernel) n100 n36 n68 n98 n99 n104 n108
  have p5813 : (¬f 36 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False):= fun n36 n98 n99 n100 n104 n108 n116 => sideFive 35 33 34 39 43 51 3 (by decide +kernel) n100 n36 n98 n99 n104 n108 n116
  have p5814 : (¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False):= fun n68 n98 n99 n100 n104 n108 n116 => sideSix 35 3 33 34 39 43 51 (by decide +kernel) n100 n68 n98 n99 n104 n108 n116
  have p5817 : (f 100 → f 108 → f 116 → f 124 → False):= square 100 108 116 124 (by unfold near; decide)
  have p5898 : (f 38 → f 102 → f 110 → f 118 → False):= fun t38 t102 t110 t118 => upper 102 38 110 118 (by decide) t102 t38 t110 t118
  have p5902 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 110 → ¬f 118 → False):= fun n38 n70 n98 n101 n102 n110 n118 => sideFive 37 5 33 36 45 53 39 (by decide +kernel) n102 n38 n70 n98 n101 n110 n118
  have p5904 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 118 → False):= fun n38 n70 n98 n101 n102 n104 n118 => sideFive 37 5 33 36 39 53 45 (by decide +kernel) n102 n38 n70 n98 n101 n104 n118
  have p5905 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → False):= fun n38 n70 n98 n101 n102 n104 n110 => sideFive 37 5 33 36 39 45 53 (by decide +kernel) n102 n38 n70 n98 n101 n104 n110
  have p5906 : (¬f 38 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False):= fun n38 n98 n101 n102 n104 n110 n118 => sideFive 37 33 36 39 45 53 5 (by decide +kernel) n102 n38 n98 n101 n104 n110 n118
  have p5910 : (f 102 → f 110 → f 118 → f 126 → False):= square 102 110 118 126 (by unfold near; decide)
  have p5943 : (f 39 → f 103 → f 111 → f 119 → False):= fun t39 t103 t111 t119 => upper 103 39 111 119 (by decide) t103 t39 t111 t119
  have p5949 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 119 → False):= fun n39 n71 n99 n101 n103 n104 n119 => sideFive 38 6 34 36 39 54 46 (by decide +kernel) n103 n39 n71 n99 n101 n104 n119
  have p5950 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → False):= fun n39 n71 n99 n101 n103 n104 n111 => sideFive 38 6 34 36 39 46 54 (by decide +kernel) n103 n39 n71 n99 n101 n104 n111
  have p5951 : (¬f 39 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False):= fun n39 n99 n101 n103 n104 n111 n119 => sideFive 38 34 36 39 46 54 6 (by decide +kernel) n103 n39 n99 n101 n104 n111 n119
  have p5952 : (¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False):= fun n71 n99 n101 n103 n104 n111 n119 => sideSix 38 6 34 36 39 46 54 (by decide +kernel) n103 n71 n99 n101 n104 n111 n119
  have p5954 : (f 103 → f 104 → f 119 → f 120 → False):= square 103 104 119 120 (by unfold near; decide)
  have p5966 : (f 103 → f 104 → f 112 → False):= fun t103 t104 t112 => upper 104 72 103 112 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t112
  have p5968 : (f 103 → f 104 → f 120 → False):= fun t103 t104 t120 => upper 104 72 103 120 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t120
  have p5976 : (f 102 → f 104 → f 112 → False):= fun t102 t104 t112 => upper 104 72 102 112 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t112
  have p5978 : (f 102 → f 104 → f 120 → False):= fun t102 t104 t120 => upper 104 72 102 120 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t120
  have p5982 : (f 100 → f 104 → f 112 → False):= fun t100 t104 t112 => upper 104 72 100 112 (by decide) t104 (alt 7 (by simp) (by decide)) t100 t112
  have p5984 : (f 100 → f 104 → f 120 → False):= fun t100 t104 t120 => upper 104 72 100 120 (by decide) t104 (alt 7 (by simp) (by decide)) t100 t120
  have p5987 : (f 104 → f 112 → f 120 → False):= fun t104 t112 t120 => upper 104 72 112 120 (by decide) t104 (alt 7 (by simp) (by decide)) t112 t120
  have p6069 : (f 74 → f 106 → f 108 → f 122 → False):= fun t74 t106 t108 t122 => upper 106 74 108 122 (by decide) t106 t74 t108 t122
  have p6075 : (f 74 → f 106 → f 110 → f 122 → False):= fun t74 t106 t110 t122 => upper 106 74 110 122 (by decide) t106 t74 t110 t122
  have p6076 : (f 42 → f 106 → f 110 → f 122 → False):= fun t42 t106 t110 t122 => upper 106 42 110 122 (by decide) t106 t42 t110 t122
  have p6077 : (f 42 → f 74 → f 106 → f 110 → False):= fun t42 t74 t106 t110 => upper 106 42 74 110 (by decide) t106 t42 t74 t110
  have p6081 : (f 42 → f 74 → f 106 → f 122 → False):= fun t42 t74 t106 t122 => upper 106 42 74 122 (by decide) t106 t42 t74 t122
  have p6083 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 110 → ¬f 122 → False):= fun n42 n74 n98 n105 n106 n110 n122 => sideFive 41 9 33 40 45 57 43 (by decide +kernel) n106 n42 n74 n98 n105 n110 n122
  have p6084 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 122 → False):= fun n42 n74 n98 n105 n106 n108 n122 => sideFive 41 9 33 40 43 57 45 (by decide +kernel) n106 n42 n74 n98 n105 n108 n122
  have p6086 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → False):= fun n42 n74 n98 n105 n106 n108 n110 => sideFive 41 9 33 40 43 45 57 (by decide +kernel) n106 n42 n74 n98 n105 n108 n110
  have p6087 : (¬f 42 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → ¬f 122 → False):= fun n42 n98 n105 n106 n108 n110 n122 => sideFive 41 33 40 43 45 57 9 (by decide +kernel) n106 n42 n98 n105 n108 n110 n122
  have p6089 : (f 106 → f 108 → f 110 → f 112 → False):= square 106 108 110 112 (by unfold near; decide)
  have p6090 : (f 106 → f 108 → f 122 → f 124 → False):= square 106 108 122 124 (by unfold near; decide)
  have p6091 : (f 106 → f 110 → f 122 → f 126 → False):= square 106 110 122 126 (by unfold near; decide)
  have p6120 : (f 75 → f 107 → f 111 → f 123 → False):= fun t75 t107 t111 t123 => upper 107 75 111 123 (by decide) t107 t75 t111 t123
  have p6129 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 123 → False):= fun n43 n75 n99 n105 n107 n108 n123 => sideFive 42 10 34 40 43 58 46 (by decide +kernel) n107 n43 n75 n99 n105 n108 n123
  have p6131 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → False):= fun n43 n75 n99 n105 n107 n108 n111 => sideFive 42 10 34 40 43 46 58 (by decide +kernel) n107 n43 n75 n99 n105 n108 n111
  have p6132 : (¬f 43 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → ¬f 123 → False):= fun n43 n99 n105 n107 n108 n111 n123 => sideFive 42 34 40 43 46 58 10 (by decide +kernel) n107 n43 n99 n105 n108 n111 n123
  have p6133 : (¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → ¬f 123 → False):= fun n75 n99 n105 n107 n108 n111 n123 => sideSix 42 10 34 40 43 46 58 (by decide +kernel) n107 n75 n99 n105 n108 n111 n123
  have p6136 : (f 107 → f 111 → f 123 → f 127 → False):= square 107 111 123 127 (by unfold near; decide)
  have p6137 : (f 106 → f 107 → f 108 → f 112 → False):= fun t106 t107 t108 t112 => upper 108 106 107 112 (by decide) t108 t106 t107 t112
  have p6138 : (f 100 → f 106 → f 107 → f 108 → False):= fun t100 t106 t107 t108 => upper 108 100 106 107 (by decide) t108 t100 t106 t107
  have p6139 : (f 106 → f 107 → f 108 → f 124 → False):= fun t106 t107 t108 t124 => upper 108 106 107 124 (by decide) t108 t106 t107 t124
  have p6144 : (f 76 → f 107 → f 108 → f 112 → False):= fun t76 t107 t108 t112 => upper 108 76 107 112 (by decide) t108 t76 t107 t112
  have p6146 : (f 100 → f 107 → f 108 → f 124 → False):= fun t100 t107 t108 t124 => upper 108 100 107 124 (by decide) t108 t100 t107 t124
  have p6150 : (f 44 → f 107 → f 108 → f 124 → False):= fun t44 t107 t108 t124 => upper 108 44 107 124 (by decide) t108 t44 t107 t124
  have p6152 : (f 100 → f 106 → f 108 → f 112 → False):= fun t100 t106 t108 t112 => upper 108 100 106 112 (by decide) t108 t100 t106 t112
  have p6153 : (f 106 → f 108 → f 112 → f 124 → False):= fun t106 t108 t112 t124 => upper 108 106 112 124 (by decide) t108 t106 t112 t124
  have p6154 : (f 76 → f 106 → f 108 → f 112 → False):= fun t76 t106 t108 t112 => upper 108 76 106 112 (by decide) t108 t76 t106 t112
  have p6155 : (f 44 → f 106 → f 108 → f 112 → False):= fun t44 t106 t108 t112 => upper 108 44 106 112 (by decide) t108 t44 t106 t112
  have p6156 : (f 100 → f 106 → f 108 → f 124 → False):= fun t100 t106 t108 t124 => upper 108 100 106 124 (by decide) t108 t100 t106 t124
  have p6157 : (f 76 → f 100 → f 106 → f 108 → False):= fun t76 t100 t106 t108 => upper 108 76 100 106 (by decide) t108 t76 t100 t106
  have p6159 : (f 76 → f 106 → f 108 → f 124 → False):= fun t76 t106 t108 t124 => upper 108 76 106 124 (by decide) t108 t76 t106 t124
  have p6160 : (f 44 → f 106 → f 108 → f 124 → False):= fun t44 t106 t108 t124 => upper 108 44 106 124 (by decide) t108 t44 t106 t124
  have p6161 : (f 44 → f 76 → f 106 → f 108 → False):= fun t44 t76 t106 t108 => upper 108 44 76 106 (by decide) t108 t44 t76 t106
  have p6162 : (f 100 → f 108 → f 112 → f 124 → False):= fun t100 t108 t112 t124 => upper 108 100 112 124 (by decide) t108 t100 t112 t124
  have p6165 : (f 76 → f 108 → f 112 → f 124 → False):= fun t76 t108 t112 t124 => upper 108 76 112 124 (by decide) t108 t76 t112 t124
  have p6166 : (f 44 → f 108 → f 112 → f 124 → False):= fun t44 t108 t112 t124 => upper 108 44 112 124 (by decide) t108 t44 t112 t124
  have p6168 : (f 76 → f 100 → f 108 → f 124 → False):= fun t76 t100 t108 t124 => upper 108 76 100 124 (by decide) t108 t76 t100 t124
  have p6169 : (f 44 → f 100 → f 108 → f 124 → False):= fun t44 t100 t108 t124 => upper 108 44 100 124 (by decide) t108 t44 t100 t124
  have p6170 : (f 44 → f 76 → f 100 → f 108 → False):= fun t44 t76 t100 t108 => upper 108 44 76 100 (by decide) t108 t44 t76 t100
  have p6171 : (f 44 → f 76 → f 108 → f 124 → False):= fun t44 t76 t108 t124 => upper 108 44 76 124 (by decide) t108 t44 t76 t124
  have p6183 : (f 109 → f 110 → f 111 → False):= fun t109 t110 t111 => upper 109 77 110 111 (by decide) t109 (alt 12 (by simp) (by decide)) t110 t111
  have p6202 : (f 109 → f 111 → f 125 → False):= fun t109 t111 t125 => upper 109 77 111 125 (by decide) t109 (alt 12 (by simp) (by decide)) t111 t125
  have p6220 : (¬f 45 → ¬f 101 → ¬f 105 → f 109 → ¬f 110 → ¬f 111 → ¬f 125 → False):= fun n45 n101 n105 n109 n110 n111 n125 => sideFive 44 36 40 45 46 60 12 (by decide +kernel) n109 n45 n101 n105 n110 n111 n125
  have p6225 : (f 106 → f 109 → f 110 → f 112 → False):= fun t106 t109 t110 t112 => upper 110 106 109 112 (by decide) t110 t106 t109 t112
  have p6227 : (f 109 → f 110 → f 112 → f 126 → False):= fun t109 t110 t112 t126 => upper 110 109 112 126 (by decide) t110 t109 t112 t126
  have p6230 : (f 102 → f 106 → f 109 → f 110 → False):= fun t102 t106 t109 t110 => upper 110 102 106 109 (by decide) t110 t102 t106 t109
  have p6231 : (f 106 → f 109 → f 110 → f 126 → False):= fun t106 t109 t110 t126 => upper 110 106 109 126 (by decide) t110 t106 t109 t126
  have p6240 : (f 102 → f 106 → f 110 → f 112 → False):= fun t102 t106 t110 t112 => upper 110 102 106 112 (by decide) t110 t102 t106 t112
  have p6241 : (f 106 → f 110 → f 112 → f 126 → False):= fun t106 t110 t112 t126 => upper 110 106 112 126 (by decide) t110 t106 t112 t126
  have p6242 : (f 78 → f 106 → f 110 → f 112 → False):= fun t78 t106 t110 t112 => upper 110 78 106 112 (by decide) t110 t78 t106 t112
  have p6243 : (f 46 → f 106 → f 110 → f 112 → False):= fun t46 t106 t110 t112 => upper 110 46 106 112 (by decide) t110 t46 t106 t112
  have p6244 : (f 102 → f 110 → f 112 → f 126 → False):= fun t102 t110 t112 t126 => upper 110 102 112 126 (by decide) t110 t102 t112 t126
  have p6245 : (f 78 → f 102 → f 110 → f 112 → False):= fun t78 t102 t110 t112 => upper 110 78 102 112 (by decide) t110 t78 t102 t112
  have p6246 : (f 46 → f 102 → f 110 → f 112 → False):= fun t46 t102 t110 t112 => upper 110 46 102 112 (by decide) t110 t46 t102 t112
  have p6247 : (f 78 → f 110 → f 112 → f 126 → False):= fun t78 t110 t112 t126 => upper 110 78 112 126 (by decide) t110 t78 t112 t126
  have p6248 : (f 46 → f 110 → f 112 → f 126 → False):= fun t46 t110 t112 t126 => upper 110 46 112 126 (by decide) t110 t46 t112 t126
  have p6252 : (f 46 → f 102 → f 106 → f 110 → False):= fun t46 t102 t106 t110 => upper 110 46 102 106 (by decide) t110 t46 t102 t106
  have p6253 : (f 78 → f 106 → f 110 → f 126 → False):= fun t78 t106 t110 t126 => upper 110 78 106 126 (by decide) t110 t78 t106 t126
  have p6254 : (f 46 → f 106 → f 110 → f 126 → False):= fun t46 t106 t110 t126 => upper 110 46 106 126 (by decide) t110 t46 t106 t126
  have p6257 : (f 46 → f 102 → f 110 → f 126 → False):= fun t46 t102 t110 t126 => upper 110 46 102 126 (by decide) t110 t46 t102 t126
  have p6268 : (f 107 → f 109 → f 111 → f 112 → False):= fun t107 t109 t111 t112 => upper 111 107 109 112 (by decide) t111 t107 t109 t112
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
  have p6282 : (f 47 → f 79 → f 111 → f 112 → False):= fun t47 t79 t111 t112 => upper 111 47 79 112 (by decide) t111 t47 t79 t112
  have p6283 : (f 103 → f 107 → f 109 → f 111 → False):= fun t103 t107 t109 t111 => upper 111 103 107 109 (by decide) t111 t103 t107 t109
  have p6284 : (f 107 → f 109 → f 111 → f 127 → False):= fun t107 t109 t111 t127 => upper 111 107 109 127 (by decide) t111 t107 t109 t127
  have p6297 : (f 47 → f 107 → f 111 → f 127 → False):= fun t47 t107 t111 t127 => upper 111 47 107 127 (by decide) t111 t47 t107 t127
  have p6303 : (¬f 47 → ¬f 79 → ¬f 103 → ¬f 107 → ¬f 109 → f 111 → ¬f 127 → False):= fun n47 n79 n103 n107 n109 n111 n127 => sideFive 46 14 38 42 44 62 47 (by decide +kernel) n111 n47 n79 n103 n107 n109 n127
  have p6312 : (f 104 → f 110 → f 111 → f 112 → False):= fun t104 t110 t111 t112 => upper 112 104 110 111 (by decide) t112 t104 t110 t111
  have p6313 : (f 110 → f 111 → f 112 → f 128 → False):= fun t110 t111 t112 t128 => upper 112 110 111 128 (by decide) t112 t110 t111 t128
  have p6314 : (f 80 → f 110 → f 111 → f 112 → False):= fun t80 t110 t111 t112 => upper 112 80 110 111 (by decide) t112 t80 t110 t111
  have p6315 : (f 48 → f 110 → f 111 → f 112 → False):= fun t48 t110 t111 t112 => upper 112 48 110 111 (by decide) t112 t48 t110 t111
  have p6333 : (f 80 → f 110 → f 112 → f 128 → False):= fun t80 t110 t112 t128 => upper 112 80 110 128 (by decide) t112 t80 t110 t128
  have p6346 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → f 112 → ¬f 128 → False):= fun n48 n80 n104 n108 n110 n112 n128 => sideFive 47 15 39 43 45 63 46 (by decide +kernel) n112 n48 n80 n104 n108 n110 n128
  have p6347 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 111 → f 112 → ¬f 128 → False):= fun n48 n80 n104 n108 n111 n112 n128 => sideFive 47 15 39 43 46 63 45 (by decide +kernel) n112 n48 n80 n104 n108 n111 n128
  have p6349 : (¬f 48 → ¬f 80 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False):= fun n48 n80 n108 n110 n111 n112 n128 => sideFive 47 15 43 45 46 63 39 (by decide +kernel) n112 n48 n80 n108 n110 n111 n128
  have p6351 : (¬f 48 → ¬f 104 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False):= fun n48 n104 n108 n110 n111 n112 n128 => sideFive 47 39 43 45 46 63 15 (by decide +kernel) n112 n48 n104 n108 n110 n111 n128
  have p6352 : (¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False):= fun n80 n104 n108 n110 n111 n112 n128 => sideSix 47 15 39 43 45 46 63 (by decide +kernel) n112 n80 n104 n108 n110 n111 n128
  have p6366 : (f 97 → f 114 → False):= fun t97 t114 => upper 113 49 97 114 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t114
  have p6376 : (f 97 → f 115 → False):= fun t97 t115 => upper 113 49 97 115 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t115
  have p6382 : (f 97 → f 117 → False):= fun t97 t117 => upper 113 49 97 117 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t117
  have p6385 : (f 97 → f 121 → False):= fun t97 t121 => upper 113 49 97 121 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t121
  have p6516 : (f 100 → f 116 → f 120 → f 124 → False):= fun t100 t116 t120 t124 => upper 116 100 120 124 (by decide) t116 t100 t120 t124
  have p6517 : (f 84 → f 116 → f 120 → f 124 → False):= fun t84 t116 t120 t124 => upper 116 84 120 124 (by decide) t116 t84 t120 t124
  have p6518 : (f 52 → f 116 → f 120 → f 124 → False):= fun t52 t116 t120 t124 => upper 116 52 120 124 (by decide) t116 t52 t120 t124
  have p6519 : (f 84 → f 100 → f 116 → f 120 → False):= fun t84 t100 t116 t120 => upper 116 84 100 120 (by decide) t116 t84 t100 t120
  have p6521 : (f 52 → f 84 → f 116 → f 120 → False):= fun t52 t84 t116 t120 => upper 116 52 84 120 (by decide) t116 t52 t84 t120
  have p6522 : (f 84 → f 100 → f 116 → f 124 → False):= fun t84 t100 t116 t124 => upper 116 84 100 124 (by decide) t116 t84 t100 t124
  have p6524 : (f 52 → f 84 → f 116 → f 124 → False):= fun t52 t84 t116 t124 => upper 116 52 84 124 (by decide) t116 t52 t84 t124
  have p6533 : (f 116 → f 120 → f 124 → f 128 → False):= square 116 120 124 128 (by unfold near; decide)
  have p6598 : (f 102 → f 118 → f 120 → f 126 → False):= fun t102 t118 t120 t126 => upper 118 102 120 126 (by decide) t118 t102 t120 t126
  have p6599 : (f 86 → f 118 → f 120 → f 126 → False):= fun t86 t118 t120 t126 => upper 118 86 120 126 (by decide) t118 t86 t120 t126
  have p6600 : (f 54 → f 118 → f 120 → f 126 → False):= fun t54 t118 t120 t126 => upper 118 54 120 126 (by decide) t118 t54 t120 t126
  have p6601 : (f 86 → f 102 → f 118 → f 120 → False):= fun t86 t102 t118 t120 => upper 118 86 102 120 (by decide) t118 t86 t102 t120
  have p6602 : (f 54 → f 102 → f 118 → f 120 → False):= fun t54 t102 t118 t120 => upper 118 54 102 120 (by decide) t118 t54 t102 t120
  have p6615 : (¬f 54 → ¬f 86 → ¬f 102 → ¬f 114 → ¬f 117 → f 118 → ¬f 126 → False):= fun n54 n86 n102 n114 n117 n118 n126 => sideFive 53 21 37 49 52 61 55 (by decide +kernel) n118 n54 n86 n102 n114 n117 n126
  have p6632 : (f 87 → f 119 → f 120 → f 127 → False):= fun t87 t119 t120 t127 => upper 119 87 120 127 (by decide) t119 t87 t120 t127
  have p6633 : (f 55 → f 119 → f 120 → f 127 → False):= fun t55 t119 t120 t127 => upper 119 55 120 127 (by decide) t119 t55 t120 t127
  have p6634 : (f 87 → f 103 → f 119 → f 120 → False):= fun t87 t103 t119 t120 => upper 119 87 103 120 (by decide) t119 t87 t103 t120
  have p6636 : (f 55 → f 87 → f 119 → f 120 → False):= fun t55 t87 t119 t120 => upper 119 55 87 120 (by decide) t119 t55 t87 t120
  have p6657 : (¬f 55 → ¬f 87 → ¬f 103 → ¬f 115 → ¬f 117 → f 119 → ¬f 127 → False):= fun n55 n87 n103 n115 n117 n119 n127 => sideFive 54 22 38 50 52 62 55 (by decide +kernel) n119 n55 n87 n103 n115 n117 n127
  have p6664 : (f 119 → f 120 → f 127 → f 128 → False):= square 119 120 127 128 (by unfold near; decide)
  have p6665 : (f 116 → f 118 → f 119 → f 120 → False):= fun t116 t118 t119 t120 => upper 120 116 118 119 (by decide) t120 t116 t118 t119
  have p6671 : (f 104 → f 116 → f 119 → f 120 → False):= fun t104 t116 t119 t120 => upper 120 104 116 119 (by decide) t120 t104 t116 t119
  have p6673 : (f 56 → f 116 → f 119 → f 120 → False):= fun t56 t116 t119 t120 => upper 120 56 116 119 (by decide) t120 t56 t116 t119
  have p6683 : (f 56 → f 116 → f 118 → f 120 → False):= fun t56 t116 t118 t120 => upper 120 56 116 118 (by decide) t120 t56 t116 t118
  have p6695 : (f 56 → f 88 → f 116 → f 120 → False):= fun t56 t88 t116 t120 => upper 120 56 88 116 (by decide) t120 t56 t88 t116
  have p6700 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 118 → f 120 → ¬f 128 → False):= fun n56 n88 n104 n116 n118 n120 n128 => sideFive 55 23 39 51 53 63 54 (by decide +kernel) n120 n56 n88 n104 n116 n118 n128
  have p6701 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 119 → f 120 → ¬f 128 → False):= fun n56 n88 n104 n116 n119 n120 n128 => sideFive 55 23 39 51 54 63 53 (by decide +kernel) n120 n56 n88 n104 n116 n119 n128
  have p6702 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 118 → ¬f 119 → f 120 → ¬f 128 → False):= fun n56 n88 n104 n118 n119 n120 n128 => sideFive 55 23 39 53 54 63 51 (by decide +kernel) n120 n56 n88 n104 n118 n119 n128
  have p6703 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 118 → ¬f 119 → f 120 → False):= fun n56 n88 n104 n116 n118 n119 n120 => sideFive 55 23 39 51 53 54 63 (by decide +kernel) n120 n56 n88 n104 n116 n118 n119
  have p6704 : (¬f 56 → ¬f 88 → ¬f 116 → ¬f 118 → ¬f 119 → f 120 → ¬f 128 → False):= fun n56 n88 n116 n118 n119 n120 n128 => sideFive 55 23 51 53 54 63 39 (by decide +kernel) n120 n56 n88 n116 n118 n119 n128
  have p6705 : (¬f 56 → ¬f 104 → ¬f 116 → ¬f 118 → ¬f 119 → f 120 → ¬f 128 → False):= fun n56 n104 n116 n118 n119 n120 n128 => sideFive 55 39 51 53 54 63 23 (by decide +kernel) n120 n56 n104 n116 n118 n119 n128
  have p6706 : (¬f 88 → ¬f 104 → ¬f 116 → ¬f 118 → ¬f 119 → f 120 → ¬f 128 → False):= fun n88 n104 n116 n118 n119 n120 n128 => sideSix 55 23 39 51 53 54 63 (by decide +kernel) n120 n88 n104 n116 n118 n119 n128
  have p6768 : (f 106 → f 122 → f 124 → f 126 → False):= fun t106 t122 t124 t126 => upper 122 106 124 126 (by decide) t122 t106 t124 t126
  have p6769 : (f 90 → f 122 → f 124 → f 126 → False):= fun t90 t122 t124 t126 => upper 122 90 124 126 (by decide) t122 t90 t124 t126
  have p6770 : (f 58 → f 122 → f 124 → f 126 → False):= fun t58 t122 t124 t126 => upper 122 58 124 126 (by decide) t122 t58 t124 t126
  have p6774 : (f 90 → f 106 → f 122 → f 124 → False):= fun t90 t106 t122 t124 => upper 122 90 106 124 (by decide) t122 t90 t106 t124
  have p6775 : (f 58 → f 106 → f 122 → f 124 → False):= fun t58 t106 t122 t124 => upper 122 58 106 124 (by decide) t122 t58 t106 t124
  have p6788 : (¬f 58 → ¬f 90 → ¬f 106 → ¬f 114 → ¬f 121 → f 122 → ¬f 126 → False):= fun n58 n90 n106 n114 n121 n122 n126 => sideFive 57 25 41 49 56 61 59 (by decide +kernel) n122 n58 n90 n106 n114 n121 n126
  have p6801 : (f 107 → f 123 → f 124 → f 127 → False):= fun t107 t123 t124 t127 => upper 123 107 124 127 (by decide) t123 t107 t124 t127
  have p6802 : (f 91 → f 123 → f 124 → f 127 → False):= fun t91 t123 t124 t127 => upper 123 91 124 127 (by decide) t123 t91 t124 t127
  have p6803 : (f 59 → f 123 → f 124 → f 127 → False):= fun t59 t123 t124 t127 => upper 123 59 124 127 (by decide) t123 t59 t124 t127
  have p6807 : (f 91 → f 107 → f 123 → f 124 → False):= fun t91 t107 t123 t124 => upper 123 91 107 124 (by decide) t123 t91 t107 t124
  have p6808 : (f 59 → f 107 → f 123 → f 124 → False):= fun t59 t107 t123 t124 => upper 123 59 107 124 (by decide) t123 t59 t107 t124
  have p6809 : (f 59 → f 91 → f 123 → f 124 → False):= fun t59 t91 t123 t124 => upper 123 59 91 124 (by decide) t123 t59 t91 t124
  have p6830 : (¬f 59 → ¬f 91 → ¬f 107 → ¬f 115 → ¬f 121 → f 123 → ¬f 127 → False):= fun n59 n91 n107 n115 n121 n123 n127 => sideFive 58 26 42 50 56 62 59 (by decide +kernel) n123 n59 n91 n107 n115 n121 n127
  have p6838 : (f 122 → f 123 → f 124 → f 128 → False):= fun t122 t123 t124 t128 => upper 124 122 123 128 (by decide) t124 t122 t123 t128
  have p6839 : (f 116 → f 122 → f 123 → f 124 → False):= fun t116 t122 t123 t124 => upper 124 116 122 123 (by decide) t124 t116 t122 t123
  have p6841 : (f 92 → f 122 → f 123 → f 124 → False):= fun t92 t122 t123 t124 => upper 124 92 122 123 (by decide) t124 t92 t122 t123
  have p6848 : (f 92 → f 116 → f 123 → f 124 → False):= fun t92 t116 t123 t124 => upper 124 92 116 123 (by decide) t124 t92 t116 t123
  have p6849 : (f 60 → f 116 → f 123 → f 124 → False):= fun t60 t116 t123 t124 => upper 124 60 116 123 (by decide) t124 t60 t116 t123
  have p6855 : (f 92 → f 122 → f 124 → f 128 → False):= fun t92 t122 t124 t128 => upper 124 92 122 128 (by decide) t124 t92 t122 t128
  have p6858 : (f 92 → f 116 → f 122 → f 124 → False):= fun t92 t116 t122 t124 => upper 124 92 116 122 (by decide) t124 t92 t116 t122
  have p6859 : (f 60 → f 116 → f 122 → f 124 → False):= fun t60 t116 t122 t124 => upper 124 60 116 122 (by decide) t124 t60 t116 t122
  have p6866 : (f 92 → f 108 → f 124 → f 128 → False):= fun t92 t108 t124 t128 => upper 124 92 108 128 (by decide) t124 t92 t108 t128
  have p6873 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n116 n122 n124 n128 => sideFive 59 27 43 51 57 63 58 (by decide +kernel) n124 n60 n92 n108 n116 n122 n128
  have p6874 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n116 n123 n124 n128 => sideFive 59 27 43 51 58 63 57 (by decide +kernel) n124 n60 n92 n108 n116 n123 n128
  have p6876 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n122 n123 n124 n128 => sideFive 59 27 43 57 58 63 51 (by decide +kernel) n124 n60 n92 n108 n122 n123 n128
  have p6877 : (¬f 60 → ¬f 92 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n116 n122 n123 n124 n128 => sideFive 59 27 51 57 58 63 43 (by decide +kernel) n124 n60 n92 n116 n122 n123 n128
  have p6878 : (¬f 60 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n108 n116 n122 n123 n124 n128 => sideFive 59 43 51 57 58 63 27 (by decide +kernel) n124 n60 n108 n116 n122 n123 n128
  have p6879 : (¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n92 n108 n116 n122 n123 n124 n128 => sideSix 59 27 43 51 57 58 63 (by decide +kernel) n124 n92 n108 n116 n122 n123 n128
  have p6883 : (f 93 → f 125 → f 126 → f 127 → False):= fun t93 t125 t126 t127 => upper 125 93 126 127 (by decide) t125 t93 t126 t127
  have p6894 : (f 61 → f 93 → f 125 → f 126 → False):= fun t61 t93 t125 t126 => upper 125 61 93 126 (by decide) t125 t61 t93 t126
  have p6904 : (f 61 → f 93 → f 125 → f 127 → False):= fun t61 t93 t125 t127 => upper 125 61 93 127 (by decide) t125 t61 t93 t127
  have p6919 : (¬f 61 → ¬f 93 → ¬f 117 → ¬f 121 → f 125 → ¬f 126 → ¬f 127 → False):= fun n61 n93 n117 n121 n125 n126 n127 => sideFive 60 28 52 56 61 62 44 (by decide +kernel) n125 n61 n93 n117 n121 n126 n127
  have p6948 : (f 110 → f 118 → f 122 → f 126 → False):= fun t110 t118 t122 t126 => upper 126 110 118 122 (by decide) t126 t110 t118 t122
  have p6952 : (f 62 → f 110 → f 122 → f 126 → False):= fun t62 t110 t122 t126 => upper 126 62 110 122 (by decide) t126 t62 t110 t122
  have p6955 : (f 62 → f 110 → f 118 → f 126 → False):= fun t62 t110 t118 t126 => upper 126 62 110 118 (by decide) t126 t62 t110 t118
  have p6962 : (¬f 62 → ¬f 94 → ¬f 118 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False):= fun n62 n94 n118 n122 n125 n126 n128 => sideFive 61 29 53 57 60 63 45 (by decide +kernel) n126 n62 n94 n118 n122 n125 n128
  have p6990 : (f 111 → f 119 → f 123 → f 127 → False):= fun t111 t119 t123 t127 => upper 127 111 119 123 (by decide) t127 t111 t119 t123
  have p6991 : (f 95 → f 119 → f 123 → f 127 → False):= fun t95 t119 t123 t127 => upper 127 95 119 123 (by decide) t127 t95 t119 t123
  have p6993 : (f 95 → f 111 → f 123 → f 127 → False):= fun t95 t111 t123 t127 => upper 127 95 111 123 (by decide) t127 t95 t111 t123
  have p6997 : (f 63 → f 111 → f 119 → f 127 → False):= fun t63 t111 t119 t127 => upper 127 63 111 119 (by decide) t127 t63 t111 t119
  have p7004 : (¬f 63 → ¬f 95 → ¬f 119 → ¬f 123 → ¬f 125 → f 127 → ¬f 128 → False):= fun n63 n95 n119 n123 n125 n127 n128 => sideFive 62 30 54 58 60 63 46 (by decide +kernel) n127 n63 n95 n119 n123 n125 n128
  have p7008 : (f 120 → f 126 → f 127 → f 128 → False):= fun t120 t126 t127 t128 => upper 128 120 126 127 (by decide) t128 t120 t126 t127
  have p7010 : (f 96 → f 126 → f 127 → f 128 → False):= fun t96 t126 t127 t128 => upper 128 96 126 127 (by decide) t128 t96 t126 t127
  have p7012 : (f 120 → f 124 → f 127 → f 128 → False):= fun t120 t124 t127 t128 => upper 128 120 124 127 (by decide) t128 t120 t124 t127
  have p7013 : (f 112 → f 124 → f 127 → f 128 → False):= fun t112 t124 t127 t128 => upper 128 112 124 127 (by decide) t128 t112 t124 t127
  have p7014 : (f 96 → f 124 → f 127 → f 128 → False):= fun t96 t124 t127 t128 => upper 128 96 124 127 (by decide) t128 t96 t124 t127
  have p7016 : (f 112 → f 120 → f 127 → f 128 → False):= fun t112 t120 t127 t128 => upper 128 112 120 127 (by decide) t128 t112 t120 t127
  have p7017 : (f 96 → f 120 → f 127 → f 128 → False):= fun t96 t120 t127 t128 => upper 128 96 120 127 (by decide) t128 t96 t120 t127
  have p7019 : (f 96 → f 112 → f 127 → f 128 → False):= fun t96 t112 t127 t128 => upper 128 96 112 127 (by decide) t128 t96 t112 t127
  have p7022 : (f 120 → f 124 → f 126 → f 128 → False):= fun t120 t124 t126 t128 => upper 128 120 124 126 (by decide) t128 t120 t124 t126
  have p7023 : (f 112 → f 124 → f 126 → f 128 → False):= fun t112 t124 t126 t128 => upper 128 112 124 126 (by decide) t128 t112 t124 t126
  have p7026 : (f 112 → f 120 → f 126 → f 128 → False):= fun t112 t120 t126 t128 => upper 128 112 120 126 (by decide) t128 t112 t120 t126
  have p7029 : (f 96 → f 112 → f 126 → f 128 → False):= fun t96 t112 t126 t128 => upper 128 96 112 126 (by decide) t128 t96 t112 t126
  have p7032 : (f 112 → f 120 → f 124 → f 128 → False):= fun t112 t120 t124 t128 => upper 128 112 120 124 (by decide) t128 t112 t120 t124
  have p7033 : (f 96 → f 120 → f 124 → f 128 → False):= fun t96 t120 t124 t128 => upper 128 96 120 124 (by decide) t128 t96 t120 t124
  have p7034 : (f 64 → f 120 → f 124 → f 128 → False):= fun t64 t120 t124 t128 => upper 128 64 120 124 (by decide) t128 t64 t120 t124
  have p7035 : (f 96 → f 112 → f 124 → f 128 → False):= fun t96 t112 t124 t128 => upper 128 96 112 124 (by decide) t128 t96 t112 t124
  have p7037 : (f 64 → f 96 → f 124 → f 128 → False):= fun t64 t96 t124 t128 => upper 128 64 96 124 (by decide) t128 t64 t96 t124
  have p7038 : (f 96 → f 112 → f 120 → f 128 → False):= fun t96 t112 t120 t128 => upper 128 96 112 120 (by decide) t128 t96 t112 t120
  have p7039 : (f 64 → f 112 → f 120 → f 128 → False):= fun t64 t112 t120 t128 => upper 128 64 112 120 (by decide) t128 t64 t112 t120
  have p7052 : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
    intro n9 n10 n11 n18 n19 n20 n21 n22 n24 n25 n26 n27 n29 n30 n31 n33 n34 n35 n36 n37 n38 n40 n41 n42 n43 n45 n46 n47 n51 n53 n54 n55 n57 n58 n59 n60 n61 n62 n63
    apply extras 17 (by decide)
    intro x hx ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact n9
    · exact n10
    · exact n11
    · exact (ne rfl).elim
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
  have p7053 : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
    intro n9 n10 n11 n17 n19 n20 n21 n22 n24 n25 n26 n27 n29 n30 n31 n33 n34 n35 n36 n37 n38 n40 n41 n42 n43 n45 n46 n47 n51 n53 n54 n55 n57 n58 n59 n60 n61 n62 n63
    apply extras 18 (by decide)
    intro x hx ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact n9
    · exact n10
    · exact n11
    · exact n17
    · exact (ne rfl).elim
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
  have p7055 : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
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
  have p7078 : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
    intro n9 n10 n11 n17 n18 n19 n20 n21 n22 n24 n25 n26 n27 n29 n30 n31 n33 n34 n35 n36 n37 n38 n40 n41 n42 n43 n45 n46 n47 n53 n54 n55 n57 n58 n59 n60 n61 n62 n63
    apply extras 51 (by decide)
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
    · exact n46
    · exact n47
    · exact (ne rfl).elim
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
  have p7080 : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
    intro n9 n10 n11 n17 n18 n19 n20 n21 n22 n24 n25 n26 n27 n29 n30 n31 n33 n34 n35 n36 n37 n38 n40 n41 n42 n43 n45 n46 n47 n51 n53 n55 n57 n58 n59 n60 n61 n62 n63
    apply extras 54 (by decide)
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
    · exact n46
    · exact n47
    · exact n51
    · exact n53
    · exact (ne rfl).elim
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
  have p7091 : (¬f 11 → f 203 → False):= by
    intro n q
    exact n (cross0 10 (by decide) q)
  have p7092 : (¬f 75 → f 203 → False):= by
    intro n q
    exact n (cross1 10 (by decide) q)
  have p7093 : (¬f 12 → f 204 → False):= by
    intro n q
    exact n (cross0 11 (by decide) q)
  have p7096 : (¬f 82 → f 210 → False):= by
    intro n q
    exact n (cross1 17 (by decide) q)
  have p7097 : (¬f 19 → f 211 → False):= by
    intro n q
    exact n (cross0 18 (by decide) q)
  have p7098 : (¬f 83 → f 211 → False):= by
    intro n q
    exact n (cross1 18 (by decide) q)
  have p7100 : (¬f 84 → f 212 → False):= by
    intro n q
    exact n (cross1 19 (by decide) q)
  have p7101 : (¬f 21 → f 213 → False):= by
    intro n q
    exact n (cross0 20 (by decide) q)
  have p7102 : (¬f 85 → f 213 → False):= by
    intro n q
    exact n (cross1 20 (by decide) q)
  have p7103 : (¬f 22 → f 214 → False):= by
    intro n q
    exact n (cross0 21 (by decide) q)
  have p7105 : (¬f 23 → f 215 → False):= by
    intro n q
    exact n (cross0 22 (by decide) q)
  have p7106 : (¬f 87 → f 215 → False):= by
    intro n q
    exact n (cross1 22 (by decide) q)
  have p7108 : (¬f 89 → f 217 → False):= by
    intro n q
    exact n (cross1 24 (by decide) q)
  have p7110 : (¬f 90 → f 218 → False):= by
    intro n q
    exact n (cross1 25 (by decide) q)
  have p7111 : (¬f 27 → f 219 → False):= by
    intro n q
    exact n (cross0 26 (by decide) q)
  have p7112 : (¬f 91 → f 219 → False):= by
    intro n q
    exact n (cross1 26 (by decide) q)
  have p7114 : (¬f 92 → f 220 → False):= by
    intro n q
    exact n (cross1 27 (by decide) q)
  have p7115 : (¬f 30 → f 222 → False):= by
    intro n q
    exact n (cross0 29 (by decide) q)
  have p7117 : (¬f 31 → f 223 → False):= by
    intro n q
    exact n (cross0 30 (by decide) q)
  have p7118 : (¬f 95 → f 223 → False):= by
    intro n q
    exact n (cross1 30 (by decide) q)
  have p7119 : (¬f 32 → f 224 → False):= by
    intro n q
    exact n (cross0 31 (by decide) q)
  have p7120 : (¬f 96 → f 224 → False):= by
    intro n q
    exact n (cross1 31 (by decide) q)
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
  have p7130 : (¬f 102 → f 230 → False):= by
    intro n q
    exact n (cross1 37 (by decide) q)
  have p7131 : (¬f 39 → f 231 → False):= by
    intro n q
    exact n (cross0 38 (by decide) q)
  have p7132 : (¬f 103 → f 231 → False):= by
    intro n q
    exact n (cross1 38 (by decide) q)
  have p7134 : (¬f 105 → f 233 → False):= by
    intro n q
    exact n (cross1 40 (by decide) q)
  have p7135 : (¬f 42 → f 234 → False):= by
    intro n q
    exact n (cross0 41 (by decide) q)
  have p7137 : (¬f 43 → f 235 → False):= by
    intro n q
    exact n (cross0 42 (by decide) q)
  have p7138 : (¬f 107 → f 235 → False):= by
    intro n q
    exact n (cross1 42 (by decide) q)
  have p7140 : (¬f 108 → f 236 → False):= by
    intro n q
    exact n (cross1 43 (by decide) q)
  have p7141 : (¬f 46 → f 238 → False):= by
    intro n q
    exact n (cross0 45 (by decide) q)
  have p7142 : (¬f 110 → f 238 → False):= by
    intro n q
    exact n (cross1 45 (by decide) q)
  have p7143 : (¬f 47 → f 239 → False):= by
    intro n q
    exact n (cross0 46 (by decide) q)
  have p7144 : (¬f 111 → f 239 → False):= by
    intro n q
    exact n (cross1 46 (by decide) q)
  have p7145 : (¬f 48 → f 240 → False):= by
    intro n q
    exact n (cross0 47 (by decide) q)
  have p7146 : (¬f 112 → f 240 → False):= by
    intro n q
    exact n (cross1 47 (by decide) q)
  have p7147 : (¬f 52 → f 244 → False):= by
    intro n q
    exact n (cross0 51 (by decide) q)
  have p7149 : (¬f 54 → f 246 → False):= by
    intro n q
    exact n (cross0 53 (by decide) q)
  have p7150 : (¬f 118 → f 246 → False):= by
    intro n q
    exact n (cross1 53 (by decide) q)
  have p7151 : (¬f 55 → f 247 → False):= by
    intro n q
    exact n (cross0 54 (by decide) q)
  have p7152 : (¬f 119 → f 247 → False):= by
    intro n q
    exact n (cross1 54 (by decide) q)
  have p7153 : (¬f 56 → f 248 → False):= by
    intro n q
    exact n (cross0 55 (by decide) q)
  have p7155 : (¬f 58 → f 250 → False):= by
    intro n q
    exact n (cross0 57 (by decide) q)
  have p7156 : (¬f 122 → f 250 → False):= by
    intro n q
    exact n (cross1 57 (by decide) q)
  have p7157 : (¬f 59 → f 251 → False):= by
    intro n q
    exact n (cross0 58 (by decide) q)
  have p7158 : (¬f 123 → f 251 → False):= by
    intro n q
    exact n (cross1 58 (by decide) q)
  have p7159 : (¬f 60 → f 252 → False):= by
    intro n q
    exact n (cross0 59 (by decide) q)
  have p7161 : (¬f 61 → f 253 → False):= by
    intro n q
    exact n (cross0 60 (by decide) q)
  have p7162 : (¬f 125 → f 253 → False):= by
    intro n q
    exact n (cross1 60 (by decide) q)
  have p7164 : (¬f 126 → f 254 → False):= by
    intro n q
    exact n (cross1 61 (by decide) q)
  have p7166 : (¬f 127 → f 255 → False):= by
    intro n q
    exact n (cross1 62 (by decide) q)
  have p7167 : (¬f 64 → f 256 → False):= by
    intro n q
    exact n (cross0 63 (by decide) q)
  have p7847 : (f 10 → f 48 → f 56 → f 74 → f 112 → f 120 → False):= triple 9 47 55 (by decide +kernel)
  have p7884 : (f 10 → f 56 → f 60 → f 74 → f 120 → f 124 → False):= triple 9 55 59 (by decide +kernel)
  have p8693 : (f 12 → f 20 → f 32 → f 76 → f 84 → f 96 → False):= triple 11 19 31 (by decide +kernel)
  have p8994 : (f 12 → f 32 → f 55 → f 76 → f 96 → f 119 → False):= triple 11 31 54 (by decide +kernel)
  have p8995 : (f 12 → f 32 → f 56 → f 76 → f 96 → f 120 → False):= triple 11 31 55 (by decide +kernel)
  have p8998 : (f 12 → f 32 → f 60 → f 76 → f 96 → f 124 → False):= triple 11 31 59 (by decide +kernel)
  have p9625 : (f 18 → f 32 → f 56 → f 82 → f 96 → f 120 → False):= triple 17 31 55 (by decide +kernel)
  have p10220 : (f 19 → f 32 → f 56 → f 83 → f 96 → f 120 → False):= triple 18 31 55 (by decide +kernel)
  have p10781 : (f 20 → f 32 → f 56 → f 84 → f 96 → f 120 → False):= triple 19 31 55 (by decide +kernel)
  have p10783 : (f 20 → f 32 → f 59 → f 84 → f 96 → f 123 → False):= triple 19 31 58 (by decide +kernel)
  have p13485 : (f 27 → f 32 → f 48 → f 91 → f 96 → f 112 → False):= triple 26 31 47 (by decide +kernel)
  have p13489 : (f 27 → f 32 → f 56 → f 91 → f 96 → f 120 → False):= triple 26 31 55 (by decide +kernel)
  have p13492 : (f 27 → f 32 → f 60 → f 91 → f 96 → f 124 → False):= triple 26 31 59 (by decide +kernel)
  have p13663 : (f 27 → f 43 → f 60 → f 91 → f 107 → f 124 → False):= triple 26 42 59 (by decide +kernel)
  have p14386 : (f 30 → f 48 → f 56 → f 94 → f 112 → f 120 → False):= triple 29 47 55 (by decide +kernel)
  have p14686 : (f 31 → f 48 → f 56 → f 95 → f 112 → f 120 → False):= triple 30 47 55 (by decide +kernel)
  have p14842 : (f 32 → f 38 → f 48 → f 96 → f 102 → f 112 → False):= triple 31 37 47 (by decide +kernel)
  have p14897 : (f 32 → f 42 → f 56 → f 96 → f 106 → f 120 → False):= triple 31 41 55 (by decide +kernel)
  have p14939 : (f 32 → f 46 → f 56 → f 96 → f 110 → f 120 → False):= triple 31 45 55 (by decide +kernel)
  have p14951 : (f 32 → f 47 → f 56 → f 96 → f 111 → f 120 → False):= triple 31 46 55 (by decide +kernel)
  have p14961 : (f 32 → f 48 → f 55 → f 96 → f 112 → f 119 → False):= triple 31 47 54 (by decide +kernel)
  have p14962 : (f 32 → f 48 → f 56 → f 96 → f 112 → f 120 → False):= triple 31 47 55 (by decide +kernel)
  have p14964 : (f 32 → f 48 → f 59 → f 96 → f 112 → f 123 → False):= triple 31 47 58 (by decide +kernel)
  have p14965 : (f 32 → f 48 → f 60 → f 96 → f 112 → f 124 → False):= triple 31 47 59 (by decide +kernel)
  have p14989 : (f 32 → f 55 → f 56 → f 96 → f 119 → f 120 → False):= triple 31 54 55 (by decide +kernel)
  have p14998 : (f 32 → f 56 → f 59 → f 96 → f 120 → f 123 → False):= triple 31 55 58 (by decide +kernel)
  have p14999 : (f 32 → f 56 → f 60 → f 96 → f 120 → f 124 → False):= triple 31 55 59 (by decide +kernel)
  have p16173 : (f 39 → f 48 → f 60 → f 103 → f 112 → f 124 → False):= triple 38 47 59 (by decide +kernel)
  have p16856 : (f 48 → f 56 → f 58 → f 112 → f 120 → f 122 → False):= triple 47 55 57 (by decide +kernel)
  have p16857 : (f 48 → f 56 → f 59 → f 112 → f 120 → f 123 → False):= triple 47 55 58 (by decide +kernel)
  have p16858 : (f 48 → f 56 → f 60 → f 112 → f 120 → f 124 → False):= triple 47 55 59 (by decide +kernel)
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
  have p17236 : (¬f 22 → ¬f 26 → ¬f 86 → ¬f 90 → False):= pair 21 25 (by decide +kernel)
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
  have p17294 : (¬f 32 → ¬f 96 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 31 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 31 (by decide) lo hi)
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
  have p17322 : (¬f 62 → f 97 → ¬f 126 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 61 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 61 (by decide) lo hi)
  have p17324 : (¬f 63 → f 97 → ¬f 127 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 62 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 62 (by decide) lo hi)
  have p17328 : (¬f 36 → ¬f 43 → ¬f 100 → ¬f 107 → False):= pair 35 42 (by decide +kernel)
  have p17335 : (¬f 38 → ¬f 42 → ¬f 102 → ¬f 106 → False):= pair 37 41 (by decide +kernel)
  have p17340 : (¬f 38 → ¬f 62 → ¬f 102 → ¬f 126 → False):= pair 37 61 (by decide +kernel)
  have p17343 : (¬f 39 → ¬f 43 → ¬f 103 → ¬f 107 → False):= pair 38 42 (by decide +kernel)
  have p18043 : (¬f 2 → ¬f 66 → ¬(1 ∉ w) → False):= fun a b n => n (absent 1 (by decide) a b)
  have p18045 : (1 ∉ w) → ¬c 1 1 → False:= fun u h => h (advance 0 0 (by decide) u (Nat.zero_le _))
  have p18064 : (¬f 3 → ¬f 67 → ¬(2 ∉ w) → False):= fun a b n => n (absent 2 (by decide) a b)
  have p18065 : (c 1 1 → ¬c 2 1 → False):= fun u h => h (stay 1 1 (by decide) u)
  have p18066 : (2 ∉ w) → ¬c 2 1 → False:= fun u h => h (advance 1 0 (by decide) u (Nat.zero_le _))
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
  have p18190 : (¬f 15 → ¬f 79 → ¬(14 ∉ w) → False):= fun a b n => n (absent 14 (by decide) a b)
  have p18195 : (c 7 3 → ¬c 8 3 → False):= fun u h => h (stay 7 3 (by decide) u)
  have p18197 : (c 7 4 → ¬c 8 4 → False):= fun u h => h (stay 7 4 (by decide) u)
  have p18198 : ((14 ∉ w) → c 7 3 → ¬c 8 4 → False):= fun m u h => h (advance 7 3 (by decide) m u)
  have p18200 : ((14 ∉ w) → c 7 4 → ¬c 8 5 → False):= fun m u h => h (advance 7 4 (by decide) m u)
  have p18211 : (¬f 17 → ¬f 81 → ¬(16 ∉ w) → False):= fun a b n => n (absent 16 (by decide) a b)
  have p18219 : ((16 ∉ w) → c 8 3 → ¬c 9 4 → False):= fun m u h => h (advance 8 3 (by decide) m u)
  have p18221 : ((16 ∉ w) → c 8 4 → ¬c 9 5 → False):= fun m u h => h (advance 8 4 (by decide) m u)
  have p18223 : ((16 ∉ w) → c 8 5 → ¬c 9 6 → False):= fun m u h => h (advance 8 5 (by decide) m u)
  have p18239 : (c 9 4 → ¬c 10 4 → False):= fun u h => h (stay 9 4 (by decide) u)
  have p18241 : (c 9 5 → ¬c 10 5 → False):= fun u h => h (stay 9 5 (by decide) u)
  have p18243 : (c 9 6 → ¬c 10 6 → False):= fun u h => h (stay 9 6 (by decide) u)
  have p18260 : (c 10 4 → ¬c 11 4 → False):= fun u h => h (stay 10 4 (by decide) u)
  have p18262 : (c 10 5 → ¬c 11 5 → False):= fun u h => h (stay 10 5 (by decide) u)
  have p18264 : (c 10 6 → ¬c 11 6 → False):= fun u h => h (stay 10 6 (by decide) u)
  have p18281 : (c 11 4 → ¬c 12 4 → False):= fun u h => h (stay 11 4 (by decide) u)
  have p18283 : (c 11 5 → ¬c 12 5 → False):= fun u h => h (stay 11 5 (by decide) u)
  have p18285 : (c 11 6 → ¬c 12 6 → False):= fun u h => h (stay 11 6 (by decide) u)
  have p18302 : (c 12 4 → ¬c 13 4 → False):= fun u h => h (stay 12 4 (by decide) u)
  have p18304 : (c 12 5 → ¬c 13 5 → False):= fun u h => h (stay 12 5 (by decide) u)
  have p18306 : (c 12 6 → ¬c 13 6 → False):= fun u h => h (stay 12 6 (by decide) u)
  have p18323 : (c 13 4 → ¬c 14 4 → False):= fun u h => h (stay 13 4 (by decide) u)
  have p18325 : (c 13 5 → ¬c 14 5 → False):= fun u h => h (stay 13 5 (by decide) u)
  have p18327 : (c 13 6 → ¬c 14 6 → False):= fun u h => h (stay 13 6 (by decide) u)
  have p18337 : (¬f 29 → ¬f 93 → ¬(28 ∉ w) → False):= fun a b n => n (absent 28 (by decide) a b)
  have p18346 : (c 14 5 → ¬c 15 5 → False):= fun u h => h (stay 14 5 (by decide) u)
  have p18347 : ((28 ∉ w) → c 14 4 → ¬c 15 5 → False):= fun m u h => h (advance 14 4 (by decide) m u)
  have p18348 : (c 14 6 → ¬c 15 6 → False):= fun u h => h (stay 14 6 (by decide) u)
  have p18349 : ((28 ∉ w) → c 14 5 → ¬c 15 6 → False):= fun m u h => h (advance 14 5 (by decide) m u)
  have p18367 : (c 15 5 → ¬c 16 5 → False):= fun u h => h (stay 15 5 (by decide) u)
  have p18369 : (c 15 6 → ¬c 16 6 → False):= fun u h => h (stay 15 6 (by decide) u)
  have p18388 : (c 16 5 → ¬c 17 5 → False):= fun u h => h (stay 16 5 (by decide) u)
  have p18390 : (c 16 6 → ¬c 17 6 → False):= fun u h => h (stay 16 6 (by decide) u)
  have p18409 : (c 17 5 → ¬c 18 5 → False):= fun u h => h (stay 17 5 (by decide) u)
  have p18411 : (c 17 6 → ¬c 18 6 → False):= fun u h => h (stay 17 6 (by decide) u)
  have p18430 : (c 18 5 → ¬c 19 5 → False):= fun u h => h (stay 18 5 (by decide) u)
  have p18432 : (c 18 6 → ¬c 19 6 → False):= fun u h => h (stay 18 6 (by decide) u)
  have p18451 : (c 19 5 → ¬c 20 5 → False):= fun u h => h (stay 19 5 (by decide) u)
  have p18453 : (c 19 6 → ¬c 20 6 → False):= fun u h => h (stay 19 6 (by decide) u)
  have p18472 : (c 20 5 → ¬c 21 5 → False):= fun u h => h (stay 20 5 (by decide) u)
  have p18474 : (c 20 6 → ¬c 21 6 → False):= fun u h => h (stay 20 6 (by decide) u)
  have p18493 : (c 21 5 → ¬c 22 5 → False):= fun u h => h (stay 21 5 (by decide) u)
  have p18495 : (c 21 6 → ¬c 22 6 → False):= fun u h => h (stay 21 6 (by decide) u)
  have p18505 : (¬f 45 → ¬f 109 → ¬(44 ∉ w) → False):= fun a b n => n (absent 44 (by decide) a b)
  have p18517 : ((44 ∉ w) → c 22 5 → ¬c 23 6 → False):= fun m u h => h (advance 22 5 (by decide) m u)
  have p18519 : ((44 ∉ w) → c 22 6 → ¬c 23 7 → False):= fun m u h => h (advance 22 6 (by decide) m u)
  have p18537 : (c 23 6 → ¬c 24 6 → False):= fun u h => h (stay 23 6 (by decide) u)
  have p18539 : (c 23 7 → ¬c 24 7 → False):= fun u h => h (stay 23 7 (by decide) u)
  have p18547 : (¬f 50 → ¬f 114 → ¬(49 ∉ w) → False):= fun a b n => n (absent 49 (by decide) a b)
  have p18560 : (c 24 7 → ¬c 25 7 → False):= fun u h => h (stay 24 7 (by decide) u)
  have p18561 : ((49 ∉ w) → c 24 6 → ¬c 25 7 → False):= fun m u h => h (advance 24 6 (by decide) m u)
  have p18563 : ((49 ∉ w) → c 24 7 → ¬c 25 8 → False):= fun m u h => h (advance 24 7 (by decide) m u)
  have p18568 : (¬f 51 → ¬f 115 → ¬(50 ∉ w) → False):= fun a b n => n (absent 50 (by decide) a b)
  have p18583 : (c 25 8 → ¬c 26 8 → False):= fun u h => h (stay 25 8 (by decide) u)
  have p18584 : ((50 ∉ w) → c 25 7 → ¬c 26 8 → False):= fun m u h => h (advance 25 7 (by decide) m u)
  have p18586 : ((50 ∉ w) → c 25 8 → ¬c 26 9 → False):= fun m u h => h (advance 25 8 (by decide) m u)
  have p18589 : (¬f 53 → ¬f 117 → ¬(52 ∉ w) → False):= fun a b n => n (absent 52 (by decide) a b)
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
  have p571774 : (f 44 → f 97 → f 120 → f 124 → False):= by
    intro h44 h97 h120 h124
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
    have h226 : ¬f 226:= fun tmp => p7122 h98 tmp
    have h227 : ¬f 227:= fun tmp => p7124 h99 tmp
    have h229 : ¬f 229:= fun tmp => p7128 h101 tmp
    have h233 : ¬f 233:= fun tmp => p7134 h105 tmp
    have h5 : ¬f 5:= fun tmp => p17074 tmp h97
    have h69 : ¬f 69:= fun tmp => p17076 tmp h97
    have h9 : ¬f 9:= fun tmp => p17139 tmp h97
    have h73 : ¬f 73:= fun tmp => p17141 tmp h97
    have h17 : ¬f 17:= fun tmp => p17195 tmp h97
    have h81 : ¬f 81:= fun tmp => p17197 tmp h97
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
    have v1671:= L2 F 5 7 p13
    have v205:= L3 F 4 6 258 (fun u0 u1 u2 => p50 u0 u1 h5 h9 h17 h33 u2)
    have v784:= L7 F 7 8 14 22 38 70 262 (fun u0 u1 u2 u3 u4 u5 u6 => p165 u0 u1 u2 u3 u4 u5 h67 u6)
    have v7443:= L3 F 7 9 41 p193
    have v5530:= L3 F 7 9 73 p194
    have v9501:= L3 F 5 9 41 p203
    have v1056:= L3 F 9 25 41 p212
    have v1057:= L3 F 9 25 73 p213
    have v18:= L3 F 9 41 73 p215
    have v473:= L2 F 9 137 p232
    have v579:= L3 F 5 13 77 p316
    have v758:= L3 F 13 29 77 p319
    have v161:= L3 F 13 45 77 p321
    have v375:= L2 F 13 141 p344
    have v1731:= L3 F 7 15 47 p359
    have v449:= L3 F 7 15 79 p360
    have v743:= L3 F 15 31 47 p362
    have v593:= L3 F 15 31 79 p363
    have v146:= L3 F 15 47 79 p365
    have v542:= L2 F 15 143 p398
    have v556:= L2 F 13 15 p412
    have v202:= L2 F 15 33 p419
    have v1689:= L2 F 15 49 p421
    have v220:= L2 F 13 33 p429
    have v856:= L2 F 13 49 p431
    have v482:= L2 F 9 33 p435
    have v251:= L2 F 33 49 p440
    have v5527:= L2 F 33 81 p441
    have v550:= L7 F 8 12 14 32 48 80 272 p449
    have v359:= L2 F 33 161 p452
    have v132:= L2 F 49 177 p454
    have v737:= L2 F 81 209 p455
    have v10485:= L4 F 21 25 29 53 p536
    have v7577:= L4 F 21 25 53 85 p542
    have v437:= L4 F 21 25 53 149 p543
    have v583:= L4 F 21 53 85 149 p554
    have v978:= L4 F 23 25 55 87 p588
    have v434:= L4 F 23 25 55 151 p589
    have v806:= L4 F 7 23 55 87 p607
    have v1322:= L4 F 23 55 87 151 p610
    have v9649:= L7 F 6 23 24 30 54 150 278 (fun u0 u1 u2 u3 u4 u5 u6 => p616 u0 h9 u1 u2 u3 u4 u5 u6)
    have v9366:= L4 F 23 25 151 153 p621
    have v539:= L8 F 8 20 22 25 32 56 152 280 p673
    have v9505:= L3 F 25 153 217 (fun u0 u1 u2 => p680 u0 h44 u1 u2)
    have v5145:= L2 F 29 31 p690
    have v2783:= L2 F 31 59 p709
    have v298:= L5 F 28 30 58 90 282 (fun u0 u1 u2 u3 u4 => p727 h5 h9 u0 u1 u2 u3 u4)
    have v5511:= L2 F 29 157 p731
    have v732:= L2 F 31 159 p734
    have v287:= L2 F 59 187 p736
    have v10386:= L2 F 91 219 p737
    have v663:= L2 F 259 283 p738
    have v9650:= L2 F 279 283 p743
    have v897:= L8 F 12 20 29 32 60 92 156 284 p779
    have v276:= L8 F 14 22 31 32 62 94 158 286 p834
    have v109:= L3 F 31 33 65 p862
    have v411:= L3 F 31 33 97 p863
    have v127:= L3 F 29 33 65 p872
    have v410:= L3 F 29 33 97 p873
    have v124:= L3 F 25 33 65 p878
    have v7304:= L3 F 25 33 97 p879
    have v52:= L3 F 33 65 97 p884
    have v118:= L4 F 37 41 45 53 p985
    have v745:= L4 F 5 37 41 45 p986
    have v1217:= L4 F 37 41 45 101 p987
    have v1236:= L4 F 37 41 45 165 p988
    have v1098:= L4 F 5 37 41 53 p989
    have v257:= L4 F 37 41 53 101 p990
    have v230:= L4 F 37 41 53 165 p991
    have v2915:= L4 F 37 45 53 101 p996
    have v926:= L4 F 37 45 53 165 p997
    have v95:= L4 F 39 41 47 55 p1035
    have v1733:= L4 F 7 39 41 47 p1036
    have v7059:= L4 F 39 41 47 167 p1038
    have v282:= L4 F 7 39 41 55 p1039
    have v222:= L4 F 39 41 55 103 p1040
    have v376:= L4 F 39 41 55 167 p1041
    have v676:= L4 F 7 39 41 103 p1042
    have v9689:= L4 F 39 41 103 167 p1044
    have v788:= L4 F 39 47 55 167 p1057
    have v1592:= L4 F 7 39 55 103 p1061
    have v4328:= L4 F 37 39 41 49 p1091
    have v68:= L8 F 8 36 41 48 56 104 168 296 p1126
    have v102:= L8 F 8 38 41 48 56 104 168 296 p1127
    have v429:= L8 F 8 36 38 41 48 56 168 296 p1131
    have v5774:= L2 F 263 297 p1140
    have v10219:= L2 F 273 297 p1142
    have v1168:= L6 F 43 44 58 106 170 298 (fun u0 u1 u2 u3 u4 u5 => p1184 h5 h17 u0 u1 u2 u3 u4 u5)
    have v1169:= L2 F 283 299 p1206
    have v8970:= L4 F 37 43 45 61 p1215
    have v1052:= L4 F 37 45 61 109 p1236
    have v324:= L8 F 12 36 45 48 60 108 172 300 p1245
    have v2055:= L8 F 12 42 45 48 60 108 172 300 p1247
    have v5550:= L8 F 12 36 42 45 48 60 172 300 p1250
    have v255:= L2 F 297 301 p1267
    have v5551:= L4 F 39 43 47 63 p1283
    have v9816:= L4 F 39 47 63 111 p1294
    have v253:= L8 F 14 38 47 48 62 110 174 302 p1304
    have v5715:= L8 F 14 38 42 47 48 62 174 302 p1308
    have v10411:= L4 F 47 63 111 127 p1313
    have v333:= L2 F 297 303 p1325
    have v312:= L3 F 41 47 49 p1333
    have v155:= L3 F 47 49 65 p1336
    have v838:= L3 F 47 49 113 p1339
    have v453:= L3 F 41 45 49 p1343
    have v207:= L3 F 45 49 65 p1346
    have v22:= L3 F 41 49 65 p1352
    have v905:= L3 F 41 49 113 p1355
    have v98:= L3 F 49 65 113 p1358
    have v4175:= L4 F 51 53 55 59 p1383
    have v845:= L4 F 51 53 55 115 p1386
    have v1751:= L4 F 51 55 59 179 p1401
    have v909:= L4 F 51 53 55 57 p1425
    have v636:= L4 F 37 51 53 117 p1457
    have v1756:= L4 F 37 51 53 181 p1458
    have v7758:= L4 F 37 53 61 181 p1474
    have v170:= L8 F 20 36 53 56 60 116 180 308 p1482
    have v793:= L8 F 20 36 50 53 60 116 180 308 p1483
    have v624:= L8 F 20 50 53 56 60 116 180 308 p1485
    have v641:= L2 F 297 309 p1504
    have v873:= L2 F 301 309 p1505
    have v900:= L4 F 39 51 55 119 p1527
    have v8736:= L4 F 23 39 55 119 p1538
    have v6612:= L4 F 39 55 119 183 p1540
    have v211:= L8 F 22 38 55 56 62 118 182 310 p1543
    have v598:= L8 F 22 50 55 56 62 118 182 310 p1545
    have v6414:= L4 F 55 63 119 127 p1552
    have v638:= L2 F 297 311 p1564
    have v26:= L4 F 53 55 57 65 p1568
    have v136:= L4 F 41 53 55 57 p1569
    have v5743:= L4 F 25 53 55 57 p1570
    have v893:= L4 F 53 55 57 121 p1571
    have v78:= L4 F 41 55 57 65 p1573
    have v941:= L4 F 25 55 57 65 p1574
    have v7025:= L4 F 55 57 65 121 p1575
    have v666:= L4 F 25 41 55 57 p1577
    have v5746:= L4 F 25 55 57 185 p1581
    have v96:= L4 F 41 53 57 65 p1583
    have v734:= L4 F 25 53 57 65 p1584
    have v8373:= L4 F 53 57 65 121 p1585
    have v1012:= L4 F 41 57 65 185 p1595
    have v1105:= L3 F 59 63 123 p1648
    have v618:= L4 F 59 61 65 125 p1691
    have v229:= L4 F 45 53 61 65 p1703
    have v19:= L4 F 53 61 65 125 p1705
    have v654:= L4 F 53 61 65 189 p1706
    have v166:= L4 F 45 61 65 125 p1708
    have v585:= L4 F 29 61 65 125 p1710
    have v1240:= L4 F 45 53 61 125 p1714
    have v746:= L4 F 53 61 125 189 p1718
    have v1010:= L4 F 45 61 125 189 p1721
    have v7810:= L4 F 61 65 125 129 p1730
    have v1030:= L4 F 61 65 189 193 p1731
    have v1819:= L4 F 55 59 63 65 p1747
    have v187:= L4 F 47 55 63 65 p1752
    have v31:= L4 F 55 63 65 127 p1754
    have v485:= L4 F 55 63 65 191 p1755
    have v123:= L4 F 47 63 65 127 p1757
    have v1110:= L4 F 63 65 127 191 p1761
    have v535:= L4 F 47 55 63 127 p1773
    have v168:= L4 F 55 63 127 191 p1777
    have v1396:= L4 F 47 63 127 191 p1780
    have v797:= L4 F 33 61 65 193 p1830
    have v5595:= L4 F 49 65 129 193 p1840
    have v100:= L8 F 32 48 56 60 65 128 192 320 p1842
    have v130:= L8 F 32 48 56 62 65 128 192 320 p1843
    have v456:= L8 F 32 48 60 62 65 128 192 320 p1844
    have v5508:= L8 F 32 56 60 62 65 128 192 320 p1845
    have v259:= L8 F 48 56 60 62 65 128 192 320 p1846
    have v234:= L8 F 32 48 56 60 62 65 192 320 p1847
    have v112:= L8 F 32 48 56 60 62 65 128 320 p1848
    have v1019:= L2 F 273 321 p1853
    have v538:= L2 F 281 321 p1855
    have v9955:= L2 F 285 321 p1856
    have v1090:= L2 F 287 321 p1857
    have v50:= L2 F 297 321 p1859
    have v817:= L2 F 301 321 p1860
    have v588:= L2 F 303 321 p1861
    have v404:= L2 F 309 321 p1862
    have v523:= L2 F 311 321 p1863
    have v545:= L4 F 69 73 77 85 p1953
    have v428:= L4 F 5 69 73 77 p1955
    have v160:= L3 F 69 73 85 (fun u0 u1 u2 => p1981 u0 u1 u2 h44)
    have v174:= L4 F 71 73 79 87 p2011
    have v500:= L4 F 71 73 79 103 p2012
    have v279:= L4 F 7 71 73 79 p2013
    have v10209:= L4 F 71 73 87 103 p2015
    have v933:= L4 F 7 71 73 87 p2016
    have v1594:= L4 F 7 71 73 103 p2018
    have v1610:= L3 F 71 73 105 (fun u0 u1 u2 => p2084 u0 u1 h44 u2)
    have v787:= L3 F 69 73 105 (fun u0 u1 u2 => p2094 u0 u1 h44 u2)
    have v1607:= L3 F 73 81 105 (fun u0 u1 u2 => p2100 u0 u1 h44 u2)
    have v126:= L8 F 8 68 70 73 80 104 200 328 p2113
    have v9721:= L2 F 285 329 p2129
    have v9351:= L2 F 287 329 p2130
    have v403:= L2 F 297 329 p2132
    have v319:= L2 F 321 329 p2138
    have v233:= L4 F 75 77 79 91 p2141
    have v407:= L4 F 75 77 79 107 p2142
    have v9718:= L4 F 69 75 77 109 p2216
    have v108:= L8 F 12 68 77 80 92 108 204 332 p2245
    have v807:= L8 F 12 74 77 80 92 108 204 332 p2247
    have v322:= L8 F 12 68 74 77 80 92 204 332 p2249
    have v385:= L8 F 68 74 77 80 92 108 204 332 p2250
    have v9348:= L2 F 273 333 p2261
    have v9350:= L2 F 287 333 p2265
    have v522:= L2 F 297 333 p2267
    have v7376:= L2 F 301 333 p2268
    have v677:= L2 F 303 333 p2269
    have v212:= L2 F 321 333 p2273
    have v527:= L2 F 329 333 p2275
    have v567:= L4 F 71 75 79 111 p2292
    have v471:= L4 F 15 71 75 79 p2293
    have v2819:= L4 F 15 75 79 111 p2298
    have v4718:= L4 F 15 71 79 111 p2304
    have v165:= L8 F 14 70 79 80 94 110 206 334 p2312
    have v1043:= L8 F 14 74 79 80 94 110 206 334 p2313
    have v334:= L8 F 14 70 74 79 80 94 206 334 p2315
    have v9719:= L8 F 70 74 79 80 94 110 206 334 p2316
    have v1102:= L2 F 285 335 p2330
    have v356:= L2 F 297 335 p2333
    have v5904:= L2 F 303 335 p2335
    have v825:= L2 F 321 335 p2339
    have v9491:= L2 F 329 335 p2341
    have v9074:= L2 F 333 335 p2342
    have v90:= L3 F 73 79 81 p2350
    have v61:= L3 F 73 77 81 p2360
    have v543:= L3 F 73 81 97 p2369
    have v238:= L3 F 73 81 113 p2371
    have v9151:= L4 F 83 85 91 115 p2413
    have v1266:= L5 F 83 84 90 114 338 (fun u0 u1 u2 u3 u4 => p2443 h9 h33 u0 u1 u2 u3 h105 u4)
    have v7425:= L2 F 259 339 p2459
    have v9444:= L3 F 85 93 97 (fun u0 u1 u2 => p2521 u0 h44 u1 u2)
    have v5737:= L3 F 23 87 119 (fun u0 u1 u2 => p2559 u0 u1 h44 u2)
    have v6422:= L3 F 87 119 215 (fun u0 u1 u2 => p2560 u0 h44 u1 u2)
    have v1271:= L8 F 22 70 82 87 94 118 214 342 p2582
    have v587:= L3 F 87 95 97 (fun u0 u1 u2 => p2589 u0 h44 u1 u2)
    have v64:= L3 F 73 85 87 (fun u0 u1 u2 => p2617 u0 u1 u2 h44)
    have v6557:= L3 F 85 87 217 (fun u0 u1 u2 => p2620 u0 u1 h44 u2)
    have v63:= L3 F 73 87 97 (fun u0 u1 u2 => p2621 u0 u1 h44 u2)
    have v998:= L3 F 25 87 97 (fun u0 u1 u2 => p2623 u0 u1 h44 u2)
    have v8579:= L3 F 73 87 121 (fun u0 u1 u2 => p2625 u0 u1 h44 u2)
    have v131:= L3 F 25 73 87 (fun u0 u1 u2 => p2626 u0 u1 u2 h44)
    have v81:= L3 F 73 85 97 (fun u0 u1 u2 => p2631 u0 u1 h44 u2)
    have v9510:= L3 F 25 85 97 (fun u0 u1 u2 => p2633 u0 u1 h44 u2)
    have v214:= L3 F 73 85 121 (fun u0 u1 u2 => p2635 u0 u1 h44 u2)
    have v549:= L3 F 25 73 85 (fun u0 u1 u2 => p2636 u0 u1 u2 h44)
    have v1549:= L3 F 73 85 217 (fun u0 u1 u2 => p2637 u0 u1 h44 u2)
    have v294:= L3 F 73 97 121 (fun u0 u1 u2 => p2641 u0 h44 u1 u2)
    have v237:= L3 F 25 73 97 (fun u0 u1 u2 => p2642 u0 u1 h44 u2)
    have v684:= L3 F 25 97 217 (fun u0 u1 u2 => p2646 u0 h44 u1 u2)
    have v435:= L3 F 25 73 121 (fun u0 u1 u2 => p2647 u0 u1 h44 u2)
    have v1269:= L3 F 83 91 123 p2710
    have v481:= L3 F 75 91 123 p2713
    have v9353:= L8 F 74 82 91 92 94 122 218 346 p2722
    have v9354:= L2 F 333 347 p2748
    have v9488:= L4 F 77 91 93 125 p2761
    have v1723:= L4 F 85 93 97 125 p2768
    have v9552:= L4 F 85 93 97 221 p2770
    have v149:= L4 F 77 93 97 125 p2771
    have v938:= L4 F 77 93 97 221 p2773
    have v5620:= L4 F 93 97 125 221 p2775
    have v9383:= L4 F 77 85 93 125 p2777
    have v159:= L4 F 85 93 125 221 p2781
    have v749:= L4 F 77 93 125 221 p2784
    have v119:= L4 F 79 95 97 127 p2828
    have v3778:= L4 F 79 95 97 223 p2830
    have v1686:= L4 F 31 95 97 127 p2831
    have v424:= L4 F 95 97 127 223 p2832
    have v6172:= L4 F 79 87 95 127 p2844
    have v6174:= L4 F 87 95 127 223 p2848
    have v7173:= L4 F 31 79 95 127 p2850
    have v591:= L4 F 79 95 127 223 p2851
    have v3343:= L4 F 95 97 223 225 p2862
    have v1372:= L3 F 93 97 225 (fun u0 u1 u2 => p2905 h44 u0 u1 u2)
    have v8536:= L4 F 33 93 97 225 p2911
    have v7825:= L3 F 97 129 225 (fun u0 u1 u2 => p2916 h44 u0 u1 u2)
    have v85:= L8 F 32 80 92 94 97 128 224 352 p2924
    have v4336:= L2 F 285 353 p2936
    have v1683:= L2 F 287 353 p2937
    have v877:= L2 F 297 353 p2939
    have v508:= L2 F 309 353 p2942
    have v878:= L2 F 311 353 p2943
    have v140:= L2 F 321 353 p2945
    have v5579:= L2 F 101 103 p2957
    have v5577:= L2 F 101 107 p2961
    have v5575:= L2 F 101 115 p2964
    have v6999:= L2 F 103 115 p2974
    have v254:= L5 F 100 102 106 114 354 (fun u0 u1 u2 u3 u4 => p2994 h17 h33 u0 u1 u2 u3 u4)
    have v388:= L2 F 259 355 p3005
    have v5517:= L2 F 283 355 p3011
    have v795:= L3 F 37 101 109 p3036
    have v3046:= L3 F 37 101 117 p3039
    have v9355:= L7 F 36 68 101 104 108 116 356 (fun u0 u1 u2 u3 u4 u5 u6 => p3064 u0 u1 u2 u3 u4 u5 h114 u6)
    have v9356:= L2 F 321 357 p3092
    have v4013:= L3 F 39 103 111 p3118
    have v9724:= L7 F 38 70 103 104 110 118 358 (fun u0 u1 u2 u3 u4 u5 u6 => p3137 u0 u1 u2 u3 u4 u5 h115 u6)
    have v9725:= L2 F 335 359 p3168
    have v546:= L4 F 41 73 103 105 p3186
    have v547:= L4 F 41 73 101 105 p3196
    have v10494:= L4 F 73 105 113 121 p3199
    have v1191:= L4 F 105 113 121 233 p3201
    have v426:= L4 F 41 73 105 113 p3202
    have v994:= L4 F 41 105 113 233 p3204
    have v144:= L4 F 41 73 105 121 p3205
    have v691:= L4 F 41 73 105 233 p3208
    have v9540:= L3 F 105 113 233 (fun u0 u1 u2 => p3217 u0 u1 u2 h120)
    have v8731:= L3 F 107 109 123 p3249
    have v1811:= L3 F 75 107 123 p3269
    have v1091:= L7 F 42 74 107 108 110 122 362 (fun u0 u1 u2 u3 u4 u5 u6 => p3281 u0 u1 u2 u3 u4 u5 h117 u6)
    have v9358:= L2 F 333 363 p3310
    have v337:= L4 F 77 107 109 125 p3327
    have v195:= L4 F 77 109 113 125 p3337
    have v757:= L4 F 45 109 113 125 p3338
    have v776:= L4 F 109 113 125 237 p3339
    have v754:= L4 F 45 77 109 113 p3340
    have v1354:= L4 F 77 109 113 237 p3341
    have v223:= L4 F 77 101 109 125 p3343
    have v8376:= L4 F 45 101 109 125 p3344
    have v167:= L4 F 45 77 109 125 p3349
    have v264:= L4 F 77 109 125 237 p3350
    have v1724:= L8 F 44 100 106 109 112 124 236 364 p3357
    have v9364:= L2 F 355 365 p3387
    have v241:= L4 F 79 111 113 127 p3398
    have v392:= L4 F 47 111 113 127 p3399
    have v740:= L4 F 111 113 127 239 p3400
    have v810:= L4 F 47 79 111 113 p3401
    have v969:= L4 F 79 107 111 127 p3408
    have v824:= L4 F 47 79 107 111 p3411
    have v953:= L4 F 79 103 111 127 p3414
    have v822:= L4 F 47 103 111 127 p3415
    have v2328:= L4 F 47 79 103 111 p3417
    have v117:= L4 F 47 79 111 127 p3420
    have v396:= L4 F 79 111 127 239 p3421
    have v290:= L4 F 47 111 127 239 p3422
    have v813:= L3 F 111 113 239 (fun u0 u1 u2 => p3432 u0 u1 u2 h120)
    have v3466:= L3 F 105 109 113 (fun u0 u1 u2 => p3479 u0 u1 u2 h120)
    have v3433:= L3 F 49 105 113 (fun u0 u1 u2 => p3491 u0 u1 u2 h120)
    have v143:= L8 F 48 80 104 108 110 113 128 368 p3502
    have v1855:= L2 F 263 369 p3505
    have v9352:= L2 F 287 369 p3511
    have v280:= L2 F 297 369 p3513
    have v1935:= L2 F 301 369 p3514
    have v216:= L2 F 321 369 p3519
    have v808:= L2 F 333 369 p3522
    have v9360:= L4 F 85 115 117 125 p3613
    have v281:= L4 F 53 115 117 125 p3614
    have v389:= L4 F 53 117 121 125 p3624
    have v747:= L4 F 85 101 117 125 p3632
    have v250:= L4 F 53 101 117 125 p3633
    have v794:= L4 F 53 85 117 125 p3635
    have v199:= L4 F 85 117 125 245 p3636
    have v1279:= L4 F 53 117 125 245 p3637
    have v10375:= L4 F 87 119 121 127 p3686
    have v907:= L4 F 55 119 121 127 p3687
    have v6038:= L4 F 55 87 119 121 p3692
    have v6036:= L4 F 55 119 121 247 p3694
    have v274:= L4 F 55 115 119 127 p3697
    have v315:= L4 F 55 103 119 127 p3706
    have v397:= L4 F 55 87 119 127 p3708
    have v779:= L4 F 87 119 127 247 p3709
    have v374:= L4 F 55 119 127 247 p3710
    have v9839:= L4 F 55 87 119 247 p3714
    have v7012:= L4 F 57 105 119 121 p3764
    have v7064:= L3 F 105 117 121 (fun u0 u1 u2 => p3775 u0 u1 u2 h124)
    have v566:= L2 F 105 121 (fun u0 u1 => p3786 h44 u0 u1 h124)
    have v273:= L4 F 115 123 125 127 p3826
    have v135:= L4 F 107 123 125 127 p3827
    have v252:= L4 F 91 123 125 127 p3828
    have v330:= L4 F 59 123 125 127 p3829
    have v792:= L4 F 123 125 127 251 p3830
    have v2320:= L8 F 58 90 106 114 123 126 250 378 p3861
    have v1370:= L4 F 123 125 127 129 p3868
    have v2319:= L2 F 355 379 p3895
    have v884:= L4 F 109 117 123 125 p3906
    have v29:= L8 F 60 92 108 116 125 128 252 380 p3936
    have v943:= L8 F 60 92 108 116 122 125 252 380 p3937
    have v171:= L8 F 60 92 108 122 125 128 252 380 p3938
    have v830:= L8 F 60 92 116 122 125 128 252 380 p3939
    have v2921:= L8 F 60 108 116 122 125 128 252 380 p3940
    have v292:= L8 F 92 108 116 122 125 128 252 380 p3941
    have v1104:= L2 F 285 381 p3950
    have v258:= L2 F 297 381 p3953
    have v996:= L2 F 301 381 p3954
    have v380:= L2 F 309 381 p3956
    have v4203:= L2 F 311 381 p3957
    have v47:= L2 F 321 381 p3959
    have v2190:= L2 F 329 381 p3961
    have v497:= L2 F 333 381 p3962
    have v1103:= L2 F 335 381 p3963
    have v9659:= L2 F 343 381 p3965
    have v348:= L2 F 353 381 p3967
    have v9357:= L2 F 363 381 p3970
    have v180:= L2 F 369 381 p3971
    have v9176:= L4 F 111 123 127 129 p3975
    have v759:= L8 F 62 94 110 118 122 127 254 382 p4009
    have v54:= L8 F 62 94 110 118 127 128 254 382 p4010
    have v198:= L8 F 62 94 110 122 127 128 254 382 p4011
    have v201:= L8 F 62 94 118 122 127 128 254 382 p4012
    have v443:= L8 F 94 110 118 122 127 128 254 382 p4014
    have v963:= L2 F 281 383 p4022
    have v9698:= L2 F 285 383 p4023
    have v9349:= L2 F 287 383 p4024
    have v331:= L2 F 297 383 p4026
    have v1803:= L2 F 303 383 p4028
    have v4660:= L2 F 309 383 p4029
    have v650:= L2 F 311 383 p4030
    have v129:= L2 F 321 383 p4032
    have v612:= L2 F 329 383 p4034
    have v321:= L2 F 333 383 p4035
    have v590:= L2 F 335 383 p4036
    have v890:= L2 F 353 383 p4040
    have v468:= L2 F 369 383 p4044
    have v133:= L2 F 381 383 p4047
    have v8043:= L4 F 121 125 127 129 p4048
    have v692:= L4 F 113 125 127 129 p4049
    have v301:= L4 F 97 125 127 129 p4050
    have v41:= L4 F 65 125 127 129 p4051
    have v534:= L4 F 97 121 127 129 p4054
    have v983:= L4 F 65 121 127 129 p4055
    have v6737:= L4 F 97 113 127 129 p4057
    have v459:= L4 F 65 113 127 129 p4058
    have v358:= L4 F 65 97 127 129 p4060
    have v7489:= L4 F 113 121 125 129 p4063
    have v1025:= L4 F 97 121 125 129 p4064
    have v532:= L4 F 65 121 125 129 p4065
    have v6739:= L4 F 97 113 125 129 p4067
    have v355:= L4 F 65 113 125 129 p4068
    have v300:= L4 F 65 97 125 129 p4070
    have v6744:= L4 F 97 113 121 129 p4073
    have v533:= L4 F 65 97 121 129 p4076
    have v781:= L4 F 65 97 113 129 p4079
    have v34:= L3 F 137 153 169 p4307
    have v447:= L3 F 137 153 201 p4308
    have v669:= L3 F 137 169 201 p4310
    have v1174:= L3 F 141 157 173 p4401
    have v463:= L3 F 141 173 205 p4404
    have v8923:= L5 F 12 141 156 172 204 (fun u0 u1 u2 u3 u4 => p4418 u0 h66 h69 u1 u2 u3 u4)
    have v802:= L3 F 143 159 175 p4439
    have v703:= L3 F 143 175 207 p4442
    have v5718:= L5 F 14 143 158 174 206 (fun u0 u1 u2 u3 u4 => p4465 u0 h67 h69 u1 u2 u3 u4)
    have v899:= L2 F 141 143 p4482
    have v285:= L2 F 137 143 p4486
    have v6807:= L2 F 143 161 p4489
    have v1095:= L2 F 143 177 p4491
    have v342:= L2 F 137 141 p4496
    have v6852:= L2 F 141 161 p4499
    have v444:= L2 F 141 177 p4501
    have v270:= L2 F 141 209 p4502
    have v263:= L2 F 137 177 p4507
    have v228:= L2 F 137 209 p4508
    have v352:= L2 F 161 177 p4510
    have v679:= L2 F 161 209 p4511
    have v178:= L2 F 177 209 p4512
    have v399:= L6 F 136 140 142 160 176 208 p4519
    have v209:= L4 F 149 153 157 213 p4592
    have v971:= L4 F 149 153 181 213 p4597
    have v1391:= L4 F 21 149 153 181 p4598
    have v177:= L4 F 21 149 153 213 p4599
    have v6481:= L4 F 21 149 181 213 p4609
    have v553:= L5 F 20 149 156 180 212 (fun u0 u1 u2 u3 u4 => p4611 u0 h66 h73 u1 u2 u3 u4)
    have v436:= L5 F 20 149 152 156 180 (fun u0 u1 u2 u3 u4 => p4615 u0 h66 h73 u1 u2 u3 u4)
    have v10480:= L4 F 149 153 213 217 p4619
    have v9283:= L4 F 149 181 213 245 p4622
    have v267:= L4 F 151 153 159 183 p4629
    have v774:= L4 F 151 153 159 215 p4630
    have v687:= L4 F 151 153 183 215 p4635
    have v573:= L4 F 23 151 153 183 p4636
    have v1321:= L4 F 23 151 153 215 p4637
    have v244:= L5 F 22 151 158 182 214 (fun u0 u1 u2 u3 u4 => p4658 u0 h67 h73 u1 u2 u3 u4)
    have v672:= L5 F 22 151 152 158 182 (fun u0 u1 u2 u3 u4 => p4663 u0 h67 h73 u1 u2 u3 u4)
    have v9141:= L4 F 151 153 183 185 p4666
    have v4546:= L4 F 137 149 151 153 p4672
    have v627:= L4 F 149 151 153 185 p4673
    have v678:= L4 F 25 149 151 153 p4675
    have v972:= L4 F 25 151 153 185 p4684
    have v5862:= L4 F 137 149 153 185 p4690
    have v6321:= L4 F 25 149 153 185 p4694
    have v87:= L7 F 24 136 148 153 160 184 216 p4706
    have v86:= L7 F 24 136 150 153 160 184 216 p4707
    have v4863:= L7 F 24 136 148 150 153 184 216 p4708
    have v157:= L7 F 24 148 150 153 160 184 216 p4709
    have v9142:= L7 F 24 136 148 150 153 160 216 p4710
    have v1147:= L7 F 24 136 148 150 153 160 184 p4711
    have v1016:= L7 F 136 148 150 153 160 184 216 p4712
    have v595:= L2 F 157 187 p4729
    have v9886:= L2 F 159 187 p4739
    have v2976:= L2 F 159 219 p4740
    have v25:= L4 F 156 158 186 218 (fun u0 u1 u2 u3 => p4757 h69 h73 u0 u1 u2 u3)
    have v999:= L3 F 149 157 161 p4764
    have v958:= L3 F 149 157 189 p4770
    have v278:= L3 F 149 157 221 p4771
    have v599:= L3 F 141 157 221 p4774
    have v163:= L3 F 157 189 221 p4776
    have v189:= L3 F 151 159 191 p4825
    have v311:= L3 F 151 159 223 p4826
    have v401:= L3 F 143 159 191 p4828
    have v606:= L3 F 143 159 223 p4829
    have v225:= L3 F 159 191 223 p4831
    have v4860:= L3 F 153 159 161 p4859
    have v659:= L3 F 159 161 193 p4863
    have v541:= L3 F 159 161 225 p4864
    have v925:= L3 F 157 161 193 p4873
    have v231:= L3 F 157 161 225 p4874
    have v27:= L3 F 153 161 193 p4879
    have v12:= L3 F 153 161 225 p4880
    have v79:= L3 F 161 193 225 p4885
    have v700:= L4 F 165 169 173 181 p4964
    have v5496:= L4 F 37 165 169 173 p4967
    have v7271:= L4 F 37 165 169 181 p4970
    have v570:= L4 F 37 165 173 181 p4976
    have v5490:= L4 F 36 165 172 180 (fun u0 u1 u2 u3 => p4985 u0 h66 h81 u1 u2 u3 h114)
    have v9833:= L4 F 36 165 168 180 (fun u0 u1 u2 u3 => p4986 u0 h66 h81 u1 u2 u3 h114)
    have v5993:= L4 F 165 173 181 189 p4994
    have v472:= L4 F 167 169 175 183 p5002
    have v1588:= L4 F 39 167 169 175 p5005
    have v10425:= L4 F 39 167 169 183 p5008
    have v589:= L4 F 39 167 175 183 p5024
    have v1045:= L4 F 38 167 174 182 (fun u0 u1 u2 u3 => p5032 u0 h67 h81 u1 u2 u3 h115)
    have v771:= L4 F 38 167 168 182 (fun u0 u1 u2 u3 => p5034 u0 h67 h81 u1 u2 u3 h115)
    have v7058:= L4 F 38 167 168 174 (fun u0 u1 u2 u3 => p5035 u0 h67 h81 u1 u2 u3 h115)
    have v122:= L7 F 40 136 164 169 176 184 232 p5080
    have v242:= L7 F 40 136 166 169 176 184 232 p5081
    have v1209:= L7 F 40 136 164 166 169 184 232 p5082
    have v240:= L4 F 171 173 175 187 p5091
    have v637:= L4 F 43 171 173 175 p5094
    have v5708:= L4 F 43 171 173 187 p5101
    have v2062:= L4 F 43 171 175 187 p5111
    have v814:= L4 F 171 173 189 237 p5148
    have v9923:= L4 F 45 171 173 237 p5152
    have v1942:= L4 F 165 173 189 237 p5164
    have v2525:= L4 F 141 165 173 237 p5166
    have v2572:= L4 F 141 173 189 237 p5169
    have v5704:= L4 F 45 141 173 237 p5172
    have v353:= L7 F 44 140 164 173 176 188 236 p5173
    have v9249:= L7 F 44 140 164 170 173 188 236 p5174
    have v5994:= L7 F 44 140 170 173 176 188 236 p5175
    have v408:= L7 F 44 140 164 170 173 176 236 p5176
    have v9248:= L7 F 44 164 170 173 176 188 236 p5177
    have v2112:= L7 F 44 140 164 170 173 176 188 p5178
    have v7786:= L7 F 140 164 170 173 176 188 236 p5179
    have v640:= L4 F 171 175 191 239 p5203
    have v4483:= L4 F 47 171 175 191 p5204
    have v351:= L4 F 167 175 191 239 p5209
    have v2527:= L4 F 143 167 175 239 p5211
    have v4460:= L4 F 143 175 191 239 p5214
    have v4481:= L4 F 47 175 191 239 p5216
    have v476:= L7 F 46 142 166 175 176 190 238 p5219
    have v394:= L7 F 46 142 170 175 176 190 238 p5220
    have v1708:= L7 F 46 142 166 170 175 176 238 p5221
    have v203:= L7 F 46 166 170 175 176 190 238 p5222
    have v898:= L7 F 46 142 166 170 175 176 190 p5223
    have v7775:= L7 F 142 166 170 175 176 190 238 p5224
    have v1206:= L3 F 169 175 177 p5234
    have v665:= L3 F 175 177 193 p5237
    have v89:= L2 F 175 177 (fun u0 u1 => p5240 u0 u1 h120)
    have v575:= L3 F 173 177 193 p5247
    have v113:= L2 F 173 177 (fun u0 u1 => p5250 u0 u1 h120)
    have v235:= L3 F 169 177 193 p5253
    have v139:= L2 F 169 177 (fun u0 u1 => p5256 u0 u1 h120)
    have v11:= L2 F 177 193 (fun u0 u1 => p5259 u0 u1 h120)
    have v2158:= L4 F 50 179 182 186 (fun u0 u1 u2 u3 => p5306 u0 h73 h81 u1 u2 u3 h121)
    have v1029:= L4 F 50 179 180 186 (fun u0 u1 u2 u3 => p5307 u0 h73 h81 u1 u2 u3 h121)
    have v885:= L4 F 179 180 182 186 (fun u0 u1 u2 u3 => p5312 h73 h81 u0 u1 u2 u3 h121)
    have v3833:= L4 F 149 181 189 245 p5347
    have v8406:= L4 F 149 165 181 245 p5350
    have v6530:= L7 F 52 164 178 181 184 188 244 p5358
    have v800:= L7 F 52 148 164 178 181 184 188 p5359
    have v688:= L4 F 55 151 183 185 p5377
    have v9921:= L4 F 167 179 183 247 p5384
    have v10108:= L4 F 151 179 183 247 p5386
    have v1167:= L4 F 151 167 183 191 p5389
    have v10106:= L4 F 151 183 191 247 p5392
    have v370:= L4 F 55 151 183 191 p5393
    have v652:= L4 F 55 183 191 247 p5394
    have v446:= L4 F 151 167 183 247 p5395
    have v572:= L4 F 55 151 167 183 p5396
    have v5834:= L4 F 55 151 183 247 p5398
    have v1009:= L7 F 54 166 178 183 184 190 246 p5403
    have v1028:= L7 F 54 150 166 178 183 184 190 p5404
    have v313:= L3 F 181 183 185 (fun u0 u1 u2 => p5412 u0 u1 u2 h124)
    have v710:= L4 F 153 183 185 193 p5415
    have v141:= L3 F 183 185 193 (fun u0 u1 u2 => p5416 u0 u1 u2 h124)
    have v8213:= L4 F 153 169 183 185 p5418
    have v461:= L3 F 169 183 185 (fun u0 u1 u2 => p5419 u0 u1 u2 h124)
    have v93:= L3 F 153 183 185 (fun u0 u1 u2 => p5421 u0 u1 u2 h124)
    have v751:= L3 F 57 183 185 (fun u0 u1 u2 => p5423 u0 u1 u2 h124)
    have v454:= L3 F 181 185 193 (fun u0 u1 u2 => p5426 u0 u1 u2 h124)
    have v945:= L3 F 169 181 185 (fun u0 u1 u2 => p5429 u0 u1 u2 h124)
    have v299:= L3 F 153 181 185 (fun u0 u1 u2 => p5431 u0 u1 u2 h124)
    have v1740:= L4 F 153 169 185 193 p5434
    have v961:= L3 F 169 185 193 (fun u0 u1 u2 => p5435 u0 u1 u2 h124)
    have v15:= L3 F 153 185 193 (fun u0 u1 u2 => p5437 u0 u1 u2 h124)
    have v107:= L3 F 153 169 185 (fun u0 u1 u2 => p5440 u0 u1 u2 h124)
    have v7393:= L3 F 57 153 185 (fun u0 u1 u2 => p5443 u0 u1 u2 h124)
    have v6966:= L7 F 56 152 168 180 182 185 192 p5449
    have v736:= L3 F 187 189 191 p5454
    have v1008:= L3 F 179 187 189 p5458
    have v479:= L3 F 171 187 189 p5461
    have v3484:= L3 F 187 189 251 p5464
    have v6531:= L3 F 179 187 191 p5468
    have v1555:= L3 F 171 187 191 p5471
    have v870:= L3 F 187 191 251 p5474
    have v7789:= L3 F 171 179 187 p5477
    have v7792:= L3 F 179 187 251 p5480
    have v929:= L4 F 181 187 189 193 p5497
    have v173:= L4 F 173 187 189 193 p5498
    have v777:= L4 F 187 189 193 253 p5500
    have v966:= L4 F 61 187 189 193 p5501
    have v6535:= L4 F 173 181 187 189 p5502
    have v9004:= L4 F 173 187 189 253 p5507
    have v557:= L4 F 61 187 189 253 p5511
    have v6995:= L4 F 173 181 189 193 p5512
    have v5505:= L4 F 157 181 189 193 p5513
    have v8100:= L4 F 181 189 193 253 p5514
    have v7687:= L4 F 61 181 189 193 p5515
    have v5504:= L4 F 173 189 193 253 p5517
    have v8090:= L4 F 61 173 189 193 p5518
    have v1569:= L4 F 157 189 193 253 p5519
    have v3708:= L4 F 61 189 193 253 p5521
    have v224:= L7 F 60 156 172 180 186 189 252 p5533
    have v5088:= L7 F 60 156 180 186 189 192 252 p5535
    have v9832:= L4 F 183 187 191 193 p5540
    have v536:= L4 F 175 187 191 193 p5541
    have v5843:= L4 F 187 191 193 255 p5543
    have v778:= L4 F 175 183 191 193 p5545
    have v674:= L4 F 159 183 191 193 p5546
    have v457:= L4 F 183 191 193 255 p5547
    have v6757:= L4 F 159 175 191 193 p5549
    have v1394:= L4 F 63 175 191 193 p5551
    have v5841:= L4 F 159 191 193 255 p5552
    have v3139:= L4 F 63 159 191 193 p5553
    have v1113:= L4 F 175 183 187 191 p5555
    have v708:= L4 F 183 187 191 255 p5557
    have v395:= L4 F 175 187 191 255 p5560
    have v262:= L7 F 62 158 174 182 186 191 254 p5575
    have v1554:= L7 F 62 158 182 186 191 192 254 p5578
    have v631:= L4 F 65 189 191 193 p5587
    have v80:= L7 F 64 160 176 184 188 193 256 p5618
    have v153:= L7 F 64 160 176 184 190 193 256 p5619
    have v7475:= L7 F 64 160 184 188 190 193 256 p5621
    have v713:= L7 F 64 176 184 188 190 193 256 p5622
    have v58:= L7 F 160 176 184 188 190 193 256 p5624
    have v992:= L5 F 72 136 201 216 232 (fun u0 u1 u2 u3 u4 => p5810 u0 u1 h98 h99 u2 u3 u4)
    have v928:= L5 F 72 136 201 208 232 (fun u0 u1 u2 u3 u4 => p5811 u0 u1 h98 h99 u2 u3 u4)
    have v540:= L5 F 72 136 201 208 216 (fun u0 u1 u2 u3 u4 => p5812 u0 u1 h98 h99 u2 u3 u4)
    have v686:= L5 F 72 201 208 216 232 (fun u0 u1 u2 u3 u4 => p5813 u0 h98 h99 u1 u2 u3 u4)
    have v10286:= L5 F 136 201 208 216 232 (fun u0 u1 u2 u3 u4 => p5814 u0 h98 h99 u1 u2 u3 u4)
    have v9378:= L3 F 201 217 233 (fun u0 u1 u2 => p5817 u0 u1 u2 h124)
    have v657:= L4 F 77 205 221 237 p5898
    have v1559:= L5 F 76 140 205 220 236 (fun u0 u1 u2 u3 u4 => p5902 u0 u1 h98 h101 u2 u3 u4)
    have v707:= L5 F 76 140 205 208 236 (fun u0 u1 u2 u3 u4 => p5904 u0 u1 h98 h101 u2 u3 u4)
    have v343:= L5 F 76 140 205 208 220 (fun u0 u1 u2 u3 u4 => p5905 u0 u1 h98 h101 u2 u3 u4)
    have v760:= L5 F 76 205 208 220 236 (fun u0 u1 u2 u3 u4 => p5906 u0 h98 h101 u1 u2 u3 u4)
    have v8748:= L4 F 205 221 237 253 p5910
    have v10093:= L4 F 79 207 223 239 p5943
    have v702:= L5 F 78 142 207 208 238 (fun u0 u1 u2 u3 u4 => p5949 u0 u1 h99 h101 u2 u3 u4)
    have v935:= L5 F 78 142 207 208 222 (fun u0 u1 u2 u3 u4 => p5950 u0 u1 h99 h101 u2 u3 u4)
    have v7935:= L5 F 78 207 208 222 238 (fun u0 u1 u2 u3 u4 => p5951 u0 h99 h101 u1 u2 u3 u4)
    have v952:= L5 F 142 207 208 222 238 (fun u0 u1 u2 u3 u4 => p5952 u0 h99 h101 u1 u2 u3 u4)
    have v3848:= L3 F 207 209 239 (fun u0 u1 u2 => p5954 u0 u1 u2 h120)
    have v571:= L3 F 207 209 225 p5966
    have v295:= L2 F 207 209 (fun u0 u1 => p5968 u0 u1 h120)
    have v465:= L3 F 205 209 225 p5976
    have v506:= L2 F 205 209 (fun u0 u1 => p5978 u0 u1 h120)
    have v685:= L3 F 201 209 225 p5982
    have v656:= L2 F 201 209 (fun u0 u1 => p5984 u0 u1 h120)
    have v6:= L2 F 209 225 (fun u0 u1 => p5987 u0 u1 h120)
    have v5532:= L4 F 149 213 217 245 p6069
    have v88:= L4 F 149 213 221 245 p6075
    have v829:= L4 F 85 213 221 245 p6076
    have v1007:= L4 F 85 149 213 221 p6077
    have v923:= L4 F 85 149 213 245 p6081
    have v10390:= L5 F 84 148 213 220 244 (fun u0 u1 u2 u3 u4 => p6083 u0 u1 h98 h105 u2 u3 u4)
    have v121:= L5 F 84 148 213 216 244 (fun u0 u1 u2 u3 u4 => p6084 u0 u1 h98 h105 u2 u3 u4)
    have v105:= L5 F 84 148 213 216 220 (fun u0 u1 u2 u3 u4 => p6086 u0 u1 h98 h105 u2 u3 u4)
    have v106:= L5 F 84 213 216 220 244 (fun u0 u1 u2 u3 u4 => p6087 u0 h98 h105 u1 u2 u3 u4)
    have v1328:= L4 F 213 217 221 225 p6089
    have v7982:= L3 F 213 217 245 (fun u0 u1 u2 => p6090 u0 u1 u2 h124)
    have v1295:= L4 F 213 221 245 253 p6091
    have v271:= L4 F 151 215 223 247 p6120
    have v142:= L5 F 86 150 215 216 246 (fun u0 u1 u2 u3 u4 => p6129 u0 u1 h99 h105 u2 u3 u4)
    have v120:= L5 F 86 150 215 216 222 (fun u0 u1 u2 u3 u4 => p6131 u0 u1 h99 h105 u2 u3 u4)
    have v116:= L5 F 86 215 216 222 246 (fun u0 u1 u2 u3 u4 => p6132 u0 h99 h105 u1 u2 u3 u4)
    have v537:= L5 F 150 215 216 222 246 (fun u0 u1 u2 u3 u4 => p6133 u0 h99 h105 u1 u2 u3 u4)
    have v9553:= L4 F 215 223 247 255 p6136
    have v84:= L4 F 213 215 217 225 p6137
    have v9061:= L4 F 201 213 215 217 p6138
    have v462:= L3 F 213 215 217 (fun u0 u1 u2 => p6139 u0 u1 u2 h124)
    have v7912:= L4 F 153 215 217 225 p6144
    have v5564:= L3 F 201 215 217 (fun u0 u1 u2 => p6146 u0 u1 u2 h124)
    have v1542:= L2 F 215 217 (fun u0 u1 => p6150 h44 u0 u1 h124)
    have v9218:= L4 F 201 213 217 225 p6152
    have v92:= L3 F 213 217 225 (fun u0 u1 u2 => p6153 u0 u1 u2 h124)
    have v427:= L4 F 153 213 217 225 p6154
    have v8718:= L3 F 213 217 225 (fun u0 u1 u2 => p6155 h44 u0 u1 u2)
    have v1058:= L3 F 201 213 217 (fun u0 u1 u2 => p6156 u0 u1 u2 h124)
    have v1661:= L4 F 153 201 213 217 p6157
    have v14:= L3 F 153 213 217 (fun u0 u1 u2 => p6159 u0 u1 u2 h124)
    have v239:= L2 F 213 217 (fun u0 u1 => p6160 h44 u0 u1 h124)
    have v927:= L3 F 153 213 217 (fun u0 u1 u2 => p6161 h44 u0 u1 u2)
    have v9266:= L3 F 201 217 225 (fun u0 u1 u2 => p6162 u0 u1 u2 h124)
    have v56:= L3 F 153 217 225 (fun u0 u1 u2 => p6165 u0 u1 u2 h124)
    have v9370:= L2 F 217 225 (fun u0 u1 => p6166 h44 u0 u1 h124)
    have v782:= L3 F 153 201 217 (fun u0 u1 u2 => p6168 u0 u1 u2 h124)
    have v1553:= L2 F 201 217 (fun u0 u1 => p6169 h44 u0 u1 h124)
    have v9372:= L3 F 153 201 217 (fun u0 u1 u2 => p6170 h44 u0 u1 u2)
    have v76:= L2 F 153 217 (fun u0 u1 => p6171 h44 u0 u1 h124)
    have v46:= L3 F 219 221 223 p6183
    have v5538:= L3 F 219 223 251 p6202
    have v10385:= L5 F 90 219 220 222 250 (fun u0 u1 u2 u3 u4 => p6220 u0 h101 h105 u1 u2 u3 u4)
    have v74:= L4 F 213 219 221 225 p6225
    have v507:= L4 F 219 221 225 253 p6227
    have v644:= L4 F 205 213 219 221 p6230
    have v243:= L4 F 213 219 221 253 p6231
    have v59:= L4 F 205 213 221 225 p6240
    have v179:= L4 F 213 221 225 253 p6241
    have v39:= L4 F 157 213 221 225 p6242
    have v60:= L4 F 93 213 221 225 p6243
    have v181:= L4 F 205 221 225 253 p6244
    have v478:= L4 F 157 205 221 225 p6245
    have v9542:= L4 F 93 205 221 225 p6246
    have v913:= L4 F 157 221 225 253 p6247
    have v197:= L4 F 93 221 225 253 p6248
    have v5610:= L4 F 93 205 213 221 p6252
    have v369:= L4 F 157 213 221 253 p6253
    have v1350:= L4 F 93 213 221 253 p6254
    have v9550:= L4 F 93 205 221 253 p6257
    have v156:= L4 F 215 219 223 225 p6268
    have v2949:= L4 F 219 223 225 255 p6270
    have v175:= L4 F 207 215 223 225 p6273
    have v622:= L4 F 215 223 225 255 p6274
    have v70:= L4 F 159 215 223 225 p6275
    have v289:= L4 F 95 215 223 225 p6276
    have v208:= L4 F 207 223 225 255 p6277
    have v286:= L4 F 159 207 223 225 p6278
    have v790:= L4 F 95 207 223 225 p6279
    have v162:= L4 F 159 223 225 255 p6280
    have v288:= L4 F 95 223 225 255 p6281
    have v9773:= L4 F 95 159 223 225 p6282
    have v4541:= L4 F 207 215 219 223 p6283
    have v1561:= L4 F 215 219 223 255 p6284
    have v7123:= L4 F 95 215 223 255 p6297
    have v564:= L7 F 94 158 206 214 218 223 254 p6303
    have v6331:= L4 F 209 221 223 225 p6312
    have v531:= L4 F 221 223 225 257 p6313
    have v439:= L4 F 161 221 223 225 p6314
    have v291:= L4 F 97 221 223 225 p6315
    have v694:= L4 F 161 221 225 257 p6333
    have v37:= L7 F 96 160 208 216 220 225 256 p6346
    have v32:= L7 F 96 160 208 216 222 225 256 p6347
    have v762:= L7 F 96 160 216 220 222 225 256 p6349
    have v6248:= L7 F 96 208 216 220 222 225 256 p6351
    have v341:= L7 F 160 208 216 220 222 225 256 p6352
    have v73:= L2 F 201 233 (fun u0 u1 => p6516 u0 u1 h120 h124)
    have v28:= L2 F 169 233 (fun u0 u1 => p6517 u0 u1 h120 h124)
    have v30:= L2 F 105 233 (fun u0 u1 => p6518 u0 u1 h120 h124)
    have v1055:= L3 F 169 201 233 (fun u0 u1 u2 => p6519 u0 u1 u2 h120)
    have v1323:= L3 F 105 169 233 (fun u0 u1 u2 => p6521 u0 u1 u2 h120)
    have v1059:= L3 F 169 201 233 (fun u0 u1 u2 => p6522 u0 u1 u2 h124)
    have v1471:= L3 F 105 169 233 (fun u0 u1 u2 => p6524 u0 u1 u2 h124)
    have v8102:= L2 F 233 257 (fun u0 u1 => p6533 u0 h120 h124 u1)
    have v705:= L3 F 205 237 253 (fun u0 u1 u2 => p6598 u0 u1 h120 u2)
    have v194:= L3 F 173 237 253 (fun u0 u1 u2 => p6599 u0 u1 h120 u2)
    have v442:= L3 F 109 237 253 (fun u0 u1 u2 => p6600 u0 u1 h120 u2)
    have v378:= L3 F 173 205 237 (fun u0 u1 u2 => p6601 u0 u1 u2 h120)
    have v7461:= L3 F 109 205 237 (fun u0 u1 u2 => p6602 u0 u1 u2 h120)
    have v221:= L5 F 108 172 204 237 252 (fun u0 u1 u2 u3 u4 => p6615 u0 u1 u2 h114 h117 u3 u4)
    have v147:= L3 F 175 239 255 (fun u0 u1 u2 => p6632 u0 u1 h120 u2)
    have v431:= L3 F 111 239 255 (fun u0 u1 u2 => p6633 u0 u1 h120 u2)
    have v365:= L3 F 175 207 239 (fun u0 u1 u2 => p6634 u0 u1 u2 h120)
    have v603:= L3 F 111 175 239 (fun u0 u1 u2 => p6636 u0 u1 u2 h120)
    have v188:= L5 F 110 174 206 239 254 (fun u0 u1 u2 u3 u4 => p6657 u0 u1 u2 h115 h117 u3 u4)
    have v9580:= L3 F 239 255 257 (fun u0 u1 u2 => p6664 u0 h120 u1 u2)
    have v1020:= L3 F 233 237 239 (fun u0 u1 u2 => p6665 u0 u1 u2 h120)
    have v881:= L3 F 209 233 239 (fun u0 u1 u2 => p6671 u0 u1 u2 h120)
    have v1791:= L3 F 113 233 239 (fun u0 u1 u2 => p6673 u0 u1 u2 h120)
    have v920:= L3 F 113 233 237 (fun u0 u1 u2 => p6683 u0 u1 u2 h120)
    have v8492:= L3 F 113 177 233 (fun u0 u1 u2 => p6695 u0 u1 u2 h120)
    have v55:= L6 F 112 176 208 232 236 256 (fun u0 u1 u2 u3 u4 u5 => p6700 u0 u1 u2 u3 u4 h120 u5)
    have v104:= L6 F 112 176 208 232 238 256 (fun u0 u1 u2 u3 u4 u5 => p6701 u0 u1 u2 u3 u4 h120 u5)
    have v128:= L6 F 112 176 208 236 238 256 (fun u0 u1 u2 u3 u4 u5 => p6702 u0 u1 u2 u3 u4 h120 u5)
    have v1027:= L6 F 112 176 208 232 236 238 (fun u0 u1 u2 u3 u4 u5 => p6703 u0 u1 u2 u3 u4 u5 h120)
    have v405:= L6 F 112 176 232 236 238 256 (fun u0 u1 u2 u3 u4 u5 => p6704 u0 u1 u2 u3 u4 h120 u5)
    have v616:= L6 F 112 208 232 236 238 256 (fun u0 u1 u2 u3 u4 u5 => p6705 u0 u1 u2 u3 u4 h120 u5)
    have v486:= L6 F 176 208 232 236 238 256 (fun u0 u1 u2 u3 u4 u5 => p6706 u0 u1 u2 u3 u4 h120 u5)
    have v71:= L3 F 213 245 253 (fun u0 u1 u2 => p6768 u0 u1 h124 u2)
    have v578:= L3 F 181 245 253 (fun u0 u1 u2 => p6769 u0 u1 h124 u2)
    have v7600:= L3 F 117 245 253 (fun u0 u1 u2 => p6770 u0 u1 h124 u2)
    have v154:= L3 F 181 213 245 (fun u0 u1 u2 => p6774 u0 u1 u2 h124)
    have v75:= L3 F 117 213 245 (fun u0 u1 u2 => p6775 u0 u1 u2 h124)
    have v387:= L5 F 116 180 212 245 252 (fun u0 u1 u2 u3 u4 => p6788 u0 u1 u2 h114 h121 u3 u4)
    have v125:= L3 F 215 247 255 (fun u0 u1 u2 => p6801 u0 u1 h124 u2)
    have v138:= L3 F 183 247 255 (fun u0 u1 u2 => p6802 u0 u1 h124 u2)
    have v9362:= L3 F 119 247 255 (fun u0 u1 u2 => p6803 u0 u1 h124 u2)
    have v114:= L3 F 183 215 247 (fun u0 u1 u2 => p6807 u0 u1 u2 h124)
    have v82:= L3 F 119 215 247 (fun u0 u1 u2 => p6808 u0 u1 u2 h124)
    have v305:= L3 F 119 183 247 (fun u0 u1 u2 => p6809 u0 u1 u2 h124)
    have v377:= L5 F 118 182 214 247 254 (fun u0 u1 u2 u3 u4 => p6830 u0 u1 u2 h115 h121 u3 u4)
    have v914:= L3 F 245 247 257 (fun u0 u1 u2 => p6838 u0 u1 h124 u2)
    have v347:= L3 F 233 245 247 (fun u0 u1 u2 => p6839 u0 u1 u2 h124)
    have v6724:= L3 F 185 245 247 (fun u0 u1 u2 => p6841 u0 u1 u2 h124)
    have v970:= L3 F 185 233 247 (fun u0 u1 u2 => p6848 u0 u1 u2 h124)
    have v4117:= L3 F 121 233 247 (fun u0 u1 u2 => p6849 u0 u1 u2 h124)
    have v1331:= L3 F 185 245 257 (fun u0 u1 u2 => p6855 u0 u1 h124 u2)
    have v750:= L3 F 185 233 245 (fun u0 u1 u2 => p6858 u0 u1 u2 h124)
    have v4599:= L3 F 121 233 245 (fun u0 u1 u2 => p6859 u0 u1 u2 h124)
    have v1329:= L3 F 185 217 257 (fun u0 u1 u2 => p6866 u0 u1 h124 u2)
    have v48:= L6 F 120 184 216 232 244 256 (fun u0 u1 u2 u3 u4 u5 => p6873 u0 u1 u2 u3 u4 h124 u5)
    have v49:= L6 F 120 184 216 232 246 256 (fun u0 u1 u2 u3 u4 u5 => p6874 u0 u1 u2 u3 u4 h124 u5)
    have v53:= L6 F 120 184 216 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6876 u0 u1 u2 u3 u4 h124 u5)
    have v934:= L6 F 120 184 232 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6877 u0 u1 u2 u3 u4 h124 u5)
    have v828:= L6 F 120 216 232 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6878 u0 u1 u2 u3 u4 h124 u5)
    have v10465:= L6 F 184 216 232 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6879 u0 u1 u2 u3 u4 h124 u5)
    have v5144:= L4 F 187 251 253 255 p6883
    have v7755:= L4 F 123 187 251 253 p6894
    have v609:= L4 F 123 187 251 255 p6904
    have v4755:= L5 F 122 186 251 252 254 (fun u0 u1 u2 u3 u4 => p6919 u0 u1 h117 h121 u2 u3 u4)
    have v440:= L4 F 221 237 245 253 p6948
    have v1281:= L4 F 125 221 245 253 p6952
    have v8700:= L4 F 125 221 237 253 p6955
    have v632:= L7 F 124 188 236 244 250 253 256 p6962
    have v494:= L4 F 223 239 247 255 p6990
    have v911:= L4 F 191 239 247 255 p6991
    have v5648:= L4 F 191 223 247 255 p6993
    have v5503:= L4 F 127 223 239 255 p6997
    have v505:= L7 F 126 190 238 246 250 255 256 p7004
    have v7949:= L3 F 253 255 257 (fun u0 u1 u2 => p7008 h120 u0 u1 u2)
    have v1734:= L4 F 193 253 255 257 p7010
    have v524:= L2 F 255 257 (fun u0 u1 => p7012 h120 h124 u0 u1)
    have v6485:= L3 F 225 255 257 (fun u0 u1 u2 => p7013 u0 h124 u1 u2)
    have v9247:= L3 F 193 255 257 (fun u0 u1 u2 => p7014 u0 h124 u1 u2)
    have v931:= L3 F 225 255 257 (fun u0 u1 u2 => p7016 u0 h120 u1 u2)
    have v1355:= L3 F 193 255 257 (fun u0 u1 u2 => p7017 u0 h120 u1 u2)
    have v6005:= L4 F 193 225 255 257 p7019
    have v354:= L2 F 253 257 (fun u0 u1 => p7022 h120 h124 u0 u1)
    have v763:= L3 F 225 253 257 (fun u0 u1 u2 => p7023 u0 h124 u1 u2)
    have v381:= L3 F 225 253 257 (fun u0 u1 u2 => p7026 u0 h120 u1 u2)
    have v384:= L4 F 193 225 253 257 p7029
    have v9:= L2 F 225 257 (fun u0 u1 => p7032 u0 h120 h124 u1)
    have v44:= L2 F 193 257 (fun u0 u1 => p7033 u0 h120 h124 u1)
    have v137:= L2 F 129 257 (fun u0 u1 => p7034 u0 h120 h124 u1)
    have v371:= L3 F 193 225 257 (fun u0 u1 u2 => p7035 u0 u1 h124 u2)
    have v7497:= L3 F 129 193 257 (fun u0 u1 u2 => p7037 u0 u1 h124 u2)
    have v145:= L3 F 193 225 257 (fun u0 u1 u2 => p7038 u0 u1 h120 u2)
    have v551:= L3 F 129 225 257 (fun u0 u1 u2 => p7039 u0 u1 h120 u2)
    have v4453:= (show Holds F (2^404 ||| (2^406 ||| (2^408 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^456 ||| (2^460 ||| (2^462 ||| (2^468 ||| (2^470 ||| (2^472 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^488 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 408 (fun u2 => grow (f:=F) 422 (fun u3 => grow (f:=F) 424 (fun u4 => grow (f:=F) 426 (fun u5 => grow (f:=F) 428 (fun u6 => grow (f:=F) 430 (fun u7 => grow (f:=F) 434 (fun u8 => grow (f:=F) 436 (fun u9 => grow (f:=F) 438 (fun u10 => grow (f:=F) 440 (fun u11 => grow (f:=F) 444 (fun u12 => grow (f:=F) 446 (fun u13 => grow (f:=F) 448 (fun u14 => grow (f:=F) 456 (fun u15 => grow (f:=F) 460 (fun u16 => grow (f:=F) 462 (fun u17 => grow (f:=F) 468 (fun u18 => grow (f:=F) 470 (fun u19 => grow (f:=F) 472 (fun u20 => grow (f:=F) 476 (fun u21 => grow (f:=F) 478 (fun u22 => grow (f:=F) 480 (fun u23 => grow (f:=F) 488 (fun u24 => grow (f:=F) 492 (fun u25 => grow (f:=F) 494 (fun u26 => grow (f:=F) 496 (fun u27 => grow (f:=F) 500 (fun u28 => grow (f:=F) 502 (fun u29 => grow (f:=F) 504 (fun u30 => grow (f:=F) 506 (fun u31 => grow (f:=F) 508 (fun u32 => grow (f:=F) 510 (fun u33 => grow (f:=F) 512 (fun u34 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 => p7052 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 h226 h227 u15 h229 u16 u17 h233 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34)))))))))))))))))))))))))))))))))))))
    have v4004:= (show Holds F (2^404 ||| (2^406 ||| (2^408 ||| (2^420 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^456 ||| (2^460 ||| (2^462 ||| (2^468 ||| (2^470 ||| (2^472 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^488 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 408 (fun u2 => grow (f:=F) 420 (fun u3 => grow (f:=F) 424 (fun u4 => grow (f:=F) 426 (fun u5 => grow (f:=F) 428 (fun u6 => grow (f:=F) 430 (fun u7 => grow (f:=F) 434 (fun u8 => grow (f:=F) 436 (fun u9 => grow (f:=F) 438 (fun u10 => grow (f:=F) 440 (fun u11 => grow (f:=F) 444 (fun u12 => grow (f:=F) 446 (fun u13 => grow (f:=F) 448 (fun u14 => grow (f:=F) 456 (fun u15 => grow (f:=F) 460 (fun u16 => grow (f:=F) 462 (fun u17 => grow (f:=F) 468 (fun u18 => grow (f:=F) 470 (fun u19 => grow (f:=F) 472 (fun u20 => grow (f:=F) 476 (fun u21 => grow (f:=F) 478 (fun u22 => grow (f:=F) 480 (fun u23 => grow (f:=F) 488 (fun u24 => grow (f:=F) 492 (fun u25 => grow (f:=F) 494 (fun u26 => grow (f:=F) 496 (fun u27 => grow (f:=F) 500 (fun u28 => grow (f:=F) 502 (fun u29 => grow (f:=F) 504 (fun u30 => grow (f:=F) 506 (fun u31 => grow (f:=F) 508 (fun u32 => grow (f:=F) 510 (fun u33 => grow (f:=F) 512 (fun u34 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 => p7053 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 h226 h227 u15 h229 u16 u17 h233 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34)))))))))))))))))))))))))))))))))))))
    have v10087:= (show Holds F (2^404 ||| (2^406 ||| (2^408 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^456 ||| (2^460 ||| (2^462 ||| (2^468 ||| (2^470 ||| (2^472 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^488 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 408 (fun u2 => grow (f:=F) 420 (fun u3 => grow (f:=F) 422 (fun u4 => grow (f:=F) 424 (fun u5 => grow (f:=F) 428 (fun u6 => grow (f:=F) 430 (fun u7 => grow (f:=F) 434 (fun u8 => grow (f:=F) 436 (fun u9 => grow (f:=F) 438 (fun u10 => grow (f:=F) 440 (fun u11 => grow (f:=F) 444 (fun u12 => grow (f:=F) 446 (fun u13 => grow (f:=F) 448 (fun u14 => grow (f:=F) 456 (fun u15 => grow (f:=F) 460 (fun u16 => grow (f:=F) 462 (fun u17 => grow (f:=F) 468 (fun u18 => grow (f:=F) 470 (fun u19 => grow (f:=F) 472 (fun u20 => grow (f:=F) 476 (fun u21 => grow (f:=F) 478 (fun u22 => grow (f:=F) 480 (fun u23 => grow (f:=F) 488 (fun u24 => grow (f:=F) 492 (fun u25 => grow (f:=F) 494 (fun u26 => grow (f:=F) 496 (fun u27 => grow (f:=F) 500 (fun u28 => grow (f:=F) 502 (fun u29 => grow (f:=F) 504 (fun u30 => grow (f:=F) 506 (fun u31 => grow (f:=F) 508 (fun u32 => grow (f:=F) 510 (fun u33 => grow (f:=F) 512 (fun u34 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 => p7055 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 h226 h227 u15 h229 u16 u17 h233 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34)))))))))))))))))))))))))))))))))))))
    have v9914:= (show Holds F (2^404 ||| (2^406 ||| (2^408 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^456 ||| (2^460 ||| (2^462 ||| (2^468 ||| (2^470 ||| (2^472 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 408 (fun u2 => grow (f:=F) 420 (fun u3 => grow (f:=F) 422 (fun u4 => grow (f:=F) 424 (fun u5 => grow (f:=F) 426 (fun u6 => grow (f:=F) 428 (fun u7 => grow (f:=F) 430 (fun u8 => grow (f:=F) 434 (fun u9 => grow (f:=F) 436 (fun u10 => grow (f:=F) 438 (fun u11 => grow (f:=F) 440 (fun u12 => grow (f:=F) 444 (fun u13 => grow (f:=F) 446 (fun u14 => grow (f:=F) 448 (fun u15 => grow (f:=F) 456 (fun u16 => grow (f:=F) 460 (fun u17 => grow (f:=F) 462 (fun u18 => grow (f:=F) 468 (fun u19 => grow (f:=F) 470 (fun u20 => grow (f:=F) 472 (fun u21 => grow (f:=F) 476 (fun u22 => grow (f:=F) 478 (fun u23 => grow (f:=F) 480 (fun u24 => grow (f:=F) 492 (fun u25 => grow (f:=F) 494 (fun u26 => grow (f:=F) 496 (fun u27 => grow (f:=F) 500 (fun u28 => grow (f:=F) 502 (fun u29 => grow (f:=F) 504 (fun u30 => grow (f:=F) 506 (fun u31 => grow (f:=F) 508 (fun u32 => grow (f:=F) 510 (fun u33 => grow (f:=F) 512 (fun u34 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 => p7078 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 h226 h227 u16 h229 u17 u18 h233 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34)))))))))))))))))))))))))))))))))))))
    have v4061:= (show Holds F (2^404 ||| (2^406 ||| (2^408 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^456 ||| (2^460 ||| (2^462 ||| (2^468 ||| (2^470 ||| (2^472 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^488 ||| (2^492 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 408 (fun u2 => grow (f:=F) 420 (fun u3 => grow (f:=F) 422 (fun u4 => grow (f:=F) 424 (fun u5 => grow (f:=F) 426 (fun u6 => grow (f:=F) 428 (fun u7 => grow (f:=F) 430 (fun u8 => grow (f:=F) 434 (fun u9 => grow (f:=F) 436 (fun u10 => grow (f:=F) 438 (fun u11 => grow (f:=F) 440 (fun u12 => grow (f:=F) 444 (fun u13 => grow (f:=F) 446 (fun u14 => grow (f:=F) 448 (fun u15 => grow (f:=F) 456 (fun u16 => grow (f:=F) 460 (fun u17 => grow (f:=F) 462 (fun u18 => grow (f:=F) 468 (fun u19 => grow (f:=F) 470 (fun u20 => grow (f:=F) 472 (fun u21 => grow (f:=F) 476 (fun u22 => grow (f:=F) 478 (fun u23 => grow (f:=F) 480 (fun u24 => grow (f:=F) 488 (fun u25 => grow (f:=F) 492 (fun u26 => grow (f:=F) 496 (fun u27 => grow (f:=F) 500 (fun u28 => grow (f:=F) 502 (fun u29 => grow (f:=F) 504 (fun u30 => grow (f:=F) 506 (fun u31 => grow (f:=F) 508 (fun u32 => grow (f:=F) 510 (fun u33 => grow (f:=F) 512 (fun u34 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 => p7080 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 h226 h227 u16 h229 u17 u18 h233 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34)))))))))))))))))))))))))))))))))))))
    have v413:= L2 F 20 405 p7089
    have v642:= L2 F 22 407 p7091
    have v9934:= L2 F 150 407 p7092
    have v517:= L2 F 24 409 p7093
    have v509:= L2 F 164 421 p7096
    have v9915:= L2 F 38 423 p7097
    have v639:= L2 F 166 423 p7098
    have v417:= L2 F 168 425 p7100
    have v879:= L2 F 42 427 p7101
    have v882:= L2 F 170 427 p7102
    have v350:= L2 F 44 429 p7103
    have v513:= L2 F 46 431 p7105
    have v10090:= L2 F 174 431 p7106
    have v514:= L2 F 178 435 p7108
    have v420:= L2 F 180 437 p7110
    have v1112:= L2 F 54 439 p7111
    have v886:= L2 F 182 439 p7112
    have v519:= L2 F 184 441 p7114
    have v422:= L2 F 60 445 p7115
    have v643:= L2 F 62 447 p7117
    have v1111:= L2 F 190 447 p7118
    have v888:= L2 F 64 449 p7119
    have v1115:= L2 F 192 449 p7120
    have v418:= L2 F 200 457 p7126
    have v414:= L2 F 204 461 p7130
    have v10088:= L2 F 78 463 p7131
    have v510:= L2 F 206 463 p7132
    have v516:= L2 F 84 469 p7135
    have v887:= L2 F 86 471 p7137
    have v1114:= L2 F 214 471 p7138
    have v518:= L2 F 216 473 p7140
    have v648:= L2 F 92 477 p7141
    have v903:= L2 F 220 477 p7142
    have v521:= L2 F 94 479 p7143
    have v4075:= L2 F 222 479 p7144
    have v1116:= L2 F 96 481 p7145
    have v647:= L2 F 224 481 p7146
    have v520:= L2 F 104 489 p7147
    have v10019:= L2 F 108 493 p7149
    have v511:= L2 F 236 493 p7150
    have v901:= L2 F 110 495 p7151
    have v880:= L2 F 238 495 p7152
    have v512:= L2 F 112 497 p7153
    have v904:= L2 F 116 501 p7155
    have v645:= L2 F 244 501 p7156
    have v646:= L2 F 118 503 p7157
    have v4592:= L2 F 246 503 p7158
    have v515:= L2 F 120 505 p7159
    have v1700:= L2 F 122 507 p7161
    have v1701:= L2 F 250 507 p7162
    have v421:= L2 F 252 509 p7164
    have v416:= L2 F 254 511 p7166
    have v419:= L2 F 128 513 p7167
    have v8248:= L5 F 21 97 113 149 225 (fun u0 u1 u2 u3 u4 => p7847 u0 u1 u2 u3 u4 h120)
    have v8410:= L4 F 21 113 121 149 (fun u0 u1 u2 u3 => p7884 u0 u1 u2 u3 h120 h124)
    have v10260:= L6 F 25 41 65 153 169 193 p8693
    have v10501:= L6 F 25 65 111 153 193 239 p8994
    have v1031:= L5 F 25 65 113 153 193 (fun u0 u1 u2 u3 u4 => p8995 u0 u1 u2 u3 u4 h120)
    have v10504:= L5 F 25 65 121 153 193 (fun u0 u1 u2 u3 u4 => p8998 u0 u1 u2 u3 u4 h124)
    have v5377:= L5 F 37 65 113 165 193 (fun u0 u1 u2 u3 u4 => p9625 u0 u1 u2 u3 u4 h120)
    have v600:= L5 F 39 65 113 167 193 (fun u0 u1 u2 u3 u4 => p10220 u0 u1 u2 u3 u4 h120)
    have v675:= L5 F 41 65 113 169 193 (fun u0 u1 u2 u3 u4 => p10781 u0 u1 u2 u3 u4 h120)
    have v1668:= L6 F 41 65 119 169 193 247 p10783
    have v623:= L6 F 55 65 97 183 193 225 p13485
    have v2036:= L5 F 55 65 113 183 193 (fun u0 u1 u2 u3 u4 => p13489 u0 u1 u2 u3 u4 h120)
    have v818:= L5 F 55 65 121 183 193 (fun u0 u1 u2 u3 u4 => p13492 u0 u1 u2 u3 u4 h124)
    have v6882:= L5 F 55 87 121 183 215 (fun u0 u1 u2 u3 u4 => p13663 u0 u1 u2 u3 u4 h124)
    have v8538:= L5 F 61 97 113 189 225 (fun u0 u1 u2 u3 u4 => p14386 u0 u1 u2 u3 u4 h120)
    have v2732:= L5 F 63 97 113 191 225 (fun u0 u1 u2 u3 u4 => p14686 u0 u1 u2 u3 u4 h120)
    have v2897:= L6 F 65 77 97 193 205 225 p14842
    have v5411:= L5 F 65 85 113 193 213 (fun u0 u1 u2 u3 u4 => p14897 u0 u1 u2 u3 u4 h120)
    have v921:= L5 F 65 93 113 193 221 (fun u0 u1 u2 u3 u4 => p14939 u0 u1 u2 u3 u4 h120)
    have v5407:= L5 F 65 95 113 193 223 (fun u0 u1 u2 u3 u4 => p14951 u0 u1 u2 u3 u4 h120)
    have v3331:= L6 F 65 97 111 193 225 239 p14961
    have v340:= L5 F 65 97 113 193 225 (fun u0 u1 u2 u3 u4 => p14962 u0 u1 u2 u3 u4 h120)
    have v857:= L6 F 65 97 119 193 225 247 p14964
    have v858:= L5 F 65 97 121 193 225 (fun u0 u1 u2 u3 u4 => p14965 u0 u1 u2 u3 u4 h124)
    have v2028:= L5 F 65 111 113 193 239 (fun u0 u1 u2 u3 u4 => p14989 u0 u1 u2 u3 u4 h120)
    have v5396:= L5 F 65 113 119 193 247 (fun u0 u1 u2 u3 u4 => p14998 u0 u1 u2 u3 h120 u4)
    have v803:= L4 F 65 113 121 193 (fun u0 u1 u2 u3 => p14999 u0 u1 u2 u3 h120 h124)
    have v3268:= L5 F 79 97 121 207 225 (fun u0 u1 u2 u3 u4 => p16173 u0 u1 u2 u3 u4 h124)
    have v8253:= L5 F 97 113 117 225 245 (fun u0 u1 u2 u3 u4 => p16856 u0 u1 u2 u3 h120 u4)
    have v2703:= L5 F 97 113 119 225 247 (fun u0 u1 u2 u3 u4 => p16857 u0 u1 u2 u3 h120 u4)
    have v617:= L4 F 97 113 121 225 (fun u0 u1 u2 u3 => p16858 u0 u1 u2 u3 h120 h124)
    have v4:= L2 F 24 152 (fun u0 u1 => p17171 u0 u1 h97)
    have v2:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
    have v8089:= L4 F 44 52 172 180 p17236
    have v17:= L2 F 44 172 (fun u0 u1 => p17240 u0 u1 h97)
    have v13:= L2 F 46 174 (fun u0 u1 => p17255 u0 u1 h97)
    have v7:= L2 F 52 180 (fun u0 u1 => p17269 u0 u1 h97)
    have v8:= L2 F 54 182 (fun u0 u1 => p17282 u0 u1 h97)
    have v5:= L2 F 64 192 (fun u0 u1 => p17294 u0 u1 h97)
    have v36:= L2 F 72 200 (fun u0 u1 => p17306 u0 h97 u1)
    have v16:= L2 F 76 204 (fun u0 u1 => p17308 u0 h97 u1)
    have v20:= L2 F 78 206 (fun u0 u1 => p17310 u0 h97 u1)
    have v3:= L2 F 84 212 (fun u0 u1 => p17312 u0 h97 u1)
    have v23:= L2 F 86 214 (fun u0 u1 => p17314 u0 h97 u1)
    have v10:= L2 F 96 224 (fun u0 u1 => p17316 u0 h97 u1)
    have v0:= L2 F 124 252 (fun u0 u1 => p17322 u0 h97 u1)
    have v1:= L2 F 126 254 (fun u0 u1 => p17324 u0 h97 u1)
    have v1541:= L4 F 72 86 200 214 p17328
    have v1100:= L4 F 76 84 204 212 p17335
    have v5609:= L4 F 76 124 204 252 p17340
    have v1649:= L4 F 78 86 206 214 p17343
    have v1064:= L2 F 4 516 (fun u0 u1 => p18043 u0 h66 u1)
    have v1065:= L2 F 517 1322 p18045
    have v724:= L2 F 6 518 (fun u0 u1 => p18064 u0 h67 u1)
    have v9277:= L2 F 1323 1342 p18065
    have v9276:= L2 F 519 1342 p18066
    have v1068:= L3 F 519 1323 1344 p18068
    have v9281:= L2 F 1343 1364 (fun u0 u1 => p18089 h261 u0 u1)
    have v1066:= L2 F 1345 1366 (fun u0 u1 => p18091 h261 u0 u1)
    have v9282:= L2 F 1365 1384 p18109
    have v1067:= L2 F 1367 1386 p18111
    have v9298:= L2 F 1385 1406 (fun u0 u1 => p18133 h265 u0 u1)
    have v1070:= L2 F 1387 1408 (fun u0 u1 => p18135 h265 u0 u1)
    have v9299:= L2 F 1407 1426 p18153
    have v1071:= L2 F 1409 1428 p18155
    have v1089:= L3 F 28 156 540 p18169
    have v398:= L2 F 1427 1446 p18174
    have v726:= L2 F 1429 1448 p18176
    have v1075:= L3 F 541 1427 1448 p18177
    have v730:= L3 F 30 158 542 p18190
    have v9302:= L2 F 1447 1466 p18195
    have v727:= L2 F 1449 1468 p18197
    have v9334:= L3 F 543 1447 1468 p18198
    have v1074:= L3 F 543 1449 1470 p18200
    have v9303:= L2 F 1467 1488 (fun u0 u1 => p18219 h273 u0 u1)
    have v1076:= L2 F 1469 1490 (fun u0 u1 => p18221 h273 u0 u1)
    have v9306:= L2 F 1471 1492 (fun u0 u1 => p18223 h273 u0 u1)
    have v9309:= L2 F 1489 1508 p18239
    have v1077:= L2 F 1491 1510 p18241
    have v9307:= L2 F 1493 1512 p18243
    have v9310:= L2 F 1509 1528 p18260
    have v277:= L2 F 1511 1530 p18262
    have v9311:= L2 F 1513 1532 p18264
    have v9313:= L2 F 1529 1548 p18281
    have v1078:= L2 F 1531 1550 p18283
    have v9312:= L2 F 1533 1552 p18285
    have v9314:= L2 F 1549 1568 p18302
    have v1079:= L2 F 1551 1570 p18304
    have v499:= L2 F 1553 1572 p18306
    have v5542:= L2 F 1569 1588 p18323
    have v728:= L2 F 1571 1590 p18325
    have v9316:= L2 F 1573 1592 p18327
    have v664:= L3 F 58 186 570 p18337
    have v9315:= L2 F 1591 1610 p18346
    have v5543:= L3 F 571 1589 1610 p18347
    have v9317:= L2 F 1593 1612 p18348
    have v1080:= L3 F 571 1591 1612 p18349
    have v9318:= L2 F 1611 1630 p18367
    have v1081:= L2 F 1613 1632 p18369
    have v9319:= L2 F 1631 1650 p18388
    have v1082:= L2 F 1633 1652 p18390
    have v9321:= L2 F 1651 1670 p18409
    have v1083:= L2 F 1653 1672 p18411
    have v9322:= L2 F 1671 1690 p18430
    have v1084:= L2 F 1673 1692 p18432
    have v9323:= L2 F 1691 1710 p18451
    have v1085:= L2 F 1693 1712 p18453
    have v9324:= L2 F 1711 1730 p18472
    have v1086:= L2 F 1713 1732 p18474
    have v9325:= L2 F 1731 1750 p18493
    have v1087:= L2 F 1733 1752 p18495
    have v729:= L3 F 90 218 602 p18505
    have v9326:= L3 F 603 1751 1772 p18517
    have v1088:= L3 F 603 1753 1774 p18519
    have v9327:= L2 F 1773 1792 p18537
    have v383:= L2 F 1775 1794 p18539
    have v562:= L2 F 100 612 (fun u0 u1 => p18547 u0 h114 u1)
    have v7382:= L2 F 1795 1814 p18560
    have v9328:= L3 F 613 1793 1814 p18561
    have v725:= L3 F 613 1795 1816 p18563
    have v667:= L2 F 102 614 (fun u0 u1 => p18568 u0 h115 u1)
    have v1072:= L2 F 1817 1836 p18583
    have v937:= L3 F 615 1815 1836 p18584
    have v9287:= L3 F 615 1817 1838 p18586
    have v430:= L2 F 106 618 (fun u0 u1 => p18589 u0 h117 u1)
    have v530:= L3 F 619 1837 1858 p18607
    have v9289:= L2 F 619 1839 (fun u0 u1 => p18609 u0 u1 h930)
    have v662:= L2 F 1859 1878 p18627
    have v660:= L2 F 114 626 (fun u0 u1 => p18631 u0 h121 u1)
    have v661:= L2 F 627 1879 (fun u0 u1 => p18651 u0 u1 h950)
    have v862:= R v707 v463 70
    have v283:= R (R v102 v30 52) v28 84
    have v951:= R v37 v12 80
    have v455:= R v254 (R v205 v388 129) 177
    have v185:= R (R v104 v28 116) v9 128
    have v360:= R v9142 (R v87 v9141 92) 75
    have v432:= R v105 (R v106 v9283 122) 74
    have v968:= R v254 v388 177
    have v206:= R (R v68 v9501 4) v1098 18
    have v915:= R v1027 (R v55 v9580 128) 119
    have v1032:= R (R (R (R v86 v8213 92) v34 68) v56 108) v12 80
    have v217:= R (R v242 v28 116) v139 88
    have v467:= R (R v86 v56 108) v12 80
    have v99:= R (R v23 v1322 43) v1321 107
    have v634:= R (R v242 v1323 116) v139 88
    have v783:= R (R v13 v1588 87) v788 23
    have v785:= R v165 (R v54 v590 191) 167
    have v391:= R (R v25 v5841 79) v5843 93
    have v529:= R (R (R v37 v179 110) v381 128) v6 104
    have v773:= R v142 (R v120 v9553 111) 123
    have v651:= R v170 (R v68 v641 148) 154
    have v309:= R (R v25 v674 79) v9832 93
    have v720:= R v1089 (R v730 (R v1075 v1074 724) 271) 270
    have v948:= R v324 v255 150
    have v843:= R v253 v333 151
    have v748:= R v244 v99 11
    have v83:= R v153 (R v80 v736 94) 95
    have v196:= R (R v153 v15 92) v27 80
    have v386:= R (R v29 v166 30) v167 54
    have v480:= R (R (R (R (R v29 v1279 58) v1281 126) v749 46) v195 54) v19 30
    have v423:= R (R v25 v1569 78) v777 93
    have v852:= R v253 v146 7
    have v525:= R (R v68 v426 52) v905 24
    have v344:= R v17 (R v7 (R v5490 v926 18) 26) 22
    have v373:= R (R v17 v926 22) v5496 86
    have v332:= R (R (R v32 v622 111) v931 128) v6 104
    have v680:= R (R v54 v603 55) v5503 127
    have v668:= R (R v25 v5505 78) v929 93
    have v172:= R (R v37 v59 110) v427 108
    have v67:= R v5508 (R v259 v251 24) 16
    have v526:= R v662 (R v660 v661 313) 939
    have v615:= R (R v104 v931 128) v6 104
    have v200:= R (R v104 v145 128) v6 104
    have v805:= R v254 (R v298 v5517 141) 177
    have v134:= R (R (R (R v805 v330 29) v252 45) v135 53) v273 57
    have v932:= R v205 v663 129
    have v464:= R v298 v932 141
    have v601:= R (R (R v807 (R v108 (R (R v464 v428 2) v481 45) 34) 37) v220 6) v5527 40
    have v681:= R (R v112 v459 64) v98 24
    have v372:= R v408 (R v353 v479 94) 85
    have v111:= R (R v55 v9 128) v28 116
    have v860:= R v429 v50 148
    have v1013:= R (R (R v67 v860 160) v95 19) v187 31
    have v210:= R (R v120 v225 111) v189 75
    have v57:= R (R (R (R v5609 v5610 102) (R (R (R (R v1100 v938 38) v9550 102) v9552 42) v1350 106) 126) v938 38) v5620 62
    have v944:= R v48 v28 116
    have v213:= R v3 (R (R (R (R (R v5 (R v2 (R v7 (R (R (R v432 (R (R (R v2 (R v36 (R (R v36 (R (R v2 (R (R v992 v1059 116) v5564 108) 84) v666 20) 100) v669 68) 100) 84) v666 20) (R (R v5 (R (R (R v10 (R (R (R (R v80 (R v153 (R v668 v210 79) 95) 94) v74 109) v371 128) v79 80) 112) v131 43) v237 48) 96) v462 108) 36) 110) v235 88) v462 108) 90) 84) 96) v5743 26) v666 20) v5746 92) v941 32) 106
    have v946:= R v116 v622 111
    have v268:= R v946 v125 123
    have v947:= R v672 v434 11
    have v682:= R v116 (R v142 (R v947 v70 79) 75) 111
    have v965:= R v10 (R (R v3 (R (R (R (R v944 v9 128) v945 92) v154 122) v84 108) 106) v435 60) 112
    have v169:= R (R (R v32 v6 104) v145 128) v79 80
    have v495:= R (R (R v153 v6005 128) v391 95) v79 80
    have v964:= R (R v436 v12 76) v231 78
    have v957:= R v37 v6 104
    have v955:= R v0 (R (R (R v29 (R (R (R v111 v6 104) v139 88) v264 118) 54) v480 56) v19 30) 62
    have v959:= R v6248 (R v762 v679 80) 104
    have v962:= R v3 (R v121 (R v106 (R (R v7 (R (R v436 v678 76) v437 10) 26) v39 78) 110) 74) 106
    have v956:= R v54 v129 191
    have v960:= R v3 (R v10 (R (R v105 (R v959 (R (R (R v25 v70 79) v156 109) v958 78) 111) 74) v84 108) 112) 106
    have v683:= R (R v7 (R v3 (R v10 (R (R (R (R (R v3 (R v10 (R (R v5 (R (R (R (R (R (R v80 (R v960 (R (R (R v25 (R v169 v70 111) 79) v74 109) v39 78) 110) 94) v83 93) v371 128) v79 80) v961 92) v235 88) 96) v84 108) 112) 106) (R (R (R (R v1 (R (R (R v106 (R v105 (R (R (R v0 (R (R (R (R (R v142 (R v116 (R (R (R (R (R v539 (R v20 (R (R (R (R v67 (R v54 (R (R (R v200 v28 116) v396 119) v235 88) 55) 96) (R (R v681 v956 160) v241 55) 56) v963 191) v538 160) 39) 140) v289 47) v175 103) v678 76) v434 11) 111) 75) (R v10 (R v957 v914 128) 112) 123) v41 64) v19 30) v964 80) 62) v437 10) v71 126) 74) 122) (R v10 (R v3 (R (R (R v1 (R (R (R v7 (R (R (R v0 (R (R (R (R v3 (R v10 (R (R v16 (R (R (R (R v7 (R (R v120 (R v116 (R v962 (R (R v0 (R (R v10 (R (R (R v1 (R (R (R v955 (R (R (R v67 (R (R v112 (R (R (R v169 (R v200 (R v13 (R v680 v289 47) 87) 119) 111) v155 23) v235 88) 24) v681 56) 96) v133 191) v47 160) 190) v41 64) v31 31) 63) v125 127) v347 116) 112) v19 30) 62) v75 58) 122) 123) 75) v84 108) 26) v124 16) v60 46) v179 126) 38) v59 102) 112) 106) (R (R (R (R v20 (R (R (R v121 (R (R v436 (R (R v944 v531 128) v6321 92) 76) v437 10) 74) (R (R v16 (R (R (R v955 v75 58) v60 46) v179 126) 38) v59 102) 122) (R v1 (R (R (R v67 (R (R v54 (R (R v185 v396 119) v235 88) 55) v681 56) 96) v133 191) v47 160) 63) 190) 39) v6331 104) v289 47) v175 103) 111) v41 64) v19 30) 62) v179 126) v39 78) 26) v124 16) v31 31) 63) v268 127) v84 108) 106) 112) 110) v31 31) 63) v268 127) v131 43) v124 16) 32) v435 60) v213 28) v84 108) 112) 106) 26) v965 90
    have v265:= R v3 (R v10 (R (R (R v36 (R (R v540 v669 68) v685 104) 100) (R v3 (R v10 (R (R v683 (R (R (R v5 (R (R (R (R (R (R v80 (R v960 (R (R (R v5 (R (R (R (R v153 (R v25 (R (R v537 v189 75) v70 111) 79) 95) v83 93) v79 80) v235 88) 96) v74 109) v39 78) 110) 94) v83 93) v371 128) v79 80) v961 92) v235 88) 96) (R v683 (R v10 (R v3 (R (R (R (R v7 (R (R v1 (R (R (R v142 (R v0 (R v962 v71 122) 126) 75) (R (R v3 (R (R (R (R (R (R (R (R v142 (R v116 (R (R (R (R v49 (R (R (R (R v3 (R (R (R v67 (R v105 (R (R v539 v437 10) v538 140) 74) 160) v531 110) v371 96) 106) v124 16) (R v105 v678 74) 76) v531 110) 128) v28 116) (R (R (R v682 v461 91) v107 76) v82 123) 92) v434 11) 111) 75) v41 64) v397 43) v6414 31) v213 28) v82 123) (R (R (R (R v1 v946 127) v6036 123) v6038 43) v907 63) 60) v84 108) 106) v19 30) 62) v397 43) 63) (R v683 (R v10 (R v3 (R (R v268 v6422 43) v84 108) 106) 112) 59) 127) 26) v965 90) v82 123) v84 108) 106) 112) 59) 32) v82 123) 59) v84 108) 112) 106) 36) v84 108) 112) 106
    have v236:= R v3 (R v10 (R v36 (R (R (R v686 v73 116) v84 108) v685 104) 100) 112) 106
    have v974:= R v142 (R v682 v688 91) 75
    have v690:= R (R v7 v437 26) v6481 90
    have v176:= R v5 (R v153 v145 128) 96
    have v816:= R v130 (R v112 (R v58 v966 94) 30) 96
    have v973:= R v236 v435 36
    have v815:= R v1 (R (R (R v2 (R (R (R v112 (R (R (R v68 (R v102 (R (R v54 (R v201 (R (R (R (R v205 (R (R v968 v273 57) v969 53) 129) v282 3) v222 51) v257 50) 61) 55) v206 2) 19) 18) v129 191) v50 148) 160) v19 30) v22 24) 20) v31 31) v41 64) 63
    have v633:= R (R v2 (R (R v13 (R (R (R (R v102 v843 148) v146 7) v117 55) v95 19) 23) v22 24) 20) v31 31
    have v689:= R v130 (R (R v816 v536 95) v454 92) 96
    have v611:= R (R (R v13 (R v104 v89 88) 87) v396 119) v117 23
    have v302:= R v436 v690 10
    have v441:= R v236 (R v3 (R v10 (R (R (R (R v32 (R v37 (R (R (R (R v25 (R (R v5 (R (R v83 (R (R (R (R v121 (R (R v974 v131 43) v6724 123) 122) v302 74) v15 76) v454 90) 92) v11 88) 96) (R v10 (R v3 (R (R (R (R (R v32 (R (R v37 (R (R (R v25 (R (R v20 (R (R (R v1 (R (R v0 (R v236 (R (R v2 (R (R (R (R (R (R (R v3 (R v10 (R (R (R v0 (R (R v1 (R (R (R (R v2 (R (R (R (R (R (R v37 (R (R v16 (R v32 (R (R (R (R v25 (R (R v20 (R (R (R v633 (R (R (R (R (R v3 (R v10 (R (R (R v1 (R (R (R v32 (R (R v20 (R v633 (R (R (R v0 (R (R (R v2 (R (R (R v37 (R (R v16 (R (R (R (R v25 (R (R v236 (R (R v7 (R (R v121 (R (R (R (R v539 (R (R (R v142 (R v689 (R (R (R v68 (R v102 (R v54 (R (R (R (R (R v128 (R v104 (R (R (R v221 (R (R (R (R v203 (R v6530 v6531 89) 95) v570 82) v6535 94) v240 85) 86) v970 92) v264 54) 116) 118) v241 56) v376 83) v95 23) v680 119) 55) 19) 18) v129 191) v50 148) 160) 123) v434 75) v131 43) 11) (R v1 (R (R (R v112 (R v54 (R v130 (R (R (R (R (R v58 (R v13 v536 87) 95) v454 92) v11 88) v117 23) v966 94) 96) 55) 30) v963 191) v538 160) 63) 140) v971 76) v690 10) 74) v154 122) 90) v815 26) 36) v289 47) 93) v70 79) v39 78) v156 109) 38) v59 102) 110) v124 16) v22 24) 20) v31 31) v41 64) 62) v529 126) v89 88) 87) 39) v175 103) 111) v9 128) v6 104) 63) v332 127) v84 108) 112) 106) v265 84) v213 28) (R (R (R (R (R v112 (R (R v7 v19 26) v689 90) 30) (R (R (R v142 (R v2 (R (R v0 (R (R (R v68 (R v102 (R (R (R v682 (R (R v53 (R (R (R v7 (R (R (R (R v29 (R v205 (R v968 v337 53) 129) 54) v257 50) v206 2) v19 30) 26) v75 58) v154 90) 122) v972 92) 76) v282 3) v6612 91) 19) 18) v47 190) v50 148) 62) v22 24) 20) 75) v82 123) v84 108) 160) v315 51) v397 43) v274 57) 59) v89 88) 87) v213 28) v60 46) 39) v175 103) 93) v70 79) v39 78) v156 109) 111) 38) v59 102) 110) v9 128) v973 60) v6 104) v124 16) v22 24) 20) v265 84) v31 31) v41 64) 63) v332 127) 62) v529 126) v84 108) 112) 106) (R (R (R (R v1 (R (R v20 (R (R v130 (R v112 (R (R v200 (R (R (R v7 (R v188 v689 87) 90) v396 55) v19 26) 119) v11 88) 30) 96) v9 128) 39) v41 64) 63) (R (R (R v54 (R (R (R v142 (R v49 (R v974 v972 76) 92) 75) v397 43) v82 123) 59) v611 55) v129 191) 160) v426 56) v691 116) 52) v41 64) v31 31) v22 24) v124 16) v213 28) 20) v265 84) 36) 62) v529 126) 63) v332 127) v289 47) 39) v175 103) 93) v70 79) v39 78) 110) v156 109) 111) v9 128) v973 60) v6 104) v84 108) 106) 112) 32) 93) v39 78) v70 79) v156 109) 110) 111) v9 128) v6 104) v84 108) 112) 106) 36
    have v94:= R (R v25 v6757 79) v536 93
    have v865:= R v16 v195 38
    have v744:= R (R (R v0 v865 62) v59 102) v179 126
    have v977:= R v1 (R v268 v131 43) 127
    have v266:= R v3 (R (R v105 v302 74) v432 90) 106
    have v979:= R (R v268 (R v537 (R (R v672 (R (R v53 v688 92) v6882 60) 91) v978 11) 75) 43) v125 123
    have v981:= R v3 (R v10 (R (R v441 (R (R (R v266 (R (R v0 (R (R (R (R v2 (R (R v5 (R (R (R (R v236 (R (R (R v10 (R v441 (R (R (R v3 (R (R (R v266 (R (R v25 (R (R v16 (R (R v0 (R (R (R (R v5 (R (R (R (R v236 (R (R v7 (R (R v121 (R (R (R v5 (R v0 (R (R v2 (R (R v100 (R (R (R v68 (R v29 (R (R (R (R v17 v372 86) v264 118) v230 82) v386 22) 54) 18) v47 190) v50 148) 160) v22 24) 20) v19 30) 62) 32) (R v977 v41 63) 64) v75 58) 122) v302 74) 26) v213 28) 36) v359 16) v6852 70) v352 88) 32) v79 96) v265 84) v60 46) 62) v179 126) 38) v59 102) 93) v74 109) 110) v12 76) v84 108) 106) v231 78) v541 79) 80) 112) (R (R v121 (R (R (R (R v1 (R (R v130 (R (R v539 (R (R v120 v434 75) v131 43) 11) v538 140) 160) v31 31) 63) v979 127) (R (R (R v1 (R (R v268 (R v537 (R v53 (R (R v672 v313 91) v978 11) 92) 75) 43) v125 123) 127) v532 60) v41 63) 64) v690 10) 74) v154 122) 90) v213 28) 36) v359 16) v541 79) v22 24) 32) v79 96) 20) v265 84) v439 111) v694 128) 62) v179 126) 110) v12 76) v231 78) 80) v84 108) 112) 106
    have v980:= R v100 (R v29 v47 190) 160
    have v245:= R v0 (R v5 (R (R (R v7 (R v980 v19 30) 26) v75 58) v154 90) 32) 62
    have v204:= R (R v102 v95 19) v312 24
    have v227:= R v2 v204 20
    have v349:= R v142 (R v116 (R (R v25 v46 109) v774 79) 111) 75
    have v1005:= R v25 v225 79
    have v1018:= R v2 v122 84
    have v574:= R v16 (R v343 v465 104) 102
    have v699:= R v992 (R v686 v228 104) 68
    have v993:= R v699 v73 116
    have v45:= R v36 v993 100
    have v438:= R v45 v237 36
    have v477:= R v2 v242 84
    have v339:= R v20 v935 103
    have v820:= R v1005 v736 93
    have v35:= R (R v16 v264 38) v7461 102
    have v812:= R v68 v118 18
    have v488:= R v2 (R v83 (R (R (R v17 v812 22) v22 24) v173 86) 32) 20
    have v739:= R v702 v703 71
    have v317:= R (R v85 (R (R v1 v7123 127) v424 63) 47) v291 112
    have v65:= R v36 v699 100
    have v269:= R v13 (R v1045 v788 19) 23
    have v1061:= R v3 (R (R (R (R v3 (R v10 (R (R (R v2 (R v236 (R v441 (R (R (R (R (R v5 (R v266 (R (R (R (R v0 (R v981 (R (R (R (R v3 (R v10 (R (R v441 (R (R (R v266 (R (R v0 (R (R v16 (R (R (R (R (R v236 (R (R v2 (R v981 (R (R v55 (R (R (R (R (R (R v5 (R (R (R (R (R (R v121 (R v48 (R v302 (R (R (R v120 v947 75) v131 43) v313 91) 90) 92) 74) v245 122) v213 28) v359 16) v541 79) v22 24) 32) v79 96) v60 46) v439 111) v144 60) v264 54) 118) v691 116) 52) 20) v265 84) 36) v694 128) v679 104) (R v3 (R v10 (R (R v441 (R (R (R v266 (R (R v2 (R (R v5 (R (R v236 (R (R (R (R (R (R (R (R (R (R (R (R v0 (R v16 (R v977 (R v5 (R (R (R v130 (R (R (R (R v143 v692 64) v195 54) (R (R (R v20 v952 103) v241 39) v813 119) 55) v216 184) 160) v31 31) v355 64) 32) 63) 38) 62) v439 111) v59 102) v179 126) v84 108) v359 16) v6807 71) v679 104) v79 96) v238 40) v426 52) v213 28) 36) v22 24) 32) v79 96) 20) v265 84) 110) v12 76) v231 78) 80) v84 108) 112) 106) 56) v352 88) 38) v59 102) 62) v179 126) 110) v12 76) v231 78) 80) v84 108) 112) 106) (R (R v1 (R (R v979 (R v537 (R v49 (R (R v6966 v688 91) v154 90) 92) 75) 122) v125 123) 127) v41 63) 64) v144 60) v691 116) 52) 62) v694 128) v439 111) v179 126) 110) 32) v79 96) v12 76) v231 78) v541 79) 80) 36) 20) v265 84) v84 108) 112) 106) v213 28) (R v3 (R v438 v462 108) 106) 48) (R (R (R v36 (R v2 (R (R v699 v1055 116) v9061 108) 84) 100) v1056 20) v1057 36) 4) 106
    have v1003:= R v928 v656 104
    have v1060:= R v36 (R v1003 v1055 116) 100
    have v97:= R v80 (R v153 v820 95) 94
    have v1035:= R v23 v131 43
    have v186:= R (R (R v1 (R v13 v147 87) 127) v187 23) v31 63
    have v51:= R (R v23 (R (R (R v36 (R v10 (R v3 (R v993 v9218 108) 106) 112) 100) (R v1035 v1061 107) 36) v998 48) 43) v1061 107
    have v834:= R v23 (R (R (R v377 v911 127) v652 91) v9839 59) 43
    have v62:= R (R (R (R (R (R v36 v686 100) (R (R v36 v73 100) v543 36) 116) v543 36) v737 104) (R v36 v1058 100) 108) v543 36
    have v445:= R v36 (R (R v928 v263 68) v178 104) 100
    have v33:= R v3 (R (R (R v121 v971 74) v14 108) v154 122) 106
    have v103:= R v20 (R (R v20 (R v739 v295 104) 103) v365 119) 103
    have v492:= R v65 (R v48 v144 60) 36
    have v592:= R v13 v103 87
    have v756:= R (R v540 v685 104) v447 68
    have v483:= R (R v10286 v73 116) v447 68
    have v316:= R (R v65 v994 116) v426 36
    have v91:= R v3 (R (R v106 v179 110) v71 122) 106
    have v460:= R v3 (R v121 (R v106 (R v302 v278 78) 110) 74) 106
    have v1015:= R v5 (R v3 (R v153 (R v713 (R (R (R (R v423 (R v10390 v243 110) 109) v302 74) v659 79) v925 78) 94) 80) 106) 96
    have v796:= R (R v391 v369 78) v243 109
    have v916:= R (R (R v13 (R v5 (R (R v130 v187 31) v155 24) 32) 23) v89 87) v11 96
    have v568:= R v36 (R v540 v447 68) 100
    have v470:= R (R v568 v238 36) v737 104
    have v466:= R (R v65 v10494 36) v1191 116
    have v182:= R v23 v268 107
    have v804:= R (R v97 v98 32) v132 88
    have v839:= R (R (R v20 (R v7935 v295 104) 103) v740 119) v241 39
    have v581:= R v2 (R v1209 (R v122 (R (R v269 v1206 87) v572 91) 88) 83) 84
    have v602:= R v10 (R (R (R v37 (R v574 v270 70) 104) v195 38) v744 110) 112
    have v43:= R (R (R (R v80 (R v17 v575 86) 88) v1240 22) v746 94) v19 32
    have v755:= R v48 (R (R v87 v88 74) v34 68) 122
    have v40:= R v36 v756 100
    have v619:= R v182 v63 43
    have v621:= R v245 v1372 46
    have v853:= R v16 (R v760 v465 104) 102
    have v613:= R v4 (R (R (R (R v2 (R (R (R v87 (R v48 v88 122) 74) v1471 116) v34 68) 84) v466 60) v316 20) v14 108) 76
    have v780:= R v23 v63 43
    have v768:= R v116 v317 111
    have v869:= R (R v85 (R (R v23 (R v768 v125 123) 107) v587 43) 47) v57 46
    have v184:= R v23 (R (R (R v25 (R v116 v1561 111) 109) v125 123) (R v23 (R v773 v774 75) 107) 79) 107
    have v889:= R v184 v63 43
    have v320:= R v16 (R v1559 (R v760 v270 104) 70) 102
    have v406:= R (R v320 v776 118) v195 38
    have v789:= R v134 v250 50
    have v409:= R v0 (R v29 (R v171 v789 61) 58) 62
    have v503:= R v29 (R v170 v380 154) 190
    have v415:= R v1701 (R v1700 v792 61) 125
    have v284:= R v16 (R v0 (R (R v17 (R (R (R v324 (R (R (R v2 v111 84) v118 20) v221 118) 18) v161 6) v167 54) 22) v6 104) 62) 38
    have v809:= R (R (R (R v13 (R v17 (R v2 (R (R (R (R v111 (R v58 (R v122 v1942 82) 94) 118) v28 116) v34 68) v94 95) 84) 86) 87) v22 20) v207 22) v155 23
    have v393:= R (R v592 v392 23) v241 39
    have v811:= R v1 v393 63
    have v605:= R v13 (R v4 (R v394 (R v203 (R (R v86 (R (R v244 v572 91) v99 11) 75) v285 68) 83) 71) 76) 87
    have v256:= R (R v16 (R (R (R v17 (R (R (R v486 (R v2055 (R (R (R v2 (R v812 v18 4) 20) v255 148) v28 84) 150) 116) v161 6) v221 118) 22) v2062 21) v240 86) 38) v89 88
    have v487:= R v2 (R v771 v376 19) 20
    have v490:= R v4 (R (R (R v10 (R v40 (R (R (R (R (R v16 (R (R v37 (R (R v32 (R (R v0 (R (R (R v5 (R (R (R (R v143 (R v811 (R (R v10 (R (R v4 (R (R (R v37 (R v32 (R (R v40 (R (R (R (R v20 (R v25 (R (R v13 (R (R (R (R v203 (R v605 (R (R v487 v107 84) v93 91) 92) 83) v256 85) v395 95) v89 88) 87) v810 23) 93) 39) v162 79) v208 103) v332 107) 36) v46 109) 111) 110) v6 104) v12 80) 76) v9 128) 112) v813 119) 127) 55) v19 30) v26 28) v98 24) 32) (R (R (R (R (R v97 (R (R (R v143 (R v811 (R (R (R v97 (R (R (R (R (R (R v20 (R v25 (R v58 (R (R (R (R v13 (R (R v203 (R v486 (R (R v771 v28 84) v600 19) 116) 83) v221 118) 87) v479 85) v173 86) v810 23) 94) 93) 39) v391 95) v162 79) v208 103) v6 104) v2028 119) 32) v11 88) v9 128) 127) 55) v2036 91) v804 24) 32) v15 92) v11 88) v12 80) v9 128) 96) v602 54) 62) v46 109) 111) v39 78) 110) v61 40) 38) v172 102) v6 104) v9 128) v12 80) 36) 112) v14 108) (R v10 (R (R (R (R (R v37 (R (R (R v32 (R (R v0 (R (R v40 (R (R (R (R (R v5 (R (R (R v67 (R (R (R (R (R v1 (R v13 (R (R (R v25 (R v104 (R (R v128 (R v2 (R (R (R (R v221 (R (R v283 (R v203 v376 83) 19) v240 85) 86) v18 4) v22 24) v35 54) 20) 118) v185 84) 116) 93) v89 88) v162 79) 87) 127) v186 119) v187 23) v485 95) v31 63) 31) v19 30) v26 28) 32) (R (R v40 (R (R (R (R (R (R v97 (R (R (R (R v97 (R (R v0 (R (R (R (R (R (R v16 (R (R v284 (R (R (R (R v97 (R (R v0 (R (R (R (R v29 (R v171 (R (R (R (R (R v48 (R (R v2 (R (R (R (R v283 (R v13 (R (R (R (R v205 (R v58 (R (R (R v254 (R v25 (R (R v1 v162 127) v135 63) 79) 53) v173 93) v388 177) 94) 129) v94 95) v222 51) v282 3) 87) 19) v204 23) v206 2) v18 4) 20) v28 84) 116) v250 50) v281 57) v389 60) v75 122) 61) 58) v180 190) v280 148) v43 30) 62) v26 28) 32) v11 88) v9 128) (R (R (R (R v55 (R v128 (R v2 (R (R (R v112 (R (R v283 (R (R (R v13 (R (R v103 (R (R (R v1 (R (R v198 v134 61) v591 47) 63) v603 55) v147 127) 39) v222 51) 87) v127 14) v109 15) 19) v204 23) 16) v18 4) v186 31) 20) 119) 116) v111 84) v223 50) v35 118) 54) 86) v6 104) 38) v216 160) v468 191) v280 148) v1935 150) v43 30) 62) v26 28) 32) v11 88) v9 128) v809 24) 32) v15 92) v11 88) v6 104) v12 80) v9 128) 36) v14 108) 96) (R (R (R (R (R (R v10 (R v40 (R (R (R (R (R v16 (R (R v37 (R (R (R v0 (R v32 (R (R (R v5 (R (R (R (R v100 (R v67 (R v29 (R v171 (R (R (R (R (R (R (R (R (R (R v807 (R v1 (R v601 (R (R (R v182 (R (R v805 (R (R v784 v1592 19) v1594 35) 51) v806 11) 43) v1811 53) v481 45) 3) 127) 37) v250 50) v281 57) v1819 29) v31 63) v127 14) v109 15) v202 7) v482 4) v220 6) 61) 58) 31) 16) v19 30) v26 28) v98 24) 32) (R (R (R (R (R (R v97 (R (R (R (R (R v48 (R (R (R v2 (R (R (R v102 (R v13 (R (R (R v203 (R v476 (R v58 (R (R v25 v802 79) v479 93) 94) 71) 85) v94 95) v600 83) 87) 19) v204 23) v18 4) 20) v1791 119) v28 84) 116) v26 28) v480 122) v803 60) v804 24) 32) v15 92) v11 88) v46 109) v180 190) v280 148) 96) v602 54) 111) 62) v60 46) v39 78) 110) v61 40) 38) v172 102) v6 104) v9 128) v12 80) 36) 112) v14 108) v216 160) v180 190) v808 166) v1855 131) 56) v280 148) v216 160) 36) v172 102) 62) v46 109) 111) v60 46) v39 78) 110) v6 104) v14 108) v12 80) v9 128) 112) 184) 76
    have v489:= R v0 (R (R (R (R (R (R (R v25 (R v58 (R (R v284 (R (R (R (R v2 (R v488 v18 4) 20) v111 84) v255 148) v221 118) 150) v173 86) 94) 93) v391 95) v162 79) v6 104) v11 88) v43 30) v9 128) 62
    have v607:= R (R v4 (R (R (R v58 (R v1 (R v103 (R (R v97 (R (R (R v40 (R (R (R v25 (R (R (R (R (R v23 (R v86 (R (R (R (R (R v815 (R (R v785 (R (R v128 (R (R v394 v117 23) v814 85) 118) v396 119) 55) v202 7) 16) v34 84) v473 4) v174 35) v397 59) 68) 43) v606 71) v286 103) v311 75) v70 107) 79) v173 93) v6 104) 36) v26 28) v31 31) 32) v591 47) 39) 63) 94) v94 95) v12 80) 76) v11 88
    have v821:= R v10 (R (R v4 (R (R (R (R v37 (R (R (R v32 (R (R (R v97 (R (R (R v185 (R v86 (R v87 (R v188 (R (R (R (R (R v244 (R v48 v818 60) 91) v175 107) v88 122) v311 79) v99 11) 103) 74) 75) 119) v28 116) v34 68) 32) v11 88) v46 109) 111) v15 92) v39 78) 110) v6 104) v14 108) v12 80) 76) v9 128) 112
    have v823:= R v13 (R v10 (R (R v4 (R (R (R (R v37 (R (R (R v32 (R (R (R v97 (R v1 (R (R v40 (R (R v2 (R (R (R v204 (R (R (R v112 (R v253 v202 7) 16) v333 151) v50 160) 148) v95 19) v18 4) 20) v821 84) 36) v31 31) 63) 32) v11 88) v46 109) 111) v15 92) v39 78) 110) v6 104) v14 108) v12 80) 76) v9 128) 112) 23
    have v826:= R (R v20 (R v0 (R v5 (R (R (R (R (R v259 (R (R (R v165 (R v334 (R v29 (R v171 (R (R (R (R (R (R (R (R v2320 (R v254 v2319 177) 189) v609 125) v250 50) v281 57) v481 45) v824 53) v2328 51) v117 63) 61) 58) 37) 55) v47 190) v825 167) 160) v146 7) v187 31) v26 28) v19 30) 32) 62) 39) v287 29
    have v335:= R (R v2 (R (R v283 (R (R (R v455 v222 51) v282 3) v206 2) 19) v18 4) 20) v28 84
    have v827:= R (R v377 (R (R (R v54 (R v20 v611 39) 55) v175 103) v289 47) 107) v374 59
    have v336:= R (R (R v25 (R v58 v173 94) 93) v391 95) v162 79
    have v831:= R (R v13 (R v830 (R (R v1 v273 63) v147 127) 61) 87) v281 58
    have v833:= R (R (R v4 (R (R (R v97 (R (R (R v13 (R v17 (R v607 v336 127) 86) 87) v207 22) v155 23) 32) v15 92) v12 80) 76) v9 128) v132 88
    have v832:= R v111 (R v185 (R v217 (R v122 (R (R v399 v2525 70) v2527 71) 82) 83) 119) 118
    have v837:= R (R v10 (R (R v4 (R (R (R (R v37 (R (R v32 (R (R v0 (R (R v40 (R (R (R (R v200 (R v55 (R (R v221 (R (R v1 (R (R v13 (R (R (R v188 (R v2 (R (R (R (R v25 (R v49 (R (R v58 v834 95) v173 94) 123) 93) v144 60) v286 79) v175 107) 20) 103) v821 84) v290 55) 23) (R v4 (R (R (R (R (R v58 (R (R (R v25 (R (R (R (R (R v399 v802 71) v659 80) v665 88) (R v157 (R (R (R v2 v492 20) v88 122) v34 84) 74) 68) v311 75) 79) v2572 70) v173 93) 94) v94 95) v14 108) v46 109) v15 92) 76) 87) 63) v336 127) 86) v35 54) 118) 119) v613 56) v15 92) v11 88) 36) v172 102) 62) v46 109) 111) v39 78) 110) v6 104) v14 108) v12 80) 76) v9 128) 112) v30 116
    have v836:= R v2 v107 84
    have v338:= R v4 (R (R v613 (R v836 v316 20) 92) v14 108) 76
    have v152:= R (R v48 v389 60) v75 122
    have v260:= R (R (R (R v1 (R v13 (R v615 v89 88) 87) 127) v186 119) v187 23) v31 63
    have v400:= R v0 (R v29 (R (R (R v17 (R v55 v113 88) 86) v35 118) v386 22) 54) 62
    have v72:= R (R v4 (R (R v7 (R v3 (R (R v10 (R (R (R (R (R v40 (R v32 (R v37 (R (R v0 (R (R (R (R v16 (R (R (R v4 (R (R v10 (R v40 (R (R (R (R (R v16 (R (R v37 (R (R v32 (R (R v0 (R v7 (R (R (R v7 (R (R v4 (R v10 (R (R (R (R (R v16 (R (R v37 (R (R v0 (R v40 (R (R v7 (R (R v10 (R (R v4 (R (R (R (R v37 (R (R (R v0 (R (R v32 (R v40 (R (R v5 (R (R (R (R v1 (R (R v259 (R (R (R (R v29 (R v171 (R (R (R (R (R (R (R v48 (R v828 (R v827 v93 91) 123) 92) v335 116) v135 53) v250 50) v281 57) v389 60) v75 122) 61) 58) v129 191) v47 190) v50 148) 160) v31 31) 63) (R v0 (R v5 (R (R (R v4 (R v10 (R v40 (R v16 (R (R (R (R (R v37 (R v32 (R (R (R v182 (R (R (R (R v20 (R v25 (R (R (R v13 (R (R (R (R (R (R v0 (R v5 (R (R (R v4 (R v40 (R (R (R (R (R (R (R (R (R v605 (R v2 (R (R (R v259 (R v204 v50 148) 160) v18 4) v187 31) 20) 23) v185 84) v256 85) v147 119) v395 95) v89 88) v6 104) v12 80) v9 128) 36) 76) v26 28) v19 30) 32) 62) (R (R v203 (R v487 v93 91) 83) v185 84) 92) v256 85) v147 119) v395 95) v89 88) 87) v826 23) v174 35) 93) 39) v162 79) v208 103) v288 47) 43) v332 107) v46 109) 111) 110) v6 104) v12 80) v9 128) v61 40) 38) 36) 112) 76) v26 28) v19 30) 32) 62) 127) v19 30) v26 28) 32) (R v7 (R (R v10 (R (R v4 (R (R (R (R v37 (R (R (R v32 (R (R v0 (R (R v40 (R (R (R v97 (R (R (R (R v1 (R (R (R v13 (R v823 (R (R (R v2 (R (R v204 (R (R (R v112 (R v29 (R v171 (R (R v789 v127 14) v109 15) 61) 58) 16) v258 190) v50 160) 148) v18 4) 20) v822 51) (R (R v185 v392 56) v290 119) 84) 55) 23) (R (R v4 (R (R (R (R v97 (R v7 (R v40 (R (R (R v1 (R (R v0 (R (R v16 (R (R (R (R v58 (R (R v224 (R v284 (R (R (R (R (R v816 (R v488 v482 4) 16) v111 84) v255 148) v817 160) v221 118) 150) 93) v607 86) 94) v94 95) v6 104) v61 40) 38) v43 30) 62) v31 31) 63) v489 127) v26 28) 36) 26) 32) v11 88) v12 80) v15 92) 76) v9 128) 87) v31 31) 63) v489 127) v26 28) v43 30) 32) v15 92) v11 88) 36) v172 102) 62) v46 109) 111) v60 46) v39 78) 110) v6 104) v14 108) v12 80) 76) v9 128) 112) v490 56) 26) 96) 36) 111) v172 102) 62) v60 46) v39 78) 110) v6 104) v14 108) v12 80) 76) v9 128) 112) v490 56) 26) (R (R (R (R (R v17 (R (R v128 (R v55 (R (R v2 (R (R (R (R v5 (R (R (R v259 (R (R (R v335 (R v831 v204 23) 57) v47 190) v50 148) 160) v186 31) v19 30) 32) (R (R v4 (R (R v10 (R v40 (R (R (R (R (R v16 (R (R v37 (R (R v32 (R (R (R (R (R v1 (R (R v13 (R v823 v290 55) 23) v607 87) 63) v336 127) v43 30) v15 92) v46 109) 111) v39 78) 110) v61 40) 38) v172 102) v6 104) v9 128) v12 80) 36) 112) v14 108) 76) v113 88) 96) v18 4) v136 28) 20) v111 84) 116) 119) v113 88) 86) v167 22) v223 50) v337 53) v35 118) 54) 36) 62) v60 46) 110) v14 108) 38) v172 102) v6 104) v9 128) v12 80) 112) 76) v490 56) 26) (R (R (R v5 (R (R (R (R v13 (R v17 (R v2 (R (R (R v832 v107 92) v28 116) v34 68) 84) 86) 87) v22 20) v207 22) v155 23) 32) v833 96) v132 88) 24) v490 56) 26) 62) v46 109) 111) v39 78) 110) v61 40) 38) v172 102) v6 104) v9 128) v12 80) 36) 112) v14 108) 76) (R (R (R v5 (R (R (R (R (R v67 (R (R (R v400 (R (R (R v152 (R v828 (R (R (R v2 (R (R (R (R v1 v827 63) v6 104) (R (R (R (R v182 (R (R (R (R v20 (R v25 (R (R (R v13 (R (R v104 v147 119) v89 88) 87) v826 23) v174 35) 93) 39) v162 79) v208 103) v288 47) 43) v6 104) v9 128) (R (R v616 v35 118) v494 119) 54) 127) v22 24) 20) v107 84) v93 91) 123) 92) v389 60) v75 122) 58) v129 191) v47 190) 160) v260 31) v338 56) v19 30) v26 28) 32) v837 96) v30 116) 52) v61 40) 38) v39 78) v60 46) v46 109) 62) v172 102) 110) 111) 36) v9 128) v91 126) v12 80) v6 104) 112) v14 108) 106) 26) v33 90) 76) v51 12
    have v840:= R v780 v156 107
    have v226:= R (R (R (R v17 (R v16 (R v574 v463 70) 102) 86) v195 38) v757 22) v744 110
    have v620:= R v1 v619 127
    have v502:= R (R v4 (R v3 (R (R (R v0 (R v40 (R v72 (R (R (R v7 (R (R (R v5 (R (R (R (R (R v100 (R (R v143 (R (R v106 v621 122) (R (R v620 v839 63) v291 111) 110) 55) v216 184) 160) v98 24) v19 30) v26 28) v52 16) 32) (R (R v4 (R (R v3 (R (R (R (R (R v72 (R (R (R v176 (R v40 (R (R (R v341 (R v105 (R (R (R v25 v840 109) v209 78) v225 79) 74) 111) (R v4 (R (R (R (R (R v176 (R (R (R (R (R (R (R (R (R (R (R v25 (R (R (R (R (R v1 (R v13 (R v157 (R v339 (R (R (R (R (R v143 (R v53 (R (R v54 v2703 59) v468 191) 123) 184) v88 122) v838 24) v119 47) v839 55) 39) 74) 23) 63) v401 71) v189 75) v94 87) v495 127) 79) v74 109) v291 111) v39 78) v14 108) v62 40) v6 104) v617 60) v83 93) v9 128) v2732 31) 95) v340 32) v15 92) v11 88) v12 80) 76) 110) v6 104) 36) 95) v83 93) v340 32) 48) v11 88) v15 92) v9 128) v14 108) 106) v12 80) 76) v51 12) 96) v226 54) 26) v33 90) v62 40) 48) 36) 62) v91 126) v14 108) 106) 76) v51 12
    have v402:= R v0 (R (R (R (R v112 (R (R (R v29 (R v171 (R (R (R v152 (R v335 v135 53) 116) v250 50) v281 57) 61) 58) v47 190) v50 148) 160) v31 31) v26 28) v52 16) 62
    have v844:= R (R v204 v843 148) v95 19
    have v501:= R (R (R (R (R v809 v6 104) v12 80) v9 128) v11 88) v15 92
    have v798:= R v2 v34 84
    have v846:= R v4 (R (R (R (R (R (R (R (R (R (R (R (R (R v4 (R (R v0 (R (R (R (R (R (R v40 (R (R (R v1 (R (R v176 (R (R (R (R v25 (R v13 (R (R (R v86 (R v339 (R (R (R (R (R v2 (R v844 v136 28) 20) v146 7) v117 55) v34 84) v473 4) 39) 68) v401 71) v189 75) 23) 79) v94 87) v168 31) v83 93) 95) v402 32) 63) v619 127) v6 104) 36) v14 108) v11 88) v43 30) v15 92) v9 128) 62) v12 80) 76) v57 46) v39 78) v291 111) v74 109) (R (R v176 (R (R (R v25 (R v13 (R (R (R v86 v798 68) v312 20) v189 75) 23) 79) v94 87) v83 93) 95) v501 32) 24) v74 109) v39 78) v14 108) v12 80) v9 128) v11 88) v15 92) 76
    have v847:= R v97 v840 109
    have v848:= R v2 (R (R (R v87 (R (R v122 (R (R v503 v373 18) v177 10) 82) v152 58) 74) v28 116) v34 68) 84
    have v849:= R v7 (R v5 (R (R v621 v52 16) v26 28) 32) 26
    have v850:= R v5 (R v4 (R (R (R v849 (R (R (R (R (R v13 (R v17 (R v2 (R (R v832 v28 116) v34 68) 84) 86) 87) v22 20) v207 22) v155 23) v132 88) 24) v6 104) v12 80) 76) 32
    have v854:= R (R (R v4 (R v3 (R (R (R v72 (R (R v7 (R (R v5 (R (R (R (R v106 (R v850 (R (R v2 (R v621 v22 24) 20) v107 84) 92) 122) (R v7 (R v0 (R v5 (R (R (R (R v4 (R (R v40 (R (R (R (R v7 (R v0 (R v5 (R (R (R v4 (R (R v40 (R (R (R (R (R v0 (R v5 (R (R (R v620 v402 63) v9 128) v19 30) 32) 62) v57 46) (R (R v848 v22 20) v132 88) 24) v12 80) v9 128) 36) v14 108) 76) v26 28) v19 30) 32) 62) 26) v57 46) (R (R v2 (R (R (R v100 (R (R (R (R v68 (R v102 (R v29 (R v171 (R (R (R (R (R v205 (R (R v254 (R v620 v135 63) 53) v388 177) 129) v281 57) v222 51) v282 3) v3046 50) 61) 58) 19) 18) v206 2) v47 190) v50 148) 160) v18 4) v22 24) 20) v107 84) 92) v57 46) 36) v14 108) 76) v52 16) v26 28) v19 30) 32) 62) 26) 110) v26 28) v52 16) 32) (R (R (R v4 (R v3 (R (R (R v0 (R (R (R (R v72 (R (R (R v7 (R (R (R v341 (R v106 (R v105 (R (R (R (R (R v4 (R (R v40 (R v847 v12 80) 36) v15 92) 76) (R (R (R (R (R v4 (R (R (R v7 (R (R v341 (R v0 (R (R (R (R v1 (R (R (R (R (R (R v4 (R (R v341 (R (R v40 (R (R (R v489 (R (R v343 (R (R v86 v748 75) v342 68) 70) v2897 38) 102) v162 79) v622 107) 36) v15 92) 111) v12 80) 76) v6 104) v9 128) v623 91) v26 28) v2949 109) 127) (R v7 (R (R (R v0 (R v4 (R (R v40 (R (R (R v402 (R (R (R v112 (R v16 (R v574 (R (R (R (R (R (R v624 (R v170 (R v2921 (R v17 (R (R v86 (R (R (R (R (R v581 v335 116) v135 53) v2915 50) v118 20) v845 57) 75) v344 82) 22) 61) 18) 25) v342 68) v463 86) v47 190) v404 154) v50 148) 70) 102) 160) v149 38) v31 31) 46) v12 80) v9 128) 36) v14 108) 76) 62) v52 16) v26 28) 26) 63) v43 30) v15 92) 62) 111) v846 110) 26) v12 80) v14 108) 76) v6 104) v9 128) (R v833 (R (R (R (R v2 (R (R (R (R (R v1147 (R v86 (R v553 v10480 106) 108) 74) v27 80) v1740 92) v748 75) v34 68) 84) v156 107) v2976 79) v22 20) 109) 24) v623 91) 32) v209 78) v177 10) v75 58) 74) 122) 111) v846 110) v11 88) 26) v33 90) v62 40) 48) v6 104) v12 80) v9 128) 62) v91 126) v14 108) 106) 76) v51 12) v502 56) 96) 26) v33 90) 48) v91 126) v14 108) 106) 76) v51 12) v502 56
    have v626:= R v2 (R (R (R v0 (R (R (R (R v335 v831 57) v227 23) v47 190) v50 148) 62) v136 28) v18 4) 20
    have v625:= R (R v112 v186 31) v52 16
    have v855:= R (R (R (R v17 (R (R v55 (R (R v128 (R v2 (R (R (R v67 v626 160) v22 24) v186 31) 20) 119) v111 84) 116) v113 88) 86) v167 22) v223 50) v337 53
    have v504:= R (R v4 (R v3 (R (R (R v0 (R v40 (R (R (R v72 (R (R v7 (R (R v854 (R (R (R v5 (R (R (R (R v853 (R v855 v149 46) 38) (R v0 (R v5 (R (R (R (R (R (R (R (R v16 v855 38) v59 102) v57 46) v6 104) v9 128) v35 118) v26 28) v19 30) 32) 62) 110) v19 30) v26 28) 32) (R (R v4 (R v3 (R (R (R v0 (R v854 (R (R (R v40 (R (R (R (R v72 (R (R v7 (R (R (R v55 (R (R v128 (R (R v2 (R (R (R v341 (R v105 (R v853 (R (R (R (R (R (R v847 v11 88) (R (R v625 v626 160) v22 24) 32) v223 50) v337 53) v149 46) v209 78) 38) 74) 111) (R (R v0 (R (R (R (R v2 (R (R v128 (R v55 (R (R (R v40 (R (R (R (R (R (R (R v16 (R (R (R (R v2 (R (R (R v0 (R (R (R (R (R (R (R v176 (R (R (R (R v25 (R v1 (R v13 (R (R (R v227 (R (R (R v339 (R v852 v333 151) 39) v290 55) v95 19) 148) v3139 31) v401 71) 23) 63) 79) v94 87) v495 127) v83 93) 95) v625 32) v626 160) v6 104) v11 88) v43 30) v9 128) 62) v136 28) v18 4) 20) (R (R (R v176 (R v13 v94 87) 95) v312 23) v501 32) 24) v223 50) v337 53) 38) v74 109) v59 102) v291 111) v39 78) v57 46) v12 80) 36) v14 108) v15 92) 116) 119) v9 128) 20) v111 84) v11 88) v35 118) 62) v6 104) 110) v136 28) 20) v43 30) 119) v111 84) 116) v15 92) v11 88) 26) v33 90) 48) v6 104) v12 80) v9 128) 36) v502 56) v35 118) 54) 62) v91 126) v14 108) 106) 76) v51 12) 96) v35 118) 54) v502 56) 26) v33 90) 48) v6 104) v9 128) 36) 62) v91 126) v14 108) 106) 76) v51 12
    have v293:= R v625 v26 28
    have v859:= R v504 (R (R (R v4 (R v3 (R (R (R v0 (R (R (R (R v72 (R (R v7 (R (R (R (R (R v341 (R v105 (R (R (R v4 (R (R (R (R v40 (R (R (R v176 (R (R v97 (R v86 (R (R (R v2 (R (R (R v49 (R v200 v834 119) 123) v316 56) v144 60) 20) v34 84) v156 107) 68) 109) (R (R (R (R (R (R v97 (R v196 (R (R v244 v370 91) v156 107) 95) 109) v12 80) v371 128) v15 92) v99 11) v311 79) 75) 95) v12 80) v9 128) 36) v30 116) v11 88) v15 92) 76) (R (R (R (R (R (R (R (R (R (R (R (R (R v200 (R v49 (R v112 (R (R (R (R (R v1 v54 63) v129 191) v494 127) v857 59) v3331 55) 160) 123) 119) v260 31) v26 28) v858 60) v340 56) v52 16) v9 128) v11 88) v3343 47) (R v200 (R v49 (R v501 (R (R (R v377 v156 107) v494 127) v857 59) 109) 123) 119) 24) v858 60) v623 91) v340 56) 32) v209 78) 74) 111) (R v4 (R (R (R v0 (R (R (R (R (R (R (R v40 (R (R (R (R (R v29 (R v16 (R v200 (R (R (R v4 (R (R (R v0 (R (R (R (R (R (R v29 (R (R (R (R (R (R v40 (R (R (R v1 (R (R v176 (R (R (R v25 (R v13 (R (R (R (R v157 (R v339 (R v188 (R (R v48 v3268 60) v88 122) 103) 39) 74) v290 55) v401 71) v189 75) 23) 79) v94 87) v83 93) 95) v293 32) 63) v619 127) v6 104) 36) v11 88) v39 78) v291 111) v74 109) v47 160) 190) v57 46) v43 30) v12 80) v152 58) v15 92) 62) v9 128) v14 108) 76) (R (R v108 v787 34) v856 6) 24) v497 166) 119) 38) 190) v338 56) v59 102) v57 46) v62 40) 36) v11 88) v43 30) v12 80) v152 58) v15 92) v30 116) 62) v9 128) v14 108) 76) 110) v43 30) v15 92) v11 88) 26) v33 90) 48) v6 104) v12 80) v9 128) 62) v91 126) v14 108) 106) 76) v51 12) v30 116) 52
    have v150:= R v72 (R (R v4 (R (R v7 (R v3 (R (R (R (R (R v40 (R v0 (R v504 (R (R (R v504 (R (R v4 (R v3 (R (R (R v72 (R (R (R v5 (R (R v106 (R v849 (R (R (R v850 v836 92) v22 20) v3433 56) 24) 122) (R (R v4 (R (R v7 (R v3 (R (R (R v0 (R (R v5 (R (R (R v72 (R v504 (R (R v40 (R (R (R (R (R (R (R v67 (R (R v29 (R (R v152 (R v121 (R (R (R v23 v120 107) v63 43) v627 75) 74) 92) v75 122) 58) v47 190) 160) v260 31) v338 56) v291 111) v57 46) v12 80) v9 128) 36) v30 116) 52) 48) v26 28) v19 30) 32) v859 96) 62) v91 126) v14 108) 106) 26) v33 90) 76) v51 12) 110) 32) v859 96) v33 90) 48) v91 126) v14 108) 106) 76) v51 12) 52) (R (R (R v55 (R v616 (R (R (R (R (R (R v5 (R v13 (R v2 (R v17 (R (R (R v293 (R (R (R v860 v118 18) v18 4) v95 19) 160) v19 30) v26 28) 22) 20) 23) 32) v113 86) v139 84) v89 87) v11 96) v132 24) 119) 88) v35 118) v3466 56) 54) v30 116) 52) 62) 36) v9 128) v91 126) v6 104) v14 108) 106) 26) v33 90) 76) v51 12) 48
    have v861:= R v184 (R v505 v3484 125) 93
    have v628:= R v1 (R v23 (R (R (R (R (R (R (R (R (R v112 (R (R v58 (R v861 v163 78) 94) v485 95) 31) v293 119) v11 88) v44 128) v27 80) v15 92) v52 16) v26 28) v125 123) 107) 127
    have v346:= R v4 (R (R v7 (R (R (R v0 (R (R (R v848 v14 108) v11 88) v43 30) 62) v44 128) v15 92) 26) v27 80) 76
    have v864:= R (R (R v112 (R v628 v31 63) 31) v52 16) v26 28
    have v863:= R v85 (R (R v13 (R v116 (R v103 (R (R v1 v119 63) v125 127) 39) 123) 87) v317 111) 47
    have v866:= R (R (R (R (R (R (R (R (R v36 (R v2 (R (R (R v23 (R v864 (R (R (R v863 v227 23) v140 176) v50 148) 160) 107) v18 4) v63 43) 20) 36) v28 84) v73 100) v52 16) v26 28) v43 30) v44 128) v15 92) v27 80
    have v190:= R (R v486 (R v405 (R v865 v506 102) 56) 104) v35 118
    have v629:= R v48 v294 60
    have v867:= R v629 v88 122
    have v630:= R v87 v867 74
    have v871:= R (R v36 (R (R v2 (R (R (R (R (R (R (R (R v85 (R v13 (R v1 (R v103 v119 39) 63) 87) 47) v869 127) v227 23) v140 176) v50 148) v62 40) v57 46) v18 4) 20) v28 84) 36) v73 100
    have v872:= R (R v58 v5504 94) v94 95
    have v635:= R v4 (R (R (R (R (R v7 (R (R (R v7 (R v4 (R (R (R (R (R (R v0 (R (R v4 (R (R v7 (R (R (R v0 (R (R (R (R (R (R v346 (R (R (R (R (R (R v0 (R (R (R (R (R v65 (R (R (R v29 (R (R v628 v47 160) v63 43) 190) v402 63) v152 58) 36) (R (R (R (R v0 (R (R (R (R (R (R (R v36 (R (R v1 (R (R v23 (R (R v116 (R v628 (R v317 v140 176) 160) 111) v125 123) 107) v63 43) 127) v402 63) 36) v73 100) v14 108) v62 40) v52 16) v57 46) v43 30) 62) v44 128) v15 92) v27 80) 116) v14 108) v57 46) v43 30) 62) v44 128) v15 92) v27 80) (R (R (R v492 (R (R (R v29 (R v87 (R (R (R v104 v293 119) v228 104) v47 160) 68) 190) v88 74) v152 58) 122) v338 56) v30 116) 52) v22 24) 20) v14 108) v11 88) v26 28) v57 46) v43 30) 62) v44 128) v15 92) 26) v27 80) 76) (R (R (R (R v4 (R (R (R (R (R (R (R (R (R (R (R v65 (R v190 (R v293 (R (R v85 (R (R (R v23 (R v48 (R v49 (R (R (R (R v87 (R v1 (R (R (R v339 v119 39) v285 71) v228 104) 63) 68) v125 127) v88 74) v317 111) 123) 122) 107) v294 60) v587 43) 47) v140 176) 160) 119) 36) v866 116) v14 108) v62 40) v11 88) v52 16) v57 46) v43 30) v44 128) v15 92) v27 80) 76) (R (R (R v65 (R v55 (R v630 v228 68) 104) 36) v338 56) v30 116) 52) (R v4 (R (R (R (R (R (R v2 (R (R v36 (R (R v65 v1058 108) v1059 116) 100) (R (R v630 v28 116) v34 68) 36) 84) v22 20) v14 108) v44 128) v15 92) v27 80) 76) 24) v35 118) 54) 62) v14 108) v11 88) v44 128) v27 80) v15 92) 76) 26) (R (R (R (R (R (R (R v4 (R (R (R (R (R v65 v629 36) (R (R (R (R (R (R (R v4 (R (R (R (R (R (R (R (R (R (R v36 (R v2 (R (R (R (R v4 (R (R v864 v63 43) v14 108) 76) (R (R (R (R v58 (R v17 (R v1 (R (R (R (R v632 (R v20 (R (R (R (R v25 (R v339 v401 71) 79) v295 104) (R (R (R v25 v5538 109) v870 93) v225 79) 111) v870 93) 103) 125) v633 39) v194 118) v94 87) 63) 86) 95) (R (R v58 v1734 128) v796 95) 127) v229 22) v3708 94) 30) v871 160) v18 4) 20) 36) v866 62) v28 84) v73 100) v14 108) v62 40) v11 88) v44 128) v27 80) v15 92) 76) v52 16) v26 28) v57 46) v71 122) v243 109) v369 78) 116) v14 108) v44 128) v15 92) 76) v71 122) (R (R (R v48 (R v2 (R (R (R v634 (R v122 (R v269 (R v344 v872 86) 87) 82) 83) v34 68) v818 91) 84) 60) v492 20) v30 116) 52) (R (R (R v13 (R v17 v872 86) 87) v207 22) v155 23) 24) v369 78) v243 109) v71 122) 126) v14 108) 26) v11 88) v44 128) v27 80) v15 92) 76
    have v874:= R (R v324 (R v170 v873 154) 150) v118 18
    have v875:= R (R v4 (R (R v65 (R (R v7 (R (R (R v0 (R (R (R (R (R (R (R v4 (R (R v65 (R (R v7 (R (R (R v0 (R (R (R (R (R v112 (R (R (R (R (R v1 (R v58 (R v346 (R v503 (R (R (R v17 (R v184 v173 93) 86) v63 43) v118 22) 18) 20) 94) 127) v190 54) v485 95) v31 63) v293 119) 31) v11 88) v52 16) v26 28) v43 30) 62) v44 128) v15 92) 26) v27 80) 36) v14 108) 76) (R (R (R v85 (R v29 (R (R (R (R (R v190 (R v23 (R v49 (R v55 (R (R (R v1 (R v20 v119 39) 63) v3848 103) v125 127) 104) 123) 107) 119) v406 56) v35 118) v294 60) v587 43) 54) 47) v47 190) v140 176) 160) v62 40) v11 88) v52 16) v635 110) v43 30) 62) v44 128) v15 92) 26) v27 80) 36) v14 108) 76) (R (R v16 (R v320 (R (R (R (R v343 (R v17 (R (R (R (R v86 (R v581 v874 20) 75) v342 68) v375 6) v344 82) 22) 70) v378 86) v35 54) v506 104) 118) 102) v149 38) 46
    have v261:= R v16 (R v320 v378 118) 102
    have v876:= R v261 v149 38
    have v296:= R (R v4 (R (R (R (R (R v72 (R (R v7 (R v3 (R (R (R (R v106 (R v105 (R (R (R (R (R v0 (R (R (R (R v4 (R (R v7 (R (R (R (R v0 (R (R (R (R (R (R (R v875 (R (R v7 (R (R (R (R (R (R (R (R v36 (R v2 (R (R v2 (R (R (R (R (R (R (R (R (R v23 (R v116 (R (R (R (R (R (R (R (R v112 (R (R (R (R v1 (R v58 v861 94) 127) v485 95) v31 63) v293 119) 31) v11 88) v44 128) v27 80) v15 92) v52 16) v26 28) (R (R (R (R v85 (R v13 (R v103 v3778 39) 87) 47) v227 23) v140 176) v50 148) 160) 111) 107) v63 43) v52 16) v26 28) v43 30) v44 128) v15 92) v27 80) v18 4) 20) (R (R v16 (R v320 (R (R (R (R v343 (R v17 (R v874 v375 6) 22) 70) v378 86) v35 54) v506 104) 118) 102) v149 38) 46) 20) 36) v347 123) v28 84) v73 100) v26 28) v43 30) v44 128) v15 92) 26) v27 80) 116) v14 108) v62 40) v26 28) v635 110) v75 58) v43 30) 62) v71 126) v44 128) v15 92) 26) v27 80) 76) (R v875 v30 116) 52) (R v4 (R (R v7 (R (R (R v0 (R (R (R (R (R (R (R v13 (R v17 (R v2 (R (R (R v122 (R (R v170 (R (R (R v2 (R (R v103 (R v0 (R (R (R (R v346 (R v85 (R v190 (R (R v1 v147 127) v119 63) 119) 47) 54) v62 40) v11 88) v44 128) 62) 39) v28 116) 84) v876 46) v508 176) 154) v373 18) 82) v28 116) v34 68) 84) 86) 87) v22 20) v207 22) v155 23) v11 88) v52 16) v43 30) 62) v44 128) v15 92) 26) v27 80) 76) 24) v43 30) 62) v209 78) v177 10) v75 58) v71 126) 74) 122) v635 110) v26 28) v14 108) 106) 26) v33 90) 48) v150 112) v44 128) v27 80) v15 92) 76) v51 12
    have v412:= R (R v36 v63 36) v73 100
    have v883:= R (R (R (R (R (R (R (R (R (R (R v408 (R v4004 (R v879 v637 21) 213) 85) v509 210) v350 214) v230 82) v118 22) v880 247) v510 231) v881 119) v295 103) v270 70) v511 246
    have v892:= R v4 (R (R v7 (R (R v0 (R (R (R v65 (R (R (R (R (R v346 (R v29 (R (R (R (R (R (R v23 (R (R v349 (R (R (R (R v1 (R v25 (R (R (R (R v262 (R v16 (R v120 (R v103 (R (R (R v211 (R v598 (R v85 (R v201 (R (R (R (R v601 v410 14) v411 15) v4175 29) v282 3) 61) 16) 25) 19) v119 47) v99 11) 39) 75) 38) 87) v46 111) v644 102) v168 31) 109) 63) v210 79) v114 91) v82 59) 123) v184 127) 107) v63 43) v133 191) v348 176) v497 166) v4203 155) 190) 20) v62 40) v57 46) v43 30) v27 80) 36) v152 58) v15 92) 62) v44 128) 26) v14 108) 76
    have v891:= R v65 v889 36
    have v66:= R (R v13 v290 23) v603 87
    have v894:= R (R (R v2 v755 84) v136 20) v893 60
    have v895:= R (R v4 (R (R v7 (R (R v0 (R (R (R v65 (R (R (R (R (R (R v892 (R (R v190 (R (R v1 (R (R (R (R v23 (R v349 (R (R (R (R v262 (R v25 (R v103 (R (R (R (R v16 (R v120 (R v54 (R (R (R (R (R (R (R v55 (R v211 (R v830 (R v85 (R (R (R v2 (R v242 v783 83) 84) (R (R (R v134 v410 14) v411 15) v222 51) 20) v228 68) 16) 61) 19) 104) v890 176) v650 155) v133 190) v99 11) v195 56) v223 50) 191) 75) 38) v119 47) v46 111) v644 102) 39) 109) 87) v210 79) v114 91) v82 59) 123) 107) v63 43) v66 55) v168 31) 63) v891 127) 119) v35 118) 54) v62 40) v11 88) v57 46) v43 30) v27 80) 36) v152 58) v15 92) 62) v44 128) 26) v14 108) 76) v894 28
    have v896:= R v269 v351 87
    have v910:= R (R (R (R v4 (R (R (R (R v80 (R v196 (R v3 (R v72 (R (R (R (R (R (R v4 (R (R (R (R v80 (R (R (R v196 (R (R v72 (R (R v7 (R v3 (R (R v895 (R v3 (R (R v4 (R (R v72 (R (R (R (R (R v196 (R (R (R (R v80 (R (R (R (R (R (R (R v4 (R (R (R (R v80 (R (R (R v196 (R (R v72 (R (R v7 (R v3 (R (R v895 (R (R (R v4 (R (R (R (R (R (R (R (R v80 (R (R v7 (R v0 (R (R v224 (R (R (R v3 (R v72 (R (R (R v196 (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R v36 (R (R v2 (R (R (R (R (R v23 (R (R v349 (R (R (R (R (R v1 (R (R (R (R (R (R v25 (R (R (R (R v121 (R (R (R (R (R (R v262 (R (R (R v16 (R v120 (R v103 (R (R (R (R (R (R (R (R v0 (R (R (R v1 (R v23 (R (R v349 (R (R (R v262 (R v103 (R (R v25 (R (R v120 (R (R (R (R v36 (R (R v2 (R (R (R (R (R v36 (R (R v2 (R (R (R v0 (R (R v23 (R (R v349 (R (R (R (R v1 (R v25 (R (R (R v262 (R v120 (R v103 (R (R (R v85 (R (R (R (R v29 (R v598 (R v68 v636 18) 25) 58) v877 148) v878 155) v348 190) 176) v119 47) v99 11) 39) 75) 87) v46 111) v168 31) 109) 63) v210 79) v114 91) v82 59) 123) v184 127) 107) v63 43) 62) v136 28) v18 4) 20) v28 84) 36) v73 100) (R (R (R (R v283 (R v68 (R (R (R v409 (R (R v201 v133 191) v134 61) 190) v257 50) v222 51) 18) 19) (R v1 (R (R (R (R v409 (R v54 (R v211 v4013 19) 55) 51) v638 155) v331 191) v258 190) 63) 148) v410 14) v411 15) 16) v136 28) v18 4) 20) v28 84) 36) v73 100) v82 59) v99 11) 75) v46 111) 109) v119 47) 39) 87) v168 31) v114 91) 123) v210 79) 107) 63) v184 127) v412 43) 62) (R (R (R (R (R (R v68 (R (R (R v201 (R v170 v884 58) 61) v641 154) v331 191) 148) (R (R (R (R (R (R (R v128 (R (R (R (R (R (R v4061 v882 213) v639 211) v510 231) v640 85) v351 83) (R (R v952 v703 71) v365 119) 103) 119) v883 104) v509 210) v230 82) v4075 239) v511 246) v512 248) 18) v350 214) v195 56) v35 118) v167 22) 54) v513 215) (R (R (R (R v211 (R v54 v650 191) 155) v117 55) v535 31) v95 19) 23) v642 203) v119 47) v99 11) v413 202) 39) 75) 38) v414 230) v177 10) 87) v643 223) v46 111) v644 102) v514 217) v515 252) 74) v645 250) v168 31) v415 253) 109) v885 89) v886 219) v646 251) v4117 60) v347 122) 63) v416 255) v210 79) v114 91) v82 59) 123) v184 127) 107) v887 235) v412 43) v18 4) v136 28) 20) v417 212) 36) v418 228) v28 84) v73 100) v516 234) v517 204) v419 256) v518 236) v14 108) v420 218) v62 40) v647 240) v150 112) v519 220) v888 224) 95) v648 238) v57 46) 48) 106) v421 254) v422 222) 86) v43 30) 62) 26) v163 78) 94) v83 93) v296 32) v11 88) v27 80) v15 92) v44 128) v33 90) 76) v51 12) v520 244) 116) v14 108) 106) 26) v33 90) 48) v150 112) 95) v83 93) v163 78) 94) v296 32) v27 80) v15 92) 76) v51 12) v44 128) v11 88) (R (R (R v7 (R v0 (R (R (R (R (R (R (R v2 (R v23 (R (R (R (R v349 (R (R (R (R v1 (R v13 (R (R v25 (R (R v103 (R v121 (R (R (R (R v120 (R v85 (R (R (R (R (R (R v211 (R (R v201 (R (R (R (R v134 (R v170 v250 58) 50) v222 51) v4328 18) v897 14) 61) (R (R (R (R v276 (R v85 v1683 176) 143) v1686 47) v251 16) v1689 7) 15) 19) v508 154) v4336 142) v878 155) v890 191) v99 11) 176) 75) v177 10) v119 47) v46 111) 74) 39) v168 31) 109) v347 122) 87) 63) v210 79) v114 91) v82 59) 123) v312 23) v136 28) v184 127) 107) 20) v412 43) v28 84) v14 108) v62 40) v57 46) v43 30) 62) 26) v856 6) v251 16) 24) (R v0 (R v4 (R (R (R (R (R v7 (R (R (R (R v892 v894 28) (R (R (R v4 (R (R (R v190 (R v55 (R (R v87 (R v86 (R (R (R (R v2 (R v242 v896 83) 84) v492 20) v370 91) v88 122) 75) 74) v228 68) 104) 119) v35 118) v14 108) 76) v30 116) v338 56) 54) v30 116) v14 108) 26) v11 88) v44 128) v27 80) v15 92) 76) 62) 52) v163 78) 94) v83 93) v27 80) v15 92) 95) v296 32) v11 88) v44 128) v150 112) 48) v33 90) 76) v51 12) 106) 116) v14 108) 106) 26) v33 90) 48) v150 112) 95) v83 93) v163 78) 94) v296 32) v27 80) v15 92) 76) v51 12) v44 128) v11 88) (R (R v423 (R (R v86 (R (R v568 (R (R v23 v210 107) v63 43) 36) v228 104) 68) v189 75) 79) v243 109) 126) v14 108) 48) 106) 95) 94) v296 32) v27 80) v15 92) 76) v51 12) v44 128) v11 88
    have v902:= R (R (R (R v128 (R (R v883 v414 230) v506 102) 104) (R (R (R (R (R (R v399 (R (R (R (R (R v4453 v414 230) v463 102) v882 213) v639 211) v901 247) 70) v4460 71) v640 85) v351 83) v66 55) v881 104) 119) v511 246) v512 248
    have v906:= R v1 (R (R (R (R v262 (R v103 (R (R v85 (R v54 (R v201 (R (R (R v134 v953 51) v410 14) v411 15) 61) 55) 16) v119 47) 39) 87) v374 59) v652 91) v168 31) 63
    have v908:= R v4 (R (R v65 (R (R v7 (R (R (R v0 (R (R (R v29 (R v503 (R v346 (R (R (R (R (R v23 (R (R (R (R v49 v294 60) v906 123) v210 79) v184 127) 107) v63 43) v257 50) v133 191) v348 176) 20) 18) 190) v62 40) v43 30) 62) v44 128) v15 92) 26) v27 80) 36) v14 108) 76
    have v297:= R (R v72 (R (R v4 (R (R v7 (R v3 (R (R (R (R (R (R (R v196 (R v80 (R (R (R v106 (R v105 (R (R (R (R (R v0 (R (R v224 (R v261 (R (R (R v3 (R (R v4 (R (R (R v106 (R (R v0 (R v72 (R (R (R (R (R (R (R (R v80 (R v105 (R (R v7 (R (R v224 (R v261 (R (R (R (R v196 (R (R (R (R (R (R (R v0 (R v261 (R (R v4 (R (R v7 (R (R (R (R (R (R (R v908 (R (R (R v190 (R (R (R v55 (R (R (R (R (R v1 (R v86 (R v20 (R (R (R (R (R v188 (R (R (R v408 (R v477 (R (R v170 (R (R (R (R v54 (R v49 v907 60) 59) v906 123) v508 176) v4660 191) 154) v230 18) 20) 82) v640 85) v351 83) 87) v119 47) v189 79) v66 55) v168 31) 39) 75) 63) v295 103) v228 68) v270 70) v891 127) 104) v167 22) v223 50) 119) v406 56) v35 118) 54) v14 108) v62 40) v11 88) v43 30) v44 128) v15 92) 26) v27 80) 76) v149 46) 38) 62) (R (R (R (R v49 (R v2 (R (R (R v122 (R (R v217 (R (R v29 (R v793 v380 154) 190) (R v269 (R v190 v351 119) 87) 54) 83) v373 18) 82) v34 68) v652 91) 84) 123) v909 25) v136 20) v893 60) 28) (R v0 (R (R (R (R (R (R v80 (R v7 (R (R v224 (R v261 (R (R (R (R (R v7 (R (R v2 (R (R (R (R (R (R (R (R (R (R (R (R v80 (R v0 (R (R v224 (R (R (R (R (R (R v196 (R (R (R (R (R (R (R (R (R v23 (R (R v116 (R v142 (R (R (R v1 (R (R v97 (R (R (R (R (R (R (R (R (R (R (R (R v262 (R (R (R (R v1 (R (R (R (R v0 (R (R (R (R v36 (R (R v2 (R (R v7 (R (R (R (R (R (R (R (R (R (R (R (R (R (R v1 (R (R v36 (R (R v2 (R (R v7 (R (R v0 (R v29 (R v503 (R (R (R (R (R (R v283 (R v624 (R v85 (R (R (R (R (R v201 v134 61) v410 14) v411 15) v900 59) v222 51) 16) 25) 19) v257 50) v133 191) v348 176) v380 154) v258 148) 18) 190) 62) v136 28) 26) v18 4) 20) v28 84) 36) v73 100) 63) (R (R (R v320 (R (R (R v651 (R (R v902 (R v513 (R (R (R v408 (R v128 v270 104) 70) v4481 119) v4483 85) 23) 215) v230 82) 18) v350 214) v167 22) 38) v406 56) v35 118) 54) v419 256) v420 218) v647 240) v903 238) v421 254) v904 250) v413 202) v422 222) v520 244) v418 228) v417 212) v136 28) 26) v18 4) 20) v28 84) 36) v73 100) v416 255) v415 253) 62) v521 239) v643 223) v168 31) 63) (R (R (R (R (R v85 (R (R (R (R (R v29 (R v170 (R v902 v35 118) 18) 54) v508 154) v348 190) v513 215) v350 214) 176) v905 56) v312 23) v453 22) v251 16) 24) v514 217) v510 231) 87) v643 223) v885 89) v886 219) v642 203) v4541 103) v521 239) v168 31) v415 253) v4546 68) v370 91) v99 11) 109) v424 47) 63) v416 255) v210 79) 75) 111) v184 127) 107) v887 235) v412 43) v419 256) v518 236) v420 218) v647 240) v519 220) v888 224) 95) v903 238) v421 254) v904 250) v413 202) v422 222) 86) v43 30) 62) 94) v83 93) v11 88) v27 80) v15 92) v44 128) v520 244) v418 228) v73 100) v417 212) v4592 251) v136 28) 20) v28 84) 26) v515 252) v4599 60) v347 123) v149 46) 38) 86) v43 30) 26) 94) v83 93) v11 88) v27 80) v15 92) v44 128) 62) 116) v516 234) v517 204) v62 40) v150 112) 95) v75 58) v177 10) v149 46) 38) 86) v43 30) 26) v209 78) 74) 94) v83 93) v296 32) v11 88) v27 80) v15 92) v44 128) v33 90) 48) 62) v71 126) 122) v910 110) v14 108) 76) v51 12) 106) (R (R (R v29 (R v908 (R (R (R (R v793 (R v2 (R (R v122 v373 82) v34 68) 84) 18) v909 25) v136 20) v380 154) 28) 190) (R (R v65 (R v0 (R v4 (R (R (R v190 (R v55 (R (R v86 (R (R (R (R v244 (R v25 (R (R v477 (R (R v49 (R (R (R v1 (R (R v10385 v10386 45) (R v4755 v792 61) 125) 63) v271 111) v911 127) 123) v144 60) 20) v896 83) 109) 107) v370 91) v189 79) v99 11) 75) v228 68) 104) 119) v406 56) v35 118) 76) 62) 36) v30 116) 54) v30 116) 52) v149 46) 38) 86) v43 30) 62) v209 78) v177 10) v75 58) v71 126) 74) 122) v910 110) v83 93) 94) 95) v296 32) v15 92) v27 80) v44 128) v11 88) v14 108) 106) 26) v33 90) 76) v51 12) 48) v150 112
    have v425:= R v5 (R (R (R (R (R (R (R (R v36 (R v2 (R v23 (R (R (R v100 (R (R (R v863 v204 23) v140 176) v50 148) 160) v18 4) v22 24) 107) 20) 36) v412 43) v30 52) v28 84) v73 100) v52 16) v26 28) v19 30) 32
    have v912:= R v211 (R (R v592 v95 23) v119 39) 19
    have v653:= R v353 (R v5088 v372 93) 94
    have v357:= R (R v4 (R v3 (R (R (R v7 (R v72 (R (R (R v5 (R (R (R (R (R v4 (R (R v7 (R (R v5 (R (R v72 (R (R (R v3 (R (R (R v0 (R (R (R v106 (R v105 (R (R (R (R (R v65 (R (R v7 (R v5 (R v0 (R (R (R v2 (R (R (R (R v122 (R v344 (R (R v261 (R v170 (R (R (R (R v29 (R v67 (R (R (R v1 (R v190 v524 128) 127) v186 119) v31 63) 31) 54) v380 190) v404 160) v149 46) 154) 38) v373 18) 86) 82) v107 92) v139 88) v34 68) 84) v26 28) v19 30) 62) 32) 26) (R (R v100 (R (R (R (R v170 (R (R (R v17 (R (R v261 (R (R (R v85 (R v29 (R v23 (R (R (R v653 (R (R (R v400 (R v1 (R (R v116 v424 111) v914 123) 63) 128) v915 127) v270 104) 70) v406 56) v35 118) 107) 54) 47) v63 43) v149 46) 38) v113 88) 86) v230 82) v118 22) 18) v47 190) v140 176) v404 154) 160) v22 24) 20) 36) (R (R v7 (R v5 (R v0 (R (R (R (R (R (R (R v36 (R v2 (R (R (R v100 (R v651 (R (R (R (R (R v624 (R v17 (R (R v261 (R v335 (R (R v245 v337 54) v149 46) 53) 38) v845 57) 86) 25) v118 22) v257 50) v404 154) v50 148) 18) 160) v18 4) v22 24) 20) 36) v30 52) v28 84) v73 100) v52 16) v26 28) v19 30) 62) 32) 26) v75 58) 116) v209 78) v177 10) v75 58) 74) 122) (R (R v4 (R (R v7 (R (R v5 (R v0 (R (R (R v72 (R (R (R v3 (R (R (R (R (R v65 (R (R v2 (R (R v100 (R (R (R (R v85 (R v23 (R (R v116 (R v120 (R (R (R (R (R v1 (R v912 v31 31) 63) v99 11) v125 127) v82 59) v114 91) 75) 123) v317 111) 107) 47) v63 43) v140 176) v523 155) 160) v22 24) 20) (R (R v4 (R v3 (R (R (R v7 (R v72 (R (R (R (R v0 (R (R (R v65 (R v5 (R (R (R (R (R (R (R (R (R v4 (R v3 (R (R (R v7 (R v72 (R (R (R (R v0 (R (R (R v65 (R (R v3 (R (R v4 (R (R (R v7 (R v72 (R (R (R (R v0 (R (R (R (R v65 (R v5 (R (R (R (R (R (R v4 (R v3 (R (R v65 (R v72 (R (R (R v7 (R (R v5 (R (R (R (R (R v2 (R (R v217 (R (R v121 (R v87 (R v4863 (R (R (R (R (R v85 (R v244 (R v269 (R (R v103 (R (R v49 (R v1 v125 127) 123) v119 63) 39) v294 60) 87) 107) 47) v572 91) v99 11) v4860 79) (R (R (R v5 (R (R (R (R v7 (R v0 (R (R v100 (R v67 (R (R (R (R (R (R v2 (R v13 (R v1 (R (R (R v29 (R (R v405 v524 128) v35 118) 54) v147 119) v28 116) 127) 87) 84) v31 63) v155 23) v22 20) v98 56) v132 88) 31) 24) v19 30) 62) 26) v75 58) v71 126) v154 90) 32) v140 160) v348 190) 176) 75) 80) 122) (R v867 v14 108) 74) 83) v34 68) 84) v62 40) v150 112) v52 16) v26 28) 32) v297 96) 26) v33 90) v57 46) 48) 36) v14 108) 106) 76) v51 12) (R (R v100 (R (R (R (R (R v85 (R v29 (R v23 (R (R v190 (R (R v49 (R (R v120 (R (R (R (R (R v1 v912 63) v99 11) v125 127) v82 59) v114 91) 75) v186 31) 123) v317 111) 119) v294 60) 107) 54) 47) v63 43) v47 190) v140 176) v523 155) 160) v22 24) 20) v52 16) v26 28) v19 30) 32) 36) v152 58) v425 116) v57 46) 62) v297 96) v150 112) v62 40) 48) 26) v33 90) v14 108) 76) v51 12) 106) (R (R v630 v263 68) v352 80) 88) 36) v425 116) v57 46) 62) v297 96) v150 112) v62 40) 48) 26) v33 90) v14 108) 106) 76) v51 12) (R (R v1 (R (R v67 (R (R (R (R v85 (R v23 (R (R (R (R v116 (R v120 (R v13 (R (R (R (R (R v211 (R v477 v95 20) 19) v269 83) v99 11) v82 59) v114 91) 23) 75) 123) v103 87) v424 111) v119 39) 107) 47) v63 43) v140 176) v523 155) 160) v31 31) 63) v524 127) 128) v107 92) v139 88) v34 68) v52 16) v26 28) v19 30) 32) 36) v425 116) v57 46) 62) v297 96) v150 112) v62 40) 48) 26) v33 90) v14 108) 106) 76) v51 12) 84) 36) v425 116) v57 46) v14 108) v62 40) 106) v150 112) v52 16) 48) v26 28) v19 30) 62) 32) v297 96) 26) v33 90) 76) v51 12) 110) v19 30) 62) v14 108) v62 40) 106) v150 112) v52 16) 48) v26 28) 32) v297 96) 26) v33 90) 76) v51 12) (R (R (R v106 (R v121 (R (R v65 (R (R (R v65 (R (R (R (R (R (R (R v85 (R v1 (R (R v23 (R (R v48 (R v120 v627 75) 92) v424 111) 107) v294 60) 63) 47) v63 43) v869 127) v62 40) v71 122) v354 128) v57 46) 36) v14 108) (R (R (R (R (R (R v5 (R v67 (R v100 (R (R (R (R (R v1 (R v17 (R (R v405 v194 118) v7949 128) 86) 127) v207 22) v98 56) v186 119) v31 63) 24) 31) 32) v916 88) (R (R (R v17 (R (R (R v4 (R (R v65 (R (R v629 v354 128) v71 122) 36) v14 108) 76) (R (R v2 (R (R (R v130 (R (R v486 (R v405 (R (R v525 (R v353 v230 82) 18) v270 70) 56) 104) v186 119) 31) v18 4) v22 24) 20) v107 84) 92) v194 118) 86) v654 94) v229 22) 30) v916 88) v877 148) v140 160) 176) 36) (R (R (R (R (R v5 (R (R (R (R (R (R (R (R (R (R v36 (R v2 (R (R v100 (R v130 (R (R (R (R v17 (R v1 (R (R v632 (R v889 v5144 93) 125) v194 118) 127) 86) v31 63) v654 94) v229 22) 31) 30) v22 24) 20) 36) v425 62) v871 160) v30 52) v28 84) v73 100) v14 108) v62 40) v52 16) v26 28) 32) v71 122) v354 128) v57 46) v369 78) 116) 74) 110) v354 128) v71 122) 126) v26 28) v52 16) 32) v297 96) v150 112) 48) 26) v33 90) v14 108) 106) 76) v51 12
    have v69:= R v36 (R v568 v656 104) 100
    have v433:= R (R v10 (R (R v128 v602 56) v6 104) 112) v35 118
    have v940:= R (R v244 v311 79) v99 11
    have v164:= R v10 (R (R v10 v529 112) v12 80) 112
    have v361:= R (R v68 v453 24) v118 18
    have v939:= R (R (R (R v464 v806 3) v233 45) v127 14) v109 15
    have v670:= R v2 (R (R (R v102 (R v13 (R (R (R (R v203 v256 85) v147 119) v395 95) v376 83) 87) 19) v227 23) v18 4) 20
    have v671:= R v10 (R v182 (R (R v32 (R (R v20 (R (R (R (R (R (R v17 (R (R v433 (R (R v915 (R (R (R v2 (R (R v13 (R (R v227 (R (R v165 v356 167) v146 7) 148) v18 4) 23) v30 52) 20) v147 87) v431 55) 116) v111 84) 119) v113 88) 86) v167 22) v35 118) v288 47) v61 40) v174 35) 39) v208 103) 111) v6 104) 43) 112
    have v942:= R (R v234 (R v165 v202 7) 16) v431 55
    have v673:= R v5 (R (R v80 (R (R (R (R (R v1 (R v169 v301 48) 63) v97 111) v495 127) v74 109) v163 78) 94) v11 88) 96
    have v949:= R v184 (R v69 v63 36) 43
    have v115:= R v10 (R v951 v6 104) 112
    have v21:= R v3 (R (R v4 (R (R v357 (R (R v4 (R v3 (R (R v106 (R v105 (R (R v4 (R (R (R v0 (R v115 (R (R (R v5 (R v1 (R (R (R (R v949 v83 93) v15 92) v27 80) v11 88) 127) 96) v301 63) v300 32) 48) 62) v71 126) v137 128) 76) v209 78) 74) 122) (R (R v4 (R v69 (R v357 (R v3 (R (R (R v5 (R (R (R (R v196 (R v80 (R (R (R v0 (R (R (R v164 (R (R v423 (R (R v1 (R (R (R (R v53 (R (R v377 (R v120 v63 43) 107) v374 59) 123) v534 60) v674 91) v189 75) 63) v97 111) 79) v796 127) 48) v243 109) v71 122) 126) (R v5 (R (R (R v4 (R (R (R v80 (R (R (R (R v10 (R (R v1 v949 127) v301 63) 48) v673 112) v83 93) v163 78) 94) v15 92) v27 80) 76) v137 128) v11 88) 96) 62) v163 78) 94) 95) v15 92) v27 80) v11 88) 96) (R (R v4 (R v357 (R (R v69 (R v3 (R (R (R v4 (R (R v7 (R (R v357 (R (R v69 (R v3 (R v0 (R (R (R (R (R v10 (R v1 (R (R (R v16 (R (R (R v3 (R (R v4 (R v69 (R v357 (R (R (R v7 (R (R v0 (R (R (R (R v1 (R v10 (R (R (R v16 (R (R (R (R (R v32 (R (R v182 (R (R v20 (R (R (R v25 (R (R (R (R (R (R (R v4 (R v69 (R v20 (R (R v16 (R (R v1 (R v0 (R (R (R (R (R v4 (R v69 (R v20 (R (R v16 (R (R v0 (R (R (R v48 (R v53 (R (R (R (R (R (R (R (R v2 (R (R (R (R v86 (R (R (R (R (R v2 (R (R (R v283 (R (R v13 v476 87) v376 83) 19) v227 23) v30 52) 20) v28 84) (R (R (R (R (R v126 (R (R (R v4 (R v69 (R v13 (R v605 v256 85) 87) 36) 76) (R (R (R (R v234 (R v334 (R v211 v939 11) 37) 16) v95 19) v146 7) v187 31) 23) v428 2) 34) v403 164) v356 167) v638 155) v50 160) 148) v263 88) v285 71) 68) v18 4) v22 24) v940 75) 20) v494 119) v138 91) v5648 95) v9362 59) v30 52) v28 84) v73 100) 123) 116) v26 28) v19 30) 62) v61 40) 38) v174 35) 39) 36) 76) v287 29) (R (R (R v87 (R v157 (R (R (R v940 (R v2 (R (R (R (R v49 (R (R v670 (R (R (R (R v943 (R (R v505 (R v942 v186 31) 119) v609 125) 61) v356 167) v258 190) v50 160) 148) v30 52) 116) v22 24) v5834 123) (R (R v244 v189 79) v370 91) 95) 20) 91) v99 11) v34 84) 75) 68) v88 74) v75 58) 122) v26 28) v19 30) 62) 127) v61 40) 38) v174 35) 39) 36) 76) (R (R v2 (R (R (R (R v4 (R (R v2 (R (R (R v3 (R v69 (R v357 (R (R (R v7 (R (R v0 (R (R (R (R v1 (R v10 (R (R v16 (R (R v182 (R (R v32 (R (R v20 (R (R (R (R (R v670 (R (R (R v2 (R (R (R (R (R v20 (R (R v16 (R (R (R (R (R v0 (R (R (R v670 (R (R (R (R (R (R (R (R v284 (R (R (R (R v20 (R v13 (R (R (R (R v234 (R v165 (R v334 (R (R v5715 (R (R (R (R (R (R v399 (R (R v298 (R v128 (R (R v1168 v1169 149) v5704 22) 118) 141) v5708 85) 70) v233 45) v824 53) v431 119) v127 14) v109 15) 21) v5718 71) 37) 55) 16) v95 19) v146 7) v187 31) 23) 39) v287 29) v22 24) (R (R (R (R (R (R (R (R v20 (R (R v16 (R (R (R v0 (R (R (R (R (R v615 (R v203 (R (R (R (R (R v126 (R v234 (R v334 (R v211 (R v939 v428 2) 11) 37) 16) 34) v95 19) v146 7) v187 31) v73 100) 23) 116) v256 85) v147 119) v26 28) v19 30) 62) v6 104) v61 40) 38) v174 35) 39) v287 29) v22 24) v18 4) (R v615 (R v203 (R (R (R (R (R v126 (R v234 (R v334 (R (R (R (R (R v298 (R (R (R v205 (R (R v784 v933 35) v5530 4) 3) v5737 11) v663 129) 141) v233 45) v127 14) v109 15) v428 2) 37) 16) 34) v95 19) v146 7) v187 31) v73 100) 23) 116) 59) v256 85) v147 119) v395 95) 87) 86) v403 164) v333 151) v255 150) v5774 131) v356 167) v638 155) v50 160) 148) v26 28) v19 30) 62) v6 104) v288 47) v162 79) v61 40) 38) v174 35) 39) v208 103) v287 29) v22 24) v18 4) 20) v487 83) (R (R (R (R v121 (R (R (R v104 v942 119) v260 31) v750 116) 122) v5862 74) v356 167) v50 160) 68) 148) v19 30) v288 47) v61 40) v174 35) 39) v208 103) 111) v6 104) 43) v671 54) 38) v12 80) 112) 127) v41 63) v300 48) v355 56) 62) v26 28) 26) v33 90) v137 128) 64) 36) 106) v93 91) v22 24) 20) v107 84) 76) v51 12) (R (R (R v104 (R (R (R v13 (R (R (R v165 (R v253 v5904 151) 167) v95 19) v146 7) 23) v147 87) v431 55) 119) v260 31) v30 116) 52) v22 24) 20) v107 84) 92) v532 60) v60 46) v332 107) v288 47) v61 40) 93) v162 79) v174 35) 39) v208 103) 43) (R v16 (R v4 (R v0 (R (R v10 (R (R (R v1 (R (R (R (R (R (R (R (R (R v489 (R v17 v167 22) 54) v336 86) v837 52) v5595 24) v15 92) v11 88) v137 128) v26 28) v355 56) 127) v41 63) v12 80) 112) v300 48) 62) 76) 38) 96) 111) v6 104) v74 109) v39 78) v671 54) 38) v59 102) v12 80) 112) 127) v41 63) v300 48) v355 56) 62) v26 28) 26) v33 90) v137 128) 64) 36) 76) v51 12) 106) (R (R (R (R (R v13 (R v2 (R v17 (R (R (R (R (R v429 v948 148) v118 18) v161 6) v18 4) v95 19) 22) 20) 23) v113 86) v139 84) v89 87) v132 24) 88) v671 54) 38) v59 102) v12 80) 127) 112) v41 63) v300 48) v355 56) v19 30) 62) 106) 36) v137 128) 64) v26 28) 26) v33 90) 76) v51 12) (R (R v164 (R v121 (R (R (R v1 (R (R v53 (R v780 v125 107) 123) (R (R (R v23 v773 107) v63 43) v627 75) 92) 127) v358 63) v533 60) 74) 48) v71 122) 126) 106) 36) v137 128) 64) 76) v51 12) 32) v137 128) 106) 64) 36) 76) v51 12) 110) 106) 76) v51 12) 64) v14 108) 76) v51 12) 106
    have v304:= R (R (R v897 v127 16) v5511 78) v758 6
    have v742:= R v10 (R (R (R v32 (R v20 v571 103) 104) v6172 39) v6174 111) 112
    have v42:= R v23 (R (R v142 v687 75) v114 123) 107
    have v362:= R (R v49 v138 123) v6485 128
    have v967:= R v42 v63 43
    have v548:= R (R v153 v457 95) v9247 128
    have v770:= R v525 v18 4
    have v696:= R v23 (R (R v116 (R v49 v531 128) 111) v114 123) 107
    have v1011:= R v13 (R v2 (R v7058 v7059 19) 20) 23
    have v469:= R (R (R (R v20 (R v13 (R v739 v571 104) 87) 103) v740 119) v241 39) v392 23
    have v714:= R (R v7 v480 26) v154 90
    have v1033:= R (R (R v8 (R (R (R (R v3 (R (R (R (R v7 (R (R (R v7 (R (R (R v8 (R (R (R (R (R v3 (R (R (R (R v37 (R (R (R (R v58 (R (R (R v16 (R (R v169 (R (R (R (R v0 (R (R v346 (R (R (R (R v143 (R (R v17 (R v361 (R (R v948 v161 6) v118 18) 148) 22) (R (R (R (R v1 (R v25 (R (R v20 v286 103) v241 39) 79) 63) v173 93) v336 127) v79 80) 86) 55) (R (R (R v7 (R (R (R v8 (R (R v58 (R (R (R v0 (R (R (R v29 (R (R v525 (R v102 (R (R v25 (R (R (R v1028 v267 75) v1029 89) v600 83) 79) v636 25) 19) 18) v488 93) 58) v280 148) v180 190) 62) v98 24) v1030 30) 94) v309 95) 91) v21 27) v11 88) 26) v18 4) v675 84) 184) v675 84) v18 4) 20) v226 54) 62) v91 126) v238 40) v98 24) 111) v921 46) 38) v59 102) v1030 30) 94) v309 95) v74 109) v39 78) 110) v340 48) v6 104) v92 108) 106) v9 128) v79 80) v11 88) v141 92) 91) v21 27) v1031 12) 26) v33 90) (R (R v2 (R (R (R v1032 (R v360 (R v242 (R (R v934 (R v49 v5532 108) 122) v446 123) 83) 74) 75) v28 116) v34 68) 84) v96 20) 28) 26) v1031 12) v33 90) v92 108) 106) v9 128) v11 88) v141 92) 91) v21 27) v79 80
    have v307:= R (R v8 (R v3 (R (R v309 v74 109) v39 78) 106) 91) v21 27
    have v715:= R v3 (R (R v45 (R (R (R (R v8 (R (R (R (R (R (R (R v8 (R (R (R v3 (R (R (R v0 (R (R (R (R (R (R v176 (R v80 (R (R (R (R v1 (R v13 (R (R (R v143 (R (R (R v106 (R v105 (R v37 (R (R (R (R (R v436 v958 78) v8248 10) v432 90) (R (R v8 (R (R v0 (R v3 (R (R v7 (R (R (R v29 (R v224 v876 86) 46) v209 78) v43 30) 26) v33 90) 106) 62) v141 92) 91) v21 27) 76) v8253 58) 48) 74) 122) v307 110) v180 190) 184) v392 55) v838 24) 23) 63) v778 87) v548 127) v83 93) 94) 95) (R (R (R (R v8 (R (R (R v3 (R (R (R (R v37 (R v169 (R (R v4 (R (R v3 (R (R v16 (R (R (R (R v0 (R (R (R (R v8 (R v23 (R (R (R (R v1 (R v53 (R v20 (R v714 (R (R v143 v180 184) v241 55) 190) 39) 122) 63) v175 103) v114 123) v182 127) 107) 91) v21 27) v9 128) v226 54) 62) v91 126) v92 108) v98 24) 38) v59 102) 106) v131 43) 12) v1033 76) 111) 110) v340 48) v6 104) v92 108) 106) v9 128) v141 92) 91) v21 27) v79 80) v238 40) 32) v238 40) v6 104) v9 128) v226 54) 62) v91 126) v92 108) 106) v11 88) v141 92) 91) v21 27) v79 80) (R (R (R v176 (R v37 v307 110) 95) v617 48) v803 32) 60) v79 80) v141 92) v11 88) 91) v21 27) v6 104) v9 128) 36) v92 108) 106
    have v1036:= R v1035 v114 107
    have v1037:= R v3 (R (R v45 (R (R (R v8 (R (R v7 (R (R (R v53 (R v4 v1036 12) 123) v33 76) v154 122) 90) (R v3 (R (R v16 (R (R (R v5 (R (R (R v45 (R (R (R v0 (R (R (R (R v8 (R (R v143 (R (R v1 (R (R v362 (R v53 (R (R v245 (R v2 v96 20) 28) v28 84) 122) 116) v138 123) 127) v393 63) 55) (R v5 (R (R (R v3 (R (R (R v100 (R (R (R v48 (R v2 v28 84) 116) v96 20) v714 122) 28) v180 190) v216 160) 106) v98 24) v19 30) 32) 184) 91) v21 27) v9 128) v226 54) 62) v91 126) v238 40) 36) v92 108) v98 24) 32) v715 96) v60 46) 38) v59 102) 106) 26) 91) v21 27) v9 128) 36) v92 108) 106
    have v1038:= R v266 (R (R v37 v237 48) v231 80) 78
    have v560:= R v3 (R (R v45 (R (R v0 (R (R (R (R (R v8 (R (R v5 (R (R (R (R v3 (R (R v45 (R (R (R (R (R v4 v1038 12) (R v3 (R (R (R (R (R v8 (R v42 (R v115 (R v45 v63 36) 48) 43) 91) v21 27) v9 128) v1037 110) v92 108) 106) 76) v1037 110) v6 104) v9 128) 36) v92 108) 106) (R (R (R (R v4 (R v460 (R v245 (R v1038 v60 110) 46) 122) 12) v313 90) v93 76) v751 28) 92) (R (R v3 (R (R (R (R (R (R v105 (R v37 (R v964 v8410 10) 80) 74) v432 90) (R v3 (R (R v45 (R (R v5 (R (R (R v0 (R (R (R (R v7 (R (R v4 v435 12) v33 76) 90) (R (R (R v980 v389 58) v8373 28) v19 30) 26) v60 46) v226 54) 62) v91 126) v98 24) 32) v715 96) 36) v92 108) 106) 110) v617 48) v6 104) v92 108) 106) v9 128) 60) v98 24) 32) v715 96) 91) v21 27) v6 104) v9 128) v226 54) 62) v91 126) 36) v92 108) 106
    have v1042:= R v42 v8579 43
    have v722:= R (R v8 (R v560 (R (R v560 (R v3 (R (R v45 (R (R v8 (R (R v560 (R (R (R v3 (R (R v45 (R (R (R v0 (R (R (R (R (R v8 (R v5 (R (R v176 (R v80 (R (R (R v1 (R v106 (R v37 (R (R (R (R (R v143 (R v29 v180 190) 184) v8536 46) v8538 30) v75 58) v393 55) 48) 122) 63) v307 110) v548 127) 94) 95) v11 88) 96) 91) v21 27) v6 104) v9 128) v226 54) 62) v91 126) v238 40) 36) v92 108) 106) v359 80) v251 24) 16) (R (R (R v560 (R (R (R (R v3 (R (R v45 (R (R (R v0 (R (R (R (R (R v8 (R (R (R (R v4 (R v37 (R (R (R (R (R (R v7 (R v16 (R (R (R v143 (R (R v1 (R (R v362 (R v53 (R (R (R (R (R v480 (R v2 (R v87 (R (R (R (R v2 (R v7 (R (R v525 (R v17 (R v653 v230 82) 86) 18) v361 22) 26) 20) v96 28) v342 70) v258 148) 68) 20) 190) v88 74) v8492 88) v920 118) v28 84) 122) 116) v138 123) 127) v393 63) 55) (R v16 (R v45 (R v0 (R (R v8 (R v3 (R (R (R (R (R (R v53 (R v48 (R (R (R v1 (R v0 (R (R v171 (R (R v16 (R (R v2 (R (R (R (R v100 (R v102 (R (R v601 (R v409 v676 51) 3) v109 15) 19) 16) v316 52) v18 4) v96 28) 20) v98 24) 38) v330 29) 61) v19 30) 62) 63) v28 84) v138 127) 116) 123) v714 122) v280 148) v808 166) v180 190) v216 160) 106) 91) v21 27) 62) 36) 38) 184) v19 30) 38) 26) v39 78) v60 46) v172 102) v1033 96) v33 90) 110) 76) v52 48) v127 14) v124 12) 91) v21 27) v6 104) v9 128) v226 54) 62) v91 126) v238 40) 36) v92 108) 106) v359 80) v482 4) v251 24) 16) (R v4 v1042 76) 60) v124 12) 32) 91) v21 27) 36) v92 108) 106) 16) (R (R (R v4 (R v5 v124 32) 12) v141 96) v93 76) 92) 16) 91) v21 27
    have v569:= R v10 (R v69 (R (R v8 v967 91) v21 27) 36) 48
    have v723:= R v4 v438 12
    have v1062:= R v10 v438 48
    have v1063:= R (R v4 (R v1062 v722 112) 12) (R v569 v722 112) 76
    have v1119:= R v3 (R v569 v14 108) 106
    have v452:= R (R v8 (R v3 (R (R v69 v967 36) v927 108) 106) 91) v21 27
    have v1021:= R (R (R (R (R v153 v1355 128) v11 88) v457 95) v710 92) v27 80
    have v1101:= R (R v1063 (R (R v10 (R (R v4 v684 12) (R v1063 (R v3 v927 106) 108) 76) 48) v722 112) 108) (R (R (R v8 (R v3 (R (R (R v45 (R (R v2 (R (R (R v4 (R (R (R v10 v696 112) v131 43) v237 48) 12) (R (R v8 (R v3 (R (R (R v2 (R (R v45 (R (R v42 (R v10 (R (R (R v613 v12 80) v9 128) v131 12) 112) 43) v452 48) 36) v461 92) 84) v316 20) v239 108) 106) 91) v21 27) 76) v461 92) 84) v316 20) 36) v239 108) v566 60) 106) 91) v21 27) v9540 116) 52
    have v368:= R v5 (R (R v176 v307 95) v79 80) 96
    have v193:= R v3 (R (R v3 (R (R (R v105 (R (R v4 (R v302 (R (R (R v10 (R v957 v9 128) 112) v723 48) v999 80) 78) 12) (R (R (R v10 (R v115 v9 128) 112) v452 48) v1101 110) 76) 74) v432 90) v1101 110) 106) v239 108) 106
    have v1108:= R (R v488 (R (R v284 v255 150) v173 86) 148) v11 88
    have v1107:= R v1 (R v2 (R (R v16 (R v7 (R (R (R v20 (R v1 (R v2 (R (R v16 (R (R v0 (R (R (R v443 (R v54 (R (R (R (R (R v664 (R v660 (R v430 (R v729 (R (R (R (R (R (R v20 (R v2 (R (R (R v16 (R (R v0 (R (R v29 (R (R v562 (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R v165 (R (R (R (R (R v0 (R (R v171 v134 61) v304 14) 62) (R v102 (R (R v298 (R v932 v676 3) 141) v206 2) 19) 51) v304 14) v356 148) v1102 142) 167) (R v2 (R v16 (R (R (R (R v724 (R (R (R v1064 (R v206 (R (R v108 v522 166) v428 34) 148) 2) v1065 258) v1068 661) 259) v449 3) v556 6) v61 40) 38) 20) 7) v1066 672) v1067 683) v1070 693) v1071 704) v726 714) v727 724) v1076 734) v1077 745) v277 755) v1078 765) v1079 775) v728 785) v1080 795) v1081 806) v1082 816) v1083 826) v1084 836) v1085 846) v1086 856) v1087 866) v1088 876) v383 887) v725 897) 306) v250 50) 58) v19 30) 62) v61 40) 38) v96 28) v18 4) 20) 39) (R (R (R (R (R (R (R v165 (R v298 (R (R v20 (R v1271 (R v165 (R (R v1266 (R (R v205 v7425 129) v449 3) 169) v1269 45) 7) 41) 39) (R (R v9649 v9650 139) v449 3) 11) 141) 7) v206 2) v304 14) v9659 171) v1103 167) v258 148) v1104 142) 190) v1072 908) v530 918) v662 929) v661 939) 301) 309) 313) 285) v252 45) v135 53) v273 57) v1105 29) 31) 61) v21 27) v19 30) 62) v61 40) 38) v96 28) 20) 63) 39) (R v7 (R v2 (R (R v0 (R (R v8 (R (R (R (R v29 (R (R v68 (R v102 (R (R v409 (R (R v1028 v1029 89) v9689 83) 51) v636 25) 19) 18) v304 14) 58) v331 148) v9698 142) v133 190) 91) v19 30) 62) v96 28) 20) 26) 191) v21 27) 26) 38) v18 4) 20) 63
    have v1106:= R v9719 (R v126 v9718 34) 37
    have v563:= R (R v7 (R v3 (R (R v0 (R (R v10 (R (R (R v32 (R (R v16 (R (R (R (R (R v8 (R v42 (R v45 (R (R (R (R (R v58 (R (R v2 (R (R (R (R v224 (R v25 (R (R (R (R (R (R (R (R v1 (R v157 (R v86 (R v20 (R (R (R v53 (R (R (R v1107 (R (R (R v20 (R v2 (R (R v7 (R (R (R (R (R (R (R v20 (R v1 (R v2 (R v7 (R v443 (R v54 (R (R (R (R v134 (R v651 (R v298 (R (R (R v205 (R (R (R v165 (R v9724 v9725 179) 167) v676 19) v449 7) 3) v663 129) v1098 2) 141) 18) 51) v252 45) v884 58) v1105 29) 31) 61) 26) 20) 63) 39) (R (R v1106 v590 167) v612 164) 191) v304 14) (R (R (R v1106 v9721 164) v1102 167) v61 40) 142) v19 30) v61 40) v96 28) 26) v18 4) 20) 39) v223 50) v447 100) 54) (R (R (R v128 (R v13 (R v394 v814 85) 87) 118) v117 23) v66 119) 55) v305 59) 123) v177 10) v88 122) 39) 68) 74) 63) v606 71) v9773 47) v70 107) v286 103) v267 75) v732 15) v336 127) 79) 86) v1108 93) v18 4) v96 28) 20) (R (R (R (R (R (R v48 (R v360 v88 74) 122) v27 80) v44 128) v93 92) v34 68) v28 116) 84) 94) v501 24) v307 95) v11 88) v193 56) 36) 43) 91) v21 27) v60 46) v39 78) v74 109) 38) v59 102) 111) v12 80) v6 104) 112) v19 30) 62) v164 126) 106) 26) v33 90
    have v451:= R v755 v28 116
    have v323:= R v10 (R (R v1 v288 127) v742 63) 112
    have v1109:= R v394 v256 85
    have v308:= R v2 (R v7 (R v9833 v230 18) 26) 20
    have v1117:= R (R (R v7 (R v3 (R v10 (R (R (R v2 (R (R (R (R v8 (R v42 (R (R v32 (R (R (R (R (R (R (R v45 (R (R (R (R v53 (R v25 (R (R (R v245 (R (R v360 (R (R (R (R v20 (R v2 (R (R (R (R v16 (R (R v0 (R (R v29 (R (R (R (R v259 (R v102 (R v165 (R (R (R v13 v1109 87) v431 119) v9816 23) 55) 19) 31) v1103 167) v258 148) v47 160) 190) v19 30) 62) v61 40) 38) v22 24) v96 28) v18 4) 20) 39) v263 88) v285 71) v202 7) 68) v708 95) 16) v75 58) v88 74) 93) 122) v162 79) v208 103) v138 123) 36) v164 126) v60 46) v39 78) v59 102) v74 109) v323 47) 111) v6 104) 43) 91) v21 27) v22 24) v96 28) 20) v451 84) v12 80) 112) 106) 26) v33 90) v563 96
    have v733:= R v13 (R (R v564 (R (R v1109 v365 119) v703 71) 103) v9886 79) 87
    have v1093:= R v67 v50 160
    have v1118:= R v3 (R (R (R (R v58 v1108 94) v307 95) v11 88) v59 102) 106
    have v565:= R (R v8 (R (R (R v13 (R v2 (R (R v217 v34 68) v472 83) 84) 87) v22 20) v155 23) 91) v21 27
    have v1002:= R v1119 v9 112
    have v366:= R (R v45 (R (R v8 (R v42 (R (R (R (R (R v8 (R v42 (R v10 (R (R (R v32 (R (R (R v7 (R v3 (R (R v0 (R (R (R (R (R v45 (R (R (R v2 (R (R (R (R (R (R v3 (R v10 (R (R (R (R (R (R (R (R v8 (R v42 (R (R v32 (R (R (R v7 (R (R v0 (R (R (R (R v16 (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R v45 (R v3 (R v10 (R (R (R v2 (R (R (R v7 (R (R (R v0 (R (R (R v1 (R (R (R v1 (R (R (R v7 (R v3 (R v10 (R (R (R v2 (R (R (R (R (R v8 (R v42 (R (R v32 (R (R (R v0 (R (R (R (R (R (R (R v45 (R (R v53 (R (R (R v157 (R v29 (R (R (R (R v25 (R v259 (R (R v733 v1110 95) v123 23) 31) 93) v47 160) v267 79) v687 107) 190) 75) v75 58) v88 74) 122) (R v0 (R v1 (R (R (R (R (R (R (R (R v7 (R v2 (R (R (R (R (R (R (R v16 (R (R (R (R (R (R (R (R v45 (R (R (R (R (R v8 (R v3 (R (R (R (R (R (R (R v8 (R (R (R v1 (R (R v7 (R v2 (R (R (R v0 (R (R (R (R v42 (R v45 (R v3 (R (R v67 v956 160) (R (R (R (R v25 (R (R v25 (R (R v2 (R (R (R v8 (R v25 (R (R (R v1107 v286 103) v267 75) v732 15) 79) 91) v21 27) v22 24) 20) v225 95) 79) (R (R v157 v177 74) v267 75) 10) 79) v733 93) v1110 95) v123 23) 31) 106) 36) 43) v6 104) v12 80) v19 30) 62) v22 24) v96 28) 20) 26) v33 90) 63) v305 59) v114 107) 91) v21 27) (R (R v128 (R v104 (R v221 (R (R (R (R (R v121 (R (R (R (R v25 (R v564 (R (R v13 (R v733 v1113 95) 87) (R v0 (R (R (R (R (R v702 (R v67 (R (R (R (R (R (R v86 (R (R (R v409 (R v276 v109 16) 15) v573 11) v304 14) 75) v47 190) v1090 143) v9955 142) v542 7) v285 68) 160) 71) v822 51) v123 31) v117 39) v19 30) 62) 23) 103) 93) (R (R (R (R (R (R (R v8 (R (R (R (R (R (R (R (R (R v20 (R (R (R (R v13 (R v394 (R v476 (R (R (R (R (R (R (R (R v9914 v9915 211) v514 217) v350 214) v879 213) v589 19) v9921 89) v9923 22) v637 21) 83) 85) 87) v513 215) v117 23) v1111 223) 39) v510 231) v9934 203) v606 71) v225 95) v286 103) v267 75) v516 234) v1112 219) 91) v21 27) v419 256) v512 248) v193 56) v880 247) v66 119) 79) v413 202) v177 10) 74) v645 250) v418 228) v347 122) v73 100) 86) 116) 118) v66 119) 55) v1114 235) v646 251) v114 107) v305 59) 106) 91) v21 27) v193 56) v519 220) v518 236) 36) v420 218) v517 204) v6 104) v12 80) v421 254) v648 238) v414 230) 38) v422 222) v19 30) v521 239) v417 212) v22 24) v96 28) 20) 26) v509 210) v308 82) v33 90) v1115 224) v10019 246) v416 255) v415 253) 63) 62) 123) 36) v1116 240) v60 46) v39 78) v59 102) v74 109) v19 30) 62) v164 126) v323 47) 111) v6 104) 43) 91) v21 27) v515 252) v22 24) v96 28) 20) v451 84) v12 80) 112) 106) 26) v33 90) v563 96) 63) v1117 127) (R (R (R v13 (R v17 (R (R v361 v1093 148) v123 31) 22) 23) v113 86) v89 87) 88) 63) v1117 127) v19 30) 62) v164 126) v96 28) 26) v33 90) v18 4) 20) v451 84) v12 80) 112) 106) 36) v563 96) (R (R (R (R (R v17 (R (R v433 (R v55 (R v653 (R (R (R (R v87 (R v86 (R (R (R (R (R (R (R v53 (R (R (R (R (R (R (R (R (R (R (R v1 (R v564 (R (R (R (R (R (R (R (R (R (R v10087 v10088 231) v10090 215) v901 247) v10093 39) v365 87) v66 55) v415 253) v639 211) v1111 223) v514 217) 103) 63) v416 255) v646 251) v446 83) v10106 95) v10108 89) v138 127) v305 59) v1114 235) v642 203) v413 202) 123) v645 250) v267 79) v687 107) v573 11) v177 10) v88 122) 75) 74) v418 228) v342 68) v73 100) 70) 116) 119) v113 88) 86) v350 214) v511 246) v167 22) v264 118) 54) v1115 224) v563 96) v516 234) v1112 219) v419 256) v512 248) v193 56) v519 220) v518 236) v520 244) v420 218) v517 204) v1116 240) v39 78) v74 109) v421 254) v648 238) v60 46) v414 230) 38) v59 102) v422 222) v19 30) 62) v164 126) 26) v521 239) v323 47) 111) v6 104) 43) 91) v21 27) v515 252) v417 212) v509 210) v308 82) v451 84) v12 80) 112) 106) v33 90) (R (R (R (R v20 (R (R (R (R v13 (R v1 (R v25 (R (R (R v67 (R (R (R (R (R v68 (R (R v17 (R (R v205 (R (R (R (R v198 (R v171 (R v433 v66 119) 54) 55) (R (R v254 v135 53) v273 57) 61) v388 177) v113 88) 129) v257 50) 86) v206 2) 18) v361 22) v129 191) v47 190) v50 148) 160) v1118 96) v123 31) 93) 63) 23) v286 79) v208 127) v103 87) 103) v10209 51) v933 3) v174 39) 35) v18 4) v96 28) v22 24) 20) v451 84) v193 56) 36) v60 46) v39 78) v74 109) v19 30) 62) v164 126) 106) 26) v33 90) v323 47) 111) v6 104) v12 80) 112) 43) 91) v21 27) (R v45 (R (R v8 v1042 91) v21 27) 36) 60) v452 48) v131 12) 43) 91) v21 27) 36) v1002 128
    have v1120:= R (R v4 (R (R (R v4 (R (R (R v4 (R (R v45 (R v3 (R (R v4 (R (R v8 (R (R v7 (R (R v53 v1036 123) v154 122) 90) (R v45 (R (R v4 (R (R v3 (R v10 (R (R v0 (R (R (R v4 (R (R v45 (R (R v16 (R (R (R (R (R (R (R (R (R v8 (R v23 (R (R v696 (R (R v116 (R v1 (R (R v53 (R (R (R (R v2 (R (R v20 (R v25 (R (R (R (R v100 (R v245 (R (R (R (R (R v102 (R v17 (R (R v372 (R v433 (R (R (R (R v188 (R (R (R (R v898 v240 85) v1113 95) v589 83) (R (R v550 v146 7) v312 24) 23) 87) v66 55) v899 71) v375 6) 119) 70) v113 88) 86) 19) v167 22) v35 118) v50 148) v1019 136) 54) 160) v1118 96) v308 82) v22 24) 93) 39) v154 90) 20) v70 79) v175 103) v439 80) 122) v28 84) 63) 111) v114 123) 116) v182 127) 107) 91) v21 27) v193 56) (R (R (R (R v2 v1060 84) v1056 20) v1057 36) v473 68) 4) v124 16) v60 46) v39 78) v74 109) v61 40) 38) v59 102) 36) v734 28) 12) v366 76) v19 30) 62) v179 126) 112) 106) v131 43) 12) v366 76) 36) 26) 91) v21 27) 12) v366 76) 106) 36) (R v45 v435 36) 60) 12) v366 76) v438 48) 12) v366 76) (R v1062 v9 112) 128) 12) v366 76
    have v367:= R (R v5 (R (R (R v10 (R v723 (R (R v5 (R (R v1119 v368 112) v11 88) 96) v1120 32) 76) 48) v368 112) v11 88) 96) v1120 32
    have v735:= R (R (R v7 (R (R (R v8 (R v42 (R v367 (R (R v45 (R (R v3 (R v10 (R (R (R (R (R (R (R (R (R v0 (R v16 (R v32 (R (R (R (R v400 (R (R (R (R (R (R v10 (R (R (R v367 (R (R v45 (R (R v8 (R v3 (R (R v3 (R v10 (R (R v16 (R v367 (R (R (R (R v7 (R (R (R v0 (R (R (R (R (R v400 (R (R (R v8 (R v42 (R (R v32 (R (R (R v49 (R v48 (R (R (R (R (R v1 (R v360 (R v157 (R (R (R v104 (R v564 (R (R (R v13 (R v54 v123 31) 23) v365 87) v66 55) 103) 119) v267 79) v263 88) 75) 68) 63) v88 74) v114 107) v305 59) v362 127) 122) 123) v74 109) v323 47) 111) v12 80) 43) 91) v21 27) v133 191) 190) v19 30) v60 46) v6 104) v152 58) 62) v164 126) v9 128) 26) v33 90) v193 56) v30 116) 52) 38) v59 102) 112) 106) (R (R v2 (R (R v1032 (R v634 (R v87 (R (R v10465 v88 122) v446 123) 74) 83) 75) v34 68) 84) v144 20) 60) 106) 91) v21 27) 36) v30 116) 52) v9 128) v12 80) 112) (R (R (R v100 (R (R (R v200 (R v58 (R (R v284 (R (R (R (R v49 (R (R v25 (R v2 (R (R v1 (R (R (R (R v443 (R v134 (R v304 v10485 10) 14) 61) v547 50) v546 51) v732 15) 63) v305 59) 20) 79) v362 127) 123) (R v3 (R (R v0 (R v10 (R (R (R (R (R v7 (R (R (R (R (R (R v8 (R (R (R (R v111 (R v48 (R v49 (R (R (R v245 (R v1016 (R (R v217 v446 83) v10260 20) 75) 96) v88 74) v35 54) 123) 122) 118) v34 68) v28 116) v139 88) 91) v21 27) v193 56) v565 24) v124 16) v734 28) 26) v33 90) v6 104) v60 46) v12 80) 112) 62) v164 126) 106) 84) v173 93) v10501 55) 86) v10504 60) 94) 119) v307 95) v11 88) 96) v734 28) v124 16) 12) v133 191) v996 150) v1104 142) v47 160) 190) v323 47) v19 30) v152 58) 111) 38) 62) v12 80) v9 128) v74 109) v59 102) v39 78) v60 46) v6 104) v164 126) 112) 106) v193 56) 36) v30 116) 52) 43) 91) v21 27) v565 24) 26) v33 90) v452 48
    have v738:= R v45 (R (R v4 (R (R v367 (R (R v45 (R v10 (R (R v4 (R v367 (R (R (R v8 (R v696 v131 43) 91) v21 27) v30 116) 52) 12) v735 76) 112) 36) v566 60) 52) v237 48) 12) v735 76) 36
    have v576:= R v3 (R (R v45 (R (R v5 (R (R (R v10 (R (R v4 v237 12) (R (R v5 (R (R v569 v368 112) v11 88) 96) v738 32) 76) 48) v368 112) v11 88) 96) v738 32) 36) v239 108) 106
    have v976:= R (R v456 v123 31) v155 24
    have v752:= R v3 (R (R v45 v131 36) v239 108) 106
    have v753:= R (R v10 v57 48) v60 112
    have v997:= R v3 (R (R v576 (R (R (R (R (R v8 (R v576 (R (R v5 (R (R v2 (R (R (R v4 (R (R (R v7 (R (R (R v3 (R v460 (R (R (R (R v0 (R (R v100 (R (R (R (R v10 (R (R (R v23 (R v768 v114 123) 107) v998 43) v7304 16) 48) (R (R (R v16 v400 38) v59 102) v6 104) 112) v47 190) v140 176) 160) v19 30) 62) v750 116) v75 58) v1295 126) 122) 106) v193 56) v751 28) 26) v313 90) v124 16) 12) v93 76) v22 24) 20) v461 84) 32) v141 96) 92) 91) v21 27) (R (R v23 v462 107) (R (R v8 (R v576 (R (R v4 v752 12) v93 76) 92) 91) v21 27) 43) 108) (R (R v8 (R (R v4 (R (R (R v460 v1329 108) v1331 122) v313 90) 12) v93 76) 91) v21 27) 128) (R v3 (R (R v10 (R (R (R v45 (R v16 v61 38) 36) v59 102) v1328 108) 112) v62 48) 106) 40) 92) v753 46) 106
    have v982:= R v36 (R v3 (R v69 v1661 108) 106) 100
    have v985:= R v36 (R v1060 v669 68) 100
    have v695:= R (R v130 v123 31) v155 24
    have v552:= R v3 (R v91 v92 108) 106
    have v701:= R v3 (R v10 (R (R v37 v8718 108) v6 104) 112) 106
    have v151:= R v3 (R (R (R v3 (R (R v4 (R (R v3 (R v105 (R v45 (R v266 (R (R v701 v237 48) v999 80) 78) 36) 74) 106) v997 110) 12) (R (R v4 (R v10 v684 48) 12) v92 112) 108) 106) (R (R (R v8 (R v3 (R v982 (R (R v42 (R v115 v63 48) 43) v14 108) 36) 106) 91) v21 27) v997 110) 76) (R (R (R (R v10 v723 48) v239 108) v1002 76) v9 112) 128) 106
    have v924:= R v550 v1019 136
    have v709:= R v5 v1021 96
    have v1022:= R (R v0 (R v151 (R (R v3 (R (R (R v701 v673 110) v301 48) v41 32) 106) v551 128) 64) 62) v552 126
    have v711:= R v151 (R (R v8 (R v3 (R (R (R (R (R v3 (R (R (R v8 (R (R (R v7 (R (R v1 (R v362 (R (R (R v8 (R v3 (R (R (R v151 (R (R (R v362 (R v53 (R v982 (R (R v2 (R (R (R (R v3 (R (R (R (R v8 (R (R v7 (R (R v0 (R (R v42 (R (R v151 (R (R (R (R (R (R (R v701 (R v32 (R (R (R (R (R v673 (R (R (R v25 (R (R (R (R v360 (R (R (R (R (R v17 (R v284 (R v361 v255 148) 150) 22) (R (R v8 (R (R (R (R v1009 (R (R (R (R v505 (R v7786 v1020 118) 119) v7789 85) v1008 94) v7792 125) 89) v1011 83) (R (R v8 (R (R v0 (R v3 (R (R (R (R v505 (R v7775 (R (R (R (R (R v2 v102 20) v589 19) v472 84) (R v943 v258 190) 148) v609 61) 83) 125) v433 54) v240 85) v147 119) 106) 62) v708 95) 91) v21 27) 87) v708 95) 91) v21 27) 86) v263 88) v342 70) v285 71) 68) v7810 30) v41 63) v565 24) 93) v162 79) v88 74) 32) v74 109) v39 78) v753 46) v172 102) 111) 110) v131 12) v7825 48) v6 104) v551 128) v12 80) (R (R v8 (R v3 (R (R v5 (R (R (R (R v10 (R (R (R v0 (R (R (R v1 (R (R v548 (R (R (R (R (R (R (R v7475 (R v37 (R v17 (R (R (R (R v1009 (R v224 v1008 93) 89) v1010 30) v163 78) v1011 83) 22) 110) 94) v665 87) v575 86) v235 84) v178 104) (R (R v53 v154 122) v454 92) 90) v457 95) 88) v138 123) 127) v692 63) v7489 60) 62) v79 80) v91 126) 112) (R (R v8 (R v3 (R (R (R (R v0 (R v1 (R (R v53 v138 123) v71 122) 127) 126) v6737 63) v6739 62) v6744 60) 106) 91) v21 27) 48) v141 92) v7497 128) 96) (R (R (R v0 (R v10 v91 112) 126) v781 48) v355 62) 32) 106) 91) v21 27) 56) 64) v93 92) 43) v427 108) 62) v552 126) 26) v138 123) 91) v21 27) v30 52) v75 58) 106) v308 82) v33 90) v18 4) 20) v28 84) 36) 122) 116) v138 123) v551 128) 64) v93 92) v427 108) 106) 91) v21 27) (R (R v2 (R v709 v96 32) 20) v28 84) 28) 116) 127) v1022 63) 26) v33 90) v93 92) 91) v21 27) v427 108) 106) v12 80) (R (R v5 (R (R (R (R (R v1 (R v115 v534 48) 63) v368 110) v1021 127) v710 92) v11 88) 96) (R (R (R v0 v164 126) v533 48) v532 62) 32) 60) v427 108) v551 128) 106) 91) v21 27) 64
    have v363:= R v151 (R (R v8 (R (R v10 (R (R (R v10 (R v151 (R (R v8 (R v3 (R (R (R (R v1 (R (R (R v5 (R v0 (R (R (R (R v3 (R (R v106 v71 122) v14 108) 106) (R v153 (R v80 (R (R v423 v674 79) v243 109) 94) 95) 110) v27 80) v11 88) 126) 96) v301 62) v358 32) 63) (R v151 (R (R v3 (R (R (R v8 (R (R (R v10 (R (R v53 (R (R v0 (R v709 v300 32) 62) v71 126) 122) v138 123) 48) v711 112) v93 92) 91) v21 27) v14 108) 106) v137 128) 64) 127) v137 128) v93 92) 106) 91) v21 27) 64) 48) v711 112) (R (R (R v1 v709 127) v533 32) v534 63) 60) 48) v711 112) 91) v21 27) 64
    have v712:= R v3 (R (R v8 (R v151 (R (R (R v5 (R (R (R (R v49 (R (R (R v934 v138 123) v524 128) v7982 122) 108) v138 123) (R (R v548 (R (R v10 (R (R v4 (R (R v36 v237 36) v73 100) 12) v363 76) 48) v79 112) 80) v11 88) 116) v141 92) 96) (R v3 (R (R v8 (R (R v151 (R (R v10 (R (R v0 (R (R (R v151 (R (R (R v4 (R (R v8 (R v53 (R v460 v313 90) 92) 91) v21 27) 12) v363 76) v137 128) 64) v239 108) v71 122) 126) v300 62) 48) (R v3 (R (R (R v4 (R v182 v752 43) 12) v363 76) v92 108) 106) 112) 64) v138 123) 91) v21 27) 106) 32) v137 128) 64) 91) v21 27) 106
    have v1024:= R (R v1 (R v151 (R (R (R v10 (R v0 v552 126) 112) v41 62) v358 48) 64) 63) v712 127
    have v1026:= R (R v151 (R (R v8 (R v3 (R (R (R v1 (R (R v5 (R (R (R v10 (R (R v0 (R (R (R v106 v239 108) (R v5 (R (R (R v8 (R v3 (R (R (R (R v4 (R v1015 (R v5 (R v153 (R v713 (R (R (R v25 v925 78) v659 79) v929 93) 94) 80) 96) 90) 12) v309 95) v369 78) v243 109) 106) 91) v21 27) v11 88) 96) 110) v71 122) 126) v301 62) 48) (R (R v8 (R (R v5 (R (R (R v1 (R v3 (R (R v1022 v79 80) v92 108) 106) 63) v712 127) v141 92) 96) v1024 32) 91) v21 27) 112) v141 92) 96) v1024 32) 63) v712 127) v137 128) 106) 91) v21 27) 64) v363 76
    have v24:= R v1026 (R (R v4 (R v151 (R (R v8 (R v3 (R (R (R v10 (R (R (R (R v1 (R v5 (R v0 (R (R (R (R (R v713 (R v1015 v8100 90) 94) v71 122) v457 95) v141 92) v11 88) 126) 96) 127) v1025 62) v533 32) v534 63) 48) (R v151 (R (R v1026 (R (R v8 (R v3 (R (R (R v0 (R (R (R (R (R (R (R v4 (R v37 (R v266 v231 78) 80) 12) v363 76) v6 104) (R v5 (R v1 (R (R (R (R v495 v141 92) v11 88) v74 109) v39 78) 127) 96) 110) v8043 63) v532 32) v1025 48) 62) v92 108) v552 126) 106) 91) v21 27) 60) v137 128) 64) 112) v137 128) 106) 91) v21 27) 64) 12) v363 76) 60
    have v558:= R v227 v78 28
    have v922:= R v387 v8406 90
    have v766:= R (R (R (R (R (R v17 (R v16 v862 102) 86) v757 22) v195 38) v776 118) (R v16 v465 102) 104) v195 38
    have v1069:= R v1064 v1065 258
    have v1073:= R v9281 v9282 682
    have v219:= R v9298 v9299 703
    have v325:= R v1076 v1077 745
    have v554:= R v9306 v9307 746
    have v555:= R v9311 v9312 766
    have v326:= R v1078 v1079 775
    have v1039:= R v728 v9315 795
    have v498:= R v9316 v9317 796
    have v717:= R v9318 v9319 815
    have v327:= R v1081 v1082 816
    have v716:= R v9321 v9322 835
    have v328:= R v1083 v1084 836
    have v604:= R v9323 v9324 855
    have v329:= R v1085 v1086 856
    have v559:= R v729 (R v9325 v9326 875) 301
    have v382:= R v729 (R v1087 v1088 876) 301
    have v594:= R v664 (R v728 v1080 795) 285
    have v474:= R v730 v9334 271
    have v608:= R v562 (R v9327 v9328 896) 306
    have v491:= R v430 (R v667 (R v937 v530 918) 307) 309
    have v706:= R v550 v9348 136
    have v791:= R v276 v9351 143
    have v314:= R (R (R v8 (R v4 v573 76) 91) v99 27) v9366 12
    have v649:= R v2 (R (R v8 v10425 91) v783 27) 84
    have v561:= R v8 v487 27
    have v1092:= R v24 (R (R v182 v64 43) v9370 108) 42
    have v1023:= R v36 (R v445 (R (R v36 (R (R v540 v263 68) v178 104) 100) v9378 108) 116) 100
    have v1006:= R (R (R v24 (R (R (R v16 v343 102) v159 110) v9383 38) 42) v178 104) v444 70
    have v215:= R (R v25 v913 78) v507 109
    have v306:= R v10 (R v24 v81 42) 48
    have v577:= R v308 v570 90
    have v697:= R (R v108 v197 46) v181 102
    have v496:= R (R v464 v758 14) v579 2
    have v1094:= R v24 v64 42
    have v693:= R (R (R v17 (R v7 v700 90) 86) v166 22) v19 26
    have v158:= R v36 (R v65 v782 108) 100
    have v1040:= R v398 (R (R v1089 (R v1075 v727 724) 270) (R v474 v5145 15) 14) 723
    have v597:= R (R v102 v282 19) v7443 4
    have v448:= R (R v455 v745 2) v1217 50
    have v801:= R (R v17 v1236 22) v570 86
    have v775:= R (R v959 v507 110) v156 111
    have v799:= R (R v353 v167 22) v264 118
    have v984:= R v844 v535 31
    have v719:= R v476 (R v1708 (R (R v1554 v1555 93) v168 31) 85) 95
    have v101:= R (R v32 v175 111) v571 104
    have v819:= R v32 (R v37 (R (R (R v25 v163 78) v156 109) v70 79) 110) 111
    have v936:= R (R v49 v779 123) v10375 60
    have v218:= R (R (R v724 v9276 259) v1073 671) (R (R (R v1069 v9277 661) v1073 671) v1671 2) 3
    have v148:= R v951 v56 108
    have v698:= R (R (R v55 v194 118) v381 128) v6 104
    have v584:= R (R v48 v578 122) v945 92
    have v318:= R v13 (R v852 v95 19) 23
    have v765:= R (R v32 v7912 108) v12 80
    have v610:= R (R v201 v273 61) v274 59
    have v841:= R v108 v706 166
    have v741:= R v9249 (R v9248 v444 88) 70
    have v246:= R (R (R (R v37 v381 128) v6 104) v231 80) v913 110
    have v851:= R (R v67 v26 28) v19 30
    have v1001:= R (R v55 v381 128) v6 104
    have v191:= R v128 (R v1027 v8102 116) 128
    have v272:= R v24 (R (R v10 v1092 112) v81 48) 42
    have v458:= R (R v158 v994 116) v426 36
    have v475:= R v7382 (R (R (R v430 (R v667 (R v562 (R (R v725 v9287 908) v9289 919) 306) 307) 309) (R (R v430 (R v562 (R (R v725 v1072 908) v530 918) 306) 309) (R v526 v6999 57) 929) 51) (R (R (R (R v667 (R v430 (R v660 (R v937 (R v530 (R v662 v661 939) 929) 918) 313) 309) 307) v5575 57) v5577 53) v5579 51) 50) 907
    have v917:= R v7 (R v24 (R (R v553 v583 10) v1007 106) 42) 26
    have v183:= R v16 (R (R v16 (R v320 v181 110) 102) v705 118) 102
    have v704:= R v10 (R (R v32 (R v37 (R (R v80 (R v153 (R (R v1005 v163 78) v83 93) 95) 94) v46 109) 110) 111) v6 104) 112
    have v988:= R v24 v9444 42
    have v484:= R (R (R v704 v41 32) v301 48) v11 88
    have v1099:= R v10 (R v24 (R v40 v549 36) 42) 112
    have v275:= R v24 (R (R v1099 v9505 108) v9510 48) 42
    have v975:= R v2 (R (R v242 v472 83) v34 68) 84
    have v786:= R (R v80 v166 32) (R (R (R (R v8089 v8090 86) v1010 22) v7687 90) v746 26) 94
    have v582:= R v1099 (R v438 v684 108) 48
    have v379:= R v16 (R v862 v378 118) 102
    have v390:= R (R v10 (R v704 v145 128) 112) v11 88
    have v764:= R v24 (R (R v7 v1391 90) v583 26) 42
    have v248:= R (R v13 v1394 87) v1396 23
    have v249:= R (R v24 (R v69 v81 36) 42) v76 108
    have v77:= R v10 v249 48
    have v345:= R v24 (R (R v69 v214 36) v76 108) 42
    have v110:= R (R (R (R v1649 v591 39) v790 103) v289 107) v742 43
    have v614:= R (R (R v77 (R (R (R v1 (R v0 (R (R (R (R (R (R v69 (R v24 (R (R v200 (R v48 (R v49 (R v55 (R (R (R (R (R v115 (R v169 (R (R (R (R v1 (R (R (R v1 (R (R v23 (R (R v377 (R v54 (R (R v13 (R (R (R (R v20 (R (R v104 v295 104) v11 88) 103) v117 39) v392 56) v290 119) 23) v778 87) 55) 91) v779 59) 43) v248 31) 63) (R v54 v82 59) 107) v248 31) 63) (R (R (R v29 (R (R (R (R (R (R v23 (R v17 (R (R (R v379 (R (R v20 (R v785 (R v108 v556 6) 7) 39) v378 102) 38) v82 59) v101 103) 86) 107) v786 22) v1607 40) v64 43) v787 34) v1610 35) 30) v321 166) v133 190) 191) v110 47) v159 46) 111) 110) v249 48) v35 54) v199 58) v66 55) 118) 123) 122) 119) v30 116) 42) 36) v11 88) v6 104) v345 60) v248 31) v484 64) 62) 63) v15 92) v145 128) 112) v76 108) v27 80
    have v493:= R (R (R (R (R (R (R v2 (R (R (R v185 (R v242 (R v86 (R (R (R v1045 v351 87) v1167 91) v649 19) 75) 83) 119) v28 116) v34 68) 84) v27 80) v275 12) v15 92) v76 108) v11 88) v6 104
    have v596:= R (R (R v8 (R v13 v558 23) 27) v94 87) v309 91
    have v655:= R (R (R v596 (R v318 v333 151) 148) v94 87) v22 24
    have v868:= R (R v69 (R v77 (R v493 (R (R v1 (R (R (R (R (R (R (R (R (R (R v24 (R v0 (R (R (R (R v390 (R v115 (R v169 (R (R (R (R (R (R (R (R v23 (R (R (R v8 (R v20 (R (R (R (R (R v69 (R v77 (R (R (R (R v24 (R (R v23 (R (R v20 (R (R (R v8 (R (R v169 (R (R v115 (R (R v1 (R (R v0 (R (R (R v390 (R (R (R (R v493 (R (R (R (R (R (R (R v218 (R v219 (R v398 (R (R v9302 v9303 733) (R (R v9309 v9310 754) (R (R v9313 v9314 774) (R (R (R v69 (R v77 (R (R (R (R v24 (R (R v23 (R (R v20 (R (R (R v390 (R v493 (R (R v8 (R (R (R (R v169 (R (R v115 (R (R v1 (R (R v0 (R (R (R (R (R (R (R (R (R (R (R (R v54 (R (R (R (R (R (R (R v318 (R v126 (R v94 (R (R (R (R (R (R v16 (R v87 (R v157 (R (R (R (R v68 (R v598 (R v53 (R (R v387 (R (R (R (R v17 (R v800 (R (R (R v385 (R v108 (R v292 (R (R (R (R v496 (R v276 v9349 143) 15) v220 16) v471 7) v481 45) 61) 6) 37) v1751 29) v799 54) 89) 86) v1756 26) v801 82) v386 22) 90) v199 58) 122) 25) 18) v271 123) v314 11) v34 84) 75) 68) 38) v599 70) v278 74) v478 102) v279 3) (R (R v94 v39 78) v74 109) 106) 78) 35) 87) v321 166) v612 164) v650 155) v1803 151) v331 148) v133 190) 191) v275 12) v11 88) v483 100) v6 104) v345 60) v248 31) v18 4) v484 64) v614 52) v631 94) v159 46) 62) v110 47) 63) v46 109) 110) v225 79) 111) v22 24) v160 34) v78 28) 27) v42 91) 20) 32) v15 92) v90 40) 39) v101 103) 107) v64 43) 42) v145 128) v249 48) v27 80) 112) 36) v76 108) (R (R (R (R (R (R v53 (R (R v126 (R (R (R v387 (R (R v655 (R (R (R (R (R v262 (R v16 (R (R v8 (R (R (R (R (R v0 (R (R v102 (R v68 (R (R (R (R v800 (R (R (R (R (R v17 (R v455 (R (R v2112 (R (R (R v29 (R (R v1091 v9357 181) v637 21) 190) v135 61) v407 37) 85) v799 54) 53) 86) v257 50) v206 2) (R v2 (R (R v361 v96 28) v18 4) 20) 22) v7758 30) 26) v2158 89) v801 82) v900 25) 18) 19) v18 4) 62) v22 24) v78 28) v274 57) v315 51) 27) (R (R (R v198 (R (R (R (R (R (R (R v664 (R v5542 v5543 794) 285) (R (R v717 (R (R v716 (R (R v604 (R (R v559 (R (R v608 (R (R (R (R (R (R (R v1069 (R v724 v1068 259) 661) (R v1066 v1067 683) 672) v1070 693) v1071 704) (R v108 v579 6) 2) v223 54) (R (R (R (R (R (R v726 v727 724) (R (R v730 (R v726 v1074 724) 271) (R v325 (R (R (R v277 v326 765) v594 785) v2783 29) 755) 15) 734) v554 735) v555 756) v499 776) v498 786) 714) 50) v327 806) 886) v328 826) 865) v329 846) 845) v382 866) 825) v383 887) 805) v491 907) v475 897) v252 45) v330 29) v135 53) 61) v522 166) v331 191) 148) 38) 87) v599 70) v278 74) v478 102) v595 93) 78) v279 3) 90) v829 106) v199 58) 35) v526 929) 122) (R (R v69 (R (R v1 (R (R (R (R (R v218 (R v219 (R v398 (R (R (R v198 (R (R (R (R (R (R (R (R (R (R v596 (R (R (R (R v157 (R (R (R (R (R v474 (R (R v791 (R (R v592 v593 39) v743 23) 7) v109 16) 15) v325 734) v277 755) v314 11) v326 765) 75) v594 785) v278 74) v595 93) 78) v327 806) v328 826) v329 846) v382 866) v383 887) v475 897) v252 45) v330 29) v135 53) 61) v403 148) v612 191) 723) 713) 692) v27 80) v275 12) v15 92) v248 31) 63) v18 4) 36) v76 108) 164) v315 51) v274 57) v82 123) (R (R v49 v1668 123) v28 116) 84) 59) 784) 764) 744) 723) 713) 692) v11 88) v483 100) v6 104) v345 60) v248 31) v18 4) 20) v484 64) v614 52) v631 94) 32) v15 92) v159 46) 62) v110 47) 63) v46 109) 110) v225 79) 111) v160 34) 27) v42 91) v90 40) 39) v101 103) 107) v64 43) 42) v145 128) v249 48) v27 80) 112) 36) v76 108) (R (R (R (R v191 (R v13 (R (R v94 (R (R (R v16 (R v157 (R (R (R v53 (R (R (R v126 (R (R (R (R (R v29 (R v385 (R v108 (R (R (R (R (R v496 v791 15) v2819 7) v797 16) v618 29) v597 3) 6) 37) 30) (R (R (R (R (R v334 (R v322 v556 6) 7) v233 37) v9488 46) v527 166) v9491 167) 45) v403 148) v527 166) v2190 190) 164) (R v16 (R (R v0 (R (R (R (R v385 (R (R v29 (R v292 (R (R (R (R v841 (R v496 (R v276 v9350 143) 15) 6) v252 45) v797 16) v618 29) 61) 30) v497 190) 166) v4718 7) v279 3) v567 37) 62) v90 40) 38) 35) v199 58) 122) v271 123) v314 11) 75) 38) v278 74) v478 102) 78) v35 54) 87) 118) v185 84) v117 23) v66 119) 55) v90 40) v78 28) 39) 27) v101 103) v42 91) 107) v160 34) v64 43) v22 24) v225 79) v46 109) v110 47) v159 46) 111) 110) 32) v249 48) v614 52) v484 64) 62) 42) v27 80) v275 12) v15 92) v11 88) v145 128) v483 100) v6 104) v345 60) v248 31) 63) v18 4) 20) 112) 36) v76 108
    have v919:= R (R v77 (R (R v69 (R v1 (R (R v24 (R (R v493 (R (R v868 (R (R v77 (R (R v69 (R (R (R (R (R v24 (R v704 v81 48) 42) v27 80) v15 92) v11 88) v145 128) 36) v76 108) 112) (R (R (R v868 (R (R v77 (R (R (R (R (R (R v48 (R v55 (R (R v115 v249 48) v440 110) 118) 122) v15 92) v76 108) v11 88) v145 128) v6 104) 112) v345 60) 126) (R (R (R (R v115 (R (R (R (R v8 (R (R v13 (R (R v23 (R (R v20 (R v655 v117 55) 39) v101 103) 107) v64 43) 23) v94 87) 27) v507 109) (R v10 (R (R (R (R (R v115 (R (R v58 (R v309 v507 109) 95) v246 78) 110) v11 88) v27 80) v710 92) v384 128) 112) 91) v246 78) 110) v249 48) v28 84) v30 52) 116) v631 94) 32) 126) v18 4) 20) v248 31) 42) v27 80) 63) 36) v145 128) 112) v76 108
    have v918:= R (R v24 (R (R v0 (R (R (R (R (R v24 (R (R v387 (R v668 (R (R v157 v311 75) v3833 74) 79) 90) v199 58) 42) v27 80) v275 12) v15 92) v76 108) 62) v829 106) 42) v46 109
    have v658:= R (R (R (R v24 (R v69 (R (R v77 (R (R (R (R v58 (R (R (R v77 (R (R (R (R (R v58 (R (R (R v69 (R (R v24 (R (R v115 (R v169 (R (R (R v53 (R (R v23 (R (R (R v157 v917 74) v271 75) (R (R v668 v70 79) v156 109) 90) 107) v64 43) 123) v918 122) v163 78) 111) 110) v249 48) 42) v275 12) 36) v76 108) v345 60) 94) v919 95) v27 80) v11 88) v145 128) 112) v15 92) (R (R (R (R v23 v819 107) v64 43) v81 48) v777 93) 126) 94) v919 95) v6 104) v145 128) 112) v11 88) 36) 42) v27 80) v15 92) v76 108
    have v303:= R v24 (R v10 (R (R (R v65 v81 36) v30 116) v76 108) 48) 42
    have v954:= R v0 (R v658 (R v77 (R (R (R v40 (R v1 (R (R (R (R (R v24 (R (R (R (R (R (R (R (R v390 (R v115 (R v169 (R (R (R (R (R (R (R v143 (R v8 (R (R (R (R (R v54 (R (R v49 (R v53 (R (R (R (R v387 (R (R v2 (R v29 (R v58 (R (R (R (R v596 (R v770 (R v17 (R (R (R v353 v6995 94) v5377 82) v599 70) 86) 18) 78) v786 22) v78 28) v18 4) 95) 30) 20) v918 94) 90) v199 58) v920 118) v28 84) 122) 116) v5396 123) 59) v31 31) v280 148) v468 191) v180 190) 27) 184) v42 91) v46 109) v5407 47) v921 46) v98 24) v5411 106) 111) 110) 32) v214 60) v64 43) v81 48) v145 128) (R (R v0 (R (R (R (R (R v24 (R (R (R (R (R v2 (R v48 (R (R v122 (R (R v87 (R v922 v923 106) 74) v199 58) 82) v34 68) 122) 84) v44 128) v458 20) v466 60) v30 116) 42) v27 80) v275 12) v15 92) v76 108) 62) v11 88) 52) v393 55) v11 88) 42) v27 80) v15 92) v470 40) v692 64) 63) 36) v76 108) v766 54) 112) 56) 62
    have v38:= R (R (R (R v24 (R v1 (R v658 (R (R v954 (R v77 (R v40 (R (R (R (R (R (R (R v23 (R v16 (R (R (R v20 (R v8 (R (R (R v77 (R v40 (R v24 (R (R (R v8 (R (R (R v954 (R (R v23 (R (R v20 (R (R v1 (R v658 (R (R (R (R v115 (R v390 (R v169 (R (R (R (R v215 (R v58 (R (R (R (R (R (R v2 v655 20) (R (R v217 v675 20) v34 68) 84) (R (R (R v2 v217 84) v18 20) v473 68) 4) (R (R (R v477 v798 68) v458 20) v30 116) 52) (R v8 v269 27) 83) v536 87) 95) 93) v423 94) v70 79) v31 31) 111) 32) 110) v246 78) v15 92) v469 55) 56) 63) v775 109) 39) v101 103) 107) v384 128) 126) v81 48) v27 80) 27) v42 91) v64 43) 42) 36) 112) v76 108) (R (R (R (R (R (R (R v13 (R v2 (R v17 (R (R (R v108 v161 6) v754 54) (R (R v318 v677 151) v535 31) 166) 22) 20) 23) (R (R (R v37 v197 110) v384 128) v79 80) 46) v575 86) v235 84) v665 87) v132 24) v178 104) 88) 27) 39) v42 91) v101 103) 38) 107) (R (R (R (R v37 v181 110) v384 128) v79 80) v465 104) 102) v160 34) v64 43) v81 48) v469 55) v384 128) 36) 112) 126) v470 40) 56) 63) 42) v27 80) v76 108) (R (R v69 v272 36) v76 108) 127
    have v989:= R (R v5 (R v2 (R (R (R v5 (R v2 (R (R v122 (R (R (R v67 (R v456 (R v13 (R (R (R (R v7 (R v122 (R v17 v700 86) 82) 90) (R v8 v26 27) 26) v975 91) v207 22) 87) 24) 28) v976 23) v693 30) 82) v34 68) 84) 32) v38 96) (R (R (R (R v217 (R v8 (R v13 v472 87) 91) 83) v123 23) v31 27) v34 68) 31) 84) 32) v38 96
    have v986:= R v985 (R v24 v214 42) 36
    have v544:= R (R v48 v199 122) v7064 60
    have v987:= R v148 (R (R (R (R v1100 v9542 102) v749 38) v159 42) v60 106) 110
    have v930:= R v987 v988 48
    have v995:= R v303 (R (R (R (R v104 (R v55 (R v158 (R (R v1 (R (R v5 (R v24 (R v2 (R (R v122 (R (R (R v2 (R (R v122 (R (R (R (R (R v5 (R v24 (R v0 (R (R v989 (R (R (R (R (R v29 v930 46) v544 58) v47 190) v35 54) v693 30) 160) v41 64) 62) 42) 32) v38 96) v6 104) v56 108) v9 128) 82) v34 68) 84) v30 116) (R v183 (R (R (R (R (R (R v17 (R v344 (R (R (R v584 (R (R (R v108 (R v148 v988 48) 46) v697 110) (R v1 (R (R (R v2 (R (R v634 (R (R (R v5 (R (R v303 (R (R (R (R (R (R (R (R v5 (R v1 (R (R v13 (R (R v188 (R (R v695 (R v253 (R (R (R v54 (R v935 v790 111) 47) v542 71) v7012 59) 7) 28) v123 31) 103) (R v13 (R (R (R (R v253 v123 31) v155 24) v117 55) v146 7) 23) 39) 23) v983 64) 63) 32) v212 160) v321 191) v677 151) (R (R v8 (R (R v130 v7025 28) v260 31) 27) v975 91) 87) v212 160) v30 116) v6 104) 112) v983 64) 32) v38 96) v649 19) 83) v34 68) 84) (R (R (R (R (R v36 v1003 100) v144 36) v30 116) (R v36 v447 100) 68) v144 36) 20) v66 55) 63) 166) 60) v161 6) v207 24) 90) 22) v545 34) v61 40) v442 54) (R v1001 v705 118) 102) v698 86) 38) 126) 82) v34 68) 84) 42) 32) v38 96) 63) v56 108) 36) 118) 119) v9 128) v30 116) v6 104) 112
    have v990:= R v8 (R v42 v64 43) 91
    have v991:= R v990 v78 27
    have v1000:= R v303 (R (R (R v1 (R (R (R v5 (R (R (R v55 (R v104 (R (R (R (R v303 (R (R (R v55 (R v158 (R (R v24 (R v995 (R (R v48 (R (R (R v303 (R (R (R v158 (R v995 (R (R v49 (R (R (R (R v24 (R v0 (R (R (R (R (R v55 (R v0 (R (R (R v5 (R v1 (R (R v104 (R (R v158 (R (R (R (R (R (R v55 (R v0 (R (R (R v5 (R v1 (R v158 (R v104 (R (R (R v24 (R (R (R (R v55 (R v0 (R (R (R v5 (R v1 (R (R v158 (R (R (R v104 (R (R v24 (R v13 (R (R (R (R v5 (R v1 (R v13 (R v0 (R (R v158 (R (R v24 (R v695 v991 28) 42) v56 108) 36) v41 64) 62) 23) 63) 32) v38 96) (R (R (R (R v29 (R (R v292 (R (R (R (R v134 (R v17 (R v455 (R (R v379 (R v924 v579 6) 38) v743 7) 2) 86) 15) v135 53) v585 14) v166 22) 61) (R (R v292 v273 61) v9360 58) 57) 30) (R (R v253 v1731 7) v1733 19) 3) v47 190) v588 151) 160) v123 31) 23) 42) v66 55) 119) v22 24) v18 4) 36) v41 64) 63) 32) v38 96) v35 54) 62) 118) v9 128) v6 104) (R v103 (R (R (R (R v5 (R v1 (R v0 (R (R (R (R v5 (R v1 (R (R (R v24 (R v130 v991 28) 42) v22 24) v41 64) 63) 32) v38 96) (R (R (R (R v29 (R v292 (R (R v134 (R (R (R (R v54 (R v759 v1370 61) 64) (R (R v23 v82 107) (R (R v165 v174 35) v90 40) 43) 59) v593 7) v7173 47) 15) v585 14) 61) 30) v129 191) v47 190) v825 167) 160) v41 64) 62) 63) 32) v38 96) (R v990 v31 27) 31) (R (R v104 v365 119) v295 104) 103) 39) 87) 42) v56 108) v66 55) 119) 36) 63) 32) v38 96) v35 54) 62) 118) v9 128) v6 104) (R (R (R (R v32 (R v20 (R (R (R (R (R v13 (R v17 (R v23 (R (R (R (R v54 (R v29 v133 190) 191) v936 59) v166 30) v123 31) 43) 22) 23) v175 107) v110 47) v379 86) v103 87) 103) 111) v61 38) v90 39) v543 48) 40) v12 80) v56 108) 36) v66 55) 119) v41 64) 63) 32) v38 96) v35 54) 62) 118) v9 128) v6 104) v930 46) v544 58) 62) 42) v6 104) v546 51) v547 50) 123) v144 60) 20) 36) v56 108) v9 128) 112) v30 116) (R (R v148 v81 48) v440 110) 126) 122) v144 60) 20) 42) v56 108) 36) 118) v9 128) v6 104) 112) v30 116) (R (R (R (R (R (R (R v148 (R v32 (R (R (R (R v158 (R v1 (R (R v5 (R v24 (R v0 (R (R (R (R (R (R v24 (R v0 (R (R (R v5 (R v2 (R (R v122 (R v87 (R (R (R v917 (R v29 (R (R (R (R v17 v324 22) v996 150) v7271 18) v700 86) 190) 90) v278 78) v693 30) 74) 82) v34 68) 84) 32) v38 96) v159 46) 62) 42) (R (R (R (R v49 (R (R (R v292 (R v443 v133 191) 190) (R (R v23 v936 43) v82 107) 59) v134 61) 123) v547 50) v546 51) v144 60) 20) v159 46) v544 58) v35 54) v41 64) 62) 42) 32) v38 96) 63) 36) v30 116) (R (R v48 v566 60) v440 122) 126) v110 47) 111) 110) v127 14) v109 15) v52 48) v124 12) v251 24) v220 6) 16) v66 55) 119) 118) v9 128) v56 108) 32) v38 96) v30 116) 63) v12 80) v6 104) 112
    have v1014:= R (R (R (R (R v5 (R v24 (R v1 (R v303 (R (R v1000 (R (R v1000 (R v303 (R (R v1 (R (R (R v5 (R v24 (R v0 (R (R (R (R (R v55 (R v8 (R v7 (R (R (R (R v851 (R (R (R v29 (R v987 (R (R v29 v794 58) v1723 46) 48) 46) v47 190) v19 30) 160) v794 58) v260 31) v35 54) 26) 27) 118) v299 90) v93 91) v9 128) v41 64) 62) 42) 32) v38 96) v30 116) 63) v6 104) 112) 92) (R (R v183 (R (R v1001 (R (R v17 (R (R (R v158 (R (R (R (R (R (R (R v8 (R v2 (R v7 (R (R (R (R v324 (R (R (R v67 (R (R v148 v358 48) v697 110) 64) v7376 166) v817 160) 150) v118 18) v229 30) v260 31) 26) 20) 27) v545 34) v61 40) v299 90) v107 84) v93 91) v7393 28) 36) v161 6) v207 24) 22) v442 54) 118) v698 86) 38) v381 128) 126) 92) v6 104) 112) 63) 42) 32) v38 96) v30 116) (R v158 v272 36) 127) v30 116
    have v528:= R v24 (R v16 (R (R (R (R (R v108 (R v17 v161 22) 6) v194 86) (R (R v0 v442 126) v264 62) 54) v61 40) v545 34) 38) 42
    have v1004:= R v29 (R (R v16 v707 102) v35 118) 54
    have v192:= R (R v1014 (R v445 (R (R v1014 (R (R v2 (R (R v445 (R (R (R (R v13 (R (R v17 (R (R (R (R (R (R (R v5 (R v1 (R (R v306 (R (R (R (R v2 (R (R v445 (R (R (R (R (R v17 (R v306 (R (R v1 (R (R v13 (R v5 (R v0 (R (R (R (R v5 (R v1 (R v0 (R (R (R v17 (R (R (R v2 (R (R v445 (R (R (R (R (R v306 (R (R v13 (R (R (R (R (R v24 (R (R v49 (R (R v32 (R (R (R (R v17 (R v0 (R (R (R (R (R v1004 v386 38) v178 104) v444 70) v1006 46) v166 30) 62) 22) v113 86) (R (R (R v976 (R v259 (R (R (R (R (R v8 (R (R v201 (R v443 v10411 55) 31) v305 59) 91) v134 61) v78 27) v127 14) v109 15) 28) 16) v133 191) v47 160) 190) v110 47) 111) (R v5 (R (R v17 (R v0 (R (R (R (R (R (R (R v456 (R (R v1004 (R v386 v149 46) 38) v47 190) 160) v52 16) v178 104) v132 24) v444 70) v1006 46) v166 30) 62) 22) v113 86) 32) 48) 123) v544 58) 42) v352 80) v546 51) v547 50) v123 31) 23) v9 128) 112) v89 87) v132 24) v178 104) v144 60) 36) v30 116) 20) v139 84) v166 30) 22) v113 86) v41 64) 62) 63) 32) (R (R (R (R v8 (R v7 (R v1013 v118 18) 26) 27) v299 90) v93 91) v1012 28) 92) v41 64) v166 30) 62) 32) 23) v18 4) 63) v56 108) 112) 22) v113 86) v89 87) v132 24) v38 96) 36) v30 116) 20) v139 84) (R (R v16 (R v707 (R v343 v8748 110) 118) 102) (R (R (R (R (R (R v5 (R v2 (R (R v24 (R v48 (R (R (R (R (R v2 (R v17 (R v7 (R (R (R v5 (R (R (R v24 (R (R (R v170 (R v8 (R (R v360 v764 74) v7577 12) 91) 10) v1013 27) (R (R (R (R (R v67 (R v100 (R v429 (R (R v5550 v5551 21) v220 6) 19) 16) 31) v873 150) v641 148) v404 160) v453 24) 154) 42) v96 28) v229 30) 32) v38 96) v118 18) 26) 22) 20) (R (R (R (R v87 v549 12) (R v24 (R v553 (R v7 v583 26) 10) 42) 74) v246 78) v358 48) 64) v578 90) v7600 58) (R (R v48 v71 122) v14 108) 106) 122) 42) v18 4) 20) 32) v38 96) v56 108) v9 128) (R (R (R (R v8 (R v7 (R (R (R (R (R (R v429 v118 18) v453 24) (R (R (R v234 (R v324 (R (R (R (R (R (R (R v253 (R v429 v333 148) 151) v95 19) v535 31) v482 4) v202 7) v251 24) (R (R (R v616 (R v405 v178 88) 104) v66 119) v442 118) 55) 54) 16) v255 150) v50 160) 148) v118 18) v229 30) v95 19) 26) 27) v299 90) v93 91) v1012 28) 92) v161 6) 38) 126) v9 128) 112) v123 31) 63) 32) v38 96) v352 80) v178 104) v263 68) v132 24) v444 70) 22) v113 86) 23) v89 87) v18 4) v144 60) 36) v30 116) 20) v139 84) 88) v272 127) 36) 88) v30 116
    have v1017:= R v2 (R v985 v306 36) 84
    have v761:= R v24 (R v0 (R (R v922 v199 58) v923 106) 62) 42
    have v1096:= R (R (R v20 v702 103) v117 39) v66 119
    have v232:= R v1017 (R (R (R v2 (R (R v1 (R (R v5 (R v0 (R (R (R (R v217 (R v1018 (R (R (R v1017 (R (R (R (R v49 (R v48 (R (R v87 (R v1016 (R (R (R (R v989 (R v8 (R (R (R (R v211 v941 28) v374 59) v31 31) v523 155) 27) 160) v446 91) v314 11) v124 16) 75) 12) v761 74) 122) 123) v9 128) v56 108) v12 80) 112) (R v2 v986 84) 60) v649 19) 82) 83) v28 116) v107 92) v41 64) 62) 32) v38 96) 63) v34 68) 84) (R (R v2 (R (R (R (R v1018 (R (R v344 (R v584 v986 60) 90) v698 86) 82) v107 92) v34 68) v28 116) 84) v354 128) 126) v56 108) 112
    have v247:= R (R v483 v656 104) v782 108
    have v842:= R (R (R v24 (R v0 (R (R v1 (R (R (R v218 (R v219 (R v16 (R (R (R v17 (R v1040 (R (R v325 (R v277 (R v326 (R v1039 (R v717 (R v716 (R v604 (R (R v198 (R v171 (R (R v191 v66 119) v35 118) 54) 55) (R (R v24 (R (R (R v559 (R (R (R v608 (R (R (R v9355 v9356 178) v8376 54) v747 58) 50) v448 18) v491 907) 886) v135 53) v252 45) 42) v526 929) 61) 865) 845) 825) 805) 785) 765) 755) v166 30) 734) 22) v478 78) v379 86) 102) 713) 692) v6 104) v41 64) 63) v159 46) 62) 42) v47 190) v129 191
    have v1041:= R (R v24 (R v16 (R (R (R v108 (R v385 (R v496 v233 45) 37) 6) v61 40) v545 34) 38) 42) (R (R v276 v1090 143) v556 7) 15
    have v1034:= R v17 (R v741 (R v353 (R (R v25 v240 93) v1174 78) 70) 85) 86
    have v835:= R v77 (R (R (R (R v24 (R (R (R v23 (R (R v20 (R (R (R v232 (R (R (R (R (R v5 (R (R v8 (R (R v1 (R (R (R (R v130 (R (R v126 (R (R (R (R v32 (R (R (R (R (R (R (R v148 (R (R v54 (R v198 (R v318 (R (R (R (R v142 (R (R (R (R (R (R v68 (R (R v17 (R (R v1034 (R (R (R v819 (R (R v372 (R v898 v899 71) 70) v479 85) 93) v820 95) v163 78) 94) v577 82) 86) v448 22) 18) v558 23) v561 83) v111 84) (R (R v24 (R (R (R (R (R v108 v1041 6) v657 102) v35 54) v90 40) v159 46) 42) v212 166) 118) v314 11) 75) v135 53) v330 29) v82 123) 87) 61) 59) v46 109) 110) v70 79) v50 148) v588 151) v610 57) v129 191) v110 47) 111) v6 104) v279 3) v500 51) 35) v319 164) 160) v22 24) v31 31) v41 64) 63) v78 28) 27) v42 91) 32) v38 96) v247 100) v90 40) v18 4) 20) v192 52) v160 34) 39) v101 103) 107) v64 43) v81 48) 42) v56 108) v9 128) v12 80) 112
    have v950:= R (R (R (R (R (R (R (R (R (R (R (R (R (R v218 v219 692) v720 713) v554 735) v555 756) v499 776) v498 786) v327 806) v328 826) v329 846) v382 866) (R (R (R (R v594 v327 806) v328 826) v595 93) v329 846) 78) v382 866) v383 887) v475 897
    have v580:= R v218 (R v219 (R v398 (R v474 (R v325 (R v277 (R v326 (R (R (R v950 v135 53) v252 45) v330 29) 785) 765) 755) 734) 723) 713) 692
    have v1044:= R v1 (R (R v218 (R v219 (R v398 (R v474 (R v325 (R v277 (R v326 (R v5 (R (R v20 (R v198 (R (R (R v67 (R v1043 (R (R (R v950 v233 45) v407 53) v618 29) 37) 30) v590 167) v129 160) 191) 39) v41 64) 32) 785) 765) 755) 734) 723) 713) 692) v580 61) 63
    have v364:= R v77 (R (R (R (R v24 (R (R (R v23 (R (R v20 (R (R (R v5 (R v1 (R (R v8 (R (R v232 (R (R (R v32 (R (R (R v148 (R (R (R (R (R (R v0 (R (R (R (R v24 (R v77 (R (R (R (R v148 (R v0 (R (R (R v5 (R v1 (R (R (R (R (R v23 (R (R v20 (R (R (R v8 (R (R v232 (R (R v32 (R (R (R (R (R (R (R (R (R v130 (R (R (R (R v126 (R (R (R (R v842 (R v835 (R (R (R v191 (R (R v385 v657 102) v35 54) 118) v567 37) v66 119) 55) 38) v500 51) v279 3) v610 57) 35) v129 191) v212 166) v319 164) 160) v192 52) v22 24) v18 4) v247 100) v160 34) v46 109) v110 47) v70 79) 111) v78 28) 20) v31 31) 27) v42 91) v90 40) 39) v101 103) 107) v64 43) v56 108) v12 80) v41 64) 63) 32) v38 96) v159 46) 62) 110) v81 48) v9 128) v6 104) 112) 42) (R (R (R (R (R (R v5 (R v1 (R v0 (R (R (R (R (R (R (R (R v17 (R (R v67 (R (R (R v126 (R (R (R v842 v500 51) v279 3) v610 57) 35) v129 191) v319 164) 160) v166 30) 22) v379 86) v6 104) v18 4) v78 28) v31 31) v90 40) v41 64) 62) 63) 32) (R (R v1044 (R (R v191 (R (R (R v108 (R (R (R (R (R v292 (R v201 (R v7 (R (R (R v53 v299 92) v82 123) v199 122) 90) 59) 58) v851 26) v321 191) v497 190) v212 160) 166) v657 102) v35 54) 118) v66 119) 55) v580 61) 38) v127 14) v109 15) v202 7) v220 6) 16) v159 46) v41 64) 62) v192 52) v247 100) v214 60) v160 34) v46 109) 110) v110 47) v70 79) 111) v6 104) v78 28) 20) v31 31) 27) v42 91) 63) 32) v38 96) v90 40) 39) v101 103) 107) v64 43) v81 48) 42) v56 108) v9 128) v12 80) 112
    have v718:= R v77 (R v364 (R v183 (R (R (R (R v24 (R (R (R v23 (R (R v20 (R (R (R v5 (R v1 (R (R v8 (R (R v232 (R (R (R v32 (R (R (R v148 (R (R (R v191 (R (R v835 (R (R (R v1044 v127 14) v109 15) v202 7) 16) v66 55) 119) v8700 118) v46 109) 110) v110 47) v70 79) 111) v6 104) v78 28) 20) v31 31) 27) v42 91) 63) 32) v38 96) v90 40) 39) v101 103) 107) v64 43) v81 48) 42) v56 108) v9 128) v12 80) 38) 126) 112
    have v1046:= R (R (R (R v1724 (R v254 v9364 177) 182) v795 50) v448 22) v8731 53
    have v1049:= R v215 (R (R (R (R v183 (R v20 (R (R v5 (R v1 (R (R (R (R (R (R v130 (R (R (R (R (R v126 (R (R (R (R (R v191 (R v102 (R v68 (R (R v188 (R v680 (R (R v198 (R (R (R v697 v1041 6) v1046 54) v274 57) 61) v8736 11) 59) 87) v66 55) 18) 19) 119) v111 84) v500 51) v279 3) (R v528 v705 102) 118) 35) v129 191) v212 166) v319 164) v50 148) 160) v22 24) v6 104) v18 4) v78 28) v31 31) 63) 32) v90 40) 39) 38) v197 46) v181 102) v287 29) 93
    have v1048:= R (R v5 (R (R v528 (R (R v17 (R (R v53 (R v67 (R (R v7 v229 26) v299 90) 30) 92) v212 160) 22) v440 122) 166) v194 86) 32) v38 96
    have v1047:= R v215 (R (R (R (R v632 v7755 125) v557 94) (R (R (R v7 (R (R (R v17 (R v215 (R (R v741 v240 85) v194 118) 93) 86) v229 22) v308 82) 26) v578 90) v557 94) 122) v9 128) 93
    have v1050:= R (R (R (R v382 v383 887) v475 897) v233 45) v407 53
    have v1054:= R (R (R v5 (R v1 (R v8 (R (R (R (R (R (R (R v528 (R (R v17 (R (R (R (R v234 (R v318 (R v841 (R (R (R (R (R v7 (R v399 (R (R (R v48 (R (R v719 v1020 119) v561 83) 116) v34 84) v299 92) 68) 90) v146 23) v542 71) v229 26) v8923 70) 7) 87) 30) v161 6) v677 151) v212 160) 22) v440 122) 166) v194 86) v442 54) v22 24) v18 4) v78 28) v31 31) 27) 63) 32) v38 96) v90 40
    have v1051:= R v608 (R v68 v795 18) 50
    have v1053:= R (R (R (R v17 (R v408 (R v5994 (R (R v7 v654 26) v5993 90) 94) 82) 86) (R v17 v240 86) 85) v161 22) v375 70
    have v721:= R v17 (R v1034 v577 82) 86
    have v769:= R (R v924 (R v322 v471 37) 7) v212 166
    have v772:= R v20 (R v218 (R v219 (R (R (R (R (R v720 (R v554 (R v555 (R v499 (R v498 (R v327 (R v328 (R v329 (R (R v322 (R v1043 v9074 167) 166) v1050 37) 866) 846) 826) 806) 786) 776) 756) 735) v127 14) v109 15) v202 7) v220 6) 713) 692) 39
    have v586:= R v36 (R v756 v9266 108) 100
    have v450:= R (R v69 (R v36 v9372 100) 108) (R (R v77 (R v586 (R v77 (R (R (R (R v5 (R v232 (R (R v1 (R (R v24 (R (R (R (R (R (R (R (R v148 (R v32 (R v23 (R (R (R (R (R (R v8 (R v20 (R (R (R v364 (R v183 (R (R (R v215 (R (R (R (R v77 (R (R (R v24 (R (R v148 (R v364 (R (R (R (R (R v183 (R (R (R v23 (R (R v20 (R (R (R v5 (R v1 (R (R v8 (R (R v232 (R (R v32 (R (R (R (R (R (R (R (R (R v218 (R v219 (R v1049 (R (R (R (R v720 (R v554 (R v555 (R v499 (R v498 (R v327 (R v328 (R v329 (R (R v322 (R (R (R (R (R v232 (R v77 (R (R v24 (R (R (R (R (R v148 (R (R (R v32 (R v1 (R (R (R v23 (R (R (R (R v8 (R v364 (R (R v1049 (R (R (R (R v183 (R v20 (R (R v5 (R (R (R (R (R (R v54 (R v198 (R (R (R (R (R (R v191 (R v188 (R (R v67 (R (R (R (R v68 (R v108 v1046 54) 18) v597 3) v212 166) v50 148) 160) v1047 30) 87) 119) v111 84) v1048 118) v274 57) v82 123) v315 51) 61) 59) v22 24) v18 4) v214 60) v78 28) v31 31) 32) v90 40) 39) 38) v197 46) v181 102) v220 6) 16) v718 62) 126) 27) v42 91) v70 79) v101 103) 107) v64 43) v110 47) 63) 111) v56 108) v12 80) 110) v81 48) v9 128) v6 104) v160 34) 42) v247 100) 112) 20) v192 52) v38 96) (R (R v611 (R (R (R v191 (R v13 (R (R v1048 (R v719 (R (R (R v467 v285 68) v970 92) v271 75) 71) 123) v561 83) 87) 118) v185 84) v117 23) 116) v66 119) 55) v321 191) 166) v1050 37) 866) 846) 826) 806) 786) 776) 756) 735) v127 14) v109 15) v220 6) 16) 713) 692) v192 52) v247 100) v549 12) v214 60) v160 34) v46 109) v110 47) v70 79) 111) v78 28) 20) v31 31) 27) v42 91) 63) 32) v38 96) v90 40) 39) v101 103) 107) v64 43) v12 80) 38) v246 78) v56 108) v197 46) v181 102) 126) 110) v81 48) 42) v9 128) v6 104) 112) v718 62) (R (R v77 (R (R (R (R (R v24 (R (R v32 (R (R v23 (R (R v148 (R v364 (R v215 (R (R (R (R v183 (R (R v20 (R (R (R v5 (R v1 (R (R v8 (R (R v232 (R (R (R (R (R (R (R (R (R (R (R (R (R v77 (R (R (R (R (R v24 (R (R v32 (R (R v23 (R (R v218 (R v219 (R v364 (R (R v1040 (R v325 (R v277 (R v326 (R v1039 (R v717 (R v716 (R v604 (R v148 (R v215 (R (R (R v183 (R (R v20 (R (R (R v5 (R v1 (R (R v8 (R (R v232 (R (R (R (R (R (R (R (R (R (R (R (R v191 (R v188 (R (R v234 (R (R (R v68 (R v126 (R v769 (R (R v17 (R v721 v9004 94) 86) v161 22) 6) 35) 18) v319 164) v50 148) 160) (R v215 (R (R (R v183 (R (R v1 (R (R (R (R (R (R (R v759 (R (R (R (R (R (R (R (R v108 (R v322 (R (R (R (R v126 (R (R v559 (R v1051 v403 148) 886) v491 907) 164) v233 45) v407 53) (R v322 (R (R (R (R (R (R v559 v1051 886) (R v550 v10219 136) 148) v491 907) v233 45) v471 7) v407 53) 37) 35) 37) 54) v18 4) v90 40) (R v706 (R (R (R (R v68 (R v126 (R (R v721 (R (R v448 (R (R v1091 v9358 181) v8970 21) 53) v1052 54) 22) v471 37) 35) 18) v449 3) v527 164) v522 148) 7) 166) v1053 6) v526 929) v274 57) v315 51) 59) v1047 61) v557 94) v22 24) v18 4) v78 28) v31 31) 63) v90 40) 38) v197 46) v181 102) 93) 30) 87) 119) v111 84) v1054 118) v192 52) v22 24) v18 4) v247 100) v214 60) v160 34) v46 109) v110 47) v78 28) 20) v31 31) 27) v42 91) 63) 32) v38 96) v90 40) 39) v101 103) 38) v197 46) v181 102) 93) 110) 865) 845) 825) 805) 785) 765) 755) 734) v246 78) 126) 713) 692) v70 79) 107) v64 43) 111) v81 48) 42) v9 128) v56 108) v6 104) v12 80) 112) v718 62) (R (R v191 (R (R (R (R v188 (R v234 (R v68 (R (R (R v721 (R v108 v1052 54) 22) v1053 6) v557 94) 18) 30) 87) v321 166) v331 148) v129 160) 119) v111 84) 191) v1054 118) v772 16) v192 52) v22 24) v18 4) v214 60) v160 34) v46 109) v110 47) v78 28) 20) v31 31) 27) v42 91) 63) 32) v38 96) v90 40) 39) v101 103) 38) v246 78) v197 46) v181 102) 93) 126) 110) v70 79) 107) v64 43) 111) v81 48) 42) v9 128) v56 108) v6 104) v12 80) 112) (R (R (R (R (R (R (R v191 (R v13 (R (R (R v528 (R v719 (R v17 (R (R (R (R (R (R v68 (R v126 (R v706 (R v448 (R (R (R (R (R v464 (R (R v9353 v9354 173) v9151 41) 45) v127 14) v109 15) v567 37) v745 2) 57) 16) 35) 18) v597 3) v161 6) v542 7) v527 164) v522 148) 22) 71) 166) v194 86) v561 83) 87) 118) v185 84) v117 23) v953 51) v969 53) v9176 61) v66 119) 55) 64) v287 29) 93) v181 102) v197 46) 38) 126) v90 40) v78 28) 39) 27) v70 79) v101 103) v110 47) v46 109) v42 91) 107) 111) 110) v160 34) v64 43) v81 48) v9 128) v56 108) v247 100) v18 4) 42) v192 52) 63) v22 24) 20) 32) v38 96) v12 80) v6 104) 112) 36) 112) v272 127) 36
    have v731:= R v450 v1023 88
    have v1097:= R v731 v1094 36
    have v310:= R v450 (R (R v450 (R (R v13 (R (R v2 (R (R (R (R (R (R (R v5 (R v1 (R (R v731 (R (R (R (R v5 (R v1 (R v0 (R (R v450 (R (R v17 (R (R (R v13 (R (R (R v2 (R (R (R v306 (R (R (R (R v8 (R v558 (R v1093 v78 28) 148) 27) v42 91) v1094 43) v56 108) 112) v18 4) v192 52) 20) v139 84) v123 31) 23) v89 87) v166 30) 22) v113 86) 88) v41 64) 62) 63) 32) v38 96) (R (R v306 (R (R (R v1 (R (R v5 (R (R v731 (R v450 (R (R v2 (R (R (R v306 (R (R (R v13 (R (R (R (R (R (R v8 (R v558 (R (R v984 (R (R v695 v202 16) v50 160) 7) v78 28) 148) 27) v42 91) v1097 43) v132 24) v1096 55) v1095 71) 23) v89 87) v56 108) 112) v178 104) v18 4) 20) v139 84) 88) 36) v192 52) 32) v38 96) 63) (R (R (R v23 (R (R (R v8 (R v20 (R (R v984 v146 7) v78 28) 39) 27) v101 103) v42 91) 107) v1097 43) v358 48) 64) v56 108) 112) v354 128) 126) v18 4) 36) v1096 55) 63) 32) v38 96) v192 52) v352 80) v178 104) v132 24) v1095 71) 20) v139 84) 23) v89 87) 88) (R v1023 v272 36) 127) 88
    have v767:= R (R (R v310 (R v24 (R (R (R (R v158 (R v2 (R (R (R (R (R v10 (R v23 (R v467 (R (R v87 (R (R (R v310 (R (R v2 (R (R (R (R (R (R v24 (R v158 (R (R v10 (R v467 (R (R (R v8 (R v581 (R (R v87 (R (R (R v48 v9 128) v761 122) v466 60) 74) v12 80) 82) 27) v42 91) v64 43) 75) 112) v81 48) 36) 42) v582 12) v76 108) v30 116) v34 68) v107 92) 84) v458 20) 56) (R (R (R v49 (R (R v762 v271 111) (R (R v553 v278 78) v1007 106) 110) 123) v584 90) v763 128) 126) v764 10) 74) v12 80) 75) 107) 112) v107 92) v34 68) v64 43) v81 48) 84) 36) v458 20) v466 60) v30 116) 42) 56) v582 12) v76 108
    exact finish (R (R v4 (R v24 (R (R v45 v549 36) (R (R (R (R v1541 v1542 107) v1553 100) v1549 36) v6557 43) 108) 42) 12) (R (R v5 (R v310 (R (R v77 (R (R v24 (R v586 (R (R (R v23 (R (R (R (R v310 (R (R (R (R v5 (R (R v77 (R v586 (R (R v1 (R (R v0 (R (R v143 (R (R v24 (R (R (R v8 (R (R v23 (R (R (R (R (R v115 (R v765 (R (R (R (R (R (R v20 (R v54 (R v198 (R (R (R (R v0 (R (R (R (R v5 (R v310 (R (R (R v24 (R v29 (R v456 (R (R (R v134 v127 14) v109 15) v747 50) 16) 58) 42) v98 24) v459 64) 56) 32) v38 96) v216 160) v180 190) 62) (R v142 (R (R (R v580 (R (R (R v276 v9352 143) v593 7) v109 16) 15) v314 11) v585 14) 75) 30) v374 123) v315 51) 61) 59) 39) v70 79) v110 47) v46 109) v159 46) v101 103) 111) 110) v9 128) v6 104) v12 80) v81 48) 107) v31 31) 27) v42 91) v64 43) 42) v468 191) 184) v766 54) 62) v469 55) 63) v272 127) 36) 112) v98 24) 32) v38 96) v470 40) v76 108) 56) v767 52) (R (R (R v20 (R (R (R v5 (R (R v1 (R (R v8 (R (R v310 (R (R (R (R (R (R (R (R (R (R v115 (R (R v183 (R v765 (R (R (R (R (R (R v215 (R (R v2 (R (R (R (R (R v130 v31 31) v459 64) (R (R (R (R (R v770 (R v318 (R v126 (R v143 (R (R v769 (R (R (R (R v17 (R v372 v577 82) 86) v754 22) v1354 118) v375 70) 6) v89 88) 54) 35) 87) 18) v216 184) v319 164) v588 151) v50 148) 160) v78 28) v18 4) 20) (R (R (R (R v467 (R v49 v271 123) 75) v28 116) v107 92) v34 68) 84) 93) v772 16) v70 79) v110 47) v197 46) v181 102) 111) 38) v246 78) 110) v247 100) v6 104) v98 24) v582 12) v470 40) v767 52) v214 60) v160 34) v469 55) 56) v31 31) 27) v42 91) 63) v272 127) 32) v38 96) v775 109) 39) v101 103) v763 128) 126) v76 108) 107) v64 43) v81 48) 36) 42) v12 80) 112) (R (R (R v10 (R v1 (R (R v40 v1092 36) v56 108) 127) 112) v459 63) v781 48) 64) 56) 32) v38 96) 76)
  dsimp only
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact p571774
