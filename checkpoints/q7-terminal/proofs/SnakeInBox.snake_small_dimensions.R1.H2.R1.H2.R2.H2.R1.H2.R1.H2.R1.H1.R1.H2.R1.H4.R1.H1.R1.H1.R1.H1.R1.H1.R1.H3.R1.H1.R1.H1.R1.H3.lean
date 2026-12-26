import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3:= by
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
  have p75 : (f 2 → f 4 → f 34 → False):= fun t2 t4 t34 => upper 2 1 4 34 (by decide) t2 (basePin 0 (by simp) (by decide)) t4 t34
  have p194 : (f 3 → f 4 → f 36 → False):= fun t3 t4 t36 => upper 4 3 8 36 (by decide) t4 t3 (basePin 7 (by simp) (by decide)) t36
  have p204 : (f 2 → f 4 → f 36 → False):= fun t2 t4 t36 => upper 4 2 8 36 (by decide) t4 t2 (basePin 7 (by simp) (by decide)) t36
  have p212 : (f 4 → f 12 → f 20 → False):= fun t4 t12 t20 => upper 4 8 12 20 (by decide) t4 (basePin 7 (by simp) (by decide)) t12 t20
  have p213 : (f 4 → f 12 → f 36 → False):= fun t4 t12 t36 => upper 4 8 12 36 (by decide) t4 (basePin 7 (by simp) (by decide)) t12 t36
  have p215 : (f 4 → f 20 → f 36 → False):= fun t4 t20 t36 => upper 4 8 20 36 (by decide) t4 (basePin 7 (by simp) (by decide)) t20 t36
  have p232 : (f 4 → f 68 → False):= fun n4 n68 => square 4 8 68 72 (by unfold near; decide) n4 (basePin 7 (by simp) (by decide)) n68 (alt 7 (by simp) (by decide))
  have p416 : (f 4 → f 7 → False):= fun t4 t7 => upper 8 4 7 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t7 (alt 7 (by simp) (by decide))
  have p426 : (f 4 → f 6 → False):= fun t4 t6 => upper 8 4 6 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t6 (alt 7 (by simp) (by decide))
  have p435 : (f 4 → f 16 → False):= fun t4 t16 => upper 8 4 16 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t16 (alt 7 (by simp) (by decide))
  have p437 : (f 4 → f 24 → False):= fun t4 t24 => upper 8 4 24 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t24 (alt 7 (by simp) (by decide))
  have p438 : (f 4 → f 40 → False):= fun t4 t40 => upper 8 4 40 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t40 (alt 7 (by simp) (by decide))
  have p536 : (f 10 → f 12 → f 14 → f 26 → False):= fun t10 t12 t14 t26 => upper 10 12 14 26 (by decide) t10 t12 t14 t26
  have p543 : (f 10 → f 12 → f 26 → f 74 → False):= fun t10 t12 t26 t74 => upper 10 12 26 74 (by decide) t10 t12 t26 t74
  have p550 : (f 10 → f 14 → f 42 → f 74 → False):= fun t10 t14 t42 t74 => upper 10 14 42 74 (by decide) t10 t14 t42 t74
  have p554 : (f 10 → f 26 → f 42 → f 74 → False):= fun t10 t26 t42 t74 => upper 10 26 42 74 (by decide) t10 t26 t42 t74
  have p565 : (f 10 → f 12 → f 74 → f 76 → False):= square 10 12 74 76 (by unfold near; decide)
  have p588 : (f 11 → f 12 → f 27 → f 43 → False):= fun t11 t12 t27 t43 => upper 11 12 27 43 (by decide) t11 t12 t27 t43
  have p610 : (f 11 → f 27 → f 43 → f 75 → False):= fun t11 t27 t43 t75 => upper 11 27 43 75 (by decide) t11 t27 t43 t75
  have p616 : (¬f 3 → ¬f 9 → f 11 → ¬f 12 → ¬f 15 → ¬f 27 → ¬f 75 → ¬f 139 → False):= fun n3 n9 n11 n12 n15 n27 n75 n139 => lowFive 10 2 8 11 14 26 42 (by decide +kernel) n11 n75 n139 n3 n9 n12 n15 n27
  have p621 : (f 11 → f 12 → f 75 → f 76 → False):= square 11 12 75 76 (by unfold near; decide)
  have p628 : (f 129 → f 139 → False):= exclude 0 10 (by decide +kernel)
  have p667 : (f 12 → f 28 → f 44 → f 76 → False):= fun t12 t28 t44 t76 => upper 12 28 44 76 (by decide) t12 t28 t44 t76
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
  have p750 : (f 10 → f 14 → f 30 → False):= fun t10 t14 t30 => upper 14 10 13 30 (by decide) t14 t10 (basePin 12 (by simp) (by decide)) t30
  have p779 : (¬f 6 → ¬f 10 → f 14 → ¬f 16 → ¬f 30 → ¬f 46 → ¬f 78 → ¬f 142 → False):= fun n6 n10 n14 n16 n30 n46 n78 n142 => lowFive 13 5 9 15 29 45 12 (by decide +kernel) n14 n78 n142 n6 n10 n16 n30 n46
  have p834 : (¬f 7 → ¬f 11 → f 15 → ¬f 16 → ¬f 31 → ¬f 47 → ¬f 79 → ¬f 143 → False):= fun n7 n11 n15 n16 n31 n47 n79 n143 => lowFive 14 6 10 15 30 46 12 (by decide +kernel) n15 n79 n143 n7 n11 n16 n31 n47
  have p985 : (f 18 → f 20 → f 22 → f 26 → False):= fun t18 t20 t22 t26 => upper 18 20 22 26 (by decide) t18 t20 t22 t26
  have p991 : (f 18 → f 20 → f 26 → f 82 → False):= fun t18 t20 t26 t82 => upper 18 20 26 82 (by decide) t18 t20 t26 t82
  have p997 : (f 18 → f 22 → f 26 → f 82 → False):= fun t18 t22 t26 t82 => upper 18 22 26 82 (by decide) t18 t22 t26 t82
  have p1007 : (¬f 2 → ¬f 17 → f 18 → ¬f 20 → ¬f 26 → ¬f 50 → ¬f 82 → ¬f 146 → False):= fun n2 n17 n18 n20 n26 n50 n82 n146 => lowFive 17 1 16 19 25 49 21 (by decide +kernel) n18 n82 n146 n2 n17 n20 n26 n50
  have p1022 : (f 129 → f 146 → False):= exclude 0 17 (by decide +kernel)
  have p1035 : (f 19 → f 20 → f 23 → f 27 → False):= fun t19 t20 t23 t27 => upper 19 20 23 27 (by decide) t19 t20 t23 t27
  have p1041 : (f 19 → f 20 → f 27 → f 83 → False):= fun t19 t20 t27 t83 => upper 19 20 27 83 (by decide) t19 t20 t27 t83
  have p1057 : (f 19 → f 23 → f 27 → f 83 → False):= fun t19 t23 t27 t83 => upper 19 23 27 83 (by decide) t19 t23 t27 t83
  have p1245 : (¬f 6 → ¬f 18 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False):= fun n6 n18 n22 n24 n30 n54 n86 n150 => lowFive 21 5 17 23 29 53 20 (by decide +kernel) n22 n86 n150 n6 n18 n24 n30 n54
  have p1304 : (¬f 7 → ¬f 19 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → ¬f 151 → False):= fun n7 n19 n23 n24 n31 n55 n87 n151 => lowFive 22 6 18 23 30 54 20 (by decide +kernel) n23 n87 n151 n7 n19 n24 n31 n55
  have p1425 : (f 25 → f 26 → f 27 → f 28 → False):= square 25 26 27 28 (by unfold near; decide)
  have p1482 : (¬f 10 → ¬f 18 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False):= fun n10 n18 n26 n28 n30 n58 n90 n154 => lowFive 25 9 17 27 29 57 24 (by decide +kernel) n26 n90 n154 n10 n18 n28 n30 n58
  have p1483 : (¬f 10 → ¬f 18 → ¬f 25 → f 26 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False):= fun n10 n18 n25 n26 n30 n58 n90 n154 => lowFive 25 9 17 24 29 57 27 (by decide +kernel) n26 n90 n154 n10 n18 n25 n30 n58
  have p1485 : (¬f 10 → ¬f 25 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False):= fun n10 n25 n26 n28 n30 n58 n90 n154 => lowFive 25 9 24 27 29 57 17 (by decide +kernel) n26 n90 n154 n10 n25 n28 n30 n58
  have p1523 : (f 11 → f 25 → f 27 → f 31 → False):= fun t11 t25 t27 t31 => upper 27 11 25 31 (by decide) t27 t11 t25 t31
  have p1524 : (f 25 → f 27 → f 31 → f 59 → False):= fun t25 t27 t31 t59 => upper 27 25 31 59 (by decide) t27 t25 t31 t59
  have p1525 : (f 25 → f 27 → f 31 → f 91 → False):= fun t25 t27 t31 t91 => upper 27 25 31 91 (by decide) t27 t25 t31 t91
  have p1543 : (¬f 11 → ¬f 19 → f 27 → ¬f 28 → ¬f 31 → ¬f 59 → ¬f 91 → ¬f 155 → False):= fun n11 n19 n27 n28 n31 n59 n91 n155 => lowFive 26 10 18 27 30 58 24 (by decide +kernel) n27 n91 n155 n11 n19 n28 n31 n59
  have p1549 : (f 27 → f 28 → f 31 → f 32 → False):= square 27 28 31 32 (by unfold near; decide)
  have p1568 : (f 26 → f 27 → f 28 → f 32 → False):= fun t26 t27 t28 t32 => upper 28 26 27 32 (by decide) t28 t26 t27 t32
  have p1569 : (f 20 → f 26 → f 27 → f 28 → False):= fun t20 t26 t27 t28 => upper 28 20 26 27 (by decide) t28 t20 t26 t27
  have p1572 : (f 26 → f 27 → f 28 → f 92 → False):= fun t26 t27 t28 t92 => upper 28 26 27 92 (by decide) t28 t26 t27 t92
  have p1573 : (f 20 → f 27 → f 28 → f 32 → False):= fun t20 t27 t28 t32 => upper 28 20 27 32 (by decide) t28 t20 t27 t32
  have p1574 : (f 12 → f 27 → f 28 → f 32 → False):= fun t12 t27 t28 t32 => upper 28 12 27 32 (by decide) t28 t12 t27 t32
  have p1575 : (f 27 → f 28 → f 32 → f 60 → False):= fun t27 t28 t32 t60 => upper 28 27 32 60 (by decide) t28 t27 t32 t60
  have p1578 : (f 20 → f 27 → f 28 → f 60 → False):= fun t20 t27 t28 t60 => upper 28 20 27 60 (by decide) t28 t20 t27 t60
  have p1583 : (f 20 → f 26 → f 28 → f 32 → False):= fun t20 t26 t28 t32 => upper 28 20 26 32 (by decide) t28 t20 t26 t32
  have p1584 : (f 12 → f 26 → f 28 → f 32 → False):= fun t12 t26 t28 t32 => upper 28 12 26 32 (by decide) t28 t12 t26 t32
  have p1585 : (f 26 → f 28 → f 32 → f 60 → False):= fun t26 t28 t32 t60 => upper 28 26 32 60 (by decide) t28 t26 t32 t60
  have p1588 : (f 20 → f 26 → f 28 → f 60 → False):= fun t20 t26 t28 t60 => upper 28 20 26 60 (by decide) t28 t20 t26 t60
  have p1594 : (f 20 → f 28 → f 32 → f 60 → False):= fun t20 t28 t32 t60 => upper 28 20 32 60 (by decide) t28 t20 t32 t60
  have p1605 : (¬f 12 → ¬f 20 → ¬f 26 → ¬f 27 → f 28 → ¬f 60 → ¬f 92 → ¬f 156 → False):= fun n12 n20 n26 n27 n28 n60 n92 n156 => lowFive 27 11 19 25 26 59 31 (by decide +kernel) n28 n92 n156 n12 n20 n26 n27 n60
  have p1613 : (f 129 → f 156 → False):= exclude 0 27 (by decide +kernel)
  have p1628 : (f 29 → f 30 → f 31 → False):= fun t29 t30 t31 => upper 29 13 30 31 (by decide) t29 (basePin 12 (by simp) (by decide)) t30 t31
  have p1689 : (f 22 → f 29 → f 30 → f 32 → False):= fun t22 t29 t30 t32 => upper 30 22 29 32 (by decide) t30 t22 t29 t32
  have p1703 : (f 22 → f 26 → f 30 → f 32 → False):= fun t22 t26 t30 t32 => upper 30 22 26 32 (by decide) t30 t22 t26 t32
  have p1705 : (f 26 → f 30 → f 32 → f 62 → False):= fun t26 t30 t32 t62 => upper 30 26 32 62 (by decide) t30 t26 t32 t62
  have p1706 : (f 26 → f 30 → f 32 → f 94 → False):= fun t26 t30 t32 t94 => upper 30 26 32 94 (by decide) t30 t26 t32 t94
  have p1707 : (f 14 → f 22 → f 30 → f 32 → False):= fun t14 t22 t30 t32 => upper 30 14 22 32 (by decide) t30 t14 t22 t32
  have p1708 : (f 22 → f 30 → f 32 → f 62 → False):= fun t22 t30 t32 t62 => upper 30 22 32 62 (by decide) t30 t22 t32 t62
  have p1710 : (f 14 → f 30 → f 32 → f 62 → False):= fun t14 t30 t32 t62 => upper 30 14 32 62 (by decide) t30 t14 t32 t62
  have p1714 : (f 22 → f 26 → f 30 → f 62 → False):= fun t22 t26 t30 t62 => upper 30 22 26 62 (by decide) t30 t22 t26 t62
  have p1718 : (f 26 → f 30 → f 62 → f 94 → False):= fun t26 t30 t62 t94 => upper 30 26 62 94 (by decide) t30 t26 t62 t94
  have p1721 : (f 22 → f 30 → f 62 → f 94 → False):= fun t22 t30 t62 t94 => upper 30 22 62 94 (by decide) t30 t22 t62 t94
  have p1724 : (¬f 14 → ¬f 22 → ¬f 26 → ¬f 29 → f 30 → ¬f 62 → ¬f 94 → ¬f 158 → False):= fun n14 n22 n26 n29 n30 n62 n94 n158 => lowFive 29 13 21 25 28 61 31 (by decide +kernel) n30 n94 n158 n14 n22 n26 n29 n62
  have p1730 : (f 30 → f 32 → f 62 → f 64 → False):= square 30 32 62 64 (by unfold near; decide)
  have p1731 : (f 30 → f 32 → f 94 → f 96 → False):= square 30 32 94 96 (by unfold near; decide)
  have p1733 : (f 129 → f 158 → False):= exclude 0 29 (by decide +kernel)
  have p1747 : (f 27 → f 29 → f 31 → f 32 → False):= fun t27 t29 t31 t32 => upper 31 27 29 32 (by decide) t31 t27 t29 t32
  have p1748 : (f 23 → f 29 → f 31 → f 32 → False):= fun t23 t29 t31 t32 => upper 31 23 29 32 (by decide) t31 t23 t29 t32
  have p1750 : (f 29 → f 31 → f 32 → f 63 → False):= fun t29 t31 t32 t63 => upper 31 29 32 63 (by decide) t31 t29 t32 t63
  have p1752 : (f 23 → f 27 → f 31 → f 32 → False):= fun t23 t27 t31 t32 => upper 31 23 27 32 (by decide) t31 t23 t27 t32
  have p1753 : (f 15 → f 27 → f 31 → f 32 → False):= fun t15 t27 t31 t32 => upper 31 15 27 32 (by decide) t31 t15 t27 t32
  have p1754 : (f 27 → f 31 → f 32 → f 63 → False):= fun t27 t31 t32 t63 => upper 31 27 32 63 (by decide) t31 t27 t32 t63
  have p1756 : (f 15 → f 23 → f 31 → f 32 → False):= fun t15 t23 t31 t32 => upper 31 15 23 32 (by decide) t31 t15 t23 t32
  have p1757 : (f 23 → f 31 → f 32 → f 63 → False):= fun t23 t31 t32 t63 => upper 31 23 32 63 (by decide) t31 t23 t32 t63
  have p1759 : (f 15 → f 31 → f 32 → f 63 → False):= fun t15 t31 t32 t63 => upper 31 15 32 63 (by decide) t31 t15 t32 t63
  have p1773 : (f 23 → f 27 → f 31 → f 63 → False):= fun t23 t27 t31 t63 => upper 31 23 27 63 (by decide) t31 t23 t27 t63
  have p1777 : (f 27 → f 31 → f 63 → f 95 → False):= fun t27 t31 t63 t95 => upper 31 27 63 95 (by decide) t31 t27 t63 t95
  have p1780 : (f 23 → f 31 → f 63 → f 95 → False):= fun t23 t31 t63 t95 => upper 31 23 63 95 (by decide) t31 t23 t63 t95
  have p1842 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n28 n30 n32 n64 n96 n160 => lowFive 31 15 23 27 29 63 30 (by decide +kernel) n32 n96 n160 n16 n24 n28 n30 n64
  have p1843 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n28 n31 n32 n64 n96 n160 => lowFive 31 15 23 27 30 63 29 (by decide +kernel) n32 n96 n160 n16 n24 n28 n31 n64
  have p1844 : (¬f 16 → ¬f 24 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n30 n31 n32 n64 n96 n160 => lowFive 31 15 23 29 30 63 27 (by decide +kernel) n32 n96 n160 n16 n24 n30 n31 n64
  have p1845 : (¬f 16 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n16 n28 n30 n31 n32 n64 n96 n160 => lowFive 31 15 27 29 30 63 23 (by decide +kernel) n32 n96 n160 n16 n28 n30 n31 n64
  have p1846 : (¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n24 n28 n30 n31 n32 n64 n96 n160 => lowFive 31 23 27 29 30 63 15 (by decide +kernel) n32 n96 n160 n24 n28 n30 n31 n64
  have p1847 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n28 n30 n31 n32 n96 n160 => lowFive 31 15 23 27 29 30 63 (by decide +kernel) n32 n96 n160 n16 n24 n28 n30 n31
  have p1848 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 160 → False):= fun n16 n24 n28 n30 n31 n32 n64 n160 => lowSix 31 15 23 27 29 30 63 (by decide +kernel) n32 n160 n16 n24 n28 n30 n31 n64
  have p1860 : (f 150 → f 160 → False):= exclude 21 31 (by decide +kernel)
  have p1862 : (f 154 → f 160 → False):= exclude 25 31 (by decide +kernel)
  have p1863 : (f 155 → f 160 → False):= exclude 26 31 (by decide +kernel)
  have p1953 : (f 34 → f 36 → f 38 → f 42 → False):= fun t34 t36 t38 t42 => upper 34 36 38 42 (by decide) t34 t36 t38 t42
  have p1957 : (f 34 → f 36 → f 42 → f 50 → False):= fun t34 t36 t42 t50 => upper 34 36 42 50 (by decide) t34 t36 t42 t50
  have p1975 : (¬f 2 → ¬f 33 → f 34 → ¬f 36 → ¬f 42 → ¬f 50 → ¬f 98 → ¬f 162 → False):= fun n2 n33 n34 n36 n42 n50 n98 n162 => lowFive 33 1 32 35 41 49 37 (by decide +kernel) n34 n98 n162 n2 n33 n36 n42 n50
  have p1981 : (f 34 → f 36 → f 42 → f 44 → False):= square 34 36 42 44 (by unfold near; decide)
  have p1996 : (f 141 → f 162 → False):= exclude 12 33 (by decide +kernel)
  have p2011 : (f 35 → f 36 → f 39 → f 43 → False):= fun t35 t36 t39 t43 => upper 35 36 39 43 (by decide) t35 t36 t39 t43
  have p2015 : (f 35 → f 36 → f 43 → f 51 → False):= fun t35 t36 t43 t51 => upper 35 36 43 51 (by decide) t35 t36 t43 t51
  have p2049 : (f 35 → f 36 → f 43 → f 44 → False):= square 35 36 43 44 (by unfold near; decide)
  have p2085 : (f 4 → f 35 → f 36 → f 44 → False):= fun t4 t35 t36 t44 => upper 36 4 35 44 (by decide) t36 t4 t35 t44
  have p2115 : (¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False):= fun n34 n35 n36 n40 n44 n52 n100 n164 => lowFive 35 33 34 39 43 51 3 (by decide +kernel) n36 n100 n164 n34 n35 n40 n44 n52
  have p2138 : (f 160 → f 164 → False):= exclude 31 35 (by decide +kernel)
  have p2175 : (¬f 5 → ¬f 33 → f 37 → ¬f 39 → ¬f 45 → ¬f 53 → ¬f 101 → ¬f 165 → False):= fun n5 n33 n37 n39 n45 n53 n101 n165 => lowFive 36 4 32 38 44 52 37 (by decide +kernel) n37 n101 n165 n5 n33 n39 n45 n53
  have p2192 : (f 129 → f 165 → False):= exclude 0 36 (by decide +kernel)
  have p2219 : (f 37 → f 38 → f 46 → f 54 → False):= fun t37 t38 t46 t54 => upper 38 37 46 54 (by decide) t38 t37 t46 t54
  have p2245 : (¬f 6 → ¬f 34 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n6 n34 n38 n40 n46 n54 n102 n166 => lowFive 37 5 33 39 45 53 36 (by decide +kernel) n38 n102 n166 n6 n34 n40 n46 n54
  have p2247 : (¬f 6 → ¬f 37 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n6 n37 n38 n40 n46 n54 n102 n166 => lowFive 37 5 36 39 45 53 33 (by decide +kernel) n38 n102 n166 n6 n37 n40 n46 n54
  have p2248 : (¬f 6 → ¬f 34 → ¬f 37 → f 38 → ¬f 40 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n6 n34 n37 n38 n40 n54 n102 n166 => lowFive 37 5 33 36 39 53 45 (by decide +kernel) n38 n102 n166 n6 n34 n37 n40 n54
  have p2249 : (¬f 6 → ¬f 34 → ¬f 37 → f 38 → ¬f 40 → ¬f 46 → ¬f 102 → ¬f 166 → False):= fun n6 n34 n37 n38 n40 n46 n102 n166 => lowFive 37 5 33 36 39 45 53 (by decide +kernel) n38 n102 n166 n6 n34 n37 n40 n46
  have p2268 : (f 150 → f 166 → False):= exclude 21 37 (by decide +kernel)
  have p2269 : (f 151 → f 166 → False):= exclude 22 37 (by decide +kernel)
  have p2273 : (f 160 → f 166 → False):= exclude 31 37 (by decide +kernel)
  have p2275 : (f 164 → f 166 → False):= exclude 35 37 (by decide +kernel)
  have p2295 : (f 37 → f 39 → f 47 → f 55 → False):= fun t37 t39 t47 t55 => upper 39 37 47 55 (by decide) t39 t37 t47 t55
  have p2312 : (¬f 7 → ¬f 35 → f 39 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 103 → ¬f 167 → False):= fun n7 n35 n39 n40 n47 n55 n103 n167 => lowFive 38 6 34 39 46 54 36 (by decide +kernel) n39 n103 n167 n7 n35 n40 n47 n55
  have p2314 : (¬f 7 → ¬f 35 → ¬f 37 → f 39 → ¬f 40 → ¬f 55 → ¬f 103 → ¬f 167 → False):= fun n7 n35 n37 n39 n40 n55 n103 n167 => lowFive 38 6 34 36 39 54 46 (by decide +kernel) n39 n103 n167 n7 n35 n37 n40 n55
  have p2315 : (¬f 7 → ¬f 35 → ¬f 37 → f 39 → ¬f 40 → ¬f 47 → ¬f 103 → ¬f 167 → False):= fun n7 n35 n37 n39 n40 n47 n103 n167 => lowFive 38 6 34 36 39 46 54 (by decide +kernel) n39 n103 n167 n7 n35 n37 n40 n47
  have p2335 : (f 151 → f 167 → False):= exclude 22 38 (by decide +kernel)
  have p2339 : (f 160 → f 167 → False):= exclude 31 38 (by decide +kernel)
  have p2341 : (f 164 → f 167 → False):= exclude 35 38 (by decide +kernel)
  have p2342 : (f 166 → f 167 → False):= exclude 37 38 (by decide +kernel)
  have p2409 : (f 41 → f 42 → f 43 → f 57 → False):= fun t41 t42 t43 t57 => upper 41 42 43 57 (by decide) t41 t42 t43 t57
  have p2442 : (¬f 9 → ¬f 33 → f 41 → ¬f 43 → ¬f 45 → ¬f 57 → ¬f 105 → ¬f 169 → False):= fun n9 n33 n41 n43 n45 n57 n105 n169 => lowFive 40 8 32 42 44 56 41 (by decide +kernel) n41 n105 n169 n9 n33 n43 n45 n57
  have p2443 : (¬f 9 → ¬f 33 → f 41 → ¬f 42 → ¬f 45 → ¬f 57 → ¬f 105 → ¬f 169 → False):= fun n9 n33 n41 n42 n45 n57 n105 n169 => lowFive 40 8 32 41 44 56 42 (by decide +kernel) n41 n105 n169 n9 n33 n42 n45 n57
  have p2459 : (f 129 → f 169 → False):= exclude 0 40 (by decide +kernel)
  have p2465 : (f 141 → f 169 → False):= exclude 12 40 (by decide +kernel)
  have p2502 : (f 42 → f 44 → f 58 → f 106 → False):= fun t42 t44 t58 t106 => upper 42 44 58 106 (by decide) t42 t44 t58 t106
  have p2514 : (¬f 10 → ¬f 34 → f 42 → ¬f 44 → ¬f 46 → ¬f 58 → ¬f 106 → ¬f 170 → False):= fun n10 n34 n42 n44 n46 n58 n106 n170 => lowFive 41 9 33 43 45 57 40 (by decide +kernel) n42 n106 n170 n10 n34 n44 n46 n58
  have p2516 : (¬f 10 → ¬f 34 → ¬f 41 → f 42 → ¬f 44 → ¬f 58 → ¬f 106 → ¬f 170 → False):= fun n10 n34 n41 n42 n44 n58 n106 n170 => lowFive 41 9 33 40 43 57 45 (by decide +kernel) n42 n106 n170 n10 n34 n41 n44 n58
  have p2518 : (¬f 10 → ¬f 34 → ¬f 41 → f 42 → ¬f 44 → ¬f 46 → ¬f 106 → ¬f 170 → False):= fun n10 n34 n41 n42 n44 n46 n106 n170 => lowFive 41 9 33 40 43 45 57 (by decide +kernel) n42 n106 n170 n10 n34 n41 n44 n46
  have p2544 : (f 164 → f 170 → False):= exclude 35 41 (by decide +kernel)
  have p2562 : (f 35 → f 41 → f 43 → f 47 → False):= fun t35 t41 t43 t47 => upper 43 35 41 47 (by decide) t43 t35 t41 t47
  have p2566 : (f 35 → f 41 → f 43 → f 59 → False):= fun t35 t41 t43 t59 => upper 43 35 41 59 (by decide) t43 t35 t41 t59
  have p2582 : (¬f 11 → ¬f 35 → ¬f 41 → f 43 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False):= fun n11 n35 n41 n43 n47 n59 n107 n171 => lowFive 42 10 34 40 46 58 43 (by decide +kernel) n43 n107 n171 n11 n35 n41 n47 n59
  have p2583 : (¬f 11 → ¬f 35 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False):= fun n11 n35 n43 n44 n47 n59 n107 n171 => lowFive 42 10 34 43 46 58 40 (by decide +kernel) n43 n107 n171 n11 n35 n44 n47 n59
  have p2585 : (¬f 11 → ¬f 41 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False):= fun n11 n41 n43 n44 n47 n59 n107 n171 => lowFive 42 10 40 43 46 58 34 (by decide +kernel) n43 n107 n171 n11 n41 n44 n47 n59
  have p2586 : (¬f 11 → ¬f 35 → ¬f 41 → f 43 → ¬f 44 → ¬f 47 → ¬f 107 → ¬f 171 → False):= fun n11 n35 n41 n43 n44 n47 n107 n171 => lowFive 42 10 34 40 43 46 58 (by decide +kernel) n43 n107 n171 n11 n35 n41 n44 n47
  have p2587 : (¬f 35 → ¬f 41 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False):= fun n35 n41 n43 n44 n47 n59 n107 n171 => lowFive 42 34 40 43 46 58 10 (by decide +kernel) n43 n107 n171 n35 n41 n44 n47 n59
  have p2592 : (f 43 → f 47 → f 59 → f 63 → False):= square 43 47 59 63 (by unfold near; decide)
  have p2612 : (f 164 → f 171 → False):= exclude 35 42 (by decide +kernel)
  have p2616 : (f 42 → f 43 → f 44 → f 48 → False):= fun t42 t43 t44 t48 => upper 44 42 43 48 (by decide) t44 t42 t43 t48
  have p2617 : (f 36 → f 42 → f 43 → f 44 → False):= fun t36 t42 t43 t44 => upper 44 36 42 43 (by decide) t44 t36 t42 t43
  have p2618 : (f 42 → f 43 → f 44 → f 60 → False):= fun t42 t43 t44 t60 => upper 44 42 43 60 (by decide) t44 t42 t43 t60
  have p2621 : (f 36 → f 43 → f 44 → f 48 → False):= fun t36 t43 t44 t48 => upper 44 36 43 48 (by decide) t44 t36 t43 t48
  have p2625 : (f 36 → f 43 → f 44 → f 60 → False):= fun t36 t43 t44 t60 => upper 44 36 43 60 (by decide) t44 t36 t43 t60
  have p2629 : (f 43 → f 44 → f 60 → f 108 → False):= fun t43 t44 t60 t108 => upper 44 43 60 108 (by decide) t44 t43 t60 t108
  have p2631 : (f 36 → f 42 → f 44 → f 48 → False):= fun t36 t42 t44 t48 => upper 44 36 42 48 (by decide) t44 t36 t42 t48
  have p2635 : (f 36 → f 42 → f 44 → f 60 → False):= fun t36 t42 t44 t60 => upper 44 36 42 60 (by decide) t44 t36 t42 t60
  have p2636 : (f 12 → f 36 → f 42 → f 44 → False):= fun t12 t36 t42 t44 => upper 44 12 36 42 (by decide) t44 t12 t36 t42
  have p2641 : (f 36 → f 44 → f 48 → f 60 → False):= fun t36 t44 t48 t60 => upper 44 36 48 60 (by decide) t44 t36 t48 t60
  have p2694 : (f 45 → f 46 → f 61 → False):= fun t45 t46 t61 => upper 45 13 46 61 (by decide) t45 (basePin 12 (by simp) (by decide)) t46 t61
  have p2713 : (f 37 → f 45 → f 61 → False):= fun t37 t45 t61 => upper 45 13 37 61 (by decide) t45 (basePin 12 (by simp) (by decide)) t37 t61
  have p2757 : (f 38 → f 42 → f 45 → f 46 → False):= fun t38 t42 t45 t46 => upper 46 38 42 45 (by decide) t46 t38 t42 t45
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
  have p2784 : (f 38 → f 46 → f 62 → f 110 → False):= fun t38 t46 t62 t110 => upper 46 38 62 110 (by decide) t46 t38 t62 t110
  have p2819 : (f 43 → f 45 → f 47 → f 48 → False):= fun t43 t45 t47 t48 => upper 47 43 45 48 (by decide) t47 t43 t45 t48
  have p2824 : (f 39 → f 43 → f 47 → f 48 → False):= fun t39 t43 t47 t48 => upper 47 39 43 48 (by decide) t47 t39 t43 t48
  have p2825 : (f 43 → f 47 → f 48 → f 63 → False):= fun t43 t47 t48 t63 => upper 47 43 48 63 (by decide) t47 t43 t48 t63
  have p2826 : (f 15 → f 43 → f 47 → f 48 → False):= fun t15 t43 t47 t48 => upper 47 15 43 48 (by decide) t47 t15 t43 t48
  have p2827 : (f 43 → f 47 → f 48 → f 111 → False):= fun t43 t47 t48 t111 => upper 47 43 48 111 (by decide) t47 t43 t48 t111
  have p2828 : (f 39 → f 47 → f 48 → f 63 → False):= fun t39 t47 t48 t63 => upper 47 39 48 63 (by decide) t47 t39 t48 t63
  have p2832 : (f 47 → f 48 → f 63 → f 111 → False):= fun t47 t48 t63 t111 => upper 47 48 63 111 (by decide) t47 t48 t63 t111
  have p2834 : (f 39 → f 43 → f 45 → f 47 → False):= fun t39 t43 t45 t47 => upper 47 39 43 45 (by decide) t47 t39 t43 t45
  have p2844 : (f 39 → f 43 → f 47 → f 63 → False):= fun t39 t43 t47 t63 => upper 47 39 43 63 (by decide) t47 t39 t43 t63
  have p2848 : (f 43 → f 47 → f 63 → f 111 → False):= fun t43 t47 t63 t111 => upper 47 43 63 111 (by decide) t47 t43 t63 t111
  have p2851 : (f 39 → f 47 → f 63 → f 111 → False):= fun t39 t47 t63 t111 => upper 47 39 63 111 (by decide) t47 t39 t63 t111
  have p2862 : (f 47 → f 48 → f 111 → f 112 → False):= square 47 48 111 112 (by unfold near; decide)
  have p2891 : (f 46 → f 47 → f 48 → f 112 → False):= fun t46 t47 t48 t112 => upper 48 46 47 112 (by decide) t48 t46 t47 t112
  have p2895 : (f 44 → f 47 → f 48 → f 112 → False):= fun t44 t47 t48 t112 => upper 48 44 47 112 (by decide) t48 t44 t47 t112
  have p2905 : (f 44 → f 46 → f 48 → f 112 → False):= fun t44 t46 t48 t112 => upper 48 44 46 112 (by decide) t48 t44 t46 t112
  have p2928 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 176 → False):= fun n16 n40 n44 n46 n47 n48 n64 n176 => lowSix 47 15 39 43 45 46 63 (by decide +kernel) n48 n176 n16 n40 n44 n46 n47 n64
  have p2945 : (f 160 → f 176 → False):= exclude 31 47 (by decide +kernel)
  have p2947 : (f 164 → f 176 → False):= exclude 35 47 (by decide +kernel)
  have p2948 : (f 166 → f 176 → False):= exclude 37 47 (by decide +kernel)
  have p2949 : (f 167 → f 176 → False):= exclude 38 47 (by decide +kernel)
  have p2950 : (f 170 → f 176 → False):= exclude 41 47 (by decide +kernel)
  have p2951 : (f 171 → f 176 → False):= exclude 42 47 (by decide +kernel)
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
  have p3025 : (f 169 → f 177 → False):= exclude 40 48 (by decide +kernel)
  have p3120 : (f 35 → f 51 → f 59 → False):= fun t35 t51 t59 => upper 51 35 49 59 (by decide) t51 t35 (basePin 48 (by simp) (by decide)) t59
  have p3186 : (f 20 → f 36 → f 51 → f 52 → False):= fun t20 t36 t51 t52 => upper 52 20 36 51 (by decide) t52 t20 t36 t51
  have p3196 : (f 20 → f 36 → f 50 → f 52 → False):= fun t20 t36 t50 t52 => upper 52 20 36 50 (by decide) t52 t20 t36 t50
  have p3199 : (f 36 → f 52 → f 56 → f 60 → False):= fun t36 t52 t56 t60 => upper 52 36 56 60 (by decide) t52 t36 t56 t60
  have p3201 : (f 52 → f 56 → f 60 → f 116 → False):= fun t52 t56 t60 t116 => upper 52 56 60 116 (by decide) t52 t56 t60 t116
  have p3202 : (f 20 → f 36 → f 52 → f 56 → False):= fun t20 t36 t52 t56 => upper 52 20 36 56 (by decide) t52 t20 t36 t56
  have p3203 : (f 36 → f 52 → f 56 → f 116 → False):= fun t36 t52 t56 t116 => upper 52 36 56 116 (by decide) t52 t36 t56 t116
  have p3204 : (f 20 → f 52 → f 56 → f 116 → False):= fun t20 t52 t56 t116 => upper 52 20 56 116 (by decide) t52 t20 t56 t116
  have p3205 : (f 20 → f 36 → f 52 → f 60 → False):= fun t20 t36 t52 t60 => upper 52 20 36 60 (by decide) t52 t20 t36 t60
  have p3208 : (f 20 → f 36 → f 52 → f 116 → False):= fun t20 t36 t52 t116 => upper 52 20 36 116 (by decide) t52 t20 t36 t116
  have p3217 : (f 52 → f 56 → f 116 → f 120 → False):= square 52 56 116 120 (by unfold near; decide)
  have p3244 : (f 53 → f 54 → f 55 → False):= fun t53 t54 t55 => upper 53 49 54 55 (by decide) t53 (basePin 48 (by simp) (by decide)) t54 t55
  have p3250 : (f 37 → f 53 → f 54 → False):= fun t37 t53 t54 => upper 53 37 49 54 (by decide) t53 t37 (basePin 48 (by simp) (by decide)) t54
  have p3320 : (f 38 → f 53 → f 54 → f 56 → False):= fun t38 t53 t54 t56 => upper 54 38 53 56 (by decide) t54 t38 t53 t56
  have p3334 : (f 38 → f 50 → f 54 → f 56 → False):= fun t38 t50 t54 t56 => upper 54 38 50 56 (by decide) t54 t38 t50 t56
  have p3337 : (f 38 → f 54 → f 56 → f 62 → False):= fun t38 t54 t56 t62 => upper 54 38 56 62 (by decide) t54 t38 t56 t62
  have p3338 : (f 22 → f 54 → f 56 → f 62 → False):= fun t22 t54 t56 t62 => upper 54 22 56 62 (by decide) t54 t22 t56 t62
  have p3339 : (f 54 → f 56 → f 62 → f 118 → False):= fun t54 t56 t62 t118 => upper 54 56 62 118 (by decide) t54 t56 t62 t118
  have p3340 : (f 22 → f 38 → f 54 → f 56 → False):= fun t22 t38 t54 t56 => upper 54 22 38 56 (by decide) t54 t22 t38 t56
  have p3341 : (f 38 → f 54 → f 56 → f 118 → False):= fun t38 t54 t56 t118 => upper 54 38 56 118 (by decide) t54 t38 t56 t118
  have p3342 : (f 22 → f 54 → f 56 → f 118 → False):= fun t22 t54 t56 t118 => upper 54 22 56 118 (by decide) t54 t22 t56 t118
  have p3349 : (f 22 → f 38 → f 54 → f 62 → False):= fun t22 t38 t54 t62 => upper 54 22 38 62 (by decide) t54 t22 t38 t62
  have p3350 : (f 38 → f 54 → f 62 → f 118 → False):= fun t38 t54 t62 t118 => upper 54 38 62 118 (by decide) t54 t38 t62 t118
  have p3352 : (f 22 → f 38 → f 54 → f 118 → False):= fun t22 t38 t54 t118 => upper 54 22 38 118 (by decide) t54 t22 t38 t118
  have p3391 : (f 39 → f 53 → f 55 → f 56 → False):= fun t39 t53 t55 t56 => upper 55 39 53 56 (by decide) t55 t39 t53 t56
  have p3394 : (f 51 → f 55 → f 56 → f 63 → False):= fun t51 t55 t56 t63 => upper 55 51 56 63 (by decide) t55 t51 t56 t63
  have p3395 : (f 39 → f 51 → f 55 → f 56 → False):= fun t39 t51 t55 t56 => upper 55 39 51 56 (by decide) t55 t39 t51 t56
  have p3398 : (f 39 → f 55 → f 56 → f 63 → False):= fun t39 t55 t56 t63 => upper 55 39 56 63 (by decide) t55 t39 t56 t63
  have p3399 : (f 23 → f 55 → f 56 → f 63 → False):= fun t23 t55 t56 t63 => upper 55 23 56 63 (by decide) t55 t23 t56 t63
  have p3400 : (f 55 → f 56 → f 63 → f 119 → False):= fun t55 t56 t63 t119 => upper 55 56 63 119 (by decide) t55 t56 t63 t119
  have p3401 : (f 23 → f 39 → f 55 → f 56 → False):= fun t23 t39 t55 t56 => upper 55 23 39 56 (by decide) t55 t23 t39 t56
  have p3402 : (f 39 → f 55 → f 56 → f 119 → False):= fun t39 t55 t56 t119 => upper 55 39 56 119 (by decide) t55 t39 t56 t119
  have p3408 : (f 39 → f 53 → f 55 → f 63 → False):= fun t39 t53 t55 t63 => upper 55 39 53 63 (by decide) t55 t39 t53 t63
  have p3411 : (f 23 → f 39 → f 53 → f 55 → False):= fun t23 t39 t53 t55 => upper 55 23 39 53 (by decide) t55 t23 t39 t53
  have p3414 : (f 39 → f 51 → f 55 → f 63 → False):= fun t39 t51 t55 t63 => upper 55 39 51 63 (by decide) t55 t39 t51 t63
  have p3417 : (f 23 → f 39 → f 51 → f 55 → False):= fun t23 t39 t51 t55 => upper 55 23 39 51 (by decide) t55 t23 t39 t51
  have p3420 : (f 23 → f 39 → f 55 → f 63 → False):= fun t23 t39 t55 t63 => upper 55 23 39 63 (by decide) t55 t23 t39 t63
  have p3421 : (f 39 → f 55 → f 63 → f 119 → False):= fun t39 t55 t63 t119 => upper 55 39 63 119 (by decide) t55 t39 t63 t119
  have p3422 : (f 23 → f 55 → f 63 → f 119 → False):= fun t23 t55 t63 t119 => upper 55 23 63 119 (by decide) t55 t23 t63 t119
  have p3431 : (f 55 → f 56 → f 63 → f 64 → False):= square 55 56 63 64 (by unfold near; decide)
  have p3432 : (f 55 → f 56 → f 119 → f 120 → False):= square 55 56 119 120 (by unfold near; decide)
  have p3462 : (f 54 → f 55 → f 56 → f 64 → False):= fun t54 t55 t56 t64 => upper 56 54 55 64 (by decide) t56 t54 t55 t64
  have p3479 : (f 52 → f 54 → f 56 → f 120 → False):= fun t52 t54 t56 t120 => upper 56 52 54 120 (by decide) t56 t52 t54 t120
  have p3482 : (f 54 → f 56 → f 64 → f 120 → False):= fun t54 t56 t64 t120 => upper 56 54 64 120 (by decide) t56 t54 t64 t120
  have p3496 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n24 n40 n52 n54 n56 n64 n120 n184 => lowFive 55 23 39 51 53 63 54 (by decide +kernel) n56 n120 n184 n24 n40 n52 n54 n64
  have p3497 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 55 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n24 n40 n52 n55 n56 n64 n120 n184 => lowFive 55 23 39 51 54 63 53 (by decide +kernel) n56 n120 n184 n24 n40 n52 n55 n64
  have p3498 : (¬f 24 → ¬f 40 → ¬f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n24 n40 n54 n55 n56 n64 n120 n184 => lowFive 55 23 39 53 54 63 51 (by decide +kernel) n56 n120 n184 n24 n40 n54 n55 n64
  have p3499 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 120 → ¬f 184 → False):= fun n24 n40 n52 n54 n55 n56 n120 n184 => lowFive 55 23 39 51 53 54 63 (by decide +kernel) n56 n120 n184 n24 n40 n52 n54 n55
  have p3500 : (¬f 24 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n24 n52 n54 n55 n56 n64 n120 n184 => lowFive 55 23 51 53 54 63 39 (by decide +kernel) n56 n120 n184 n24 n52 n54 n55 n64
  have p3501 : (¬f 40 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n40 n52 n54 n55 n56 n64 n120 n184 => lowFive 55 39 51 53 54 63 23 (by decide +kernel) n56 n120 n184 n40 n52 n54 n55 n64
  have p3502 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 184 → False):= fun n24 n40 n52 n54 n55 n56 n64 n184 => lowSix 55 23 39 51 53 54 63 (by decide +kernel) n56 n184 n24 n40 n52 n54 n55 n64
  have p3510 : (f 142 → f 184 → False):= exclude 13 55 (by decide +kernel)
  have p3511 : (f 143 → f 184 → False):= exclude 14 55 (by decide +kernel)
  have p3514 : (f 150 → f 184 → False):= exclude 21 55 (by decide +kernel)
  have p3515 : (f 151 → f 184 → False):= exclude 22 55 (by decide +kernel)
  have p3516 : (f 154 → f 184 → False):= exclude 25 55 (by decide +kernel)
  have p3519 : (f 160 → f 184 → False):= exclude 31 55 (by decide +kernel)
  have p3521 : (f 164 → f 184 → False):= exclude 35 55 (by decide +kernel)
  have p3522 : (f 166 → f 184 → False):= exclude 37 55 (by decide +kernel)
  have p3523 : (f 167 → f 184 → False):= exclude 38 55 (by decide +kernel)
  have p3524 : (f 170 → f 184 → False):= exclude 41 55 (by decide +kernel)
  have p3525 : (f 171 → f 184 → False):= exclude 42 55 (by decide +kernel)
  have p3527 : (f 176 → f 184 → False):= exclude 47 55 (by decide +kernel)
  have p3546 : (f 57 → f 59 → f 61 → False):= fun t57 t59 t61 => upper 57 49 59 61 (by decide) t57 (basePin 48 (by simp) (by decide)) t59 t61
  have p3614 : (f 26 → f 57 → f 58 → f 62 → False):= fun t26 t57 t58 t62 => upper 58 26 57 62 (by decide) t58 t26 t57 t62
  have p3623 : (f 42 → f 58 → f 60 → f 62 → False):= fun t42 t58 t60 t62 => upper 58 42 60 62 (by decide) t58 t42 t60 t62
  have p3624 : (f 26 → f 58 → f 60 → f 62 → False):= fun t26 t58 t60 t62 => upper 58 26 60 62 (by decide) t58 t26 t60 t62
  have p3629 : (f 26 → f 42 → f 58 → f 60 → False):= fun t26 t42 t58 t60 => upper 58 26 42 60 (by decide) t58 t26 t42 t60
  have p3632 : (f 42 → f 50 → f 58 → f 62 → False):= fun t42 t50 t58 t62 => upper 58 42 50 62 (by decide) t58 t42 t50 t62
  have p3633 : (f 26 → f 50 → f 58 → f 62 → False):= fun t26 t50 t58 t62 => upper 58 26 50 62 (by decide) t58 t26 t50 t62
  have p3635 : (f 26 → f 42 → f 58 → f 62 → False):= fun t26 t42 t58 t62 => upper 58 26 42 62 (by decide) t58 t26 t42 t62
  have p3636 : (f 42 → f 58 → f 62 → f 122 → False):= fun t42 t58 t62 t122 => upper 58 42 62 122 (by decide) t58 t42 t62 t122
  have p3637 : (f 26 → f 58 → f 62 → f 122 → False):= fun t26 t58 t62 t122 => upper 58 26 62 122 (by decide) t58 t26 t62 t122
  have p3686 : (f 43 → f 59 → f 60 → f 63 → False):= fun t43 t59 t60 t63 => upper 59 43 60 63 (by decide) t59 t43 t60 t63
  have p3687 : (f 27 → f 59 → f 60 → f 63 → False):= fun t27 t59 t60 t63 => upper 59 27 60 63 (by decide) t59 t27 t60 t63
  have p3688 : (f 59 → f 60 → f 63 → f 123 → False):= fun t59 t60 t63 t123 => upper 59 60 63 123 (by decide) t59 t60 t63 t123
  have p3692 : (f 27 → f 43 → f 59 → f 60 → False):= fun t27 t43 t59 t60 => upper 59 27 43 60 (by decide) t59 t27 t43 t60
  have p3694 : (f 27 → f 59 → f 60 → f 123 → False):= fun t27 t59 t60 t123 => upper 59 27 60 123 (by decide) t59 t27 t60 t123
  have p3696 : (f 43 → f 57 → f 59 → f 63 → False):= fun t43 t57 t59 t63 => upper 59 43 57 63 (by decide) t59 t43 t57 t63
  have p3708 : (f 27 → f 43 → f 59 → f 63 → False):= fun t27 t43 t59 t63 => upper 59 27 43 63 (by decide) t59 t27 t43 t63
  have p3709 : (f 43 → f 59 → f 63 → f 123 → False):= fun t43 t59 t63 t123 => upper 59 43 63 123 (by decide) t59 t43 t63 t123
  have p3710 : (f 27 → f 59 → f 63 → f 123 → False):= fun t27 t59 t63 t123 => upper 59 27 63 123 (by decide) t59 t27 t63 t123
  have p3714 : (f 27 → f 43 → f 59 → f 123 → False):= fun t27 t43 t59 t123 => upper 59 27 43 123 (by decide) t59 t27 t43 t123
  have p3723 : (f 59 → f 60 → f 123 → f 124 → False):= square 59 60 123 124 (by unfold near; decide)
  have p3775 : (f 52 → f 58 → f 60 → f 124 → False):= fun t52 t58 t60 t124 => upper 60 52 58 124 (by decide) t60 t52 t58 t124
  have p3777 : (f 44 → f 58 → f 60 → f 124 → False):= fun t44 t58 t60 t124 => upper 60 44 58 124 (by decide) t60 t44 t58 t124
  have p3781 : (f 52 → f 60 → f 64 → f 124 → False):= fun t52 t60 t64 t124 => upper 60 52 64 124 (by decide) t60 t52 t64 t124
  have p3786 : (f 44 → f 52 → f 60 → f 124 → False):= fun t44 t52 t60 t124 => upper 60 44 52 124 (by decide) t60 t44 t52 t124
  have p3787 : (f 28 → f 52 → f 60 → f 124 → False):= fun t28 t52 t60 t124 => upper 60 28 52 124 (by decide) t60 t28 t52 t124
  have p3788 : (f 28 → f 44 → f 60 → f 124 → False):= fun t28 t44 t60 t124 => upper 60 28 44 124 (by decide) t60 t28 t44 t124
  have p3795 : (¬f 28 → ¬f 44 → ¬f 52 → ¬f 58 → ¬f 59 → f 60 → ¬f 64 → ¬f 188 → False):= fun n28 n44 n52 n58 n59 n60 n64 n188 => lowSix 59 27 43 51 57 58 63 (by decide +kernel) n60 n188 n28 n44 n52 n58 n59 n64
  have p3812 : (f 160 → f 188 → False):= exclude 31 59 (by decide +kernel)
  have p3814 : (f 164 → f 188 → False):= exclude 35 59 (by decide +kernel)
  have p3815 : (f 166 → f 188 → False):= exclude 37 59 (by decide +kernel)
  have p3820 : (f 176 → f 188 → False):= exclude 47 59 (by decide +kernel)
  have p3824 : (f 184 → f 188 → False):= exclude 55 59 (by decide +kernel)
  have p3826 : (f 57 → f 61 → f 62 → f 63 → False):= fun t57 t61 t62 t63 => upper 61 57 62 63 (by decide) t61 t57 t62 t63
  have p3827 : (f 53 → f 61 → f 62 → f 63 → False):= fun t53 t61 t62 t63 => upper 61 53 62 63 (by decide) t61 t53 t62 t63
  have p3828 : (f 45 → f 61 → f 62 → f 63 → False):= fun t45 t61 t62 t63 => upper 61 45 62 63 (by decide) t61 t45 t62 t63
  have p3829 : (f 29 → f 61 → f 62 → f 63 → False):= fun t29 t61 t62 t63 => upper 61 29 62 63 (by decide) t61 t29 t62 t63
  have p3861 : (¬f 29 → ¬f 45 → ¬f 53 → ¬f 57 → f 61 → ¬f 63 → ¬f 125 → ¬f 189 → False):= fun n29 n45 n53 n57 n61 n63 n125 n189 => lowFive 60 28 44 52 56 62 61 (by decide +kernel) n61 n125 n189 n29 n45 n53 n57 n63
  have p3868 : (f 61 → f 62 → f 63 → f 64 → False):= square 61 62 63 64 (by unfold near; decide)
  have p3895 : (f 177 → f 189 → False):= exclude 48 60 (by decide +kernel)
  have p3936 : (¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n46 n54 n58 n62 n64 n126 n190 => lowFive 61 29 45 53 57 63 60 (by decide +kernel) n62 n126 n190 n30 n46 n54 n58 n64
  have p3938 : (¬f 30 → ¬f 46 → ¬f 54 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n46 n54 n61 n62 n64 n126 n190 => lowFive 61 29 45 53 60 63 57 (by decide +kernel) n62 n126 n190 n30 n46 n54 n61 n64
  have p3940 : (¬f 30 → ¬f 54 → ¬f 58 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n54 n58 n61 n62 n64 n126 n190 => lowFive 61 29 53 57 60 63 45 (by decide +kernel) n62 n126 n190 n30 n54 n58 n61 n64
  have p3950 : (f 142 → f 190 → False):= exclude 13 61 (by decide +kernel)
  have p3954 : (f 150 → f 190 → False):= exclude 21 61 (by decide +kernel)
  have p3956 : (f 154 → f 190 → False):= exclude 25 61 (by decide +kernel)
  have p3959 : (f 160 → f 190 → False):= exclude 31 61 (by decide +kernel)
  have p3963 : (f 167 → f 190 → False):= exclude 38 61 (by decide +kernel)
  have p3967 : (f 176 → f 190 → False):= exclude 47 61 (by decide +kernel)
  have p3971 : (f 184 → f 190 → False):= exclude 55 61 (by decide +kernel)
  have p3973 : (f 188 → f 190 → False):= exclude 59 61 (by decide +kernel)
  have p3991 : (f 31 → f 59 → f 61 → f 63 → False):= fun t31 t59 t61 t63 => upper 63 31 59 61 (by decide) t63 t31 t59 t61
  have p3993 : (f 47 → f 55 → f 61 → f 63 → False):= fun t47 t55 t61 t63 => upper 63 47 55 61 (by decide) t63 t47 t55 t61
  have p3996 : (f 31 → f 47 → f 61 → f 63 → False):= fun t31 t47 t61 t63 => upper 63 31 47 61 (by decide) t63 t31 t47 t61
  have p4009 : (¬f 31 → ¬f 47 → ¬f 55 → ¬f 59 → ¬f 61 → f 63 → ¬f 127 → ¬f 191 → False):= fun n31 n47 n55 n59 n61 n63 n127 n191 => lowFive 62 30 46 54 58 60 63 (by decide +kernel) n63 n127 n191 n31 n47 n55 n59 n61
  have p4010 : (¬f 31 → ¬f 47 → ¬f 55 → ¬f 59 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= fun n31 n47 n55 n59 n63 n64 n127 n191 => lowFive 62 30 46 54 58 63 60 (by decide +kernel) n63 n127 n191 n31 n47 n55 n59 n64
  have p4011 : (¬f 31 → ¬f 47 → ¬f 55 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= fun n31 n47 n55 n61 n63 n64 n127 n191 => lowFive 62 30 46 54 60 63 58 (by decide +kernel) n63 n127 n191 n31 n47 n55 n61 n64
  have p4014 : (¬f 47 → ¬f 55 → ¬f 59 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= fun n47 n55 n59 n61 n63 n64 n127 n191 => lowFive 62 46 54 58 60 63 30 (by decide +kernel) n63 n127 n191 n47 n55 n59 n61 n64
  have p4030 : (f 155 → f 191 → False):= exclude 26 62 (by decide +kernel)
  have p4032 : (f 160 → f 191 → False):= exclude 31 62 (by decide +kernel)
  have p4036 : (f 167 → f 191 → False):= exclude 38 62 (by decide +kernel)
  have p4040 : (f 176 → f 191 → False):= exclude 47 62 (by decide +kernel)
  have p4044 : (f 184 → f 191 → False):= exclude 55 62 (by decide +kernel)
  have p4046 : (f 188 → f 191 → False):= exclude 59 62 (by decide +kernel)
  have p4047 : (f 190 → f 191 → False):= exclude 61 62 (by decide +kernel)
  have p4049 : (f 56 → f 62 → f 63 → f 64 → False):= fun t56 t62 t63 t64 => upper 64 56 62 63 (by decide) t64 t56 t62 t63
  have p4050 : (f 48 → f 62 → f 63 → f 64 → False):= fun t48 t62 t63 t64 => upper 64 48 62 63 (by decide) t64 t48 t62 t63
  have p4051 : (f 32 → f 62 → f 63 → f 64 → False):= fun t32 t62 t63 t64 => upper 64 32 62 63 (by decide) t64 t32 t62 t63
  have p4054 : (f 48 → f 60 → f 63 → f 64 → False):= fun t48 t60 t63 t64 => upper 64 48 60 63 (by decide) t64 t48 t60 t63
  have p4055 : (f 32 → f 60 → f 63 → f 64 → False):= fun t32 t60 t63 t64 => upper 64 32 60 63 (by decide) t64 t32 t60 t63
  have p4056 : (f 60 → f 63 → f 64 → f 128 → False):= fun t60 t63 t64 t128 => upper 64 60 63 128 (by decide) t64 t60 t63 t128
  have p4057 : (f 48 → f 56 → f 63 → f 64 → False):= fun t48 t56 t63 t64 => upper 64 48 56 63 (by decide) t64 t48 t56 t63
  have p4058 : (f 32 → f 56 → f 63 → f 64 → False):= fun t32 t56 t63 t64 => upper 64 32 56 63 (by decide) t64 t32 t56 t63
  have p4060 : (f 32 → f 48 → f 63 → f 64 → False):= fun t32 t48 t63 t64 => upper 64 32 48 63 (by decide) t64 t32 t48 t63
  have p4063 : (f 56 → f 60 → f 62 → f 64 → False):= fun t56 t60 t62 t64 => upper 64 56 60 62 (by decide) t64 t56 t60 t62
  have p4064 : (f 48 → f 60 → f 62 → f 64 → False):= fun t48 t60 t62 t64 => upper 64 48 60 62 (by decide) t64 t48 t60 t62
  have p4065 : (f 32 → f 60 → f 62 → f 64 → False):= fun t32 t60 t62 t64 => upper 64 32 60 62 (by decide) t64 t32 t60 t62
  have p4067 : (f 48 → f 56 → f 62 → f 64 → False):= fun t48 t56 t62 t64 => upper 64 48 56 62 (by decide) t64 t48 t56 t62
  have p4068 : (f 32 → f 56 → f 62 → f 64 → False):= fun t32 t56 t62 t64 => upper 64 32 56 62 (by decide) t64 t32 t56 t62
  have p4070 : (f 32 → f 48 → f 62 → f 64 → False):= fun t32 t48 t62 t64 => upper 64 32 48 62 (by decide) t64 t32 t48 t62
  have p4074 : (f 32 → f 56 → f 60 → f 64 → False):= fun t32 t56 t60 t64 => upper 64 32 56 60 (by decide) t64 t32 t56 t60
  have p4076 : (f 32 → f 48 → f 60 → f 64 → False):= fun t32 t48 t60 t64 => upper 64 32 48 60 (by decide) t64 t32 t48 t60
  have p4079 : (f 32 → f 48 → f 56 → f 64 → False):= fun t32 t48 t56 t64 => upper 64 32 48 56 (by decide) t64 t32 t48 t56
  have p4080 : (f 48 → f 56 → f 64 → f 128 → False):= fun t48 t56 t64 t128 => upper 64 48 56 128 (by decide) t64 t48 t56 t128
  have p4135 : (f 66 → f 97 → False):= fun t66 t97 => upper 65 1 66 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t66 t97
  have p4145 : (f 67 → f 97 → False):= fun t67 t97 => upper 65 1 67 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t97
  have p4404 : (f 70 → f 86 → f 102 → False):= fun t70 t86 t102 => upper 70 72 86 102 (by decide) t70 (alt 7 (by simp) (by decide)) t86 t102
  have p4418 : (¬f 6 → ¬f 66 → ¬f 69 → f 70 → ¬f 78 → ¬f 86 → ¬f 102 → False):= fun n6 n66 n69 n70 n78 n86 n102 => sideFive 5 1 4 13 21 37 7 (by decide +kernel) n70 n6 n66 n69 n78 n86 n102
  have p4439 : (f 71 → f 79 → f 87 → False):= fun t71 t79 t87 => upper 71 72 79 87 (by decide) t71 (alt 7 (by simp) (by decide)) t79 t87
  have p4440 : (f 71 → f 79 → f 103 → False):= fun t71 t79 t103 => upper 71 72 79 103 (by decide) t71 (alt 7 (by simp) (by decide)) t79 t103
  have p4442 : (f 71 → f 87 → f 103 → False):= fun t71 t87 t103 => upper 71 72 87 103 (by decide) t71 (alt 7 (by simp) (by decide)) t87 t103
  have p4482 : (f 70 → f 71 → False):= fun t70 t71 => upper 72 8 70 71 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t71
  have p4489 : (f 71 → f 80 → False):= fun t71 t80 => upper 72 8 71 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t80
  have p4491 : (f 71 → f 88 → False):= fun t71 t88 => upper 72 8 71 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t88
  have p4492 : (f 71 → f 104 → False):= fun t71 t104 => upper 72 8 71 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t104
  have p4499 : (f 70 → f 80 → False):= fun t70 t80 => upper 72 8 70 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t80
  have p4501 : (f 70 → f 88 → False):= fun t70 t88 => upper 72 8 70 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t88
  have p4502 : (f 70 → f 104 → False):= fun t70 t104 => upper 72 8 70 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t104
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
  have p4591 : (f 74 → f 76 → f 78 → f 90 → False):= fun t74 t76 t78 t90 => upper 74 76 78 90 (by decide) t74 t76 t78 t90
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
  have p4666 : (f 75 → f 76 → f 91 → f 92 → False):= square 75 76 91 92 (by unfold near; decide)
  have p4667 : (f 75 → f 76 → f 107 → f 108 → False):= square 75 76 107 108 (by unfold near; decide)
  have p4706 : (¬f 12 → ¬f 68 → ¬f 74 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n12 n68 n74 n76 n80 n92 n108 => sideFive 11 3 9 15 27 43 10 (by decide +kernel) n76 n12 n68 n74 n80 n92 n108
  have p4707 : (¬f 12 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n12 n68 n75 n76 n80 n92 n108 => sideFive 11 3 10 15 27 43 9 (by decide +kernel) n76 n12 n68 n75 n80 n92 n108
  have p4709 : (¬f 12 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n12 n74 n75 n76 n80 n92 n108 => sideFive 11 9 10 15 27 43 3 (by decide +kernel) n76 n12 n74 n75 n80 n92 n108
  have p4710 : (¬f 12 → ¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 108 → False):= fun n12 n68 n74 n75 n76 n80 n108 => sideFive 11 3 9 10 15 43 27 (by decide +kernel) n76 n12 n68 n74 n75 n80 n108
  have p4711 : (¬f 12 → ¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → False):= fun n12 n68 n74 n75 n76 n80 n92 => sideFive 11 3 9 10 15 27 43 (by decide +kernel) n76 n12 n68 n74 n75 n80 n92
  have p4712 : (¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n68 n74 n75 n76 n80 n92 n108 => sideSix 11 3 9 10 15 27 43 (by decide +kernel) n76 n68 n74 n75 n80 n92 n108
  have p4720 : (f 78 → f 79 → False):= fun t78 t79 => upper 77 13 78 79 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t79
  have p4729 : (f 78 → f 93 → False):= fun t78 t93 => upper 77 13 78 93 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t93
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
  have p4825 : (f 75 → f 79 → f 95 → False):= fun t75 t79 t95 => upper 79 75 77 95 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t95
  have p4826 : (f 75 → f 79 → f 111 → False):= fun t75 t79 t111 => upper 79 75 77 111 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t111
  have p4828 : (f 71 → f 79 → f 95 → False):= fun t71 t79 t95 => upper 79 71 77 95 (by decide) t79 t71 (alt 12 (by simp) (by decide)) t95
  have p4831 : (f 79 → f 95 → f 111 → False):= fun t79 t95 t111 => upper 79 77 95 111 (by decide) t79 (alt 12 (by simp) (by decide)) t95 t111
  have p4845 : (¬f 15 → ¬f 71 → ¬f 75 → f 79 → ¬f 80 → ¬f 95 → ¬f 111 → False):= fun n15 n71 n75 n79 n80 n95 n111 => sideFive 14 6 10 15 30 46 12 (by decide +kernel) n79 n15 n71 n75 n80 n95 n111
  have p4863 : (f 79 → f 80 → f 96 → False):= fun t79 t80 t96 => upper 80 72 79 96 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t96
  have p4864 : (f 79 → f 80 → f 112 → False):= fun t79 t80 t112 => upper 80 72 79 112 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t112
  have p4874 : (f 78 → f 80 → f 112 → False):= fun t78 t80 t112 => upper 80 72 78 112 (by decide) t80 (alt 7 (by simp) (by decide)) t78 t112
  have p4879 : (f 76 → f 80 → f 96 → False):= fun t76 t80 t96 => upper 80 72 76 96 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t96
  have p4880 : (f 76 → f 80 → f 112 → False):= fun t76 t80 t112 => upper 80 72 76 112 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t112
  have p4885 : (f 80 → f 96 → f 112 → False):= fun t80 t96 t112 => upper 80 72 96 112 (by decide) t80 (alt 7 (by simp) (by decide)) t96 t112
  have p4964 : (f 82 → f 84 → f 86 → f 90 → False):= fun t82 t84 t86 t90 => upper 82 84 86 90 (by decide) t82 t84 t86 t90
  have p4967 : (f 18 → f 82 → f 84 → f 86 → False):= fun t18 t82 t84 t86 => upper 82 18 84 86 (by decide) t82 t18 t84 t86
  have p4970 : (f 18 → f 82 → f 84 → f 90 → False):= fun t18 t82 t84 t90 => upper 82 18 84 90 (by decide) t82 t18 t84 t90
  have p4985 : (¬f 18 → ¬f 66 → ¬f 81 → f 82 → ¬f 86 → ¬f 90 → ¬f 114 → False):= fun n18 n66 n81 n82 n86 n90 n114 => sideFive 17 1 16 21 25 49 19 (by decide +kernel) n82 n18 n66 n81 n86 n90 n114
  have p4986 : (¬f 18 → ¬f 66 → ¬f 81 → f 82 → ¬f 84 → ¬f 90 → ¬f 114 → False):= fun n18 n66 n81 n82 n84 n90 n114 => sideFive 17 1 16 19 25 49 21 (by decide +kernel) n82 n18 n66 n81 n84 n90 n114
  have p5002 : (f 83 → f 84 → f 87 → f 91 → False):= fun t83 t84 t87 t91 => upper 83 84 87 91 (by decide) t83 t84 t87 t91
  have p5005 : (f 19 → f 83 → f 84 → f 87 → False):= fun t19 t83 t84 t87 => upper 83 19 84 87 (by decide) t83 t19 t84 t87
  have p5008 : (f 19 → f 83 → f 84 → f 91 → False):= fun t19 t83 t84 t91 => upper 83 19 84 91 (by decide) t83 t19 t84 t91
  have p5032 : (¬f 19 → ¬f 67 → ¬f 81 → f 83 → ¬f 87 → ¬f 91 → ¬f 115 → False):= fun n19 n67 n81 n83 n87 n91 n115 => sideFive 18 2 16 22 26 50 19 (by decide +kernel) n83 n19 n67 n81 n87 n91 n115
  have p5034 : (¬f 19 → ¬f 67 → ¬f 81 → f 83 → ¬f 84 → ¬f 91 → ¬f 115 → False):= fun n19 n67 n81 n83 n84 n91 n115 => sideFive 18 2 16 19 26 50 22 (by decide +kernel) n83 n19 n67 n81 n84 n91 n115
  have p5048 : (f 82 → f 83 → f 84 → f 116 → False):= fun t82 t83 t84 t116 => upper 84 82 83 116 (by decide) t84 t82 t83 t116
  have p5080 : (¬f 20 → ¬f 68 → ¬f 82 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False):= fun n20 n68 n82 n84 n88 n92 n116 => sideFive 19 3 17 23 27 51 18 (by decide +kernel) n84 n20 n68 n82 n88 n92 n116
  have p5081 : (¬f 20 → ¬f 68 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False):= fun n20 n68 n83 n84 n88 n92 n116 => sideFive 19 3 18 23 27 51 17 (by decide +kernel) n84 n20 n68 n83 n88 n92 n116
  have p5082 : (¬f 20 → ¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 92 → ¬f 116 → False):= fun n20 n68 n82 n83 n84 n92 n116 => sideFive 19 3 17 18 27 51 23 (by decide +kernel) n84 n20 n68 n82 n83 n92 n116
  have p5083 : (¬f 20 → ¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 88 → ¬f 116 → False):= fun n20 n68 n82 n83 n84 n88 n116 => sideFive 19 3 17 18 23 51 27 (by decide +kernel) n84 n20 n68 n82 n83 n88 n116
  have p5085 : (¬f 20 → ¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → False):= fun n20 n68 n82 n83 n84 n88 n92 => sideFive 19 3 17 18 23 27 51 (by decide +kernel) n84 n20 n68 n82 n83 n88 n92
  have p5086 : (¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False):= fun n68 n82 n83 n84 n88 n92 n116 => sideSix 19 3 17 18 23 27 51 (by decide +kernel) n84 n68 n82 n83 n88 n92 n116
  have p5089 : (f 84 → f 92 → f 116 → f 124 → False):= square 84 92 116 124 (by unfold near; decide)
  have p5091 : (f 85 → f 86 → f 87 → f 93 → False):= fun t85 t86 t87 t93 => upper 85 86 87 93 (by decide) t85 t86 t87 t93
  have p5143 : (f 82 → f 85 → f 86 → f 94 → False):= fun t82 t85 t86 t94 => upper 86 82 85 94 (by decide) t86 t82 t85 t94
  have p5164 : (f 82 → f 86 → f 94 → f 118 → False):= fun t82 t86 t94 t118 => upper 86 82 94 118 (by decide) t86 t82 t94 t118
  have p5166 : (f 70 → f 82 → f 86 → f 118 → False):= fun t70 t82 t86 t118 => upper 86 70 82 118 (by decide) t86 t70 t82 t118
  have p5169 : (f 70 → f 86 → f 94 → f 118 → False):= fun t70 t86 t94 t118 => upper 86 70 94 118 (by decide) t86 t70 t94 t118
  have p5173 : (¬f 22 → ¬f 70 → ¬f 82 → f 86 → ¬f 88 → ¬f 94 → ¬f 118 → False):= fun n22 n70 n82 n86 n88 n94 n118 => sideFive 21 5 17 23 29 53 20 (by decide +kernel) n86 n22 n70 n82 n88 n94 n118
  have p5175 : (¬f 22 → ¬f 70 → ¬f 85 → f 86 → ¬f 88 → ¬f 94 → ¬f 118 → False):= fun n22 n70 n85 n86 n88 n94 n118 => sideFive 21 5 20 23 29 53 17 (by decide +kernel) n86 n22 n70 n85 n88 n94 n118
  have p5208 : (f 71 → f 83 → f 87 → f 95 → False):= fun t71 t83 t87 t95 => upper 87 71 83 95 (by decide) t87 t71 t83 t95
  have p5209 : (f 83 → f 87 → f 95 → f 119 → False):= fun t83 t87 t95 t119 => upper 87 83 95 119 (by decide) t87 t83 t95 t119
  have p5211 : (f 71 → f 83 → f 87 → f 119 → False):= fun t71 t83 t87 t119 => upper 87 71 83 119 (by decide) t87 t71 t83 t119
  have p5219 : (¬f 23 → ¬f 71 → ¬f 83 → f 87 → ¬f 88 → ¬f 95 → ¬f 119 → False):= fun n23 n71 n83 n87 n88 n95 n119 => sideFive 22 6 18 23 30 54 20 (by decide +kernel) n87 n23 n71 n83 n88 n95 n119
  have p5220 : (¬f 23 → ¬f 71 → ¬f 85 → f 87 → ¬f 88 → ¬f 95 → ¬f 119 → False):= fun n23 n71 n85 n87 n88 n95 n119 => sideFive 22 6 20 23 30 54 18 (by decide +kernel) n87 n23 n71 n85 n88 n95 n119
  have p5222 : (¬f 23 → ¬f 83 → ¬f 85 → f 87 → ¬f 88 → ¬f 95 → ¬f 119 → False):= fun n23 n83 n85 n87 n88 n95 n119 => sideFive 22 18 20 23 30 54 6 (by decide +kernel) n87 n23 n83 n85 n88 n95 n119
  have p5230 : (f 86 → f 87 → f 88 → False):= fun t86 t87 t88 => upper 88 72 86 87 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t87
  have p5234 : (f 84 → f 87 → f 88 → False):= fun t84 t87 t88 => upper 88 72 84 87 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t87
  have p5237 : (f 87 → f 88 → f 96 → False):= fun t87 t88 t96 => upper 88 72 87 96 (by decide) t88 (alt 7 (by simp) (by decide)) t87 t96
  have p5240 : (f 87 → f 88 → f 120 → False):= fun t87 t88 t120 => upper 88 72 87 120 (by decide) t88 (alt 7 (by simp) (by decide)) t87 t120
  have p5244 : (f 84 → f 86 → f 88 → False):= fun t84 t86 t88 => upper 88 72 84 86 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t86
  have p5247 : (f 86 → f 88 → f 96 → False):= fun t86 t88 t96 => upper 88 72 86 96 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t96
  have p5250 : (f 86 → f 88 → f 120 → False):= fun t86 t88 t120 => upper 88 72 86 120 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t120
  have p5253 : (f 84 → f 88 → f 96 → False):= fun t84 t88 t96 => upper 88 72 84 96 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t96
  have p5256 : (f 84 → f 88 → f 120 → False):= fun t84 t88 t120 => upper 88 72 84 120 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t120
  have p5259 : (f 88 → f 96 → f 120 → False):= fun t88 t96 t120 => upper 88 72 96 120 (by decide) t88 (alt 7 (by simp) (by decide)) t96 t120
  have p5344 : (f 74 → f 82 → f 90 → f 94 → False):= fun t74 t82 t90 t94 => upper 90 74 82 94 (by decide) t90 t74 t82 t94
  have p5345 : (f 82 → f 90 → f 94 → f 122 → False):= fun t82 t90 t94 t122 => upper 90 82 94 122 (by decide) t90 t82 t94 t122
  have p5350 : (f 74 → f 82 → f 90 → f 122 → False):= fun t74 t82 t90 t122 => upper 90 74 82 122 (by decide) t90 t74 t82 t122
  have p5389 : (f 75 → f 83 → f 91 → f 95 → False):= fun t75 t83 t91 t95 => upper 91 75 83 95 (by decide) t91 t75 t83 t95
  have p5390 : (f 83 → f 91 → f 95 → f 123 → False):= fun t83 t91 t95 t123 => upper 91 83 95 123 (by decide) t91 t83 t95 t123
  have p5393 : (f 27 → f 75 → f 91 → f 95 → False):= fun t27 t75 t91 t95 => upper 91 27 75 95 (by decide) t91 t27 t75 t95
  have p5394 : (f 27 → f 91 → f 95 → f 123 → False):= fun t27 t91 t95 t123 => upper 91 27 95 123 (by decide) t91 t27 t95 t123
  have p5395 : (f 75 → f 83 → f 91 → f 123 → False):= fun t75 t83 t91 t123 => upper 91 75 83 123 (by decide) t91 t75 t83 t123
  have p5396 : (f 27 → f 75 → f 83 → f 91 → False):= fun t27 t75 t83 t91 => upper 91 27 75 83 (by decide) t91 t27 t75 t83
  have p5397 : (f 27 → f 83 → f 91 → f 123 → False):= fun t27 t83 t91 t123 => upper 91 27 83 123 (by decide) t91 t27 t83 t123
  have p5398 : (f 27 → f 75 → f 91 → f 123 → False):= fun t27 t75 t91 t123 => upper 91 27 75 123 (by decide) t91 t27 t75 t123
  have p5406 : (f 91 → f 92 → f 95 → f 96 → False):= square 91 92 95 96 (by unfold near; decide)
  have p5409 : (f 90 → f 91 → f 92 → f 96 → False):= fun t90 t91 t92 t96 => upper 92 90 91 96 (by decide) t92 t90 t91 t96
  have p5415 : (f 76 → f 91 → f 92 → f 96 → False):= fun t76 t91 t92 t96 => upper 92 76 91 96 (by decide) t92 t76 t91 t96
  have p5416 : (f 91 → f 92 → f 96 → f 124 → False):= fun t91 t92 t96 t124 => upper 92 91 96 124 (by decide) t92 t91 t96 t124
  have p5418 : (f 76 → f 84 → f 91 → f 92 → False):= fun t76 t84 t91 t92 => upper 92 76 84 91 (by decide) t92 t76 t84 t91
  have p5419 : (f 84 → f 91 → f 92 → f 124 → False):= fun t84 t91 t92 t124 => upper 92 84 91 124 (by decide) t92 t84 t91 t124
  have p5421 : (f 76 → f 91 → f 92 → f 124 → False):= fun t76 t91 t92 t124 => upper 92 76 91 124 (by decide) t92 t76 t91 t124
  have p5424 : (f 84 → f 90 → f 92 → f 96 → False):= fun t84 t90 t92 t96 => upper 92 84 90 96 (by decide) t92 t84 t90 t96
  have p5428 : (f 76 → f 84 → f 90 → f 92 → False):= fun t76 t84 t90 t92 => upper 92 76 84 90 (by decide) t92 t76 t84 t90
  have p5429 : (f 84 → f 90 → f 92 → f 124 → False):= fun t84 t90 t92 t124 => upper 92 84 90 124 (by decide) t92 t84 t90 t124
  have p5431 : (f 76 → f 90 → f 92 → f 124 → False):= fun t76 t90 t92 t124 => upper 92 76 90 124 (by decide) t92 t76 t90 t124
  have p5434 : (f 76 → f 84 → f 92 → f 96 → False):= fun t76 t84 t92 t96 => upper 92 76 84 96 (by decide) t92 t76 t84 t96
  have p5435 : (f 84 → f 92 → f 96 → f 124 → False):= fun t84 t92 t96 t124 => upper 92 84 96 124 (by decide) t92 t84 t96 t124
  have p5437 : (f 76 → f 92 → f 96 → f 124 → False):= fun t76 t92 t96 t124 => upper 92 76 96 124 (by decide) t92 t76 t96 t124
  have p5440 : (f 76 → f 84 → f 92 → f 124 → False):= fun t76 t84 t92 t124 => upper 92 76 84 124 (by decide) t92 t76 t84 t124
  have p5443 : (f 28 → f 76 → f 92 → f 124 → False):= fun t28 t76 t92 t124 => upper 92 28 76 124 (by decide) t92 t28 t76 t124
  have p5454 : (f 93 → f 94 → f 95 → False):= fun t93 t94 t95 => upper 93 77 94 95 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t95
  have p5471 : (f 85 → f 93 → f 95 → False):= fun t85 t93 t95 => upper 93 77 85 95 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t95
  have p5474 : (f 93 → f 95 → f 125 → False):= fun t93 t95 t125 => upper 93 77 95 125 (by decide) t93 (alt 12 (by simp) (by decide)) t95 t125
  have p5483 : (f 85 → f 93 → f 125 → False):= fun t85 t93 t125 => upper 93 77 85 125 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t125
  have p5497 : (f 90 → f 93 → f 94 → f 96 → False):= fun t90 t93 t94 t96 => upper 94 90 93 96 (by decide) t94 t90 t93 t96
  have p5498 : (f 86 → f 93 → f 94 → f 96 → False):= fun t86 t93 t94 t96 => upper 94 86 93 96 (by decide) t94 t86 t93 t96
  have p5500 : (f 93 → f 94 → f 96 → f 126 → False):= fun t93 t94 t96 t126 => upper 94 93 96 126 (by decide) t94 t93 t96 t126
  have p5501 : (f 30 → f 93 → f 94 → f 96 → False):= fun t30 t93 t94 t96 => upper 94 30 93 96 (by decide) t94 t30 t93 t96
  have p5507 : (f 86 → f 93 → f 94 → f 126 → False):= fun t86 t93 t94 t126 => upper 94 86 93 126 (by decide) t94 t86 t93 t126
  have p5512 : (f 86 → f 90 → f 94 → f 96 → False):= fun t86 t90 t94 t96 => upper 94 86 90 96 (by decide) t94 t86 t90 t96
  have p5513 : (f 78 → f 90 → f 94 → f 96 → False):= fun t78 t90 t94 t96 => upper 94 78 90 96 (by decide) t94 t78 t90 t96
  have p5514 : (f 90 → f 94 → f 96 → f 126 → False):= fun t90 t94 t96 t126 => upper 94 90 96 126 (by decide) t94 t90 t96 t126
  have p5515 : (f 30 → f 90 → f 94 → f 96 → False):= fun t30 t90 t94 t96 => upper 94 30 90 96 (by decide) t94 t30 t90 t96
  have p5517 : (f 86 → f 94 → f 96 → f 126 → False):= fun t86 t94 t96 t126 => upper 94 86 96 126 (by decide) t94 t86 t96 t126
  have p5518 : (f 30 → f 86 → f 94 → f 96 → False):= fun t30 t86 t94 t96 => upper 94 30 86 96 (by decide) t94 t30 t86 t96
  have p5519 : (f 78 → f 94 → f 96 → f 126 → False):= fun t78 t94 t96 t126 => upper 94 78 96 126 (by decide) t94 t78 t96 t126
  have p5521 : (f 30 → f 94 → f 96 → f 126 → False):= fun t30 t94 t96 t126 => upper 94 30 96 126 (by decide) t94 t30 t96 t126
  have p5523 : (f 86 → f 90 → f 94 → f 126 → False):= fun t86 t90 t94 t126 => upper 94 86 90 126 (by decide) t94 t86 t90 t126
  have p5533 : (¬f 30 → ¬f 78 → ¬f 86 → ¬f 90 → ¬f 93 → f 94 → ¬f 126 → False):= fun n30 n78 n86 n90 n93 n94 n126 => sideFive 29 13 21 25 28 61 31 (by decide +kernel) n94 n30 n78 n86 n90 n93 n126
  have p5539 : (f 94 → f 96 → f 126 → f 128 → False):= square 94 96 126 128 (by unfold near; decide)
  have p5540 : (f 91 → f 93 → f 95 → f 96 → False):= fun t91 t93 t95 t96 => upper 95 91 93 96 (by decide) t95 t91 t93 t96
  have p5541 : (f 87 → f 93 → f 95 → f 96 → False):= fun t87 t93 t95 t96 => upper 95 87 93 96 (by decide) t95 t87 t93 t96
  have p5543 : (f 93 → f 95 → f 96 → f 127 → False):= fun t93 t95 t96 t127 => upper 95 93 96 127 (by decide) t95 t93 t96 t127
  have p5545 : (f 87 → f 91 → f 95 → f 96 → False):= fun t87 t91 t95 t96 => upper 95 87 91 96 (by decide) t95 t87 t91 t96
  have p5546 : (f 79 → f 91 → f 95 → f 96 → False):= fun t79 t91 t95 t96 => upper 95 79 91 96 (by decide) t95 t79 t91 t96
  have p5547 : (f 91 → f 95 → f 96 → f 127 → False):= fun t91 t95 t96 t127 => upper 95 91 96 127 (by decide) t95 t91 t96 t127
  have p5549 : (f 79 → f 87 → f 95 → f 96 → False):= fun t79 t87 t95 t96 => upper 95 79 87 96 (by decide) t95 t79 t87 t96
  have p5550 : (f 87 → f 95 → f 96 → f 127 → False):= fun t87 t95 t96 t127 => upper 95 87 96 127 (by decide) t95 t87 t96 t127
  have p5551 : (f 31 → f 87 → f 95 → f 96 → False):= fun t31 t87 t95 t96 => upper 95 31 87 96 (by decide) t95 t31 t87 t96
  have p5552 : (f 79 → f 95 → f 96 → f 127 → False):= fun t79 t95 t96 t127 => upper 95 79 96 127 (by decide) t95 t79 t96 t127
  have p5557 : (f 91 → f 93 → f 95 → f 127 → False):= fun t91 t93 t95 t127 => upper 95 91 93 127 (by decide) t95 t91 t93 t127
  have p5560 : (f 87 → f 93 → f 95 → f 127 → False):= fun t87 t93 t95 t127 => upper 95 87 93 127 (by decide) t95 t87 t93 t127
  have p5566 : (f 87 → f 91 → f 95 → f 127 → False):= fun t87 t91 t95 t127 => upper 95 87 91 127 (by decide) t95 t87 t91 t127
  have p5571 : (f 79 → f 87 → f 95 → f 127 → False):= fun t79 t87 t95 t127 => upper 95 79 87 127 (by decide) t95 t79 t87 t127
  have p5575 : (¬f 31 → ¬f 79 → ¬f 87 → ¬f 91 → ¬f 93 → f 95 → ¬f 127 → False):= fun n31 n79 n87 n91 n93 n95 n127 => sideFive 30 14 22 26 28 62 31 (by decide +kernel) n95 n31 n79 n87 n91 n93 n127
  have p5582 : (f 95 → f 96 → f 127 → f 128 → False):= square 95 96 127 128 (by unfold near; decide)
  have p5587 : (f 32 → f 94 → f 95 → f 96 → False):= fun t32 t94 t95 t96 => upper 96 32 94 95 (by decide) t96 t32 t94 t95
  have p5618 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → f 96 → ¬f 128 → False):= fun n32 n80 n88 n92 n94 n96 n128 => sideFive 31 15 23 27 29 63 30 (by decide +kernel) n96 n32 n80 n88 n92 n94 n128
  have p5619 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 95 → f 96 → ¬f 128 → False):= fun n32 n80 n88 n92 n95 n96 n128 => sideFive 31 15 23 27 30 63 29 (by decide +kernel) n96 n32 n80 n88 n92 n95 n128
  have p5620 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False):= fun n32 n80 n88 n94 n95 n96 n128 => sideFive 31 15 23 29 30 63 27 (by decide +kernel) n96 n32 n80 n88 n94 n95 n128
  have p5622 : (¬f 32 → ¬f 88 → ¬f 92 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False):= fun n32 n88 n92 n94 n95 n96 n128 => sideFive 31 23 27 29 30 63 15 (by decide +kernel) n96 n32 n88 n92 n94 n95 n128
  have p5623 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → ¬f 95 → f 96 → False):= fun n32 n80 n88 n92 n94 n95 n96 => sideFive 31 15 23 27 29 30 63 (by decide +kernel) n96 n32 n80 n88 n92 n94 n95
  have p5624 : (¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False):= fun n80 n88 n92 n94 n95 n96 n128 => sideSix 31 15 23 27 29 30 63 (by decide +kernel) n96 n80 n88 n92 n94 n95 n128
  have p5637 : (f 97 → f 98 → False):= fun t97 t98 => upper 97 65 98 113 (by decide) t97 (alt 0 (by simp) (by decide)) t98 (alt 48 (by simp) (by decide))
  have p5647 : (f 97 → f 99 → False):= fun t97 t99 => upper 97 65 99 113 (by decide) t97 (alt 0 (by simp) (by decide)) t99 (alt 48 (by simp) (by decide))
  have p5653 : (f 97 → f 101 → False):= fun t97 t101 => upper 97 65 101 113 (by decide) t97 (alt 0 (by simp) (by decide)) t101 (alt 48 (by simp) (by decide))
  have p5656 : (f 97 → f 105 → False):= fun t97 t105 => upper 97 65 105 113 (by decide) t97 (alt 0 (by simp) (by decide)) t105 (alt 48 (by simp) (by decide))
  have p5659 : (f 33 → f 97 → False):= fun t33 t97 => upper 97 33 65 113 (by decide) t97 t33 (alt 0 (by simp) (by decide)) (alt 48 (by simp) (by decide))
  have p5810 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 108 → ¬f 116 → False):= fun n36 n68 n98 n99 n100 n108 n116 => sideFive 35 3 33 34 43 51 39 (by decide +kernel) n100 n36 n68 n98 n99 n108 n116
  have p5811 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 116 → False):= fun n36 n68 n98 n99 n100 n104 n116 => sideFive 35 3 33 34 39 51 43 (by decide +kernel) n100 n36 n68 n98 n99 n104 n116
  have p5812 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → False):= fun n36 n68 n98 n99 n100 n104 n108 => sideFive 35 3 33 34 39 43 51 (by decide +kernel) n100 n36 n68 n98 n99 n104 n108
  have p5814 : (¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False):= fun n68 n98 n99 n100 n104 n108 n116 => sideSix 35 3 33 34 39 43 51 (by decide +kernel) n100 n68 n98 n99 n104 n108 n116
  have p5817 : (f 100 → f 108 → f 116 → f 124 → False):= square 100 108 116 124 (by unfold near; decide)
  have p5904 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 118 → False):= fun n38 n70 n98 n101 n102 n104 n118 => sideFive 37 5 33 36 39 53 45 (by decide +kernel) n102 n38 n70 n98 n101 n104 n118
  have p5905 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → False):= fun n38 n70 n98 n101 n102 n104 n110 => sideFive 37 5 33 36 39 45 53 (by decide +kernel) n102 n38 n70 n98 n101 n104 n110
  have p5906 : (¬f 38 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False):= fun n38 n98 n101 n102 n104 n110 n118 => sideFive 37 33 36 39 45 53 5 (by decide +kernel) n102 n38 n98 n101 n104 n110 n118
  have p5910 : (f 102 → f 110 → f 118 → f 126 → False):= square 102 110 118 126 (by unfold near; decide)
  have p5946 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 111 → ¬f 119 → False):= fun n39 n71 n99 n101 n103 n111 n119 => sideFive 38 6 34 36 46 54 39 (by decide +kernel) n103 n39 n71 n99 n101 n111 n119
  have p5949 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 119 → False):= fun n39 n71 n99 n101 n103 n104 n119 => sideFive 38 6 34 36 39 54 46 (by decide +kernel) n103 n39 n71 n99 n101 n104 n119
  have p5950 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → False):= fun n39 n71 n99 n101 n103 n104 n111 => sideFive 38 6 34 36 39 46 54 (by decide +kernel) n103 n39 n71 n99 n101 n104 n111
  have p5951 : (¬f 39 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False):= fun n39 n99 n101 n103 n104 n111 n119 => sideFive 38 34 36 39 46 54 6 (by decide +kernel) n103 n39 n99 n101 n104 n111 n119
  have p5955 : (f 103 → f 111 → f 119 → f 127 → False):= square 103 111 119 127 (by unfold near; decide)
  have p5959 : (f 102 → f 103 → f 104 → False):= fun t102 t103 t104 => upper 104 72 102 103 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t103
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
  have p6084 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 122 → False):= fun n42 n74 n98 n105 n106 n108 n122 => sideFive 41 9 33 40 43 57 45 (by decide +kernel) n106 n42 n74 n98 n105 n108 n122
  have p6086 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → False):= fun n42 n74 n98 n105 n106 n108 n110 => sideFive 41 9 33 40 43 45 57 (by decide +kernel) n106 n42 n74 n98 n105 n108 n110
  have p6087 : (¬f 42 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → ¬f 122 → False):= fun n42 n98 n105 n106 n108 n110 n122 => sideFive 41 33 40 43 45 57 9 (by decide +kernel) n106 n42 n98 n105 n108 n110 n122
  have p6089 : (f 106 → f 108 → f 110 → f 112 → False):= square 106 108 110 112 (by unfold near; decide)
  have p6120 : (f 75 → f 107 → f 111 → f 123 → False):= fun t75 t107 t111 t123 => upper 107 75 111 123 (by decide) t107 t75 t111 t123
  have p6121 : (f 43 → f 107 → f 111 → f 123 → False):= fun t43 t107 t111 t123 => upper 107 43 111 123 (by decide) t107 t43 t111 t123
  have p6126 : (f 43 → f 75 → f 107 → f 123 → False):= fun t43 t75 t107 t123 => upper 107 43 75 123 (by decide) t107 t43 t75 t123
  have p6127 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 111 → ¬f 123 → False):= fun n43 n75 n99 n105 n107 n111 n123 => sideFive 42 10 34 40 46 58 43 (by decide +kernel) n107 n43 n75 n99 n105 n111 n123
  have p6129 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 123 → False):= fun n43 n75 n99 n105 n107 n108 n123 => sideFive 42 10 34 40 43 58 46 (by decide +kernel) n107 n43 n75 n99 n105 n108 n123
  have p6131 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → False):= fun n43 n75 n99 n105 n107 n108 n111 => sideFive 42 10 34 40 43 46 58 (by decide +kernel) n107 n43 n75 n99 n105 n108 n111
  have p6132 : (¬f 43 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → ¬f 123 → False):= fun n43 n99 n105 n107 n108 n111 n123 => sideFive 42 34 40 43 46 58 10 (by decide +kernel) n107 n43 n99 n105 n108 n111 n123
  have p6136 : (f 107 → f 111 → f 123 → f 127 → False):= square 107 111 123 127 (by unfold near; decide)
  have p6137 : (f 106 → f 107 → f 108 → f 112 → False):= fun t106 t107 t108 t112 => upper 108 106 107 112 (by decide) t108 t106 t107 t112
  have p6143 : (f 107 → f 108 → f 112 → f 124 → False):= fun t107 t108 t112 t124 => upper 108 107 112 124 (by decide) t108 t107 t112 t124
  have p6144 : (f 76 → f 107 → f 108 → f 112 → False):= fun t76 t107 t108 t112 => upper 108 76 107 112 (by decide) t108 t76 t107 t112
  have p6149 : (f 76 → f 107 → f 108 → f 124 → False):= fun t76 t107 t108 t124 => upper 108 76 107 124 (by decide) t108 t76 t107 t124
  have p6152 : (f 100 → f 106 → f 108 → f 112 → False):= fun t100 t106 t108 t112 => upper 108 100 106 112 (by decide) t108 t100 t106 t112
  have p6153 : (f 106 → f 108 → f 112 → f 124 → False):= fun t106 t108 t112 t124 => upper 108 106 112 124 (by decide) t108 t106 t112 t124
  have p6154 : (f 76 → f 106 → f 108 → f 112 → False):= fun t76 t106 t108 t112 => upper 108 76 106 112 (by decide) t108 t76 t106 t112
  have p6156 : (f 100 → f 106 → f 108 → f 124 → False):= fun t100 t106 t108 t124 => upper 108 100 106 124 (by decide) t108 t100 t106 t124
  have p6157 : (f 76 → f 100 → f 106 → f 108 → False):= fun t76 t100 t106 t108 => upper 108 76 100 106 (by decide) t108 t76 t100 t106
  have p6159 : (f 76 → f 106 → f 108 → f 124 → False):= fun t76 t106 t108 t124 => upper 108 76 106 124 (by decide) t108 t76 t106 t124
  have p6161 : (f 44 → f 76 → f 106 → f 108 → False):= fun t44 t76 t106 t108 => upper 108 44 76 106 (by decide) t108 t44 t76 t106
  have p6162 : (f 100 → f 108 → f 112 → f 124 → False):= fun t100 t108 t112 t124 => upper 108 100 112 124 (by decide) t108 t100 t112 t124
  have p6163 : (f 76 → f 100 → f 108 → f 112 → False):= fun t76 t100 t108 t112 => upper 108 76 100 112 (by decide) t108 t76 t100 t112
  have p6165 : (f 76 → f 108 → f 112 → f 124 → False):= fun t76 t108 t112 t124 => upper 108 76 112 124 (by decide) t108 t76 t112 t124
  have p6166 : (f 44 → f 108 → f 112 → f 124 → False):= fun t44 t108 t112 t124 => upper 108 44 112 124 (by decide) t108 t44 t112 t124
  have p6168 : (f 76 → f 100 → f 108 → f 124 → False):= fun t76 t100 t108 t124 => upper 108 76 100 124 (by decide) t108 t76 t100 t124
  have p6171 : (f 44 → f 76 → f 108 → f 124 → False):= fun t44 t76 t108 t124 => upper 108 44 76 124 (by decide) t108 t44 t76 t124
  have p6183 : (f 109 → f 110 → f 111 → False):= fun t109 t110 t111 => upper 109 77 110 111 (by decide) t109 (alt 12 (by simp) (by decide)) t110 t111
  have p6192 : (f 109 → f 110 → f 125 → False):= fun t109 t110 t125 => upper 109 77 110 125 (by decide) t109 (alt 12 (by simp) (by decide)) t110 t125
  have p6202 : (f 109 → f 111 → f 125 → False):= fun t109 t111 t125 => upper 109 77 111 125 (by decide) t109 (alt 12 (by simp) (by decide)) t111 t125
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
  have p6248 : (f 46 → f 110 → f 112 → f 126 → False):= fun t46 t110 t112 t126 => upper 110 46 112 126 (by decide) t110 t46 t112 t126
  have p6252 : (f 46 → f 102 → f 106 → f 110 → False):= fun t46 t102 t106 t110 => upper 110 46 102 106 (by decide) t110 t46 t102 t106
  have p6253 : (f 78 → f 106 → f 110 → f 126 → False):= fun t78 t106 t110 t126 => upper 110 78 106 126 (by decide) t110 t78 t106 t126
  have p6254 : (f 46 → f 106 → f 110 → f 126 → False):= fun t46 t106 t110 t126 => upper 110 46 106 126 (by decide) t110 t46 t106 t126
  have p6257 : (f 46 → f 102 → f 110 → f 126 → False):= fun t46 t102 t110 t126 => upper 110 46 102 126 (by decide) t110 t46 t102 t126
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
  have p6303 : (¬f 47 → ¬f 79 → ¬f 103 → ¬f 107 → ¬f 109 → f 111 → ¬f 127 → False):= fun n47 n79 n103 n107 n109 n111 n127 => sideFive 46 14 38 42 44 62 47 (by decide +kernel) n111 n47 n79 n103 n107 n109 n127
  have p6312 : (f 104 → f 110 → f 111 → f 112 → False):= fun t104 t110 t111 t112 => upper 112 104 110 111 (by decide) t112 t104 t110 t111
  have p6313 : (f 110 → f 111 → f 112 → f 128 → False):= fun t110 t111 t112 t128 => upper 112 110 111 128 (by decide) t112 t110 t111 t128
  have p6315 : (f 48 → f 110 → f 111 → f 112 → False):= fun t48 t110 t111 t112 => upper 112 48 110 111 (by decide) t112 t48 t110 t111
  have p6320 : (f 104 → f 111 → f 112 → f 128 → False):= fun t104 t111 t112 t128 => upper 112 104 111 128 (by decide) t112 t104 t111 t128
  have p6322 : (f 48 → f 104 → f 111 → f 112 → False):= fun t48 t104 t111 t112 => upper 112 48 104 111 (by decide) t112 t48 t104 t111
  have p6326 : (f 104 → f 108 → f 110 → f 112 → False):= fun t104 t108 t110 t112 => upper 112 104 108 110 (by decide) t112 t104 t108 t110
  have p6329 : (f 48 → f 108 → f 110 → f 112 → False):= fun t48 t108 t110 t112 => upper 112 48 108 110 (by decide) t112 t48 t108 t110
  have p6332 : (f 48 → f 104 → f 110 → f 112 → False):= fun t48 t104 t110 t112 => upper 112 48 104 110 (by decide) t112 t48 t104 t110
  have p6334 : (f 48 → f 110 → f 112 → f 128 → False):= fun t48 t110 t112 t128 => upper 112 48 110 128 (by decide) t112 t48 t110 t128
  have p6335 : (f 48 → f 80 → f 110 → f 112 → False):= fun t48 t80 t110 t112 => upper 112 48 80 110 (by decide) t112 t48 t80 t110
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
  have p6516 : (f 100 → f 116 → f 120 → f 124 → False):= fun t100 t116 t120 t124 => upper 116 100 120 124 (by decide) t116 t100 t120 t124
  have p6517 : (f 84 → f 116 → f 120 → f 124 → False):= fun t84 t116 t120 t124 => upper 116 84 120 124 (by decide) t116 t84 t120 t124
  have p6518 : (f 52 → f 116 → f 120 → f 124 → False):= fun t52 t116 t120 t124 => upper 116 52 120 124 (by decide) t116 t52 t120 t124
  have p6519 : (f 84 → f 100 → f 116 → f 120 → False):= fun t84 t100 t116 t120 => upper 116 84 100 120 (by decide) t116 t84 t100 t120
  have p6521 : (f 52 → f 84 → f 116 → f 120 → False):= fun t52 t84 t116 t120 => upper 116 52 84 120 (by decide) t116 t52 t84 t120
  have p6522 : (f 84 → f 100 → f 116 → f 124 → False):= fun t84 t100 t116 t124 => upper 116 84 100 124 (by decide) t116 t84 t100 t124
  have p6523 : (f 52 → f 100 → f 116 → f 124 → False):= fun t52 t100 t116 t124 => upper 116 52 100 124 (by decide) t116 t52 t100 t124
  have p6524 : (f 52 → f 84 → f 116 → f 124 → False):= fun t52 t84 t116 t124 => upper 116 52 84 124 (by decide) t116 t52 t84 t124
  have p6529 : (¬f 52 → ¬f 84 → ¬f 100 → ¬f 114 → ¬f 115 → f 116 → ¬f 120 → False):= fun n52 n84 n100 n114 n115 n116 n120 => sideFive 51 19 35 49 50 55 59 (by decide +kernel) n116 n52 n84 n100 n114 n115 n120
  have p6598 : (f 102 → f 118 → f 120 → f 126 → False):= fun t102 t118 t120 t126 => upper 118 102 120 126 (by decide) t118 t102 t120 t126
  have p6599 : (f 86 → f 118 → f 120 → f 126 → False):= fun t86 t118 t120 t126 => upper 118 86 120 126 (by decide) t118 t86 t120 t126
  have p6600 : (f 54 → f 118 → f 120 → f 126 → False):= fun t54 t118 t120 t126 => upper 118 54 120 126 (by decide) t118 t54 t120 t126
  have p6601 : (f 86 → f 102 → f 118 → f 120 → False):= fun t86 t102 t118 t120 => upper 118 86 102 120 (by decide) t118 t86 t102 t120
  have p6602 : (f 54 → f 102 → f 118 → f 120 → False):= fun t54 t102 t118 t120 => upper 118 54 102 120 (by decide) t118 t54 t102 t120
  have p6610 : (f 86 → f 102 → f 118 → f 126 → False):= fun t86 t102 t118 t126 => upper 118 86 102 126 (by decide) t118 t86 t102 t126
  have p6611 : (f 54 → f 102 → f 118 → f 126 → False):= fun t54 t102 t118 t126 => upper 118 54 102 126 (by decide) t118 t54 t102 t126
  have p6612 : (f 54 → f 86 → f 118 → f 126 → False):= fun t54 t86 t118 t126 => upper 118 54 86 126 (by decide) t118 t54 t86 t126
  have p6615 : (¬f 54 → ¬f 86 → ¬f 102 → ¬f 114 → ¬f 117 → f 118 → ¬f 126 → False):= fun n54 n86 n102 n114 n117 n118 n126 => sideFive 53 21 37 49 52 61 55 (by decide +kernel) n118 n54 n86 n102 n114 n117 n126
  have p6617 : (¬f 54 → ¬f 86 → ¬f 102 → ¬f 114 → ¬f 117 → f 118 → ¬f 120 → False):= fun n54 n86 n102 n114 n117 n118 n120 => sideFive 53 21 37 49 52 55 61 (by decide +kernel) n118 n54 n86 n102 n114 n117 n120
  have p6618 : (¬f 54 → ¬f 86 → ¬f 114 → ¬f 117 → f 118 → ¬f 120 → ¬f 126 → False):= fun n54 n86 n114 n117 n118 n120 n126 => sideFive 53 21 49 52 55 61 37 (by decide +kernel) n118 n54 n86 n114 n117 n120 n126
  have p6619 : (¬f 54 → ¬f 102 → ¬f 114 → ¬f 117 → f 118 → ¬f 120 → ¬f 126 → False):= fun n54 n102 n114 n117 n118 n120 n126 => sideFive 53 37 49 52 55 61 21 (by decide +kernel) n118 n54 n102 n114 n117 n120 n126
  have p6631 : (f 103 → f 119 → f 120 → f 127 → False):= fun t103 t119 t120 t127 => upper 119 103 120 127 (by decide) t119 t103 t120 t127
  have p6632 : (f 87 → f 119 → f 120 → f 127 → False):= fun t87 t119 t120 t127 => upper 119 87 120 127 (by decide) t119 t87 t120 t127
  have p6633 : (f 55 → f 119 → f 120 → f 127 → False):= fun t55 t119 t120 t127 => upper 119 55 120 127 (by decide) t119 t55 t120 t127
  have p6634 : (f 87 → f 103 → f 119 → f 120 → False):= fun t87 t103 t119 t120 => upper 119 87 103 120 (by decide) t119 t87 t103 t120
  have p6636 : (f 55 → f 87 → f 119 → f 120 → False):= fun t55 t87 t119 t120 => upper 119 55 87 120 (by decide) t119 t55 t87 t120
  have p6653 : (f 87 → f 103 → f 119 → f 127 → False):= fun t87 t103 t119 t127 => upper 119 87 103 127 (by decide) t119 t87 t103 t127
  have p6654 : (f 55 → f 103 → f 119 → f 127 → False):= fun t55 t103 t119 t127 => upper 119 55 103 127 (by decide) t119 t55 t103 t127
  have p6657 : (¬f 55 → ¬f 87 → ¬f 103 → ¬f 115 → ¬f 117 → f 119 → ¬f 127 → False):= fun n55 n87 n103 n115 n117 n119 n127 => sideFive 54 22 38 50 52 62 55 (by decide +kernel) n119 n55 n87 n103 n115 n117 n127
  have p6661 : (¬f 55 → ¬f 87 → ¬f 115 → ¬f 117 → f 119 → ¬f 120 → ¬f 127 → False):= fun n55 n87 n115 n117 n119 n120 n127 => sideFive 54 22 50 52 55 62 38 (by decide +kernel) n119 n55 n87 n115 n117 n120 n127
  have p6664 : (f 119 → f 120 → f 127 → f 128 → False):= square 119 120 127 128 (by unfold near; decide)
  have p6669 : (f 56 → f 118 → f 119 → f 120 → False):= fun t56 t118 t119 t120 => upper 120 56 118 119 (by decide) t120 t56 t118 t119
  have p6679 : (f 56 → f 88 → f 119 → f 120 → False):= fun t56 t88 t119 t120 => upper 120 56 88 119 (by decide) t120 t56 t88 t119
  have p6683 : (f 56 → f 116 → f 118 → f 120 → False):= fun t56 t116 t118 t120 => upper 120 56 116 118 (by decide) t120 t56 t116 t118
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
  have p6776 : (f 58 → f 90 → f 122 → f 124 → False):= fun t58 t90 t122 t124 => upper 122 58 90 124 (by decide) t122 t58 t90 t124
  have p6788 : (¬f 58 → ¬f 90 → ¬f 106 → ¬f 114 → ¬f 121 → f 122 → ¬f 126 → False):= fun n58 n90 n106 n114 n121 n122 n126 => sideFive 57 25 41 49 56 61 59 (by decide +kernel) n122 n58 n90 n106 n114 n121 n126
  have p6801 : (f 107 → f 123 → f 124 → f 127 → False):= fun t107 t123 t124 t127 => upper 123 107 124 127 (by decide) t123 t107 t124 t127
  have p6802 : (f 91 → f 123 → f 124 → f 127 → False):= fun t91 t123 t124 t127 => upper 123 91 124 127 (by decide) t123 t91 t124 t127
  have p6803 : (f 59 → f 123 → f 124 → f 127 → False):= fun t59 t123 t124 t127 => upper 123 59 124 127 (by decide) t123 t59 t124 t127
  have p6807 : (f 91 → f 107 → f 123 → f 124 → False):= fun t91 t107 t123 t124 => upper 123 91 107 124 (by decide) t123 t91 t107 t124
  have p6808 : (f 59 → f 107 → f 123 → f 124 → False):= fun t59 t107 t123 t124 => upper 123 59 107 124 (by decide) t123 t59 t107 t124
  have p6809 : (f 59 → f 91 → f 123 → f 124 → False):= fun t59 t91 t123 t124 => upper 123 59 91 124 (by decide) t123 t59 t91 t124
  have p6830 : (¬f 59 → ¬f 91 → ¬f 107 → ¬f 115 → ¬f 121 → f 123 → ¬f 127 → False):= fun n59 n91 n107 n115 n121 n123 n127 => sideFive 58 26 42 50 56 62 59 (by decide +kernel) n123 n59 n91 n107 n115 n121 n127
  have p6838 : (f 122 → f 123 → f 124 → f 128 → False):= fun t122 t123 t124 t128 => upper 124 122 123 128 (by decide) t124 t122 t123 t128
  have p6841 : (f 92 → f 122 → f 123 → f 124 → False):= fun t92 t122 t123 t124 => upper 124 92 122 123 (by decide) t124 t92 t122 t123
  have p6843 : (f 116 → f 123 → f 124 → f 128 → False):= fun t116 t123 t124 t128 => upper 124 116 123 128 (by decide) t124 t116 t123 t128
  have p6851 : (f 60 → f 108 → f 123 → f 124 → False):= fun t60 t108 t123 t124 => upper 124 60 108 123 (by decide) t124 t60 t108 t123
  have p6853 : (f 116 → f 122 → f 124 → f 128 → False):= fun t116 t122 t124 t128 => upper 124 116 122 128 (by decide) t124 t116 t122 t128
  have p6856 : (f 60 → f 122 → f 124 → f 128 → False):= fun t60 t122 t124 t128 => upper 124 60 122 128 (by decide) t124 t60 t122 t128
  have p6859 : (f 60 → f 116 → f 122 → f 124 → False):= fun t60 t116 t122 t124 => upper 124 60 116 122 (by decide) t124 t60 t116 t122
  have p6873 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n116 n122 n124 n128 => sideFive 59 27 43 51 57 63 58 (by decide +kernel) n124 n60 n92 n108 n116 n122 n128
  have p6874 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n116 n123 n124 n128 => sideFive 59 27 43 51 58 63 57 (by decide +kernel) n124 n60 n92 n108 n116 n123 n128
  have p6875 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → False):= fun n60 n92 n108 n116 n122 n123 n124 => sideFive 59 27 43 51 57 58 63 (by decide +kernel) n124 n60 n92 n108 n116 n122 n123
  have p6876 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n122 n123 n124 n128 => sideFive 59 27 43 57 58 63 51 (by decide +kernel) n124 n60 n92 n108 n122 n123 n128
  have p6877 : (¬f 60 → ¬f 92 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n116 n122 n123 n124 n128 => sideFive 59 27 51 57 58 63 43 (by decide +kernel) n124 n60 n92 n116 n122 n123 n128
  have p6878 : (¬f 60 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n108 n116 n122 n123 n124 n128 => sideFive 59 43 51 57 58 63 27 (by decide +kernel) n124 n60 n108 n116 n122 n123 n128
  have p6879 : (¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n92 n108 n116 n122 n123 n124 n128 => sideSix 59 27 43 51 57 58 63 (by decide +kernel) n124 n92 n108 n116 n122 n123 n128
  have p6882 : (f 109 → f 125 → f 126 → f 127 → False):= fun t109 t125 t126 t127 => upper 125 109 126 127 (by decide) t125 t109 t126 t127
  have p6883 : (f 93 → f 125 → f 126 → f 127 → False):= fun t93 t125 t126 t127 => upper 125 93 126 127 (by decide) t125 t93 t126 t127
  have p6904 : (f 61 → f 93 → f 125 → f 127 → False):= fun t61 t93 t125 t127 => upper 125 61 93 127 (by decide) t125 t61 t93 t127
  have p6929 : (f 110 → f 122 → f 125 → f 126 → False):= fun t110 t122 t125 t126 => upper 126 110 122 125 (by decide) t126 t110 t122 t125
  have p6935 : (f 94 → f 110 → f 125 → f 126 → False):= fun t94 t110 t125 t126 => upper 126 94 110 125 (by decide) t126 t94 t110 t125
  have p6948 : (f 110 → f 118 → f 122 → f 126 → False):= fun t110 t118 t122 t126 => upper 126 110 118 122 (by decide) t126 t110 t118 t122
  have p6949 : (f 94 → f 118 → f 122 → f 126 → False):= fun t94 t118 t122 t126 => upper 126 94 118 122 (by decide) t126 t94 t118 t122
  have p6952 : (f 62 → f 110 → f 122 → f 126 → False):= fun t62 t110 t122 t126 => upper 126 62 110 122 (by decide) t126 t62 t110 t122
  have p6958 : (¬f 62 → ¬f 94 → ¬f 110 → ¬f 118 → ¬f 122 → f 126 → ¬f 128 → False):= fun n62 n94 n110 n118 n122 n126 n128 => sideFive 61 29 45 53 57 63 60 (by decide +kernel) n126 n62 n94 n110 n118 n122 n128
  have p6962 : (¬f 62 → ¬f 94 → ¬f 118 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False):= fun n62 n94 n118 n122 n125 n126 n128 => sideFive 61 29 53 57 60 63 45 (by decide +kernel) n126 n62 n94 n118 n122 n125 n128
  have p6963 : (¬f 62 → ¬f 110 → ¬f 118 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False):= fun n62 n110 n118 n122 n125 n126 n128 => sideFive 61 45 53 57 60 63 29 (by decide +kernel) n126 n62 n110 n118 n122 n125 n128
  have p6990 : (f 111 → f 119 → f 123 → f 127 → False):= fun t111 t119 t123 t127 => upper 127 111 119 123 (by decide) t127 t111 t119 t123
  have p6991 : (f 95 → f 119 → f 123 → f 127 → False):= fun t95 t119 t123 t127 => upper 127 95 119 123 (by decide) t127 t95 t119 t123
  have p6994 : (f 63 → f 111 → f 123 → f 127 → False):= fun t63 t111 t123 t127 => upper 127 63 111 123 (by decide) t127 t63 t111 t123
  have p7001 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 119 → ¬f 123 → f 127 → ¬f 128 → False):= fun n63 n95 n111 n119 n123 n127 n128 => sideFive 62 30 46 54 58 63 60 (by decide +kernel) n127 n63 n95 n111 n119 n123 n128
  have p7002 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 119 → ¬f 125 → f 127 → ¬f 128 → False):= fun n63 n95 n111 n119 n125 n127 n128 => sideFive 62 30 46 54 60 63 58 (by decide +kernel) n127 n63 n95 n111 n119 n125 n128
  have p7004 : (¬f 63 → ¬f 95 → ¬f 119 → ¬f 123 → ¬f 125 → f 127 → ¬f 128 → False):= fun n63 n95 n119 n123 n125 n127 n128 => sideFive 62 30 54 58 60 63 46 (by decide +kernel) n127 n63 n95 n119 n123 n125 n128
  have p7008 : (f 120 → f 126 → f 127 → f 128 → False):= fun t120 t126 t127 t128 => upper 128 120 126 127 (by decide) t128 t120 t126 t127
  have p7010 : (f 96 → f 126 → f 127 → f 128 → False):= fun t96 t126 t127 t128 => upper 128 96 126 127 (by decide) t128 t96 t126 t127
  have p7012 : (f 120 → f 124 → f 127 → f 128 → False):= fun t120 t124 t127 t128 => upper 128 120 124 127 (by decide) t128 t120 t124 t127
  have p7013 : (f 112 → f 124 → f 127 → f 128 → False):= fun t112 t124 t127 t128 => upper 128 112 124 127 (by decide) t128 t112 t124 t127
  have p7014 : (f 96 → f 124 → f 127 → f 128 → False):= fun t96 t124 t127 t128 => upper 128 96 124 127 (by decide) t128 t96 t124 t127
  have p7015 : (f 64 → f 124 → f 127 → f 128 → False):= fun t64 t124 t127 t128 => upper 128 64 124 127 (by decide) t128 t64 t124 t127
  have p7016 : (f 112 → f 120 → f 127 → f 128 → False):= fun t112 t120 t127 t128 => upper 128 112 120 127 (by decide) t128 t112 t120 t127
  have p7017 : (f 96 → f 120 → f 127 → f 128 → False):= fun t96 t120 t127 t128 => upper 128 96 120 127 (by decide) t128 t96 t120 t127
  have p7019 : (f 96 → f 112 → f 127 → f 128 → False):= fun t96 t112 t127 t128 => upper 128 96 112 127 (by decide) t128 t96 t112 t127
  have p7022 : (f 120 → f 124 → f 126 → f 128 → False):= fun t120 t124 t126 t128 => upper 128 120 124 126 (by decide) t128 t120 t124 t126
  have p7023 : (f 112 → f 124 → f 126 → f 128 → False):= fun t112 t124 t126 t128 => upper 128 112 124 126 (by decide) t128 t112 t124 t126
  have p7026 : (f 112 → f 120 → f 126 → f 128 → False):= fun t112 t120 t126 t128 => upper 128 112 120 126 (by decide) t128 t112 t120 t126
  have p7027 : (f 96 → f 120 → f 126 → f 128 → False):= fun t96 t120 t126 t128 => upper 128 96 120 126 (by decide) t128 t96 t120 t126
  have p7029 : (f 96 → f 112 → f 126 → f 128 → False):= fun t96 t112 t126 t128 => upper 128 96 112 126 (by decide) t128 t96 t112 t126
  have p7032 : (f 112 → f 120 → f 124 → f 128 → False):= fun t112 t120 t124 t128 => upper 128 112 120 124 (by decide) t128 t112 t120 t124
  have p7033 : (f 96 → f 120 → f 124 → f 128 → False):= fun t96 t120 t124 t128 => upper 128 96 120 124 (by decide) t128 t96 t120 t124
  have p7034 : (f 64 → f 120 → f 124 → f 128 → False):= fun t64 t120 t124 t128 => upper 128 64 120 124 (by decide) t128 t64 t120 t124
  have p7035 : (f 96 → f 112 → f 124 → f 128 → False):= fun t96 t112 t124 t128 => upper 128 96 112 124 (by decide) t128 t96 t112 t124
  have p7036 : (f 64 → f 112 → f 124 → f 128 → False):= fun t64 t112 t124 t128 => upper 128 64 112 124 (by decide) t128 t64 t112 t124
  have p7038 : (f 96 → f 112 → f 120 → f 128 → False):= fun t96 t112 t120 t128 => upper 128 96 112 120 (by decide) t128 t96 t112 t120
  have p7039 : (f 64 → f 112 → f 120 → f 128 → False):= fun t64 t112 t120 t128 => upper 128 64 112 120 (by decide) t128 t64 t112 t120
  have p7618 : (f 10 → f 32 → f 43 → f 74 → f 96 → f 107 → False):= triple 9 31 42 (by decide +kernel)
  have p7622 : (f 10 → f 32 → f 48 → f 74 → f 96 → f 112 → False):= triple 9 31 47 (by decide +kernel)
  have p7727 : (f 10 → f 38 → f 48 → f 74 → f 102 → f 112 → False):= triple 9 37 47 (by decide +kernel)
  have p7847 : (f 10 → f 48 → f 56 → f 74 → f 112 → f 120 → False):= triple 9 47 55 (by decide +kernel)
  have p7850 : (f 10 → f 48 → f 60 → f 74 → f 112 → f 124 → False):= triple 9 47 59 (by decide +kernel)
  have p7884 : (f 10 → f 56 → f 60 → f 74 → f 120 → f 124 → False):= triple 9 55 59 (by decide +kernel)
  have p8325 : (f 11 → f 32 → f 48 → f 75 → f 96 → f 112 → False):= triple 10 31 47 (by decide +kernel)
  have p8693 : (f 12 → f 20 → f 32 → f 76 → f 84 → f 96 → False):= triple 11 19 31 (by decide +kernel)
  have p8994 : (f 12 → f 32 → f 55 → f 76 → f 96 → f 119 → False):= triple 11 31 54 (by decide +kernel)
  have p8995 : (f 12 → f 32 → f 56 → f 76 → f 96 → f 120 → False):= triple 11 31 55 (by decide +kernel)
  have p8998 : (f 12 → f 32 → f 60 → f 76 → f 96 → f 124 → False):= triple 11 31 59 (by decide +kernel)
  have p9216 : (f 12 → f 48 → f 56 → f 76 → f 112 → f 120 → False):= triple 11 47 55 (by decide +kernel)
  have p9253 : (f 12 → f 56 → f 60 → f 76 → f 120 → f 124 → False):= triple 11 55 59 (by decide +kernel)
  have p9846 : (f 18 → f 48 → f 56 → f 82 → f 112 → f 120 → False):= triple 17 47 55 (by decide +kernel)
  have p10772 : (f 20 → f 32 → f 42 → f 84 → f 96 → f 106 → False):= triple 19 31 41 (by decide +kernel)
  have p10777 : (f 20 → f 32 → f 48 → f 84 → f 96 → f 112 → False):= triple 19 31 47 (by decide +kernel)
  have p10933 : (f 20 → f 42 → f 48 → f 84 → f 106 → f 112 → False):= triple 19 41 47 (by decide +kernel)
  have p12266 : (f 23 → f 32 → f 48 → f 87 → f 96 → f 112 → False):= triple 22 31 47 (by decide +kernel)
  have p13485 : (f 27 → f 32 → f 48 → f 91 → f 96 → f 112 → False):= triple 26 31 47 (by decide +kernel)
  have p13492 : (f 27 → f 32 → f 60 → f 91 → f 96 → f 124 → False):= triple 26 31 59 (by decide +kernel)
  have p14161 : (f 30 → f 32 → f 48 → f 94 → f 96 → f 112 → False):= triple 29 31 47 (by decide +kernel)
  have p14168 : (f 30 → f 32 → f 60 → f 94 → f 96 → f 124 → False):= triple 29 31 59 (by decide +kernel)
  have p14389 : (f 30 → f 48 → f 60 → f 94 → f 112 → f 124 → False):= triple 29 47 59 (by decide +kernel)
  have p14686 : (f 31 → f 48 → f 56 → f 95 → f 112 → f 120 → False):= triple 30 47 55 (by decide +kernel)
  have p14803 : (f 32 → f 36 → f 48 → f 96 → f 100 → f 112 → False):= triple 31 35 47 (by decide +kernel)
  have p14893 : (f 32 → f 42 → f 48 → f 96 → f 106 → f 112 → False):= triple 31 41 47 (by decide +kernel)
  have p14900 : (f 32 → f 42 → f 60 → f 96 → f 106 → f 124 → False):= triple 31 41 59 (by decide +kernel)
  have p14902 : (f 32 → f 42 → f 62 → f 96 → f 106 → f 126 → False):= triple 31 41 61 (by decide +kernel)
  have p14908 : (f 32 → f 43 → f 48 → f 96 → f 107 → f 112 → False):= triple 31 42 47 (by decide +kernel)
  have p14939 : (f 32 → f 46 → f 56 → f 96 → f 110 → f 120 → False):= triple 31 45 55 (by decide +kernel)
  have p14942 : (f 32 → f 46 → f 60 → f 96 → f 110 → f 124 → False):= triple 31 45 59 (by decide +kernel)
  have p14947 : (f 32 → f 47 → f 48 → f 96 → f 111 → f 112 → False):= triple 31 46 47 (by decide +kernel)
  have p14954 : (f 32 → f 47 → f 60 → f 96 → f 111 → f 124 → False):= triple 31 46 59 (by decide +kernel)
  have p14959 : (f 32 → f 48 → f 52 → f 96 → f 112 → f 116 → False):= triple 31 47 51 (by decide +kernel)
  have p14961 : (f 32 → f 48 → f 55 → f 96 → f 112 → f 119 → False):= triple 31 47 54 (by decide +kernel)
  have p14962 : (f 32 → f 48 → f 56 → f 96 → f 112 → f 120 → False):= triple 31 47 55 (by decide +kernel)
  have p14964 : (f 32 → f 48 → f 59 → f 96 → f 112 → f 123 → False):= triple 31 47 58 (by decide +kernel)
  have p14965 : (f 32 → f 48 → f 60 → f 96 → f 112 → f 124 → False):= triple 31 47 59 (by decide +kernel)
  have p14966 : (f 32 → f 48 → f 61 → f 96 → f 112 → f 125 → False):= triple 31 47 60 (by decide +kernel)
  have p14968 : (f 32 → f 48 → f 63 → f 96 → f 112 → f 127 → False):= triple 31 47 62 (by decide +kernel)
  have p14999 : (f 32 → f 56 → f 60 → f 96 → f 120 → f 124 → False):= triple 31 55 59 (by decide +kernel)
  have p16017 : (f 38 → f 48 → f 56 → f 102 → f 112 → f 120 → False):= triple 37 47 55 (by decide +kernel)
  have p16426 : (f 42 → f 48 → f 56 → f 106 → f 112 → f 120 → False):= triple 41 47 55 (by decide +kernel)
  have p16429 : (f 42 → f 48 → f 60 → f 106 → f 112 → f 124 → False):= triple 41 47 59 (by decide +kernel)
  have p16463 : (f 42 → f 56 → f 60 → f 106 → f 120 → f 124 → False):= triple 41 55 59 (by decide +kernel)
  have p16766 : (f 47 → f 48 → f 56 → f 111 → f 112 → f 120 → False):= triple 46 47 55 (by decide +kernel)
  have p16843 : (f 48 → f 54 → f 60 → f 112 → f 118 → f 124 → False):= triple 47 53 59 (by decide +kernel)
  have p16851 : (f 48 → f 55 → f 60 → f 112 → f 119 → f 124 → False):= triple 47 54 59 (by decide +kernel)
  have p16856 : (f 48 → f 56 → f 58 → f 112 → f 120 → f 122 → False):= triple 47 55 57 (by decide +kernel)
  have p16857 : (f 48 → f 56 → f 59 → f 112 → f 120 → f 123 → False):= triple 47 55 58 (by decide +kernel)
  have p16858 : (f 48 → f 56 → f 60 → f 112 → f 120 → f 124 → False):= triple 47 55 59 (by decide +kernel)
  have p17006 : (f 56 → f 60 → f 63 → f 120 → f 124 → f 127 → False):= triple 55 59 62 (by decide +kernel)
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
  have p17242 : (¬f 22 → ¬f 38 → ¬f 86 → ¬f 102 → False):= pair 21 37 (by decide +kernel)
  have p17247 : (¬f 22 → ¬f 56 → ¬f 86 → ¬f 120 → False):= pair 21 55 (by decide +kernel)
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
  have p17324 : (¬f 63 → f 97 → ¬f 127 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 62 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 62 (by decide) lo hi)
  have p17335 : (¬f 38 → ¬f 42 → ¬f 102 → ¬f 106 → False):= pair 37 41 (by decide +kernel)
  have p17338 : (¬f 38 → ¬f 56 → ¬f 102 → ¬f 120 → False):= pair 37 55 (by decide +kernel)
  have p17340 : (¬f 38 → ¬f 62 → ¬f 102 → ¬f 126 → False):= pair 37 61 (by decide +kernel)
  have p17343 : (¬f 39 → ¬f 43 → ¬f 103 → ¬f 107 → False):= pair 38 42 (by decide +kernel)
  have p18043 : (¬f 2 → ¬f 66 → ¬(1 ∉ w) → False):= fun a b n => n (absent 1 (by decide) a b)
  have p18045 : (1 ∉ w) → ¬c 1 1 → False:= fun u h => h (advance 0 0 (by decide) u (Nat.zero_le _))
  have p18064 : (¬f 3 → ¬f 67 → ¬(2 ∉ w) → False):= fun a b n => n (absent 2 (by decide) a b)
  have p18065 : (c 1 1 → ¬c 2 1 → False):= fun u h => h (stay 1 1 (by decide) u)
  have p18066 : (2 ∉ w) → ¬c 2 1 → False:= fun u h => h (advance 1 0 (by decide) u (Nat.zero_le _))
  have p18085 : (¬f 5 → ¬f 69 → ¬(4 ∉ w) → False):= fun a b n => n (absent 4 (by decide) a b)
  have p18089 : ((4 ∉ w) → c 2 1 → ¬c 3 2 → False):= fun m u h => h (advance 2 1 (by decide) m u)
  have p18109 : (c 3 2 → ¬c 4 2 → False):= fun u h => h (stay 3 2 (by decide) u)
  have p18127 : (¬f 9 → ¬f 73 → ¬(8 ∉ w) → False):= fun a b n => n (absent 8 (by decide) a b)
  have p18133 : ((8 ∉ w) → c 4 2 → ¬c 5 3 → False):= fun m u h => h (advance 4 2 (by decide) m u)
  have p18153 : (c 5 3 → ¬c 6 3 → False):= fun u h => h (stay 5 3 (by decide) u)
  have p18169 : (¬f 14 → ¬f 78 → ¬(13 ∉ w) → False):= fun a b n => n (absent 13 (by decide) a b)
  have p18174 : (c 6 3 → ¬c 7 3 → False):= fun u h => h (stay 6 3 (by decide) u)
  have p18177 : ((13 ∉ w) → c 6 3 → ¬c 7 4 → False):= fun m u h => h (advance 6 3 (by decide) m u)
  have p18190 : (¬f 15 → ¬f 79 → ¬(14 ∉ w) → False):= fun a b n => n (absent 14 (by decide) a b)
  have p18198 : ((14 ∉ w) → c 7 3 → ¬c 8 4 → False):= fun m u h => h (advance 7 3 (by decide) m u)
  have p18200 : ((14 ∉ w) → c 7 4 → ¬c 8 5 → False):= fun m u h => h (advance 7 4 (by decide) m u)
  have p18211 : (¬f 17 → ¬f 81 → ¬(16 ∉ w) → False):= fun a b n => n (absent 16 (by decide) a b)
  have p18221 : ((16 ∉ w) → c 8 4 → ¬c 9 5 → False):= fun m u h => h (advance 8 4 (by decide) m u)
  have p18223 : ((16 ∉ w) → c 8 5 → ¬c 9 6 → False):= fun m u h => h (advance 8 5 (by decide) m u)
  have p18241 : (c 9 5 → ¬c 10 5 → False):= fun u h => h (stay 9 5 (by decide) u)
  have p18243 : (c 9 6 → ¬c 10 6 → False):= fun u h => h (stay 9 6 (by decide) u)
  have p18262 : (c 10 5 → ¬c 11 5 → False):= fun u h => h (stay 10 5 (by decide) u)
  have p18264 : (c 10 6 → ¬c 11 6 → False):= fun u h => h (stay 10 6 (by decide) u)
  have p18283 : (c 11 5 → ¬c 12 5 → False):= fun u h => h (stay 11 5 (by decide) u)
  have p18285 : (c 11 6 → ¬c 12 6 → False):= fun u h => h (stay 11 6 (by decide) u)
  have p18304 : (c 12 5 → ¬c 13 5 → False):= fun u h => h (stay 12 5 (by decide) u)
  have p18306 : (c 12 6 → ¬c 13 6 → False):= fun u h => h (stay 12 6 (by decide) u)
  have p18325 : (c 13 5 → ¬c 14 5 → False):= fun u h => h (stay 13 5 (by decide) u)
  have p18327 : (c 13 6 → ¬c 14 6 → False):= fun u h => h (stay 13 6 (by decide) u)
  have p18337 : (¬f 29 → ¬f 93 → ¬(28 ∉ w) → False):= fun a b n => n (absent 28 (by decide) a b)
  have p18348 : (c 14 6 → ¬c 15 6 → False):= fun u h => h (stay 14 6 (by decide) u)
  have p18349 : ((28 ∉ w) → c 14 5 → ¬c 15 6 → False):= fun m u h => h (advance 14 5 (by decide) m u)
  have p18369 : (c 15 6 → ¬c 16 6 → False):= fun u h => h (stay 15 6 (by decide) u)
  have p18390 : (c 16 6 → ¬c 17 6 → False):= fun u h => h (stay 16 6 (by decide) u)
  have p18411 : (c 17 6 → ¬c 18 6 → False):= fun u h => h (stay 17 6 (by decide) u)
  have p18432 : (c 18 6 → ¬c 19 6 → False):= fun u h => h (stay 18 6 (by decide) u)
  have p18453 : (c 19 6 → ¬c 20 6 → False):= fun u h => h (stay 19 6 (by decide) u)
  have p18474 : (c 20 6 → ¬c 21 6 → False):= fun u h => h (stay 20 6 (by decide) u)
  have p18495 : (c 21 6 → ¬c 22 6 → False):= fun u h => h (stay 21 6 (by decide) u)
  have p18505 : (¬f 45 → ¬f 109 → ¬(44 ∉ w) → False):= fun a b n => n (absent 44 (by decide) a b)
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
  have p589744 : (f 4 → f 97 → f 112 → f 124 → False):= by
    intro h4 h97 h112 h124
    have h68 : ¬f 68:= fun tmp => p232 h4 tmp
    have h7 : ¬f 7:= fun tmp => p416 h4 tmp
    have h6 : ¬f 6:= fun tmp => p426 h4 tmp
    have h16 : ¬f 16:= fun tmp => p435 h4 tmp
    have h24 : ¬f 24:= fun tmp => p437 h4 tmp
    have h40 : ¬f 40:= fun tmp => p438 h4 tmp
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
    have v8360:= L2 F 5 7 p13
    have v197:= L3 F 4 6 258 (fun u0 u1 u2 => p50 u0 u1 h5 h9 h17 h33 u2)
    have v1654:= L2 F 5 69 (fun u0 u1 => p75 u0 h4 u1)
    have v111:= L2 F 7 73 (fun u0 u1 => p194 u0 h4 u1)
    have v126:= L2 F 5 73 (fun u0 u1 => p204 u0 h4 u1)
    have v603:= L2 F 25 41 (fun u0 u1 => p212 h4 u0 u1)
    have v58:= L2 F 25 73 (fun u0 u1 => p213 h4 u0 u1)
    have v63:= L2 F 41 73 (fun u0 u1 => p215 h4 u0 u1)
    have v9106:= L4 F 21 25 29 53 p536
    have v6042:= L4 F 21 25 53 149 p543
    have v1037:= L4 F 21 29 85 149 p550
    have v201:= L4 F 21 53 85 149 p554
    have v1218:= L4 F 21 25 149 153 p565
    have v8030:= L4 F 23 25 55 87 p588
    have v2274:= L4 F 23 55 87 151 p610
    have v3424:= L7 F 6 23 24 30 54 150 278 (fun u0 u1 u2 u3 u4 u5 u6 => p616 u0 h9 u1 u2 u3 u4 u5 u6)
    have v7959:= L4 F 23 25 151 153 p621
    have v7953:= L2 F 259 279 p628
    have v5190:= L4 F 25 57 89 153 p667
    have v398:= L5 F 28 30 58 90 282 (fun u0 u1 u2 u3 u4 => p727 h5 h9 u0 u1 u2 u3 u4)
    have v701:= L2 F 29 157 p731
    have v957:= L2 F 31 159 p734
    have v630:= L2 F 59 187 p736
    have v8891:= L2 F 91 219 p737
    have v672:= L2 F 259 283 p738
    have v8809:= L3 F 21 29 61 p750
    have v695:= L6 F 20 29 60 92 156 284 (fun u0 u1 u2 u3 u4 u5 => p779 h6 u0 u1 h16 u2 u3 u4 u5)
    have v7950:= L6 F 22 31 62 94 158 286 (fun u0 u1 u2 u3 u4 u5 => p834 h7 u0 u1 h16 u2 u3 u4 u5)
    have v204:= L4 F 37 41 45 53 p985
    have v8327:= L4 F 37 41 53 165 p991
    have v825:= L4 F 37 45 53 165 p997
    have v8035:= L7 F 4 37 40 52 100 164 292 (fun u0 u1 u2 u3 u4 u5 u6 => p1007 u0 h17 u1 u2 u3 u4 u5 u6)
    have v8125:= L2 F 259 293 p1022
    have v560:= L4 F 39 41 47 55 p1035
    have v3246:= L4 F 39 41 55 167 p1041
    have v747:= L4 F 39 47 55 167 p1057
    have v265:= L6 F 36 45 60 108 172 300 (fun u0 u1 u2 u3 u4 u5 => p1245 h6 u0 u1 h24 u2 u3 u4 u5)
    have v355:= L6 F 38 47 62 110 174 302 (fun u0 u1 u2 u3 u4 u5 => p1304 h7 u0 u1 h24 u2 u3 u4 u5)
    have v3119:= L4 F 51 53 55 57 p1425
    have v162:= L8 F 20 36 53 56 60 116 180 308 p1482
    have v3086:= L8 F 20 36 50 53 60 116 180 308 p1483
    have v675:= L8 F 20 50 53 56 60 116 180 308 p1485
    have v2608:= L4 F 23 51 55 63 p1523
    have v2610:= L4 F 51 55 63 119 p1524
    have v1675:= L4 F 51 55 63 183 p1525
    have v403:= L8 F 22 38 55 56 62 118 182 310 p1543
    have v3144:= L4 F 55 57 63 65 p1549
    have v101:= L4 F 53 55 57 65 p1568
    have v410:= L4 F 41 53 55 57 p1569
    have v1960:= L4 F 53 55 57 185 p1572
    have v660:= L4 F 41 55 57 65 p1573
    have v908:= L4 F 25 55 57 65 p1574
    have v307:= L4 F 55 57 65 121 p1575
    have v4360:= L4 F 41 55 57 121 p1578
    have v272:= L4 F 41 53 57 65 p1583
    have v338:= L4 F 25 53 57 65 p1584
    have v308:= L4 F 53 57 65 121 p1585
    have v4358:= L4 F 41 53 57 121 p1588
    have v796:= L4 F 41 57 65 121 p1594
    have v1942:= L8 F 24 40 52 54 57 120 184 312 p1605
    have v7954:= L2 F 259 313 p1613
    have v8806:= L3 F 59 61 63 p1628
    have v6850:= L4 F 45 59 61 65 p1689
    have v516:= L4 F 45 53 61 65 p1703
    have v29:= L4 F 53 61 65 125 p1705
    have v8534:= L4 F 53 61 65 189 p1706
    have v6848:= L4 F 29 45 61 65 p1707
    have v416:= L4 F 45 61 65 125 p1708
    have v478:= L4 F 29 61 65 125 p1710
    have v692:= L4 F 45 53 61 125 p1714
    have v693:= L4 F 53 61 125 189 p1718
    have v7249:= L4 F 45 61 125 189 p1721
    have v8805:= L8 F 28 44 52 58 61 124 188 316 p1724
    have v8142:= L4 F 61 65 125 129 p1730
    have v369:= L4 F 61 65 189 193 p1731
    have v7955:= L2 F 259 317 p1733
    have v1685:= L4 F 55 59 63 65 p1747
    have v6863:= L4 F 47 59 63 65 p1748
    have v702:= L4 F 59 63 65 127 p1750
    have v295:= L4 F 47 55 63 65 p1752
    have v1687:= L4 F 31 55 63 65 p1753
    have v41:= L4 F 55 63 65 127 p1754
    have v896:= L4 F 31 47 63 65 p1756
    have v182:= L4 F 47 63 65 127 p1757
    have v413:= L4 F 31 63 65 127 p1759
    have v801:= L4 F 47 55 63 127 p1773
    have v1755:= L4 F 55 63 127 191 p1777
    have v3051:= L4 F 47 63 127 191 p1780
    have v86:= L6 F 56 60 65 128 192 320 (fun u0 u1 u2 u3 u4 u5 => p1842 h16 h24 u0 u1 u2 u3 u4 u5)
    have v177:= L6 F 56 62 65 128 192 320 (fun u0 u1 u2 u3 u4 u5 => p1843 h16 h24 u0 u1 u2 u3 u4 u5)
    have v222:= L6 F 60 62 65 128 192 320 (fun u0 u1 u2 u3 u4 u5 => p1844 h16 h24 u0 u1 u2 u3 u4 u5)
    have v291:= L7 F 56 60 62 65 128 192 320 (fun u0 u1 u2 u3 u4 u5 u6 => p1845 h16 u0 u1 u2 u3 u4 u5 u6)
    have v543:= L7 F 56 60 62 65 128 192 320 (fun u0 u1 u2 u3 u4 u5 u6 => p1846 h24 u0 u1 u2 u3 u4 u5 u6)
    have v8143:= L6 F 56 60 62 65 192 320 (fun u0 u1 u2 u3 u4 u5 => p1847 h16 h24 u0 u1 u2 u3 u4 u5)
    have v179:= L6 F 56 60 62 65 128 320 (fun u0 u1 u2 u3 u4 u5 => p1848 h16 h24 u0 u1 u2 u3 u4 u5)
    have v763:= L2 F 301 321 p1860
    have v248:= L2 F 309 321 p1862
    have v502:= L2 F 311 321 p1863
    have v70:= L4 F 69 73 77 85 p1953
    have v752:= L4 F 69 73 85 101 p1957
    have v1647:= L6 F 4 69 72 84 100 324 (fun u0 u1 u2 u3 u4 u5 => p1975 u0 h33 u1 u2 u3 u4 h98 u5)
    have v262:= L4 F 69 73 85 89 p1981
    have v1650:= L2 F 283 325 p1996
    have v66:= L4 F 71 73 79 87 p2011
    have v3358:= L4 F 71 73 87 103 p2015
    have v5733:= L4 F 71 73 87 89 p2049
    have v5736:= L3 F 71 73 89 (fun u0 u1 u2 => p2085 h4 u0 u1 u2)
    have v124:= L7 F 68 70 73 88 104 200 328 (fun u0 u1 u2 u3 u4 u5 u6 => p2115 u0 u1 u2 h40 u3 u4 u5 u6)
    have v8838:= L2 F 321 329 p2138
    have v8740:= L5 F 75 78 90 106 330 (fun u0 u1 u2 u3 u4 => p2175 h5 h33 u0 u1 u2 u3 h101 u4)
    have v7956:= L2 F 259 331 p2192
    have v6237:= L4 F 75 77 93 109 p2219
    have v178:= L6 F 68 77 92 108 204 332 (fun u0 u1 u2 u3 u4 u5 => p2245 h6 u0 u1 h40 u2 u3 u4 u5)
    have v1657:= L6 F 74 77 92 108 204 332 (fun u0 u1 u2 u3 u4 u5 => p2247 h6 u0 u1 h40 u2 u3 u4 u5)
    have v6310:= L6 F 68 74 77 108 204 332 (fun u0 u1 u2 u3 u4 u5 => p2248 h6 u0 u1 u2 h40 u3 u4 u5)
    have v8744:= L6 F 68 74 77 92 204 332 (fun u0 u1 u2 u3 u4 u5 => p2249 h6 u0 u1 u2 h40 u3 u4 u5)
    have v891:= L2 F 301 333 p2268
    have v591:= L2 F 303 333 p2269
    have v6532:= L2 F 321 333 p2273
    have v507:= L2 F 329 333 p2275
    have v6294:= L4 F 75 79 95 111 p2295
    have v149:= L6 F 70 79 94 110 206 334 (fun u0 u1 u2 u3 u4 u5 => p2312 h7 u0 u1 h40 u2 u3 u4 u5)
    have v2050:= L6 F 70 74 79 110 206 334 (fun u0 u1 u2 u3 u4 u5 => p2314 h7 u0 u1 u2 h40 u3 u4 u5)
    have v3719:= L6 F 70 74 79 94 206 334 (fun u0 u1 u2 u3 u4 u5 => p2315 h7 u0 u1 u2 h40 u3 u4 u5)
    have v5277:= L2 F 303 335 p2335
    have v3724:= L2 F 321 335 p2339
    have v514:= L2 F 329 335 p2341
    have v6856:= L2 F 333 335 p2342
    have v557:= L4 F 83 85 87 115 p2409
    have v5485:= L5 F 83 86 90 114 338 (fun u0 u1 u2 u3 u4 => p2442 h9 h33 u0 u1 u2 u3 h105 u4)
    have v745:= L5 F 83 84 90 114 338 (fun u0 u1 u2 u3 u4 => p2443 h9 h33 u0 u1 u2 u3 h105 u4)
    have v6768:= L2 F 259 339 p2459
    have v5727:= L2 F 283 339 p2465
    have v4933:= L4 F 85 89 117 213 p2502
    have v534:= L8 F 20 68 85 88 92 116 212 340 p2514
    have v5488:= L8 F 20 68 82 85 88 116 212 340 p2516
    have v963:= L8 F 20 68 82 85 88 92 212 340 p2518
    have v873:= L2 F 329 341 p2544
    have v8614:= L4 F 71 83 87 95 p2562
    have v5486:= L4 F 71 83 87 119 p2566
    have v5730:= L8 F 22 70 82 87 94 118 214 342 p2582
    have v407:= L8 F 22 70 87 88 94 118 214 342 p2583
    have v3359:= L8 F 22 82 87 88 94 118 214 342 p2585
    have v969:= L8 F 22 70 82 87 88 94 214 342 p2586
    have v5188:= L8 F 70 82 87 88 94 118 214 342 p2587
    have v7236:= L4 F 87 95 119 127 p2592
    have v699:= L2 F 329 343 p2612
    have v932:= L4 F 85 87 89 97 p2616
    have v79:= L4 F 73 85 87 89 p2617
    have v624:= L4 F 85 87 89 121 p2618
    have v130:= L4 F 73 87 89 97 p2621
    have v750:= L4 F 73 87 89 121 p2625
    have v3376:= L4 F 87 89 121 217 p2629
    have v108:= L4 F 73 85 89 97 p2631
    have v186:= L4 F 73 85 89 121 p2635
    have v8902:= L4 F 25 73 85 89 p2636
    have v2763:= L4 F 73 89 97 121 p2641
    have v8380:= L3 F 91 93 123 p2694
    have v673:= L3 F 75 91 123 p2713
    have v845:= L4 F 77 85 91 93 p2757
    have v315:= L4 F 77 85 93 97 p2767
    have v206:= L4 F 85 93 97 125 p2768
    have v8372:= L4 F 29 85 93 97 p2769
    have v353:= L4 F 85 93 97 221 p2770
    have v132:= L4 F 77 93 97 125 p2771
    have v836:= L4 F 77 93 97 221 p2773
    have v5215:= L4 F 93 97 125 221 p2775
    have v457:= L4 F 77 85 93 125 p2777
    have v6871:= L4 F 29 77 85 93 p2778
    have v847:= L4 F 77 85 93 221 p2779
    have v615:= L4 F 85 93 125 221 p2781
    have v704:= L4 F 77 93 125 221 p2784
    have v629:= L4 F 87 91 95 97 p2819
    have v190:= L4 F 79 87 95 97 p2824
    have v276:= L4 F 87 95 97 127 p2825
    have v1042:= L4 F 31 87 95 97 p2826
    have v627:= L4 F 87 95 97 223 p2827
    have v211:= L4 F 79 95 97 127 p2828
    have v1889:= L4 F 95 97 127 223 p2832
    have v6844:= L4 F 79 87 91 95 p2834
    have v418:= L4 F 79 87 95 127 p2844
    have v419:= L4 F 87 95 127 223 p2848
    have v668:= L4 F 79 95 127 223 p2851
    have v364:= L3 F 95 97 223 (fun u0 u1 u2 => p2862 u0 u1 u2 h112)
    have v725:= L3 F 93 95 97 (fun u0 u1 u2 => p2891 u0 u1 u2 h112)
    have v2765:= L3 F 89 95 97 (fun u0 u1 u2 => p2895 u0 u1 u2 h112)
    have v429:= L3 F 89 93 97 (fun u0 u1 u2 => p2905 u0 u1 u2 h112)
    have v49:= L6 F 88 92 94 97 128 352 (fun u0 u1 u2 u3 u4 u5 => p2928 h16 h40 u0 u1 u2 u3 u4 u5)
    have v157:= L2 F 321 353 p2945
    have v971:= L2 F 329 353 p2947
    have v639:= L2 F 333 353 p2948
    have v3401:= L2 F 335 353 p2949
    have v1139:= L2 F 341 353 p2950
    have v8512:= L2 F 343 353 p2951
    have v5208:= L2 F 101 103 p2957
    have v5206:= L2 F 101 107 p2961
    have v5204:= L2 F 101 115 p2964
    have v6491:= L2 F 103 115 p2974
    have v361:= L5 F 100 102 106 114 354 (fun u0 u1 u2 u3 u4 => p2994 h17 h33 u0 u1 u2 u3 u4)
    have v7093:= L2 F 259 355 p3005
    have v5158:= L2 F 283 355 p3011
    have v853:= L2 F 339 355 p3025
    have v8371:= L3 F 71 103 119 p3120
    have v9113:= L4 F 41 73 103 105 p3186
    have v9111:= L4 F 41 73 101 105 p3196
    have v384:= L4 F 73 105 113 121 p3199
    have v1417:= L4 F 105 113 121 233 p3201
    have v261:= L4 F 41 73 105 113 p3202
    have v131:= L4 F 73 105 113 233 p3203
    have v467:= L4 F 41 105 113 233 p3204
    have v302:= L4 F 41 73 105 121 p3205
    have v6722:= L4 F 41 73 105 233 p3208
    have v476:= L4 F 105 113 233 241 p3217
    have v5178:= L3 F 107 109 111 p3244
    have v8741:= L3 F 75 107 109 p3250
    have v8451:= L4 F 77 107 109 113 p3320
    have v958:= L4 F 77 101 109 113 p3334
    have v160:= L4 F 77 109 113 125 p3337
    have v258:= L4 F 45 109 113 125 p3338
    have v894:= L4 F 109 113 125 237 p3339
    have v257:= L4 F 45 77 109 113 p3340
    have v697:= L4 F 77 109 113 237 p3341
    have v8203:= L4 F 45 109 113 237 p3342
    have v417:= L4 F 45 77 109 125 p3349
    have v878:= L4 F 77 109 125 237 p3350
    have v8198:= L4 F 45 77 109 237 p3352
    have v9057:= L4 F 79 107 111 113 p3391
    have v5723:= L4 F 103 111 113 127 p3394
    have v972:= L4 F 79 103 111 113 p3395
    have v100:= L4 F 79 111 113 127 p3398
    have v214:= L4 F 47 111 113 127 p3399
    have v281:= L4 F 111 113 127 239 p3400
    have v164:= L4 F 47 79 111 113 p3401
    have v252:= L4 F 79 111 113 239 p3402
    have v3404:= L4 F 79 107 111 127 p3408
    have v3713:= L4 F 47 79 107 111 p3411
    have v3402:= L4 F 79 103 111 127 p3414
    have v3715:= L4 F 47 79 103 111 p3417
    have v362:= L4 F 47 79 111 127 p3420
    have v6351:= L4 F 79 111 127 239 p3421
    have v546:= L4 F 47 111 127 239 p3422
    have v5169:= L4 F 111 113 127 129 p3431
    have v762:= L4 F 111 113 239 241 p3432
    have v2079:= L4 F 109 111 113 129 p3462
    have v551:= L4 F 105 109 113 241 p3479
    have v7708:= L4 F 109 113 129 241 p3482
    have v43:= L6 F 104 108 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 => p3496 h24 h40 u0 u1 u2 u3 u4 u5)
    have v62:= L6 F 104 110 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 => p3497 h24 h40 u0 u1 u2 u3 u4 u5)
    have v84:= L6 F 108 110 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 => p3498 h24 h40 u0 u1 u2 u3 u4 u5)
    have v506:= L6 F 104 108 110 113 240 368 (fun u0 u1 u2 u3 u4 u5 => p3499 h24 h40 u0 u1 u2 u3 u4 u5)
    have v1064:= L7 F 104 108 110 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 u6 => p3500 h24 u0 u1 u2 u3 u4 u5 u6)
    have v292:= L7 F 104 108 110 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 u6 => p3501 h40 u0 u1 u2 u3 u4 u5 u6)
    have v114:= L6 F 104 108 110 113 128 368 (fun u0 u1 u2 u3 u4 u5 => p3502 h24 h40 u0 u1 u2 u3 u4 u5)
    have v401:= L2 F 285 369 p3510
    have v7951:= L2 F 287 369 p3511
    have v376:= L2 F 301 369 p3514
    have v570:= L2 F 303 369 p3515
    have v498:= L2 F 309 369 p3516
    have v47:= L2 F 321 369 p3519
    have v144:= L2 F 329 369 p3521
    have v141:= L2 F 333 369 p3522
    have v218:= L2 F 335 369 p3523
    have v460:= L2 F 341 369 p3524
    have v346:= L2 F 343 369 p3525
    have v104:= L2 F 353 369 p3527
    have v5496:= L3 F 115 119 123 p3546
    have v3710:= L4 F 53 115 117 125 p3614
    have v165:= L4 F 85 117 121 125 p3623
    have v150:= L4 F 53 117 121 125 p3624
    have v8709:= L4 F 53 85 117 121 p3629
    have v8038:= L4 F 85 101 117 125 p3632
    have v399:= L4 F 53 101 117 125 p3633
    have v303:= L4 F 53 85 117 125 p3635
    have v168:= L4 F 85 117 125 245 p3636
    have v2224:= L4 F 53 117 125 245 p3637
    have v289:= L4 F 87 119 121 127 p3686
    have v744:= L4 F 55 119 121 127 p3687
    have v6444:= L4 F 119 121 127 247 p3688
    have v491:= L4 F 55 87 119 121 p3692
    have v5400:= L4 F 55 119 121 247 p3694
    have v517:= L4 F 87 115 119 127 p3696
    have v393:= L4 F 55 87 119 127 p3708
    have v331:= L4 F 87 119 127 247 p3709
    have v115:= L4 F 55 119 127 247 p3710
    have v8332:= L4 F 55 87 119 247 p3714
    have v8385:= L3 F 119 121 247 (fun u0 u1 u2 => p3723 u0 u1 u2 h124)
    have v6551:= L3 F 105 117 121 (fun u0 u1 u2 => p3775 u0 u1 u2 h124)
    have v694:= L3 F 89 117 121 (fun u0 u1 u2 => p3777 u0 u1 u2 h124)
    have v6779:= L3 F 105 121 129 (fun u0 u1 u2 => p3781 u0 u1 u2 h124)
    have v2486:= L3 F 89 105 121 (fun u0 u1 u2 => p3786 u0 u1 u2 h124)
    have v6494:= L3 F 57 105 121 (fun u0 u1 u2 => p3787 u0 u1 u2 h124)
    have v2528:= L3 F 57 89 121 (fun u0 u1 u2 => p3788 u0 u1 u2 h124)
    have v195:= L8 F 56 88 104 116 118 121 128 376 p3795
    have v5116:= L2 F 321 377 p3812
    have v8933:= L2 F 329 377 p3814
    have v4390:= L2 F 333 377 p3815
    have v8509:= L2 F 353 377 p3820
    have v658:= L2 F 369 377 p3824
    have v572:= L4 F 115 123 125 127 p3826
    have v441:= L4 F 107 123 125 127 p3827
    have v343:= L4 F 91 123 125 127 p3828
    have v456:= L4 F 59 123 125 127 p3829
    have v3705:= L8 F 58 90 106 114 123 126 250 378 p3861
    have v2962:= L4 F 123 125 127 129 p3868
    have v3704:= L2 F 355 379 p3895
    have v33:= L8 F 60 92 108 116 125 128 252 380 p3936
    have v220:= L8 F 60 92 108 122 125 128 252 380 p3938
    have v5995:= L8 F 60 108 116 122 125 128 252 380 p3940
    have v9141:= L2 F 285 381 p3950
    have v9139:= L2 F 301 381 p3954
    have v428:= L2 F 309 381 p3956
    have v184:= L2 F 321 381 p3959
    have v6776:= L2 F 335 381 p3963
    have v274:= L2 F 353 381 p3967
    have v61:= L2 F 369 381 p3971
    have v553:= L2 F 377 381 p3973
    have v691:= L4 F 63 119 123 127 p3991
    have v2785:= L4 F 95 111 123 127 p3993
    have v680:= L4 F 63 95 123 127 p3996
    have v2961:= L8 F 62 94 110 118 122 127 254 382 p4009
    have v82:= L8 F 62 94 110 118 127 128 254 382 p4010
    have v415:= L8 F 62 94 110 122 127 128 254 382 p4011
    have v509:= L8 F 94 110 118 122 127 128 254 382 p4014
    have v1853:= L2 F 311 383 p4030
    have v288:= L2 F 321 383 p4032
    have v3369:= L2 F 335 383 p4036
    have v7187:= L2 F 353 383 p4040
    have v91:= L2 F 369 383 p4044
    have v793:= L2 F 377 383 p4046
    have v511:= L2 F 381 383 p4047
    have v121:= L4 F 113 125 127 129 p4049
    have v378:= L4 F 97 125 127 129 p4050
    have v239:= L4 F 65 125 127 129 p4051
    have v912:= L4 F 97 121 127 129 p4054
    have v601:= L4 F 65 121 127 129 p4055
    have v9014:= L4 F 121 127 129 257 p4056
    have v304:= L4 F 97 113 127 129 p4057
    have v55:= L4 F 65 113 127 129 p4058
    have v6678:= L4 F 65 97 127 129 p4060
    have v7848:= L4 F 113 121 125 129 p4063
    have v843:= L4 F 97 121 125 129 p4064
    have v840:= L4 F 65 121 125 129 p4065
    have v356:= L4 F 97 113 125 129 p4067
    have v142:= L4 F 65 113 125 129 p4068
    have v581:= L4 F 65 97 125 129 p4070
    have v6438:= L4 F 65 113 121 129 p4074
    have v5478:= L4 F 65 97 121 129 p4076
    have v208:= L4 F 65 97 113 129 p4079
    have v8768:= L4 F 97 113 129 257 p4080
    have v297:= L3 F 141 173 205 p4404
    have v7099:= L4 F 141 156 172 204 (fun u0 u1 u2 u3 => p4418 h6 h66 h69 u0 u1 u2 u3)
    have v720:= L3 F 143 159 175 p4439
    have v631:= L3 F 143 159 207 p4440
    have v611:= L3 F 143 175 207 p4442
    have v387:= L2 F 141 143 p4482
    have v1069:= L2 F 143 161 p4489
    have v6715:= L2 F 143 177 p4491
    have v340:= L2 F 143 209 p4492
    have v881:= L2 F 141 161 p4499
    have v421:= L2 F 141 177 p4501
    have v138:= L2 F 141 209 p4502
    have v420:= L2 F 161 177 p4510
    have v858:= L2 F 161 209 p4511
    have v119:= L2 F 177 209 p4512
    have v563:= L5 F 140 142 160 176 208 (fun u0 u1 u2 u3 u4 => p4519 h68 u0 u1 u2 u3 u4)
    have v823:= L4 F 149 153 157 181 p4591
    have v107:= L4 F 149 153 157 213 p4592
    have v8346:= L4 F 149 153 181 213 p4597
    have v3046:= L4 F 21 149 153 181 p4598
    have v116:= L4 F 21 149 153 213 p4599
    have v6044:= L4 F 21 149 181 213 p4609
    have v200:= L5 F 20 149 156 180 212 (fun u0 u1 u2 u3 u4 => p4611 u0 h66 h73 u1 u2 u3 u4)
    have v588:= L5 F 20 149 152 156 180 (fun u0 u1 u2 u3 u4 => p4615 u0 h66 h73 u1 u2 u3 u4)
    have v9103:= L4 F 149 153 213 217 p4619
    have v7855:= L4 F 149 181 213 245 p4622
    have v4476:= L4 F 151 153 159 183 p4629
    have v210:= L4 F 151 153 159 215 p4630
    have v592:= L4 F 151 153 183 215 p4635
    have v589:= L4 F 23 151 153 183 p4636
    have v707:= L4 F 23 151 153 215 p4637
    have v83:= L5 F 22 151 158 182 214 (fun u0 u1 u2 u3 u4 => p4658 u0 h67 h73 u1 u2 u3 u4)
    have v7668:= L4 F 151 153 183 185 p4666
    have v8426:= L4 F 151 153 215 217 p4667
    have v17:= L6 F 24 148 153 160 184 216 (fun u0 u1 u2 u3 u4 u5 => p4706 u0 h68 u1 u2 u3 u4 u5)
    have v21:= L6 F 24 150 153 160 184 216 (fun u0 u1 u2 u3 u4 u5 => p4707 u0 h68 u1 u2 u3 u4 u5)
    have v776:= L7 F 24 148 150 153 160 184 216 p4709
    have v7669:= L6 F 24 148 150 153 160 216 (fun u0 u1 u2 u3 u4 u5 => p4710 u0 h68 u1 u2 u3 u4 u5)
    have v1085:= L6 F 24 148 150 153 160 184 (fun u0 u1 u2 u3 u4 u5 => p4711 u0 h68 u1 u2 u3 u4 u5)
    have v391:= L6 F 148 150 153 160 184 216 (fun u0 u1 u2 u3 u4 u5 => p4712 h68 u0 u1 u2 u3 u4 u5)
    have v7201:= L2 F 157 159 p4720
    have v4087:= L2 F 157 187 p4729
    have v50:= L4 F 156 158 186 218 (fun u0 u1 u2 u3 => p4757 h69 h73 u0 u1 u2 u3)
    have v5334:= L3 F 141 149 157 p4769
    have v311:= L3 F 149 157 189 p4770
    have v448:= L3 F 149 157 221 p4771
    have v309:= L3 F 157 189 221 p4776
    have v202:= L3 F 151 159 191 p4825
    have v216:= L3 F 151 159 223 p4826
    have v3951:= L3 F 143 159 191 p4828
    have v573:= L3 F 159 191 223 p4831
    have v4545:= L7 F 30 142 150 159 160 190 222 p4845
    have v5193:= L3 F 159 161 193 p4863
    have v967:= L2 F 159 161 (fun u0 u1 => p4864 u0 u1 h112)
    have v805:= L2 F 157 161 (fun u0 u1 => p4874 u0 u1 h112)
    have v14:= L3 F 153 161 193 p4879
    have v6:= L2 F 153 161 (fun u0 u1 => p4880 u0 u1 h112)
    have v71:= L2 F 161 193 (fun u0 u1 => p4885 u0 u1 h112)
    have v332:= L4 F 165 169 173 181 p4964
    have v738:= L4 F 37 165 169 173 p4967
    have v813:= L4 F 37 165 169 181 p4970
    have v5038:= L4 F 36 165 172 180 (fun u0 u1 u2 u3 => p4985 u0 h66 h81 u1 u2 u3 h114)
    have v8326:= L4 F 36 165 168 180 (fun u0 u1 u2 u3 => p4986 u0 h66 h81 u1 u2 u3 h114)
    have v283:= L4 F 167 169 175 183 p5002
    have v3347:= L4 F 39 167 169 175 p5005
    have v9048:= L4 F 39 167 169 183 p5008
    have v927:= L4 F 38 167 174 182 (fun u0 u1 u2 u3 => p5032 u0 h67 h81 u1 u2 u3 h115)
    have v3245:= L4 F 38 167 168 182 (fun u0 u1 u2 u3 => p5034 u0 h67 h81 u1 u2 u3 h115)
    have v8670:= L4 F 165 167 169 233 p5048
    have v64:= L6 F 40 164 169 176 184 232 (fun u0 u1 u2 u3 u4 u5 => p5080 u0 h68 u1 u2 u3 u4 u5)
    have v139:= L6 F 40 166 169 176 184 232 (fun u0 u1 u2 u3 u4 u5 => p5081 u0 h68 u1 u2 u3 u4 u5)
    have v1503:= L6 F 40 164 166 169 184 232 (fun u0 u1 u2 u3 u4 u5 => p5082 u0 h68 u1 u2 u3 u4 u5)
    have v3353:= L6 F 40 164 166 169 176 232 (fun u0 u1 u2 u3 u4 u5 => p5083 u0 h68 u1 u2 u3 u4 u5)
    have v255:= L6 F 40 164 166 169 176 184 (fun u0 u1 u2 u3 u4 u5 => p5085 u0 h68 u1 u2 u3 u4 u5)
    have v959:= L6 F 164 166 169 176 184 232 (fun u0 u1 u2 u3 u4 u5 => p5086 h68 u0 u1 u2 u3 u4 u5)
    have v3352:= L3 F 169 185 233 (fun u0 u1 u2 => p5089 u0 u1 u2 h124)
    have v541:= L4 F 171 173 175 187 p5091
    have v2623:= L4 F 165 171 173 189 p5143
    have v8779:= L4 F 165 173 189 237 p5164
    have v4705:= L4 F 141 165 173 237 p5166
    have v3818:= L4 F 141 173 189 237 p5169
    have v472:= L7 F 44 140 164 173 176 188 236 p5173
    have v486:= L7 F 44 140 170 173 176 188 236 p5175
    have v4709:= L4 F 143 167 175 191 p5208
    have v804:= L4 F 167 175 191 239 p5209
    have v7103:= L4 F 143 167 175 239 p5211
    have v860:= L7 F 46 142 166 175 176 190 238 p5219
    have v719:= L7 F 46 142 170 175 176 190 238 p5220
    have v760:= L7 F 46 166 170 175 176 190 238 p5222
    have v2399:= L3 F 173 175 177 p5230
    have v395:= L3 F 169 175 177 p5234
    have v454:= L3 F 175 177 193 p5237
    have v267:= L3 F 175 177 241 p5240
    have v217:= L3 F 169 173 177 p5244
    have v290:= L3 F 173 177 193 p5247
    have v771:= L3 F 173 177 241 p5250
    have v129:= L3 F 169 177 193 p5253
    have v76:= L3 F 169 177 241 p5256
    have v18:= L3 F 177 193 241 p5259
    have v941:= L4 F 149 165 181 189 p5344
    have v4634:= L4 F 165 181 189 245 p5345
    have v172:= L4 F 149 165 181 245 p5350
    have v442:= L4 F 151 167 183 191 p5389
    have v870:= L4 F 167 183 191 247 p5390
    have v504:= L4 F 55 151 183 191 p5393
    have v734:= L4 F 55 183 191 247 p5394
    have v134:= L4 F 151 167 183 247 p5395
    have v337:= L4 F 55 151 167 183 p5396
    have v1475:= L4 F 55 167 183 247 p5397
    have v495:= L4 F 55 151 183 247 p5398
    have v3931:= L4 F 183 185 191 193 p5406
    have v7888:= L4 F 181 183 185 193 p5409
    have v438:= L4 F 153 183 185 193 p5415
    have v383:= L3 F 183 185 193 (fun u0 u1 u2 => p5416 u0 u1 u2 h124)
    have v7322:= L4 F 153 169 183 185 p5418
    have v743:= L3 F 169 183 185 (fun u0 u1 u2 => p5419 u0 u1 u2 h124)
    have v56:= L3 F 153 183 185 (fun u0 u1 u2 => p5421 u0 u1 u2 h124)
    have v3455:= L4 F 169 181 185 193 p5424
    have v4217:= L4 F 153 169 181 185 p5428
    have v7868:= L3 F 169 181 185 (fun u0 u1 u2 => p5429 u0 u1 u2 h124)
    have v349:= L3 F 153 181 185 (fun u0 u1 u2 => p5431 u0 u1 u2 h124)
    have v756:= L4 F 153 169 185 193 p5434
    have v229:= L3 F 169 185 193 (fun u0 u1 u2 => p5435 u0 u1 u2 h124)
    have v12:= L3 F 153 185 193 (fun u0 u1 u2 => p5437 u0 u1 u2 h124)
    have v34:= L3 F 153 169 185 (fun u0 u1 u2 => p5440 u0 u1 u2 h124)
    have v422:= L3 F 57 153 185 (fun u0 u1 u2 => p5443 u0 u1 u2 h124)
    have v643:= L3 F 187 189 191 p5454
    have v5524:= L3 F 171 187 191 p5471
    have v5186:= L3 F 187 191 251 p5474
    have v6200:= L3 F 171 187 251 p5483
    have v820:= L4 F 181 187 189 193 p5497
    have v256:= L4 F 173 187 189 193 p5498
    have v528:= L4 F 187 189 193 253 p5500
    have v6134:= L4 F 61 187 189 193 p5501
    have v642:= L4 F 173 187 189 253 p5507
    have v443:= L4 F 173 181 189 193 p5512
    have v821:= L4 F 157 181 189 193 p5513
    have v313:= L4 F 181 189 193 253 p5514
    have v904:= L4 F 61 181 189 193 p5515
    have v532:= L4 F 173 189 193 253 p5517
    have v7247:= L4 F 61 173 189 193 p5518
    have v263:= L4 F 157 189 193 253 p5519
    have v5325:= L4 F 61 189 193 253 p5521
    have v1883:= L4 F 173 181 189 253 p5523
    have v430:= L7 F 60 156 172 180 186 189 252 p5533
    have v4547:= L4 F 189 193 253 257 p5539
    have v8325:= L4 F 183 187 191 193 p5540
    have v583:= L4 F 175 187 191 193 p5541
    have v5218:= L4 F 187 191 193 255 p5543
    have v544:= L4 F 175 183 191 193 p5545
    have v943:= L4 F 159 183 191 193 p5546
    have v163:= L4 F 183 191 193 255 p5547
    have v6440:= L4 F 159 175 191 193 p5549
    have v473:= L4 F 175 191 193 255 p5550
    have v3049:= L4 F 63 175 191 193 p5551
    have v298:= L4 F 159 191 193 255 p5552
    have v6002:= L4 F 183 187 191 255 p5557
    have v761:= L4 F 175 187 191 255 p5560
    have v6507:= L4 F 175 183 191 255 p5566
    have v8677:= L4 F 159 175 191 255 p5571
    have v679:= L7 F 62 158 174 182 186 191 254 p5575
    have v4692:= L4 F 191 193 255 257 p5582
    have v5557:= L4 F 65 189 191 193 p5587
    have v75:= L7 F 64 160 176 184 188 193 256 p5618
    have v113:= L7 F 64 160 176 184 190 193 256 p5619
    have v656:= L7 F 64 160 176 188 190 193 256 p5620
    have v6840:= L7 F 64 176 184 188 190 193 256 p5622
    have v800:= L7 F 64 160 176 184 188 190 193 p5623
    have v45:= L7 F 160 176 184 188 190 193 256 p5624
    have v6568:= L4 F 72 201 216 232 (fun u0 u1 u2 u3 => p5810 u0 h68 h98 h99 u1 u2 u3)
    have v529:= L4 F 72 201 208 232 (fun u0 u1 u2 u3 => p5811 u0 h68 h98 h99 u1 u2 u3)
    have v464:= L4 F 72 201 208 216 (fun u0 u1 u2 u3 => p5812 u0 h68 h98 h99 u1 u2 u3)
    have v939:= L4 F 201 208 216 232 (fun u0 u1 u2 u3 => p5814 h68 h98 h99 u0 u1 u2 u3)
    have v947:= L3 F 201 217 233 (fun u0 u1 u2 => p5817 u0 u1 u2 h124)
    have v471:= L5 F 76 140 205 208 236 (fun u0 u1 u2 u3 u4 => p5904 u0 u1 h98 h101 u2 u3 u4)
    have v480:= L5 F 76 140 205 208 220 (fun u0 u1 u2 u3 u4 => p5905 u0 u1 h98 h101 u2 u3 u4)
    have v722:= L5 F 76 205 208 220 236 (fun u0 u1 u2 u3 u4 => p5906 u0 h98 h101 u1 u2 u3 u4)
    have v8296:= L4 F 205 221 237 253 p5910
    have v915:= L5 F 78 142 207 222 238 (fun u0 u1 u2 u3 u4 => p5946 u0 u1 h99 h101 u2 u3 u4)
    have v610:= L5 F 78 142 207 208 238 (fun u0 u1 u2 u3 u4 => p5949 u0 u1 h99 h101 u2 u3 u4)
    have v632:= L5 F 78 142 207 208 222 (fun u0 u1 u2 u3 u4 => p5950 u0 u1 h99 h101 u2 u3 u4)
    have v914:= L5 F 78 207 208 222 238 (fun u0 u1 u2 u3 u4 => p5951 u0 h99 h101 u1 u2 u3 u4)
    have v8300:= L4 F 207 223 239 255 p5955
    have v6816:= L3 F 205 207 209 p5959
    have v98:= L2 F 207 209 (fun u0 u1 => p5966 u0 u1 h112)
    have v394:= L3 F 207 209 241 p5968
    have v92:= L2 F 205 209 (fun u0 u1 => p5976 u0 u1 h112)
    have v554:= L3 F 205 209 241 p5978
    have v380:= L2 F 201 209 (fun u0 u1 => p5982 u0 u1 h112)
    have v562:= L3 F 201 209 241 p5984
    have v13:= L2 F 209 241 (fun u0 u1 => p5987 u0 h112 u1)
    have v5181:= L4 F 149 213 217 245 p6069
    have v128:= L4 F 149 213 221 245 p6075
    have v8316:= L4 F 85 213 221 245 p6076
    have v368:= L4 F 85 149 213 221 p6077
    have v271:= L4 F 85 149 213 245 p6081
    have v585:= L5 F 84 148 213 216 244 (fun u0 u1 u2 u3 u4 => p6084 u0 u1 h98 h105 u2 u3 u4)
    have v88:= L5 F 84 148 213 216 220 (fun u0 u1 u2 u3 u4 => p6086 u0 u1 h98 h105 u2 u3 u4)
    have v65:= L5 F 84 213 216 220 244 (fun u0 u1 u2 u3 u4 => p6087 u0 h98 h105 u1 u2 u3 u4)
    have v1422:= L3 F 213 217 221 (fun u0 u1 u2 => p6089 u0 u1 u2 h112)
    have v171:= L4 F 151 215 223 247 p6120
    have v647:= L4 F 87 215 223 247 p6121
    have v497:= L4 F 87 151 215 247 p6126
    have v8425:= L5 F 86 150 215 222 246 (fun u0 u1 u2 u3 u4 => p6127 u0 u1 h99 h105 u2 u3 u4)
    have v484:= L5 F 86 150 215 216 246 (fun u0 u1 u2 u3 u4 => p6129 u0 u1 h99 h105 u2 u3 u4)
    have v279:= L5 F 86 150 215 216 222 (fun u0 u1 u2 u3 u4 => p6131 u0 u1 h99 h105 u2 u3 u4)
    have v348:= L5 F 86 215 216 222 246 (fun u0 u1 u2 u3 u4 => p6132 u0 h99 h105 u1 u2 u3 u4)
    have v8213:= L4 F 215 223 247 255 p6136
    have v5976:= L3 F 213 215 217 (fun u0 u1 u2 => p6137 u0 u1 u2 h112)
    have v8737:= L2 F 215 217 (fun u0 u1 => p6143 u0 u1 h112 h124)
    have v612:= L3 F 153 215 217 (fun u0 u1 u2 => p6144 u0 u1 u2 h112)
    have v625:= L3 F 153 215 217 (fun u0 u1 u2 => p6149 u0 u1 u2 h124)
    have v7666:= L3 F 201 213 217 (fun u0 u1 u2 => p6152 u0 u1 u2 h112)
    have v133:= L2 F 213 217 (fun u0 u1 => p6153 u0 u1 h112 h124)
    have v32:= L3 F 153 213 217 (fun u0 u1 u2 => p6154 u0 u1 u2 h112)
    have v7671:= L3 F 201 213 217 (fun u0 u1 u2 => p6156 u0 u1 u2 h124)
    have v3420:= L4 F 153 201 213 217 p6157
    have v39:= L3 F 153 213 217 (fun u0 u1 u2 => p6159 u0 u1 u2 h124)
    have v7996:= L4 F 89 153 213 217 p6161
    have v475:= L2 F 201 217 (fun u0 u1 => p6162 u0 u1 h112 h124)
    have v493:= L3 F 153 201 217 (fun u0 u1 u2 => p6163 u0 u1 u2 h112)
    have v4:= L2 F 153 217 (fun u0 u1 => p6165 u0 u1 h112 h124)
    have v946:= L2 F 89 217 (fun u0 u1 => p6166 u0 u1 h112 h124)
    have v742:= L3 F 153 201 217 (fun u0 u1 u2 => p6168 u0 u1 u2 h124)
    have v183:= L3 F 89 153 217 (fun u0 u1 u2 => p6171 u0 u1 u2 h124)
    have v125:= L3 F 219 221 223 p6183
    have v7189:= L3 F 219 221 251 p6192
    have v531:= L3 F 219 223 251 p6202
    have v8890:= L5 F 90 219 220 222 250 (fun u0 u1 u2 u3 u4 => p6220 u0 h101 h105 u1 u2 u3 u4)
    have v110:= L3 F 213 219 221 (fun u0 u1 u2 => p6225 u0 u1 u2 h112)
    have v479:= L3 F 205 219 221 (fun u0 u1 u2 => p6226 u0 u1 u2 h112)
    have v316:= L3 F 219 221 253 (fun u0 u1 u2 => p6227 u0 u1 h112 u2)
    have v535:= L4 F 213 219 221 253 p6231
    have v154:= L3 F 205 213 221 (fun u0 u1 u2 => p6240 u0 u1 u2 h112)
    have v147:= L3 F 213 221 253 (fun u0 u1 u2 => p6241 u0 u1 h112 u2)
    have v95:= L3 F 157 213 221 (fun u0 u1 u2 => p6242 u0 u1 u2 h112)
    have v96:= L3 F 93 213 221 (fun u0 u1 u2 => p6243 u0 u1 u2 h112)
    have v253:= L3 F 205 221 253 (fun u0 u1 u2 => p6244 u0 u1 h112 u2)
    have v1057:= L3 F 157 205 221 (fun u0 u1 u2 => p6245 u0 u1 u2 h112)
    have v8152:= L3 F 93 205 221 (fun u0 u1 u2 => p6246 u0 u1 u2 h112)
    have v193:= L3 F 157 221 253 (fun u0 u1 u2 => p6247 u0 u1 h112 u2)
    have v174:= L3 F 93 221 253 (fun u0 u1 u2 => p6248 u0 u1 h112 u2)
    have v5211:= L4 F 93 205 213 221 p6252
    have v3468:= L4 F 157 213 221 253 p6253
    have v2326:= L4 F 93 213 221 253 p6254
    have v8208:= L4 F 93 205 221 253 p6257
    have v192:= L3 F 215 219 223 (fun u0 u1 u2 => p6268 u0 u1 u2 h112)
    have v567:= L3 F 207 219 223 (fun u0 u1 u2 => p6269 u0 u1 u2 h112)
    have v282:= L3 F 219 223 255 (fun u0 u1 u2 => p6270 u0 u1 h112 u2)
    have v359:= L3 F 207 215 223 (fun u0 u1 u2 => p6273 u0 u1 u2 h112)
    have v137:= L3 F 215 223 255 (fun u0 u1 u2 => p6274 u0 u1 h112 u2)
    have v259:= L3 F 159 215 223 (fun u0 u1 u2 => p6275 u0 u1 u2 h112)
    have v437:= L3 F 95 215 223 (fun u0 u1 u2 => p6276 u0 u1 u2 h112)
    have v118:= L3 F 207 223 255 (fun u0 u1 u2 => p6277 u0 u1 h112 u2)
    have v774:= L3 F 159 207 223 (fun u0 u1 u2 => p6278 u0 u1 u2 h112)
    have v3397:= L3 F 95 207 223 (fun u0 u1 u2 => p6279 u0 u1 u2 h112)
    have v93:= L3 F 159 223 255 (fun u0 u1 u2 => p6280 u0 u1 h112 u2)
    have v205:= L3 F 95 223 255 (fun u0 u1 u2 => p6281 u0 u1 h112 u2)
    have v3283:= L4 F 215 219 223 255 p6284
    have v4849:= L7 F 94 158 206 214 218 223 254 p6303
    have v8680:= L3 F 209 221 223 (fun u0 u1 u2 => p6312 u0 u1 u2 h112)
    have v1497:= L3 F 221 223 257 (fun u0 u1 u2 => p6313 u0 u1 h112 u2)
    have v191:= L3 F 97 221 223 (fun u0 u1 u2 => p6315 u0 u1 u2 h112)
    have v6047:= L3 F 209 223 257 (fun u0 u1 u2 => p6320 u0 u1 h112 u2)
    have v817:= L3 F 97 209 223 (fun u0 u1 u2 => p6322 u0 u1 u2 h112)
    have v8682:= L3 F 209 217 221 (fun u0 u1 u2 => p6326 u0 u1 u2 h112)
    have v7651:= L3 F 97 217 221 (fun u0 u1 u2 => p6329 u0 u1 u2 h112)
    have v716:= L3 F 97 209 221 (fun u0 u1 u2 => p6332 u0 u1 u2 h112)
    have v523:= L3 F 97 221 257 (fun u0 u1 u2 => p6334 u0 u1 h112 u2)
    have v8445:= L3 F 97 161 221 (fun u0 u1 u2 => p6335 u0 u1 u2 h112)
    have v38:= L6 F 96 160 208 216 220 256 (fun u0 u1 u2 u3 u4 u5 => p6346 u0 u1 u2 u3 u4 h112 u5)
    have v40:= L6 F 96 160 208 216 222 256 (fun u0 u1 u2 u3 u4 u5 => p6347 u0 u1 u2 u3 u4 h112 u5)
    have v897:= L6 F 96 160 208 220 222 256 (fun u0 u1 u2 u3 u4 u5 => p6348 u0 u1 u2 u3 u4 h112 u5)
    have v175:= L6 F 96 160 216 220 222 256 (fun u0 u1 u2 u3 u4 u5 => p6349 u0 u1 u2 u3 u4 h112 u5)
    have v831:= L6 F 96 208 216 220 222 256 (fun u0 u1 u2 u3 u4 u5 => p6351 u0 u1 u2 u3 u4 h112 u5)
    have v105:= L6 F 160 208 216 220 222 256 (fun u0 u1 u2 u3 u4 u5 => p6352 u0 u1 u2 u3 u4 h112 u5)
    have v8598:= L3 F 201 233 241 (fun u0 u1 u2 => p6516 u0 u1 u2 h124)
    have v37:= L3 F 169 233 241 (fun u0 u1 u2 => p6517 u0 u1 u2 h124)
    have v189:= L3 F 105 233 241 (fun u0 u1 u2 => p6518 u0 u1 u2 h124)
    have v7673:= L4 F 169 201 233 241 p6519
    have v2277:= L4 F 105 169 233 241 p6521
    have v618:= L3 F 169 201 233 (fun u0 u1 u2 => p6522 u0 u1 u2 h124)
    have v7347:= L3 F 105 201 233 (fun u0 u1 u2 => p6523 u0 u1 u2 h124)
    have v336:= L3 F 105 169 233 (fun u0 u1 u2 => p6524 u0 u1 u2 h124)
    have v613:= L5 F 104 168 200 233 240 (fun u0 u1 u2 u3 u4 => p6529 u0 u1 u2 h114 h115 u3 u4)
    have v375:= L4 F 205 237 241 253 p6598
    have v754:= L4 F 173 237 241 253 p6599
    have v7958:= L4 F 109 237 241 253 p6600
    have v550:= L4 F 173 205 237 241 p6601
    have v6926:= L4 F 109 205 237 241 p6602
    have v952:= L4 F 173 205 237 253 p6610
    have v8212:= L4 F 109 205 237 253 p6611
    have v8210:= L4 F 109 173 237 253 p6612
    have v358:= L5 F 108 172 204 237 252 (fun u0 u1 u2 u3 u4 => p6615 u0 u1 u2 h114 h117 u3 u4)
    have v8206:= L5 F 108 172 204 237 240 (fun u0 u1 u2 u3 u4 => p6617 u0 u1 u2 h114 h117 u3 u4)
    have v723:= L5 F 108 172 237 240 252 (fun u0 u1 u2 u3 u4 => p6618 u0 u1 h114 h117 u2 u3 u4)
    have v4988:= L5 F 108 204 237 240 252 (fun u0 u1 u2 u3 u4 => p6619 u0 u1 h114 h117 u2 u3 u4)
    have v319:= L4 F 207 239 241 255 p6631
    have v360:= L4 F 175 239 241 255 p6632
    have v469:= L4 F 111 239 241 255 p6633
    have v7843:= L4 F 175 207 239 241 p6634
    have v4567:= L4 F 111 175 239 241 p6636
    have v8432:= L4 F 175 207 239 255 p6653
    have v482:= L4 F 111 207 239 255 p6654
    have v494:= L5 F 110 174 206 239 254 (fun u0 u1 u2 u3 u4 => p6657 u0 u1 u2 h115 h117 u3 u4)
    have v746:= L5 F 110 174 239 240 254 (fun u0 u1 u2 u3 u4 => p6661 u0 u1 h115 h117 u2 u3 u4)
    have v8273:= L4 F 239 241 255 257 p6664
    have v1182:= L4 F 113 237 239 241 p6669
    have v1184:= L4 F 113 177 239 241 p6679
    have v781:= L4 F 113 233 237 241 p6683
    have v123:= L7 F 112 176 208 232 236 241 256 p6700
    have v231:= L7 F 112 176 208 232 238 241 256 p6701
    have v6598:= L7 F 112 176 208 236 238 241 256 p6702
    have v8274:= L7 F 112 176 208 232 236 238 241 p6703
    have v555:= L7 F 112 176 232 236 238 241 256 p6704
    have v3891:= L7 F 112 208 232 236 238 241 256 p6705
    have v392:= L7 F 176 208 232 236 238 241 256 p6706
    have v146:= L3 F 213 245 253 (fun u0 u1 u2 => p6768 u0 u1 h124 u2)
    have v213:= L3 F 181 245 253 (fun u0 u1 u2 => p6769 u0 u1 h124 u2)
    have v846:= L3 F 117 245 253 (fun u0 u1 u2 => p6770 u0 u1 h124 u2)
    have v600:= L3 F 181 213 245 (fun u0 u1 u2 => p6774 u0 u1 u2 h124)
    have v69:= L3 F 117 213 245 (fun u0 u1 u2 => p6775 u0 u1 u2 h124)
    have v4688:= L3 F 117 181 245 (fun u0 u1 u2 => p6776 u0 u1 u2 h124)
    have v452:= L5 F 116 180 212 245 252 (fun u0 u1 u2 u3 u4 => p6788 u0 u1 u2 h114 h121 u3 u4)
    have v224:= L3 F 215 247 255 (fun u0 u1 u2 => p6801 u0 u1 h124 u2)
    have v112:= L3 F 183 247 255 (fun u0 u1 u2 => p6802 u0 u1 h124 u2)
    have v687:= L3 F 119 247 255 (fun u0 u1 u2 => p6803 u0 u1 h124 u2)
    have v463:= L3 F 183 215 247 (fun u0 u1 u2 => p6807 u0 u1 u2 h124)
    have v7066:= L3 F 119 215 247 (fun u0 u1 u2 => p6808 u0 u1 u2 h124)
    have v586:= L3 F 119 183 247 (fun u0 u1 u2 => p6809 u0 u1 u2 h124)
    have v173:= L5 F 118 182 214 247 254 (fun u0 u1 u2 u3 u4 => p6830 u0 u1 u2 h115 h121 u3 u4)
    have v5970:= L3 F 245 247 257 (fun u0 u1 u2 => p6838 u0 u1 h124 u2)
    have v1161:= L3 F 185 245 247 (fun u0 u1 u2 => p6841 u0 u1 u2 h124)
    have v731:= L3 F 233 247 257 (fun u0 u1 u2 => p6843 u0 u1 h124 u2)
    have v8717:= L3 F 121 217 247 (fun u0 u1 u2 => p6851 u0 u1 u2 h124)
    have v6059:= L3 F 233 245 257 (fun u0 u1 u2 => p6853 u0 u1 h124 u2)
    have v1429:= L3 F 121 245 257 (fun u0 u1 u2 => p6856 u0 u1 h124 u2)
    have v6741:= L3 F 121 233 245 (fun u0 u1 u2 => p6859 u0 u1 u2 h124)
    have v36:= L6 F 120 184 216 232 244 256 (fun u0 u1 u2 u3 u4 u5 => p6873 u0 u1 u2 u3 u4 h124 u5)
    have v42:= L6 F 120 184 216 232 246 256 (fun u0 u1 u2 u3 u4 u5 => p6874 u0 u1 u2 u3 u4 h124 u5)
    have v686:= L6 F 120 184 216 232 244 246 (fun u0 u1 u2 u3 u4 u5 => p6875 u0 u1 u2 u3 u4 u5 h124)
    have v85:= L6 F 120 184 216 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6876 u0 u1 u2 u3 u4 h124 u5)
    have v832:= L6 F 120 184 232 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6877 u0 u1 u2 u3 u4 h124 u5)
    have v770:= L6 F 120 216 232 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6878 u0 u1 u2 u3 u4 h124 u5)
    have v278:= L6 F 184 216 232 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6879 u0 u1 u2 u3 u4 h124 u5)
    have v7866:= L4 F 219 251 253 255 p6882
    have v1452:= L4 F 187 251 253 255 p6883
    have v767:= L4 F 123 187 251 255 p6904
    have v8673:= L4 F 221 245 251 253 p6929
    have v966:= L4 F 189 221 251 253 p6935
    have v1233:= L4 F 221 237 245 253 p6948
    have v886:= L4 F 189 237 245 253 p6949
    have v2226:= L4 F 125 221 245 253 p6952
    have v7190:= L7 F 124 188 220 236 244 253 256 p6958
    have v7192:= L7 F 124 188 236 244 250 253 256 p6962
    have v530:= L7 F 124 220 236 244 250 253 256 p6963
    have v648:= L4 F 223 239 247 255 p6990
    have v598:= L4 F 191 239 247 255 p6991
    have v646:= L4 F 127 223 247 255 p6994
    have v406:= L7 F 126 190 222 238 246 255 256 p7001
    have v548:= L7 F 126 190 222 238 250 255 256 p7002
    have v5992:= L7 F 126 190 238 246 250 255 256 p7004
    have v6903:= L4 F 241 253 255 257 p7008
    have v434:= L4 F 193 253 255 257 p7010
    have v455:= L3 F 241 255 257 (fun u0 u1 u2 => p7012 u0 h124 u1 u2)
    have v60:= L2 F 255 257 (fun u0 u1 => p7013 h112 h124 u0 u1)
    have v574:= L3 F 193 255 257 (fun u0 u1 u2 => p7014 u0 h124 u1 u2)
    have v508:= L3 F 129 255 257 (fun u0 u1 u2 => p7015 u0 h124 u1 u2)
    have v918:= L3 F 241 255 257 (fun u0 u1 u2 => p7016 h112 u0 u1 u2)
    have v711:= L4 F 193 241 255 257 p7017
    have v318:= L3 F 193 255 257 (fun u0 u1 u2 => p7019 u0 h112 u1 u2)
    have v594:= L3 F 241 253 257 (fun u0 u1 u2 => p7022 u0 h124 u1 u2)
    have v106:= L2 F 253 257 (fun u0 u1 => p7023 h112 h124 u0 u1)
    have v433:= L3 F 241 253 257 (fun u0 u1 u2 => p7026 h112 u0 u1 u2)
    have v2814:= L4 F 193 241 253 257 p7027
    have v94:= L3 F 193 253 257 (fun u0 u1 u2 => p7029 u0 h112 u1 u2)
    have v16:= L2 F 241 257 (fun u0 u1 => p7032 h112 u0 h124 u1)
    have v235:= L3 F 193 241 257 (fun u0 u1 u2 => p7033 u0 u1 h124 u2)
    have v314:= L3 F 129 241 257 (fun u0 u1 u2 => p7034 u0 u1 h124 u2)
    have v52:= L2 F 193 257 (fun u0 u1 => p7035 u0 h112 h124 u1)
    have v689:= L2 F 129 257 (fun u0 u1 => p7036 u0 h112 h124 u1)
    have v67:= L3 F 193 241 257 (fun u0 u1 u2 => p7038 u0 h112 u1 u2)
    have v910:= L3 F 129 241 257 (fun u0 u1 u2 => p7039 u0 h112 u1 u2)
    have v8010:= L6 F 21 65 87 149 193 215 p7618
    have v930:= L5 F 21 65 97 149 193 (fun u0 u1 u2 u3 u4 => p7622 u0 u1 u2 u3 u4 h112)
    have v8615:= L5 F 21 77 97 149 205 (fun u0 u1 u2 u3 u4 => p7727 u0 u1 u2 u3 u4 h112)
    have v7341:= L5 F 21 97 113 149 241 (fun u0 u1 u2 u3 u4 => p7847 u0 u1 u2 u3 h112 u4)
    have v8951:= L4 F 21 97 121 149 (fun u0 u1 u2 u3 => p7850 u0 u1 u2 u3 h112 h124)
    have v7508:= L5 F 21 113 121 149 241 (fun u0 u1 u2 u3 u4 => p7884 u0 u1 u2 u3 u4 h124)
    have v8091:= L5 F 23 65 97 151 193 (fun u0 u1 u2 u3 u4 => p8325 u0 u1 u2 u3 u4 h112)
    have v8574:= L6 F 25 41 65 153 169 193 p8693
    have v9125:= L6 F 25 65 111 153 193 239 p8994
    have v614:= L6 F 25 65 113 153 193 241 p8995
    have v9127:= L5 F 25 65 121 153 193 (fun u0 u1 u2 u3 u4 => p8998 u0 u1 u2 u3 u4 h124)
    have v483:= L5 F 25 97 113 153 241 (fun u0 u1 u2 u3 u4 => p9216 u0 u1 u2 u3 h112 u4)
    have v1326:= L5 F 25 113 121 153 241 (fun u0 u1 u2 u3 u4 => p9253 u0 u1 u2 u3 u4 h124)
    have v4003:= L5 F 37 97 113 165 241 (fun u0 u1 u2 u3 u4 => p9846 u0 u1 u2 u3 h112 u4)
    have v5011:= L6 F 41 65 85 169 193 213 p10772
    have v4866:= L5 F 41 65 97 169 193 (fun u0 u1 u2 u3 u4 => p10777 u0 u1 u2 u3 u4 h112)
    have v5288:= L5 F 41 85 97 169 213 (fun u0 u1 u2 u3 u4 => p10933 u0 u1 u2 u3 u4 h112)
    have v2626:= L5 F 47 65 97 175 193 (fun u0 u1 u2 u3 u4 => p12266 u0 u1 u2 u3 u4 h112)
    have v521:= L5 F 55 65 97 183 193 (fun u0 u1 u2 u3 u4 => p13485 u0 u1 u2 u3 u4 h112)
    have v3650:= L5 F 55 65 121 183 193 (fun u0 u1 u2 u3 u4 => p13492 u0 u1 u2 u3 u4 h124)
    have v7616:= L5 F 61 65 97 189 193 (fun u0 u1 u2 u3 u4 => p14161 u0 u1 u2 u3 u4 h112)
    have v7805:= L5 F 61 65 121 189 193 (fun u0 u1 u2 u3 u4 => p14168 u0 u1 u2 u3 u4 h124)
    have v4372:= L4 F 61 97 121 189 (fun u0 u1 u2 u3 => p14389 u0 u1 u2 u3 h112 h124)
    have v3964:= L5 F 63 97 113 191 241 (fun u0 u1 u2 u3 u4 => p14686 u0 u1 u2 u3 h112 u4)
    have v7641:= L5 F 65 73 97 193 201 (fun u0 u1 u2 u3 u4 => p14803 u0 u1 u2 u3 u4 h112)
    have v269:= L5 F 65 85 97 193 213 (fun u0 u1 u2 u3 u4 => p14893 u0 u1 u2 u3 u4 h112)
    have v4531:= L5 F 65 85 121 193 213 (fun u0 u1 u2 u3 u4 => p14900 u0 u1 u2 u3 u4 h124)
    have v5593:= L6 F 65 85 125 193 213 253 p14902
    have v347:= L5 F 65 87 97 193 215 (fun u0 u1 u2 u3 u4 => p14908 u0 u1 u2 u3 u4 h112)
    have v815:= L6 F 65 93 113 193 221 241 p14939
    have v4504:= L5 F 65 93 121 193 221 (fun u0 u1 u2 u3 u4 => p14942 u0 u1 u2 u3 u4 h124)
    have v7705:= L5 F 65 95 97 193 223 (fun u0 u1 u2 u3 u4 => p14947 u0 u1 u2 u3 u4 h112)
    have v4465:= L5 F 65 95 121 193 223 (fun u0 u1 u2 u3 u4 => p14954 u0 u1 u2 u3 u4 h124)
    have v931:= L5 F 65 97 105 193 233 (fun u0 u1 u2 u3 u4 => p14959 u0 u1 u2 u3 h112 u4)
    have v721:= L5 F 65 97 111 193 239 (fun u0 u1 u2 u3 u4 => p14961 u0 u1 u2 u3 h112 u4)
    have v306:= L5 F 65 97 113 193 241 (fun u0 u1 u2 u3 u4 => p14962 u0 u1 u2 u3 h112 u4)
    have v5341:= L5 F 65 97 119 193 247 (fun u0 u1 u2 u3 u4 => p14964 u0 u1 u2 u3 h112 u4)
    have v228:= L4 F 65 97 121 193 (fun u0 u1 u2 u3 => p14965 u0 u1 u2 u3 h112 h124)
    have v4041:= L5 F 65 97 123 193 251 (fun u0 u1 u2 u3 u4 => p14966 u0 u1 u2 u3 h112 u4)
    have v4050:= L5 F 65 97 127 193 255 (fun u0 u1 u2 u3 u4 => p14968 u0 u1 u2 u3 h112 u4)
    have v537:= L5 F 65 113 121 193 241 (fun u0 u1 u2 u3 u4 => p14999 u0 u1 u2 u3 u4 h124)
    have v1176:= L5 F 77 97 113 205 241 (fun u0 u1 u2 u3 u4 => p16017 u0 u1 u2 u3 h112 u4)
    have v637:= L5 F 85 97 113 213 241 (fun u0 u1 u2 u3 u4 => p16426 u0 u1 u2 u3 h112 u4)
    have v4428:= L4 F 85 97 121 213 (fun u0 u1 u2 u3 => p16429 u0 u1 u2 u3 h112 h124)
    have v1328:= L5 F 85 113 121 213 241 (fun u0 u1 u2 u3 u4 => p16463 u0 u1 u2 u3 u4 h124)
    have v1195:= L5 F 95 97 113 223 241 (fun u0 u1 u2 u3 u4 => p16766 u0 u1 u2 u3 h112 u4)
    have v2255:= L4 F 97 109 121 237 (fun u0 u1 u2 u3 => p16843 u0 u1 u2 h112 u3 h124)
    have v2261:= L4 F 97 111 121 239 (fun u0 u1 u2 u3 => p16851 u0 u1 u2 h112 u3 h124)
    have v636:= L5 F 97 113 117 241 245 (fun u0 u1 u2 u3 u4 => p16856 u0 u1 u2 h112 u3 u4)
    have v3940:= L5 F 97 113 119 241 247 (fun u0 u1 u2 u3 u4 => p16857 u0 u1 u2 h112 u3 u4)
    have v326:= L4 F 97 113 121 241 (fun u0 u1 u2 u3 => p16858 u0 u1 u2 h112 u3 h124)
    have v1300:= L5 F 113 121 127 241 255 (fun u0 u1 u2 u3 u4 => p17006 u0 u1 u2 u3 h124 u4)
    have v8:= L2 F 24 152 (fun u0 u1 => p17171 u0 u1 h97)
    have v3:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
    have v7246:= L4 F 44 52 172 180 p17236
    have v31:= L2 F 44 172 (fun u0 u1 => p17240 u0 u1 h97)
    have v8201:= L4 F 44 76 172 204 p17242
    have v8199:= L4 F 44 112 172 240 p17247
    have v25:= L2 F 46 174 (fun u0 u1 => p17255 u0 u1 h97)
    have v11:= L2 F 52 180 (fun u0 u1 => p17269 u0 u1 h97)
    have v9:= L2 F 54 182 (fun u0 u1 => p17282 u0 u1 h97)
    have v7:= L2 F 64 192 (fun u0 u1 => p17294 u0 u1 h97)
    have v51:= L2 F 72 200 (fun u0 u1 => p17306 u0 h97 u1)
    have v19:= L2 F 76 204 (fun u0 u1 => p17308 u0 h97 u1)
    have v22:= L2 F 78 206 (fun u0 u1 => p17310 u0 h97 u1)
    have v10:= L2 F 84 212 (fun u0 u1 => p17312 u0 h97 u1)
    have v24:= L2 F 86 214 (fun u0 u1 => p17314 u0 h97 u1)
    have v2:= L2 F 112 240 (fun u0 u1 => p17318 u0 h97 u1)
    have v0:= L2 F 124 252 (fun u0 u1 => p17322 u0 h97 u1)
    have v1:= L2 F 126 254 (fun u0 u1 => p17324 u0 h97 u1)
    have v953:= L4 F 76 84 204 212 p17335
    have v8197:= L4 F 76 112 204 240 p17338
    have v5210:= L4 F 76 124 204 252 p17340
    have v3395:= L4 F 78 86 206 214 p17343
    have v7844:= L2 F 4 516 (fun u0 u1 => p18043 u0 h66 u1)
    have v7845:= L2 F 517 1322 p18045
    have v7846:= L2 F 6 518 (fun u0 u1 => p18064 u0 h67 u1)
    have v7852:= L2 F 1323 1342 p18065
    have v7847:= L2 F 519 1342 p18066
    have v7853:= L2 F 1343 1364 (fun u0 u1 => p18089 h261 u0 u1)
    have v7854:= L2 F 1365 1384 p18109
    have v7872:= L2 F 1385 1406 (fun u0 u1 => p18133 h265 u0 u1)
    have v7873:= L2 F 1407 1426 p18153
    have v7966:= L3 F 28 156 540 p18169
    have v7558:= L2 F 1427 1446 p18174
    have v7961:= L3 F 541 1427 1448 p18177
    have v944:= L3 F 30 158 542 p18190
    have v7906:= L3 F 543 1447 1468 p18198
    have v7962:= L3 F 543 1449 1470 p18200
    have v7874:= L2 F 1469 1490 (fun u0 u1 => p18221 h273 u0 u1)
    have v7876:= L2 F 1471 1492 (fun u0 u1 => p18223 h273 u0 u1)
    have v7875:= L2 F 1491 1510 p18241
    have v7877:= L2 F 1493 1512 p18243
    have v4134:= L2 F 1511 1530 p18262
    have v7878:= L2 F 1513 1532 p18264
    have v7880:= L2 F 1531 1550 p18283
    have v7879:= L2 F 1533 1552 p18285
    have v7881:= L2 F 1551 1570 p18304
    have v7789:= L2 F 1553 1572 p18306
    have v7882:= L2 F 1571 1590 p18325
    have v7884:= L2 F 1573 1592 p18327
    have v7902:= L3 F 58 186 570 p18337
    have v7885:= L2 F 1593 1612 p18348
    have v7883:= L3 F 571 1591 1612 p18349
    have v7891:= L2 F 1613 1632 p18369
    have v7892:= L2 F 1633 1652 p18390
    have v7893:= L2 F 1653 1672 p18411
    have v7894:= L2 F 1673 1692 p18432
    have v7895:= L2 F 1693 1712 p18453
    have v7896:= L2 F 1713 1732 p18474
    have v7897:= L2 F 1733 1752 p18495
    have v7900:= L3 F 90 218 602 p18505
    have v7898:= L3 F 603 1753 1774 p18519
    have v4101:= L2 F 1775 1794 p18539
    have v945:= L2 F 100 612 (fun u0 u1 => p18547 u0 h114 u1)
    have v5152:= L2 F 1795 1814 p18560
    have v940:= L3 F 613 1795 1816 p18563
    have v779:= L2 F 102 614 (fun u0 u1 => p18568 u0 h115 u1)
    have v7857:= L2 F 1817 1836 p18583
    have v5198:= L3 F 615 1815 1836 p18584
    have v7862:= L3 F 615 1817 1838 p18586
    have v547:= L2 F 106 618 (fun u0 u1 => p18589 u0 h117 u1)
    have v834:= L3 F 619 1837 1858 p18607
    have v7861:= L2 F 619 1839 (fun u0 u1 => p18609 u0 u1 h930)
    have v827:= L2 F 1859 1878 p18627
    have v828:= L2 F 114 626 (fun u0 u1 => p18631 u0 h121 u1)
    have v829:= L2 F 627 1879 (fun u0 u1 => p18651 u0 u1 h950)
    have v552:= R v471 v297 70
    have v777:= R v38 v6 80
    have v654:= R v62 v100 55
    have v432:= R v361 (R v197 v7093 129) 177
    have v405:= R v21 v7322 92
    have v266:= R (R v231 v37 116) v16 128
    have v590:= R v405 v592 75
    have v916:= R v7669 (R v17 v7668 92) 75
    have v268:= R v88 (R v65 v7855 122) 74
    have v842:= R v265 v204 18
    have v243:= R (R v405 v4 108) v6 80
    have v169:= R (R v139 v37 116) v76 88
    have v628:= R v695 v401 142
    have v212:= R (R v21 v4 108) v6 80
    have v151:= R (R v24 v2274 43) v707 107
    have v324:= R (R v139 v2277 116) v76 88
    have v230:= R (R v75 v94 128) v71 80
    have v755:= R (R v255 v332 82) v217 88
    have v518:= R (R v25 v3347 87) v747 23
    have v159:= R v62 (R v82 v91 191) 184
    have v578:= R v230 v532 94
    have v753:= R v123 v754 118
    have v850:= R (R (R v38 v174 110) v94 128) v71 80
    have v424:= R (R (R v1085 (R v21 (R v200 v9103 106) 108) 74) v14 80) v756 92
    have v579:= R v230 v313 94
    have v875:= R v75 (R v800 v4692 95) 128
    have v462:= R (R v9 (R v8 v589 76) 91) v151 27
    have v837:= R v50 v298 79
    have v215:= R v837 v5218 93
    have v854:= R v177 v41 31
    have v312:= R v178 v257 54
    have v954:= R (R v8199 (R v8197 v8198 38) 22) (R (R v8201 v697 38) v8203 22) 56
    have v580:= R v8206 v954 54
    have v740:= R v484 (R v279 v8213 111) 123
    have v447:= R (R v50 v943 79) v8325 93
    have v728:= R v83 v151 11
    have v120:= R v113 (R v75 v643 94) 95
    have v198:= R (R v113 v12 92) v14 80
    have v435:= R (R (R (R (R v33 v2224 58) v2226 126) v704 46) v160 54) v29 30
    have v835:= R (R (R (R v953 v836 38) v8208 102) v353 42) v2326 106
    have v595:= R (R v113 v711 128) v18 88
    have v510:= R (R v33 v165 58) v206 46
    have v176:= R (R v50 v263 78) v528 93
    have v607:= R v149 v66 35
    have v78:= R v31 (R v11 (R v5038 v825 18) 26) 22
    have v287:= R (R v31 v825 22) v738 86
    have v849:= R (R (R v45 v532 94) v94 128) v290 88
    have v446:= R (R v50 v821 78) v820 93
    have v247:= R (R v38 v154 110) v32 108
    have v400:= R v695 v701 78
    have v757:= R v231 v455 128
    have v365:= R v757 v13 104
    have v363:= R (R v231 v67 128) v13 104
    have v323:= R v398 (R v197 v672 129) 141
    have v830:= R v43 v61 184
    have v533:= R v178 v141 166
    have v859:= R v179 v55 64
    have v593:= R (R v84 v121 64) v214 55
    have v733:= R v832 (R v42 v5181 108) 122
    have v357:= R (R v123 v16 128) v37 116
    have v833:= R v113 v574 128
    have v170:= R (R (R (R v5210 v5211 102) v835 126) v836 38) v5215 62
    have v841:= R v348 v137 111
    have v236:= R (R (R v40 v13 104) v67 128) v71 80
    have v250:= R (R v833 v215 95) v71 80
    have v664:= R v7 v854 32
    have v851:= R v2 (R (R (R v19 (R (R v435 v830 190) v160 54) 38) v154 102) v142 64) 56
    have v99:= R v831 (R v175 v858 80) 104
    have v729:= R (R v859 (R v82 v288 191) 160) v100 55
    have v667:= R v10 (R (R v88 (R v99 (R (R (R v50 v259 79) v192 109) v311 78) 111) 74) v5976 108) 106
    have v862:= R v464 v380 104
    have v15:= R v51 v862 100
    have v232:= R v7 (R v113 v67 128) 96
    have v181:= R (R v50 v6440 79) v583 93
    have v794:= R v19 v160 38
    have v77:= R (R (R v0 v794 62) v154 102) v147 126
    have v879:= R v33 v184 190
    have v880:= R v86 v879 160
    have v227:= R v0 (R v7 (R (R (R v11 (R v880 v29 30) 26) v69 58) v600 90) 32) 62
    have v899:= R v50 v573 79
    have v153:= R v3 v64 84
    have v352:= R v51 v6568 100
    have v180:= R v19 (R v480 v92 104) 102
    have v425:= R v49 (R v180 v132 38) 46
    have v409:= R v51 (R v464 v119 104) 100
    have v284:= R v3 v139 84
    have v396:= R (R (R (R v409 (R v3 (R v2 (R v31 (R (R (R (R (R v265 (R v43 v376 184) 150) v204 18) v258 54) v692 30) v6722 52) 22) 56) 20) 36) v290 86) v18 120) v129 84
    have v328:= R v22 v632 103
    have v249:= R (R v859 v29 30) v41 31
    have v90:= R (R v19 v878 38) v6926 102
    have v335:= R v610 v611 71
    have v465:= R v365 v360 119
    have v423:= R v51 v464 100
    have v901:= R (R v914 v394 104) v319 119
    have v285:= R v914 (R v915 v340 71) 104
    have v286:= R v25 (R v927 v747 19) 23
    have v935:= R v352 v7671 108
    have v883:= R v51 (R v935 v618 116) 100
    have v936:= R v529 v562 104
    have v470:= R v51 (R v936 v7673 116) 100
    have v44:= R (R (R v3 (R v10 v883 106) 84) v603 20) v58 36
    have v669:= R v10 (R v51 (R (R v464 v7666 108) v380 104) 100) 106
    have v219:= R v75 (R v113 (R v899 v643 93) 95) 94
    have v427:= R v2 v43 56
    have v893:= R v22 v607 39
    have v540:= R (R (R v1 (R v25 v360 87) 127) v295 23) v41 63
    have v773:= R v24 (R (R (R v173 v598 127) v734 91) v8332 59) 43
    have v620:= R v51 (R v529 v119 104) 100
    have v140:= R (R v2 (R (R v3 (R (R v620 v467 116) (R (R (R v3 (R v2 v261 56) 20) v18 120) v129 84) 36) 20) v129 84) 56) v18 120
    have v27:= R v10 (R (R (R v585 v8346 74) v39 108) v600 122) 106
    have v329:= R v22 (R (R v22 (R v335 v394 104) 103) v7843 119) 103
    have v714:= R v22 (R (R (R v915 v118 111) v8432 119) v611 71) 103
    have v117:= R (R v352 v467 116) v261 36
    have v718:= R (R v407 v66 35) v190 47
    have v35:= R v10 (R (R v65 v147 110) v146 122) 106
    have v717:= R (R (R v22 (R v285 (R (R (R v2 (R (R v84 v356 64) (R (R (R (R v19 (R v31 (R v552 v6816 104) 86) 102) v894 118) v258 22) v160 38) 54) 56) v319 120) v482 55) 119) 103) v627 111) v190 39
    have v461:= R (R v939 v380 104) v618 116
    have v929:= R v285 v118 111
    have v626:= R (R (R v1 (R v22 v901 103) 127) v190 39) v276 63
    have v155:= R v626 v627 111
    have v492:= R (R v22 (R v25 (R v335 v98 104) 87) 103) v281 119
    have v659:= R v2 (R (R v492 v214 23) v654 39) 56
    have v73:= R (R v352 v384 36) v1417 116
    have v74:= R v24 (R v841 v224 123) 107
    have v661:= R (R v2 (R v38 (R v43 v77 54) 110) 56) (R (R v19 (R v43 v160 54) 38) v92 102) 104
    have v499:= R (R v2 (R (R v661 v6 80) v32 108) 56) v60 128
    have v662:= R v99 v171 111
    have v665:= R v1 (R v3 (R (R (R (R v42 (R v36 (R v139 (R (R (R (R v173 v662 107) v128 110) v115 59) v1475 91) 83) 122) 123) v140 88) v52 128) v336 116) 84) 63
    have v496:= R v22 v285 103
    have v161:= R (R v496 v281 119) v100 39
    have v663:= R v2 (R (R (R v84 v161 55) v1497 111) v77 54) 56
    have v196:= R v3 (R v1503 (R v64 (R (R v286 v395 87) v337 91) 88) 83) 84
    have v666:= R (R v74 (R v42 (R v36 (R (R (R v83 (R v99 v216 111) 79) v128 110) v497 107) 122) 123) 43) v60 128
    have v397:= R (R v8 (R (R (R v10 (R (R v2 (R (R v3 (R (R (R v17 (R v21 (R (R v196 (R v78 (R (R v139 (R (R (R v2 (R (R v8 (R v10 (R (R (R v3 (R (R v11 (R (R (R (R v21 (R v196 (R (R v17 (R (R (R v0 (R v1 (R (R v7 (R v664 (R (R (R (R (R v1 (R v42 (R v36 (R (R (R (R v173 (R (R (R v1 (R v99 (R v38 (R (R (R (R (R (R v22 (R v2 v729 56) 39) v13 120) v437 47) v359 103) v239 64) v41 31) 104) 111) 63) v5970 128) v224 127) 107) v128 110) v495 91) v115 59) 122) 123) 63) (R v162 (R (R v65 v69 122) v663 110) 58) 128) v47 184) v248 154) v29 30) 160) 32) v665 96) 63) 62) v35 126) v116 10) 74) v287 18) 82) 75) v6 80) v336 116) v34 92) 26) v27 90) 84) v117 20) v32 108) 106) 76) v44 12) 56) v666 127) v337 91) 83) v217 88) 86) 82) v151 11) 75) 74) v336 116) v34 92) 84) v117 20) 56) v32 108) 106) v6 80) v27 90) 76) v44 12
    have v670:= R (R (R (R v1 (R v2 (R (R (R (R (R (R v43 (R v36 (R v85 (R (R (R (R (R v173 (R (R (R v50 v210 79) v120 93) v249 32) 107) v495 91) v115 59) v396 88) v47 160) 123) 116) 184) v128 122) v110 109) v77 54) v6 80) v32 108) 56) 63) v52 128) v12 92) v107 78
    have v677:= R (R (R v8 (R v10 (R (R (R v0 (R (R v11 (R v2 (R v1 (R (R v7 (R v664 (R (R (R (R (R v179 (R v62 v47 184) 160) v659 55) v47 184) v41 31) v29 30) 160) 32) (R v1 (R (R (R v8 (R v10 (R (R (R v0 (R (R v11 (R v2 (R (R (R (R v17 (R v21 (R (R v669 (R v99 (R v38 (R (R (R v22 (R (R v654 (R (R (R (R (R v149 (R (R v75 (R (R v24 v667 107) v66 43) 94) v120 93) 35) v249 32) v218 167) v47 160) v668 47) 184) v100 55) 39) v98 103) v119 88) 104) 111) 36) v670 110) 75) 74) v12 92) v52 128) v6 80) 56) 26) v27 90) 62) v35 126) v32 108) 106) 76) v44 12) v397 52) 63) 96) 63) 56) 26) v27 90) 62) v35 126) v32 108) 106) 76) v44 12) v397 52
    have v671:= R (R v219 v119 88) v282 109
    have v676:= R (R (R v99 (R v38 v671 104) 111) (R (R (R (R v250 (R v36 v396 116) 88) v128 122) v110 109) v60 128) 110) v60 128
    have v678:= R v677 (R (R (R (R v8 (R v10 (R (R (R v0 (R (R v11 (R v2 (R (R (R v499 (R v17 (R v21 (R (R (R (R (R (R (R (R (R v676 (R (R v179 (R (R (R (R v65 (R v99 (R (R (R (R v675 (R v83 v1675 91) 25) v93 79) v137 107) v69 58) 111) 122) (R v0 (R (R v10 (R (R (R (R (R v220 (R v33 (R v19 (R (R v1657 (R v178 (R (R (R v398 (R (R (R v197 (R v1647 v111 36) 3) v1650 162) v672 129) 141) v1654 2) v673 45) 34) 37) v399 50) 38) 58) 61) v400 14) v154 102) v77 54) v96 46) 106) v29 30) 62) 110) v1685 29) v1687 15) 31) v29 30) 32) v151 11) v107 78) v116 10) v498 154) v401 142) v141 166) v61 190) v47 160) 75) 74) 184) v12 92) v6 80) 56) 26) v27 90) 62) v35 126) v32 108) 106) 76) v44 12) v397 52) v60 128) 127
    have v342:= R (R (R v38 (R v180 v138 70) 104) v160 38) v77 110
    have v412:= R v2 (R v62 v659 55) 56
    have v696:= R (R (R v8 (R (R (R v1 (R (R (R v17 (R v21 (R (R v36 (R v85 (R (R (R (R v173 (R v198 (R (R (R (R v679 v181 87) v1755 31) v210 79) v120 93) 95) 107) v495 91) v115 59) v396 88) 123) 116) v128 122) 75) 74) v32 108) v6 80) 63) v52 128) v12 92) 76) v95 78) v110 109
    have v87:= R v3 v63 20
    have v503:= R v7 (R (R v10 (R (R v88 (R v99 (R v38 (R v671 v107 78) 104) 111) 74) v32 108) 106) v6 80) 96
    have v690:= R (R (R (R v1 (R v7 (R (R v503 (R v7 (R (R (R v250 (R (R v409 v87 36) v129 84) 88) v110 109) v95 78) 96) 110) v12 92) 96) 127) v142 32) v689 128) v121 63
    have v411:= R (R v8 (R (R v10 (R (R (R v11 (R (R (R v8 (R v10 (R (R (R v0 (R v2 (R (R (R v8 (R v10 (R (R (R v0 (R (R v11 (R v2 (R (R (R (R v677 (R (R (R v7 (R (R v86 (R v661 v47 184) 160) v29 30) 32) v678 96) v60 128) 127) v397 52) (R (R v8 (R v10 (R (R (R v0 (R (R v11 (R v2 (R (R (R (R (R v195 (R (R v43 (R (R (R v65 (R v19 (R (R v247 v92 104) v1429 128) 102) 122) v160 38) v77 110) 54) v658 184) 188) v73 52) v150 58) (R (R v24 v491 43) (R (R (R (R v1 v841 127) v5400 123) v491 43) v744 63) 107) 59) v6 80) 56) 26) v27 90) 62) v35 126) v32 108) 106) 76) v44 12) 60) v6 80) 56) 26) v27 90) 62) v35 126) v32 108) 106) 76) v44 12) v690 64) 56) 62) v35 126) v32 108) 106) 76) v44 12) (R (R (R (R v3 (R v7 (R (R (R v17 (R v21 (R v198 (R (R v75 (R (R (R (R (R v50 (R v83 (R v667 v110 110) 107) 109) v202 79) v504 91) v151 11) v107 78) 94) v120 93) 95) 75) 74) v52 128) v129 88) 96) 84) v1960 92) v101 32) v410 20) 28) 26) v27 90) v32 108) 106) v6 80) 76) v44 12
    have v89:= R (R (R (R v75 (R v31 v290 86) 88) v692 22) v693 94) v29 32
    have v698:= R v291 v47 160
    have v341:= R (R (R (R (R (R v219 (R v198 (R (R v83 v504 91) v192 107) 95) 109) v6 80) v52 128) v12 92) v151 11) v216 79
    have v512:= R (R v8 (R v10 (R (R (R v0 (R (R v11 (R v1 (R (R v7 (R (R (R v412 v698 184) v29 30) v41 31) 32) (R v10 (R (R v8 (R (R (R v88 (R (R v1 (R (R v0 (R (R v11 (R v2 (R (R (R (R v99 (R v38 (R (R (R (R v21 (R v22 (R (R v292 (R (R v341 v249 32) v47 160) 184) v100 55) 39) 75) v98 103) v119 88) v342 54) 104) 111) v12 92) v52 128) v6 80) 56) 26) v27 90) 62) v35 126) 63) v107 78) 74) (R v1 (R (R v8 (R v10 (R (R (R v0 (R (R v11 (R v2 (R (R (R v7 (R (R (R v43 v698 184) v29 30) v41 31) 32) (R v10 (R v2 (R (R v1 (R (R v8 (R (R (R v0 (R (R v11 (R v411 (R (R (R (R (R (R v696 (R (R v43 (R v179 v47 160) 184) v41 31) 32) (R v2 (R (R (R v0 (R (R (R (R v0 (R v2 (R (R v43 v7848 64) v77 54) 56) 62) v147 126) (R v33 v61 190) 184) v694 58) 62) v96 46) v77 54) 56) 60) v89 30) v12 92) v52 128) v6 80) 44) 26) v27 90) 62) v35 126) v32 108) 76) v44 12) 63) v77 54) 56) 106) 96) v77 54) 56) 26) v27 90) 62) v35 126) v32 108) 106) 76) v44 12) 63) 110) v32 108) 76) v44 12) 106) 96) 63) 26) v27 90) 62) v35 126) v32 108) 106) 76) v44 12
    have v710:= R v7 (R (R v43 (R v86 v47 160) 184) v29 30) 32
    have v426:= R v2 (R (R v8 (R v10 (R (R v411 (R (R (R v8 (R v2 (R v10 (R (R (R v0 (R (R (R v8 (R v10 (R (R (R v0 (R (R v11 (R v411 (R (R v2 (R (R (R v8 (R v10 (R (R (R v0 (R (R v11 (R v2 (R (R v512 (R (R (R (R v65 (R v88 (R v99 (R v38 (R (R (R (R (R (R (R (R v710 (R v50 (R (R v11 (R v8 (R (R (R (R (R v499 (R (R v21 (R v45 (R (R (R (R v162 (R v83 (R v31 (R (R (R (R v3 v255 84) v204 20) v337 83) v78 82) 22) 91) 18) v256 86) v151 11) v498 154) 94) 75) v89 30) 184) v215 95) v12 92) v32 108) v6 80) 76) 26) v60 128) 93) 96) v119 88) v93 79) v282 109) v137 107) v107 78) v116 10) v69 58) 104) 111) 74) 122) (R v10 (R v2 (R (R v8 (R (R (R (R v0 (R v512 (R (R (R (R v11 (R v710 (R v2 (R (R v8 (R v10 (R (R (R v411 (R (R v11 (R (R v0 (R v512 (R (R (R v499 (R (R (R (R (R v33 (R v678 v694 60) 58) v61 190) v89 30) v342 54) v96 46) 184) v12 92) v60 128) 127) 62) v35 126) 26) v27 90) 44) v6 80) v32 108) 106) 76) v44 12) 56) 96) 26) v27 90) v342 54) v60 128) 127) 62) v35 126) v6 80) v32 108) 76) v44 12) 56) 106) 110) v342 54) v60 128) 127) v6 80) 56) 26) v27 90) 62) v35 126) v32 108) 106) 76) v44 12) (R (R (R v3 (R (R (R v17 (R v21 (R v196 (R (R (R v78 (R (R (R v139 (R (R (R (R v1 (R (R v7 (R (R (R v291 (R (R (R v403 (R v162 (R (R v686 v69 122) v115 123) 58) 59) v502 155) v248 154) 160) v41 31) v29 30) 32) v665 96) 63) v666 127) v518 19) v337 91) 83) v217 88) v287 18) 86) v151 11) v116 10) 82) 75) 74) v336 116) v34 92) 84) v117 20) v2486 60) 52) 56) v6 80) 44) 26) v27 90) 62) v35 126) v32 108) 106) 76) v44 12) v690 64) 62) v35 126) v32 108) 106) 56) 76) v44 12) (R (R (R (R (R (R v8 (R (R v10 (R (R (R (R (R (R v11 (R v0 (R (R (R v3 (R v7 (R (R (R (R (R v21 v5190 12) v14 80) (R v17 (R (R (R (R v99 v696 110) v341 111) v676 127) v107 78) 74) 75) v52 128) v129 88) 96) 84) v101 32) v410 20) 62) 26) v2528 60) v422 92) v35 126) v27 90) v32 108) 106) v6 80) 76) v44 12) (R v11 (R v0 (R (R (R (R (R v1 (R v7 (R v3 (R v503 (R (R (R v250 v110 109) v95 78) v129 88) 110) 84) 96) 127) v410 20) v142 32) v689 128) v121 63) 62) 26) 64) v422 92) v35 126) v27 90) 28) 44) v32 108) 106) 76) v44 12) 56
    have v296:= R v87 v129 84
    have v715:= R v17 v128 74
    have v520:= R v36 v715 122
    have v145:= R (R (R v31 (R v19 (R v180 v297 70) 102) 86) v160 38) v258 22
    have v724:= R (R (R v722 v723 118) v297 86) v138 104
    have v726:= R (R (R v425 (R v19 v724 102) 70) v132 38) v725 47
    have v522:= R v2 (R v0 (R (R (R (R v33 v726 46) v104 176) v61 190) v145 54) 62) 56
    have v732:= R v49 v104 176
    have v736:= R v1 (R v0 (R v2 (R (R (R (R (R v7 (R v249 (R v84 v47 184) 160) 32) (R v2 (R v1 (R (R (R (R (R (R (R (R v0 (R v8 (R (R (R (R (R (R (R (R v2 v84 56) (R (R (R v33 (R v24 (R (R (R v279 (R (R v36 (R v50 (R v120 v396 88) 93) 116) v210 79) 75) v150 60) v69 122) 107) 58) (R v732 v276 47) 43) v61 190) 184) (R v249 (R (R (R (R v49 (R v84 (R v220 v2785 61) 55) 47) v184 190) v47 184) v157 176) 160) 32) (R v8 (R (R (R (R (R (R (R (R v2 (R (R v1 (R (R v15 (R (R (R (R v24 (R v348 (R v279 (R (R (R v50 (R (R v120 (R (R v17 v670 74) v140 52) 88) (R v1 (R v2 (R (R v249 (R (R (R v22 (R v84 (R v285 v721 119) 55) 103) v47 184) v729 39) 160) v41 31) 56) 63) 32) 93) v115 59) v210 79) 75) 123) 107) v2763 60) v2765 47) v130 43) 36) v32 108) 63) v77 54) 56) v95 78) v191 111) v110 109) v89 30) v12 92) v523 128) v6 80) 76) 44) v89 30) v12 92) v6 80) v32 108) 76) 62) v170 46) v77 54) v523 128) v95 78) v110 109) v161 55) v191 111) 63) 56) 96) v161 55) v191 111) v77 54) 56) 62) 63
    have v187:= R v19 (R v722 v92 104) 102
    have v439:= R v8 (R (R (R (R v3 (R v520 v336 116) 84) v73 60) v117 20) v39 108) 76
    have v751:= R v21 v202 75
    have v167:= R (R v8 (R v10 (R v2 (R v426 (R (R v2 (R v426 (R (R v8 (R v10 (R (R (R v15 (R (R (R v8 (R v10 (R (R v2 (R v426 (R (R (R v11 (R v0 (R (R v1 (R (R v65 (R v88 (R (R (R (R v7 (R v249 (R v227 (R (R (R (R (R v84 (R v425 (R (R (R (R (R v22 v610 103) v387 71) v138 104) v281 119) v100 39) 70) 55) v725 47) v429 44) v47 184) v157 176) 46) 160) 32) (R v8 (R (R (R v2 (R v0 (R v11 (R (R (R (R v15 (R (R (R (R (R (R (R (R v24 (R v427 (R (R (R (R (R v3 (R v42 (R v424 (R (R v64 (R v105 (R (R (R v162 (R v180 (R (R v33 v132 46) v428 190) 38) 154) v138 70) v287 18) 104) 82) v171 111) 75) 123) 84) v131 116) v140 88) v73 60) v117 20) 52) 107) (R v8 (R (R (R (R (R v1 (R (R v15 (R v2 (R (R (R v427 (R (R (R (R (R v3 (R v198 (R v42 (R v424 (R (R v173 v497 107) v734 91) 75) 123) 95) 84) v131 116) v140 88) v73 60) v117 20) 52) (R v1 (R (R (R v2 (R (R (R (R v43 (R (R v733 v131 116) v173 123) 52) v347 107) v228 60) v521 91) 56) v52 128) v393 59) 63) 32) v393 59) 56) 36) v32 108) 63) v116 10) v107 78) v52 128) v12 92) 76) 43) v522 184) (R (R v11 (R v0 (R (R v15 (R v2 (R (R v33 (R (R (R v162 (R v427 (R (R (R (R v3 (R v64 v287 82) 84) v131 116) v140 88) v117 20) 52) 18) v61 184) v428 154) 190) v429 46) 56) 36) v89 30) 62) 26) v6 80) 44) v89 30) v12 92) v52 128) v6 80) 36) v32 108) v145 54) v736 110) 26) 62) 56) v116 10) v107 78) 76) 96) v69 58) v145 54) 74) 122) v736 110) 63) (R (R v8 (R v10 (R (R (R v0 (R (R v11 (R v15 (R v2 (R v426 (R v74 (R (R (R v65 (R v88 (R (R (R (R (R (R v7 (R (R v86 (R v227 (R v726 v157 176) 46) 160) v29 30) 32) (R v2 (R v0 (R (R v8 (R v15 (R v74 (R (R (R v11 (R (R (R (R (R (R v43 (R (R (R (R (R v3 (R v198 (R v42 (R v424 (R (R (R v728 v224 107) v298 79) v163 91) 75) 123) 95) 84) v131 116) v140 88) v73 60) v117 20) 52) v522 184) (R v8 (R v15 (R (R v2 (R (R (R (R v43 (R v84 (R (R (R (R (R v3 (R v424 (R v64 (R v139 (R (R v83 (R v78 (R v286 (R (R (R (R v719 (R v45 v2623 94) 85) v2626 23) v720 71) v202 95) 87) 86) 79) v151 11) 83) 82) 75) 84) v721 119) v131 116) v140 88) v117 20) 55) 52) (R (R v11 (R (R (R (R v179 (R v675 (R (R (R (R v25 (R v714 v718 39) 87) v2608 11) v2610 59) v295 23) 25) 31) v346 171) v498 154) v47 160) 26) v130 44) 184) v521 91) v347 107) 56) v6 80) 36) 76) 32) v89 30) v12 92) v6 80) 26) v60 128) v130 44) 43) 36) 76) v145 54) 62) 56) 96) v145 54) v107 78) v116 10) v69 58) 74) 122) (R v8 (R (R v15 (R v74 (R (R (R (R v7 (R (R v86 (R (R (R v49 v717 47) v47 184) v157 176) 160) v29 30) 32) (R v8 (R (R (R (R (R (R v74 (R v2 (R (R (R (R (R (R v423 (R (R (R (R v250 v296 88) (R v2 (R v43 (R (R (R v179 (R v49 (R (R (R v25 v714 87) v190 39) v295 23) 47) 31) v104 176) v47 160) 184) 56) 32) v130 44) (R (R v520 v131 116) v73 60) 52) 36) v716 104) v110 109) v95 78) v77 54) v170 46) 56) 43) v32 108) v89 30) v12 92) v60 128) v6 80) 76) 96) v170 46) v130 44) 43) 36) v32 108) 76) 110) v130 44) 43) 48) 56) 36) 26) v27 90) 62) v35 126) v32 108) 106) 76) v44 12) 127) 62) 26) v35 126) v27 90) 48) 56) v32 108) 106) 76) v44 12) (R (R (R (R v11 (R v0 (R (R (R (R v3 (R v7 (R (R (R (R v17 (R v21 (R v198 (R v75 (R (R (R (R (R (R v430 (R v50 (R (R v65 (R (R v105 (R (R (R v180 (R (R v33 (R (R (R v3086 (R (R v196 (R v427 v131 52) 116) v738 82) 18) v61 184) v428 154) 190) v132 46) 38) v138 70) v69 58) 104) v145 54) 122) v110 110) 109) 86) v202 79) v341 111) v107 78) v116 10) v120 93) 94) 95) 75) 74) v89 30) v52 128) v129 88) 96) 84) v3119 25) v101 32) v410 20) 62) 26) v422 92) v35 126) v27 90) 28) 36) v6 80) v32 108) 106) 76) v44 12) 48) 56) (R (R (R (R v7 (R v0 (R v1 (R (R (R (R (R (R v65 (R v3 (R (R (R (R (R v75 (R v113 (R v837 v528 93) 95) 94) v434 128) (R v409 v63 36) 88) v3468 78) v535 109) 20) 110) (R v10 (R (R (R (R (R (R v7 (R v0 (R v1 (R (R (R (R (R v833 v229 92) (R v75 (R v65 (R (R v176 v535 109) v298 79) 110) 94) 95) v146 122) v129 88) v14 80) 127) 126) 96) v8768 128) v304 63) v356 62) v208 32) v39 108) 106) 84) v146 122) v12 92) v14 80) v39 108) 127) 126) 96) v304 63) v356 62) v208 32) 64) 48) 56) 106) 76) v44 12
    have v264:= R v87 v37 84
    have v536:= R v36 v264 116
    have v764:= R v19 (R v0 (R (R v31 (R (R v265 (R (R (R v3 v357 84) v204 20) v358 118) 18) v417 54) 22) v13 104) 62) 38
    have v758:= R v33 (R (R v536 v150 60) v69 122) 58
    have v538:= R v87 v357 84
    have v759:= R v538 v90 118
    have v539:= R v87 v266 84
    have v305:= R (R (R v25 v329 87) v214 23) v100 39
    have v542:= R v8 (R (R (R (R (R (R (R v38 (R (R v0 (R (R v114 (R (R v1 v305 63) (R (R (R v8 (R (R (R v38 (R v40 (R (R v15 (R (R (R (R v22 (R v50 (R (R v25 (R (R (R (R v760 (R (R v25 (R v8 (R v760 (R v21 (R (R v83 v337 91) v151 11) 75) 83) 76) 87) (R (R (R v3 (R v3245 v3246 19) 20) v34 84) v56 91) 92) 83) (R (R (R (R v392 v264 116) v358 118) v541 86) v267 88) 85) v761 95) v267 88) 87) v164 23) 93) 39) v93 79) v118 103) (R (R (R v40 v137 111) v918 128) v13 104) 107) 36) v125 109) 111) 110) v13 104) v6 80) 76) v16 128) v762 119) 127) 55) v342 54) 62) v95 78) 110) v247 102) v13 104) v16 128) v6 80) v39 108) (R (R (R (R (R v38 (R (R v0 (R v15 (R (R (R (R v7 (R (R (R v291 (R (R (R v25 (R v539 v267 88) 87) v540 119) v295 23) 31) v29 30) v101 28) 32) (R (R v15 (R (R (R (R v0 (R (R (R (R v0 (R (R v758 v61 190) v89 30) 62) v16 128) v759 54) v13 104) 62) v18 88) v12 92) v6 80) 36) v39 108) 96) (R (R (R v15 (R (R (R (R (R v19 (R v38 (R (R v0 (R v40 (R (R v7 (R (R v86 v29 30) v101 28) 32) (R (R (R (R (R v219 (R (R v536 v435 122) v537 60) 32) v12 92) v18 88) v125 109) v61 190) 96) 111) 62) v95 78) 110) 38) v247 102) v13 104) v16 128) v6 80) 36) v39 108) v47 160) 56) v47 160) 36) 62) v96 46) 110) v13 104) v39 108) v6 80) v16 128) 184) 76
    have v765:= R (R (R (R (R (R v50 (R v45 (R (R v538 v358 118) v256 86) 94) 93) v215 95) v93 79) v13 104) v18 88) v16 128
    have v766:= R (R v8 (R (R (R (R v38 (R (R (R v40 (R (R (R v219 (R (R v266 (R v21 (R v17 (R v494 (R (R (R (R (R v83 (R v36 v3650 60) 91) v359 107) v128 122) v216 79) v151 11) 103) 74) 75) 119) v37 116) 32) v18 88) v125 109) 111) v12 92) v95 78) 110) v13 104) v39 108) v6 80) 76) v16 128
    have v768:= R (R v22 (R v0 (R v7 (R (R (R (R v543 (R (R (R v149 (R v3719 (R v33 (R v220 (R (R (R (R (R (R (R (R v3705 (R v361 v3704 177) 189) v767 125) v399 50) v3710 57) v673 45) v3713 53) v3715 51) v362 63) 61) 58) 37) 55) v184 190) v3724 167) 160) v295 31) v101 28) v29 30) 32) 62) 39) v630 29
    have v769:= R (R v173 (R (R (R v82 (R v22 (R (R (R v25 (R v231 v267 88) 87) v6351 119) v362 23) 39) 55) v359 103) v437 47) 107) v115 59
    have v775:= R (R (R v50 (R v45 v256 94) 93) v215 95) v93 79
    have v545:= R (R v31 (R v538 v771 88) 86) v417 22
    have v320:= R (R v36 v150 60) v69 122
    have v366:= R (R (R (R v1 (R v25 (R v365 v267 88) 87) 127) v540 119) v295 23) v41 63
    have v386:= R v0 (R v33 (R (R (R v31 (R v123 v771 88) 86) v90 118) (R (R v33 v416 30) v417 54) 22) 54) 62
    have v440:= R (R v8 (R (R v11 (R v10 (R (R v167 (R (R (R (R (R v15 (R v40 (R v38 (R (R v0 (R (R (R (R v19 (R (R v11 (R (R v8 (R (R (R (R (R v19 (R (R v0 (R v15 (R (R v11 (R (R (R v8 (R (R (R (R v38 (R (R (R v0 (R v40 (R v15 (R (R v7 (R (R (R (R v1 (R (R v543 (R (R (R v33 (R (R (R (R v36 (R v770 (R v769 v56 91) 123) 92) v264 116) v150 60) v69 122) 58) v288 191) v184 190) 160) v41 31) 63) (R v8 (R v15 (R (R (R (R v38 (R v40 (R (R v74 (R (R (R (R v22 (R v50 (R (R (R v25 (R v15 (R (R (R v539 v360 119) v267 88) v13 104) 36) 87) v768 23) v66 35) 93) 39) v93 79) v118 103) v205 47) 43) v125 109) 111) 110) v13 104) v6 80) v16 128) 36) 76) 127) v29 30) v101 28) 32) (R v11 (R (R (R v8 (R (R (R (R v38 (R (R v40 (R (R (R v15 (R (R (R (R v1 (R (R v25 (R (R v8 (R (R v15 (R v87 v766 84) 36) v39 108) 76) (R v87 (R (R (R v2 v266 120) v214 56) v546 119) 84) 55) 23) (R (R v8 (R (R (R (R v219 (R v11 (R v15 (R (R (R v1 (R (R v0 (R (R (R v45 (R (R v430 (R v764 (R (R v177 (R v179 (R v45 v6134 94) 30) 96) v763 160) 150) 93) (R (R v8 (R (R (R v45 (R (R v21 (R v50 v216 79) 75) v256 93) 94) v181 95) v6 80) 76) v18 88) 86) 94) v181 95) v89 30) 62) v41 31) 63) v765 127) v101 28) 36) 26) 32) v18 88) v6 80) v12 92) 76) v16 128) 87) 63) v765 127) v12 92) v18 88) 36) v247 102) v125 109) 111) v95 78) 110) v13 104) v39 108) v6 80) 76) v16 128) v542 56) 26) 96) 36) 111) 62) v96 46) v95 78) 110) v13 104) v39 108) v6 80) 76) v16 128) v542 56) 26) (R v545 v90 118) 54) 36) 62) v39 108) 38) v247 102) v13 104) v16 128) v6 80) 76) v542 56) 26) (R (R (R v7 (R (R (R (R (R v291 (R (R (R v386 (R (R (R v320 (R v770 (R (R (R (R v1 v769 63) v13 104) (R (R (R (R v74 (R (R (R (R v22 (R v50 (R (R (R v25 (R (R v231 v360 119) v267 88) 87) v768 23) v66 35) 93) 39) v93 79) v118 103) v205 47) 43) v13 104) v16 128) (R (R v3891 v90 118) v648 119) 54) 127) v56 91) 123) 92) v150 60) v69 122) 58) v288 191) v184 190) 160) v366 31) (R v8 (R (R v439 (R (R v3 v34 84) v117 20) 92) v39 108) 76) 56) v29 30) v101 28) 32) (R (R (R v8 (R (R (R (R v38 (R (R v40 (R (R v0 (R (R v15 (R (R (R (R v363 (R v123 (R (R v358 (R (R v1 (R (R v25 (R (R (R v494 (R v3 (R (R (R (R v50 (R v42 (R (R v45 v773 95) v256 94) 123) 93) v302 60) v774 79) v359 107) 20) 103) v766 84) v546 55) 23) (R v8 (R (R (R (R v45 (R (R (R v50 (R (R (R v563 v720 71) v5193 80) v454 88) 79) v3818 70) v256 93) 94) v181 95) v125 109) v12 92) 76) 87) 63) v775 127) 86) v90 54) 118) 119) v439 56) v12 92) v18 88) 36) v247 102) 62) v125 109) 111) v95 78) 110) v13 104) v39 108) v6 80) 76) v16 128) v189 116) 96) v189 116) 52) 38) v95 78) v96 46) v125 109) 62) v247 102) 110) 111) 36) v16 128) v35 126) v6 80) v13 104) 120) v39 108) 106) 26) v27 90) 76) v44 12
    have v778:= R v21 v341 75
    have v233:= R v145 v77 110
    have v780:= R v1 (R v74 (R (R (R (R v49 v626 47) v191 111) v170 46) v130 44) 43) 127
    have v549:= R v0 (R (R (R v179 (R v758 v184 190) 160) v41 31) v101 28) 62
    have v785:= R (R (R (R (R v8 (R (R v0 (R (R (R (R (R (R v15 (R (R v1 (R (R v232 (R (R v50 v751 79) v120 93) 95) v549 32) 63) (R (R v0 (R (R v74 (R (R v250 (R (R (R (R (R v49 (R (R (R v179 (R v220 (R (R v548 v4041 125) v540 119) 61) 31) v274 190) v157 160) 176) v101 28) v4050 63) v155 47) v130 44) 32) v215 95) 43) v16 128) 62) v18 88) 127) 36) v39 108) v18 88) v89 30) v12 92) v16 128) 62) v6 80) 76) v170 46) v95 78) v191 111) v110 109
    have v786:= R v87 v34 84
    have v787:= R v3 v37 84
    have v791:= R (R v8 (R v10 (R (R (R v15 (R v167 (R v440 (R (R (R (R v65 (R v88 (R (R (R (R (R (R v8 (R (R (R v105 (R (R v11 (R v0 (R v7 (R (R (R v86 (R v227 (R (R (R (R (R v162 (R v425 (R v19 (R (R v21 (R v31 (R (R (R v196 v787 116) v204 20) v78 82) 22) 75) v297 86) 102) 70) 18) v132 38) v429 44) v157 176) v248 154) 46) 160) v101 28) v29 30) 32) 62) 26) v364 47) 111) v6 80) v39 108) 76) v13 104) v16 128) v69 58) v786 92) v116 10) 74) 122) (R v8 (R (R v15 (R (R v11 (R v8 (R (R v15 (R (R v0 (R v7 (R (R (R (R v86 (R (R v780 v157 176) v549 63) 160) v16 128) v101 28) v29 30) 32) 62) v170 46) 36) v39 108) 76) 26) v786 92) 36) v39 108) 76) 110) (R (R v8 (R v10 (R (R (R v167 (R (R (R (R v440 (R (R v11 (R (R (R v105 (R v65 (R v88 (R (R (R (R (R v8 (R (R v778 v6 80) v12 92) 76) (R (R v8 (R (R (R v11 (R (R v0 (R (R (R (R v1 (R (R (R (R v8 (R (R v105 (R (R (R (R v21 v728 75) v93 79) v137 107) v12 92) 111) v6 80) 76) v13 104) v16 128) v521 91) 127) (R v11 (R (R v0 (R v8 (R (R v15 (R (R (R v549 (R (R (R v179 (R v19 (R v180 (R (R (R v162 (R v31 (R (R v21 (R (R v196 v264 116) v204 20) 75) v78 82) 22) 18) v297 86) v248 154) 70) 102) 160) v132 38) v41 31) 46) v6 80) v16 128) 36) v39 108) 76) 62) v101 28) 26) 63) v89 30) v12 92) 62) v785 110) 26) v6 80) v39 108) 76) v16 128) 32) v107 78) v116 10) v69 58) 74) 122) 111) v785 110) v18 88) 26) v27 90) 48) v13 104) v6 80) v16 128) 120) v35 126) v39 108) 106) 76) v44 12) 96) v27 90) 48) 120) 36) v35 126) v39 108) 106) 76) v44 12
    have v577:= R (R v8 (R v10 (R (R v167 (R (R (R (R v15 (R v0 (R (R (R v8 (R v10 (R (R (R v0 (R v15 (R v167 (R (R (R v791 (R (R (R v187 v545 38) (R v0 (R (R (R (R v19 v545 38) v154 102) v13 104) v90 118) 62) 110) v90 118) 54) (R (R v8 (R v10 (R (R (R v0 (R v15 (R v167 (R (R (R (R v440 (R (R v11 (R (R (R v7 (R (R (R v86 (R (R (R (R v114 (R (R v105 (R v65 (R v88 (R (R (R v227 (R (R v162 (R (R (R (R v425 (R v19 (R v187 (R (R (R (R v31 (R (R v3 (R v64 v34 92) 84) v204 20) 22) v781 116) v297 86) v421 88) 118) 102) 70) v4003 82) v132 38) v429 44) 18) v116 10) 46) v69 58) v364 47) 74) 122) 111) (R (R v780 v161 63) v191 111) 110) 55) v47 184) v157 176) v248 154) 160) v29 30) v101 28) 32) (R (R v8 (R (R v10 (R (R v167 (R (R (R (R v440 (R (R (R (R v105 (R v88 (R v778 v107 78) 74) 111) (R v8 (R (R (R (R (R v232 (R (R (R (R (R (R (R (R (R (R v50 (R (R (R (R v1 (R v776 (R v328 (R (R (R (R v114 (R v85 (R (R v82 v3940 59) v91 191) 123) 184) v128 122) v211 47) v161 55) 39) 74) 63) v3951 71) v202 75) v250 127) 79) v110 109) v191 111) v95 78) v39 108) v13 104) v326 60) v120 93) v16 128) v3964 31) 95) v306 32) v12 92) v18 88) v6 80) 76) 110) v13 104) v306 32) 48) v18 88) v12 92) v16 128) 120) v39 108) 106) v6 80) 76) v44 12) 96) v233 54) 26) v27 90) 48) v13 104) v6 80) v16 128) 120) 36) 62) v35 126) v39 108) 106) 76) v44 12) 56) v13 104) 120) 36) 62) v35 126) v39 108) 106) 76) v44 12) (R (R v791 (R (R (R v123 (R v87 v76 84) 88) v90 118) v551 56) 54) v189 116) 52) 62) 36) v16 128) v35 126) v13 104) 120) v39 108) 106) 76) v44 12
    have v370:= R v19 (R v187 v550 118) 102
    have v270:= R (R v25 v546 23) v4567 87
    have v556:= R v24 (R (R v279 v573 111) v202 75) 107
    have v57:= R v51 (R v423 v562 104) 100
    have v688:= R (R v83 v202 79) v504 91
    have v961:= R v24 v348 107
    have v388:= R (R v83 v216 79) v151 11
    have v321:= R (R (R (R v38 v147 110) v433 128) v13 104) v6 80
    have v458:= R v57 v87 36
    have v816:= R v355 v5277 151
    have v844:= R v7 (R (R v75 (R (R (R (R (R v1 (R v236 v378 48) 63) v219 111) v250 127) v110 109) v309 78) 94) v18 88) 96
    have v109:= R v777 v13 104
    have v28:= R v10 (R (R v8 (R (R v577 (R v167 (R (R v8 (R v10 (R (R v65 (R v88 (R (R v8 (R (R (R v0 (R v109 (R (R (R v7 (R v1 (R (R (R (R (R (R v24 (R (R (R v50 (R v348 v3283 111) 109) v224 123) (R v24 (R v740 v210 75) 107) 79) 107) (R v458 (R (R (R (R v8 (R (R (R v2 (R (R (R (R (R (R (R (R v7 (R v198 (R v1 (R v36 (R v42 (R (R (R (R (R v875 (R (R (R (R v0 (R v2 (R v555 (R v231 (R (R v358 v554 102) v90 54) 104) 118) 120) 62) (R v555 (R v959 v8779 82) 118) 86) v286 83) v146 126) 94) v773 119) v473 87) v163 91) v14 80) 123) 122) 127) 95) 96) v843 60) v378 63) v581 32) v39 108) v76 88) v314 128) v37 116) 120) (R v21 (R v42 v497 123) 75) 107) v37 116) 76) v314 128) v356 56) v843 60) 84) 43) v120 93) v12 92) v14 80) v18 88) 127) 96) v378 63) v581 32) 48) 62) v146 126) v314 128) 76) v107 78) 74) 122) (R (R v8 (R v167 (R v577 (R v10 (R (R (R v7 (R (R (R (R v198 (R v75 (R (R v0 (R (R v176 v751 79) v535 109) 126) (R v7 (R (R v8 (R (R v844 v12 92) v14 80) 76) v314 128) 96) 62) 94) 95) v12 92) v14 80) v18 88) 96) (R (R v10 (R v167 (R (R v8 (R v577 (R (R v0 (R (R (R (R v8 (R (R v57 v536 36) v715 122) 76) (R (R v8 (R (R v167 v458 120) v34 84) 76) v44 12) 92) v840 60) v6 80) 62) v314 128) 64) 76) v44 12) 120) 106) v35 126) 32) v314 128) 106) 64) 120) 76) v44 12) 110) 106) 76) v44 12) 120) 64) v39 108) 76) v44 12) 106
    have v852:= R (R v42 v73 60) v131 116
    have v587:= R v2 (R (R v0 (R (R v2 (R (R (R (R v43 (R v85 (R (R v33 v150 58) v61 190) 60) 184) v851 122) v96 46) v77 54) 56) v29 30) 62) v852 52) 56
    have v855:= R v24 (R v1 (R (R v407 (R v3359 (R (R v745 (R v361 v853 177) 169) v3358 51) 41) 35) (R (R v5730 (R v745 (R (R (R v361 (R v398 (R (R v82 v413 31) v5723 55) 15) 51) v5727 141) v853 177) 169) 41) v5733 35) 44) 63) 43
    have v245:= R (R (R v40 (R v22 v98 103) 104) v418 39) v419 111
    have v856:= R v15 v58 36
    have v857:= R v2 (R (R v11 (R v10 (R (R (R v15 (R (R (R (R v0 (R v19 (R (R (R v10 (R v15 (R (R (R (R v11 (R (R v9 (R (R v587 (R (R (R v1 (R v24 (R (R (R (R v9 (R v10 (R v2 (R (R (R v11 (R (R v15 (R v587 (R (R v1 (R (R (R v0 (R (R (R (R (R (R (R v43 (R v585 (R (R (R (R (R (R v220 (R v33 (R (R (R (R (R (R (R v855 (R v21 v462 75) 11) v399 50) v343 45) v441 53) v572 57) v456 29) v400 14) 58) 61) v116 10) v346 171) v401 142) v91 191) v61 190) 74) 184) v851 122) v439 52) v6 80) v96 46) v77 54) v29 30) 62) v586 59) v463 107) 63) v112 127) 123) 36) v35 126) 26) v27 90) v56 92) 56) 106) 91) v28 27) v856 12) v245 47) 43) 63) v463 107) v112 127) 123) v56 92) 91) v28 27) 26) v27 90) v6 80) v35 126) 36) 106) (R (R (R v1 (R v663 (R (R (R (R (R (R (R v585 (R (R (R v87 (R (R v0 (R (R v33 (R (R v1 (R v220 (R (R (R (R (R (R v9 (R (R v405 (R (R v222 (R v1 (R (R v855 v691 59) v680 47) 63) 31) v589 11) 75) v590 107) 91) v28 27) v456 29) v572 57) v441 53) v343 45) 61) 63) v399 50) 58) v29 30) 62) (R v86 v338 28) 12) 84) v400 14) v116 10) 74) v435 122) v346 171) v401 142) v91 191) v61 190) v47 160) 184) 63) v60 127) v52 96) 128) v29 30) 38) 62) v77 54) v154 102) v96 46) 36) v35 126) v6 80) 106) 26) v27 90) 56
    have v867:= R (R (R v10 (R v857 (R (R v2 (R (R v11 (R (R v9 (R (R v15 (R (R (R v587 (R (R (R v1 (R v24 (R (R (R (R v84 v732 184) v276 47) v130 44) v161 55) 43) 63) v463 107) v112 127) 123) v77 54) v191 111) 36) v56 92) 91) v28 27) 26) v27 90) 56) v170 46) 48) 106) v35 126) (R v857 v523 48) 128
    have v861:= R v139 v283 83
    have v864:= R v861 v395 88
    have v868:= R (R v0 v35 126) v142 62
    have v863:= R v484 v592 75
    have v30:= R v24 (R v863 v463 123) 107
    have v866:= R v2 (R v0 (R (R v38 (R (R (R v22 (R (R (R v84 (R v149 v218 167) 184) v66 35) v100 55) 39) v98 103) v245 47) 104) v145 54) 62) 56
    have v865:= R v222 (R v86 (R (R (R v25 (R v3 v864 84) 87) v272 20) v182 23) 28) 31
    have v158:= R (R v42 v112 123) v60 128
    have v869:= R v2 (R v0 (R (R (R v43 (R v84 (R (R (R (R v1 (R (R (R (R v161 (R v25 (R v22 (R v335 v817 104) 103) 87) 111) v281 119) v100 39) v593 23) 63) v158 127) v73 60) v131 116) 55) 52) v522 184) v145 54) 62) 56
    have v273:= R v669 (R v2 (R (R (R v10 (R v65 (R (R v0 (R (R v11 (R (R (R (R v9 (R v30 (R (R (R v2 (R (R (R v10 (R v65 (R (R v0 (R (R (R v11 (R (R v88 (R (R (R (R v9 (R v30 (R (R (R (R v2 (R v0 (R (R v1 (R (R (R v74 (R (R v175 (R v22 (R (R (R (R (R v50 (R (R (R v43 (R (R (R v5995 (R (R v5992 (R v149 v252 55) 119) v767 125) 61) v218 167) v61 190) 184) v852 52) v6002 95) 93) v66 35) v282 109) v93 79) v205 47) 39) 111) (R (R v831 v118 111) v98 104) 103) 43) v112 123) v60 128) 127) v145 54) 62) 56) (R v866 (R (R (R (R v84 (R (R (R (R v161 (R v25 (R v22 (R v335 v6047 104) 103) 87) 111) v281 119) v100 39) v593 23) 55) (R v0 (R (R v865 v47 160) v29 30) 62) 184) v52 96) v6059 116) 128) 63) v6 80) v56 92) 43) 91) v28 27) v69 58) v107 78) 74) v29 30) 26) v27 90) v145 54) 62) v146 126) 122) 106) v867 110) v868 64) 56) (R v869 v130 44) 48) v56 92) 43) 91) v28 27) v69 58) v29 30) 26) v27 90) 62) v146 126) 122) 106) v867 110) v868 64) 56) 36
    have v871:= R v113 v870 95
    have v872:= R (R v7 (R (R (R v9 (R (R v2 (R (R (R (R v7 (R (R (R v9 (R (R (R v30 (R (R v1 v866 63) v503 127) 43) v52 128) v56 92) 91) v28 27) v14 80) 96) v273 32) (R (R v10 (R (R (R (R (R v7 (R (R (R v11 (R (R v9 (R (R v0 (R (R (R v2 (R (R v30 (R v43 (R (R (R (R v33 (R (R (R v85 (R (R v1 (R (R (R v1 (R v22 (R v607 v100 55) 39) 63) (R (R v40 (R v219 (R (R (R v3 (R v31 v842 22) 20) v290 86) v129 84) 88) 111) v98 104) 103) v245 47) 63) v112 127) 123) v150 60) v69 122) 58) v376 150) v218 167) v61 190) 184) 43) v233 54) 56) v89 30) v52 128) 62) v56 92) 91) v28 27) 26) v27 90) v14 80) 96) v273 32) v96 46) v95 78) v110 109) 106) (R (R (R (R (R v42 (R v284 v871 83) 123) v140 88) v73 60) v117 20) v131 116) 52) 110) v52 128) 56) v56 92) 91) v28 27) v14 80) 96) v273 32
    have v596:= R v42 v871 123
    have v877:= R (R v113 v163 95) v574 128
    have v882:= R v2 (R (R (R v15 (R (R (R v7 (R (R (R v9 (R (R v2 (R (R (R v9 (R v30 (R v872 (R (R v0 (R (R v7 (R (R (R v11 (R (R v10 (R (R (R (R v65 (R v869 v69 58) 122) (R (R v7 (R (R (R v11 (R (R v9 (R (R v0 (R (R (R v10 (R v2 (R (R v872 (R v30 (R (R v43 (R (R v0 (R (R v9 (R v10 (R (R (R v33 (R (R (R v85 (R (R v1 (R v49 v276 47) 63) v112 127) 123) v150 60) v69 122) 58) v104 176) v61 190) 106) 91) v28 27) 62) v130 44) 184) v96 46) 43) 48) v233 54) 56) 106) v89 30) v52 128) 62) v56 92) 91) v28 27) 26) v27 90) v14 80) 96) v273 32) 110) v89 30) v52 128) 106) v56 92) 26) v27 90) v14 80) 96) v273 32) 62) v130 44) 48) 43) 91) v28 27) (R (R (R (R (R v3 (R v139 (R v596 v52 128) 83) 84) v140 88) v73 60) v117 20) v131 116) 52) 56) v56 92) 91) v28 27) v14 80) 96) v273 32) v35 126) 36) (R v15 (R v7 (R (R (R v9 (R (R (R v0 (R (R v1 (R v877 v296 88) 127) v121 63) 62) v35 126) v56 92) 91) v28 27) v14 80) 96) 36) 64) v273 32) 56
    have v874:= R (R v860 v283 83) v6507 95
    have v254:= R v8 v58 12
    have v48:= R (R v492 v100 39) v214 23
    have v20:= R v10 (R (R (R v8 (R v10 (R (R (R v3 v603 20) v883 84) (R v254 v882 76) 36) 106) 12) v882 76) v133 108) 106
    have v949:= R v11 v332 90
    have v923:= R v8 (R v51 v58 36) 12
    have v685:= R v472 v332 82
    have v973:= R v22 (R v2 (R v62 (R (R v1 (R (R v285 v482 119) v118 111) 127) v412 63) 55) 56) 103
    have v474:= R (R v9 (R v10 (R (R v447 v110 109) v95 78) 106) 91) v28 27
    have v616:= R v20 (R v10 (R (R v57 (R (R (R (R v9 (R (R (R (R (R (R (R v9 (R (R v20 (R (R v10 (R (R (R v0 (R (R (R (R (R v232 (R v75 (R (R (R (R v1 (R v25 (R (R v114 (R (R (R v65 (R v88 (R v38 (R (R (R (R (R v588 v311 78) v7341 10) v268 90) (R (R v9 (R (R v0 (R v20 (R v10 (R (R v11 (R (R (R v33 (R v430 (R v370 v132 38) 86) 46) v107 78) v89 30) 26) v27 90) 106) 120) 62) v383 92) 91) v28 27) 76) v636 58) 48) 74) 122) v474 110) v61 190) 184) v214 55) 23) 63) v544 87) v877 127) v120 93) 94) 95) (R v254 (R (R (R v9 (R (R v20 (R (R (R v10 (R (R (R (R v11 (R (R (R v20 (R (R (R (R v10 (R (R (R (R v38 (R (R (R v0 (R (R (R v8 (R (R v11 (R (R (R v0 (R (R (R (R v3 (R (R v17 (R (R v64 (R (R (R v33 (R v162 v428 154) 190) v287 18) v116 10) 82) v320 58) 74) v37 116) 84) v39 108) v18 88) v89 30) 62) v235 128) v12 92) 26) v14 80) 76) v63 20) v233 54) 62) v35 126) v815 46) 110) v306 48) v13 104) v133 108) 106) v16 128) v71 80) v614 12) 120) v27 90) (R (R v3 (R (R v243 (R v916 (R v139 (R v733 v134 123) 83) 74) 75) v37 116) 84) v272 20) 28) 26) v614 12) v27 90) v133 108) 106) v16 128) v18 88) 120) v383 92) 91) v28 27) v71 80) 76) 32) v13 104) v16 128) v233 54) 62) v35 126) v133 108) 106) v18 88) 120) v383 92) 91) v28 27) v71 80) (R (R (R v232 (R v38 v474 110) 95) v326 48) v537 32) 60) v71 80) v383 92) v18 88) 91) v28 27) v13 104) v16 128) 36) v133 108) 106) 120
    have v917:= R v11 (R v254 v27 76) 90
    have v477:= R v20 (R v10 (R (R v57 (R (R v9 (R (R (R v20 (R v10 (R (R v57 (R v254 (R v10 (R (R (R (R v11 (R v65 (R (R v7 (R v20 (R (R v0 (R (R (R (R v9 (R (R v109 (R (R (R v114 (R (R v1 (R v158 (R (R (R v3 (R v187 (R (R v227 v132 46) v272 28) 38) 20) v781 118) v37 84) 116) 127) v305 63) 55) (R (R v9 (R v20 (R v7 (R v10 (R (R v11 (R (R (R v86 (R (R v3 (R v21 (R v169 (R (R v42 v134 123) v37 116) 83) 75) 84) v272 20) 28) v47 160) v29 30) 26) v268 90) 106) 32) 120) 91) v28 27) 184) v483 12) 48) v6 80) 91) v28 27) v16 128) v233 54) 62) v35 126) 120) 32) v616 96) 122) 26) v268 90) (R v20 (R v10 (R (R v57 (R v917 (R v10 (R (R v19 (R (R (R v7 (R v20 (R (R (R v0 (R (R (R (R v9 (R (R v114 (R (R v1 (R (R v158 (R v85 (R (R v227 (R v3 v272 20) 28) v37 84) 122) 116) v112 123) 127) v305 63) 55) (R v7 (R (R v20 (R v10 (R (R (R v86 (R (R (R v36 v787 116) v272 20) (R (R v11 v435 26) v600 90) 122) 28) v61 190) v47 160) 106) 120) v29 30) 32) 184) 91) v28 27) v16 128) v233 54) 62) v35 126) v133 108) 120) 32) v616 96) v96 46) 38) v154 102) 106) 26) 36) v133 108) 106) 120) 110) v133 108) 106) 76) 36) v133 108) 106) 120) (R v254 v56 76) 92) (R v20 (R (R v10 (R (R (R (R (R (R v88 (R v38 (R (R (R v588 v6 76) v805 78) v7508 10) 80) 74) v268 90) (R v20 (R v10 (R (R v57 (R (R v7 (R (R v0 (R (R (R v917 (R (R (R v880 v150 58) v308 28) v29 30) 26) v96 46) v233 54) 62) v35 126) 32) v616 96) 36) v133 108) 106) 120) 110) v326 48) v13 104) v133 108) 106) v16 128) 120) 60) 91) v28 27) 36) v133 108) 106) 120
    have v633:= R v22 v929 103
    have v937:= R v36 (R v916 v128 74) 122
    have v644:= R v19 v471 102
    have v453:= R (R (R v3 v470 84) v603 20) v58 36
    have v389:= R v8 v453 12
    have v293:= R v20 v389 120
    have v275:= R v20 (R (R v9 (R v10 (R (R v57 (R v30 v130 43) 36) v7996 108) 106) 91) v28 27) 120
    have v772:= R (R (R v595 v163 95) v438 92) v14 80
    have v955:= R v293 (R v20 (R v477 (R (R (R (R v9 (R v10 (R (R (R (R v11 (R (R (R v3 (R (R v169 (R (R v7 (R (R (R (R (R (R v9 (R (R v20 (R v10 (R (R v439 v6 80) v16 128) 106) 120) v56 92) 91) v28 27) (R v36 (R v227 v338 28) 122) 12) v16 128) v147 126) v96 46) 32) (R (R (R (R (R (R (R (R v937 v14 80) v235 128) v56 92) (R v596 v614 32) 12) v14 80) v235 128) v56 92) v39 108) 96) 83) v76 88) 84) v73 60) v117 20) 26) v39 108) v56 92) v27 90) 106) 91) v28 27) v551 54) v476 116) 52) 120) 76
    have v913:= R v7 (R v20 (R (R v232 v474 95) v71 80) 120) 96
    have v892:= R v51 v936 100
    have v240:= R (R v9 (R v10 (R v477 (R (R v20 (R v10 (R (R v20 (R v477 (R (R (R (R (R v9 (R (R v3 (R (R (R v7 (R (R (R v7 (R (R v6840 (R v42 (R v284 v870 83) 123) 95) v383 92) 96) (R (R v8 (R v10 (R v88 (R (R v10 (R (R v88 (R v588 (R (R v11 v6042 26) v6044 90) 10) 74) v268 90) 106) v311 78) 74) 106) 12) (R (R v169 v596 83) v14 80) 76) 94) v235 128) 96) (R v293 (R v20 (R v477 (R v10 (R (R v65 (R (R v0 (R (R v11 (R (R (R v3 (R (R (R (R (R (R v9 (R v30 (R v64 (R v78 (R v370 (R (R v109 v16 128) (R (R (R (R v49 (R v33 v274 190) 176) v132 46) v155 47) v275 44) 48) 38) 86) 82) 43) 91) v28 27) v551 54) v476 116) v69 58) v76 88) 84) v117 20) v29 30) 26) v268 90) 62) v146 126) 122) v955 110) 106) 52) 120) 76) 32) v76 88) 84) v117 20) 91) v28 27) v476 116) v955 110) (R (R v892 v384 36) v476 116) 60) 52) 120) (R v389 v39 76) 108) 106) 120) (R (R v3 (R (R (R v51 v935 100) v467 116) v261 36) 20) v743 84) 92) 52) 106) 91) v28 27
    have v956:= R v520 v37 116
    have v622:= R v20 (R v57 (R v87 (R (R v11 (R v10 (R v20 (R (R v0 (R (R v10 (R v20 (R (R (R v20 v458 120) v956 84) v6 80) 120) 106) (R (R (R v57 (R (R v9 (R v30 (R (R (R (R v19 (R (R (R (R (R (R v386 (R v17 (R (R (R v195 (R v278 v8385 123) 59) v128 122) v553 188) 74) 190) v37 116) v240 56) v13 104) v96 46) v6 80) 38) v154 102) v29 30) v750 44) 43) 91) v28 27) 36) v308 28) v150 58) 60) 62) v321 126) 120) 106) 26) v27 90) 84) 36) 120
    have v962:= R v622 (R v20 (R v57 (R v87 (R v10 (R v20 (R v956 v8445 80) 120) 106) 84) 36) 120) 48
    have v652:= R v20 (R v7 (R v913 v18 88) 96) 120
    have v385:= R v652 (R v293 (R v20 (R (R v20 (R (R (R v11 (R (R v9 (R v30 (R (R v20 (R v10 (R v622 (R (R (R (R v49 (R (R (R v962 (R (R (R (R v11 (R v962 (R (R v622 (R v10 (R (R (R (R v9 (R v30 (R v20 (R (R v49 (R (R (R v57 (R v87 (R (R (R v11 (R (R v9 (R v30 (R v20 (R v57 (R (R v10 (R (R (R (R v405 (R v17 (R (R (R v278 (R (R (R v195 (R (R v959 (R (R v22 (R v78 (R v0 (R v753 v394 104) 126) 86) 103) v320 62) 82) v718 39) 58) v134 83) v586 59) 123) v128 122) v589 11) 74) 75) v590 107) v37 116) v76 88) 106) v240 56) 36) 120) 43) 91) v28 27) 26) v27 90) v275 44) 84) 36) v8509 188) v8512 171) 176) v155 47) 120) 43) 91) v28 27) v275 44) v170 46) 106) 48) v308 28) 60) 26) v27 90) (R (R (R (R (R (R v31 (R (R v123 (R (R (R v472 (R v86 v8534 30) 94) (R v3 (R v11 (R v8326 v8327 18) 26) 20) 82) v37 84) 116) (R (R v0 (R (R (R v33 v90 54) v150 58) v29 30) 62) v754 126) 118) 86) (R v86 v516 30) 22) v14 96) v858 104) v420 88) v881 70) 80) v308 28) 60) v274 190) v157 160) 176) v155 47) v275 44) v170 46) 48) 106) 120) v240 56) 43) 91) v28 27) 26) v27 90) v453 12) 120) v16 128) 120) 76) 32
    have v374:= R (R v9 (R (R v10 (R (R v652 (R v20 (R v389 (R (R (R v11 (R (R v9 (R v30 (R v20 (R v385 (R (R v57 (R (R v10 (R (R (R (R (R (R (R (R (R v0 (R v19 (R v40 (R (R (R (R v386 (R (R (R (R (R (R (R v20 (R (R v385 (R (R v57 (R (R v9 (R v10 (R (R v20 (R v10 (R v385 (R (R (R (R v9 (R v937 v6 80) 91) v28 27) v16 128) v189 116) 52) 106) 120) (R (R v3 (R v243 (R v324 (R v17 (R (R v278 v128 122) v134 123) 74) 83) 75) 84) v302 20) 60) 106) 91) v28 27) 36) v189 116) 52) v16 128) 120) v6 80) (R (R v86 (R (R (R v363 (R v45 (R (R v764 (R (R (R (R v42 (R (R v50 (R v3 (R (R v1 (R (R (R (R v509 (R (R (R (R (R (R v361 (R v398 v5158 141) 177) v456 29) v343 45) v441 53) v572 57) (R v400 v9106 10) 14) 61) v9111 50) v9113 51) v957 15) 63) v586 59) 20) 79) v158 127) 123) (R v10 (R v20 (R (R v0 (R (R (R (R (R v11 (R (R (R (R v9 (R (R (R v357 (R v36 (R v42 (R (R (R v227 (R v391 (R (R v169 v134 83) v8574 20) 75) 96) v128 74) v90 54) 123) 122) 118) v37 116) v76 88) 91) v28 27) v240 56) v338 28) 26) v27 90) v13 104) v96 46) v6 80) 62) v321 126) 120) 106) 84) v256 93) v9125 55) 86) v9127 60) 94) 119) v474 95) v18 88) 96) v338 28) 12) v511 191) v9139 150) v9141 142) v184 160) 190) (R (R v1 v205 127) v245 63) 47) v29 30) v320 58) 111) 38) 62) v6 80) v16 128) v110 109) v154 102) v95 78) v96 46) v13 104) v321 126) 106) v240 56) 36) v189 116) 52) 120) 43) 91) v28 27) 26) v27 90) (R v10 (R (R (R (R v9 (R v30 (R v20 (R (R v49 (R (R (R v11 (R v385 (R (R (R (R (R (R (R v19 (R v0 (R (R v386 v29 30) v320 58) 62) 38) v16 128) v147 126) v154 102) v13 104) v240 56) v189 116) 52) 26) v27 90) v274 190) 176) v155 47) 120) 43) 91) v28 27) v275 44) v170 46) 106) 48) 76) 120) 32) v1422 108) 106) (R v293 v56 76) 92) 91) v28 27
    have v802:= R v57 v63 36
    have v450:= R v51 (R v20 (R v10 (R v57 v3420 108) 106) 120) 100
    have v888:= R v20 (R (R (R v10 (R v8 (R (R v65 (R (R v8 (R v450 (R (R (R v20 (R (R (R v10 (R (R v38 (R v105 (R (R (R v88 (R (R (R v11 (R (R v9 (R (R (R v0 (R (R v30 (R (R v113 (R v75 (R (R (R v219 (R (R v430 (R v1 (R (R v25 (R v370 (R v22 (R (R (R (R v49 (R v149 v3401 167) 176) v66 35) v132 46) v362 55) 39) 38) 23) v567 103) 63) 86) v544 87) 109) v772 127) v120 93) 94) 95) (R (R v10 (R (R v8 (R (R v20 (R (R v450 (R (R v38 (R v87 (R (R v10 (R v8 (R (R (R v9 (R (R v20 (R (R (R (R v243 (R (R v42 (R v284 v134 83) 123) v4866 20) 75) v37 116) v18 88) v67 128) 120) v438 92) 91) v28 27) v32 108) 76) 106) v228 60) 84) 48) v13 104) 36) v67 128) 120) v32 108) 76) v374 110) 106) v71 80) 32) 43) v89 30) 62) v18 88) v438 92) 91) v28 27) 26) v268 90) v107 78) 74) v275 44) v364 47) 111) 48) v32 108) 106) v13 104) v67 128) 120) v71 80) v374 110) 36) 76) v146 126) 122) v32 108) 76) 106) v374 110) v453 12) 120
    have v905:= R v10 (R (R (R v65 v133 108) v147 110) v146 122) 106
    have v887:= R v7 (R v11 (R (R (R v86 (R (R (R v162 (R v49 (R (R (R v31 v370 86) v132 38) v204 22) 46) 18) v157 176) v248 154) 160) v272 28) v29 30) 26) 32
    have v382:= R v22 (R v901 v118 111) 103
    have v911:= R (R (R v293 (R (R (R v7 (R (R v20 (R (R v293 (R (R (R v7 (R v0 (R (R v20 (R (R v9 (R v10 (R v450 (R (R (R (R v30 (R v65 (R v88 (R v109 (R v11 (R (R (R (R (R (R (R v3 (R (R (R v42 (R v153 (R (R v78 (R v1 (R v370 (R v865 (R (R v879 v132 46) (R v20 (R v3 (R (R v1 (R (R v9 (R (R (R (R v392 (R v555 (R v794 v554 102) 56) 104) v90 118) (R v123 (R (R (R v284 (R v494 v283 87) 83) v394 103) v270 55) 104) 119) v90 118) 91) v28 27) 63) v76 88) 84) 120) 54) 160) 38) 63) 86) v112 127) 82) 123) v37 116) v76 88) 84) v887 20) v29 30) v116 10) v69 58) v155 47) v130 44) 26) 48) 74) 122) 43) v27 90) v39 108) v56 92) 36) 106) 91) v28 27) 120) v240 56) 62) 32) v888 96) v374 110) 76) v16 128) 120) (R v0 (R v20 (R (R v9 (R v10 (R (R (R (R v30 (R v65 (R v88 (R v109 (R v11 (R (R (R (R (R (R (R (R (R v86 (R v3 (R (R (R v64 (R v162 v287 18) 82) v76 88) v248 154) 84) 160) v887 20) v29 30) v308 28) v116 10) v6741 116) v69 58) v155 47) (R (R v57 v3376 108) v750 36) 44) 26) 48) 74) 122) 43) v27 90) v39 108) v56 92) 106) 91) v28 27) 120) 62) 60) 32) v888 96) v374 110) 76) (R v20 v16 120) 128) v905 126
    have v5:= R v20 (R v389 (R v911 (R v20 (R (R v9 (R v10 (R (R (R (R (R v10 (R (R (R v9 (R (R (R v1 (R (R v9 (R v10 (R (R (R v20 (R v450 (R v158 v264 116) 36) 120) v56 92) v32 108) 106) 91) v28 27) 127) (R (R v0 (R v911 (R v20 (R (R v10 (R (R (R (R v20 (R v10 (R (R v38 v133 108) v13 104) 106) 120) v844 110) v378 48) v239 32) 106) v910 128) 120) 64) 62) v905 126) 63) v56 92) 91) v28 27) v32 108) 106) v6 80) (R (R v7 (R (R (R (R (R v1 (R v109 v912 48) 63) v913 110) v772 127) v438 92) v18 88) 96) (R (R (R v0 v321 126) v5478 48) v840 62) 32) 60) v32 108) v910 128) 106) 91) v28 27) 120) 64) 76) 120
    have v260:= R (R v51 v7347 100) v131 36
    have v938:= R v862 v475 108
    have v143:= R v461 v475 108
    have v811:= R v452 v172 90
    have v928:= R v811 v168 58
    have v920:= R (R v0 (R v5 (R (R (R v8 (R v3 (R (R (R v36 (R v153 (R v17 (R v928 v8316 106) 74) 82) 122) v4 108) v756 92) 84) 76) v63 20) v58 12) 42) 62) v71 80
    have v300:= R v51 (R v352 v475 108) 100
    have v933:= R (R (R (R v31 (R v19 v552 102) 86) v258 22) v160 38) v894 118
    have v792:= R v178 v70 34
    have v617:= R v5 (R (R (R (R v180 (R v51 (R v792 v457 46) 36) 38) v92 102) v380 100) v138 70) 42
    have v924:= R (R v923 v475 100) v4 76
    have v907:= R v928 v271 106
    have v934:= R v0 (R v2 (R v5 (R (R (R (R v2 (R (R (R v43 (R (R (R v38 v924 108) v617 104) v141 166) 184) v142 64) v145 54) 56) (R (R v300 (R (R v3 (R (R (R v153 (R v8 (R (R v17 (R (R (R v36 v73 60) v131 116) v907 122) 74) v4 108) 76) 82) v58 12) v229 92) 84) v261 20) 36) v260 116) 52) (R (R v300 v920 36) (R v2 (R (R (R v3 (R v613 (R v938 v63 36) 100) 20) (R v2 (R (R (R v5 (R (R (R v51 (R (R (R (R (R v8 (R v197 (R (R (R v74 (R v17 (R v21 (R (R (R (R (R v45 (R (R (R (R v9 (R v83 (R (R (R (R v255 (R v85 (R v200 v172 90) 122) 82) v8010 10) v224 123) v286 83) 107) 27) v473 87) v298 79) v163 91) 95) (R v5 (R v0 (R (R v2 (R (R (R (R v31 (R (R v43 (R (R (R v33 (R v265 (R (R (R v8035 (R v11 v941 90) 82) v8038 50) v303 26) 18) 58) v376 150) v61 190) 184) v258 54) 22) (R (R (R v0 (R v2 (R v5 (R (R v11 (R (R (R v19 (R (R (R v40 v775 111) v479 109) v92 104) 102) (R (R (R v33 v830 190) v457 46) v160 54) 38) v303 58) 26) v443 90) 42) 56) 62) v71 80) v309 78) 86) v369 30) v142 64) 56) v615 46) 62) 42) 94) v462 11) v448 78) v368 106) 75) 74) 43) v8125 146) v4 108) 129) 76) v126 2) v111 3) v63 20) v58 12) 36) v618 100) v229 92) 42) v71 80) v260 52) 56) 84) v260 52) 56) 116) 110) v71 80) 42) 56) 62
    have v136:= R v9 v286 27
    have v749:= R (R v136 v473 87) v163 91
    have v54:= R (R v933 (R v19 v92 102) 104) v160 38
    have v103:= R v2 (R v0 (R (R v5 (R (R (R v19 (R v180 v724 70) 102) v615 110) v457 38) 42) v54 54) 62) 56
    have v606:= R v51 v938 100
    have v122:= R v606 v63 36
    have v619:= R v51 v143 100
    have v942:= R v7853 v7854 682
    have v926:= R v7872 v7873 703
    have v921:= R v7891 v7892 816
    have v782:= R v7893 v7894 836
    have v783:= R v7895 v7896 856
    have v784:= R v7900 (R v7897 v7898 876) 301
    have v199:= R (R (R v954 v8210 86) v8212 102) v7958 120
    have v207:= R v462 v7959 12
    have v683:= R (R v9 v9048 91) v518 27
    have v234:= R v3 v683 84
    have v223:= R v8 v207 76
    have v97:= R v5 (R (R v74 v79 43) v946 108) 42
    have v902:= R v51 (R v620 (R v409 v947 108) 116) 100
    have v948:= R (R v3 (R v902 v63 36) 20) v129 84
    have v919:= R v19 (R v187 v253 110) 102
    have v354:= R (R (R v51 v461 100) v97 36) v946 108
    have v684:= R v200 (R v11 v201 26) 10
    have v950:= R v619 v58 36
    have v951:= R (R v200 v313 90) v263 78
    have v301:= R (R v11 (R v5 (R v951 v201 10) 42) 26) v313 90
    have v481:= R v19 (R v471 (R v480 v8296 110) 118) 102
    have v876:= R (R (R (R (R (R v3 (R v619 (R (R (R v934 (R v0 (R (R (R v2 (R (R v5 (R (R (R v74 (R (R (R (R v43 (R (R (R (R v49 (R v300 (R v3 (R (R (R (R (R v8 (R v21 (R (R v105 (R v9 v388 27) 111) v158 91) 75) 76) v617 104) v229 92) v58 12) v639 166) 84) 36) 176) v117 20) v931 116) v717 47) 52) (R (R v5 (R (R (R (R (R v49 (R v105 v7705 111) 47) v617 104) v104 176) v141 166) v206 46) 42) v71 80) 184) v347 107) v932 44) 43) v142 64) v206 46) 42) v145 54) 56) v71 80) v924 108) 62) 48) (R v2 (R v934 (R v0 (R v5 (R (R (R (R (R (R (R (R v74 (R (R (R (R v423 (R v920 (R (R (R (R v613 (R v8 (R v43 (R (R v17 (R (R (R v21 (R (R (R v49 (R (R v200 (R (R v22 (R v328 (R (R v83 (R (R (R v45 (R (R (R v33 (R (R v85 v4688 122) v165 60) 58) v206 46) v7616 30) 94) v112 123) v163 95) 91) v631 79) 71) 103) v190 39) 90) v462 11) 47) v930 10) v448 78) 75) v104 176) v61 190) 74) v229 92) 184) 76) 84) v931 52) v58 12) v7641 100) 116) 36) v347 107) v932 44) v933 54) 43) v716 104) v191 111) v7651 108) v71 80) v269 106) v142 64) v206 46) 42) 62) 48) 56) 110) (R (R v3 (R (R (R v2 (R v0 (R (R (R v5 (R (R (R (R (R (R v8 (R v43 (R (R (R (R v74 (R v33 (R (R v45 v7805 94) (R (R (R v9 (R v195 v307 28) 27) (R (R (R v9 (R v1 v163 127) 91) v289 63) v491 27) 59) v163 91) 95) 30) 43) v658 188) v61 190) v4 108) 184) 76) v384 52) v58 12) v186 44) v142 64) v165 58) 42) v71 80) v54 54) 62) 56) v103 46) v229 92) 84) v122 20) 60) 36) 84) v122 20) v948 88) v574 128) (R (R (R v3 (R (R (R (R (R v8 (R (R v17 (R v21 (R (R (R v99 (R (R (R (R (R v83 (R v45 v163 95) 91) v176 94) v137 107) v93 79) v282 109) 111) (R (R (R v5 (R (R (R (R v684 (R (R v45 v215 95) v313 94) 90) v193 78) v147 106) v316 109) 42) v434 128) v71 80) 110) v223 11) 75) 74) v4 108) 76) v434 128) v71 80) v950 12) v229 92) 84) v122 20) (R (R v3 (R (R (R v5 (R (R (R (R v8 (R (R v17 (R v74 (R v21 (R (R (R (R (R v45 (R (R v83 v163 91) v298 79) 95) v951 94) v8091 11) v347 107) v930 10) 75) 43) 74) v4 108) 76) v434 128) v71 80) v269 106) 42) v950 12) v229 92) 84) v122 20) 48) 126) v948 88
    have v964:= R v963 v8614 41
    have v965:= R (R v3 (R (R (R v5 (R (R (R v8 (R v178 (R (R (R (R v17 (R (R v74 (R (R v124 (R (R v22 (R (R v105 (R v40 (R (R v49 (R v964 v8615 10) 47) v154 106) 48) 110) v118 111) 103) v66 39) 35) v461 100) 43) v92 104) 74) v4 108) v34 92) v6 80) 102) 76) v70 34) v58 12) 42) v60 128) v354 44) 84) v122 20
    have v468:= R v2 (R v0 (R (R (R v43 (R (R (R (R (R (R v3 (R v619 v965 36) 84) v122 20) v144 164) v104 176) v141 166) v460 170) 184) v54 54) v103 46) 62) 56
    have v968:= R (R v25 (R v31 (R (R (R (R v25 (R v719 v541 85) 87) v164 23) v252 119) (R (R v486 v387 70) v541 85) 71) 86) 87) v164 23
    have v209:= R (R v50 v193 78) v316 109
    have v408:= R (R v209 v8677 79) v761 93
    have v623:= R (R (R v209 (R v548 v93 111) 79) v966 125) v642 93
    have v127:= R v24 (R v74 v8737 108) 107
    have v970:= R (R v49 v190 47) v315 46
    have v974:= R v468 (R v2 (R v127 (R (R (R v5 (R (R v43 (R v62 (R (R (R v973 (R (R (R (R (R (R (R v3 (R (R (R v51 (R (R (R (R (R (R v8 (R (R v432 (R v124 (R (R (R (R (R (R (R (R v21 (R v17 (R (R (R (R v99 (R (R v969 v205 47) v137 107) 111) (R (R (R v25 (R v31 (R (R (R v5 (R (R (R (R (R v963 (R (R v177 (R v86 (R (R (R v8805 v8806 29) v201 26) v8809 14) 30) 31) v623 94) 10) (R (R v25 (R v31 (R (R (R (R (R (R (R v209 (R (R (R v406 (R v40 (R (R (R v9 (R v8 v908 12) 27) v4 76) v112 91) 108) 123) v967 80) v93 111) 79) v968 93) v623 94) (R (R (R (R (R (R v860 (R v548 (R (R (R v472 (R v36 v8670 116) 82) v8673 122) v966 94) 125) 83) v8680 111) v8682 108) v138 70) v340 71) v60 128) 104) v408 95) v60 128) v252 119) 86) 87) v164 23) 28) v408 95) v174 46) v147 106) 42) v60 128) v252 119) 86) 87) v164 23) v354 44) 110) v223 11) v970 48) 74) 75) v699 171) v971 176) v873 170) v8838 160) v557 41) v4 108) v6 80) 164) 57) (R v197 v7955 129) 158) 76) v66 35) v70 34) v111 3) v126 2) v58 12) 36) v143 100) v354 44) 84) v122 20) v972 51) v257 22) v958 50) v54 62) v199 118) 39) v412 63) (R v43 (R v62 v5178 55) 54) 53) 55) 54) (R v127 (R (R v5 (R (R (R (R (R (R v3 (R (R (R v51 (R (R (R (R (R v8 (R (R v124 (R (R (R (R v22 (R (R (R v105 (R v40 (R (R (R v49 (R v8744 (R v965 (R (R v8740 v8741 53) v629 45) 54) 37) 47) v253 102) v174 46) 48) 110) v98 104) v118 111) 103) v66 39) v4 108) v6 80) 35) (R v197 v7956 129) 165) 76) v70 34) v111 3) v126 2) v58 12) 36) v143 100) v354 44) 84) v122 20) v144 164) v104 176) v141 166) v460 170) 42) v60 128) 43) 184) 42) v876 96) v60 128) 43) 56) 126
    have v325:= R (R v3 (R (R v923 v34 76) v143 100) 84) v122 20
    have v635:= R (R v468 (R v127 (R (R v5 (R v974 (R (R (R v3 (R (R v51 (R (R (R v8 (R (R (R v17 (R (R v22 (R v973 (R (R (R (R (R (R v105 (R v40 (R v124 (R (R (R (R v49 v964 47) v8951 10) v174 46) v147 106) 35) 48) 110) v144 164) v104 176) v460 170) v98 104) v118 111) 184) 103) (R (R v3 (R (R v51 (R (R v8 (R (R v5 (R (R v127 (R v974 (R (R v468 (R v2 (R (R v124 (R (R (R (R (R v43 (R v62 (R (R (R (R (R v25 (R (R v8 (R (R v5 (R v127 (R (R (R (R v21 (R v175 (R v38 (R (R (R (R (R v83 v874 91) v137 107) v93 79) v340 71) v223 11) 104) 111) 75) (R (R v25 (R v31 (R (R (R v5 (R (R (R (R v209 (R (R (R v406 (R (R (R (R v9 (R v40 (R (R (R v195 (R v472 (R v949 v8709 26) 82) 58) v138 70) v307 28) 104) 27) v8717 108) v687 59) v112 91) 123) v967 80) v93 111) 79) v968 93) v623 94) v408 95) 42) v60 128) v252 119) 86) 87) v164 23) 110) v60 128) v624 44) 43) 42) v4 108) 76) v252 119) 87) v164 23) v257 22) v199 118) v412 63) 55) 54) v970 48) v144 184) v971 176) v8933 188) 164) v66 35) 56) 126) v624 44) 60) 43) v70 34) 42) v6 80) 76) v58 12) 36) v143 100) 84) v122 20) 39) 74) v4 108) v6 80) 76) v70 34) v58 12) 36) v143 100) 84) v122 20) v624 44) 60) 42) v60 128) 43) 126) v325 92
    have v277:= R (R v0 (R v919 v199 118) 126) v54 62
    have v700:= R (R v2 (R (R (R v19 (R (R v127 (R (R v5 (R (R v22 (R v633 (R (R v632 (R (R (R (R (R v1064 (R (R v480 (R (R v0 (R (R (R (R v50 (R (R (R v51 (R v423 (R (R v51 v529 100) v947 116) 108) 100) (R (R (R (R (R v8 (R (R v17 (R v40 (R v49 (R (R (R v323 (R (R v628 v1037 10) v478 30) 14) v629 45) v1042 15) 47) 48) 74) v4 108) 76) v111 3) v126 2) v58 12) v97 44) 36) v630 29) 93) v1057 78) v479 109) v103 46) 62) v104 176) 110) v481 126) 184) v631 79) v387 70) v1069 80) v482 55) 71) v118 111) 119) 103) (R v2 (R (R (R v43 (R (R (R (R (R v19 (R (R v127 (R (R v5 (R (R v3 (R (R (R v51 (R (R (R (R (R v8 (R v124 (R (R (R v21 (R (R (R (R v40 (R v105 (R (R v49 v353 46) v190 47) 110) 48) (R v5 (R (R (R (R v149 (R v969 (R (R (R v432 v557 57) v972 51) v9057 53) 41) 55) v118 103) v205 47) v137 107) 42) 111) v223 11) v752 50) 75) v4 108) v6 80) 34) 76) v66 35) v126 2) v58 12) v111 3) 36) v143 100) v354 44) 84) v122 20) 42) v60 128) 43) v92 104) 102) v218 167) v104 176) v144 164) v346 171) 184) v277 54) v635 38) 56) 39) 42) v60 128) 43) v92 104) 102) v277 54) v635 38) 56) v325 92
    have v674:= R (R (R v3 (R v8 v34 76) 84) v58 12) v63 20
    have v244:= R v5 v684 42
    have v748:= R v685 v1883 94
    have v708:= R v254 v4 76
    have v903:= R v606 (R (R v2 (R v700 (R (R (R v0 (R (R (R v19 (R (R (R v481 (R v38 v881 80) 70) v253 110) v92 104) 102) (R (R v2 (R v700 (R (R (R v0 (R (R (R (R (R (R v3 (R v8 (R (R v21 (R v17 (R (R (R v40 (R v38 (R (R (R (R (R v83 (R v244 (R (R v85 v213 122) v112 123) 90) 91) v147 106) v193 78) v137 107) v93 79) 110) 111) (R v8 (R (R v21 (R (R (R v5 (R (R (R v2 (R v127 (R (R (R (R (R v22 (R (R v124 (R (R (R (R (R v2 (R v5 (R (R (R v127 (R (R v22 (R (R v124 (R (R (R (R (R v8 (R (R v506 (R v2050 (R (R (R (R v31 (R (R v11 (R v5 (R v21 (R v17 (R (R (R (R v99 (R (R (R v83 (R (R v85 (R (R v534 v846 58) v146 106) 122) v112 123) 91) v137 107) v93 79) 111) (R v5 (R v11 (R (R (R v200 v77 106) v193 78) v201 10) 26) 42) 110) v201 10) v223 11) 74) 75) 42) 26) v748 90) 86) v6237 46) v257 22) v697 118) 37) 54) v6 80) 76) v138 70) v873 170) v514 167) v144 184) 164) v66 35) 39) v98 103) 43) v97 44) v70 34) 42) 56) v143 100) (R (R (R (R v6310 (R v25 (R (R (R (R v9 (R (R v407 (R (R v406 v687 123) v688 95) 59) v388 111) 27) (R (R (R v99 (R v406 v408 95) 110) v224 123) v137 111) 107) v6294 47) v874 91) 87) 37) v164 23) v252 119) v2079 54) 55) v699 171) v507 166) 164) v66 35) 39) v98 103) v92 102) v340 71) v508 128) 43) 56) v97 44) v70 34) 42) v143 100) v223 11) 75) v6 80) 76) 104) v223 11) 74) 75) v6 80) 76) 84) v58 12) v122 20) v508 128) v6438 60) v55 63) 126) v142 62) v208 48) 64) 56) v325 92) 38) v508 128) 126) v142 62) v208 48) 64) 56) v708 108) 36
    have v515:= R (R (R v22 (R v328 (R v610 v8300 119) 111) 103) v119 104) v6715 71
    have v294:= R (R v178 v174 46) v253 102
    have v525:= R v2 (R v903 (R (R (R (R v19 (R (R (R v471 (R v723 (R (R v3 v122 20) v217 84) 86) 118) v481 126) v277 54) 102) (R v127 (R v903 (R v902 (R v515 (R (R (R (R v5 (R (R (R v2 (R v0 (R v468 v142 64) 62) 56) (R (R v124 (R (R v3 v143 84) v122 20) 100) (R (R v515 (R (R (R v2 (R (R (R (R (R (R v515 (R (R (R v2 (R v62 (R (R v40 (R (R v149 v118 103) v205 47) 111) v208 48) 64) 56) v420 80) v119 104) 39) v514 167) v144 184) (R (R v25 (R (R v31 (R (R v43 (R (R v38 v294 110) v208 48) 64) v257 54) 22) v2399 86) 87) v164 23) 55) v144 184) v507 166) 56) v420 80) v119 104) 39) v708 108) 164) 126) v70 34) 42) v60 128) v97 44) v66 35) 39) 36) 88) 43) 38) v119 104) v421 70) 88) 56
    have v68:= R v2 (R v525 (R (R v300 (R (R v3 (R (R (R (R (R v2 (R v525 (R (R v300 (R (R (R (R v5 (R (R (R v36 (R v42 (R (R v153 (R v8 (R (R (R v17 (R v21 (R (R (R (R v244 (R v83 v7201 79) 78) v223 11) v172 90) v271 106) 75) 74) v6 80) v224 107) 76) 82) v158 91) 123) 122) v58 12) v325 92) 42) v60 128) v384 60) v261 20) 36) v260 116) 52) 56) (R (R v8 (R v2 (R v525 (R (R v300 v58 36) v260 116) 52) 56) 12) v4 76) 108) (R (R (R (R (R v8 (R (R v17 (R v21 (R v36 (R (R v9 (R v196 (R v78 v172 90) 82) 27) v158 91) 122) 75) 74) v4 108) 76) v58 12) v325 92) v217 86) v420 80) 88) v60 128) v384 60) 84) v261 20) 36) v260 116) 52) 56
    have v203:= R (R (R v31 v949 86) v416 22) v29 26
    have v185:= R v51 (R v352 v742 108) 100
    have v576:= R v113 (R v800 v4547 94) 128
    have v246:= R (R (R v3395 v668 39) v3397 103) v437 107
    have v584:= R (R v99 v316 110) v192 111
    have v351:= R (R v40 v359 111) v98 104
    have v819:= R v40 (R v38 (R (R (R v50 v309 78) v192 109) v259 79) 110) 111
    have v451:= R v40 (R v38 (R (R v75 (R v113 (R (R v899 v309 78) v120 93) 95) 94) v125 109) 110) 111
    have v713:= R (R v85 v331 123) v289 60
    have v490:= R (R v42 v331 123) v289 60
    have v148:= R v777 v4 108
    have v568:= R (R v40 v4 108) v52 128
    have v925:= R (R (R (R v7844 v7845 258) v7852 661) v942 671) (R (R (R v7846 v7847 259) v942 671) v8360 3) 2
    have v381:= R (R v753 v433 128) v13 104
    have v822:= R (R v75 v71 80) v52 128
    have v621:= R v451 v13 104
    have v251:= R (R v36 v213 122) v7868 92
    have v788:= R (R v200 v941 90) v311 78
    have v334:= R v200 v448 78
    have v505:= R (R v255 v743 92) v283 83
    have v241:= R v334 v368 106
    have v564:= R (R v22 (R (R (R v25 v335 87) v281 119) v214 23) 103) v100 39
    have v569:= R v25 (R v355 v560 19) 23
    have v299:= R (R v40 v612 108) v6 80
    have v519:= R (R v198 v235 128) v18 88
    have v884:= R (R (R (R v953 v8152 102) v704 38) v615 42) v96 106
    have v900:= R (R v123 v375 118) v554 104
    have v559:= R (R (R (R v38 v433 128) v13 104) v805 80) v193 110
    have v703:= R (R v159 v182 31) v214 55
    have v582:= R (R v99 v147 110) v106 128
    have v889:= R (R v291 v101 28) v29 30
    have v575:= R (R v123 v594 128) v13 104
    have v895:= R (R v0 v878 62) v199 126
    have v81:= R (R v185 v467 116) v261 36
    have v602:= R (R v892 v302 36) v189 116
    have v431:= R (R (R (R v7246 v7247 86) v7249 22) v904 90) v693 26
    have v242:= R v277 v257 38
    have v372:= R v11 (R v5 (R (R v200 v201 10) v368 106) 42) 26
    have v46:= R (R v2 v260 56) v189 120
    have v466:= R v19 (R v919 v375 118) 102
    have v790:= R (R v284 (R (R v2 v602 120) v81 56) 20) v46 116
    have v599:= R v3 v861 84
    have v59:= R v856 v4 108
    have v156:= R v5 (R (R (R (R v0 (R v19 (R v187 v375 118) 102) 126) v315 38) v353 110) v206 62) 42
    have v806:= R (R (R v36 (R v123 (R v5 (R (R v0 (R (R (R (R v33 (R v452 v904 90) 30) v168 58) v90 54) v206 46) 62) v886 126) 42) 118) 122) v18 88) v235 128
    have v807:= R (R (R v621 v239 32) v378 48) v18 88
    have v238:= R (R (R (R v38 v253 110) v94 128) v71 80) v92 104
    have v705:= R v22 (R (R v328 v611 71) v98 104) 103
    have v489:= R (R v961 v115 123) v393 43
    have v839:= R (R (R v0 v578 126) v55 32) v121 62
    have v350:= R v5 (R v15 v8902 36) 42
    have v444:= R (R (R (R v621 v601 32) v9014 128) v912 48) v18 88
    have v558:= R (R v621 v67 128) v18 88
    have v330:= R (R v496 v1889 111) v211 39
    have v449:= R v0 (R v2 (R (R v33 v54 54) v103 46) 56) 62
    have v135:= R v5 (R (R v11 v3046 90) v201 26) 42
    have v188:= R (R v25 v3049 87) v3051 23
    have v390:= R (R v3 v169 84) v63 20
    have v789:= R (R v153 v302 20) v46 116
    have v404:= R (R v284 v81 20) v46 116
    have v795:= R v17 (R (R (R v75 v2814 128) v18 88) v301 94) 74
    have v166:= R (R v9 v744 27) (R (R (R v24 v863 107) v6444 123) v289 43) 91
    have v436:= R v390 v136 83
    have v367:= R (R v927 v804 87) v442 91
    have v797:= R v2 (R (R (R (R v57 (R (R (R (R v5 (R (R v790 (R (R v789 (R v363 (R (R v21 (R v17 (R (R (R (R v45 v788 94) v368 106) v135 10) v367 95) 74) 75) v234 19) 119) 82) v302 20) 83) v46 116) 42) v14 80) v59 12) v12 92) 36) v4 108) v18 88) v67 128) 120
    have v339:= R v246 v245 43
    have v799:= R v45 (R (R v176 (R v776 v216 75) 79) v301 74) 94
    have v445:= R v5 (R (R v2 (R (R (R v1 (R (R (R (R (R (R v519 (R (R (R (R (R v5 (R v0 (R (R v1 (R v2 (R (R v519 (R (R (R (R (R v57 (R (R (R (R (R (R (R (R (R v195 (R (R (R (R v82 (R (R v6598 v270 119) (R (R v0 (R (R (R (R v5 (R (R v33 (R (R v31 (R (R v19 (R v552 v550 118) 102) (R v792 v550 102) 38) 86) (R (R v75 v416 32) v431 94) 22) 30) v90 54) 42) v18 88) v67 128) v13 104) 62) v156 46) 118) 55) v4390 166) v793 191) v553 190) 188) (R v2 (R v5 (R v1 (R (R (R (R (R (R (R v519 (R (R (R (R (R (R v75 v67 128) v12 92) v14 80) v18 88) (R (R v0 (R (R (R (R (R v363 (R v123 (R (R (R v82 (R v510 v511 190) 191) v2255 54) v2261 55) 118) 119) v18 88) v67 128) v13 104) (R (R v3 (R (R (R (R (R v57 (R (R (R v9 (R v11 (R (R v30 (R (R (R (R v75 (R v656 v3931 95) 92) (R (R v446 (R v113 v943 95) 79) v7888 92) 94) (R v25 (R v31 (R (R v105 (R (R (R v82 (R v19 (R (R (R v33 v417 54) v132 46) v511 190) 38) 191) v479 102) (R (R v496 v362 39) v270 119) 55) 110) (R v1 (R (R (R v22 (R (R (R v149 (R v82 v3369 191) 167) v362 55) v66 35) 39) v567 103) v419 47) 63) 111) 22) 23) 109) v443 86) 43) v544 87) 90) 91) v4358 26) v4360 27) 36) v18 88) v67 128) v13 104) v165 58) 20) v37 84) 116) 62) v4372 30) 94) v188 31) 95) v228 32) v166 59) v444 64) v12 92) v4 108) v14 80) 63) 42) 120) 28) v18 88) v67 128) v13 104) v444 64) v12 92) v14 80) v186 44) 36) v166 59) v4 108) (R v2 (R (R (R (R v57 (R (R (R (R v5 (R (R v790 (R (R v789 (R v363 (R (R v21 (R v17 (R (R (R v232 (R v45 (R v788 v269 106) 94) 32) v367 95) v135 10) 74) 75) v234 19) 119) 82) v302 20) 83) v46 116) 42) v14 80) v59 12) v12 92) 36) v4 108) v18 88) v67 128) 120) 52) v188 31) 95) v228 32) 120) 63) v165 58) 62) 42) v795 126) (R v1 (R (R (R (R (R v679 v329 87) v556 79) v30 91) v211 39) v155 43) 63) 47) v188 31) v120 93) 95) v4428 106) v228 32) v14 80) v59 12) v12 92) 63) v18 88) v67 128) 120) v4 108) 42
    have v798:= R v2 (R (R (R (R v109 (R v236 (R (R (R (R (R v558 (R (R v5 (R v1 (R (R v57 (R (R (R (R (R v0 (R (R (R v45 (R (R (R v195 (R (R v33 v759 54) v553 190) 188) (R (R (R (R (R v3 (R v9 (R v11 (R v243 (R v446 v4476 79) 75) 90) 91) 84) v308 26) v307 27) v796 20) v59 12) 28) v369 30) 94) (R v5 (R v0 (R (R (R (R (R v2 (R (R v558 (R v236 (R (R (R v109 (R (R v1 (R (R v57 (R (R (R (R (R (R (R v195 (R (R v82 (R v539 v270 119) 55) v793 191) 188) (R (R (R (R (R (R v3 (R v9 (R (R v139 (R v243 v442 75) 83) v37 116) 91) 84) v307 27) v796 20) v59 12) v12 92) v18 88) 28) v188 31) v18 88) v13 104) v444 64) v186 44) 36) v166 59) 63) v797 52) 110) v67 128) v4465 47) 111) 32) v445 48) 120) v12 92) v4 108) v14 80) v165 58) 62) 42) 95) v165 58) 62) v18 88) v13 104) v444 64) v186 44) 36) v166 59) 63) 42) v4504 46) 32) v12 92) v14 80) v797 52) v125 109) 111) 110) v445 48) v4 108) v67 128) 120
    have v561:= R v2 (R (R (R (R (R (R (R v5 (R (R v558 (R v109 (R v236 (R (R (R v798 (R v799 (R (R (R v2 (R v798 (R (R (R v109 (R v236 (R (R (R (R (R v57 (R v436 v12 92) 36) v4 108) v181 87) v447 91) v125 109) 111) 110) v67 128) v559 78) 126) 120) v445 48) v4 108) 95) 126) v125 109) v4531 106) 111) 110) 32) v445 48) 42) v14 80) v59 12) v12 92) v4 108) v18 88) v67 128) 120
    have v838:= R v49 (R v82 v7187 191) 176
    have v803:= R (R v3 (R v802 v4 108) 20) v37 84
    have v371:= R (R v2 (R (R v2 (R (R (R (R (R (R (R v3 (R (R v266 (R v139 (R v21 (R v367 v234 19) 75) 83) 119) v37 116) 84) v14 80) v59 12) v12 92) v4 108) v18 88) v13 104) 120) v802 20) 120) v4 108
    have v808:= R (R (R (R (R (R (R (R v3 (R (R v64 (R v17 (R v36 (R v372 v4634 90) 122) 74) 82) v37 116) 84) v14 80) v59 12) v12 92) v4 108) v18 88) v309 78) v63 20
    have v809:= R v109 (R v57 v808 36) 110
    have v810:= R (R v36 (R v123 v886 118) 122) v264 116
    have v80:= R (R (R (R v2 (R v57 (R (R (R (R (R (R v45 (R (R v2 (R (R (R (R (R (R (R (R v45 (R v809 (R v1 (R (R (R v2 (R (R (R v0 (R (R v57 (R v5 (R (R (R (R v49 (R (R (R (R v436 v329 87) v30 91) v211 39) v155 43) 47) (R v5 (R (R (R v2 (R (R (R v232 (R (R (R v1 (R (R (R v45 (R v0 (R (R (R (R v806 (R v2 v803 120) 116) v274 190) v13 104) v807 64) 62) 94) v67 128) v561 60) 63) v4 108) v269 106) 32) v371 95) v18 88) 120) v14 80) v12 92) 42) 176) v156 46) v108 44) 42) 36) v807 64) 62) v4 108) v67 128) 120) v14 80) v12 92) 63) 48) 94) v371 95) v14 80) v18 88) v12 92) v4 108) v561 60) v67 128) 120) v810 126) 94) v371 95) v561 60) v13 104) v67 128) v18 88) 36) 120) v14 80) v12 92) v4 108
    have v812:= R v3 (R v36 (R v64 (R (R v17 (R v811 v271 106) 74) v168 58) 82) 122) 84
    have v814:= R (R v0 (R (R (R (R (R v5 (R (R (R (R v812 v235 128) v81 20) v73 60) v46 116) 42) v14 80) v59 12) v12 92) v4 108) 62) v18 88
    have v373:= R (R v80 (R (R v1 (R (R (R v0 (R (R (R v15 (R (R (R (R v5 (R (R v232 (R v45 (R (R (R v109 (R v114 (R (R (R v33 (R v808 v165 60) 58) v61 190) v815 46) 184) 110) v369 30) v306 48) 94) 32) (R (R v15 (R (R (R (R v80 (R (R (R v0 (R (R v1 (R (R (R (R (R (R v3 (R v21 (R (R v169 (R v64 (R (R (R v136 (R (R (R (R v392 (R v563 (R (R v31 (R v78 (R (R (R v43 v258 54) (R (R (R v114 v258 54) v121 64) v305 55) 120) (R (R v265 v376 150) v813 18) 184) 90) 22) v4705 86) 70) 118) v4709 71) v367 119) (R (R v75 v203 32) v431 94) 30) 87) v442 91) v234 19) 82) 83) v37 116) 75) 84) v14 80) v59 12) v12 92) v4 108) v121 64) 63) v54 54) 62) v18 88) v814 52) 56) v67 128) v13 104) v63 20) 36) v4 108) 95) 42) v14 80) v12 92) v121 64) 36) v4 108) v54 54) 62) v18 88) v305 55) 63) v814 52) 56) v67 128
    have v310:= R v0 (R (R (R (R (R v5 (R (R (R (R v812 v81 20) v73 60) v46 116) v140 88) 42) v14 80) v59 12) v12 92) v4 108) 62
    have v566:= R v564 (R v161 v817 111) 104
    have v818:= R v746 v705 87
    have v565:= R (R (R v330 v818 119) v211 39) v364 111
    have v280:= R v5 (R (R (R v22 (R v19 (R (R (R v292 v533 184) v70 34) v100 55) 38) 39) v92 102) v98 103) 42
    have v571:= R (R v15 (R (R (R v1 (R v80 (R (R v0 (R (R v15 (R (R (R (R (R (R (R (R (R (R v5 (R v113 (R v45 (R (R (R v2 (R (R v84 (R v492 v593 23) 55) (R v84 v100 55) 39) 56) (R (R (R (R (R (R v449 (R (R (R (R v11 (R v85 (R (R (R (R v40 (R v148 (R (R (R (R (R v24 (R v22 (R v4849 (R (R (R v24 (R v51 (R (R v1 (R (R (R (R v24 (R v51 (R (R v1 (R v5 (R (R (R v124 (R (R (R (R v82 (R v2961 v2962 61) 64) (R (R (R v432 v3402 51) v3404 53) v752 50) 55) v126 2) (R (R v5188 v557 41) v517 59) 57) 34) v418 47) v66 35) 42) 63) v111 3) 36) 43) (R v407 (R (R (R (R (R v3424 (R v197 v7953 129) 139) v207 75) v413 15) v41 27) v126 2) 11) 31) v418 47) v66 35) 63) v111 3) 36) 43) (R (R (R v21 v493 108) v6 80) v216 75) 100) v331 59) 79) 39) 43) v125 109) (R (R v50 v567 109) v774 79) 103) v339 47) v819 107) 110) 111) (R v1 (R v49 (R (R (R v330 (R v818 v161 55) 119) v211 39) v364 111) 47) 63) 48) v820 93) v821 78) 123) 90) v168 122) v303 26) v165 60) 58) v346 171) v144 164) v104 176) v91 191) v61 190) 184) v369 30) 94) 32) 42) v14 80) v59 12) v12 92) v280 104) v310 52) v52 128) v103 46) v373 120) v54 54) 36) v121 64) 62) v4 108) 56) 63) (R (R v15 (R (R (R (R v1 (R (R v80 (R (R (R (R (R v0 (R (R (R v15 (R (R (R (R (R v5 (R v3 (R v17 (R (R (R (R (R v40 (R v148 (R (R (R (R v334 (R (R v159 (R (R (R (R v9 (R (R (R v255 (R v85 v172 122) 82) v115 123) v136 83) 27) v166 60) v181 87) v447 91) 59) v125 109) 90) v448 78) v368 106) v339 47) 110) 111) v564 55) v280 104) (R (R v0 (R (R v1 (R (R (R v292 (R (R v49 v565 47) v104 176) 184) v566 55) v121 64) 63) v54 54) 62) v103 46) 48) v135 10) 74) 84) 42) v14 80) v59 12) v12 92) v121 64) 36) v4 108) v54 54) 62) v103 46) v373 120) v310 52) v52 128) 56) v188 31) 63) (R v15 v63 36) 20) v4 108) v296 88) 36) v4 108) 95) v296 88) 36) v4 108
    have v826:= R v5 (R (R v15 (R (R (R (R (R v0 (R (R (R (R v451 (R v822 (R (R (R v17 (R v19 (R (R v449 (R (R v31 (R (R v244 v443 90) v4933 106) 86) v311 78) 58) v312 22) 38) 74) v431 30) v92 102) 94) 104) v14 80) v59 12) v12 92) 62) v103 46) v108 48) v262 34) v52 128) 36) v4 108) 42
    have v824:= R (R (R (R (R v17 (R (R (R (R v0 (R (R v5 (R v568 (R v175 (R (R (R v241 (R v19 (R (R (R v31 (R v685 v443 94) 86) v312 22) v4988 118) 38) 90) v92 102) v138 70) 110) 104) 42) v54 54) 62) v103 46) v52 128) v135 10) 74) v12 92) v4 108) v14 80) v59 12
    have v102:= R (R v80 (R v1 (R (R v5 (R v0 (R (R v15 (R (R (R v571 (R (R (R v24 (R (R (R (R (R v9 (R v22 (R (R v292 (R (R (R v80 (R v5 (R (R v15 (R v571 (R (R (R (R v0 (R (R v1 (R (R (R (R (R (R v24 (R (R v22 (R (R v292 (R (R (R (R (R v826 (R (R v45 (R (R v449 (R (R (R v11 (R v36 (R (R v568 (R (R v613 v380 100) v824 84) 104) (R (R v446 v259 79) v192 109) 111) 116) 90) v168 122) v303 26) 58) v369 30) 94) (R v80 (R v1 (R v0 (R (R (R v571 (R v5 (R (R v15 (R (R (R (R (R (R (R (R v24 (R (R v22 (R (R v292 (R (R (R v826 (R (R (R (R (R v87 (R (R (R (R v9 (R v0 (R (R (R v5 (R v21 (R v17 (R v824 (R (R (R (R (R (R (R (R v17 (R v21 (R (R v0 (R v5 (R (R (R v85 (R (R (R v452 (R (R (R (R v3353 (R v255 v3352 92) 116) (R v136 v181 87) 83) v823 78) v172 82) 90) v271 106) v168 58) 122) v192 109) v171 123) 42) 62) v52 128) 75) 74) v12 92) v4 108) v14 80) v59 12) (R v85 (R v569 (R (R (R v452 (R v181 v823 78) 90) v168 58) v5011 106) 87) 122) 20) v192 109) v171 123) 111) 74) 75) 42) v59 12) v12 92) 62) 27) v52 128) v4 108) v14 80) 84) v188 31) v262 34) v30 91) v570 151) 32) v141 166) v61 190) 184) v100 55) 39) v351 103) 107) v79 43) v108 48) v14 80) v54 54) v310 52) v52 128) v186 60) 36) v4 108) 42) 44) v373 120) v121 64) 62) 63) 56) 95) 32) v12 92) v262 34) v61 190) v141 166) 184) v100 55) 39) v351 103) 107) v79 43) v108 48) v14 80) v373 120) v121 64) 63) v54 54) 62) v310 52) v52 128) v186 60) 44) 36) v4 108) 42) 56) (R (R (R v25 (R v3 (R (R (R v355 v164 55) v560 19) v801 31) 20) 23) v129 84) v454 87) 88) v570 151) 184) v100 55) 39) 27) v351 103) v310 52) v30 91) v52 128) 107) v79 43) v108 48) 44) v373 120) v54 54) 36) v121 64) 62) 42) v14 80) 63) 56) v4 108
    have v377:= R v102 (R (R (R v80 (R v1 (R (R (R (R (R (R (R (R v404 (R v36 (R v42 (R (R v3 (R (R v21 (R v17 (R v64 (R (R (R (R (R (R v78 (R v9 (R (R v822 v140 88) (R (R (R v45 v52 128) v140 88) (R (R v688 (R (R (R (R (R v175 (R (R (R v838 v330 47) (R v5 (R (R (R (R v19 (R v187 (R v0 (R (R v78 v251 90) v952 86) 126) 118) 102) v206 62) v315 38) v353 110) 42) 46) v161 55) 48) v171 111) (R v286 v804 87) 119) v41 31) v115 59) 107) v839 64) 95) 32) 27) 86) v334 110) v301 94) v135 10) v134 91) v207 11) 82) 74) 75) v213 90) 84) (R (R v36 v146 122) v39 108) 106) 123) 122) 83) v81 20) v73 60) v46 116) v140 88) v14 80) v59 12) v12 92) 63) 56) v4 108) v94 128) 126
    have v655:= R v1 (R (R v159 v565 47) v304 64) 63
    have v237:= R (R v15 (R (R v5 (R (R (R (R v1 (R v80 (R (R v102 (R (R v230 (R (R (R (R v11 (R v31 (R (R v43 (R (R (R v3 v842 20) (R v80 (R (R v102 (R v230 (R (R (R v1 (R (R v576 (R (R (R (R (R v5 (R (R v21 (R v17 (R v301 (R (R v255 (R (R (R (R (R v9 (R v159 (R v489 v341 111) 59) 27) v330 47) v442 91) v367 119) v234 19) 83) v5288 20) 106) 74) 75) v566 55) 42) v59 12) v4 108) v304 64) v188 31) 95) v14 80) 63) (R (R v78 v532 86) v313 90) 82) v263 78) 94) 126) v12 92) 56) 84) v376 150) 184) v242 54) 22) 26) v5325 30) v578 86) v579 90) 94) v12 92) 126) v304 64) 56) 63) (R (R v80 (R v102 (R (R (R v1 (R (R (R (R (R v17 (R (R v45 (R (R (R (R v1 (R (R v62 (R (R v5 (R (R (R v159 (R v49 (R (R (R (R v85 (R v180 (R (R v244 v5334 78) v213 90) 70) 122) v315 38) v835 110) v5341 123) 46) 59) v94 128) v269 106) 42) v104 176) 184) v304 64) 63) v228 60) v565 47) v188 31) 95) v301 94) 74) v566 55) v14 80) v59 12) v12 92) 63) v4 108) v94 128) 126) 56) v269 106) 32) (R (R v102 (R v80 (R (R (R (R v5 (R (R v795 v306 32) v637 106) 42) v14 80) v59 12) v12 92) 56) 126) v4 108) 120) v377 52) 42) v296 88) 36) v4 108
    have v459:= R (R v102 (R (R (R (R (R (R v109 (R v236 (R (R (R v799 (R (R (R (R v102 (R v15 (R (R v109 (R (R (R (R v436 v181 87) v447 91) v559 78) v316 109) 110) v94 128) 36) 126) v237 48) v12 92) v4 108) 95) v316 109) v321 106) 111) 110) v14 80) v59 12) v12 92) v4 108) v94 128) 126) v237 48
    have v848:= R (R (R v102 (R (R (R v19 (R (R (R v15 (R v80 (R v1 (R (R (R (R v5 (R v576 (R v451 (R v230 (R (R (R (R v31 (R (R v21 (R v17 (R (R (R (R v244 (R v280 (R (R v75 (R (R v50 v311 78) v120 93) 94) (R v99 (R (R (R v530 v531 125) v457 62) v271 122) 111) 109) 46) 106) v372 110) v202 79) v242 54) 74) 75) v580 118) 22) v263 78) v578 86) v579 90) 94) 104) 95) 42) v14 80) v59 12) v12 92) 63) 56) 36) v94 128) v377 52) 38) v238 102) v237 48) 126) v4 108) v459 120
    have v379:= R (R v15 (R v102 (R v80 (R v1 (R v5 (R (R (R (R v19 (R (R (R (R v102 (R (R (R (R v80 (R v1 (R (R (R (R v5 (R (R (R (R v5 (R (R v102 (R (R (R (R (R (R (R v848 (R v21 (R v17 (R (R (R v45 (R (R (R (R v301 (R (R (R v582 (R (R v530 (R (R v176 v531 109) v216 79) 125) v271 122) 111) v5593 62) v372 110) 106) v313 90) v263 78) v580 118) 94) v849 86) (R (R (R v15 v87 36) v4 108) (R v80 (R v1 (R (R (R (R (R (R v21 (R (R v848 (R (R v1 (R (R v80 (R (R v5 (R v15 (R v102 (R (R (R v19 (R (R (R (R v62 (R (R (R (R v124 (R (R (R (R (R v568 (R v175 (R (R (R v209 (R v294 (R (R (R (R v31 v486 86) v199 118) v5524 85) v312 22) 54) 93) v847 46) v138 70) 110) 104) (R v80 (R (R (R v62 (R (R (R (R (R (R v17 (R (R v21 (R v5 (R v15 (R v102 (R (R (R v19 (R (R (R v1 (R (R v159 (R v415 (R (R (R (R (R v85 (R v24 v171 107) 123) v713 43) (R (R (R v534 (R v5488 (R (R v5485 v5486 43) v845 45) 41) 46) v846 58) v146 106) 122) v5496 57) v166 60) 61) 59) v339 47) 63) v94 128) v70 34) 38) v238 102) v237 48) 126) 36) 42) 75) v135 10) 74) v12 92) v14 80) v59 12) v91 191) v460 170) 184) v377 52) v4 108) 56) 111) (R v197 v6768 129) 169) v111 3) v126 2) 35) v461 100) v144 164) v141 166) 184) v94 128) v377 52) v70 34) 38) v238 102) v237 48) 126) 36) 42) v459 120) 56) v188 31) 63) v5557 94) 32) v202 79) 75) v12 92) v4 108) v59 12) v14 80) v48 55) 63) 56) 84) 95) 74) 75) 32) v14 80) v59 12) v12 92) v94 128) v238 102) v237 48) 126) v4 108) 42) v459 120) (R (R (R (R v576 (R v230 (R (R (R (R v17 (R v244 (R (R v582 (R (R v530 (R (R (R v50 v531 109) v5186 93) v573 79) 125) v271 122) 111) v372 110) 106) 74) v263 78) v580 118) v579 90) 94) 95) v839 86) v121 62) v55 32) 64) v459 120) 42) v14 80) v59 12) v12 92) 63) 56) v94 128) v238 102) v237 48) 126) v4 108) (R (R (R (R (R v31 (R v312 (R (R (R v43 (R v506 v5169 55) 64) v141 184) v242 54) 166) 22) v850 46) v290 86) v18 120) v119 104) 88) v70 34) 38) v238 102) v237 48) v377 52) 42) 63) 56) 126) 36) v4 108
    have v741:= R v149 v5736 35
    have v317:= R (R v5 (R v1 (R v80 (R v102 (R v15 (R (R v379 (R (R (R (R (R v19 (R (R v9 (R (R v102 (R (R (R v15 (R v5 (R v379 (R (R (R v24 (R (R (R (R (R v45 (R (R v176 (R v819 (R (R (R (R v4545 v210 75) v957 15) v340 71) v259 111) 104) 79) v528 93) 94) (R (R v15 (R v87 (R v80 (R (R (R v1 (R (R (R v102 (R (R v15 (R v5 (R v379 (R (R (R v24 (R (R (R (R v230 (R (R (R v62 (R (R (R (R (R (R v9 (R (R v19 (R (R (R v17 (R (R (R v175 (R (R (R (R v334 (R (R (R v31 (R (R (R v755 v3455 92) v569 20) v136 83) 86) v181 87) v312 22) 90) v193 78) v847 46) v582 106) 110) (R v5 (R (R v1 (R (R (R (R v24 (R (R v22 (R (R v741 v339 47) v48 55) 39) v351 103) 107) v79 43) v108 48) v94 128) 63) v218 167) 42) 111) v135 10) 74) v59 12) v262 34) 38) v238 102) 27) v30 91) v188 31) v14 80) v141 166) v570 151) 184) (R (R v15 (R v5 (R v379 (R (R (R (R (R v24 (R (R v102 (R (R v80 (R (R (R (R (R v404 (R v42 (R v136 (R (R v21 (R v662 v209 110) 75) v583 93) 87) 123) 83) v46 116) v14 80) v59 12) v12 92) 56) v94 128) 126) v108 48) 107) v30 91) v186 60) v556 79) v79 43) 44) 42) 36) v4 108) 52) v55 64) 32) v176 94) v556 79) v584 109) 107) v79 43) v108 48) 44) 42) 36) v94 128) 126) v12 92) v48 55) 63) (R (R v15 (R v5 (R v379 (R (R (R (R (R v102 (R (R v24 (R (R (R v109 (R v236 (R (R (R v209 (R v45 (R v436 v583 87) 95) 93) v176 94) v259 79) 111) 110) v12 92) v584 109) 107) v94 128) 126) v108 48) v14 80) v30 91) v79 43) 44) 42) 36) v4 108) 120) v4 108) 56) 84) 36) v4 108) 95) v14 80) v12 92) v584 109) 107) v79 43) v108 48) 44) 42) 36) v4 108) v94 128) 126) (R (R (R (R (R (R v25 (R v3 (R v31 (R v312 (R (R v569 v591 151) v801 31) 166) 22) 20) 23) v850 46) v290 86) v129 84) v454 87) v119 104) 88) 27) v30 91) 38) v238 102) v262 34) v79 43) v108 48) 44) v48 55) 36) 126) 56) 63) 42) v4 108
    have v597:= R v317 (R (R (R v15 (R (R (R v2 (R (R (R v595 (R v45 (R (R v317 (R v2 (R (R (R (R (R (R v45 (R (R v109 (R v236 (R (R (R (R (R v17 v372 74) v446 90) v282 109) v93 79) v309 78) 111) 110) v59 12) 94) v371 95) v14 80) v318 128) v12 92) v4 108) 120) 127) (R (R (R v0 v810 126) (R v74 (R v2 (R (R (R v5 (R (R (R (R (R (R v49 (R (R (R (R (R v42 (R (R (R (R v231 v18 88) v235 128) (R v45 v598 95) 119) v806 94) 123) v18 88) v711 128) v264 116) v274 190) 176) v581 64) v155 47) v228 60) v269 106) v156 46) 42) v97 44) v13 104) 120) 43) 62) v228 60) 48) 94) 32) v371 95) v13 104) 120) v14 80) v12 92) 36) v4 108) v318 128) 127
    have v706:= R v533 v70 34
    have v23:= R (R v15 (R (R v317 (R (R v15 (R (R (R (R (R v5 (R v597 (R (R (R (R v875 (R (R v113 (R v25 (R (R v0 (R (R (R (R (R (R v451 (R v22 (R (R (R v19 (R v506 v706 184) 38) v164 55) v92 102) 39) 104) (R (R (R v40 v118 111) v318 128) v98 104) 103) (R v74 (R v0 (R (R (R v5 (R (R v43 (R (R (R v449 (R (R v49 (R (R (R v85 (R v633 v598 119) 123) v190 39) v168 122) 47) v510 60) 58) v104 176) v61 190) 184) v356 64) 42) v103 46) v54 54) 62) 43) 48) v431 30) v54 54) v103 46) 62) (R (R (R v230 (R v176 (R (R (R (R v8890 v8891 45) (R v7 (R (R (R (R v656 v176 94) v215 95) v93 79) v282 109) 96) 111) (R (R v50 v1452 93) v7866 109) 125) v263 78) 109) 94) v298 79) (R (R v215 v193 78) v316 109) 110) 126) 23) 95) (R (R v113 v473 95) v454 88) 87) 94) v876 32) (R (R v597 (R v317 (R (R (R (R (R v595 (R v45 (R (R v809 v537 60) v306 48) 94) 32) (R (R v57 (R v317 (R (R v390 v749 83) v12 92) 127) 36) v4 108) 95) v14 80) v12 92) v318 128) 127) 56) v4 108) 120) (R v597 (R v317 (R (R (R (R (R (R (R (R v404 (R v310 (R v36 (R (R (R (R v153 v78 82) v213 90) v849 86) v749 95) 122) 126) 83) v81 20) v73 60) v46 116) v14 80) v12 92) v4 108) v318 128) 127) 56) 52) 56) 42) v14 80) v12 92) v318 128) v97 44) 36) v4 108) 127) v296 88) 36) v4 108
    have v605:= R (R v7 (R v3 (R (R (R v7 (R v3 (R v64 (R v222 v203 30) 82) 84) 32) v23 96) (R (R (R v169 (R v9 (R v25 v283 87) 91) 83) v182 23) v41 27) 31) 84) 32) v23 96
    have v501:= R (R (R (R v11 v251 90) v101 26) v6494 60) v46 116
    have v885:= R (R v36 v168 122) v6551 60
    have v604:= R v148 v884 110
    have v890:= R (R (R v2 (R (R (R (R v231 (R v123 (R v185 (R (R v1 (R v5 (R v3 (R v64 (R (R (R v3 (R v64 (R (R (R (R (R v7 (R v5 (R v0 (R (R v605 (R (R (R (R (R v33 (R v604 v156 48) 46) v885 58) v184 190) v90 54) v203 30) 160) v239 64) 62) 42) 32) v23 96) v13 104) v4 108) v16 128) 82) 84) v46 116) (R v466 (R (R (R (R (R v78 (R v251 (R (R (R v178 (R v148 v156 48) 46) v294 110) (R v1 (R v2 (R (R (R v3 (R v324 (R (R (R v7 (R (R (R (R (R (R v7 (R v1 (R v25 (R v355 v182 31) 23) 63) 32) v591 151) (R (R v9 (R (R v177 v307 28) v366 31) 27) v599 91) 87) v6532 160) v46 116) v601 64) 32) v23 96) v234 19) 83) 84) v602 20) v270 55) 120) 63) 166) 60) 90) v70 34) v199 54) (R v575 v375 118) 102) v381 86) 38) 126) 82) 84) 42) 63) v4 108) 36) 118) 119) v16 128) v46 116) v13 104) 120) (R v185 v63 36) 20) v46 116
    have v609:= R (R v2 (R (R v7 (R v5 (R v1 (R (R v890 (R (R v890 (R v2 (R (R v1 (R (R (R v7 (R v5 (R v0 (R (R (R (R (R v123 (R v9 (R v11 (R (R (R (R v889 (R (R (R v33 (R v604 (R (R v33 v303 58) v206 46) 48) 46) v184 190) v29 30) 160) v303 58) v366 31) v90 54) 26) 27) 118) v349 90) v56 91) v16 128) v239 64) 62) 42) 32) v23 96) v46 116) 63) v13 104) 120) 92) (R (R v466 (R (R v575 (R (R v31 (R v185 (R (R (R (R (R (R v9 (R v3 (R v11 (R (R (R (R v265 (R (R (R v291 (R (R v148 v6678 48) v294 110) 64) v891 166) v763 160) 150) v204 18) v516 30) v366 31) 26) 20) 27) v70 34) v349 90) v34 84) v56 91) v422 28) 36) 22) v199 54) 118) v381 86) 38) v433 128) 126) 92) v13 104) 63) 42) 32) v23 96) 120) v46 116
    have v608:= R v893 (R (R v40 v205 111) (R v22 (R v149 v190 47) 39) 48) 47
    have v898:= R v5 (R v19 (R (R v178 v895 54) v70 34) 38) 42
    have v906:= R v2 (R (R (R (R v609 (R (R v2 (R (R (R (R v185 (R (R v609 (R v2 (R (R (R v185 (R v0 (R (R v7 (R v5 (R v3 (R v64 (R v169 (R (R (R (R v382 (R (R v365 (R (R v74 (R v357 (R v136 (R (R (R (R (R (R v158 (R (R v608 (R (R (R v33 v604 46) (R v2 (R (R v0 (R v5 (R (R v8274 (R v123 v8273 128) 119) (R (R v757 v37 116) (R (R (R (R v33 (R v136 (R (R (R v832 v112 123) v455 128) v168 122) 91) 58) v510 60) v360 87) v90 54) 119) 118) 42) 62) v156 46) 120) 48) v6776 190) 167) v6779 64) 60) v90 54) v66 35) v885 58) v469 55) v319 103) 91) 118) 43) v4 108) 119) v465 87) 39) v13 104) v6 80) v203 30) 83) 82) 84) 42) 32) v23 96) 62) 36) v46 116) v455 128) 120) 127) v63 20) 36) v46 116) (R v3 (R (R v64 (R v2 (R v324 (R (R v609 (R v5 (R v2 (R (R (R v19 (R v470 (R (R (R v7 (R (R (R v382 (R (R v365 (R (R v575 (R v25 (R v136 (R (R (R v78 (R (R (R v24 (R (R v24 (R (R v24 v740 107) v592 75) 107) v612 108) 107) (R (R (R (R v898 (R (R (R (R (R v897 (R (R (R v149 v816 167) (R (R (R (R v323 v126 2) v111 3) v6863 29) v896 15) 31) v205 47) 111) v845 45) v6871 14) v156 48) v294 110) 46) (R v25 (R v31 (R (R (R (R v265 (R v355 (R (R v607 (R (R (R (R (R v323 v6844 45) v126 2) v896 15) v6848 14) v6850 29) 47) v111 3) 31) 30) v6856 167) v591 151) v891 150) 22) 23) 166) v66 35) v813 18) 43) v895 54) 90) v469 55) v319 103) 91) 23) 118) v381 86) 119) v465 87) 39) v13 104) v6 80) 32) v23 96) v70 34) 36) 38) v900 102) v6903 128) 120) 42) 127) v234 19) 83) 120) 82) v46 116) 84) 126) (R (R v2 (R (R (R v24 (R (R v7 (R v185 (R (R (R v382 (R (R v365 (R (R (R (R v25 (R (R (R v9 (R (R (R v608 v816 167) v366 31) v560 19) 27) v469 55) v319 103) 23) v66 35) v158 91) v4 108) 119) v465 87) 39) v13 104) v6 80) 36) 32) v23 96) 43) (R (R v42 v224 123) v625 108) 107) v455 128) 120) v602 60) 20) 120) v46 116) 127) (R v185 v674 36) 92) v46 116) (R (R v3 (R (R v620 v63 36) v46 116) 20) v76 84) 88) 120
    have v327:= R v5 (R v0 v907 62) 42
    have v909:= R v3 (R v1 (R v2 (R (R v7 (R v0 (R (R (R (R v169 (R v153 (R (R (R (R (R (R v42 (R v36 (R (R v17 (R v391 (R (R (R v605 (R v9 (R (R (R (R v403 v908 28) v115 59) v41 31) v502 155) 27) 160) v134 91) v207 11) 75) 12) v327 74) 122) 123) v16 128) v4 108) v6 80) (R v0 (R v3 (R (R v7 (R (R v2 (R (R v153 (R (R v1 (R (R v470 (R (R v5 (R (R (R (R (R v266 (R v357 (R (R (R (R (R v9 (R (R (R v195 (R v543 v5116 160) 188) v41 31) v307 28) 27) (R v1 (R v3 (R (R v0 (R (R (R v7 (R (R v5 (R (R (R (R (R (R (R v153 (R (R (R v30 (R v25 (R (R v605 (R (R (R v33 (R (R (R v82 (R v897 v419 111) 47) (R (R v82 v289 59) v276 47) 48) v884 110) 46) v288 191) v184 190) 160) v182 31) 23) 43) v599 87) v203 30) 82) v165 58) v6 80) v13 104) v16 128) v166 59) v4 108) 42) v239 64) 32) v23 96) v37 116) 62) v34 92) 84) 63) 91) v90 54) v270 55) v166 59) 118) 119) v4 108) v13 104) v165 58) v186 44) 42) v906 52) 36) v239 64) 63) v203 30) 82) v37 116) 120) v34 92) 32) v23 96) 84) 62) 60) v234 19) 82) 83) v37 116) v34 92) v239 64) 62) 32) v23 96) 120) 63) 84
    have v709:= R v5 (R (R v124 (R (R (R v24 (R (R v590 v612 108) v6 80) 107) v66 43) v58 12) 35) v70 34) 42
    have v488:= R (R (R v939 v8598 116) v562 104) v742 108
    have v53:= R v51 (R v15 v493 108) 100
    have v26:= R v2 (R (R v2 (R (R v57 (R v51 v493 100) 108) (R v87 (R (R v53 (R (R v1 (R v2 (R (R v7 (R v5 (R v3 (R v470 (R v909 (R (R (R (R v169 (R v153 (R (R (R (R (R v266 (R (R (R v78 (R v251 (R (R (R (R (R v9 (R v136 (R (R v329 (R (R v563 (R v7099 (R v559 (R (R v838 v211 47) v156 46) 48) 78) 70) v7103 71) 39) v41 31) 87) 27) (R (R v909 (R v2 (R (R v3 (R (R (R v153 (R (R v78 (R (R v278 (R v169 (R (R v243 v453 12) v134 75) 83) 123) v213 122) 90) v381 86) 82) v34 92) v37 116) 84) v594 128) 120) 126) v4 108) 91) v166 59) v601 64) v186 44) 60) 90) v270 55) v381 86) 119) v4 108) v13 104) v6 80) v900 102) 82) 83) v594 128) v37 116) v34 92) 126) 36) 84) 42) 32) v23 96) 120) 63) v63 20) 36) (R v2 (R v382 (R (R v74 (R (R (R (R (R (R (R (R v5 (R (R (R v266 (R (R (R (R v608 (R (R v124 (R (R (R (R v390 (R (R v212 (R v17 (R v153 (R v136 (R (R v278 v327 122) v134 123) 91) 82) 74) 75) v466 126) 83) v63 20) v58 12) v70 38) 34) v514 164) 167) v469 55) v319 103) v465 87) 119) v37 116) v34 92) 42) v906 52) v97 44) v6 80) v918 128) v13 104) v488 100) v66 35) 43) v4 108) 39) 120) 127) 84) 36) 120) (R (R (R v2 v458 120) v4 108) v76 84) 88) 120
    have v487:= R v24 (R v961 (R v8425 v8426 75) 108) 107
    have v653:= R (R (R v31 v748 86) v199 118) v242 22
    have v485:= R (R v854 v55 64) v660 28
    have v640:= R (R (R v26 (R (R v5 (R (R (R (R (R v53 (R (R (R v3 (R (R (R (R v17 (R v36 (R v64 (R (R v327 (R (R (R v5 (R v11 (R (R (R v11 (R (R v187 v241 110) v201 10) 26) (R (R v534 v70 34) (R (R v187 v315 38) v353 110) 46) 38) v201 10) 26) 42) (R v898 v375 102) 118) v172 90) 126) v636 58) 82) 122) 74) v37 116) v76 88) v34 92) 84) v6 80) v4 108) 36) v16 128) v156 46) v483 12) v637 106) 42) v326 60) 56) v1139 170) v639 166
    have v641:= R (R v7 (R v26 (R (R v53 (R (R (R v49 v155 47) v156 46) (R v640 v63 20) 176) 36) v208 64) 56) 32) v23 96
    have v333:= R (R (R (R v26 (R (R v53 (R (R (R v7 (R (R (R (R (R v24 (R (R (R v1 (R (R v49 (R (R (R v330 (R v487 (R v279 (R v105 (R (R v328 (R (R (R (R (R (R v644 (R (R (R v5 (R v51 (R (R (R v114 (R v22 (R (R (R v1 v929 127) v305 63) v762 119) 103) 55) v533 184) v70 34) 36) 42) (R (R (R v31 (R v0 (R (R v209 (R (R v486 (R (R v7192 (R v7190 (R (R v50 v7189 109) v6200 93) 110) 125) (R v390 v1161 92) 122) 85) v642 94) 93) v193 78) 126) 86) v54 62) v242 22) 54) v1176 102) 38) v387 70) v136 83) v210 79) v1182 118) v1184 88) 71) v329 87) 110) 75) 123) 119) v211 39) v1195 111) 47) (R (R (R (R v9 (R (R v1 (R (R v7 (R v26 (R (R v640 v485 20) v157 160) 56) 32) v23 96) 63) v127 127) 27) v30 91) v641 43) v4 108) 176) 63) v30 91) v127 127) 107) v641 43) (R v26 (R (R (R (R (R (R (R v5 (R (R (R v3 (R (R (R v21 (R v324 (R v17 (R v36 (R v42 (R v64 (R (R (R (R (R v9 (R v105 (R v388 v171 107) 111) 27) v241 110) v134 91) v172 90) v135 10) 82) 123) 122) 74) 83) 75) v76 88) v34 92) 84) v81 20) v46 116) 42) v6 80) v4 108) v13 104) v16 128) v483 12) v326 60) 56) 52) v156 46) v208 64) 32) v23 96) v6 80) 36) v4 108) 56) v13 104) v488 100) v16 128
    have v645:= R v391 (R (R v241 v172 90) v1218 10) 74
    have v649:= R (R (R v392 (R v9 (R (R (R v391 v327 74) v388 75) v1233 126) 27) 118) v158 91) v648 119
    have v650:= R (R (R (R v26 (R v5 (R (R (R (R v3 (R (R (R v64 (R v36 (R v42 (R (R v24 (R (R v212 v645 12) v171 75) 107) (R v26 (R (R (R (R (R (R v3 (R (R v42 (R v36 (R v324 (R (R v64 (R (R (R (R (R v1 v649 127) (R (R (R (R (R v5 (R (R (R v173 (R (R v243 v645 12) (R v173 v134 91) 75) 91) v646 127) v331 59) 42) v6 80) v4 108) v34 92) v647 107) 63) v647 107) v6 80) v13 104) 82) v76 88) 83) 122) 123) v34 92) 84) v81 20) v46 116) v16 128) v73 60) v4 108) 56) 43) 123) 122) 82) v76 88) v34 92) 84) v81 20) v73 60) v46 116) 42) 56) v6 80) v4 108) v16 128
    have v651:= R v3 (R (R (R (R v64 (R (R (R (R v148 (R (R (R v40 (R (R v26 (R v53 (R (R v114 (R (R (R (R v31 (R v0 (R (R (R (R v17 v244 74) v58 12) v193 78) v332 90) 126) 86) v77 106) v54 62) v242 22) 54) v91 184) 36) 56) v650 52) 111) v4 108) v6 80) 110) v333 48) v16 128) v13 104) 82) v37 116) v76 88) v34 92) 84
    have v922:= R v53 (R (R (R (R (R (R (R v40 (R v148 (R v3 (R (R (R (R v64 (R (R v1 (R (R (R (R v36 (R v42 v649 123) 122) (R (R (R (R v26 (R v5 (R (R (R v21 (R v17 (R (R (R v334 (R v83 (R (R v278 v112 123) v172 122) 91) 90) v135 10) v207 11) 74) 75) v1326 12) v1328 106) 42) 56) v6 80) v4 108) v16 128) 60) v93 79) v137 107) 127) (R v3 (R (R (R (R (R (R (R (R v40 (R v26 (R (R (R (R (R (R v82 (R (R v42 v646 123) v1300 60) 127) v651 191) v490 59) (R v3 (R (R (R (R (R v7 (R (R (R v25 (R v9 v599 91) 87) v41 27) v182 23) 32) v23 96) v34 92) v76 88) v37 116) 84) 31) v245 47) v48 55) 56) 111) v333 48) v16 128) v4 108) v13 104) v6 80) v34 92) v37 116) 84) 63) 82) v37 116) v76 88) v34 92) 84) 110) 111) v333 48) v16 128) v4 108) v13 104) v6 80) v63 20) 36
    have v221:= R (R v82 v41 31) v393 59
    have v524:= R v26 (R (R v7 (R (R v889 (R v114 v47 184) 160) v54 54) 32) v23 96) 56
    have v72:= R v26 (R (R v53 (R (R (R v7 (R v5 (R (R (R (R (R v148 (R v40 (R (R (R v53 (R (R (R v7 (R (R (R (R v9 (R (R v1 (R (R (R (R (R v40 (R v24 (R (R (R v26 (R (R (R v82 (R (R (R v42 v803 116) v115 123) v166 60) 59) (R v26 (R (R (R v1 (R (R v53 (R v651 v63 20) 36) v48 55) 63) v127 127) v922 43) 56) 191) v48 55) 56) v41 31) v437 47) 107) 111) v333 48) v16 128) v13 104) v6 80) 63) v127 127) 27) v30 91) v922 43) v4 108) 32) v23 96) v674 92) 36) (R (R (R (R v0 (R v1 (R v466 (R (R (R v74 (R v382 (R (R (R v124 (R v178 v507 166) 164) v66 35) v70 34) 39) 43) v174 46) v253 102) 38) 127) 126) v55 63) v142 62) v7708 54) 64) v650 52) 111) 110) v333 48) v16 128) v488 100) v13 104) 42) 32) v23 96) v6 80) 36) v4 108) 56
    have v682:= R v26 (R (R v3 (R (R v864 v46 116) v34 92) 84) v81 20) 56
    have v402:= R v3 (R (R (R v31 (R v11 (R (R v64 v332 82) v217 88) 90) 86) v29 26) v416 22) 84
    have v681:= R (R v82 (R v9 (R (R v25 v682 87) v182 23) 91) 31) v221 27
    have v500:= R v26 (R (R v3 (R (R (R (R v7 (R (R (R v1 (R (R (R v0 (R (R (R v84 (R (R (R (R v220 (R (R (R v7 (R (R (R v1 (R (R v26 (R (R (R (R v3 (R (R v5 (R v0 (R (R (R (R (R v84 (R (R (R v33 (R (R v686 (R (R v681 v91 191) v331 59) 123) v168 122) 58) v402 30) v61 190) 184) v48 55) v103 46) v54 54) v55 64) 62) 42) v34 92) 84) v81 20) v73 60) v4 108) 56) v46 116) 63) v68 127) v72 120) 32) v23 96) (R v222 v680 31) 47) 61) v402 30) v61 190) v47 160) 184) v54 54) v103 46) 62) v55 64) v48 55) 63) v68 127) v72 120) 32) v23 96) v46 116) v34 92) 84) v81 20) 56
    have v225:= R (R v7 (R (R (R v1 (R (R (R v500 (R (R (R (R v26 (R (R v3 (R (R (R (R (R v7 (R (R (R v1 (R v500 (R (R (R (R v681 v55 64) v48 55) v490 59) v106 128) 126) 63) v68 127) v72 120) 32) v23 96) v4 108) v46 116) v34 92) 84) v81 20) 56) (R v245 v276 48) 47) (R v500 (R (R v26 (R (R (R (R v3 (R (R (R v11 (R (R v42 (R (R v7 (R (R (R v1 (R (R (R (R (R (R (R v84 (R (R (R v404 (R (R (R v9 (R (R (R v403 v501 28) (R (R v212 v8030 12) v207 75) 11) v41 31) 27) (R v26 (R (R v3 (R (R (R v7 (R (R (R v1 (R (R (R (R v25 (R v212 (R (R v177 v182 31) v338 28) 12) 23) v134 75) v682 87) v55 64) 63) v68 127) v72 120) 32) v23 96) v34 92) 84) v81 20) 56) 91) v683 19) 83) (R (R v7 (R (R v1 (R v26 (R (R (R (R (R v644 (R v31 (R v84 v257 54) 22) 38) v564 55) v217 86) v421 70) v119 104) 56) 63) v68 127) 32) v23 96) 88) v199 118) 54) v91 184) v1853 155) v288 160) v55 64) v48 55) v490 59) 63) v68 127) v72 120) 32) v23 96) 123) v34 92) 26) v251 90) v46 116) 84) v81 20) v73 60) v4 108) 56) v106 128) 126) 191) v106 128) 126) v6 80) v4 108) 63) v68 127) v72 120) 32) v23 96
    have v414:= R (R (R v7 (R v26 (R v222 v55 64) 56) 32) v23 96) v47 160
    have v345:= R v53 (R (R (R v7 (R (R (R v1 (R v0 (R v26 (R (R (R (R (R v62 (R (R (R v509 (R (R (R v25 (R v159 (R (R (R (R v9 (R (R (R v53 (R (R v3 (R (R (R v505 (R (R (R (R v17 (R v323 (R (R v628 v701 78) v135 10) 14) 74) v203 30) v126 2) v58 12) 82) v111 3) v395 88) 84) v6 80) 36) v103 46) v56 92) 91) v221 27) v702 29) v413 15) 31) 87) v703 23) v343 45) 61) (R v53 (R (R (R v7 (R (R (R v1 (R (R v26 (R (R (R (R v62 (R (R (R v9 (R v0 (R (R (R v3 (R (R v26 (R (R (R v7 (R (R v1 (R (R (R (R v62 (R v53 (R (R (R (R v9 (R (R v0 (R (R (R (R (R v8143 (R v177 v8142 64) 30) (R v222 (R (R v1942 v29 26) (R v197 v7954 129) 156) 30) 28) v126 2) v58 12) v47 160) 62) v56 92) 91) v221 27) v91 191) v111 3) 36) 184) v225 52) v48 55) v55 64) 63) v68 127) 32) v23 96) v72 120) 56) (R (R (R (R v43 (R v220 v61 190) 184) (R v25 (R (R v505 v395 88) v203 82) 87) 30) v182 23) v691 61) 31) 84) v103 46) v54 54) 62) 91) v221 27) v91 191) 184) v225 52) v48 55) v55 64) 56) v289 60) 63) v68 127) v72 120) 32) v23 96) v63 20) 36) 59) v91 191) 184) v225 52) v48 55) v4 108) v55 64) 56) 62) 63) v68 127) v72 120) 32) v23 96) v63 20) 36
    have v344:= R v1 (R (R (R v22 (R (R v285 v746 119) v705 87) 103) v418 39) v419 111) 63
    have v513:= R (R v7 (R v26 (R (R (R v1 (R (R (R (R v62 (R (R (R (R v345 (R (R v53 (R (R (R v5 (R v19 v706 38) 42) (R v148 v253 110) 102) v280 104) 36) v106 128) 126) v49 48) v344 47) v104 176) 184) v225 52) v48 55) v55 64) 63) v68 127) v72 120) 56) 32) v23 96
    have v712:= R v26 (R (R (R v7 (R (R v1 (R (R (R (R v62 (R v53 (R v3 (R (R (R v345 (R (R (R (R v9 (R (R v5 (R v159 (R (R v509 (R (R (R v25 (R (R (R v3 (R (R (R v7 (R v26 (R (R (R v1 (R (R (R (R (R v62 (R (R (R (R v9 (R (R v345 (R (R (R (R v53 (R (R v5 (R (R v513 (R (R v277 (R v31 (R (R (R (R v22 (R v17 (R (R (R v148 v241 110) v135 10) v98 104) 74) 103) v58 12) (R v755 v4217 92) 90) v709 39) 86) 38) v242 22) 54) v49 48) 42) v6 80) 36) v104 176) v144 164) v106 128) 126) v56 92) 91) v221 27) v344 47) v91 191) 184) v225 52) v4 108) v48 55) v55 64) 63) v68 127) v72 120) 56) 32) v23 96) v143 100) 84) (R (R (R (R v893 (R v323 (R (R v148 v8372 48) v98 104) 14) 103) v126 2) v8380 45) v174 110) 46) v283 83) 87) v413 15) v702 29) 61) v703 23) 31) 42) v218 167) 91) v221 27) v91 191) v106 128) 126) v344 47) v111 3) 84) 36) 184) v225 52) v48 55) v55 64) 63) v68 127) 32) v23 96) v72 120) 56
    have v960:= R v5 (R v277 (R (R (R (R v124 (R (R v432 v8371 51) v126 2) 35) v70 34) v958 50) v8451 53) 38) 42
    have v194:= R v53 (R (R (R v7 (R v26 (R (R (R v1 (R (R (R (R (R v62 (R (R (R (R v9 (R (R v345 (R (R (R (R v53 (R v3 (R (R (R v712 (R (R v713 (R (R v11 (R (R v513 (R (R (R v180 (R (R (R v31 (R (R (R (R v25 (R v222 v182 31) 23) v505 87) v516 30) v78 82) 22) v421 88) (R v19 (R v187 v952 118) 102) 86) 70) (R (R (R v7 (R (R v26 (R v1 (R (R (R v345 (R v3 (R (R v53 (R (R (R v62 (R (R (R v712 (R (R (R v513 (R (R (R (R (R v9 (R v5 (R (R (R v22 (R v148 v98 104) 103) v315 48) v709 39) 42) 91) v221 27) v91 191) v106 128) v174 110) 46) v960 54) v517 57) 59) v111 3) v144 164) 184) v55 64) v225 52) 36) v143 100) 84) 126) v344 47) v48 55) 63) 56) v68 127) 32) v23 96) v72 120) 38) v174 110) 46) v960 54) 26) v213 90) 122) v517 57) 59) v111 3) v143 100) 84) 36) v47 160) v144 164) v106 128) 126) v56 92) 91) v221 27) v344 47) v91 191) 184) v225 52) v4 108) v48 55) v55 64) 63) v68 127) v72 120) 56) 32) v23 96) v63 20) 36
    have v737:= R v84 v414 184
    have v727:= R v26 (R (R v3 (R (R (R (R v7 (R (R (R v1 (R (R (R (R v9 (R (R (R (R v0 (R (R v737 v402 30) v54 54) 62) v55 64) v48 55) v41 31) 27) v30 91) v194 43) v4 108) 63) v68 127) v72 120) 32) v23 96) v46 116) v34 92) 84) v81 20) 56
    have v322:= R (R v7 (R (R (R v1 (R (R (R (R v9 (R (R v24 (R v26 (R (R (R (R (R (R v3 (R (R v727 (R (R (R (R v42 (R (R (R v82 (R (R v279 (R (R v196 (R v78 (R (R (R v403 (R v177 v502 160) 155) (R v3 (R v139 v518 83) 84) 19) v217 88) 86) 82) v207 11) 75) v246 111) 47) (R (R v7 (R (R (R v1 (R (R (R (R v9 (R v26 (R (R v3 (R v727 (R (R (R (R (R v177 v288 160) v55 64) v41 31) v501 28) v106 128) 126) 84) v81 20) 56) 27) v30 91) v194 43) v4 108) 63) v68 127) v72 120) 32) v23 96) 191) v115 59) 123) v251 90) v501 28) v106 128) 126) v34 92) 84) v81 20) v73 60) v46 116) v55 64) v48 55) 56) 107) v41 31) 27) v30 91) v194 43) v4 108) 63) v68 127) v72 120) 32) v23 96
    have v634:= R (R v925 (R v926 (R v7558 (R (R v944 v7906 271) (R (R v7874 v7875 745) (R v4134 (R (R v7880 v7881 775) (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R v925 v926 692) (R v7966 (R v944 (R v7961 v7962 724) 271) 270) 713) (R v7876 v7877 746) 735) (R v7878 v7879 766) 756) v7789 776) (R v7884 v7885 796) 786) v921 806) v782 826) v783 846) v784 866) (R (R (R (R (R v7902 (R v7882 v7883 795) 285) v921 806) v782 826) v4087 93) v783 846) 78) v784 866) v4101 887) (R v5152 (R (R (R v547 (R v779 (R v945 (R (R v940 v7862 908) v7861 919) 306) 307) 309) (R (R v547 (R v945 (R (R v940 v7857 908) v834 918) 306) 309) (R (R v827 (R v828 v829 313) 939) v6491 57) 929) 51) (R (R (R (R v779 (R v547 (R v828 (R v5198 (R v834 (R v827 v829 939) 929) 918) 313) 309) 307) v5204 57) v5206 53) v5208 51) 50) 907) 897) v441 53) v343 45) v456 29) 785) 765) 755) 734) 723) 713) 692) (R v7950 v7951 143) 15
    have v638:= R v484 (R (R v634 v207 11) v478 14) 75
    have v730:= R (R (R v86 (R v222 v3144 31) 28) v402 30) v47 160
    have v735:= R v53 (R (R (R (R v7 (R (R (R v1 (R (R v26 (R v0 (R (R (R (R v7 (R (R v1 (R (R (R (R v62 (R (R (R (R v9 (R (R v24 (R v159 (R v415 (R v489 (R (R v414 (R (R v638 v192 109) v259 79) 30) v115 123) 111) 61) 59) 107) v41 31) 27) v30 91) v194 43) v91 191) 184) v322 52) v48 55) v55 64) 63) v68 127) 32) v23 96) v4 108) v72 120) 62) 56) (R (R v487 (R v24 (R v26 (R (R v0 (R (R v53 (R (R (R (R (R (R (R v9 (R (R (R (R v299 (R (R (R v11 (R (R v62 v730 184) v349 92) 90) v524 26) v731 116) 128) v655 48) (R (R (R v24 (R v348 v7066 123) 107) v246 111) v7236 43) 59) v41 31) 27) v30 91) v48 55) v280 104) v103 46) v55 64) v322 52) 36) v54 54) 62) v4 108) 56) 107) 123) v246 111) 47) 63) v68 127) v72 120) 32) v23 96) v194 43) v63 20) 36
    have v657:= R v26 (R (R (R (R v7 (R (R v1 (R (R (R (R v62 (R (R (R (R v9 (R (R v177 v101 28) v41 31) 27) v30 91) v194 43) v47 160) 184) v322 52) v48 55) v55 64) 63) v68 127) 32) v23 96) v72 120) v4 108) 56
    have v152:= R (R (R (R v7 (R (R (R v1 (R (R v9 (R (R v26 (R (R (R (R v62 (R (R (R v3 (R v177 v660 28) 20) (R v735 (R (R (R (R v7 (R (R (R v1 (R (R (R (R v9 (R (R v24 (R v26 (R (R (R v53 (R (R (R v11 (R (R v159 (R (R (R v175 (R v299 (R (R (R (R v280 v653 54) v119 88) v138 70) v174 46) 104) 110) v246 111) v655 48) 47) (R v735 (R (R v11 (R (R (R (R (R (R (R v9 (R (R v7 (R (R (R v1 (R (R v85 v115 123) v166 60) 63) v68 127) v72 120) 32) v23 96) 27) v30 91) v194 43) v4 108) v106 128) v34 92) v213 122) 90) v657 26) 126) 59) 90) v657 26) v6 80) 36) v55 64) v48 55) 56) 107) v41 31) 27) v30 91) v194 43) v4 108) 63) v68 127) v72 120) 32) v23 96) v322 52) v106 128) 126) 84) v47 160) 184) v322 52) v48 55) v55 64) 56) v41 31) 27) v30 91) 63) v68 127) v72 120) 32) v23 96) v4 108) v194 43
    have v226:= R v152 (R (R (R v26 (R v5 (R (R (R (R v185 (R v3 (R (R (R (R v24 (R v212 (R (R v17 (R (R (R v26 (R (R v3 (R (R (R v152 (R (R (R v5 (R v185 (R v212 (R (R (R v9 (R v196 (R (R v7 (R (R v1 (R (R (R v17 (R (R (R (R v0 (R (R (R (R v36 (R v737 v16 120) 128) v203 30) v54 54) v327 122) 62) v73 60) v55 64) v48 55) 74) v6 80) v41 31) 63) v97 127) 32) v23 96) 82) 27) v30 91) v79 43) 75) 36) 42) v350 12) v183 108) 44) v46 116) v34 92) 84) v81 20) 56) (R (R (R v42 (R (R v175 v171 111) v241 110) 123) v251 90) v106 128) 126) v135 10) 74) v6 80) 75) 107) v34 92) v79 43) v108 48) 84) 36) v81 20) v73 60) v46 116) 42) 56) v350 12) v183 108) 44
    have v739:= R (R v26 (R v152 (R (R (R v7 (R v53 (R (R v1 (R (R v0 (R (R v114 (R (R v5 (R (R (R v9 (R (R v24 (R (R (R (R (R v109 (R v299 (R (R (R (R v82 (R v415 (R (R v414 v638 30) v115 123) 61) 59) v259 79) v339 47) v125 109) 111) 110) v16 128) v13 104) v6 80) v108 48) 107) v41 31) 27) v30 91) v79 43) 42) v91 191) 184) v54 54) 62) v48 55) 63) v97 127) 36) 32) v23 96) v183 108) 44) 56) v226 52
    have v526:= R (R v7 (R v0 (R v152 (R v53 (R (R v1 (R (R v5 (R (R (R v9 (R (R v26 (R (R (R v114 (R (R (R (R (R (R v26 (R v152 (R v53 (R (R v1 (R (R v0 (R (R v114 (R (R v5 (R (R v24 (R (R (R (R v152 (R v5 (R v53 (R (R v24 (R (R (R (R v9 (R (R v26 (R (R v1 (R (R (R v7 (R (R v0 (R (R v11 (R (R v212 (R (R (R (R (R (R v114 (R (R v159 (R v415 (R v489 (R (R v414 (R v634 v478 14) 30) v192 109) 111) 61) 59) v91 191) 184) v54 54) v739 120) (R (R v21 v625 108) v707 75) 11) v6 80) v210 79) 75) v349 92) 90) v524 26) 62) v41 31) 32) v23 96) v48 55) 63) v97 127) 56) v226 52) 27) v30 91) v350 12) v183 108) 107) v79 43) 36) 42) 44) (R (R v487 (R (R v152 (R (R v5 (R v53 (R (R (R v9 (R (R v26 (R (R v1 (R (R (R v7 (R (R v0 (R (R v11 (R (R (R v114 v730 184) v54 54) v349 92) 90) v524 26) 62) v41 31) 32) v23 96) v48 55) 63) v97 127) 56) v226 52) 27) v30 91) v79 43) 36) 42) v183 108) 44) (R (R v299 (R (R v19 v178 38) v92 102) 104) v731 128) 116) 123) v246 111) 47) v108 48) v262 34) 107) v79 43) 42) v141 166) 184) v54 54) 62) v48 55) 63) v97 127) 36) 44) 56) v226 52) v103 46) v739 120) v485 20) v47 160) 184) v54 54) v48 55) 56) v226 52) 27) v30 91) v79 43) 42) v183 108) 63) v97 127) 36) 44) 62) 32) v23 96
    have v527:= R v152 (R v5 (R v53 (R (R (R v24 (R (R v526 (R (R (R (R (R v299 (R v87 (R (R (R v212 (R v42 v171 123) 75) v37 116) v34 92) 84) 111) v13 104) v350 12) v186 60) v106 128) 126) v183 108) 107) v79 43) v108 48) 36) 42) 44
    exact finish (R v606 (R v254 (R (R v7 (R v26 (R v152 (R (R (R v7 (R v26 (R v152 (R (R v53 (R (R v1 (R (R (R (R v62 (R (R v5 (R (R (R v9 (R (R v26 (R v152 (R (R v53 (R (R v1 (R (R (R (R v62 (R (R (R v5 (R (R (R v24 (R v526 (R (R (R (R v3 (R (R v17 (R (R (R v152 (R (R (R v26 (R v53 (R (R v1 (R (R (R (R v62 (R (R v5 (R (R (R v24 (R v526 (R (R (R v22 v741 39) v351 103) v106 128) 126) 107) v79 43) v108 48) 42) v218 167) 184) v527 120) v226 52) v48 55) 63) v97 127) 36) 56) v6 80) v183 108) 44) (R (R v299 (R v175 (R (R (R (R v241 (R v19 (R v294 v653 54) 38) 90) v92 102) v119 88) v138 70) 110) 104) v246 111) 47) v135 10) 74) v34 92) 84) v350 12) v262 34) v106 128) 126) 107) v79 43) v108 48) 42) v6 80) v141 166) 184) v527 120) v226 52) v48 55) 63) v97 127) 36) v183 108) 44) 56) v485 20) 27) v30 91) v79 43) 42) v47 160) 184) v527 120) v226 52) v48 55) 63) v97 127) 36) v183 108) 44) 56) 32) v23 96) (R (R v1 (R v53 v97 36) 127) v55 63) 64) 44) 56) 32) v23 96) 76) 36)
  dsimp only
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact p589744
