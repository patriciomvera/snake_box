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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2:= by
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
  have p81 : (f 2 → f 10 → f 18 → False):= fun t2 t10 t18 => upper 2 1 10 18 (by decide) t2 (basePin 0 (by simp) (by decide)) t10 t18
  have p148 : (f 3 → f 11 → f 19 → False):= fun t3 t11 t19 => upper 3 1 11 19 (by decide) t3 (basePin 0 (by simp) (by decide)) t11 t19
  have p165 : (f 3 → ¬f 4 → ¬f 7 → ¬f 11 → ¬f 19 → ¬f 35 → ¬f 67 → ¬f 131 → False):= fun n3 n4 n7 n11 n19 n35 n67 n131 => lowFive 2 3 6 10 18 34 0 (by decide +kernel) n3 n67 n131 n4 n7 n11 n19 n35
  have p194 : (f 3 → f 4 → f 36 → False):= fun t3 t4 t36 => upper 4 3 8 36 (by decide) t4 t3 (basePin 7 (by simp) (by decide)) t36
  have p204 : (f 2 → f 4 → f 36 → False):= fun t2 t4 t36 => upper 4 2 8 36 (by decide) t4 t2 (basePin 7 (by simp) (by decide)) t36
  have p212 : (f 4 → f 12 → f 20 → False):= fun t4 t12 t20 => upper 4 8 12 20 (by decide) t4 (basePin 7 (by simp) (by decide)) t12 t20
  have p213 : (f 4 → f 12 → f 36 → False):= fun t4 t12 t36 => upper 4 8 12 36 (by decide) t4 (basePin 7 (by simp) (by decide)) t12 t36
  have p215 : (f 4 → f 20 → f 36 → False):= fun t4 t20 t36 => upper 4 8 20 36 (by decide) t4 (basePin 7 (by simp) (by decide)) t20 t36
  have p232 : (f 4 → f 68 → False):= fun n4 n68 => square 4 8 68 72 (by unfold near; decide) n4 (basePin 7 (by simp) (by decide)) n68 (alt 7 (by simp) (by decide))
  have p316 : (f 2 → f 6 → f 38 → False):= fun t2 t6 t38 => upper 6 2 8 38 (by decide) t6 t2 (basePin 7 (by simp) (by decide)) t38
  have p318 : (f 6 → f 14 → f 22 → False):= fun t6 t14 t22 => upper 6 8 14 22 (by decide) t6 (basePin 7 (by simp) (by decide)) t14 t22
  have p319 : (f 6 → f 14 → f 38 → False):= fun t6 t14 t38 => upper 6 8 14 38 (by decide) t6 (basePin 7 (by simp) (by decide)) t14 t38
  have p321 : (f 6 → f 22 → f 38 → False):= fun t6 t22 t38 => upper 6 8 22 38 (by decide) t6 (basePin 7 (by simp) (by decide)) t22 t38
  have p344 : (f 6 → f 70 → False):= fun n6 n70 => square 6 8 70 72 (by unfold near; decide) n6 (basePin 7 (by simp) (by decide)) n70 (alt 7 (by simp) (by decide))
  have p365 : (f 7 → f 23 → f 39 → False):= fun t7 t23 t39 => upper 7 8 23 39 (by decide) t7 (basePin 7 (by simp) (by decide)) t23 t39
  have p388 : (¬f 3 → ¬f 5 → f 7 → ¬f 15 → ¬f 23 → ¬f 39 → ¬f 71 → ¬f 135 → False):= fun n3 n5 n7 n15 n23 n39 n71 n135 => lowFive 6 2 4 14 22 38 7 (by decide +kernel) n7 n71 n135 n3 n5 n15 n23 n39
  have p398 : (f 7 → f 71 → False):= fun n7 n71 => square 7 8 71 72 (by unfold near; decide) n7 (basePin 7 (by simp) (by decide)) n71 (alt 7 (by simp) (by decide))
  have p405 : (f 129 → f 135 → False):= exclude 0 6 (by decide +kernel)
  have p412 : (f 6 → f 7 → False):= fun t6 t7 => upper 8 6 7 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t7 (alt 7 (by simp) (by decide))
  have p419 : (f 7 → f 16 → False):= fun t7 t16 => upper 8 7 16 72 (by decide) (basePin 7 (by simp) (by decide)) t7 t16 (alt 7 (by simp) (by decide))
  have p429 : (f 6 → f 16 → False):= fun t6 t16 => upper 8 6 16 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t16 (alt 7 (by simp) (by decide))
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
  have p455 : (f 40 → f 104 → False):= fun n40 n104 => square 8 40 72 104 (by unfold near; decide) (basePin 7 (by simp) (by decide)) n40 (alt 7 (by simp) (by decide)) n104
  have p537 : (f 10 → f 12 → f 14 → f 42 → False):= fun t10 t12 t14 t42 => upper 10 12 14 42 (by decide) t10 t12 t14 t42
  have p539 : (f 2 → f 10 → f 12 → f 26 → False):= fun t2 t10 t12 t26 => upper 10 2 12 26 (by decide) t10 t2 t12 t26
  have p540 : (f 2 → f 10 → f 12 → f 42 → False):= fun t2 t10 t12 t42 => upper 10 2 12 42 (by decide) t10 t2 t12 t42
  have p542 : (f 10 → f 12 → f 26 → f 42 → False):= fun t10 t12 t26 t42 => upper 10 12 26 42 (by decide) t10 t12 t26 t42
  have p543 : (f 10 → f 12 → f 26 → f 74 → False):= fun t10 t12 t26 t74 => upper 10 12 26 74 (by decide) t10 t12 t26 t74
  have p544 : (f 10 → f 12 → f 42 → f 74 → False):= fun t10 t12 t42 t74 => upper 10 12 42 74 (by decide) t10 t12 t42 t74
  have p554 : (f 10 → f 26 → f 42 → f 74 → False):= fun t10 t26 t42 t74 => upper 10 26 42 74 (by decide) t10 t26 t42 t74
  have p556 : (¬f 2 → ¬f 9 → f 10 → ¬f 14 → ¬f 26 → ¬f 42 → ¬f 74 → ¬f 138 → False):= fun n2 n9 n10 n14 n26 n42 n74 n138 => lowFive 9 1 8 13 25 41 11 (by decide +kernel) n10 n74 n138 n2 n9 n14 n26 n42
  have p572 : (f 129 → f 138 → False):= exclude 0 9 (by decide +kernel)
  have p582 : (f 11 → f 12 → f 15 → f 27 → False):= fun t11 t12 t15 t27 => upper 11 12 15 27 (by decide) t11 t12 t15 t27
  have p583 : (f 11 → f 12 → f 15 → f 43 → False):= fun t11 t12 t15 t43 => upper 11 12 15 43 (by decide) t11 t12 t15 t43
  have p585 : (f 3 → f 11 → f 12 → f 27 → False):= fun t3 t11 t12 t27 => upper 11 3 12 27 (by decide) t11 t3 t12 t27
  have p586 : (f 3 → f 11 → f 12 → f 43 → False):= fun t3 t11 t12 t43 => upper 11 3 12 43 (by decide) t11 t3 t12 t43
  have p588 : (f 11 → f 12 → f 27 → f 43 → False):= fun t11 t12 t27 t43 => upper 11 12 27 43 (by decide) t11 t12 t27 t43
  have p590 : (f 11 → f 12 → f 43 → f 75 → False):= fun t11 t12 t43 t75 => upper 11 12 43 75 (by decide) t11 t12 t43 t75
  have p607 : (f 3 → f 11 → f 27 → f 43 → False):= fun t3 t11 t27 t43 => upper 11 3 27 43 (by decide) t11 t3 t27 t43
  have p610 : (f 11 → f 27 → f 43 → f 75 → False):= fun t11 t27 t43 t75 => upper 11 27 43 75 (by decide) t11 t27 t43 t75
  have p620 : (f 11 → f 12 → f 43 → f 44 → False):= square 11 12 43 44 (by unfold near; decide)
  have p621 : (f 11 → f 12 → f 75 → f 76 → False):= square 11 12 75 76 (by unfold near; decide)
  have p668 : (¬f 4 → ¬f 10 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n4 n10 n12 n16 n28 n44 n76 n140 => lowFive 11 3 9 15 27 43 10 (by decide +kernel) n12 n76 n140 n4 n10 n16 n28 n44
  have p669 : (¬f 4 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n4 n11 n12 n16 n28 n44 n76 n140 => lowFive 11 3 10 15 27 43 9 (by decide +kernel) n12 n76 n140 n4 n11 n16 n28 n44
  have p670 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n4 n10 n11 n12 n28 n44 n76 n140 => lowFive 11 3 9 10 27 43 15 (by decide +kernel) n12 n76 n140 n4 n10 n11 n28 n44
  have p673 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 76 → ¬f 140 → False):= fun n4 n10 n11 n12 n16 n28 n76 n140 => lowFive 11 3 9 10 15 27 43 (by decide +kernel) n12 n76 n140 n4 n10 n11 n16 n28
  have p674 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 140 → False):= fun n4 n10 n11 n12 n16 n28 n44 n140 => lowSix 11 3 9 10 15 27 43 (by decide +kernel) n12 n140 n4 n10 n11 n16 n28 n44
  have p684 : (f 136 → f 140 → False):= exclude 7 11 (by decide +kernel)
  have p690 : (f 14 → f 15 → False):= fun t14 t15 => upper 13 14 15 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t15 (alt 12 (by simp) (by decide))
  have p699 : (f 14 → f 29 → False):= fun t14 t29 => upper 13 14 29 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t29 (alt 12 (by simp) (by decide))
  have p709 : (f 15 → f 29 → False):= fun t15 t29 => upper 13 15 29 77 (by decide) (basePin 12 (by simp) (by decide)) t15 t29 (alt 12 (by simp) (by decide))
  have p720 : (f 29 → f 45 → False):= fun t29 t45 => upper 13 29 45 77 (by decide) (basePin 12 (by simp) (by decide)) t29 t45 (alt 12 (by simp) (by decide))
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
  have p753 : (f 6 → f 14 → f 30 → False):= fun t6 t14 t30 => upper 14 6 13 30 (by decide) t14 t6 (basePin 12 (by simp) (by decide)) t30
  have p868 : (f 12 → f 14 → f 16 → False):= fun t12 t14 t16 => upper 16 8 12 14 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t14
  have p878 : (f 12 → f 16 → f 32 → False):= fun t12 t16 t32 => upper 16 8 12 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t32
  have p879 : (f 12 → f 16 → f 48 → False):= fun t12 t16 t48 => upper 16 8 12 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t48
  have p884 : (f 16 → f 32 → f 48 → False):= fun t16 t32 t48 => upper 16 8 32 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t32 t48
  have p985 : (f 18 → f 20 → f 22 → f 26 → False):= fun t18 t20 t22 t26 => upper 18 20 22 26 (by decide) t18 t20 t22 t26
  have p986 : (f 2 → f 18 → f 20 → f 22 → False):= fun t2 t18 t20 t22 => upper 18 2 20 22 (by decide) t18 t2 t20 t22
  have p987 : (f 18 → f 20 → f 22 → f 50 → False):= fun t18 t20 t22 t50 => upper 18 20 22 50 (by decide) t18 t20 t22 t50
  have p991 : (f 18 → f 20 → f 26 → f 82 → False):= fun t18 t20 t26 t82 => upper 18 20 26 82 (by decide) t18 t20 t26 t82
  have p997 : (f 18 → f 22 → f 26 → f 82 → False):= fun t18 t22 t26 t82 => upper 18 22 26 82 (by decide) t18 t22 t26 t82
  have p1035 : (f 19 → f 20 → f 23 → f 27 → False):= fun t19 t20 t23 t27 => upper 19 20 23 27 (by decide) t19 t20 t23 t27
  have p1038 : (f 19 → f 20 → f 23 → f 83 → False):= fun t19 t20 t23 t83 => upper 19 20 23 83 (by decide) t19 t20 t23 t83
  have p1055 : (f 3 → f 19 → f 23 → f 27 → False):= fun t3 t19 t23 t27 => upper 19 3 23 27 (by decide) t19 t3 t23 t27
  have p1056 : (f 19 → f 23 → f 27 → f 51 → False):= fun t19 t23 t27 t51 => upper 19 23 27 51 (by decide) t19 t23 t27 t51
  have p1057 : (f 19 → f 23 → f 27 → f 83 → False):= fun t19 t23 t27 t83 => upper 19 23 27 83 (by decide) t19 t23 t27 t83
  have p1065 : (¬f 3 → ¬f 17 → f 19 → ¬f 23 → ¬f 27 → ¬f 51 → ¬f 83 → ¬f 147 → False):= fun n3 n17 n19 n23 n27 n51 n83 n147 => lowFive 18 2 16 22 26 50 19 (by decide +kernel) n19 n83 n147 n3 n17 n23 n27 n51
  have p1082 : (f 129 → f 147 → False):= exclude 0 18 (by decide +kernel)
  have p1094 : (f 18 → f 19 → f 20 → f 52 → False):= fun t18 t19 t20 t52 => upper 20 18 19 52 (by decide) t20 t18 t19 t52
  have p1126 : (¬f 4 → ¬f 18 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False):= fun n4 n18 n20 n24 n28 n52 n84 n148 => lowFive 19 3 17 23 27 51 18 (by decide +kernel) n20 n84 n148 n4 n18 n24 n28 n52
  have p1127 : (¬f 4 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False):= fun n4 n19 n20 n24 n28 n52 n84 n148 => lowFive 19 3 18 23 27 51 17 (by decide +kernel) n20 n84 n148 n4 n19 n24 n28 n52
  have p1129 : (¬f 4 → ¬f 18 → ¬f 19 → f 20 → ¬f 24 → ¬f 52 → ¬f 84 → ¬f 148 → False):= fun n4 n18 n19 n20 n24 n52 n84 n148 => lowFive 19 3 17 18 23 51 27 (by decide +kernel) n20 n84 n148 n4 n18 n19 n24 n52
  have p1131 : (¬f 4 → ¬f 18 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 84 → ¬f 148 → False):= fun n4 n18 n19 n20 n24 n28 n84 n148 => lowFive 19 3 17 18 23 27 51 (by decide +kernel) n20 n84 n148 n4 n18 n19 n24 n28
  have p1144 : (f 140 → f 148 → False):= exclude 11 19 (by decide +kernel)
  have p1149 : (f 21 → f 22 → f 23 → f 29 → False):= fun t21 t22 t23 t29 => upper 21 22 23 29 (by decide) t21 t22 t23 t29
  have p1151 : (f 21 → f 22 → f 23 → f 53 → False):= fun t21 t22 t23 t53 => upper 21 22 23 53 (by decide) t21 t22 t23 t53
  have p1245 : (¬f 6 → ¬f 18 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False):= fun n6 n18 n22 n24 n30 n54 n86 n150 => lowFive 21 5 17 23 29 53 20 (by decide +kernel) n22 n86 n150 n6 n18 n24 n30 n54
  have p1247 : (¬f 6 → ¬f 21 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False):= fun n6 n21 n22 n24 n30 n54 n86 n150 => lowFive 21 5 20 23 29 53 17 (by decide +kernel) n22 n86 n150 n6 n21 n24 n30 n54
  have p1250 : (¬f 6 → ¬f 18 → ¬f 21 → f 22 → ¬f 24 → ¬f 30 → ¬f 86 → ¬f 150 → False):= fun n6 n18 n21 n22 n24 n30 n86 n150 => lowFive 21 5 17 20 23 29 53 (by decide +kernel) n22 n86 n150 n6 n18 n21 n24 n30
  have p1261 : (f 136 → f 150 → False):= exclude 7 21 (by decide +kernel)
  have p1263 : (f 140 → f 150 → False):= exclude 11 21 (by decide +kernel)
  have p1287 : (f 7 → f 21 → f 23 → f 31 → False):= fun t7 t21 t23 t31 => upper 23 7 21 31 (by decide) t23 t7 t21 t31
  have p1299 : (f 7 → f 23 → f 31 → f 55 → False):= fun t7 t23 t31 t55 => upper 23 7 31 55 (by decide) t23 t7 t31 t55
  have p1304 : (¬f 7 → ¬f 19 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → ¬f 151 → False):= fun n7 n19 n23 n24 n31 n55 n87 n151 => lowFive 22 6 18 23 30 54 20 (by decide +kernel) n23 n87 n151 n7 n19 n24 n31 n55
  have p1305 : (¬f 7 → ¬f 21 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → ¬f 151 → False):= fun n7 n21 n23 n24 n31 n55 n87 n151 => lowFive 22 6 20 23 30 54 18 (by decide +kernel) n23 n87 n151 n7 n21 n24 n31 n55
  have p1306 : (¬f 7 → ¬f 19 → ¬f 21 → f 23 → ¬f 24 → ¬f 55 → ¬f 87 → ¬f 151 → False):= fun n7 n19 n21 n23 n24 n55 n87 n151 => lowFive 22 6 18 20 23 54 30 (by decide +kernel) n23 n87 n151 n7 n19 n21 n24 n55
  have p1308 : (¬f 7 → ¬f 19 → ¬f 21 → f 23 → ¬f 24 → ¬f 31 → ¬f 87 → ¬f 151 → False):= fun n7 n19 n21 n23 n24 n31 n87 n151 => lowFive 22 6 18 20 23 30 54 (by decide +kernel) n23 n87 n151 n7 n19 n21 n24 n31
  have p1319 : (f 136 → f 151 → False):= exclude 7 22 (by decide +kernel)
  have p1321 : (f 140 → f 151 → False):= exclude 11 22 (by decide +kernel)
  have p1325 : (f 148 → f 151 → False):= exclude 19 22 (by decide +kernel)
  have p1329 : (f 22 → f 23 → f 24 → False):= fun t22 t23 t24 => upper 24 8 22 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t23
  have p1333 : (f 20 → f 23 → f 24 → False):= fun t20 t23 t24 => upper 24 8 20 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t23
  have p1336 : (f 23 → f 24 → f 32 → False):= fun t23 t24 t32 => upper 24 8 23 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t32
  have p1339 : (f 23 → f 24 → f 56 → False):= fun t23 t24 t56 => upper 24 8 23 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t56
  have p1346 : (f 22 → f 24 → f 32 → False):= fun t22 t24 t32 => upper 24 8 22 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t32
  have p1352 : (f 20 → f 24 → f 32 → False):= fun t20 t24 t32 => upper 24 8 20 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t32
  have p1358 : (f 24 → f 32 → f 56 → False):= fun t24 t32 t56 => upper 24 8 32 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t32 t56
  have p1472 : (f 10 → f 18 → f 26 → f 30 → False):= fun t10 t18 t26 t30 => upper 26 10 18 30 (by decide) t26 t10 t18 t30
  have p1482 : (¬f 10 → ¬f 18 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False):= fun n10 n18 n26 n28 n30 n58 n90 n154 => lowFive 25 9 17 27 29 57 24 (by decide +kernel) n26 n90 n154 n10 n18 n28 n30 n58
  have p1485 : (¬f 10 → ¬f 25 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False):= fun n10 n25 n26 n28 n30 n58 n90 n154 => lowFive 25 9 24 27 29 57 17 (by decide +kernel) n26 n90 n154 n10 n25 n28 n30 n58
  have p1500 : (f 140 → f 154 → False):= exclude 11 25 (by decide +kernel)
  have p1543 : (¬f 11 → ¬f 19 → f 27 → ¬f 28 → ¬f 31 → ¬f 59 → ¬f 91 → ¬f 155 → False):= fun n11 n19 n27 n28 n31 n59 n91 n155 => lowFive 26 10 18 27 30 58 24 (by decide +kernel) n27 n91 n155 n11 n19 n28 n31 n59
  have p1549 : (f 27 → f 28 → f 31 → f 32 → False):= square 27 28 31 32 (by unfold near; decide)
  have p1560 : (f 140 → f 155 → False):= exclude 11 26 (by decide +kernel)
  have p1564 : (f 148 → f 155 → False):= exclude 19 26 (by decide +kernel)
  have p1568 : (f 26 → f 27 → f 28 → f 32 → False):= fun t26 t27 t28 t32 => upper 28 26 27 32 (by decide) t28 t26 t27 t32
  have p1569 : (f 20 → f 26 → f 27 → f 28 → False):= fun t20 t26 t27 t28 => upper 28 20 26 27 (by decide) t28 t20 t26 t27
  have p1570 : (f 12 → f 26 → f 27 → f 28 → False):= fun t12 t26 t27 t28 => upper 28 12 26 27 (by decide) t28 t12 t26 t27
  have p1573 : (f 20 → f 27 → f 28 → f 32 → False):= fun t20 t27 t28 t32 => upper 28 20 27 32 (by decide) t28 t20 t27 t32
  have p1574 : (f 12 → f 27 → f 28 → f 32 → False):= fun t12 t27 t28 t32 => upper 28 12 27 32 (by decide) t28 t12 t27 t32
  have p1577 : (f 12 → f 20 → f 27 → f 28 → False):= fun t12 t20 t27 t28 => upper 28 12 20 27 (by decide) t28 t12 t20 t27
  have p1578 : (f 20 → f 27 → f 28 → f 60 → False):= fun t20 t27 t28 t60 => upper 28 20 27 60 (by decide) t28 t20 t27 t60
  have p1580 : (f 12 → f 27 → f 28 → f 60 → False):= fun t12 t27 t28 t60 => upper 28 12 27 60 (by decide) t28 t12 t27 t60
  have p1584 : (f 12 → f 26 → f 28 → f 32 → False):= fun t12 t26 t28 t32 => upper 28 12 26 32 (by decide) t28 t12 t26 t32
  have p1593 : (f 12 → f 20 → f 28 → f 32 → False):= fun t12 t20 t28 t32 => upper 28 12 20 32 (by decide) t28 t12 t20 t32
  have p1657 : (f 21 → f 29 → f 61 → False):= fun t21 t29 t61 => upper 29 13 21 61 (by decide) t29 (basePin 12 (by simp) (by decide)) t21 t61
  have p1689 : (f 22 → f 29 → f 30 → f 32 → False):= fun t22 t29 t30 t32 => upper 30 22 29 32 (by decide) t30 t22 t29 t32
  have p1703 : (f 22 → f 26 → f 30 → f 32 → False):= fun t22 t26 t30 t32 => upper 30 22 26 32 (by decide) t30 t22 t26 t32
  have p1705 : (f 26 → f 30 → f 32 → f 62 → False):= fun t26 t30 t32 t62 => upper 30 26 32 62 (by decide) t30 t26 t32 t62
  have p1706 : (f 26 → f 30 → f 32 → f 94 → False):= fun t26 t30 t32 t94 => upper 30 26 32 94 (by decide) t30 t26 t32 t94
  have p1707 : (f 14 → f 22 → f 30 → f 32 → False):= fun t14 t22 t30 t32 => upper 30 14 22 32 (by decide) t30 t14 t22 t32
  have p1708 : (f 22 → f 30 → f 32 → f 62 → False):= fun t22 t30 t32 t62 => upper 30 22 32 62 (by decide) t30 t22 t32 t62
  have p1714 : (f 22 → f 26 → f 30 → f 62 → False):= fun t22 t26 t30 t62 => upper 30 22 26 62 (by decide) t30 t22 t26 t62
  have p1718 : (f 26 → f 30 → f 62 → f 94 → False):= fun t26 t30 t62 t94 => upper 30 26 62 94 (by decide) t30 t26 t62 t94
  have p1730 : (f 30 → f 32 → f 62 → f 64 → False):= square 30 32 62 64 (by unfold near; decide)
  have p1747 : (f 27 → f 29 → f 31 → f 32 → False):= fun t27 t29 t31 t32 => upper 31 27 29 32 (by decide) t31 t27 t29 t32
  have p1748 : (f 23 → f 29 → f 31 → f 32 → False):= fun t23 t29 t31 t32 => upper 31 23 29 32 (by decide) t31 t23 t29 t32
  have p1752 : (f 23 → f 27 → f 31 → f 32 → False):= fun t23 t27 t31 t32 => upper 31 23 27 32 (by decide) t31 t23 t27 t32
  have p1753 : (f 15 → f 27 → f 31 → f 32 → False):= fun t15 t27 t31 t32 => upper 31 15 27 32 (by decide) t31 t15 t27 t32
  have p1754 : (f 27 → f 31 → f 32 → f 63 → False):= fun t27 t31 t32 t63 => upper 31 27 32 63 (by decide) t31 t27 t32 t63
  have p1756 : (f 15 → f 23 → f 31 → f 32 → False):= fun t15 t23 t31 t32 => upper 31 15 23 32 (by decide) t31 t15 t23 t32
  have p1757 : (f 23 → f 31 → f 32 → f 63 → False):= fun t23 t31 t32 t63 => upper 31 23 32 63 (by decide) t31 t23 t32 t63
  have p1758 : (f 23 → f 31 → f 32 → f 95 → False):= fun t23 t31 t32 t95 => upper 31 23 32 95 (by decide) t31 t23 t32 t95
  have p1814 : (f 28 → f 31 → f 32 → f 64 → False):= fun t28 t31 t32 t64 => upper 32 28 31 64 (by decide) t32 t28 t31 t64
  have p1821 : (f 31 → f 32 → f 64 → f 96 → False):= fun t31 t32 t64 t96 => upper 32 31 64 96 (by decide) t32 t31 t64 t96
  have p1840 : (f 24 → f 32 → f 64 → f 96 → False):= fun t24 t32 t64 t96 => upper 32 24 64 96 (by decide) t32 t24 t64 t96
  have p1842 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n28 n30 n32 n64 n96 n160 => lowFive 31 15 23 27 29 63 30 (by decide +kernel) n32 n96 n160 n16 n24 n28 n30 n64
  have p1843 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n28 n31 n32 n64 n96 n160 => lowFive 31 15 23 27 30 63 29 (by decide +kernel) n32 n96 n160 n16 n24 n28 n31 n64
  have p1844 : (¬f 16 → ¬f 24 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n30 n31 n32 n64 n96 n160 => lowFive 31 15 23 29 30 63 27 (by decide +kernel) n32 n96 n160 n16 n24 n30 n31 n64
  have p1847 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n28 n30 n31 n32 n96 n160 => lowFive 31 15 23 27 29 30 63 (by decide +kernel) n32 n96 n160 n16 n24 n28 n30 n31
  have p1855 : (f 140 → f 160 → False):= exclude 11 31 (by decide +kernel)
  have p1953 : (f 34 → f 36 → f 38 → f 42 → False):= fun t34 t36 t38 t42 => upper 34 36 38 42 (by decide) t34 t36 t38 t42
  have p1955 : (f 2 → f 34 → f 36 → f 38 → False):= fun t2 t34 t36 t38 => upper 34 2 36 38 (by decide) t34 t2 t36 t38
  have p1957 : (f 34 → f 36 → f 42 → f 50 → False):= fun t34 t36 t42 t50 => upper 34 36 42 50 (by decide) t34 t36 t42 t50
  have p1958 : (f 2 → f 34 → f 36 → f 42 → False):= fun t2 t34 t36 t42 => upper 34 2 36 42 (by decide) t34 t2 t36 t42
  have p1963 : (f 34 → f 38 → f 42 → f 50 → False):= fun t34 t38 t42 t50 => upper 34 38 42 50 (by decide) t34 t38 t42 t50
  have p1964 : (f 2 → f 34 → f 38 → f 42 → False):= fun t2 t34 t38 t42 => upper 34 2 38 42 (by decide) t34 t2 t38 t42
  have p2011 : (f 35 → f 36 → f 39 → f 43 → False):= fun t35 t36 t39 t43 => upper 35 36 39 43 (by decide) t35 t36 t39 t43
  have p2013 : (f 3 → f 35 → f 36 → f 39 → False):= fun t3 t35 t36 t39 => upper 35 3 36 39 (by decide) t35 t3 t36 t39
  have p2016 : (f 3 → f 35 → f 36 → f 43 → False):= fun t3 t35 t36 t43 => upper 35 3 36 43 (by decide) t35 t3 t36 t43
  have p2044 : (¬f 3 → ¬f 33 → f 35 → ¬f 36 → ¬f 39 → ¬f 51 → ¬f 99 → ¬f 163 → False):= fun n3 n33 n35 n36 n39 n51 n99 n163 => lowFive 34 2 32 35 38 50 42 (by decide +kernel) n35 n99 n163 n3 n33 n36 n39 n51
  have p2058 : (f 129 → f 163 → False):= exclude 0 34 (by decide +kernel)
  have p2110 : (¬f 4 → ¬f 34 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False):= fun n4 n34 n36 n40 n44 n52 n100 n164 => lowFive 35 3 33 39 43 51 34 (by decide +kernel) n36 n100 n164 n4 n34 n40 n44 n52
  have p2111 : (¬f 4 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False):= fun n4 n35 n36 n40 n44 n52 n100 n164 => lowFive 35 3 34 39 43 51 33 (by decide +kernel) n36 n100 n164 n4 n35 n40 n44 n52
  have p2114 : (¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 100 → ¬f 164 → False):= fun n4 n34 n35 n36 n40 n44 n100 n164 => lowFive 35 3 33 34 39 43 51 (by decide +kernel) n36 n100 n164 n4 n34 n35 n40 n44
  have p2116 : (¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 164 → False):= fun n4 n34 n35 n36 n40 n44 n52 n164 => lowSix 35 3 33 34 39 43 51 (by decide +kernel) n36 n164 n4 n34 n35 n40 n44 n52
  have p2124 : (f 131 → f 164 → False):= exclude 2 35 (by decide +kernel)
  have p2126 : (f 136 → f 164 → False):= exclude 7 35 (by decide +kernel)
  have p2128 : (f 140 → f 164 → False):= exclude 11 35 (by decide +kernel)
  have p2132 : (f 148 → f 164 → False):= exclude 19 35 (by decide +kernel)
  have p2133 : (f 150 → f 164 → False):= exclude 21 35 (by decide +kernel)
  have p2134 : (f 151 → f 164 → False):= exclude 22 35 (by decide +kernel)
  have p2136 : (f 155 → f 164 → False):= exclude 26 35 (by decide +kernel)
  have p2138 : (f 160 → f 164 → False):= exclude 31 35 (by decide +kernel)
  have p2176 : (¬f 5 → ¬f 33 → f 37 → ¬f 38 → ¬f 45 → ¬f 53 → ¬f 101 → ¬f 165 → False):= fun n5 n33 n37 n38 n45 n53 n101 n165 => lowFive 36 4 32 37 44 52 38 (by decide +kernel) n37 n101 n165 n5 n33 n38 n45 n53
  have p2198 : (f 141 → f 165 → False):= exclude 12 36 (by decide +kernel)
  have p2217 : (f 6 → f 34 → f 37 → f 38 → False):= fun t6 t34 t37 t38 => upper 38 6 34 37 (by decide) t38 t6 t34 t37
  have p2219 : (f 37 → f 38 → f 46 → f 54 → False):= fun t37 t38 t46 t54 => upper 38 37 46 54 (by decide) t38 t37 t46 t54
  have p2238 : (f 6 → f 34 → f 38 → f 54 → False):= fun t6 t34 t38 t54 => upper 38 6 34 54 (by decide) t38 t6 t34 t54
  have p2241 : (f 6 → f 38 → f 46 → f 54 → False):= fun t6 t38 t46 t54 => upper 38 6 46 54 (by decide) t38 t6 t46 t54
  have p2245 : (¬f 6 → ¬f 34 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n6 n34 n38 n40 n46 n54 n102 n166 => lowFive 37 5 33 39 45 53 36 (by decide +kernel) n38 n102 n166 n6 n34 n40 n46 n54
  have p2247 : (¬f 6 → ¬f 37 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n6 n37 n38 n40 n46 n54 n102 n166 => lowFive 37 5 36 39 45 53 33 (by decide +kernel) n38 n102 n166 n6 n37 n40 n46 n54
  have p2248 : (¬f 6 → ¬f 34 → ¬f 37 → f 38 → ¬f 40 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n6 n34 n37 n38 n40 n54 n102 n166 => lowFive 37 5 33 36 39 53 45 (by decide +kernel) n38 n102 n166 n6 n34 n37 n40 n54
  have p2250 : (¬f 34 → ¬f 37 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n34 n37 n38 n40 n46 n54 n102 n166 => lowFive 37 33 36 39 45 53 5 (by decide +kernel) n38 n102 n166 n34 n37 n40 n46 n54
  have p2261 : (f 136 → f 166 → False):= exclude 7 37 (by decide +kernel)
  have p2263 : (f 140 → f 166 → False):= exclude 11 37 (by decide +kernel)
  have p2268 : (f 150 → f 166 → False):= exclude 21 37 (by decide +kernel)
  have p2269 : (f 151 → f 166 → False):= exclude 22 37 (by decide +kernel)
  have p2275 : (f 164 → f 166 → False):= exclude 35 37 (by decide +kernel)
  have p2292 : (f 35 → f 37 → f 39 → f 55 → False):= fun t35 t37 t39 t55 => upper 39 35 37 55 (by decide) t39 t35 t37 t55
  have p2295 : (f 37 → f 39 → f 47 → f 55 → False):= fun t37 t39 t47 t55 => upper 39 37 47 55 (by decide) t39 t37 t47 t55
  have p2301 : (f 35 → f 39 → f 47 → f 55 → False):= fun t35 t39 t47 t55 => upper 39 35 47 55 (by decide) t39 t35 t47 t55
  have p2307 : (f 7 → f 39 → f 47 → f 55 → False):= fun t7 t39 t47 t55 => upper 39 7 47 55 (by decide) t39 t7 t47 t55
  have p2312 : (¬f 7 → ¬f 35 → f 39 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 103 → ¬f 167 → False):= fun n7 n35 n39 n40 n47 n55 n103 n167 => lowFive 38 6 34 39 46 54 36 (by decide +kernel) n39 n103 n167 n7 n35 n40 n47 n55
  have p2314 : (¬f 7 → ¬f 35 → ¬f 37 → f 39 → ¬f 40 → ¬f 55 → ¬f 103 → ¬f 167 → False):= fun n7 n35 n37 n39 n40 n55 n103 n167 => lowFive 38 6 34 36 39 54 46 (by decide +kernel) n39 n103 n167 n7 n35 n37 n40 n55
  have p2315 : (¬f 7 → ¬f 35 → ¬f 37 → f 39 → ¬f 40 → ¬f 47 → ¬f 103 → ¬f 167 → False):= fun n7 n35 n37 n39 n40 n47 n103 n167 => lowFive 38 6 34 36 39 46 54 (by decide +kernel) n39 n103 n167 n7 n35 n37 n40 n47
  have p2327 : (f 136 → f 167 → False):= exclude 7 38 (by decide +kernel)
  have p2329 : (f 140 → f 167 → False):= exclude 11 38 (by decide +kernel)
  have p2335 : (f 151 → f 167 → False):= exclude 22 38 (by decide +kernel)
  have p2339 : (f 160 → f 167 → False):= exclude 31 38 (by decide +kernel)
  have p2341 : (f 164 → f 167 → False):= exclude 35 38 (by decide +kernel)
  have p2342 : (f 166 → f 167 → False):= exclude 37 38 (by decide +kernel)
  have p2346 : (f 38 → f 39 → f 40 → False):= fun t38 t39 t40 => upper 40 8 38 39 (by decide) t40 (basePin 7 (by simp) (by decide)) t38 t39
  have p2350 : (f 36 → f 39 → f 40 → False):= fun t36 t39 t40 => upper 40 8 36 39 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t39
  have p2355 : (f 39 → f 40 → f 56 → False):= fun t39 t40 t56 => upper 40 8 39 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t39 t56
  have p2360 : (f 36 → f 38 → f 40 → False):= fun t36 t38 t40 => upper 40 8 36 38 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t38
  have p2363 : (f 38 → f 40 → f 48 → False):= fun t38 t40 t48 => upper 40 8 38 48 (by decide) t40 (basePin 7 (by simp) (by decide)) t38 t48
  have p2365 : (f 38 → f 40 → f 56 → False):= fun t38 t40 t56 => upper 40 8 38 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t38 t56
  have p2369 : (f 36 → f 40 → f 48 → False):= fun t36 t40 t48 => upper 40 8 36 48 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t48
  have p2371 : (f 36 → f 40 → f 56 → False):= fun t36 t40 t56 => upper 40 8 36 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t56
  have p2374 : (f 40 → f 48 → f 56 → False):= fun t40 t48 t56 => upper 40 8 48 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t48 t56
  have p2407 : (f 41 → f 42 → f 43 → f 45 → False):= fun t41 t42 t43 t45 => upper 41 42 43 45 (by decide) t41 t42 t43 t45
  have p2409 : (f 41 → f 42 → f 43 → f 57 → False):= fun t41 t42 t43 t57 => upper 41 42 43 57 (by decide) t41 t42 t43 t57
  have p2514 : (¬f 10 → ¬f 34 → f 42 → ¬f 44 → ¬f 46 → ¬f 58 → ¬f 106 → ¬f 170 → False):= fun n10 n34 n42 n44 n46 n58 n106 n170 => lowFive 41 9 33 43 45 57 40 (by decide +kernel) n42 n106 n170 n10 n34 n44 n46 n58
  have p2518 : (¬f 10 → ¬f 34 → ¬f 41 → f 42 → ¬f 44 → ¬f 46 → ¬f 106 → ¬f 170 → False):= fun n10 n34 n41 n42 n44 n46 n106 n170 => lowFive 41 9 33 40 43 45 57 (by decide +kernel) n42 n106 n170 n10 n34 n41 n44 n46
  have p2519 : (¬f 34 → ¬f 41 → f 42 → ¬f 44 → ¬f 46 → ¬f 58 → ¬f 106 → ¬f 170 → False):= fun n34 n41 n42 n44 n46 n58 n106 n170 => lowFive 41 33 40 43 45 57 9 (by decide +kernel) n42 n106 n170 n34 n41 n44 n46 n58
  have p2532 : (f 140 → f 170 → False):= exclude 11 41 (by decide +kernel)
  have p2544 : (f 164 → f 170 → False):= exclude 35 41 (by decide +kernel)
  have p2562 : (f 35 → f 41 → f 43 → f 47 → False):= fun t35 t41 t43 t47 => upper 43 35 41 47 (by decide) t43 t35 t41 t47
  have p2583 : (¬f 11 → ¬f 35 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False):= fun n11 n35 n43 n44 n47 n59 n107 n171 => lowFive 42 10 34 43 46 58 40 (by decide +kernel) n43 n107 n171 n11 n35 n44 n47 n59
  have p2584 : (¬f 11 → ¬f 35 → ¬f 41 → f 43 → ¬f 44 → ¬f 59 → ¬f 107 → ¬f 171 → False):= fun n11 n35 n41 n43 n44 n59 n107 n171 => lowFive 42 10 34 40 43 58 46 (by decide +kernel) n43 n107 n171 n11 n35 n41 n44 n59
  have p2589 : (f 43 → f 44 → f 47 → f 48 → False):= square 43 44 47 48 (by unfold near; decide)
  have p2600 : (f 140 → f 171 → False):= exclude 11 42 (by decide +kernel)
  have p2612 : (f 164 → f 171 → False):= exclude 35 42 (by decide +kernel)
  have p2617 : (f 36 → f 42 → f 43 → f 44 → False):= fun t36 t42 t43 t44 => upper 44 36 42 43 (by decide) t44 t36 t42 t43
  have p2619 : (f 12 → f 42 → f 43 → f 44 → False):= fun t12 t42 t43 t44 => upper 44 12 42 43 (by decide) t44 t12 t42 t43
  have p2620 : (f 42 → f 43 → f 44 → f 108 → False):= fun t42 t43 t44 t108 => upper 44 42 43 108 (by decide) t44 t42 t43 t108
  have p2621 : (f 36 → f 43 → f 44 → f 48 → False):= fun t36 t43 t44 t48 => upper 44 36 43 48 (by decide) t44 t36 t43 t48
  have p2623 : (f 12 → f 43 → f 44 → f 48 → False):= fun t12 t43 t44 t48 => upper 44 12 43 48 (by decide) t44 t12 t43 t48
  have p2626 : (f 12 → f 36 → f 43 → f 44 → False):= fun t12 t36 t43 t44 => upper 44 12 36 43 (by decide) t44 t12 t36 t43
  have p2631 : (f 36 → f 42 → f 44 → f 48 → False):= fun t36 t42 t44 t48 => upper 44 36 42 48 (by decide) t44 t36 t42 t48
  have p2636 : (f 12 → f 36 → f 42 → f 44 → False):= fun t12 t36 t42 t44 => upper 44 12 36 42 (by decide) t44 t12 t36 t42
  have p2637 : (f 36 → f 42 → f 44 → f 108 → False):= fun t36 t42 t44 t108 => upper 44 36 42 108 (by decide) t44 t36 t42 t108
  have p2642 : (f 12 → f 36 → f 44 → f 48 → False):= fun t12 t36 t44 t48 => upper 44 12 36 48 (by decide) t44 t12 t36 t48
  have p2646 : (f 12 → f 44 → f 48 → f 108 → False):= fun t12 t44 t48 t108 => upper 44 12 48 108 (by decide) t44 t12 t48 t108
  have p2757 : (f 38 → f 42 → f 45 → f 46 → False):= fun t38 t42 t45 t46 => upper 46 38 42 45 (by decide) t46 t38 t42 t45
  have p2767 : (f 38 → f 42 → f 46 → f 48 → False):= fun t38 t42 t46 t48 => upper 46 38 42 48 (by decide) t46 t38 t42 t48
  have p2770 : (f 42 → f 46 → f 48 → f 110 → False):= fun t42 t46 t48 t110 => upper 46 42 48 110 (by decide) t46 t42 t48 t110
  have p2771 : (f 38 → f 46 → f 48 → f 62 → False):= fun t38 t46 t48 t62 => upper 46 38 48 62 (by decide) t46 t38 t48 t62
  have p2773 : (f 38 → f 46 → f 48 → f 110 → False):= fun t38 t46 t48 t110 => upper 46 38 48 110 (by decide) t46 t38 t48 t110
  have p2775 : (f 46 → f 48 → f 62 → f 110 → False):= fun t46 t48 t62 t110 => upper 46 48 62 110 (by decide) t46 t48 t62 t110
  have p2777 : (f 38 → f 42 → f 46 → f 62 → False):= fun t38 t42 t46 t62 => upper 46 38 42 62 (by decide) t46 t38 t42 t62
  have p2778 : (f 14 → f 38 → f 42 → f 46 → False):= fun t14 t38 t42 t46 => upper 46 14 38 42 (by decide) t46 t14 t38 t42
  have p2781 : (f 42 → f 46 → f 62 → f 110 → False):= fun t42 t46 t62 t110 => upper 46 42 62 110 (by decide) t46 t42 t62 t110
  have p2784 : (f 38 → f 46 → f 62 → f 110 → False):= fun t38 t46 t62 t110 => upper 46 38 62 110 (by decide) t46 t38 t62 t110
  have p2819 : (f 43 → f 45 → f 47 → f 48 → False):= fun t43 t45 t47 t48 => upper 47 43 45 48 (by decide) t47 t43 t45 t48
  have p2824 : (f 39 → f 43 → f 47 → f 48 → False):= fun t39 t43 t47 t48 => upper 47 39 43 48 (by decide) t47 t39 t43 t48
  have p2825 : (f 43 → f 47 → f 48 → f 63 → False):= fun t43 t47 t48 t63 => upper 47 43 48 63 (by decide) t47 t43 t48 t63
  have p2826 : (f 15 → f 43 → f 47 → f 48 → False):= fun t15 t43 t47 t48 => upper 47 15 43 48 (by decide) t47 t15 t43 t48
  have p2827 : (f 43 → f 47 → f 48 → f 111 → False):= fun t43 t47 t48 t111 => upper 47 43 48 111 (by decide) t47 t43 t48 t111
  have p2834 : (f 39 → f 43 → f 45 → f 47 → False):= fun t39 t43 t45 t47 => upper 47 39 43 45 (by decide) t47 t39 t43 t45
  have p2844 : (f 39 → f 43 → f 47 → f 63 → False):= fun t39 t43 t47 t63 => upper 47 39 43 63 (by decide) t47 t39 t43 t63
  have p2845 : (f 15 → f 39 → f 43 → f 47 → False):= fun t15 t39 t43 t47 => upper 47 15 39 43 (by decide) t47 t15 t39 t43
  have p2848 : (f 43 → f 47 → f 63 → f 111 → False):= fun t43 t47 t63 t111 => upper 47 43 63 111 (by decide) t47 t43 t63 t111
  have p2922 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False):= fun n16 n40 n44 n46 n48 n64 n112 n176 => lowFive 47 15 39 43 45 63 46 (by decide +kernel) n48 n112 n176 n16 n40 n44 n46 n64
  have p2924 : (¬f 16 → ¬f 40 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False):= fun n16 n40 n46 n47 n48 n64 n112 n176 => lowFive 47 15 39 45 46 63 43 (by decide +kernel) n48 n112 n176 n16 n40 n46 n47 n64
  have p2926 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 112 → ¬f 176 → False):= fun n16 n40 n44 n46 n47 n48 n112 n176 => lowFive 47 15 39 43 45 46 63 (by decide +kernel) n48 n112 n176 n16 n40 n44 n46 n47
  have p2928 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 176 → False):= fun n16 n40 n44 n46 n47 n48 n64 n176 => lowSix 47 15 39 43 45 46 63 (by decide +kernel) n48 n176 n16 n40 n44 n46 n47 n64
  have p2933 : (f 136 → f 176 → False):= exclude 7 47 (by decide +kernel)
  have p2939 : (f 148 → f 176 → False):= exclude 19 47 (by decide +kernel)
  have p2940 : (f 150 → f 176 → False):= exclude 21 47 (by decide +kernel)
  have p2945 : (f 160 → f 176 → False):= exclude 31 47 (by decide +kernel)
  have p2947 : (f 164 → f 176 → False):= exclude 35 47 (by decide +kernel)
  have p2948 : (f 166 → f 176 → False):= exclude 37 47 (by decide +kernel)
  have p2949 : (f 167 → f 176 → False):= exclude 38 47 (by decide +kernel)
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
  have p3032 : (f 18 → f 50 → f 52 → False):= fun t18 t50 t52 => upper 50 18 49 52 (by decide) t50 t18 (basePin 48 (by simp) (by decide)) t52
  have p3104 : (f 19 → f 51 → f 52 → False):= fun t19 t51 t52 => upper 51 19 49 52 (by decide) t51 t19 (basePin 48 (by simp) (by decide)) t52
  have p3180 : (f 36 → f 51 → f 52 → f 56 → False):= fun t36 t51 t52 t56 => upper 52 36 51 56 (by decide) t52 t36 t51 t56
  have p3186 : (f 20 → f 36 → f 51 → f 52 → False):= fun t20 t36 t51 t52 => upper 52 20 36 51 (by decide) t52 t20 t36 t51
  have p3190 : (f 36 → f 50 → f 52 → f 56 → False):= fun t36 t50 t52 t56 => upper 52 36 50 56 (by decide) t52 t36 t50 t56
  have p3199 : (f 36 → f 52 → f 56 → f 60 → False):= fun t36 t52 t56 t60 => upper 52 36 56 60 (by decide) t52 t36 t56 t60
  have p3200 : (f 20 → f 52 → f 56 → f 60 → False):= fun t20 t52 t56 t60 => upper 52 20 56 60 (by decide) t52 t20 t56 t60
  have p3201 : (f 52 → f 56 → f 60 → f 116 → False):= fun t52 t56 t60 t116 => upper 52 56 60 116 (by decide) t52 t56 t60 t116
  have p3202 : (f 20 → f 36 → f 52 → f 56 → False):= fun t20 t36 t52 t56 => upper 52 20 36 56 (by decide) t52 t20 t36 t56
  have p3203 : (f 36 → f 52 → f 56 → f 116 → False):= fun t36 t52 t56 t116 => upper 52 36 56 116 (by decide) t52 t36 t56 t116
  have p3204 : (f 20 → f 52 → f 56 → f 116 → False):= fun t20 t52 t56 t116 => upper 52 20 56 116 (by decide) t52 t20 t56 t116
  have p3205 : (f 20 → f 36 → f 52 → f 60 → False):= fun t20 t36 t52 t60 => upper 52 20 36 60 (by decide) t52 t20 t36 t60
  have p3213 : (¬f 20 → ¬f 50 → ¬f 51 → f 52 → ¬f 56 → ¬f 60 → ¬f 116 → ¬f 180 → False):= fun n20 n50 n51 n52 n56 n60 n116 n180 => lowFive 51 19 49 50 55 59 35 (by decide +kernel) n52 n116 n180 n20 n50 n51 n56 n60
  have p3217 : (f 52 → f 56 → f 116 → f 120 → False):= square 52 56 116 120 (by unfold near; decide)
  have p3243 : (f 177 → f 180 → False):= exclude 48 51 (by decide +kernel)
  have p3261 : (f 21 → f 53 → f 55 → False):= fun t21 t53 t55 => upper 53 21 49 55 (by decide) t53 t21 (basePin 48 (by simp) (by decide)) t55
  have p3269 : (f 37 → f 53 → f 61 → False):= fun t37 t53 t61 => upper 53 37 49 61 (by decide) t53 t37 (basePin 48 (by simp) (by decide)) t61
  have p3270 : (f 21 → f 53 → f 61 → False):= fun t21 t53 t61 => upper 53 21 49 61 (by decide) t53 t21 (basePin 48 (by simp) (by decide)) t61
  have p3272 : (f 21 → f 37 → f 53 → False):= fun t21 t37 t53 => upper 53 21 37 49 (by decide) t53 t21 t37 (basePin 48 (by simp) (by decide))
  have p3320 : (f 38 → f 53 → f 54 → f 56 → False):= fun t38 t53 t54 t56 => upper 54 38 53 56 (by decide) t54 t38 t53 t56
  have p3337 : (f 38 → f 54 → f 56 → f 62 → False):= fun t38 t54 t56 t62 => upper 54 38 56 62 (by decide) t54 t38 t56 t62
  have p3338 : (f 22 → f 54 → f 56 → f 62 → False):= fun t22 t54 t56 t62 => upper 54 22 56 62 (by decide) t54 t22 t56 t62
  have p3339 : (f 54 → f 56 → f 62 → f 118 → False):= fun t54 t56 t62 t118 => upper 54 56 62 118 (by decide) t54 t56 t62 t118
  have p3340 : (f 22 → f 38 → f 54 → f 56 → False):= fun t22 t38 t54 t56 => upper 54 22 38 56 (by decide) t54 t22 t38 t56
  have p3341 : (f 38 → f 54 → f 56 → f 118 → False):= fun t38 t54 t56 t118 => upper 54 38 56 118 (by decide) t54 t38 t56 t118
  have p3342 : (f 22 → f 54 → f 56 → f 118 → False):= fun t22 t54 t56 t118 => upper 54 22 56 118 (by decide) t54 t22 t56 t118
  have p3349 : (f 22 → f 38 → f 54 → f 62 → False):= fun t22 t38 t54 t62 => upper 54 22 38 62 (by decide) t54 t22 t38 t62
  have p3350 : (f 38 → f 54 → f 62 → f 118 → False):= fun t38 t54 t62 t118 => upper 54 38 62 118 (by decide) t54 t38 t62 t118
  have p3352 : (f 22 → f 38 → f 54 → f 118 → False):= fun t22 t38 t54 t118 => upper 54 22 38 118 (by decide) t54 t22 t38 t118
  have p3360 : (f 54 → f 56 → f 62 → f 64 → False):= square 54 56 62 64 (by unfold near; decide)
  have p3391 : (f 39 → f 53 → f 55 → f 56 → False):= fun t39 t53 t55 t56 => upper 55 39 53 56 (by decide) t55 t39 t53 t56
  have p3398 : (f 39 → f 55 → f 56 → f 63 → False):= fun t39 t55 t56 t63 => upper 55 39 56 63 (by decide) t55 t39 t56 t63
  have p3401 : (f 23 → f 39 → f 55 → f 56 → False):= fun t23 t39 t55 t56 => upper 55 23 39 56 (by decide) t55 t23 t39 t56
  have p3402 : (f 39 → f 55 → f 56 → f 119 → False):= fun t39 t55 t56 t119 => upper 55 39 56 119 (by decide) t55 t39 t56 t119
  have p3403 : (f 23 → f 55 → f 56 → f 119 → False):= fun t23 t55 t56 t119 => upper 55 23 56 119 (by decide) t55 t23 t56 t119
  have p3417 : (f 23 → f 39 → f 51 → f 55 → False):= fun t23 t39 t51 t55 => upper 55 23 39 51 (by decide) t55 t23 t39 t51
  have p3431 : (f 55 → f 56 → f 63 → f 64 → False):= square 55 56 63 64 (by unfold near; decide)
  have p3461 : (f 52 → f 54 → f 55 → f 56 → False):= fun t52 t54 t55 t56 => upper 56 52 54 55 (by decide) t56 t52 t54 t55
  have p3466 : (f 52 → f 55 → f 56 → f 64 → False):= fun t52 t55 t56 t64 => upper 56 52 55 64 (by decide) t56 t52 t55 t64
  have p3476 : (f 52 → f 54 → f 56 → f 64 → False):= fun t52 t54 t56 t64 => upper 56 52 54 64 (by decide) t56 t52 t54 t64
  have p3488 : (f 52 → f 56 → f 64 → f 120 → False):= fun t52 t56 t64 t120 => upper 56 52 64 120 (by decide) t56 t52 t64 t120
  have p3496 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n24 n40 n52 n54 n56 n64 n120 n184 => lowFive 55 23 39 51 53 63 54 (by decide +kernel) n56 n120 n184 n24 n40 n52 n54 n64
  have p3497 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 55 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n24 n40 n52 n55 n56 n64 n120 n184 => lowFive 55 23 39 51 54 63 53 (by decide +kernel) n56 n120 n184 n24 n40 n52 n55 n64
  have p3498 : (¬f 24 → ¬f 40 → ¬f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n24 n40 n54 n55 n56 n64 n120 n184 => lowFive 55 23 39 53 54 63 51 (by decide +kernel) n56 n120 n184 n24 n40 n54 n55 n64
  have p3499 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 120 → ¬f 184 → False):= fun n24 n40 n52 n54 n55 n56 n120 n184 => lowFive 55 23 39 51 53 54 63 (by decide +kernel) n56 n120 n184 n24 n40 n52 n54 n55
  have p3507 : (f 136 → f 184 → False):= exclude 7 55 (by decide +kernel)
  have p3509 : (f 140 → f 184 → False):= exclude 11 55 (by decide +kernel)
  have p3515 : (f 151 → f 184 → False):= exclude 22 55 (by decide +kernel)
  have p3519 : (f 160 → f 184 → False):= exclude 31 55 (by decide +kernel)
  have p3521 : (f 164 → f 184 → False):= exclude 35 55 (by decide +kernel)
  have p3522 : (f 166 → f 184 → False):= exclude 37 55 (by decide +kernel)
  have p3524 : (f 170 → f 184 → False):= exclude 41 55 (by decide +kernel)
  have p3525 : (f 171 → f 184 → False):= exclude 42 55 (by decide +kernel)
  have p3527 : (f 176 → f 184 → False):= exclude 47 55 (by decide +kernel)
  have p3557 : (f 25 → f 57 → f 61 → False):= fun t25 t57 t61 => upper 57 25 49 61 (by decide) t57 t25 (basePin 48 (by simp) (by decide)) t61
  have p3635 : (f 26 → f 42 → f 58 → f 62 → False):= fun t26 t42 t58 t62 => upper 58 26 42 62 (by decide) t58 t26 t42 t62
  have p3636 : (f 42 → f 58 → f 62 → f 122 → False):= fun t42 t58 t62 t122 => upper 58 42 62 122 (by decide) t58 t42 t62 t122
  have p3637 : (f 26 → f 58 → f 62 → f 122 → False):= fun t26 t58 t62 t122 => upper 58 26 62 122 (by decide) t58 t26 t62 t122
  have p3692 : (f 27 → f 43 → f 59 → f 60 → False):= fun t27 t43 t59 t60 => upper 59 27 43 60 (by decide) t59 t27 t43 t60
  have p3702 : (f 27 → f 43 → f 57 → f 59 → False):= fun t27 t43 t57 t59 => upper 59 27 43 57 (by decide) t59 t27 t43 t57
  have p3714 : (f 27 → f 43 → f 59 → f 123 → False):= fun t27 t43 t59 t123 => upper 59 27 43 123 (by decide) t59 t27 t43 t123
  have p3837 : (f 53 → f 61 → f 62 → f 125 → False):= fun t53 t61 t62 t125 => upper 61 53 62 125 (by decide) t61 t53 t62 t125
  have p3839 : (f 45 → f 61 → f 62 → f 125 → False):= fun t45 t61 t62 t125 => upper 61 45 62 125 (by decide) t61 t45 t62 t125
  have p3840 : (f 29 → f 61 → f 62 → f 125 → False):= fun t29 t61 t62 t125 => upper 61 29 62 125 (by decide) t61 t29 t62 t125
  have p3936 : (¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n46 n54 n58 n62 n64 n126 n190 => lowFive 61 29 45 53 57 63 60 (by decide +kernel) n62 n126 n190 n30 n46 n54 n58 n64
  have p3937 : (¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → ¬f 61 → f 62 → ¬f 126 → ¬f 190 → False):= fun n30 n46 n54 n58 n61 n62 n126 n190 => lowFive 61 29 45 53 57 60 63 (by decide +kernel) n62 n126 n190 n30 n46 n54 n58 n61
  have p3947 : (f 136 → f 190 → False):= exclude 7 61 (by decide +kernel)
  have p3949 : (f 140 → f 190 → False):= exclude 11 61 (by decide +kernel)
  have p3959 : (f 160 → f 190 → False):= exclude 31 61 (by decide +kernel)
  have p3961 : (f 164 → f 190 → False):= exclude 35 61 (by decide +kernel)
  have p3971 : (f 184 → f 190 → False):= exclude 55 61 (by decide +kernel)
  have p4051 : (f 32 → f 62 → f 63 → f 64 → False):= fun t32 t62 t63 t64 => upper 64 32 62 63 (by decide) t64 t32 t62 t63
  have p4058 : (f 32 → f 56 → f 63 → f 64 → False):= fun t32 t56 t63 t64 => upper 64 32 56 63 (by decide) t64 t32 t56 t63
  have p4060 : (f 32 → f 48 → f 63 → f 64 → False):= fun t32 t48 t63 t64 => upper 64 32 48 63 (by decide) t64 t32 t48 t63
  have p4063 : (f 56 → f 60 → f 62 → f 64 → False):= fun t56 t60 t62 t64 => upper 64 56 60 62 (by decide) t64 t56 t60 t62
  have p4065 : (f 32 → f 60 → f 62 → f 64 → False):= fun t32 t60 t62 t64 => upper 64 32 60 62 (by decide) t64 t32 t60 t62
  have p4067 : (f 48 → f 56 → f 62 → f 64 → False):= fun t48 t56 t62 t64 => upper 64 48 56 62 (by decide) t64 t48 t56 t62
  have p4068 : (f 32 → f 56 → f 62 → f 64 → False):= fun t32 t56 t62 t64 => upper 64 32 56 62 (by decide) t64 t32 t56 t62
  have p4070 : (f 32 → f 48 → f 62 → f 64 → False):= fun t32 t48 t62 t64 => upper 64 32 48 62 (by decide) t64 t32 t48 t62
  have p4072 : (f 32 → f 62 → f 64 → f 128 → False):= fun t32 t62 t64 t128 => upper 64 32 62 128 (by decide) t64 t32 t62 t128
  have p4076 : (f 32 → f 48 → f 60 → f 64 → False):= fun t32 t48 t60 t64 => upper 64 32 48 60 (by decide) t64 t32 t48 t60
  have p4079 : (f 32 → f 48 → f 56 → f 64 → False):= fun t32 t48 t56 t64 => upper 64 32 48 56 (by decide) t64 t32 t48 t56
  have p4135 : (f 66 → f 97 → False):= fun t66 t97 => upper 65 1 66 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t66 t97
  have p4145 : (f 67 → f 97 → False):= fun t67 t97 => upper 65 1 67 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t97
  have p4307 : (f 68 → f 76 → f 84 → False):= fun t68 t76 t84 => upper 68 72 76 84 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t84
  have p4308 : (f 68 → f 76 → f 100 → False):= fun t68 t76 t100 => upper 68 72 76 100 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t100
  have p4310 : (f 68 → f 84 → f 100 → False):= fun t68 t84 t100 => upper 68 72 84 100 (by decide) t68 (alt 7 (by simp) (by decide)) t84 t100
  have p4401 : (f 70 → f 78 → f 86 → False):= fun t70 t78 t86 => upper 70 72 78 86 (by decide) t70 (alt 7 (by simp) (by decide)) t78 t86
  have p4402 : (f 70 → f 78 → f 102 → False):= fun t70 t78 t102 => upper 70 72 78 102 (by decide) t70 (alt 7 (by simp) (by decide)) t78 t102
  have p4404 : (f 70 → f 86 → f 102 → False):= fun t70 t86 t102 => upper 70 72 86 102 (by decide) t70 (alt 7 (by simp) (by decide)) t86 t102
  have p4440 : (f 71 → f 79 → f 103 → False):= fun t71 t79 t103 => upper 71 72 79 103 (by decide) t71 (alt 7 (by simp) (by decide)) t79 t103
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
  have p4598 : (f 10 → f 74 → f 76 → f 90 → False):= fun t10 t74 t76 t90 => upper 74 10 76 90 (by decide) t74 t10 t76 t90
  have p4609 : (f 10 → f 74 → f 90 → f 106 → False):= fun t10 t74 t90 t106 => upper 74 10 90 106 (by decide) t74 t10 t90 t106
  have p4611 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 78 → ¬f 90 → ¬f 106 → False):= fun n10 n66 n73 n74 n78 n90 n106 => sideFive 9 1 8 13 25 41 11 (by decide +kernel) n74 n10 n66 n73 n78 n90 n106
  have p4612 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 76 → ¬f 90 → ¬f 106 → False):= fun n10 n66 n73 n74 n76 n90 n106 => sideFive 9 1 8 11 25 41 13 (by decide +kernel) n74 n10 n66 n73 n76 n90 n106
  have p4615 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 76 → ¬f 78 → ¬f 90 → False):= fun n10 n66 n73 n74 n76 n78 n90 => sideFive 9 1 8 11 13 25 41 (by decide +kernel) n74 n10 n66 n73 n76 n78 n90
  have p4622 : (f 74 → f 90 → f 106 → f 122 → False):= square 74 90 106 122 (by unfold near; decide)
  have p4635 : (f 75 → f 76 → f 91 → f 107 → False):= fun t75 t76 t91 t107 => upper 75 76 91 107 (by decide) t75 t76 t91 t107
  have p4636 : (f 11 → f 75 → f 76 → f 91 → False):= fun t11 t75 t76 t91 => upper 75 11 76 91 (by decide) t75 t11 t76 t91
  have p4637 : (f 11 → f 75 → f 76 → f 107 → False):= fun t11 t75 t76 t107 => upper 75 11 76 107 (by decide) t75 t11 t76 t107
  have p4658 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 79 → ¬f 91 → ¬f 107 → False):= fun n11 n67 n73 n75 n79 n91 n107 => sideFive 10 2 8 14 26 42 11 (by decide +kernel) n75 n11 n67 n73 n79 n91 n107
  have p4662 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 76 → ¬f 79 → ¬f 107 → False):= fun n11 n67 n73 n75 n76 n79 n107 => sideFive 10 2 8 11 14 42 26 (by decide +kernel) n75 n11 n67 n73 n76 n79 n107
  have p4706 : (¬f 12 → ¬f 68 → ¬f 74 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n12 n68 n74 n76 n80 n92 n108 => sideFive 11 3 9 15 27 43 10 (by decide +kernel) n76 n12 n68 n74 n80 n92 n108
  have p4707 : (¬f 12 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n12 n68 n75 n76 n80 n92 n108 => sideFive 11 3 10 15 27 43 9 (by decide +kernel) n76 n12 n68 n75 n80 n92 n108
  have p4709 : (¬f 12 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n12 n74 n75 n76 n80 n92 n108 => sideFive 11 9 10 15 27 43 3 (by decide +kernel) n76 n12 n74 n75 n80 n92 n108
  have p4712 : (¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n68 n74 n75 n76 n80 n92 n108 => sideSix 11 3 9 10 15 27 43 (by decide +kernel) n76 n68 n74 n75 n80 n92 n108
  have p4720 : (f 78 → f 79 → False):= fun t78 t79 => upper 77 13 78 79 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t79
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
  have p4769 : (f 70 → f 74 → f 78 → False):= fun t70 t74 t78 => upper 78 70 74 77 (by decide) t78 t70 t74 (alt 12 (by simp) (by decide))
  have p4770 : (f 74 → f 78 → f 94 → False):= fun t74 t78 t94 => upper 78 74 77 94 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t94
  have p4771 : (f 74 → f 78 → f 110 → False):= fun t74 t78 t110 => upper 78 74 77 110 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t110
  have p4773 : (f 70 → f 78 → f 94 → False):= fun t70 t78 t94 => upper 78 70 77 94 (by decide) t78 t70 (alt 12 (by simp) (by decide)) t94
  have p4776 : (f 78 → f 94 → f 110 → False):= fun t78 t94 t110 => upper 78 77 94 110 (by decide) t78 (alt 12 (by simp) (by decide)) t94 t110
  have p4799 : (¬f 14 → ¬f 70 → ¬f 74 → f 78 → ¬f 80 → ¬f 94 → ¬f 110 → False):= fun n14 n70 n74 n78 n80 n94 n110 => sideFive 13 5 9 15 29 45 12 (by decide +kernel) n78 n14 n70 n74 n80 n94 n110
  have p4825 : (f 75 → f 79 → f 95 → False):= fun t75 t79 t95 => upper 79 75 77 95 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t95
  have p4826 : (f 75 → f 79 → f 111 → False):= fun t75 t79 t111 => upper 79 75 77 111 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t111
  have p4831 : (f 79 → f 95 → f 111 → False):= fun t79 t95 t111 => upper 79 77 95 111 (by decide) t79 (alt 12 (by simp) (by decide)) t95 t111
  have p4864 : (f 79 → f 80 → f 112 → False):= fun t79 t80 t112 => upper 80 72 79 112 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t112
  have p4874 : (f 78 → f 80 → f 112 → False):= fun t78 t80 t112 => upper 80 72 78 112 (by decide) t80 (alt 7 (by simp) (by decide)) t78 t112
  have p4880 : (f 76 → f 80 → f 112 → False):= fun t76 t80 t112 => upper 80 72 76 112 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t112
  have p4885 : (f 80 → f 96 → f 112 → False):= fun t80 t96 t112 => upper 80 72 96 112 (by decide) t80 (alt 7 (by simp) (by decide)) t96 t112
  have p4964 : (f 82 → f 84 → f 86 → f 90 → False):= fun t82 t84 t86 t90 => upper 82 84 86 90 (by decide) t82 t84 t86 t90
  have p4970 : (f 18 → f 82 → f 84 → f 90 → False):= fun t18 t82 t84 t90 => upper 82 18 84 90 (by decide) t82 t18 t84 t90
  have p4985 : (¬f 18 → ¬f 66 → ¬f 81 → f 82 → ¬f 86 → ¬f 90 → ¬f 114 → False):= fun n18 n66 n81 n82 n86 n90 n114 => sideFive 17 1 16 21 25 49 19 (by decide +kernel) n82 n18 n66 n81 n86 n90 n114
  have p4986 : (¬f 18 → ¬f 66 → ¬f 81 → f 82 → ¬f 84 → ¬f 90 → ¬f 114 → False):= fun n18 n66 n81 n82 n84 n90 n114 => sideFive 17 1 16 19 25 49 21 (by decide +kernel) n82 n18 n66 n81 n84 n90 n114
  have p5002 : (f 83 → f 84 → f 87 → f 91 → False):= fun t83 t84 t87 t91 => upper 83 84 87 91 (by decide) t83 t84 t87 t91
  have p5005 : (f 19 → f 83 → f 84 → f 87 → False):= fun t19 t83 t84 t87 => upper 83 19 84 87 (by decide) t83 t19 t84 t87
  have p5008 : (f 19 → f 83 → f 84 → f 91 → False):= fun t19 t83 t84 t91 => upper 83 19 84 91 (by decide) t83 t19 t84 t91
  have p5024 : (f 19 → f 83 → f 87 → f 91 → False):= fun t19 t83 t87 t91 => upper 83 19 87 91 (by decide) t83 t19 t87 t91
  have p5032 : (¬f 19 → ¬f 67 → ¬f 81 → f 83 → ¬f 87 → ¬f 91 → ¬f 115 → False):= fun n19 n67 n81 n83 n87 n91 n115 => sideFive 18 2 16 22 26 50 19 (by decide +kernel) n83 n19 n67 n81 n87 n91 n115
  have p5035 : (¬f 19 → ¬f 67 → ¬f 81 → f 83 → ¬f 84 → ¬f 87 → ¬f 115 → False):= fun n19 n67 n81 n83 n84 n87 n115 => sideFive 18 2 16 19 22 50 26 (by decide +kernel) n83 n19 n67 n81 n84 n87 n115
  have p5047 : (f 68 → f 82 → f 83 → f 84 → False):= fun t68 t82 t83 t84 => upper 84 68 82 83 (by decide) t84 t68 t82 t83
  have p5048 : (f 82 → f 83 → f 84 → f 116 → False):= fun t82 t83 t84 t116 => upper 84 82 83 116 (by decide) t84 t82 t83 t116
  have p5080 : (¬f 20 → ¬f 68 → ¬f 82 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False):= fun n20 n68 n82 n84 n88 n92 n116 => sideFive 19 3 17 23 27 51 18 (by decide +kernel) n84 n20 n68 n82 n88 n92 n116
  have p5081 : (¬f 20 → ¬f 68 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False):= fun n20 n68 n83 n84 n88 n92 n116 => sideFive 19 3 18 23 27 51 17 (by decide +kernel) n84 n20 n68 n83 n88 n92 n116
  have p5082 : (¬f 20 → ¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 92 → ¬f 116 → False):= fun n20 n68 n82 n83 n84 n92 n116 => sideFive 19 3 17 18 27 51 23 (by decide +kernel) n84 n20 n68 n82 n83 n92 n116
  have p5084 : (¬f 20 → ¬f 82 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False):= fun n20 n82 n83 n84 n88 n92 n116 => sideFive 19 17 18 23 27 51 3 (by decide +kernel) n84 n20 n82 n83 n88 n92 n116
  have p5085 : (¬f 20 → ¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → False):= fun n20 n68 n82 n83 n84 n88 n92 => sideFive 19 3 17 18 23 27 51 (by decide +kernel) n84 n20 n68 n82 n83 n88 n92
  have p5164 : (f 82 → f 86 → f 94 → f 118 → False):= fun t82 t86 t94 t118 => upper 86 82 94 118 (by decide) t86 t82 t94 t118
  have p5173 : (¬f 22 → ¬f 70 → ¬f 82 → f 86 → ¬f 88 → ¬f 94 → ¬f 118 → False):= fun n22 n70 n82 n86 n88 n94 n118 => sideFive 21 5 17 23 29 53 20 (by decide +kernel) n86 n22 n70 n82 n88 n94 n118
  have p5175 : (¬f 22 → ¬f 70 → ¬f 85 → f 86 → ¬f 88 → ¬f 94 → ¬f 118 → False):= fun n22 n70 n85 n86 n88 n94 n118 => sideFive 21 5 20 23 29 53 17 (by decide +kernel) n86 n22 n70 n85 n88 n94 n118
  have p5178 : (¬f 22 → ¬f 70 → ¬f 82 → ¬f 85 → f 86 → ¬f 88 → ¬f 94 → False):= fun n22 n70 n82 n85 n86 n88 n94 => sideFive 21 5 17 20 23 29 53 (by decide +kernel) n86 n22 n70 n82 n85 n88 n94
  have p5200 : (f 83 → f 85 → f 87 → f 119 → False):= fun t83 t85 t87 t119 => upper 87 83 85 119 (by decide) t87 t83 t85 t119
  have p5209 : (f 83 → f 87 → f 95 → f 119 → False):= fun t83 t87 t95 t119 => upper 87 83 95 119 (by decide) t87 t83 t95 t119
  have p5219 : (¬f 23 → ¬f 71 → ¬f 83 → f 87 → ¬f 88 → ¬f 95 → ¬f 119 → False):= fun n23 n71 n83 n87 n88 n95 n119 => sideFive 22 6 18 23 30 54 20 (by decide +kernel) n87 n23 n71 n83 n88 n95 n119
  have p5234 : (f 84 → f 87 → f 88 → False):= fun t84 t87 t88 => upper 88 72 84 87 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t87
  have p5240 : (f 87 → f 88 → f 120 → False):= fun t87 t88 t120 => upper 88 72 87 120 (by decide) t88 (alt 7 (by simp) (by decide)) t87 t120
  have p5244 : (f 84 → f 86 → f 88 → False):= fun t84 t86 t88 => upper 88 72 84 86 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t86
  have p5247 : (f 86 → f 88 → f 96 → False):= fun t86 t88 t96 => upper 88 72 86 96 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t96
  have p5250 : (f 86 → f 88 → f 120 → False):= fun t86 t88 t120 => upper 88 72 86 120 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t120
  have p5253 : (f 84 → f 88 → f 96 → False):= fun t84 t88 t96 => upper 88 72 84 96 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t96
  have p5256 : (f 84 → f 88 → f 120 → False):= fun t84 t88 t120 => upper 88 72 84 120 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t120
  have p5259 : (f 88 → f 96 → f 120 → False):= fun t88 t96 t120 => upper 88 72 96 120 (by decide) t88 (alt 7 (by simp) (by decide)) t96 t120
  have p5271 : (f 89 → f 90 → f 91 → f 93 → False):= fun t89 t90 t91 t93 => upper 89 90 91 93 (by decide) t89 t90 t91 t93
  have p5329 : (f 82 → f 89 → f 90 → f 122 → False):= fun t82 t89 t90 t122 => upper 90 82 89 122 (by decide) t90 t82 t89 t122
  have p5344 : (f 74 → f 82 → f 90 → f 94 → False):= fun t74 t82 t90 t94 => upper 90 74 82 94 (by decide) t90 t74 t82 t94
  have p5345 : (f 82 → f 90 → f 94 → f 122 → False):= fun t82 t90 t94 t122 => upper 90 82 94 122 (by decide) t90 t82 t94 t122
  have p5347 : (f 74 → f 90 → f 94 → f 122 → False):= fun t74 t90 t94 t122 => upper 90 74 94 122 (by decide) t90 t74 t94 t122
  have p5350 : (f 74 → f 82 → f 90 → f 122 → False):= fun t74 t82 t90 t122 => upper 90 74 82 122 (by decide) t90 t74 t82 t122
  have p5369 : (f 83 → f 91 → f 92 → f 95 → False):= fun t83 t91 t92 t95 => upper 91 83 92 95 (by decide) t91 t83 t92 t95
  have p5389 : (f 75 → f 83 → f 91 → f 95 → False):= fun t75 t83 t91 t95 => upper 91 75 83 95 (by decide) t91 t75 t83 t95
  have p5393 : (f 27 → f 75 → f 91 → f 95 → False):= fun t27 t75 t91 t95 => upper 91 27 75 95 (by decide) t91 t27 t75 t95
  have p5395 : (f 75 → f 83 → f 91 → f 123 → False):= fun t75 t83 t91 t123 => upper 91 75 83 123 (by decide) t91 t75 t83 t123
  have p5396 : (f 27 → f 75 → f 83 → f 91 → False):= fun t27 t75 t83 t91 => upper 91 27 75 83 (by decide) t91 t27 t75 t83
  have p5399 : (¬f 27 → ¬f 75 → ¬f 83 → ¬f 89 → f 91 → ¬f 95 → ¬f 123 → False):= fun n27 n75 n83 n89 n91 n95 n123 => sideFive 26 10 18 24 30 58 27 (by decide +kernel) n91 n27 n75 n83 n89 n95 n123
  have p5400 : (¬f 27 → ¬f 75 → ¬f 83 → f 91 → ¬f 92 → ¬f 95 → ¬f 123 → False):= fun n27 n75 n83 n91 n92 n95 n123 => sideFive 26 10 18 27 30 58 24 (by decide +kernel) n91 n27 n75 n83 n92 n95 n123
  have p5402 : (¬f 27 → ¬f 75 → ¬f 89 → f 91 → ¬f 92 → ¬f 95 → ¬f 123 → False):= fun n27 n75 n89 n91 n92 n95 n123 => sideFive 26 10 24 27 30 58 18 (by decide +kernel) n91 n27 n75 n89 n92 n95 n123
  have p5409 : (f 90 → f 91 → f 92 → f 96 → False):= fun t90 t91 t92 t96 => upper 92 90 91 96 (by decide) t92 t90 t91 t96
  have p5410 : (f 84 → f 90 → f 91 → f 92 → False):= fun t84 t90 t91 t92 => upper 92 84 90 91 (by decide) t92 t84 t90 t91
  have p5412 : (f 90 → f 91 → f 92 → f 124 → False):= fun t90 t91 t92 t124 => upper 92 90 91 124 (by decide) t92 t90 t91 t124
  have p5414 : (f 84 → f 91 → f 92 → f 96 → False):= fun t84 t91 t92 t96 => upper 92 84 91 96 (by decide) t92 t84 t91 t96
  have p5416 : (f 91 → f 92 → f 96 → f 124 → False):= fun t91 t92 t96 t124 => upper 92 91 96 124 (by decide) t92 t91 t96 t124
  have p5419 : (f 84 → f 91 → f 92 → f 124 → False):= fun t84 t91 t92 t124 => upper 92 84 91 124 (by decide) t92 t84 t91 t124
  have p5425 : (f 76 → f 90 → f 92 → f 96 → False):= fun t76 t90 t92 t96 => upper 92 76 90 96 (by decide) t92 t76 t90 t96
  have p5426 : (f 90 → f 92 → f 96 → f 124 → False):= fun t90 t92 t96 t124 => upper 92 90 96 124 (by decide) t92 t90 t96 t124
  have p5434 : (f 76 → f 84 → f 92 → f 96 → False):= fun t76 t84 t92 t96 => upper 92 76 84 96 (by decide) t92 t76 t84 t96
  have p5435 : (f 84 → f 92 → f 96 → f 124 → False):= fun t84 t92 t96 t124 => upper 92 84 96 124 (by decide) t92 t84 t96 t124
  have p5437 : (f 76 → f 92 → f 96 → f 124 → False):= fun t76 t92 t96 t124 => upper 92 76 96 124 (by decide) t92 t76 t96 t124
  have p5439 : (f 28 → f 92 → f 96 → f 124 → False):= fun t28 t92 t96 t124 => upper 92 28 96 124 (by decide) t92 t28 t96 t124
  have p5454 : (f 93 → f 94 → f 95 → False):= fun t93 t94 t95 => upper 93 77 94 95 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t95
  have p5458 : (f 89 → f 93 → f 94 → False):= fun t89 t93 t94 => upper 93 77 89 94 (by decide) t93 (alt 12 (by simp) (by decide)) t89 t94
  have p5464 : (f 93 → f 94 → f 125 → False):= fun t93 t94 t125 => upper 93 77 94 125 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t125
  have p5477 : (f 85 → f 89 → f 93 → False):= fun t85 t89 t93 => upper 93 77 85 89 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t89
  have p5483 : (f 85 → f 93 → f 125 → False):= fun t85 t93 t125 => upper 93 77 85 125 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t125
  have p5497 : (f 90 → f 93 → f 94 → f 96 → False):= fun t90 t93 t94 t96 => upper 94 90 93 96 (by decide) t94 t90 t93 t96
  have p5500 : (f 93 → f 94 → f 96 → f 126 → False):= fun t93 t94 t96 t126 => upper 94 93 96 126 (by decide) t94 t93 t96 t126
  have p5504 : (f 90 → f 93 → f 94 → f 126 → False):= fun t90 t93 t94 t126 => upper 94 90 93 126 (by decide) t94 t90 t93 t126
  have p5512 : (f 86 → f 90 → f 94 → f 96 → False):= fun t86 t90 t94 t96 => upper 94 86 90 96 (by decide) t94 t86 t90 t96
  have p5513 : (f 78 → f 90 → f 94 → f 96 → False):= fun t78 t90 t94 t96 => upper 94 78 90 96 (by decide) t94 t78 t90 t96
  have p5514 : (f 90 → f 94 → f 96 → f 126 → False):= fun t90 t94 t96 t126 => upper 94 90 96 126 (by decide) t94 t90 t96 t126
  have p5515 : (f 30 → f 90 → f 94 → f 96 → False):= fun t30 t90 t94 t96 => upper 94 30 90 96 (by decide) t94 t30 t90 t96
  have p5516 : (f 78 → f 86 → f 94 → f 96 → False):= fun t78 t86 t94 t96 => upper 94 78 86 96 (by decide) t94 t78 t86 t96
  have p5517 : (f 86 → f 94 → f 96 → f 126 → False):= fun t86 t94 t96 t126 => upper 94 86 96 126 (by decide) t94 t86 t96 t126
  have p5519 : (f 78 → f 94 → f 96 → f 126 → False):= fun t78 t94 t96 t126 => upper 94 78 96 126 (by decide) t94 t78 t96 t126
  have p5523 : (f 86 → f 90 → f 94 → f 126 → False):= fun t86 t90 t94 t126 => upper 94 86 90 126 (by decide) t94 t86 t90 t126
  have p5530 : (f 30 → f 86 → f 94 → f 126 → False):= fun t30 t86 t94 t126 => upper 94 30 86 126 (by decide) t94 t30 t86 t126
  have p5533 : (¬f 30 → ¬f 78 → ¬f 86 → ¬f 90 → ¬f 93 → f 94 → ¬f 126 → False):= fun n30 n78 n86 n90 n93 n94 n126 => sideFive 29 13 21 25 28 61 31 (by decide +kernel) n94 n30 n78 n86 n90 n93 n126
  have p5543 : (f 93 → f 95 → f 96 → f 127 → False):= fun t93 t95 t96 t127 => upper 95 93 96 127 (by decide) t95 t93 t96 t127
  have p5547 : (f 91 → f 95 → f 96 → f 127 → False):= fun t91 t95 t96 t127 => upper 95 91 96 127 (by decide) t95 t91 t96 t127
  have p5550 : (f 87 → f 95 → f 96 → f 127 → False):= fun t87 t95 t96 t127 => upper 95 87 96 127 (by decide) t95 t87 t96 t127
  have p5552 : (f 79 → f 95 → f 96 → f 127 → False):= fun t79 t95 t96 t127 => upper 95 79 96 127 (by decide) t95 t79 t96 t127
  have p5554 : (f 31 → f 95 → f 96 → f 127 → False):= fun t31 t95 t96 t127 => upper 95 31 96 127 (by decide) t95 t31 t96 t127
  have p5557 : (f 91 → f 93 → f 95 → f 127 → False):= fun t91 t93 t95 t127 => upper 95 91 93 127 (by decide) t95 t91 t93 t127
  have p5560 : (f 87 → f 93 → f 95 → f 127 → False):= fun t87 t93 t95 t127 => upper 95 87 93 127 (by decide) t95 t87 t93 t127
  have p5566 : (f 87 → f 91 → f 95 → f 127 → False):= fun t87 t91 t95 t127 => upper 95 87 91 127 (by decide) t95 t87 t91 t127
  have p5568 : (f 79 → f 91 → f 95 → f 127 → False):= fun t79 t91 t95 t127 => upper 95 79 91 127 (by decide) t95 t79 t91 t127
  have p5570 : (f 31 → f 91 → f 95 → f 127 → False):= fun t31 t91 t95 t127 => upper 95 31 91 127 (by decide) t95 t31 t91 t127
  have p5571 : (f 79 → f 87 → f 95 → f 127 → False):= fun t79 t87 t95 t127 => upper 95 79 87 127 (by decide) t95 t79 t87 t127
  have p5573 : (f 31 → f 87 → f 95 → f 127 → False):= fun t31 t87 t95 t127 => upper 95 31 87 127 (by decide) t95 t31 t87 t127
  have p5587 : (f 32 → f 94 → f 95 → f 96 → False):= fun t32 t94 t95 t96 => upper 96 32 94 95 (by decide) t96 t32 t94 t95
  have p5618 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → f 96 → ¬f 128 → False):= fun n32 n80 n88 n92 n94 n96 n128 => sideFive 31 15 23 27 29 63 30 (by decide +kernel) n96 n32 n80 n88 n92 n94 n128
  have p5619 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 95 → f 96 → ¬f 128 → False):= fun n32 n80 n88 n92 n95 n96 n128 => sideFive 31 15 23 27 30 63 29 (by decide +kernel) n96 n32 n80 n88 n92 n95 n128
  have p5624 : (¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False):= fun n80 n88 n92 n94 n95 n96 n128 => sideSix 31 15 23 27 29 30 63 (by decide +kernel) n96 n80 n88 n92 n94 n95 n128
  have p5637 : (f 97 → f 98 → False):= fun t97 t98 => upper 97 65 98 113 (by decide) t97 (alt 0 (by simp) (by decide)) t98 (alt 48 (by simp) (by decide))
  have p5647 : (f 97 → f 99 → False):= fun t97 t99 => upper 97 65 99 113 (by decide) t97 (alt 0 (by simp) (by decide)) t99 (alt 48 (by simp) (by decide))
  have p5653 : (f 97 → f 101 → False):= fun t97 t101 => upper 97 65 101 113 (by decide) t97 (alt 0 (by simp) (by decide)) t101 (alt 48 (by simp) (by decide))
  have p5656 : (f 97 → f 105 → False):= fun t97 t105 => upper 97 65 105 113 (by decide) t97 (alt 0 (by simp) (by decide)) t105 (alt 48 (by simp) (by decide))
  have p5659 : (f 33 → f 97 → False):= fun t33 t97 => upper 97 33 65 113 (by decide) t97 t33 (alt 0 (by simp) (by decide)) (alt 48 (by simp) (by decide))
  have p5805 : (f 36 → f 100 → f 108 → f 116 → False):= fun t36 t100 t108 t116 => upper 100 36 108 116 (by decide) t100 t36 t108 t116
  have p5806 : (f 36 → f 68 → f 100 → f 108 → False):= fun t36 t68 t100 t108 => upper 100 36 68 108 (by decide) t100 t36 t68 t108
  have p5810 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 108 → ¬f 116 → False):= fun n36 n68 n98 n99 n100 n108 n116 => sideFive 35 3 33 34 43 51 39 (by decide +kernel) n100 n36 n68 n98 n99 n108 n116
  have p5811 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 116 → False):= fun n36 n68 n98 n99 n100 n104 n116 => sideFive 35 3 33 34 39 51 43 (by decide +kernel) n100 n36 n68 n98 n99 n104 n116
  have p5812 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → False):= fun n36 n68 n98 n99 n100 n104 n108 => sideFive 35 3 33 34 39 43 51 (by decide +kernel) n100 n36 n68 n98 n99 n104 n108
  have p5813 : (¬f 36 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False):= fun n36 n98 n99 n100 n104 n108 n116 => sideFive 35 33 34 39 43 51 3 (by decide +kernel) n100 n36 n98 n99 n104 n108 n116
  have p5814 : (¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False):= fun n68 n98 n99 n100 n104 n108 n116 => sideSix 35 3 33 34 39 43 51 (by decide +kernel) n100 n68 n98 n99 n104 n108 n116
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
  have p5959 : (f 102 → f 103 → f 104 → False):= fun t102 t103 t104 => upper 104 72 102 103 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t103
  have p5966 : (f 103 → f 104 → f 112 → False):= fun t103 t104 t112 => upper 104 72 103 112 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t112
  have p5968 : (f 103 → f 104 → f 120 → False):= fun t103 t104 t120 => upper 104 72 103 120 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t120
  have p5973 : (f 100 → f 102 → f 104 → False):= fun t100 t102 t104 => upper 104 72 100 102 (by decide) t104 (alt 7 (by simp) (by decide)) t100 t102
  have p5976 : (f 102 → f 104 → f 112 → False):= fun t102 t104 t112 => upper 104 72 102 112 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t112
  have p5978 : (f 102 → f 104 → f 120 → False):= fun t102 t104 t120 => upper 104 72 102 120 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t120
  have p5982 : (f 100 → f 104 → f 112 → False):= fun t100 t104 t112 => upper 104 72 100 112 (by decide) t104 (alt 7 (by simp) (by decide)) t100 t112
  have p5984 : (f 100 → f 104 → f 120 → False):= fun t100 t104 t120 => upper 104 72 100 120 (by decide) t104 (alt 7 (by simp) (by decide)) t100 t120
  have p5987 : (f 104 → f 112 → f 120 → False):= fun t104 t112 t120 => upper 104 72 112 120 (by decide) t104 (alt 7 (by simp) (by decide)) t112 t120
  have p6064 : (f 74 → f 106 → f 108 → f 110 → False):= fun t74 t106 t108 t110 => upper 106 74 108 110 (by decide) t106 t74 t108 t110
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
  have p6122 : (f 43 → f 75 → f 107 → f 111 → False):= fun t43 t75 t107 t111 => upper 107 43 75 111 (by decide) t107 t43 t75 t111
  have p6126 : (f 43 → f 75 → f 107 → f 123 → False):= fun t43 t75 t107 t123 => upper 107 43 75 123 (by decide) t107 t43 t75 t123
  have p6129 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 123 → False):= fun n43 n75 n99 n105 n107 n108 n123 => sideFive 42 10 34 40 43 58 46 (by decide +kernel) n107 n43 n75 n99 n105 n108 n123
  have p6131 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → False):= fun n43 n75 n99 n105 n107 n108 n111 => sideFive 42 10 34 40 43 46 58 (by decide +kernel) n107 n43 n75 n99 n105 n108 n111
  have p6132 : (¬f 43 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → ¬f 123 → False):= fun n43 n99 n105 n107 n108 n111 n123 => sideFive 42 34 40 43 46 58 10 (by decide +kernel) n107 n43 n99 n105 n108 n111 n123
  have p6136 : (f 107 → f 111 → f 123 → f 127 → False):= square 107 111 123 127 (by unfold near; decide)
  have p6142 : (f 100 → f 107 → f 108 → f 112 → False):= fun t100 t107 t108 t112 => upper 108 100 107 112 (by decide) t108 t100 t107 t112
  have p6143 : (f 107 → f 108 → f 112 → f 124 → False):= fun t107 t108 t112 t124 => upper 108 107 112 124 (by decide) t108 t107 t112 t124
  have p6144 : (f 76 → f 107 → f 108 → f 112 → False):= fun t76 t107 t108 t112 => upper 108 76 107 112 (by decide) t108 t76 t107 t112
  have p6149 : (f 76 → f 107 → f 108 → f 124 → False):= fun t76 t107 t108 t124 => upper 108 76 107 124 (by decide) t108 t76 t107 t124
  have p6150 : (f 44 → f 107 → f 108 → f 124 → False):= fun t44 t107 t108 t124 => upper 108 44 107 124 (by decide) t108 t44 t107 t124
  have p6152 : (f 100 → f 106 → f 108 → f 112 → False):= fun t100 t106 t108 t112 => upper 108 100 106 112 (by decide) t108 t100 t106 t112
  have p6153 : (f 106 → f 108 → f 112 → f 124 → False):= fun t106 t108 t112 t124 => upper 108 106 112 124 (by decide) t108 t106 t112 t124
  have p6156 : (f 100 → f 106 → f 108 → f 124 → False):= fun t100 t106 t108 t124 => upper 108 100 106 124 (by decide) t108 t100 t106 t124
  have p6160 : (f 44 → f 106 → f 108 → f 124 → False):= fun t44 t106 t108 t124 => upper 108 44 106 124 (by decide) t108 t44 t106 t124
  have p6162 : (f 100 → f 108 → f 112 → f 124 → False):= fun t100 t108 t112 t124 => upper 108 100 112 124 (by decide) t108 t100 t112 t124
  have p6163 : (f 76 → f 100 → f 108 → f 112 → False):= fun t76 t100 t108 t112 => upper 108 76 100 112 (by decide) t108 t76 t100 t112
  have p6165 : (f 76 → f 108 → f 112 → f 124 → False):= fun t76 t108 t112 t124 => upper 108 76 112 124 (by decide) t108 t76 t112 t124
  have p6166 : (f 44 → f 108 → f 112 → f 124 → False):= fun t44 t108 t112 t124 => upper 108 44 112 124 (by decide) t108 t44 t112 t124
  have p6168 : (f 76 → f 100 → f 108 → f 124 → False):= fun t76 t100 t108 t124 => upper 108 76 100 124 (by decide) t108 t76 t100 t124
  have p6169 : (f 44 → f 100 → f 108 → f 124 → False):= fun t44 t100 t108 t124 => upper 108 44 100 124 (by decide) t108 t44 t100 t124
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
  have p6247 : (f 78 → f 110 → f 112 → f 126 → False):= fun t78 t110 t112 t126 => upper 110 78 112 126 (by decide) t110 t78 t112 t126
  have p6248 : (f 46 → f 110 → f 112 → f 126 → False):= fun t46 t110 t112 t126 => upper 110 46 112 126 (by decide) t110 t46 t112 t126
  have p6250 : (f 102 → f 106 → f 110 → f 126 → False):= fun t102 t106 t110 t126 => upper 110 102 106 126 (by decide) t110 t102 t106 t126
  have p6252 : (f 46 → f 102 → f 106 → f 110 → False):= fun t46 t102 t106 t110 => upper 110 46 102 106 (by decide) t110 t46 t102 t106
  have p6253 : (f 78 → f 106 → f 110 → f 126 → False):= fun t78 t106 t110 t126 => upper 110 78 106 126 (by decide) t110 t78 t106 t126
  have p6254 : (f 46 → f 106 → f 110 → f 126 → False):= fun t46 t106 t110 t126 => upper 110 46 106 126 (by decide) t110 t46 t106 t126
  have p6257 : (f 46 → f 102 → f 110 → f 126 → False):= fun t46 t102 t110 t126 => upper 110 46 102 126 (by decide) t110 t46 t102 t126
  have p6270 : (f 109 → f 111 → f 112 → f 127 → False):= fun t109 t111 t112 t127 => upper 111 109 112 127 (by decide) t111 t109 t112 t127
  have p6272 : (f 47 → f 109 → f 111 → f 112 → False):= fun t47 t109 t111 t112 => upper 111 47 109 112 (by decide) t111 t47 t109 t112
  have p6274 : (f 107 → f 111 → f 112 → f 127 → False):= fun t107 t111 t112 t127 => upper 111 107 112 127 (by decide) t111 t107 t112 t127
  have p6277 : (f 103 → f 111 → f 112 → f 127 → False):= fun t103 t111 t112 t127 => upper 111 103 112 127 (by decide) t111 t103 t112 t127
  have p6280 : (f 79 → f 111 → f 112 → f 127 → False):= fun t79 t111 t112 t127 => upper 111 79 112 127 (by decide) t111 t79 t112 t127
  have p6281 : (f 47 → f 111 → f 112 → f 127 → False):= fun t47 t111 t112 t127 => upper 111 47 112 127 (by decide) t111 t47 t112 t127
  have p6311 : (f 108 → f 110 → f 111 → f 112 → False):= fun t108 t110 t111 t112 => upper 112 108 110 111 (by decide) t112 t108 t110 t111
  have p6312 : (f 104 → f 110 → f 111 → f 112 → False):= fun t104 t110 t111 t112 => upper 112 104 110 111 (by decide) t112 t104 t110 t111
  have p6314 : (f 80 → f 110 → f 111 → f 112 → False):= fun t80 t110 t111 t112 => upper 112 80 110 111 (by decide) t112 t80 t110 t111
  have p6326 : (f 104 → f 108 → f 110 → f 112 → False):= fun t104 t108 t110 t112 => upper 112 104 108 110 (by decide) t112 t104 t108 t110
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
  have p6522 : (f 84 → f 100 → f 116 → f 124 → False):= fun t84 t100 t116 t124 => upper 116 84 100 124 (by decide) t116 t84 t100 t124
  have p6523 : (f 52 → f 100 → f 116 → f 124 → False):= fun t52 t100 t116 t124 => upper 116 52 100 124 (by decide) t116 t52 t100 t124
  have p6598 : (f 102 → f 118 → f 120 → f 126 → False):= fun t102 t118 t120 t126 => upper 118 102 120 126 (by decide) t118 t102 t120 t126
  have p6599 : (f 86 → f 118 → f 120 → f 126 → False):= fun t86 t118 t120 t126 => upper 118 86 120 126 (by decide) t118 t86 t120 t126
  have p6600 : (f 54 → f 118 → f 120 → f 126 → False):= fun t54 t118 t120 t126 => upper 118 54 120 126 (by decide) t118 t54 t120 t126
  have p6601 : (f 86 → f 102 → f 118 → f 120 → False):= fun t86 t102 t118 t120 => upper 118 86 102 120 (by decide) t118 t86 t102 t120
  have p6602 : (f 54 → f 102 → f 118 → f 120 → False):= fun t54 t102 t118 t120 => upper 118 54 102 120 (by decide) t118 t54 t102 t120
  have p6610 : (f 86 → f 102 → f 118 → f 126 → False):= fun t86 t102 t118 t126 => upper 118 86 102 126 (by decide) t118 t86 t102 t126
  have p6611 : (f 54 → f 102 → f 118 → f 126 → False):= fun t54 t102 t118 t126 => upper 118 54 102 126 (by decide) t118 t54 t102 t126
  have p6612 : (f 54 → f 86 → f 118 → f 126 → False):= fun t54 t86 t118 t126 => upper 118 54 86 126 (by decide) t118 t54 t86 t126
  have p6615 : (¬f 54 → ¬f 86 → ¬f 102 → ¬f 114 → ¬f 117 → f 118 → ¬f 126 → False):= fun n54 n86 n102 n114 n117 n118 n126 => sideFive 53 21 37 49 52 61 55 (by decide +kernel) n118 n54 n86 n102 n114 n117 n126
  have p6618 : (¬f 54 → ¬f 86 → ¬f 114 → ¬f 117 → f 118 → ¬f 120 → ¬f 126 → False):= fun n54 n86 n114 n117 n118 n120 n126 => sideFive 53 21 49 52 55 61 37 (by decide +kernel) n118 n54 n86 n114 n117 n120 n126
  have p6621 : (f 118 → f 120 → f 126 → f 128 → False):= square 118 120 126 128 (by unfold near; decide)
  have p6631 : (f 103 → f 119 → f 120 → f 127 → False):= fun t103 t119 t120 t127 => upper 119 103 120 127 (by decide) t119 t103 t120 t127
  have p6632 : (f 87 → f 119 → f 120 → f 127 → False):= fun t87 t119 t120 t127 => upper 119 87 120 127 (by decide) t119 t87 t120 t127
  have p6633 : (f 55 → f 119 → f 120 → f 127 → False):= fun t55 t119 t120 t127 => upper 119 55 120 127 (by decide) t119 t55 t120 t127
  have p6653 : (f 87 → f 103 → f 119 → f 127 → False):= fun t87 t103 t119 t127 => upper 119 87 103 127 (by decide) t119 t87 t103 t127
  have p6654 : (f 55 → f 103 → f 119 → f 127 → False):= fun t55 t103 t119 t127 => upper 119 55 103 127 (by decide) t119 t55 t103 t127
  have p6655 : (f 55 → f 87 → f 119 → f 127 → False):= fun t55 t87 t119 t127 => upper 119 55 87 127 (by decide) t119 t55 t87 t127
  have p6700 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 118 → f 120 → ¬f 128 → False):= fun n56 n88 n104 n116 n118 n120 n128 => sideFive 55 23 39 51 53 63 54 (by decide +kernel) n120 n56 n88 n104 n116 n118 n128
  have p6701 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 119 → f 120 → ¬f 128 → False):= fun n56 n88 n104 n116 n119 n120 n128 => sideFive 55 23 39 51 54 63 53 (by decide +kernel) n120 n56 n88 n104 n116 n119 n128
  have p6703 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 118 → ¬f 119 → f 120 → False):= fun n56 n88 n104 n116 n118 n119 n120 => sideFive 55 23 39 51 53 54 63 (by decide +kernel) n120 n56 n88 n104 n116 n118 n119
  have p6704 : (¬f 56 → ¬f 88 → ¬f 116 → ¬f 118 → ¬f 119 → f 120 → ¬f 128 → False):= fun n56 n88 n116 n118 n119 n120 n128 => sideFive 55 23 51 53 54 63 39 (by decide +kernel) n120 n56 n88 n116 n118 n119 n128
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
  have p6855 : (f 92 → f 122 → f 124 → f 128 → False):= fun t92 t122 t124 t128 => upper 124 92 122 128 (by decide) t124 t92 t122 t128
  have p6858 : (f 92 → f 116 → f 122 → f 124 → False):= fun t92 t116 t122 t124 => upper 124 92 116 122 (by decide) t124 t92 t116 t122
  have p6866 : (f 92 → f 108 → f 124 → f 128 → False):= fun t92 t108 t124 t128 => upper 124 92 108 128 (by decide) t124 t92 t108 t128
  have p6869 : (f 92 → f 108 → f 116 → f 124 → False):= fun t92 t108 t116 t124 => upper 124 92 108 116 (by decide) t124 t92 t108 t116
  have p6873 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n116 n122 n124 n128 => sideFive 59 27 43 51 57 63 58 (by decide +kernel) n124 n60 n92 n108 n116 n122 n128
  have p6874 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n116 n123 n124 n128 => sideFive 59 27 43 51 58 63 57 (by decide +kernel) n124 n60 n92 n108 n116 n123 n128
  have p6876 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n122 n123 n124 n128 => sideFive 59 27 43 57 58 63 51 (by decide +kernel) n124 n60 n92 n108 n122 n123 n128
  have p6877 : (¬f 60 → ¬f 92 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n116 n122 n123 n124 n128 => sideFive 59 27 51 57 58 63 43 (by decide +kernel) n124 n60 n92 n116 n122 n123 n128
  have p6878 : (¬f 60 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n108 n116 n122 n123 n124 n128 => sideFive 59 43 51 57 58 63 27 (by decide +kernel) n124 n60 n108 n116 n122 n123 n128
  have p6879 : (¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n92 n108 n116 n122 n123 n124 n128 => sideSix 59 27 43 51 57 58 63 (by decide +kernel) n124 n92 n108 n116 n122 n123 n128
  have p6882 : (f 109 → f 125 → f 126 → f 127 → False):= fun t109 t125 t126 t127 => upper 125 109 126 127 (by decide) t125 t109 t126 t127
  have p6883 : (f 93 → f 125 → f 126 → f 127 → False):= fun t93 t125 t126 t127 => upper 125 93 126 127 (by decide) t125 t93 t126 t127
  have p6904 : (f 61 → f 93 → f 125 → f 127 → False):= fun t61 t93 t125 t127 => upper 125 61 93 127 (by decide) t125 t61 t93 t127
  have p6916 : (¬f 61 → ¬f 93 → ¬f 109 → ¬f 117 → ¬f 121 → f 125 → ¬f 126 → False):= fun n61 n93 n109 n117 n121 n125 n126 => sideFive 60 28 44 52 56 61 62 (by decide +kernel) n125 n61 n93 n109 n117 n121 n126
  have p6929 : (f 110 → f 122 → f 125 → f 126 → False):= fun t110 t122 t125 t126 => upper 126 110 122 125 (by decide) t126 t110 t122 t125
  have p6932 : (f 110 → f 118 → f 125 → f 126 → False):= fun t110 t118 t125 t126 => upper 126 110 118 125 (by decide) t126 t110 t118 t125
  have p6935 : (f 94 → f 110 → f 125 → f 126 → False):= fun t94 t110 t125 t126 => upper 126 94 110 125 (by decide) t126 t94 t110 t125
  have p6948 : (f 110 → f 118 → f 122 → f 126 → False):= fun t110 t118 t122 t126 => upper 126 110 118 122 (by decide) t126 t110 t118 t122
  have p6951 : (f 94 → f 110 → f 122 → f 126 → False):= fun t94 t110 t122 t126 => upper 126 94 110 122 (by decide) t126 t94 t110 t122
  have p6952 : (f 62 → f 110 → f 122 → f 126 → False):= fun t62 t110 t122 t126 => upper 126 62 110 122 (by decide) t126 t62 t110 t122
  have p6953 : (f 62 → f 94 → f 122 → f 126 → False):= fun t62 t94 t122 t126 => upper 126 62 94 122 (by decide) t126 t62 t94 t122
  have p6957 : (f 62 → f 94 → f 110 → f 126 → False):= fun t62 t94 t110 t126 => upper 126 62 94 110 (by decide) t126 t62 t94 t110
  have p6958 : (¬f 62 → ¬f 94 → ¬f 110 → ¬f 118 → ¬f 122 → f 126 → ¬f 128 → False):= fun n62 n94 n110 n118 n122 n126 n128 => sideFive 61 29 45 53 57 63 60 (by decide +kernel) n126 n62 n94 n110 n118 n122 n128
  have p6960 : (¬f 62 → ¬f 94 → ¬f 110 → ¬f 118 → ¬f 125 → f 126 → ¬f 128 → False):= fun n62 n94 n110 n118 n125 n126 n128 => sideFive 61 29 45 53 60 63 57 (by decide +kernel) n126 n62 n94 n110 n118 n125 n128
  have p6961 : (¬f 62 → ¬f 94 → ¬f 110 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False):= fun n62 n94 n110 n122 n125 n126 n128 => sideFive 61 29 45 57 60 63 53 (by decide +kernel) n126 n62 n94 n110 n122 n125 n128
  have p6987 : (f 95 → f 111 → f 125 → f 127 → False):= fun t95 t111 t125 t127 => upper 127 95 111 125 (by decide) t127 t95 t111 t125
  have p6990 : (f 111 → f 119 → f 123 → f 127 → False):= fun t111 t119 t123 t127 => upper 127 111 119 123 (by decide) t127 t111 t119 t123
  have p6991 : (f 95 → f 119 → f 123 → f 127 → False):= fun t95 t119 t123 t127 => upper 127 95 119 123 (by decide) t127 t95 t119 t123
  have p6993 : (f 95 → f 111 → f 123 → f 127 → False):= fun t95 t111 t123 t127 => upper 127 95 111 123 (by decide) t127 t95 t111 t123
  have p6996 : (f 95 → f 111 → f 119 → f 127 → False):= fun t95 t111 t119 t127 => upper 127 95 111 119 (by decide) t127 t95 t111 t119
  have p7001 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 119 → ¬f 123 → f 127 → ¬f 128 → False):= fun n63 n95 n111 n119 n123 n127 n128 => sideFive 62 30 46 54 58 63 60 (by decide +kernel) n127 n63 n95 n111 n119 n123 n128
  have p7002 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 119 → ¬f 125 → f 127 → ¬f 128 → False):= fun n63 n95 n111 n119 n125 n127 n128 => sideFive 62 30 46 54 60 63 58 (by decide +kernel) n127 n63 n95 n111 n119 n125 n128
  have p7003 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 123 → ¬f 125 → f 127 → ¬f 128 → False):= fun n63 n95 n111 n123 n125 n127 n128 => sideFive 62 30 46 58 60 63 54 (by decide +kernel) n127 n63 n95 n111 n123 n125 n128
  have p7004 : (¬f 63 → ¬f 95 → ¬f 119 → ¬f 123 → ¬f 125 → f 127 → ¬f 128 → False):= fun n63 n95 n119 n123 n125 n127 n128 => sideFive 62 30 54 58 60 63 46 (by decide +kernel) n127 n63 n95 n119 n123 n125 n128
  have p7007 : (f 124 → f 126 → f 127 → f 128 → False):= fun t124 t126 t127 t128 => upper 128 124 126 127 (by decide) t128 t124 t126 t127
  have p7012 : (f 120 → f 124 → f 127 → f 128 → False):= fun t120 t124 t127 t128 => upper 128 120 124 127 (by decide) t128 t120 t124 t127
  have p7016 : (f 112 → f 120 → f 127 → f 128 → False):= fun t112 t120 t127 t128 => upper 128 112 120 127 (by decide) t128 t112 t120 t127
  have p7032 : (f 112 → f 120 → f 124 → f 128 → False):= fun t112 t120 t124 t128 => upper 128 112 120 124 (by decide) t128 t112 t120 t124
  have p7034 : (f 64 → f 120 → f 124 → f 128 → False):= fun t64 t120 t124 t128 => upper 128 64 120 124 (by decide) t128 t64 t120 t124
  have p7622 : (f 10 → f 32 → f 48 → f 74 → f 96 → f 112 → False):= triple 9 31 47 (by decide +kernel)
  have p7793 : (f 10 → f 43 → f 48 → f 74 → f 107 → f 112 → False):= triple 9 42 47 (by decide +kernel)
  have p8325 : (f 11 → f 32 → f 48 → f 75 → f 96 → f 112 → False):= triple 10 31 47 (by decide +kernel)
  have p8689 : (f 12 → f 20 → f 27 → f 76 → f 84 → f 91 → False):= triple 11 19 26 (by decide +kernel)
  have p8693 : (f 12 → f 20 → f 32 → f 76 → f 84 → f 96 → False):= triple 11 19 31 (by decide +kernel)
  have p8990 : (f 12 → f 32 → f 47 → f 76 → f 96 → f 111 → False):= triple 11 31 46 (by decide +kernel)
  have p8991 : (f 12 → f 32 → f 48 → f 76 → f 96 → f 112 → False):= triple 11 31 47 (by decide +kernel)
  have p8995 : (f 12 → f 32 → f 56 → f 76 → f 96 → f 120 → False):= triple 11 31 55 (by decide +kernel)
  have p8998 : (f 12 → f 32 → f 60 → f 76 → f 96 → f 124 → False):= triple 11 31 59 (by decide +kernel)
  have p9216 : (f 12 → f 48 → f 56 → f 76 → f 112 → f 120 → False):= triple 11 47 55 (by decide +kernel)
  have p9219 : (f 12 → f 48 → f 60 → f 76 → f 112 → f 124 → False):= triple 11 47 59 (by decide +kernel)
  have p10948 : (f 20 → f 43 → f 48 → f 84 → f 107 → f 112 → False):= triple 19 42 47 (by decide +kernel)
  have p14803 : (f 32 → f 36 → f 48 → f 96 → f 100 → f 112 → False):= triple 31 35 47 (by decide +kernel)
  have p14842 : (f 32 → f 38 → f 48 → f 96 → f 102 → f 112 → False):= triple 31 37 47 (by decide +kernel)
  have p14893 : (f 32 → f 42 → f 48 → f 96 → f 106 → f 112 → False):= triple 31 41 47 (by decide +kernel)
  have p14908 : (f 32 → f 43 → f 48 → f 96 → f 107 → f 112 → False):= triple 31 42 47 (by decide +kernel)
  have p14960 : (f 32 → f 48 → f 54 → f 96 → f 112 → f 118 → False):= triple 31 47 53 (by decide +kernel)
  have p14961 : (f 32 → f 48 → f 55 → f 96 → f 112 → f 119 → False):= triple 31 47 54 (by decide +kernel)
  have p14967 : (f 32 → f 48 → f 62 → f 96 → f 112 → f 126 → False):= triple 31 47 61 (by decide +kernel)
  have p16372 : (f 42 → f 43 → f 48 → f 106 → f 107 → f 112 → False):= triple 41 42 47 (by decide +kernel)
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
  have p17338 : (¬f 38 → ¬f 56 → ¬f 102 → ¬f 120 → False):= pair 37 55 (by decide +kernel)
  have p17340 : (¬f 38 → ¬f 62 → ¬f 102 → ¬f 126 → False):= pair 37 61 (by decide +kernel)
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
  have p18176 : (c 6 4 → ¬c 7 4 → False):= fun u h => h (stay 6 4 (by decide) u)
  have p18177 : ((13 ∉ w) → c 6 3 → ¬c 7 4 → False):= fun m u h => h (advance 6 3 (by decide) m u)
  have p18179 : ((13 ∉ w) → c 6 4 → ¬c 7 5 → False):= fun m u h => h (advance 6 4 (by decide) m u)
  have p18190 : (¬f 15 → ¬f 79 → ¬(14 ∉ w) → False):= fun a b n => n (absent 14 (by decide) a b)
  have p18197 : (c 7 4 → ¬c 8 4 → False):= fun u h => h (stay 7 4 (by decide) u)
  have p18199 : (c 7 5 → ¬c 8 5 → False):= fun u h => h (stay 7 5 (by decide) u)
  have p18200 : ((14 ∉ w) → c 7 4 → ¬c 8 5 → False):= fun m u h => h (advance 7 4 (by decide) m u)
  have p18202 : ((14 ∉ w) → c 7 5 → ¬c 8 6 → False):= fun m u h => h (advance 7 5 (by decide) m u)
  have p18211 : (¬f 17 → ¬f 81 → ¬(16 ∉ w) → False):= fun a b n => n (absent 16 (by decide) a b)
  have p18221 : ((16 ∉ w) → c 8 4 → ¬c 9 5 → False):= fun m u h => h (advance 8 4 (by decide) m u)
  have p18223 : ((16 ∉ w) → c 8 5 → ¬c 9 6 → False):= fun m u h => h (advance 8 5 (by decide) m u)
  have p18225 : ((16 ∉ w) → c 8 6 → ¬c 9 7 → False):= fun m u h => h (advance 8 6 (by decide) m u)
  have p18241 : (c 9 5 → ¬c 10 5 → False):= fun u h => h (stay 9 5 (by decide) u)
  have p18243 : (c 9 6 → ¬c 10 6 → False):= fun u h => h (stay 9 6 (by decide) u)
  have p18245 : (c 9 7 → ¬c 10 7 → False):= fun u h => h (stay 9 7 (by decide) u)
  have p18262 : (c 10 5 → ¬c 11 5 → False):= fun u h => h (stay 10 5 (by decide) u)
  have p18264 : (c 10 6 → ¬c 11 6 → False):= fun u h => h (stay 10 6 (by decide) u)
  have p18266 : (c 10 7 → ¬c 11 7 → False):= fun u h => h (stay 10 7 (by decide) u)
  have p18283 : (c 11 5 → ¬c 12 5 → False):= fun u h => h (stay 11 5 (by decide) u)
  have p18285 : (c 11 6 → ¬c 12 6 → False):= fun u h => h (stay 11 6 (by decide) u)
  have p18287 : (c 11 7 → ¬c 12 7 → False):= fun u h => h (stay 11 7 (by decide) u)
  have p18304 : (c 12 5 → ¬c 13 5 → False):= fun u h => h (stay 12 5 (by decide) u)
  have p18306 : (c 12 6 → ¬c 13 6 → False):= fun u h => h (stay 12 6 (by decide) u)
  have p18308 : (c 12 7 → ¬c 13 7 → False):= fun u h => h (stay 12 7 (by decide) u)
  have p18325 : (c 13 5 → ¬c 14 5 → False):= fun u h => h (stay 13 5 (by decide) u)
  have p18327 : (c 13 6 → ¬c 14 6 → False):= fun u h => h (stay 13 6 (by decide) u)
  have p18329 : (c 13 7 → ¬c 14 7 → False):= fun u h => h (stay 13 7 (by decide) u)
  have p18337 : (¬f 29 → ¬f 93 → ¬(28 ∉ w) → False):= fun a b n => n (absent 28 (by decide) a b)
  have p18348 : (c 14 6 → ¬c 15 6 → False):= fun u h => h (stay 14 6 (by decide) u)
  have p18349 : ((28 ∉ w) → c 14 5 → ¬c 15 6 → False):= fun m u h => h (advance 14 5 (by decide) m u)
  have p18350 : (c 14 7 → ¬c 15 7 → False):= fun u h => h (stay 14 7 (by decide) u)
  have p18351 : ((28 ∉ w) → c 14 6 → ¬c 15 7 → False):= fun m u h => h (advance 14 6 (by decide) m u)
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
  have p196137 : (¬f 4 → ¬f 16 → ¬f 28 → f 43 → ¬f 76 → f 92 → f 97 → f 124 → ¬f 140 → False):= by
    intro h4 h16 h28 h43 h76 h92 h97 h124 h140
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
    have h5 : ¬f 5:= fun tmp => p17074 tmp h97
    have h69 : ¬f 69:= fun tmp => p17076 tmp h97
    have h9 : ¬f 9:= fun tmp => p17139 tmp h97
    have h73 : ¬f 73:= fun tmp => p17141 tmp h97
    have h12 : f 12:= Classical.byContradiction (fun tmp => p17171 tmp h76 h97)
    have h17 : ¬f 17:= fun tmp => p17195 tmp h97
    have h81 : ¬f 81:= fun tmp => p17197 tmp h97
    let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
    have v91:= L3 F 4 6 258 (fun u0 u1 u2 => p50 u0 u1 h5 h9 h17 h33 u2)
    have v409:= L3 F 5 21 37 p81
    have v622:= L3 F 7 23 39 p148
    have v41:= L3 F 13 45 77 p321
    have v724:= L2 F 13 141 p344
    have v49:= L3 F 15 47 79 p365
    have v976:= L7 F 6 15 30 46 78 142 270 (fun u0 u1 u2 u3 u4 u5 u6 => p388 u0 h5 u1 u2 u3 u4 u5 u6)
    have v984:= L2 F 15 143 p398
    have v987:= L2 F 259 271 p405
    have v40:= L5 F 12 14 48 80 272 (fun u0 u1 u2 u3 u4 => p449 h4 u0 u1 h16 u2 u3 u4)
    have v207:= L2 F 81 209 p455
    have v772:= L3 F 5 21 53 (fun u0 u1 u2 => p539 u0 u1 h12 u2)
    have v897:= L3 F 21 53 85 (fun u0 u1 u2 => p542 u0 h12 u1 u2)
    have v362:= L3 F 21 53 149 (fun u0 u1 u2 => p543 u0 h12 u1 u2)
    have v846:= L7 F 4 21 28 52 84 148 276 (fun u0 u1 u2 u3 u4 u5 u6 => p556 u0 h9 u1 u2 u3 u4 u5 u6)
    have v845:= L2 F 259 277 p572
    have v979:= L2 F 23 31 (fun u0 u1 => p583 u0 h12 u1 h43)
    have v163:= L2 F 7 23 (fun u0 u1 => p586 u0 u1 h12 h43)
    have v90:= L2 F 23 55 (fun u0 u1 => p588 u0 h12 u1 h43)
    have v914:= L2 F 23 151 (fun u0 u1 => p590 u0 h12 h43 u1)
    have v290:= L2 F 23 89 (fun u0 u1 => p620 u0 h12 h43 u1)
    have v12:= L2 F 20 88 (fun u0 u1 => p668 h4 u0 h12 h16 h28 u1 h76 h140)
    have v37:= L2 F 22 88 (fun u0 u1 => p669 h4 u0 h12 h16 h28 u1 h76 h140)
    have v116:= L2 F 20 22 (fun u0 u1 => p673 h4 u0 u1 h12 h16 h28 h76 h140)
    have v630:= L3 F 21 29 61 p750
    have v102:= L4 F 37 41 45 53 p985
    have v831:= L4 F 37 41 53 165 p991
    have v346:= L4 F 39 41 47 167 p1038
    have v1173:= L7 F 6 39 46 54 102 166 294 (fun u0 u1 u2 u3 u4 u5 u6 => p1065 u0 h17 u1 u2 u3 u4 u5 u6)
    have v744:= L2 F 259 295 p1082
    have v355:= L6 F 36 41 48 104 168 296 (fun u0 u1 u2 u3 u4 u5 => p1126 h4 u0 u1 u2 h28 u3 u4 u5)
    have v133:= L6 F 38 41 48 104 168 296 (fun u0 u1 u2 u3 u4 u5 => p1127 h4 u0 u1 u2 h28 u3 u4 u5)
    have v741:= L6 F 36 38 41 48 168 296 (fun u0 u1 u2 u3 u4 u5 => p1131 h4 u0 u1 u2 u3 h28 u4 u5)
    have v826:= L8 F 12 36 45 48 60 108 172 300 p1245
    have v223:= L8 F 12 36 42 45 48 60 172 300 p1250
    have v827:= L2 F 273 301 p1261
    have v224:= L4 F 15 43 47 63 p1287
    have v977:= L4 F 15 47 63 111 p1299
    have v968:= L3 F 45 47 49 p1329
    have v351:= L3 F 41 47 49 p1333
    have v280:= L3 F 45 49 65 p1346
    have v43:= L3 F 41 49 65 p1352
    have v15:= L3 F 49 65 113 p1358
    have v131:= L4 F 21 37 53 61 p1472
    have v103:= L4 F 45 53 61 65 p1703
    have v32:= L4 F 53 61 65 125 p1705
    have v589:= L4 F 53 61 65 189 p1706
    have v671:= L4 F 45 61 65 125 p1708
    have v1168:= L4 F 61 65 125 129 p1730
    have v747:= L4 F 47 63 65 127 p1757
    have v21:= L6 F 48 60 65 128 192 320 (fun u0 u1 u2 u3 u4 u5 => p1842 h16 u0 h28 u1 u2 u3 u4 u5)
    have v164:= L6 F 48 62 65 128 192 320 (fun u0 u1 u2 u3 u4 u5 => p1843 h16 u0 h28 u1 u2 u3 u4 u5)
    have v225:= L6 F 48 60 62 65 192 320 (fun u0 u1 u2 u3 u4 u5 => p1847 h16 u0 h28 u1 u2 u3 u4 u5)
    have v992:= L4 F 5 69 73 77 p1955
    have v81:= L3 F 71 73 79 (fun u0 u1 u2 => p2011 u0 u1 u2 h43)
    have v1002:= L3 F 7 71 73 (fun u0 u1 u2 => p2016 u0 u1 u2 h43)
    have v1008:= L7 F 68 73 80 88 104 200 328 (fun u0 u1 u2 u3 u4 u5 u6 => p2110 h4 u0 u1 u2 u3 u4 u5 u6)
    have v125:= L7 F 70 73 80 88 104 200 328 (fun u0 u1 u2 u3 u4 u5 u6 => p2111 h4 u0 u1 u2 u3 u4 u5 u6)
    have v318:= L7 F 68 70 73 80 88 200 328 (fun u0 u1 u2 u3 u4 u5 u6 => p2114 h4 u0 u1 u2 u3 u4 u5 u6)
    have v317:= L4 F 13 69 75 77 p2217
    have v994:= L4 F 13 69 77 109 p2238
    have v1038:= L8 F 14 70 79 80 94 110 206 334 p2312
    have v316:= L8 F 14 70 74 79 80 94 206 334 p2315
    have v734:= L2 F 273 335 p2327
    have v1157:= L3 F 73 79 81 p2350
    have v185:= L3 F 79 81 113 p2355
    have v472:= L3 F 73 77 81 p2360
    have v786:= L3 F 77 81 97 p2363
    have v107:= L3 F 77 81 113 p2365
    have v70:= L3 F 73 81 97 p2369
    have v23:= L3 F 81 97 113 p2374
    have v938:= L3 F 89 95 97 (fun u0 u1 u2 => p2589 h43 u0 u1 u2)
    have v902:= L2 F 85 89 (fun u0 u1 => p2619 h12 u0 h43 u1)
    have v559:= L3 F 73 89 97 (fun u0 u1 u2 => p2621 u0 h43 u1 u2)
    have v140:= L2 F 89 97 (fun u0 u1 => p2623 h12 h43 u0 u1)
    have v96:= L2 F 73 89 (fun u0 u1 => p2626 h12 u0 h43 u1)
    have v88:= L3 F 73 89 97 (fun u0 u1 u2 => p2642 h12 u0 u1 u2)
    have v136:= L3 F 89 97 217 (fun u0 u1 u2 => p2646 h12 u0 u1 u2)
    have v551:= L4 F 85 93 97 221 p2770
    have v824:= L4 F 77 93 97 125 p2771
    have v118:= L4 F 77 93 97 221 p2773
    have v311:= L4 F 93 97 125 221 p2775
    have v384:= L4 F 77 93 125 221 p2784
    have v129:= L3 F 79 95 97 (fun u0 u1 u2 => p2824 u0 h43 u1 u2)
    have v1053:= L3 F 95 97 127 (fun u0 u1 u2 => p2825 h43 u0 u1 u2)
    have v106:= L3 F 95 97 223 (fun u0 u1 u2 => p2827 h43 u0 u1 u2)
    have v781:= L3 F 79 95 127 (fun u0 u1 u2 => p2844 u0 h43 u1 u2)
    have v783:= L3 F 95 127 223 (fun u0 u1 u2 => p2848 h43 u0 u1 u2)
    have v31:= L7 F 80 88 92 97 128 224 352 (fun u0 u1 u2 u3 u4 u5 u6 => p2922 h16 u0 u1 u2 u3 u4 u5 u6)
    have v937:= L7 F 80 92 94 97 128 224 352 (fun u0 u1 u2 u3 u4 u5 u6 => p2924 h16 u0 u1 u2 u3 u4 u5 u6)
    have v121:= L7 F 80 88 92 94 97 224 352 (fun u0 u1 u2 u3 u4 u5 u6 => p2926 h16 u0 u1 u2 u3 u4 u5 u6)
    have v55:= L2 F 273 353 p2933
    have v58:= L2 F 297 353 p2939
    have v304:= L2 F 301 353 p2940
    have v29:= L2 F 321 353 p2945
    have v120:= L2 F 329 353 p2947
    have v323:= L2 F 335 353 p2949
    have v739:= L4 F 41 73 103 105 p3186
    have v78:= L4 F 41 73 105 113 p3202
    have v119:= L4 F 41 105 113 233 p3204
    have v24:= L4 F 77 109 113 125 p3337
    have v63:= L4 F 45 109 113 125 p3338
    have v64:= L4 F 109 113 125 237 p3339
    have v157:= L4 F 45 77 109 125 p3349
    have v884:= L4 F 77 109 125 237 p3350
    have v187:= L4 F 79 111 113 127 p3398
    have v153:= L4 F 47 79 111 113 p3401
    have v154:= L4 F 79 111 113 239 p3402
    have v1098:= L4 F 111 113 127 129 p3431
    have v39:= L8 F 48 80 104 108 113 128 240 368 p3496
    have v50:= L8 F 48 80 104 110 113 128 240 368 p3497
    have v1097:= L8 F 48 80 104 108 110 113 240 368 p3499
    have v532:= L2 F 321 369 p3519
    have v66:= L2 F 353 369 p3527
    have v380:= L4 F 53 117 125 245 p3637
    have v48:= L8 F 60 92 108 116 125 128 252 380 p3936
    have v1068:= L8 F 60 92 108 116 122 125 252 380 p3937
    have v1066:= L2 F 273 381 p3947
    have v158:= L2 F 321 381 p3959
    have v170:= L2 F 369 381 p3971
    have v172:= L4 F 65 125 127 129 p4051
    have v74:= L4 F 65 97 127 129 p4060
    have v455:= L4 F 65 121 125 129 p4065
    have v114:= L4 F 65 113 125 129 p4068
    have v53:= L4 F 65 97 125 129 p4070
    have v975:= L4 F 65 97 121 129 p4076
    have v73:= L4 F 65 97 113 129 p4079
    have v87:= L3 F 141 173 205 p4404
    have v146:= L2 F 143 209 p4492
    have v1086:= L2 F 141 161 p4499
    have v176:= L2 F 141 209 p4502
    have v501:= L2 F 137 209 p4508
    have v605:= L2 F 177 209 p4512
    have v364:= L4 F 21 149 181 213 p4609
    have v748:= L4 F 20 149 156 180 (fun u0 u1 u2 u3 => p4615 u0 h66 h73 u1 h76 u2 u3)
    have v1036:= L4 F 149 181 213 245 p4622
    have v913:= L4 F 22 151 158 214 (fun u0 u1 u2 u3 => p4662 u0 h67 h73 u1 h76 u2 u3)
    have v75:= L4 F 156 158 186 218 (fun u0 u1 u2 u3 => p4757 h69 h73 u0 u1 u2 u3)
    have v595:= L3 F 149 157 161 p4764
    have v150:= L3 F 141 149 157 p4769
    have v1128:= L3 F 149 157 221 p4771
    have v1084:= L3 F 159 161 225 p4864
    have v177:= L3 F 157 161 225 p4874
    have v830:= L4 F 36 165 168 180 (fun u0 u1 u2 u3 => p4986 u0 h66 h81 u1 u2 u3 h114)
    have v1176:= L4 F 167 169 175 183 p5002
    have v151:= L4 F 39 167 175 183 p5024
    have v345:= L4 F 38 167 168 174 (fun u0 u1 u2 u3 => p5035 u0 h67 h81 u1 u2 u3 h115)
    have v974:= L7 F 44 140 164 173 176 188 236 p5173
    have v178:= L7 F 44 140 164 170 173 176 188 p5178
    have v86:= L7 F 46 142 166 175 176 190 238 p5219
    have v104:= L3 F 175 177 241 p5240
    have v52:= L3 F 173 177 241 p5250
    have v184:= L3 F 167 183 191 (fun u0 u1 u2 => p5369 u0 u1 h92 u2)
    have v736:= L7 F 54 150 166 178 183 190 246 p5399
    have v415:= L3 F 181 183 193 (fun u0 u1 u2 => p5409 u0 u1 h92 u2)
    have v417:= L3 F 169 181 183 (fun u0 u1 u2 => p5410 u0 u1 u2 h92)
    have v19:= L2 F 181 183 (fun u0 u1 => p5412 u0 u1 h92 h124)
    have v17:= L2 F 183 193 (fun u0 u1 => p5416 u0 h92 u1 h124)
    have v20:= L2 F 169 183 (fun u0 u1 => p5419 u0 u1 h92 h124)
    have v731:= L3 F 179 187 189 p5458
    have v1075:= L3 F 187 189 251 p5464
    have v729:= L3 F 171 179 187 p5477
    have v1071:= L3 F 171 187 251 p5483
    have v1079:= L4 F 183 187 191 255 p5557
    have v287:= L4 F 175 187 191 255 p5560
    have v152:= L4 F 175 183 191 255 p5566
    have v289:= L4 F 159 175 191 255 p5571
    have v502:= L5 F 72 136 201 216 232 (fun u0 u1 u2 u3 u4 => p5810 u0 u1 h98 h99 u2 u3 u4)
    have v99:= L5 F 72 201 208 216 232 (fun u0 u1 u2 u3 u4 => p5813 u0 h98 h99 u1 u2 u3 u4)
    have v995:= L5 F 76 140 205 220 236 (fun u0 u1 u2 u3 u4 => p5902 u0 u1 h98 h101 u2 u3 u4)
    have v155:= L5 F 76 140 205 208 236 (fun u0 u1 u2 u3 u4 => p5904 u0 u1 h98 h101 u2 u3 u4)
    have v169:= L5 F 76 140 205 208 220 (fun u0 u1 u2 u3 u4 => p5905 u0 u1 h98 h101 u2 u3 u4)
    have v998:= L5 F 76 205 208 220 236 (fun u0 u1 u2 u3 u4 => p5906 u0 h98 h101 u1 u2 u3 u4)
    have v971:= L5 F 78 207 208 222 238 (fun u0 u1 u2 u3 u4 => p5951 u0 h99 h101 u1 u2 u3 u4)
    have v765:= L3 F 205 207 209 p5959
    have v778:= L3 F 207 209 225 p5966
    have v147:= L3 F 207 209 241 p5968
    have v168:= L3 F 201 205 209 p5973
    have v1162:= L3 F 205 209 225 p5976
    have v554:= L3 F 201 209 241 p5984
    have v26:= L3 F 209 225 241 p5987
    have v427:= L4 F 149 213 217 221 p6064
    have v144:= L5 F 84 148 213 220 244 (fun u0 u1 u2 u3 u4 => p6083 u0 u1 h98 h105 u2 u3 u4)
    have v47:= L5 F 84 148 213 216 244 (fun u0 u1 u2 u3 u4 => p6084 u0 u1 h98 h105 u2 u3 u4)
    have v22:= L5 F 84 148 213 216 220 (fun u0 u1 u2 u3 u4 => p6086 u0 u1 h98 h105 u2 u3 u4)
    have v56:= L5 F 84 213 216 220 244 (fun u0 u1 u2 u3 u4 => p6087 u0 h98 h105 u1 u2 u3 u4)
    have v82:= L4 F 213 217 221 225 p6089
    have v143:= L3 F 213 217 245 (fun u0 u1 u2 => p6090 u0 u1 u2 h124)
    have v130:= L4 F 213 221 245 253 p6091
    have v159:= L4 F 201 213 217 225 p6152
    have v16:= L3 F 213 217 225 (fun u0 u1 u2 => p6153 u0 u1 u2 h124)
    have v33:= L3 F 201 213 217 (fun u0 u1 u2 => p6156 u0 u1 u2 h124)
    have v46:= L3 F 89 213 217 (fun u0 u1 u2 => p6160 u0 u1 u2 h124)
    have v805:= L4 F 213 219 221 225 p6225
    have v217:= L4 F 213 219 221 253 p6231
    have v27:= L4 F 205 213 221 225 p6240
    have v72:= L4 F 213 221 225 253 p6241
    have v803:= L4 F 157 213 221 225 p6242
    have v135:= L4 F 93 213 221 225 p6243
    have v71:= L4 F 205 213 221 253 p6250
    have v306:= L4 F 93 205 213 221 p6252
    have v219:= L4 F 157 213 221 253 p6253
    have v507:= L4 F 93 213 221 253 p6254
    have v549:= L4 F 93 205 221 253 p6257
    have v961:= L4 F 215 223 225 255 p6274
    have v839:= L4 F 207 223 225 255 p6277
    have v1045:= L4 F 159 223 225 255 p6280
    have v810:= L4 F 95 223 225 255 p6281
    have v1082:= L4 F 161 221 223 225 p6314
    have v69:= L7 F 96 160 208 216 220 225 256 p6346
    have v92:= L7 F 96 160 208 216 222 225 256 p6347
    have v97:= L3 F 201 233 241 (fun u0 u1 u2 => p6516 u0 u1 u2 h124)
    have v517:= L4 F 205 237 241 253 p6598
    have v141:= L4 F 173 237 241 253 p6599
    have v886:= L4 F 109 205 237 241 p6602
    have v1089:= L5 F 108 172 204 237 252 (fun u0 u1 u2 u3 u4 => p6615 u0 u1 u2 h114 h117 u3 u4)
    have v327:= L4 F 237 241 253 257 p6621
    have v76:= L4 F 207 239 241 255 p6631
    have v42:= L4 F 175 239 241 255 p6632
    have v1059:= L4 F 111 239 241 255 p6633
    have v84:= L7 F 112 176 208 232 236 241 256 p6700
    have v80:= L7 F 112 176 208 232 238 241 256 p6701
    have v326:= L7 F 112 176 208 232 236 238 241 p6703
    have v199:= L7 F 112 176 232 236 238 241 256 p6704
    have v34:= L3 F 213 245 253 (fun u0 u1 u2 => p6768 u0 u1 h124 u2)
    have v139:= L3 F 181 213 245 (fun u0 u1 u2 => p6774 u0 u1 u2 h124)
    have v57:= L3 F 117 213 245 (fun u0 u1 u2 => p6775 u0 u1 u2 h124)
    have v112:= L3 F 183 247 255 (fun u0 u1 u2 => p6802 u0 u1 h124 u2)
    have v477:= L2 F 245 257 (fun u0 u1 => p6855 h92 u0 h124 u1)
    have v83:= L2 F 233 245 (fun u0 u1 => p6858 h92 u0 u1 h124)
    have v475:= L2 F 217 257 (fun u0 u1 => p6866 h92 u0 h124 u1)
    have v105:= L2 F 217 233 (fun u0 u1 => p6869 h92 u0 u1 h124)
    have v1138:= L6 F 120 216 232 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6878 u0 u1 u2 u3 u4 h124 u5)
    have v1073:= L4 F 123 187 251 255 p6904
    have v198:= L4 F 221 237 251 253 p6932
    have v382:= L4 F 125 221 245 253 p6952
    have v1043:= L4 F 191 223 239 255 p6996
    have v1076:= L7 F 126 190 222 246 250 255 256 p7003
    have v197:= L7 F 126 190 238 246 250 255 256 p7004
    have v1178:= L4 F 225 241 255 257 p7016
    have v161:= L3 F 225 241 257 (fun u0 u1 u2 => p7032 u0 u1 h124 u2)
    have v68:= L3 F 129 241 257 (fun u0 u1 u2 => p7034 u0 u1 h124 u2)
    have v10:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
    have v18:= L2 F 44 172 (fun u0 u1 => p17240 u0 u1 h97)
    have v14:= L2 F 46 174 (fun u0 u1 => p17255 u0 u1 h97)
    have v9:= L2 F 52 180 (fun u0 u1 => p17269 u0 u1 h97)
    have v1:= L2 F 54 182 (fun u0 u1 => p17282 u0 u1 h97)
    have v36:= L2 F 64 192 (fun u0 u1 => p17294 u0 u1 h97)
    have v8:= L2 F 72 200 (fun u0 u1 => p17306 u0 h97 u1)
    have v5:= L2 F 76 204 (fun u0 u1 => p17308 u0 h97 u1)
    have v28:= L2 F 78 206 (fun u0 u1 => p17310 u0 h97 u1)
    have v0:= L2 F 84 212 (fun u0 u1 => p17312 u0 h97 u1)
    have v3:= L2 F 96 224 (fun u0 u1 => p17316 u0 h97 u1)
    have v6:= L2 F 112 240 (fun u0 u1 => p17318 u0 h97 u1)
    have v4:= L2 F 124 252 (fun u0 u1 => p17322 u0 h97 u1)
    have v35:= L2 F 126 254 (fun u0 u1 => p17324 u0 h97 u1)
    have v547:= L4 F 76 84 204 212 p17335
    have v305:= L4 F 76 124 204 252 p17340
    have v166:= R v155 v87 70
    have v85:= R v22 (R v56 v1036 122) 74
    have v101:= R (R v40 v41 6) v786 40
    have v162:= R (R v40 v49 7) v351 24
    have v95:= R v37 v90 11
    have v38:= R (R (R (R v305 v306 102) (R (R (R (R v547 v118 38) v549 102) v551 42) v507 106) 126) v118 38) v311 62
    have v174:= R v6 (R (R v50 v185 40) v187 55) 56
    have v11:= R (R v9 v362 26) v364 90
    have v167:= R v748 v11 10
    have v45:= R v0 (R (R v22 v167 74) v85 90) 106
    have v62:= R v12 v88 44
    have v149:= R v5 (R v169 v1162 104) 102
    have v108:= R v502 (R v99 v501 104) 68
    have v117:= R (R (R (R v5 (R v18 (R v166 v765 104) 86) 102) v64 118) v63 22) v24 38
    have v160:= R (R v5 v884 38) v886 102
    have v77:= R v8 v108 100
    have v171:= R (R v971 v147 104) v76 119
    have v109:= R (R (R (R (R (R v8 v99 100) (R (R (R v6 (R v8 v97 100) 120) v70 36) v23 56) 116) v70 36) v207 104) (R v8 v33 100) 108) v70 36
    have v2:= R (R (R v8 (R v3 (R v0 (R (R (R (R v47 (R v116 v11 10) 74) (R v3 (R v8 (R (R v8 (R v108 v83 116) 100) v159 108) 100) 112) 122) v90 11) v159 108) 106) 112) 100) (R v95 v96 44) 36) (R v95 v140 44) 48
    have v128:= R v35 (R v28 v171 103) 127
    have v122:= R (R v77 v119 116) v78 36
    have v54:= R v0 (R (R v56 v72 110) v34 122) 106
    have v44:= R v0 (R v47 (R v56 (R v167 v1128 78) 110) 74) 106
    have v148:= R (R (R (R v18 (R v5 (R v149 v87 70) 102) 86) v24 38) v63 22) (R (R (R v4 (R v5 v24 38) 62) v27 102) v72 126) 110
    have v100:= R (R (R v80 (R v326 v327 118) 128) (R v28 v76 103) 119) (R v84 (R v80 (R (R (R (R v5 (R v18 (R v14 (R (R v101 v968 24) v49 7) 23) 22) 38) v42 87) v141 86) v517 102) 119) 118) 39
    have v173:= R (R v1 v17 91) v2 27
    have v113:= R v1 v19 91
    have v123:= R v10 v20 84
    have v124:= R v123 v122 20
    have v98:= R v14 (R v10 (R v345 v346 19) 20) 23
    have v13:= R v36 v17 96
    have v145:= R v39 v124 52
    have v89:= R v6 (R (R v0 (R v22 (R v45 (R (R v149 (R (R v9 (R (R v1 (R (R v4 (R (R v13 (R v4 (R v6 (R (R (R (R v145 (R (R v21 v17 96) v532 160) 184) v32 30) v15 24) v107 40) 56) 62) 32) v148 54) 62) v54 126) 91) v2 27) 26) v85 90) 38) v150 70) 78) 74) 106) (R (R v1 (R v13 (R v6 (R (R v1 (R (R (R v6 (R v0 (R (R v5 (R (R (R v4 (R v9 (R v44 (R v6 (R (R (R (R v5 (R (R (R (R (R (R (R v48 v380 58) v382 126) v384 46) v24 54) v32 30) (R v39 v170 184) 190) v24 54) 38) v27 102) v15 24) v114 64) 56) 122) 26) 62) v72 126) v107 40) 38) v27 102) 106) 56) (R v113 v2 27) 90) v124 52) 91) v2 27) 56) 32) 91) v2 27) 110) 56
    have v67:= R v3 (R v31 (R v937 v938 47) 44) 48
    have v156:= R v3 (R (R v6 (R (R (R v50 (R v39 (R (R (R (R (R (R v5 (R v35 (R v18 (R v28 (R (R v155 (R (R (R (R (R v14 (R (R (R v10 (R v86 (R v133 v151 19) 83) 20) v152 95) (R v3 (R v6 (R (R v31 (R (R v50 (R (R (R (R v35 (R v14 (R (R v86 v1176 83) v152 95) 87) 127) v153 23) v154 119) v174 63) 55) v66 184) 176) v15 24) 56) 48) 84) 87) v605 88) v146 71) v153 23) v154 119) 104) v87 70) 39) 86) 127) 102) v117 103) v63 22) (R v6 (R (R v39 (R v1097 v1098 55) 64) (R (R v28 v117 103) v174 39) 54) 56) 63) v64 118) v24 38) 54) 55) v23 40) v15 24) 56) v88 44) 48
    have v94:= R v44 v19 90
    have v165:= R (R v1 v13 91) v2 27
    have v175:= R (R v1 (R v13 (R (R (R v4 (R v3 v54 112) 126) v73 48) v114 62) 32) 91) v2 27
    have v61:= R v6 (R (R (R v1 (R v13 (R v6 (R (R v0 (R v56 (R (R v4 (R (R v22 (R v45 (R (R (R (R (R v9 (R (R v3 (R (R (R v1 (R (R (R v145 (R v4 (R (R v48 (R (R v5 (R v169 (R (R v8 v62 36) v168 100) 104) 102) v824 38) 46) v170 190) 62) 184) v32 30) v15 24) 91) v2 27) v23 40) 48) v89 112) 26) v85 90) v57 58) v11 10) v150 70) 78) 74) (R (R (R v5 (R v995 (R v998 v176 104) 70) 102) v64 118) v24 38) 54) 62) v34 126) 122) 106) (R v165 (R v6 (R (R v6 (R (R (R v3 (R (R v0 (R (R v67 (R (R v39 (R (R v8 (R (R v4 (R (R v47 (R (R v12 (R v116 v290 11) 44) v11 10) 74) v34 122) 126) (R (R (R (R v5 (R v18 (R v166 v168 104) 86) 102) v63 22) v64 118) v24 38) 62) 100) (R (R v1 (R (R v6 (R v3 (R (R v0 (R (R v67 (R (R (R (R v4 (R v94 v34 122) 126) v156 62) v58 148) v66 184) 176) v38 46) 106) v23 40) 48) 56) v89 112) 91) v2 27) 36) 54) v66 184) 176) v38 46) 106) v23 40) 48) v89 112) v15 24) 56) (R (R v10 (R (R v1 v20 91) v2 27) 84) v122 20) 52) 56) 32) 110) 56) 32) 91) v2 27) v175 64) 56
    have v115:= R v144 (R v12 v11 10) 74
    have v7:= R v0 (R v61 (R (R v3 v16 112) (R (R v61 (R v0 (R (R (R v144 (R (R v12 v46 44) v11 10) 74) (R (R v1 (R v13 (R (R v1 (R v61 (R v0 (R (R v8 (R v6 (R (R v6 (R (R v0 (R v61 (R (R (R v3 (R (R (R v31 (R (R (R (R (R (R v8 (R (R v1 (R v125 (R v1008 (R (R v39 (R (R v50 (R (R v4 (R (R v5 (R (R (R v40 (R v91 (R (R (R (R (R v37 (R v164 (R (R v976 v977 23) v979 15) 31) 11) v29 160) v984 71) v17 96) v987 135) 129) 7) v992 2) v994 6) 38) v71 102) 126) v1002 3) 55) v156 62) 54) (R v8 (R v125 v81 35) 36) 39) 34) 35) 91) v2 27) 36) v33 100) v55 136) v58 148) v120 164) v66 184) 176) v38 46) v23 40) 48) v16 112) v46 44) 108) 106) v15 24) 56) (R v123 v78 20) 52) 56) 36) v33 100) 106) 108) 91) v2 27) 32) 91) v2 27) 110) v143 122) 106) 108) (R v6 (R (R v1 (R v13 v73 32) 91) v2 27) 56) 64) 48) 108) 106
    have v30:= R v8 (R v77 v97 116) 100
    have v59:= R v7 (R v0 (R (R v30 (R (R v4 (R (R (R (R (R v1 (R (R v36 (R (R (R v44 (R (R v4 (R v36 (R (R (R v9 (R (R v21 (R v48 v158 190) 160) v32 30) 26) v57 58) v139 90) 32) 62) (R (R v22 (R v45 (R (R (R v69 v62 48) v177 80) v11 10) 78) 74) v135 110) 46) 122) v19 90) v15 24) 32) v173 96) 91) v2 27) v26 104) v161 128) v148 54) 62) v54 126) 36) v16 108) 106) 120
    have v132:= R v10 v355 20
    have v134:= R (R v21 (R (R v132 v20 84) v131 18) 30) v17 96
    have v142:= R v0 (R (R v3 (R (R (R (R (R v0 (R v3 (R (R (R v67 (R (R v7 (R v30 (R (R (R v12 (R (R v47 (R (R (R v9 (R v4 (R (R v21 v173 96) v32 30) 62) 26) v130 126) v139 90) 122) v11 74) 10) v15 24) v88 44) 36) 120) v29 160) 176) v23 40) v38 46) 48) 106) v59 112) (R (R v31 (R (R (R (R (R (R v1 (R v12 (R v37 (R (R v9 (R (R (R v10 (R v132 (R v21 (R v133 (R (R (R (R v846 (R v91 v845 129) 138) v622 3) v630 14) v409 2) 19) 30) 18) 20) v415 96) v417 84) 90) v134 26) 11) 10) 91) v2 27) v15 24) v427 74) v29 160) v58 148) 176) v136 44) 108) v23 40) v38 46) 48) v59 112) 106
    have v79:= R v3 (R (R v0 (R v115 v143 122) 106) v136 44) 48
    have v127:= R (R v165 (R (R (R (R (R (R v3 (R v0 (R v22 (R (R v12 v140 44) v11 10) 74) 106) 48) v59 112) v142 110) v79 108) v142 110) v59 112) 32) (R (R v1 (R v0 (R (R v10 (R (R (R v8 (R v77 v33 108) 100) v119 116) v78 36) 20) v20 84) 106) 91) v2 27) 52
    have v126:= R v10 (R v9 (R v830 v831 18) 26) 20
    have v137:= R v7 (R v0 (R (R v30 v96 36) v46 108) 106) 120
    have v51:= R (R v3 v38 48) v135 112
    have v65:= R v0 (R (R (R (R (R v1 (R (R (R v36 (R (R v10 (R (R (R v9 (R v0 (R (R (R v1 (R (R v36 (R (R v10 (R (R (R v9 (R (R v7 (R v0 (R v44 (R (R (R (R v4 (R (R v21 (R (R (R v67 (R (R (R v5 (R v4 (R v48 (R (R (R v18 (R v84 v52 88) 86) v160 118) (R (R v48 v671 30) v157 54) 22) 54) 62) 38) v27 102) v26 104) 112) v158 190) v29 176) 160) v32 30) 62) v83 116) v57 58) v130 126) 122) 106) 120) v127 56) 26) v19 90) v43 24) 20) v20 84) 32) v17 96) 91) v2 27) (R (R (R (R v3 (R v31 (R v8 (R v35 (R (R (R v21 (R v164 (R v37 (R v12 (R (R v12 (R v37 (R (R v91 v163 3) v772 2) 11) 10) (R (R (R (R v134 (R (R v741 (R v14 (R (R v1173 v151 83) v739 51) 87) 19) v744 147) 52) v163 3) v747 23) v131 18) 129) 10) 11) 31) 30) v58 148) v29 160) 63) 36) 176) 48) (R (R v1 (R (R v36 (R (R v10 (R (R v7 (R (R v9 (R (R (R v0 (R (R (R v3 (R v31 (R (R (R (R v21 (R v18 (R (R (R (R v4 (R v100 (R (R v974 v176 70) v141 118) 104) 126) v52 88) v589 94) v32 62) 86) 30) (R (R v21 v103 30) v280 24) 22) v55 136) v29 160) 176) 48) v105 116) v82 112) 106) v127 56) v126 82) 26) v19 90) 120) v43 24) 20) v20 84) 32) v17 96) 91) v2 27) 127) v33 100) v82 112) 108) 106) 26) v19 90) v43 24) 20) v20 84) 32) v17 96) v137 44) 91) v2 27) (R (R v1 (R (R (R v44 v475 108) v477 122) v19 90) 91) v2 27) 128) (R v7 (R v0 (R (R v3 (R (R (R v30 (R v5 v472 38) 36) v27 102) v82 108) 112) v109 48) 106) 120) 40) v51 46) 106
    have v60:= R v0 (R v54 v16 108) 106
    have v25:= R (R v7 (R (R (R v0 (R (R v7 (R (R v0 (R v22 (R v30 (R v45 (R (R (R (R v7 (R v0 (R v3 (R (R v69 v16 108) v26 104) 112) 106) 120) v62 48) v595 80) v11 10) 78) 36) 74) 106) v65 110) 120) (R v79 v16 112) 108) 106) v65 110) (R (R (R v7 (R (R v3 (R v0 (R v22 (R v30 (R v62 v11 10) 36) 74) 106) 48) v65 110) 120) v79 108) v161 112) 128) 120) v65 110
    have v93:= R v28 (R v171 v839 111) 103
    have v111:= R v25 (R v7 (R (R v0 (R (R (R v4 (R (R (R v7 (R (R v69 (R v45 v177 78) 80) v26 104) 120) (R v25 (R (R v4 (R (R (R (R v0 (R (R v7 (R v30 (R v93 (R (R (R (R (R v1 (R (R (R (R v5 (R (R v1138 (R (R (R (R v10 (R v9 (R (R (R (R v10 (R v0 (R (R v5 (R (R (R (R v4 (R v7 (R v93 (R (R (R v1 (R v80 (R v84 (R (R (R v14 (R (R v1089 (R (R v7 (R v93 (R (R v14 (R (R (R (R (R (R v1 (R v92 (R (R (R (R (R (R v1038 (R v75 (R v736 (R (R (R (R v162 (R (R v178 v41 22) v724 70) 6) v729 85) v731 94) v734 136) 89) 93) 167) (R v913 v914 11) 75) v1043 95) v1045 79) (R v3 (R (R v35 v810 127) (R v3 (R (R (R v92 (R v28 v778 103) 104) v781 39) v783 111) 112) 63) 112) 47) (R (R (R v92 v961 111) v1178 128) v26 104) 107) 111) 91) v2 27) v26 104) v76 103) v1059 55) v49 7) 23) v42 87) 39) 120) (R (R (R (R v75 (R (R v1076 (R (R (R (R v1068 (R v178 (R (R v162 v41 6) v1066 136) 22) 190) v1071 85) v1073 61) v1075 94) 125) v1079 95) 93) v1082 111) v1084 79) v1086 70) 80) 86) v98 83) 23) v160 54) v42 87) 118) 119) 91) v2 27) v26 104) 39) 120) 62) v51 46) v803 78) v805 109) 38) v27 102) 106) 20) (R (R (R v14 (R v18 (R (R (R (R (R v40 (R v826 v827 150) 136) v102 18) v157 54) v41 6) v49 7) 22) 23) v52 86) v104 87) 88) v43 24) v126 82) 26) 20) v57 58) v19 90) v20 84) 122) (R v0 (R (R (R v12 (R (R v47 v83 122) v11 74) 10) v137 44) v16 108) 106) 116) 38) v27 102) v68 128) v112 123) 91) v2 27) v175 56) v1157 40) v81 35) 39) 36) 120) v16 108) 106) v53 48) v172 63) v1168 30) 62) v60 126) 64) 110) v53 48) 62) v16 108) v60 126) 106) v68 128) 120) 64
    have v110:= R (R v1 v94 91) v2 27
    have v138:= R (R v1 (R v13 (R (R v35 (R v25 (R (R (R v3 (R v4 v60 126) 112) v172 62) v74 48) 64) 63) (R (R v1 (R v13 (R (R v3 (R v0 (R v25 (R (R v4 (R (R v110 (R (R v115 (R v0 (R (R v1 (R (R v25 (R (R v3 (R (R v4 (R (R v110 (R (R v8 (R (R (R (R (R v7 (R (R (R (R (R v3 (R v31 (R v121 (R (R (R v128 v106 111) v129 39) v74 63) 47) 64) 48) (R v5 (R (R (R (R (R (R (R (R v10 (R v9 (R (R (R v0 (R (R v5 (R (R (R (R v3 (R v7 (R (R v1 (R v100 (R (R (R (R (R (R (R v28 (R (R (R v121 (R (R (R (R v40 (R v318 (R v316 v317 37) 34) 6) v323 167) v120 164) v55 136) 176) (R (R v14 (R (R v86 (R (R v75 v287 93) v289 79) 95) v42 119) 87) v49 23) 7) v81 35) 39) v147 103) v554 100) v146 71) v559 44) (R (R (R v128 v129 39) v1053 63) v106 111) 47) (R (R v98 (R (R v199 (R v197 v198 125) 118) v42 119) 87) v184 95) 83) 104) 91) v2 27) 120) 48) v51 46) v217 109) v219 78) 38) v71 102) 106) (R (R (R v14 (R v18 (R (R (R (R v101 (R v225 (R v223 v224 21) 31) 7) v102 18) v41 6) v103 30) 22) 23) v52 86) v104 87) 88) v43 24) 26) 20) v105 116) v19 90) v20 84) v17 96) v304 150) v55 136) v29 160) 38) 176) v71 102) v51 46) v68 128) 120) v109 40) v73 56) v74 63) v46 44) 36) v33 100) 108) v34 122) 126) v53 62) 48) v111 112) 64) v112 123) 91) v2 27) 106) 110) v46 44) 108) v34 122) 126) v53 62) 64) 106) 48) v111 112) 32) 91) v2 27) 127) 32) 91) v2 27
    exact finish (R (R v138 (R v25 (R (R v1 (R (R v3 (R v13 v975 32) 48) (R v25 (R v138 (R (R v1 (R (R v4 (R v13 v455 32) 62) v60 126) 91) v2 27) 60) 64) 112) 91) v2 27) 64) 60) (R (R v37 (R v12 (R (R (R v9 v113 90) v897 26) v90 27) 10) 11) v902 44) 42)
  have p603192 : (¬f 4 → f 12 → f 27 → ¬f 32 → f 42 → f 43 → ¬f 44 → f 56 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 120 → ¬f 126 → f 127 → ¬f 128 → False):= by
    intro h4 h12 h27 h32 h42 h43 h44 h56 h64 h76 h80 h88 h92 h96 h97 h112 h120 h126 h127 h128
    have h11 : ¬f 11:= fun tmp => p588 tmp h12 h27 h43
    have h66 : ¬f 66:= fun tmp => p4135 tmp h97
    have h67 : ¬f 67:= fun tmp => p4145 tmp h97
    have h94 : f 94:= Classical.byContradiction (fun tmp => p5618 h32 h80 h88 h92 tmp h96 h128)
    have h95 : f 95:= Classical.byContradiction (fun tmp => p5619 h32 h80 h88 h92 tmp h96 h128)
    have h98 : ¬f 98:= fun tmp => p5637 h97 tmp
    have h99 : ¬f 99:= fun tmp => p5647 h97 tmp
    have h101 : ¬f 101:= fun tmp => p5653 h97 tmp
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
    have h62 : f 62:= Classical.byContradiction (fun tmp => p17322 tmp h97 h126)
    have h261 : (4 ∉ w):= Classical.byContradiction (fun tmp => p18085 h5 h69 tmp)
    have h265 : (8 ∉ w):= Classical.byContradiction (fun tmp => p18127 h9 h73 tmp)
    have h273 : (16 ∉ w):= Classical.byContradiction (fun tmp => p18211 h17 h81 tmp)
    have h980 : ¬c 32 10:= fun tmp => p18715 tmp
    have h54 : ¬f 54:= fun tmp => p3360 tmp h56 h62 h64
    have h60 : ¬f 60:= fun tmp => p4063 h56 tmp h62 h64
    have h48 : ¬f 48:= fun tmp => p4067 tmp h56 h62 h64
    have h93 : ¬f 93:= fun tmp => p5454 tmp h94 h95
    have h91 : ¬f 91:= fun tmp => p5547 tmp h95 h96 h127
    have h87 : ¬f 87:= fun tmp => p5550 tmp h95 h96 h127
    have h79 : ¬f 79:= fun tmp => p5552 tmp h95 h96 h127
    have h31 : ¬f 31:= fun tmp => p5554 tmp h95 h96 h127
    have h23 : f 23:= Classical.byContradiction (fun tmp => p17255 tmp h87 h97)
    have h124 : f 124:= Classical.byContradiction (fun tmp => p17320 h60 h97 tmp)
    have h970 : ¬c 31 10:= fun tmp => p18713 tmp h980
    have h24 : ¬f 24:= fun tmp => p1339 h23 tmp h56
    have h960 : ¬c 30 10:= fun tmp => p18692 tmp h970
    have h950 : ¬c 29 10:= fun tmp => p18671 tmp h960
    have h940 : ¬c 28 10:= fun tmp => p18650 tmp h950
    have h930 : ¬c 27 10:= fun tmp => p18629 tmp h940
    let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
    have v56:= L3 F 4 6 258 (fun u0 u1 u2 => p50 u0 u1 h5 h9 h17 h33 u2)
    have v230:= L3 F 5 13 77 p316
    have v31:= L3 F 13 45 77 p321
    have v17:= L2 F 15 79 (fun u0 u1 => p365 u0 h23 u1)
    have v39:= L2 F 15 33 p419
    have v38:= L2 F 13 33 p429
    have v7:= L2 F 33 81 p441
    have v160:= L5 F 12 14 32 80 272 (fun u0 u1 u2 u3 u4 => p449 h4 u0 u1 u2 h24 u3 u4)
    have v75:= L2 F 81 209 p455
    have v78:= L2 F 21 53 (fun u0 u1 => p542 u0 h12 u1 h42)
    have v183:= L3 F 32 56 280 (fun u0 u1 u2 => p669 h4 h11 h12 u0 u1 h44 h76 u2)
    have v354:= L3 F 20 56 280 (fun u0 u1 u2 => p670 h4 u0 h11 h12 u1 h44 h76 u2)
    have v328:= L2 F 29 31 p690
    have v330:= L2 F 29 59 p699
    have v326:= L2 F 31 59 p709
    have v13:= L2 F 39 41 (fun u0 u1 => p1035 u0 u1 h23 h27)
    have v59:= L2 F 7 39 (fun u0 u1 => p1055 u0 u1 h23 h27)
    have v399:= L2 F 39 103 (fun u0 u1 => p1056 u0 h23 h27 u1)
    have v118:= L2 F 39 167 (fun u0 u1 => p1057 u0 h23 h27 u1)
    have v43:= L6 F 38 41 56 104 168 296 (fun u0 u1 u2 u3 u4 u5 => p1127 h4 u0 u1 h24 u2 u3 u4 u5)
    have v9:= L4 F 14 38 110 302 (fun u0 u1 u2 u3 => p1304 u0 u1 h23 h24 h31 u2 h87 u3)
    have v414:= L4 F 14 42 110 302 (fun u0 u1 u2 u3 => p1305 u0 u1 h23 h24 h31 u2 h87 u3)
    have v60:= L2 F 297 303 p1325
    have v168:= L4 F 38 56 118 310 (fun u0 u1 u2 u3 => p1543 h11 u0 h27 u1 h31 u2 h91 u3)
    have v245:= L2 F 281 311 p1560
    have v70:= L2 F 53 57 (fun u0 u1 => p1570 h12 u0 h27 u1)
    have v27:= L2 F 41 57 (fun u0 u1 => p1577 h12 u0 h27 u1)
    have v4:= L3 F 69 73 77 (fun u0 u1 u2 => p1953 u0 u1 u2 h42)
    have v403:= L3 F 69 77 101 (fun u0 u1 u2 => p1963 u0 u1 h42 u2)
    have v405:= L3 F 5 69 77 (fun u0 u1 u2 => p1964 u0 u1 u2 h42)
    have v16:= L3 F 71 73 79 (fun u0 u1 u2 => p2011 u0 u1 u2 h43)
    have v162:= L6 F 6 71 72 78 102 326 (fun u0 u1 u2 u3 u4 u5 => p2044 u0 h33 u1 u2 u3 u4 h99 u5)
    have v152:= L2 F 259 327 p2058
    have v28:= L6 F 68 73 80 104 200 328 (fun u0 u1 u2 u3 u4 u5 => p2110 h4 u0 u1 u2 h44 u3 u4 u5)
    have v55:= L6 F 70 73 80 104 200 328 (fun u0 u1 u2 u3 u4 u5 => p2111 h4 u0 u1 u2 h44 u3 u4 u5)
    have v446:= L6 F 68 70 73 80 200 328 (fun u0 u1 u2 u3 u4 u5 => p2114 h4 u0 u1 u2 u3 h44 u4 u5)
    have v286:= L2 F 281 329 p2128
    have v3:= L7 F 12 68 77 80 92 204 332 (fun u0 u1 u2 u3 u4 u5 u6 => p2245 u0 u1 u2 u3 u4 h54 u5 u6)
    have v406:= L7 F 12 74 77 80 92 204 332 (fun u0 u1 u2 u3 u4 u5 u6 => p2247 u0 u1 u2 u3 u4 h54 u5 u6)
    have v161:= L2 F 273 333 p2261
    have v64:= L2 F 281 333 p2263
    have v18:= L2 F 329 333 p2275
    have v352:= L8 F 14 70 79 80 94 110 206 334 p2312
    have v476:= L2 F 281 335 p2329
    have v210:= L3 F 73 79 81 p2350
    have v528:= L2 F 79 81 (fun u0 u1 => p2355 u0 u1 h56)
    have v526:= L2 F 77 81 (fun u0 u1 => p2365 u0 u1 h56)
    have v459:= L2 F 83 115 (fun u0 u1 => p2409 u0 h42 h43 u1)
    have v343:= L6 F 20 68 92 116 212 340 (fun u0 u1 u2 u3 u4 u5 => p2514 u0 u1 h42 h44 u2 u3 u4 u5)
    have v242:= L2 F 281 341 p2532
    have v456:= L5 F 70 82 118 214 342 (fun u0 u1 u2 u3 u4 => p2584 h11 u0 u1 h43 h44 u2 u3 u4)
    have v351:= L2 F 77 93 (fun u0 u1 => p2777 u0 h42 u1 h62)
    have v349:= L2 F 93 221 (fun u0 u1 => p2781 h42 u0 h62 u1)
    have v116:= L2 F 101 103 p2957
    have v114:= L2 F 101 107 p2961
    have v112:= L2 F 101 115 p2964
    have v367:= L2 F 103 107 p2971
    have v469:= L2 F 103 115 p2974
    have v365:= L2 F 107 115 p2980
    have v136:= L5 F 100 102 106 114 354 (fun u0 u1 u2 u3 u4 => p2994 h17 h33 u0 u1 u2 u3 u4)
    have v340:= L2 F 259 355 p3005
    have v51:= L3 F 41 73 105 (fun u0 u1 u2 => p3202 u0 u1 u2 h56)
    have v395:= L3 F 73 105 233 (fun u0 u1 u2 => p3203 u0 u1 h56 u2)
    have v125:= L3 F 41 105 233 (fun u0 u1 u2 => p3204 u0 u1 h56 u2)
    have v397:= L3 F 43 75 107 p3272
    have v15:= L2 F 79 111 (fun u0 u1 => p3401 h23 u0 u1 h56)
    have v296:= L2 F 111 239 (fun u0 u1 => p3403 h23 u0 h56 u1)
    have v14:= L4 F 80 104 110 368 (fun u0 u1 u2 u3 => p3499 h24 u0 u1 h54 u2 h56 h120 u3)
    have v284:= L2 F 281 369 p3509
    have v82:= L2 F 303 369 p3515
    have v537:= L2 F 329 369 p3521
    have v413:= L2 F 333 369 p3522
    have v410:= L2 F 343 369 p3525
    have v68:= L2 F 53 117 (fun u0 u1 => p3635 u0 h42 u1 h62)
    have v457:= L2 F 115 119 (fun u0 u1 => p3702 h27 h43 u0 u1)
    have v165:= L2 F 119 247 (fun u0 u1 => p3714 h27 h43 u0 u1)
    have v276:= L3 F 137 169 201 p4310
    have v204:= L3 F 141 173 205 p4404
    have v427:= L2 F 137 143 p4486
    have v512:= L2 F 143 209 p4492
    have v206:= L2 F 141 209 p4502
    have v58:= L2 F 137 209 p4508
    have v30:= L2 F 156 218 (fun u0 u1 => p4757 h69 h73 u0 h79 h93 u1)
    have v172:= L2 F 157 221 (fun u0 u1 => p4776 u0 h94 u1)
    have v117:= L2 F 38 167 (fun u0 u1 => p5032 u0 h67 h81 u1 h87 h91 h115)
    have v214:= L5 F 40 136 166 169 232 (fun u0 u1 u2 u3 u4 => p5081 u0 u1 u2 u3 h88 h92 u4)
    have v464:= L5 F 40 164 166 169 232 (fun u0 u1 u2 u3 u4 => p5084 u0 u1 u2 u3 h88 h92 u4)
    have v463:= L3 F 165 181 245 (fun u0 u1 u2 => p5345 u0 u1 h94 u2)
    have v66:= L2 F 173 181 (fun u0 u1 => p5512 u0 u1 h94 h96)
    have v440:= L2 F 157 181 (fun u0 u1 => p5513 u0 u1 h94 h96)
    have v228:= L2 F 157 173 (fun u0 u1 => p5516 u0 u1 h94 h96)
    have v519:= L4 F 73 201 217 233 p5805
    have v517:= L4 F 73 137 201 217 p5806
    have v158:= L5 F 72 136 201 216 232 (fun u0 u1 u2 u3 u4 => p5810 u0 u1 h98 h99 u2 u3 u4)
    have v157:= L5 F 72 201 208 216 232 (fun u0 u1 u2 u3 u4 => p5813 u0 h98 h99 u1 u2 u3 u4)
    have v271:= L5 F 136 201 208 216 232 (fun u0 u1 u2 u3 u4 => p5814 u0 h98 h99 u1 u2 u3 u4)
    have v543:= L5 F 76 140 205 208 220 (fun u0 u1 u2 u3 u4 => p5905 u0 u1 h98 h101 u2 u3 u4)
    have v201:= L5 F 76 205 208 220 236 (fun u0 u1 u2 u3 u4 => p5906 u0 h98 h101 u1 u2 u3 u4)
    have v511:= L5 F 78 142 207 222 238 (fun u0 u1 u2 u3 u4 => p5946 u0 u1 h99 h101 u2 u3 u4)
    have v429:= L5 F 78 142 207 208 222 (fun u0 u1 u2 u3 u4 => p5950 u0 u1 h99 h101 u2 u3 u4)
    have v513:= L5 F 78 207 208 222 238 (fun u0 u1 u2 u3 u4 => p5951 u0 h99 h101 u1 u2 u3 u4)
    have v62:= L2 F 207 209 (fun u0 u1 => p5966 u0 u1 h112)
    have v23:= L2 F 205 209 (fun u0 u1 => p5976 u0 u1 h112)
    have v71:= L2 F 201 209 (fun u0 u1 => p5982 u0 u1 h112)
    have v387:= L3 F 201 215 217 (fun u0 u1 u2 => p6142 u0 u1 u2 h112)
    have v67:= L2 F 213 217 (fun u0 u1 => p6153 u0 u1 h112 h124)
    have v22:= L2 F 201 217 (fun u0 u1 => p6162 u0 u1 h112 h124)
    have v170:= L3 F 219 221 223 p6183
    have v338:= L3 F 205 219 221 (fun u0 u1 u2 => p6226 u0 u1 u2 h112)
    have v336:= L3 F 157 205 221 (fun u0 u1 u2 => p6245 u0 u1 u2 h112)
    have v32:= L2 F 219 223 (fun u0 u1 => p6270 u0 u1 h112 h127)
    have v10:= L2 F 207 223 (fun u0 u1 => p6277 u0 u1 h112 h127)
    have v483:= L2 F 95 223 (fun u0 u1 => p6281 u0 u1 h112 h127)
    have v174:= L3 F 208 216 220 (fun u0 u1 u2 => p6346 h48 h80 u0 u1 u2 h112 h128)
    have v61:= L3 F 208 216 222 (fun u0 u1 u2 => p6347 h48 h80 u0 u1 u2 h112 h128)
    have v452:= L3 F 208 220 222 (fun u0 u1 u2 => p6348 h48 h80 u0 u1 u2 h112 h128)
    have v273:= L3 F 169 201 233 (fun u0 u1 u2 => p6522 u0 u1 u2 h124)
    have v393:= L3 F 105 201 233 (fun u0 u1 u2 => p6523 u0 u1 u2 h124)
    have v202:= L2 F 172 237 (fun u0 u1 => p6618 h54 u0 h114 h117 u1 h120 h126)
    have v432:= L3 F 111 207 239 (fun u0 u1 u2 => p6654 u0 u1 u2 h127)
    have v156:= L4 F 116 180 212 245 (fun u0 u1 u2 u3 => p6788 u0 u1 u2 h114 h121 u3 h126)
    have v164:= L3 F 216 232 246 (fun u0 u1 u2 => p6874 h60 h92 u0 u1 u2 h124 h128)
    have v57:= L3 F 232 244 246 (fun u0 u1 u2 => p6877 h60 h92 u0 u1 u2 h124 h128)
    have v461:= L2 F 239 247 (fun u0 u1 => p6991 h95 u0 u1 h127)
    have v219:= L2 F 223 247 (fun u0 u1 => p6993 h95 u0 u1 h127)
    have v12:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
    have v33:= L2 F 44 172 (fun u0 u1 => p17240 u0 u1 h97)
    have v19:= L2 F 52 180 (fun u0 u1 => p17269 u0 u1 h97)
    have v0:= L2 F 72 200 (fun u0 u1 => p17306 u0 h97 u1)
    have v1:= L2 F 76 204 (fun u0 u1 => p17308 u0 h97 u1)
    have v8:= L2 F 78 206 (fun u0 u1 => p17310 u0 h97 u1)
    have v488:= L2 F 4 516 (fun u0 u1 => p18043 u0 h66 u1)
    have v489:= L2 F 517 1322 p18045
    have v492:= L2 F 6 518 (fun u0 u1 => p18064 u0 h67 u1)
    have v493:= L3 F 519 1323 1344 p18068
    have v490:= L2 F 1345 1366 (fun u0 u1 => p18091 h261 u0 u1)
    have v491:= L2 F 1367 1386 p18111
    have v504:= L2 F 1387 1408 (fun u0 u1 => p18135 h265 u0 u1)
    have v506:= L2 F 1409 1428 p18155
    have v48:= L3 F 28 156 540 p18169
    have v85:= L2 F 1429 1448 p18176
    have v42:= L3 F 541 1429 1450 p18179
    have v49:= L2 F 30 542 (fun u0 u1 => p18190 u0 h79 u1)
    have v87:= L2 F 1451 1470 p18199
    have v86:= L3 F 543 1449 1470 p18200
    have v339:= L3 F 543 1451 1472 p18202
    have v150:= L2 F 1471 1492 (fun u0 u1 => p18223 h273 u0 u1)
    have v88:= L2 F 1473 1494 (fun u0 u1 => p18225 h273 u0 u1)
    have v148:= L2 F 1493 1512 p18243
    have v89:= L2 F 1495 1514 p18245
    have v146:= L2 F 1513 1532 p18264
    have v90:= L2 F 1515 1534 p18266
    have v144:= L2 F 1533 1552 p18285
    have v91:= L2 F 1535 1554 p18287
    have v142:= L2 F 1553 1572 p18306
    have v92:= L2 F 1555 1574 p18308
    have v140:= L2 F 1573 1592 p18327
    have v93:= L2 F 1575 1594 p18329
    have v138:= L2 F 58 570 (fun u0 u1 => p18337 u0 h93 u1)
    have v325:= L2 F 1595 1614 p18350
    have v139:= L3 F 571 1593 1614 p18351
    have v94:= L2 F 1615 1634 p18371
    have v95:= L2 F 1635 1654 p18392
    have v97:= L2 F 1655 1674 p18413
    have v98:= L2 F 1675 1694 p18434
    have v99:= L2 F 1695 1714 p18455
    have v100:= L2 F 1715 1734 p18476
    have v102:= L2 F 1735 1754 p18497
    have v103:= L2 F 1755 1774 p18518
    have v260:= L2 F 1775 1794 p18539
    have v26:= L2 F 100 612 (fun u0 u1 => p18547 u0 h114 u1)
    have v53:= L2 F 1795 1814 p18560
    have v83:= L3 F 613 1795 1816 p18563
    have v25:= L2 F 102 614 (fun u0 u1 => p18568 u0 h115 u1)
    have v507:= L2 F 1817 1836 p18583
    have v106:= L3 F 615 1815 1836 p18584
    have v508:= L3 F 615 1817 1838 p18586
    have v24:= L2 F 106 618 (fun u0 u1 => p18589 u0 h117 u1)
    have v509:= L2 F 1839 1858 p18606
    have v44:= L3 F 619 1837 1858 p18607
    have v510:= L2 F 619 1839 (fun u0 u1 => p18609 u0 u1 h930)
    have v45:= L2 F 1859 1878 p18627
    have v47:= L2 F 114 626 (fun u0 u1 => p18631 u0 h121 u1)
    have v46:= L2 F 627 1879 (fun u0 u1 => p18651 u0 u1 h950)
    have v35:= R v174 (R v61 (R (R v30 v170 109) v172 78) 111) 110
    have v34:= R v30 v440 78
    have v80:= R v45 (R v47 v46 313) 939
    have v52:= R (R (R (R v25 (R v24 (R v47 (R v106 (R v44 (R v45 v46 939) 929) 918) 313) 309) 307) v112 57) v114 53) v116 51
    have v21:= R v117 v118 19
    have v37:= R v12 v214 84
    have v50:= R v0 (R v158 (R v157 v58 104) 68) 100
    have v36:= R v1 v3 38
    have v76:= R (R v50 v125 116) v51 36
    have v54:= R (R v513 (R v511 v512 71) 104) v10 111
    have v77:= R v150 (R v148 (R v146 (R v144 (R v142 (R v140 (R v138 v139 285) 796) 786) 776) 766) 756) 746
    have v74:= R v8 (R v54 v296 119) 103
    have v63:= R v8 v54 103
    have v2:= R (R v0 v393 100) v395 36
    have v79:= R (R (R (R v271 v71 104) v273 116) v276 68) v22 108
    have v11:= R v0 (R v50 v22 108) 100
    have v6:= R (R (R v1 (R (R v1 (R v543 v23 104) 102) (R (R (R v201 v202 118) v204 86) v206 104) 70) 102) v349 110) v351 38
    have v84:= R v83 v508 908
    have v65:= R v3 v31 6
    have v29:= R (R v354 v70 28) v78 10
    have v73:= R (R v35 v71 104) v22 108
    have v5:= R (R v452 (R (R v30 v336 78) v338 109) 110) v23 104
    have v40:= R (R v8 (R (R (R v12 (R (R v12 (R (R (R (R v43 (R v9 v60 151) 148) v13 19) v17 7) v27 28) 20) v76 52) 20) (R (R v35 (R (R (R v0 (R v1 (R (R (R (R v0 (R (R (R (R v37 (R v36 (R (R v28 v18 164) v76 52) 166) 20) v21 83) v75 40) v58 68) 36) (R v0 (R (R (R v28 (R v36 v18 166) 164) v2 52) v75 40) 36) 116) v6 46) v4 34) 38) 36) v23 102) v79 100) 104) v38 6) 84) v15 55) 39) (R (R v61 v62 104) v10 111) 103
    have v81:= R (R v11 v51 36) v2 116
    have v41:= R v40 (R (R (R v8 (R v63 (R (R (R (R v429 (R (R (R (R (R v14 (R (R v37 v81 20) v2 116) 52) (R v1 (R (R (R (R (R (R (R v3 (R v406 (R v9 (R v414 (R (R (R (R (R (R (R v0 (R (R (R v136 (R v56 v340 129) 177) (R (R (R v456 v457 59) v459 41) v387 107) 57) (R v162 (R v56 v152 129) 163) 35) 100) v397 53) v399 51) v59 3) v4 36) v403 50) v405 2) 21) 19) 37) 34) v410 171) v82 151) v413 166) v38 6) v39 7) v7 40) 38) 184) v6 46) v427 68) v5 102) 71) v432 55) v10 111) v62 104) 119) 103) v7 40) v21 83) 108
    have v20:= R (R (R v8 (R v1 (R v5 v10 111) 102) 103) v526 38) v528 39
    have v69:= R v11 (R (R (R (R (R (R v34 (R v33 (R (R (R v1 (R (R (R v65 (R (R v3 (R v160 v161 136) 166) (R (R (R v183 (R v63 (R (R v12 (R v464 (R (R v57 v461 123) v463 122) 82) 84) v27 20) 119) 28) v17 39) v64 140) 7) 166) v31 6) v4 34) 38) v5 102) v32 111) 22) 109) v66 86) (R (R (R v12 (R (R (R (R (R v43 v13 19) v27 28) (R (R (R v9 v74 55) (R (R v9 v15 55) v17 7) 39) v60 151) 148) v81 52) v13 19) 20) v39 7) (R (R v0 v79 100) (R v41 (R (R v40 (R (R (R (R (R v14 v7 40) (R (R (R v14 (R v55 v537 164) 184) v7 40) (R (R (R (R v37 (R (R v9 v17 7) v13 19) 20) v517 68) v519 116) v82 151) 100) 184) v21 83) (R (R v41 (R (R (R (R (R v41 (R v40 (R (R (R v1 (R (R (R (R v11 (R (R (R v3 (R v446 v18 164) 166) v4 34) v16 35) 36) v22 100) v38 6) v7 40) 38) v6 46) v5 102) 108) 39) v2 116) (R (R (R (R v11 (R (R (R v352 v16 35) v210 40) (R (R (R v19 v29 26) v34 90) v476 140) 167) 36) v32 109) v483 47) v10 103) 111) v39 7) v15 55) 39) v2 116) 52) v15 55) 108) v16 35) 39) 36) 84) 16) v6 46) v21 83) v20 40) 36
    have v72:= R (R (R (R (R (R (R (R (R v11 (R (R v19 (R (R v29 (R (R (R (R (R v1 (R (R (R (R (R v343 v68 58) v78 10) (R v36 (R v33 (R (R (R (R (R (R (R (R (R (R (R v488 v489 258) (R v492 v493 259) 661) (R v490 v491 683) 672) v504 693) v506 704) (R v168 v59 19) 3) (R (R (R (R (R (R (R v48 (R v42 (R v49 v339 271) 725) 270) (R (R v48 (R v42 v87 725) 270) (R v77 v326 29) 735) 15) (R v88 v89 747) 736) (R v90 v91 767) 757) (R v92 v93 787) 777) v325 797) (R (R (R (R v49 (R v85 v86 724) 271) v77 735) v328 15) v330 29) 14) 714) (R v164 v165 123) 59) v228 78) v230 2) v67 108) 86) 6) 106) v65 22) v4 34) 38) (R (R v19 (R (R (R v5 (R v35 (R (R (R v57 v156 122) v67 106) v219 123) 108) 111) v23 104) v68 58) 26) v69 90) 102) v242 170) v64 166) v245 155) 140) v70 28) 26) v69 90) 36) (R v94 v95 817) 807) (R v97 v98 837) 827) (R v99 v100 857) 847) (R v102 v103 877) 867) v260 887) (R v53 (R (R v53 (R (R (R v24 (R v25 (R v26 (R v84 v510 919) 306) 307) 309) (R (R v24 (R v26 (R (R v83 v507 908) v44 918) 306) 309) (R v80 v469 57) 929) 51) v52 50) 907) (R (R (R (R (R v25 (R v26 (R v84 v509 919) 306) 307) v80 929) v365 57) v367 51) v52 50) 53) 907) 897) v6 46) v20 40
    exact finish (R (R v72 (R (R (R (R v19 (R v29 (R (R (R (R v14 v74 55) (R v0 (R v55 v16 35) 36) 39) v284 184) v286 164) 140) 26) (R (R v72 (R (R (R (R (R v34 (R v33 (R (R (R v0 (R v1 (R (R (R v28 (R v3 v18 166) 164) v31 6) v4 34) 38) 36) v5 102) v32 111) 22) 109) v66 86) v6 46) v20 40) v2 52) 116) v73 100) 90) v73 100) v2 52) 116) v20 40)
  have p602549 : (f 23 → ¬f 24 → f 32 → f 62 → f 64 → ¬f 88 → f 90 → f 91 → ¬f 92 → ¬f 96 → f 97 → f 112 → ¬f 116 → f 120 → ¬f 126 → f 127 → False):= by
    intro h23 h24 h32 h62 h64 h88 h90 h91 h92 h96 h97 h112 h116 h120 h126 h127
    have h30 : ¬f 30:= fun tmp => p1730 tmp h32 h62 h64
    have h63 : ¬f 63:= fun tmp => p4051 h32 h62 tmp h64
    have h60 : ¬f 60:= fun tmp => p4065 h32 tmp h62 h64
    have h56 : ¬f 56:= fun tmp => p4068 h32 tmp h62 h64
    have h48 : ¬f 48:= fun tmp => p4070 h32 tmp h62 h64
    have h128 : ¬f 128:= fun tmp => p4072 h32 h62 h64 tmp
    have h66 : ¬f 66:= fun tmp => p4135 tmp h97
    have h67 : ¬f 67:= fun tmp => p4145 tmp h97
    have h98 : ¬f 98:= fun tmp => p5637 h97 tmp
    have h101 : ¬f 101:= fun tmp => p5653 h97 tmp
    have h105 : ¬f 105:= fun tmp => p5656 h97 tmp
    have h33 : ¬f 33:= fun tmp => p5659 tmp h97
    have h104 : ¬f 104:= fun tmp => p5987 tmp h112 h120
    have h114 : ¬f 114:= fun tmp => p6366 h97 tmp
    have h115 : ¬f 115:= fun tmp => p6376 h97 tmp
    have h117 : ¬f 117:= fun tmp => p6382 h97 tmp
    have h121 : ¬f 121:= fun tmp => p6385 h97 tmp
    have h118 : f 118:= Classical.byContradiction (fun tmp => p6700 h56 h88 h104 h116 tmp h120 h128)
    have h119 : f 119:= Classical.byContradiction (fun tmp => p6701 h56 h88 h104 h116 tmp h120 h128)
    have h5 : ¬f 5:= fun tmp => p17074 tmp h97
    have h69 : ¬f 69:= fun tmp => p17076 tmp h97
    have h9 : ¬f 9:= fun tmp => p17139 tmp h97
    have h73 : ¬f 73:= fun tmp => p17141 tmp h97
    have h17 : ¬f 17:= fun tmp => p17195 tmp h97
    have h81 : ¬f 81:= fun tmp => p17197 tmp h97
    have h124 : f 124:= Classical.byContradiction (fun tmp => p17320 h60 h97 tmp)
    have h261 : (4 ∉ w):= Classical.byContradiction (fun tmp => p18085 h5 h69 tmp)
    have h265 : (8 ∉ w):= Classical.byContradiction (fun tmp => p18127 h9 h73 tmp)
    have h273 : (16 ∉ w):= Classical.byContradiction (fun tmp => p18211 h17 h81 tmp)
    have h980 : ¬c 32 10:= fun tmp => p18715 tmp
    have h103 : ¬f 103:= fun tmp => p6631 tmp h119 h120 h127
    have h87 : ¬f 87:= fun tmp => p6632 tmp h119 h120 h127
    have h55 : ¬f 55:= fun tmp => p6633 tmp h119 h120 h127
    have h123 : ¬f 123:= fun tmp => p6802 h91 tmp h124 h127
    have h108 : f 108:= Classical.byContradiction (fun tmp => p6874 h60 h92 tmp h116 h123 h124 h128)
    have h122 : f 122:= Classical.byContradiction (fun tmp => p6877 h60 h92 h116 tmp h123 h124 h128)
    have h39 : f 39:= Classical.byContradiction (fun tmp => p17310 tmp h97 h103)
    have h970 : ¬c 31 10:= fun tmp => p18713 tmp h980
    have h7 : ¬f 7:= fun tmp => p365 tmp h23 h39
    have h106 : ¬f 106:= fun tmp => p6090 tmp h108 h122 h124
    have h107 : ¬f 107:= fun tmp => p6143 tmp h108 h112 h124
    have h100 : ¬f 100:= fun tmp => p6162 tmp h108 h112 h124
    have h76 : ¬f 76:= fun tmp => p6165 tmp h108 h112 h124
    have h44 : ¬f 44:= fun tmp => p6166 tmp h108 h112 h124
    have h58 : ¬f 58:= fun tmp => p6776 tmp h90 h122 h124
    have h12 : f 12:= Classical.byContradiction (fun tmp => p17171 tmp h76 h97)
    have h36 : f 36:= Classical.byContradiction (fun tmp => p17306 tmp h97 h100)
    have h42 : f 42:= Classical.byContradiction (fun tmp => p17312 tmp h97 h106)
    have h43 : f 43:= Classical.byContradiction (fun tmp => p17314 tmp h97 h107)
    have h960 : ¬c 30 10:= fun tmp => p18692 tmp h970
    have h4 : ¬f 4:= fun tmp => p213 tmp h12 h36
    have h16 : ¬f 16:= fun tmp => p878 h12 tmp h32
    have h35 : ¬f 35:= fun tmp => p2011 tmp h36 h39 h43
    have h40 : ¬f 40:= fun tmp => p2350 h36 h39 tmp
    have h950 : ¬c 29 10:= fun tmp => p18671 tmp h960
    have h940 : ¬c 28 10:= fun tmp => p18650 tmp h950
    have h930 : ¬c 27 10:= fun tmp => p18629 tmp h940
    let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
    have v477:= L2 F 5 7 p13
    have v4:= L3 F 13 29 45 p318
    have v469:= L3 F 13 45 77 p321
    have v180:= L2 F 13 141 p344
    have v22:= L2 F 12 272 (fun u0 u1 => p449 h4 u0 h7 h16 h24 h40 u1)
    have v454:= L2 F 21 29 (fun u0 u1 => p537 u0 h12 u1 h42)
    have v85:= L2 F 5 21 (fun u0 u1 => p540 u0 u1 h12 h42)
    have v313:= L2 F 23 31 (fun u0 u1 => p583 u0 h12 u1 h43)
    have v466:= L2 F 7 23 (fun u0 u1 => p586 u0 u1 h12 h43)
    have v468:= L2 F 23 151 (fun u0 u1 => p590 u0 h12 h43 u1)
    have v28:= L3 F 20 56 280 (fun u0 u1 u2 => p668 h4 u0 h12 h16 u1 h44 h76 u2)
    have v20:= L3 F 22 56 280 (fun u0 u1 u2 => p669 h4 u0 h12 h16 u1 h44 h76 u2)
    have v351:= L2 F 273 281 p684
    have v491:= L2 F 29 59 p699
    have v360:= L2 F 31 59 p709
    have v399:= L2 F 59 91 p720
    have v457:= L5 F 28 30 58 90 282 (fun u0 u1 u2 u3 u4 => p727 h5 h9 u0 u1 u2 u3 u4)
    have v460:= L2 F 91 219 p737
    have v316:= L3 F 39 41 167 (fun u0 u1 u2 => p1038 u0 u1 h23 u2)
    have v25:= L6 F 12 36 45 108 172 300 (fun u0 u1 u2 u3 u4 u5 => p1245 u0 u1 u2 h24 h30 u3 u4 u5)
    have v353:= L2 F 273 301 p1261
    have v39:= L3 F 38 62 302 (fun u0 u1 u2 => p1304 h7 u0 h23 h24 u1 h55 h87 u2)
    have v226:= L3 F 42 62 302 (fun u0 u1 u2 => p1305 h7 u0 h23 h24 u1 h55 h87 u2)
    have v309:= L3 F 38 42 302 (fun u0 u1 u2 => p1306 h7 u0 u1 h23 h24 h55 h87 u2)
    have v352:= L2 F 273 303 p1319
    have v151:= L2 F 281 303 p1321
    have v54:= L2 F 55 57 (fun u0 u1 => p1574 h12 u0 u1 h32)
    have v53:= L2 F 41 57 (fun u0 u1 => p1593 h12 u0 u1 h32)
    have v222:= L3 F 43 59 123 p1657
    have v327:= L2 F 59 63 (fun u0 u1 => p1748 h23 u0 u1 h32)
    have v517:= L2 F 55 63 (fun u0 u1 => p1752 h23 u0 u1 h32)
    have v325:= L2 F 31 63 (fun u0 u1 => p1756 u0 h23 u1 h32)
    have v76:= L2 F 63 191 (fun u0 u1 => p1758 h23 u0 h32 u1)
    have v55:= L2 F 57 63 (fun u0 u1 => p1814 u0 u1 h32 h64)
    have v21:= L3 F 56 62 320 (fun u0 u1 u2 => p1847 h16 h24 u0 h30 u1 h32 h96 u2)
    have v272:= L2 F 281 321 p1855
    have v59:= L2 F 69 77 (fun u0 u1 => p1953 u0 h36 u1 h42)
    have v58:= L2 F 68 328 (fun u0 u1 => p2114 h4 u0 h35 h36 h40 h44 h100 u1)
    have v341:= L2 F 281 329 p2128
    have v235:= L2 F 301 329 p2133
    have v237:= L2 F 303 329 p2134
    have v343:= L2 F 321 329 p2138
    have v455:= L5 F 75 76 90 106 330 (fun u0 u1 u2 u3 u4 => p2176 h5 h33 u0 u1 u2 u3 h101 u4)
    have v456:= L2 F 283 331 p2198
    have v17:= L2 F 94 334 (fun u0 u1 => p2312 h7 h35 h39 h40 u0 h55 h103 u1)
    have v16:= L2 F 74 334 (fun u0 u1 => p2314 h7 h35 u0 h39 h40 h55 h103 u1)
    have v74:= L2 F 281 335 p2329
    have v270:= L2 F 321 335 p2339
    have v239:= L2 F 329 335 p2341
    have v220:= L2 F 83 91 (fun u0 u1 => p2407 u0 h42 h43 u1)
    have v230:= L4 F 68 82 92 340 (fun u0 u1 u2 u3 => p2519 u0 u1 h42 h44 u2 h58 h106 u3)
    have v241:= L2 F 329 341 p2544
    have v247:= L2 F 77 93 (fun u0 u1 => p2777 u0 h42 u1 h62)
    have v98:= L2 F 91 95 (fun u0 u1 => p2834 h39 h43 u0 u1)
    have v218:= L2 F 31 95 (fun u0 u1 => p2845 u0 h39 h43 u1)
    have v198:= L2 F 101 103 p2957
    have v196:= L2 F 101 107 p2961
    have v200:= L2 F 101 115 p2964
    have v474:= L2 F 103 107 p2971
    have v481:= L2 F 103 115 p2974
    have v472:= L2 F 107 115 p2980
    have v224:= L3 F 43 107 123 p3270
    have v305:= L3 F 43 75 107 p3272
    have v106:= L3 F 45 77 109 (fun u0 u1 u2 => p3349 u0 u1 u2 h62)
    have v462:= L2 F 77 109 (fun u0 u1 => p3350 u0 u1 h62 h118)
    have v292:= L3 F 107 123 251 (fun u0 u1 u2 => p3837 u0 u1 h62 u2)
    have v40:= L3 F 91 123 251 (fun u0 u1 u2 => p3839 u0 u1 h62 u2)
    have v158:= L3 F 59 123 251 (fun u0 u1 u2 => p3840 u0 u1 h62 u2)
    have v232:= L4 F 92 108 122 380 (fun u0 u1 u2 u3 => p3937 h30 u0 u1 h58 u2 h62 h126 u3)
    have v243:= L2 F 329 381 p3961
    have v117:= L2 F 137 141 p4496
    have v277:= L2 F 137 161 p4505
    have v467:= L3 F 22 151 158 (fun u0 u1 u2 => p4662 u0 h67 h73 u1 h76 u2 h107)
    have v431:= L2 F 157 159 p4720
    have v78:= L2 F 157 187 p4729
    have v3:= L2 F 159 187 p4739
    have v301:= L2 F 159 219 p4740
    have v64:= L4 F 156 158 186 218 (fun u0 u1 u2 u3 => p4757 h69 h73 u0 u1 u2 u3)
    have v396:= L2 F 159 161 (fun u0 u1 => p4864 u0 u1 h112)
    have v398:= L2 F 157 161 (fun u0 u1 => p4874 u0 u1 h112)
    have v378:= L3 F 165 169 173 (fun u0 u1 u2 => p4964 u0 u1 u2 h90)
    have v80:= L3 F 37 165 169 (fun u0 u1 u2 => p4970 u0 u1 u2 h90)
    have v514:= L3 F 39 167 169 (fun u0 u1 u2 => p5008 u0 u1 u2 h91)
    have v337:= L4 F 40 136 164 169 (fun u0 u1 u2 u3 => p5080 u0 u1 u2 u3 h88 h92 h116)
    have v56:= L4 F 40 164 166 169 (fun u0 u1 u2 u3 => p5084 u0 u1 u2 u3 h88 h92 h116)
    have v72:= L2 F 179 187 (fun u0 u1 => p5271 u0 h90 h91 u1)
    have v285:= L2 F 165 179 (fun u0 u1 => p5329 u0 u1 h90 h122)
    have v478:= L4 F 54 150 166 190 (fun u0 u1 u2 u3 => p5400 u0 u1 u2 h91 h92 u3 h123)
    have v71:= L4 F 54 150 178 190 (fun u0 u1 u2 u3 => p5402 u0 u1 u2 h91 h92 u3 h123)
    have v100:= L2 F 187 191 (fun u0 u1 => p5557 h91 u0 u1 h127)
    have v165:= L2 F 159 191 (fun u0 u1 => p5568 u0 h91 u1 h127)
    have v479:= L2 F 63 191 (fun u0 u1 => p5570 u0 h91 u1 h127)
    have v37:= L4 F 76 140 205 220 (fun u0 u1 u2 u3 => p5905 u0 u1 h98 h101 u2 h104 u3)
    have v450:= L3 F 219 221 251 p6192
    have v448:= L3 F 219 223 251 p6202
    have v459:= L5 F 90 219 220 222 250 (fun u0 u1 u2 u3 u4 => p6220 u0 h101 h105 u1 u2 u3 u4)
    have v46:= L3 F 205 219 221 (fun u0 u1 u2 => p6226 u0 u1 u2 h112)
    have v45:= L3 F 157 205 221 (fun u0 u1 u2 => p6245 u0 u1 u2 h112)
    have v350:= L2 F 219 223 (fun u0 u1 => p6270 u0 u1 h112 h127)
    have v204:= L3 F 95 219 223 (fun u0 u1 u2 => p6272 u0 u1 u2 h112)
    have v299:= L2 F 159 223 (fun u0 u1 => p6280 u0 u1 h112 h127)
    have v175:= L2 F 221 223 (fun u0 u1 => p6311 h108 u0 u1 h112)
    have v447:= L3 F 160 220 222 (fun u0 u1 u2 => p6348 h48 u0 h104 u1 u2 h112 h128)
    have v515:= L2 F 173 205 (fun u0 u1 => p6601 u0 u1 h118 h120)
    have v464:= L2 F 109 205 (fun u0 u1 => p6602 u0 u1 h118 h120)
    have v42:= L4 F 122 186 218 251 (fun u0 u1 u2 u3 => p6916 u0 u1 u2 h117 h121 u3 h126)
    have v12:= L3 F 190 222 250 (fun u0 u1 u2 => p7003 h63 u0 u1 h123 u2 h127 h128)
    have v1:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
    have v2:= L2 F 44 172 (fun u0 u1 => p17240 u0 u1 h97)
    have v0:= L2 F 76 204 (fun u0 u1 => p17308 u0 h97 u1)
    have v484:= L2 F 4 516 (fun u0 u1 => p18043 u0 h66 u1)
    have v485:= L2 F 517 1322 p18045
    have v94:= L2 F 6 518 (fun u0 u1 => p18064 u0 h67 u1)
    have v495:= L2 F 1323 1342 p18065
    have v488:= L2 F 519 1342 p18066
    have v489:= L3 F 519 1323 1344 p18068
    have v501:= L2 F 1343 1364 (fun u0 u1 => p18089 h261 u0 u1)
    have v486:= L2 F 1345 1366 (fun u0 u1 => p18091 h261 u0 u1)
    have v502:= L2 F 1365 1384 p18109
    have v487:= L2 F 1367 1386 p18111
    have v103:= L2 F 1385 1406 (fun u0 u1 => p18133 h265 u0 u1)
    have v506:= L2 F 1387 1408 (fun u0 u1 => p18135 h265 u0 u1)
    have v104:= L2 F 1407 1426 p18153
    have v508:= L2 F 1409 1428 p18155
    have v27:= L3 F 28 156 540 p18169
    have v34:= L2 F 1429 1448 p18176
    have v108:= L3 F 541 1427 1448 p18177
    have v36:= L3 F 541 1429 1450 p18179
    have v81:= L3 F 30 158 542 p18190
    have v35:= L2 F 1449 1468 p18197
    have v109:= L2 F 1451 1470 p18199
    have v107:= L3 F 543 1449 1470 p18200
    have v110:= L3 F 543 1451 1472 p18202
    have v111:= L2 F 1469 1490 (fun u0 u1 => p18221 h273 u0 u1)
    have v113:= L2 F 1471 1492 (fun u0 u1 => p18223 h273 u0 u1)
    have v115:= L2 F 1473 1494 (fun u0 u1 => p18225 h273 u0 u1)
    have v112:= L2 F 1491 1510 p18241
    have v114:= L2 F 1493 1512 p18243
    have v116:= L2 F 1495 1514 p18245
    have v43:= L2 F 1511 1530 p18262
    have v118:= L2 F 1513 1532 p18264
    have v120:= L2 F 1515 1534 p18266
    have v122:= L2 F 1531 1550 p18283
    have v119:= L2 F 1533 1552 p18285
    have v121:= L2 F 1535 1554 p18287
    have v123:= L2 F 1551 1570 p18304
    have v9:= L2 F 1553 1572 p18306
    have v124:= L2 F 1555 1574 p18308
    have v126:= L2 F 1571 1590 p18325
    have v38:= L2 F 1573 1592 p18327
    have v125:= L2 F 1575 1594 p18329
    have v52:= L3 F 58 186 570 p18337
    have v128:= L2 F 1593 1612 p18348
    have v127:= L3 F 571 1591 1612 p18349
    have v90:= L2 F 1595 1614 p18350
    have v129:= L3 F 571 1593 1614 p18351
    have v130:= L2 F 1613 1632 p18369
    have v132:= L2 F 1615 1634 p18371
    have v131:= L2 F 1633 1652 p18390
    have v133:= L2 F 1635 1654 p18392
    have v134:= L2 F 1653 1672 p18411
    have v141:= L2 F 1655 1674 p18413
    have v135:= L2 F 1673 1692 p18432
    have v142:= L2 F 1675 1694 p18434
    have v143:= L2 F 1693 1712 p18453
    have v147:= L2 F 1695 1714 p18455
    have v144:= L2 F 1713 1732 p18474
    have v148:= L2 F 1715 1734 p18476
    have v152:= L2 F 1733 1752 p18495
    have v154:= L2 F 1735 1754 p18497
    have v206:= L3 F 90 218 602 p18505
    have v155:= L2 F 1755 1774 p18518
    have v153:= L3 F 603 1753 1774 p18519
    have v6:= L2 F 1775 1794 p18539
    have v18:= L2 F 100 612 (fun u0 u1 => p18547 u0 h114 u1)
    have v61:= L2 F 1795 1814 p18560
    have v96:= L3 F 613 1795 1816 p18563
    have v15:= L2 F 102 614 (fun u0 u1 => p18568 u0 h115 u1)
    have v510:= L2 F 1817 1836 p18583
    have v189:= L3 F 615 1815 1836 p18584
    have v511:= L3 F 615 1817 1838 p18586
    have v14:= L2 F 106 618 (fun u0 u1 => p18589 u0 h117 u1)
    have v512:= L2 F 1839 1858 p18606
    have v44:= L3 F 619 1837 1858 p18607
    have v513:= L2 F 619 1839 (fun u0 u1 => p18609 u0 u1 h930)
    have v48:= L2 F 1859 1878 p18627
    have v50:= L2 F 114 626 (fun u0 u1 => p18631 u0 h121 u1)
    have v49:= L2 F 627 1879 (fun u0 u1 => p18651 u0 u1 h950)
    have v10:= R v457 (R v455 v456 165) 141
    have v11:= R v467 v468 11
    have v57:= R v1 v514 84
    have v93:= R v48 (R v50 v49 313) 939
    have v60:= R (R (R (R v15 (R v14 (R v50 (R v189 (R v44 (R v48 v49 939) 929) 918) 313) 309) 307) v200 57) v196 53) v198 51
    have v51:= R (R v0 v462 38) v464 102
    have v47:= R v0 v515 102
    have v95:= R v484 v485 258
    have v33:= R v501 v502 682
    have v97:= R v96 v511 908
    have v92:= R v34 v35 724
    have v13:= R v111 v112 745
    have v7:= R v113 v114 746
    have v87:= R v115 v116 747
    have v8:= R v118 v119 766
    have v88:= R v120 v121 767
    have v41:= R v122 v123 775
    have v89:= R v124 v125 787
    have v24:= R v38 v128 796
    have v66:= R v130 v131 816
    have v29:= R v132 v133 817
    have v67:= R v134 v135 836
    have v30:= R v141 v142 837
    have v68:= R v143 v144 856
    have v31:= R v147 v148 857
    have v32:= R v154 v155 877
    have v70:= R v206 (R v152 v153 876) 301
    have v69:= R v52 (R v126 v127 795) 285
    have v23:= R v27 (R v36 v109 725) 270
    have v26:= R v81 (R v34 v107 724) 271
    have v83:= R v81 (R v27 (R v36 v110 725) 270) 271
    have v73:= R v22 v351 136
    have v79:= R (R v43 v41 765) v69 785
    have v84:= R v20 v313 11
    have v86:= R v28 v454 10
    have v62:= R (R v447 v448 111) v450 110
    have v82:= R (R (R (R (R v95 (R v94 v489 259) 661) (R v486 v487 683) 672) v506 693) v508 704) v466 3
    have v5:= R v61 (R (R v61 (R (R (R v14 (R v15 (R v18 (R v97 v513 919) 306) 307) 309) (R (R v14 (R v18 (R (R v96 v510 908) v44 918) 306) 309) (R v93 v481 57) 929) 51) v60 50) 907) (R (R (R (R (R v15 (R v18 (R v97 v512 919) 306) 307) v93 929) v472 57) v474 51) v60 50) 53) 907
    have v65:= R (R v12 v62 125) v350 111
    have v63:= R (R (R (R (R (R (R (R (R (R (R (R (R (R v28 (R v20 (R (R (R v82 v83 714) v84 15) v85 2) 11) 10) v86 14) v87 736) v88 757) v89 777) v90 797) v29 807) v30 827) v31 847) v32 867) v6 887) v5 897) v396 79) v398 78
    have v91:= R v7 (R v66 (R v8 (R v67 (R v9 (R v68 (R (R v52 (R v38 v129 796) 285) (R v70 v399 45) 29) 866) 786) 846) 776) 826) 756
    have v19:= R (R v20 (R v28 (R (R (R v82 (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R v83 (R v26 (R (R (R (R (R (R (R (R (R (R (R v92 (R v26 (R v13 (R v79 v360 29) 755) 15) 734) v7 735) v8 756) v9 776) v24 786) (R v23 v78 78) 93) v7 735) v8 756) v9 776) v24 786) (R v91 v78 93) 806) 735) 78) v87 736) v88 757) v89 777) v90 797) v29 807) v30 827) v31 847) v32 867) v6 887) v5 897) (R (R (R (R (R (R (R (R v92 (R v23 (R v26 (R v13 (R (R v79 v3 93) v491 29) 755) 79) 14) 734) v7 735) v8 756) v9 776) v24 786) (R v23 v91 735) 806) v431 78) v3 93) 79) v29 807) v30 827) v31 847) v32 867) v6 887) v5 897) 714) v85 2) v84 15) 10) 11) v86 14
    have v77:= R (R (R (R v1 (R (R (R (R (R (R (R (R (R (R (R v95 v495 661) v33 671) (R (R (R v94 v488 259) v33 671) v477 3) 2) (R (R v103 v104 703) (R v0 (R (R v2 (R (R v2 (R v1 (R (R (R v39 (R v25 (R (R v56 v80 82) v57 83) 18) 19) (R v22 v353 136) 150) (R v22 v352 136) 151) 84) 22) (R (R (R (R v0 v37 102) (R (R (R (R (R (R v64 (R (R v71 v72 89) v100 95) 93) v11 75) (R (R v27 (R v108 v35 724) 270) (R (R (R v13 (R v12 (R v43 (R v42 (R v41 (R (R (R (R v69 (R (R v66 v67 826) v68 846) 806) v70 866) v40 45) v158 29) 785) 61) 765) 125) 755) v165 95) v3 93) 734) 79) v45 78) v46 109) v175 111) 110) v4 14) v180 70) 6) 22) v47 86) 102) 713) 692) v6 887) v5 897) v51 54) v53 20) v54 27) v55 31) (R (R (R v58 (R (R (R (R (R (R v232 (R v230 (R v17 (R v16 (R v226 (R v39 (R (R (R (R (R (R v56 v57 83) (R (R (R v2 (R (R v10 (R v25 v4 6) 14) (R (R v25 v469 6) v106 54) 38) 22) v378 86) v80 18) 82) v218 15) v220 45) v222 29) v224 53) 19) 21) 37) 47) 41) 61) v235 150) v237 151) v239 167) v241 170) v243 190) 164) v59 34) v247 46) 38) 84) v55 31) v53 20) v51 54
    have v75:= R v19 (R v65 v63 80) 109
    exact finish (R (R (R (R v0 (R (R v2 (R (R v21 (R (R (R (R (R (R (R (R v0 (R (R v71 (R (R (R (R v1 v337 84) (R (R (R v0 (R v37 v117 70) 102) (R (R v64 v45 78) v65 109) 110) v277 80) 68) v285 82) v72 93) 89) v11 75) 102) (R (R v478 v479 95) (R (R v75 (R (R (R v73 (R v309 (R v17 (R v16 (R (R (R v10 v98 45) v305 53) v4 14) 37) 47) 21) 6) v74 167) v151 151) 140) v316 19) 83) 20) v11 75) (R (R (R (R v19 (R v12 (R (R v73 (R v42 (R (R (R v16 (R v10 v4 14) 37) v40 45) v292 53) 61) 6) v74 167) 125) 140) v299 111) v301 109) v3 93) 79) v325 15) v327 29) v76 95) (R (R v21 v54 28) v517 31) 27) 31) (R (R (R v19 (R (R v17 (R (R (R (R v459 v460 45) v204 111) v46 110) v62 125) 47) v63 80) 109) v270 167) v272 140) 160) 22) v47 86) 102) v77 28) (R (R v58 (R (R (R v21 (R v75 v76 95) 31) v341 140) v343 160) 164) v59 34) 38) v77 28)
  have p602104 : (¬f 4 → ¬f 32 → ¬f 40 → f 42 → ¬f 44 → f 62 → f 64 → ¬f 69 → ¬f 73 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 94 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → ¬f 126 → f 127 → ¬f 128 → False):= by
    intro h4 h32 h40 h42 h44 h62 h64 h69 h73 h80 h88 h90 h92 h94 h96 h97 h104 h112 h116 h120 h124 h126 h127 h128
    have h66 : ¬f 66:= fun tmp => p4135 tmp h97
    have h67 : ¬f 67:= fun tmp => p4145 tmp h97
    have h93 : ¬f 93:= fun tmp => p5497 h90 tmp h94 h96
    have h86 : ¬f 86:= fun tmp => p5512 tmp h90 h94 h96
    have h78 : ¬f 78:= fun tmp => p5513 tmp h90 h94 h96
    have h30 : ¬f 30:= fun tmp => p5515 tmp h90 h94 h96
    have h95 : f 95:= Classical.byContradiction (fun tmp => p5619 h32 h80 h88 h92 tmp h96 h128)
    have h98 : ¬f 98:= fun tmp => p5637 h97 tmp
    have h99 : ¬f 99:= fun tmp => p5647 h97 tmp
    have h101 : ¬f 101:= fun tmp => p5653 h97 tmp
    have h105 : ¬f 105:= fun tmp => p5656 h97 tmp
    have h114 : ¬f 114:= fun tmp => p6366 h97 tmp
    have h115 : ¬f 115:= fun tmp => p6376 h97 tmp
    have h117 : ¬f 117:= fun tmp => p6382 h97 tmp
    have h121 : ¬f 121:= fun tmp => p6385 h97 tmp
    have h5 : ¬f 5:= fun tmp => p17074 tmp h97
    have h9 : ¬f 9:= fun tmp => p17139 tmp h97
    have h17 : ¬f 17:= fun tmp => p17195 tmp h97
    have h81 : ¬f 81:= fun tmp => p17197 tmp h97
    have h22 : f 22:= Classical.byContradiction (fun tmp => p17240 tmp h86 h97)
    have h261 : (4 ∉ w):= Classical.byContradiction (fun tmp => p18085 h5 h69 tmp)
    have h265 : (8 ∉ w):= Classical.byContradiction (fun tmp => p18127 h9 h73 tmp)
    have h273 : (16 ∉ w):= Classical.byContradiction (fun tmp => p18211 h17 h81 tmp)
    have h980 : ¬c 32 10:= fun tmp => p18715 tmp
    have h91 : ¬f 91:= fun tmp => p5547 tmp h95 h96 h127
    have h87 : ¬f 87:= fun tmp => p5550 tmp h95 h96 h127
    have h79 : ¬f 79:= fun tmp => p5552 tmp h95 h96 h127
    have h31 : ¬f 31:= fun tmp => p5554 tmp h95 h96 h127
    have h23 : f 23:= Classical.byContradiction (fun tmp => p17255 tmp h87 h97)
    have h27 : f 27:= Classical.byContradiction (fun tmp => p17282 tmp h91 h97)
    have h970 : ¬c 31 10:= fun tmp => p18713 tmp h980
    have h24 : ¬f 24:= fun tmp => p1329 h22 h23 tmp
    have h109 : f 109:= Classical.byContradiction (fun tmp => p4757 h69 h73 h78 h79 h93 tmp)
    have h111 : ¬f 111:= fun tmp => p6270 h109 tmp h112 h127
    have h960 : ¬c 30 10:= fun tmp => p18692 tmp h970
    have h950 : ¬c 29 10:= fun tmp => p18671 tmp h960
    have h940 : ¬c 28 10:= fun tmp => p18650 tmp h950
    have h930 : ¬c 27 10:= fun tmp => p18629 tmp h940
    let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
    have v286:= L6 F 7 14 22 38 70 262 (fun u0 u1 u2 u3 u4 u5 => p165 u0 h4 u1 u2 u3 u4 h67 u5)
    have v91:= L2 F 13 77 (fun u0 u1 => p321 u0 h22 u1)
    have v79:= L2 F 15 79 (fun u0 u1 => p365 u0 h23 u1)
    have v340:= L2 F 15 143 p398
    have v240:= L2 F 15 33 p419
    have v344:= L3 F 21 25 29 (fun u0 u1 u2 => p537 u0 u1 u2 h42)
    have v411:= L3 F 5 21 25 (fun u0 u1 u2 => p540 u0 u1 u2 h42)
    have v415:= L3 F 23 25 31 (fun u0 u1 u2 => p582 u0 u1 u2 h27)
    have v413:= L3 F 7 23 25 (fun u0 u1 u2 => p585 u0 u1 u2 h27)
    have v97:= L3 F 7 23 87 (fun u0 u1 u2 => p607 u0 u1 h27 u2)
    have v21:= L3 F 23 87 151 (fun u0 u1 u2 => p610 u0 h27 u1 u2)
    have v65:= L6 F 20 25 32 56 152 280 (fun u0 u1 u2 u3 u4 u5 => p668 h4 u0 u1 u2 u3 h44 u4 u5)
    have v210:= L6 F 22 25 32 56 152 280 (fun u0 u1 u2 u3 u4 u5 => p669 h4 u0 u1 u2 u3 h44 u4 u5)
    have v357:= L2 F 29 31 p690
    have v359:= L2 F 29 59 p699
    have v347:= L2 F 31 59 p709
    have v346:= L3 F 25 29 33 p868
    have v15:= L3 F 25 33 97 p879
    have v452:= L3 F 5 37 41 (fun u0 u1 u2 => p986 u0 u1 u2 h22)
    have v205:= L3 F 37 41 101 (fun u0 u1 u2 => p987 u0 u1 h22 u2)
    have v6:= L2 F 39 41 (fun u0 u1 => p1035 u0 u1 h23 h27)
    have v162:= L2 F 39 167 (fun u0 u1 => p1057 u0 h23 h27 u1)
    have v106:= L6 F 38 41 56 104 168 296 (fun u0 u1 u2 u3 u4 u5 => p1127 h4 u0 u1 h24 u2 u3 u4 u5)
    have v71:= L6 F 36 38 41 104 168 296 (fun u0 u1 u2 u3 u4 u5 => p1129 h4 u0 u1 u2 h24 u3 u4 u5)
    have v427:= L4 F 12 36 108 300 (fun u0 u1 u2 u3 => p1245 u0 u1 h22 h24 h30 u2 h86 u3)
    have v28:= L4 F 14 38 110 302 (fun u0 u1 u2 u3 => p1304 u0 u1 h23 h24 h31 u2 h87 u3)
    have v233:= L4 F 14 38 42 302 (fun u0 u1 u2 u3 => p1308 u0 u1 u2 h23 h24 h31 h87 u3)
    have v131:= L5 F 22 38 56 118 310 (fun u0 u1 u2 u3 u4 => p1543 u0 u1 h27 u2 h31 u3 h91 u4)
    have v136:= L2 F 297 311 p1564
    have v442:= L3 F 25 41 57 (fun u0 u1 u2 => p1577 u0 u1 h27 u2)
    have v49:= L3 F 41 57 121 (fun u0 u1 u2 => p1578 u0 h27 u1 u2)
    have v444:= L3 F 25 57 121 (fun u0 u1 u2 => p1580 u0 h27 u1 u2)
    have v87:= L3 F 69 73 77 (fun u0 u1 u2 => p1953 u0 u1 u2 h42)
    have v8:= L4 F 71 73 79 87 p2011
    have v281:= L5 F 68 73 104 200 328 (fun u0 u1 u2 u3 u4 => p2110 h4 u0 u1 h40 h44 u2 u3 u4)
    have v248:= L5 F 70 73 104 200 328 (fun u0 u1 u2 u3 u4 => p2111 h4 u0 u1 h40 h44 u2 u3 u4)
    have v387:= L5 F 68 70 73 200 328 (fun u0 u1 u2 u3 u4 => p2114 h4 u0 u1 u2 h40 h44 u3 u4)
    have v287:= L2 F 263 329 p2124
    have v72:= L2 F 297 329 p2132
    have v378:= L2 F 301 329 p2133
    have v9:= L2 F 303 329 p2134
    have v279:= L7 F 12 68 77 92 108 204 332 (fun u0 u1 u2 u3 u4 u5 u6 => p2245 u0 u1 u2 h40 u3 u4 u5 u6)
    have v280:= L2 F 329 333 p2275
    have v301:= L7 F 14 70 79 94 110 206 334 (fun u0 u1 u2 u3 u4 u5 u6 => p2312 u0 u1 u2 h40 u3 u4 u5 u6)
    have v469:= L2 F 281 335 p2329
    have v490:= L2 F 93 221 (fun u0 u1 => p2781 h42 u0 h62 u1)
    have v302:= L4 F 79 87 95 97 p2824
    have v149:= L2 F 101 103 p2957
    have v147:= L2 F 101 107 p2961
    have v145:= L2 F 101 115 p2964
    have v432:= L2 F 103 107 p2971
    have v449:= L2 F 103 115 p2974
    have v430:= L2 F 107 115 p2980
    have v501:= L4 F 73 105 113 121 p3199
    have v52:= L4 F 41 73 105 113 p3202
    have v423:= L4 F 41 73 105 121 p3205
    have v232:= L3 F 43 107 111 p3261
    have v37:= L2 F 77 109 (fun u0 u1 => p3349 h22 u0 u1 h62)
    have v320:= L3 F 77 109 237 (fun u0 u1 u2 => p3350 u0 u1 h62 u2)
    have v78:= L3 F 79 111 113 (fun u0 u1 u2 => p3401 h23 u0 u1 u2)
    have v201:= L3 F 79 103 111 (fun u0 u1 u2 => p3417 h23 u0 u1 u2)
    have v496:= L2 F 105 113 (fun u0 u1 => p3488 u0 u1 h64 h120)
    have v130:= L3 F 87 119 121 (fun u0 u1 u2 => p3692 h27 u0 u1 u2)
    have v498:= L2 F 97 113 (fun u0 u1 => p4067 u0 u1 h62 h64)
    have v12:= L3 F 137 153 169 p4307
    have v13:= L3 F 137 153 201 p4308
    have v67:= L2 F 137 143 p4486
    have v20:= L3 F 22 151 214 (fun u0 u1 u2 => p4658 u0 h67 h73 u1 h79 h91 u2)
    have v22:= L5 F 24 136 148 153 216 (fun u0 u1 u2 u3 u4 => p4706 u0 u1 u2 u3 h80 h92 u4)
    have v23:= L5 F 24 136 150 153 216 (fun u0 u1 u2 u3 u4 => p4707 u0 u1 u2 u3 h80 h92 u4)
    have v374:= L3 F 37 165 169 (fun u0 u1 u2 => p4970 u0 u1 u2 h90)
    have v161:= L2 F 38 167 (fun u0 u1 => p5032 u0 h67 h81 u1 h87 h91 h115)
    have v266:= L4 F 40 136 164 169 (fun u0 u1 u2 u3 => p5080 u0 u1 u2 u3 h88 h92 h116)
    have v36:= L4 F 40 136 166 169 (fun u0 u1 u2 u3 => p5081 u0 u1 u2 u3 h88 h92 h116)
    have v86:= L4 F 40 164 166 169 (fun u0 u1 u2 u3 => p5084 u0 u1 u2 u3 h88 h92 h116)
    have v381:= L5 F 40 136 164 166 169 (fun u0 u1 u2 u3 u4 => p5085 u0 u1 u2 u3 u4 h88 h92)
    have v382:= L2 F 149 165 (fun u0 u1 => p5344 u0 u1 h90 h94)
    have v73:= L2 F 165 245 (fun u0 u1 => p5345 u0 h90 h94 u1)
    have v129:= L2 F 149 245 (fun u0 u1 => p5347 u0 h90 h94 u1)
    have v363:= L4 F 72 136 201 216 (fun u0 u1 u2 u3 => p5812 u0 u1 h98 h99 u2 h104 u3)
    have v272:= L3 F 72 201 216 (fun u0 u1 u2 => p5813 u0 h98 h99 u1 h104 u2 h116)
    have v174:= L3 F 136 201 216 (fun u0 u1 u2 => p5814 u0 h98 h99 u1 h104 u2 h116)
    have v339:= L3 F 78 142 207 (fun u0 u1 u2 => p5950 u0 u1 h99 h101 u2 h104 h111)
    have v447:= L3 F 78 207 238 (fun u0 u1 u2 => p5951 u0 h99 h101 u1 h104 h111 u2)
    have v50:= L4 F 87 151 215 247 p6126
    have v295:= L4 F 86 215 216 246 (fun u0 u1 u2 u3 => p6132 u0 h99 h105 u1 u2 h111 u3)
    have v316:= L2 F 215 217 (fun u0 u1 => p6143 u0 u1 h112 h124)
    have v11:= L2 F 201 217 (fun u0 u1 => p6162 u0 u1 h112 h124)
    have v10:= L2 F 153 217 (fun u0 u1 => p6165 u0 u1 h112 h124)
    have v435:= L2 F 205 221 (fun u0 u1 => p6226 u0 h109 u1 h112)
    have v29:= L2 F 96 216 (fun u0 u1 => p6347 u0 h80 h104 u1 h111 h112 h128)
    have v93:= L2 F 96 220 (fun u0 u1 => p6348 u0 h80 h104 u1 h111 h112 h128)
    have v319:= L3 F 108 204 237 (fun u0 u1 u2 => p6615 u0 h86 u1 h114 h117 u2 h126)
    have v82:= L2 F 207 239 (fun u0 u1 => p6631 u0 u1 h120 h127)
    have v81:= L2 F 111 239 (fun u0 u1 => p6633 u0 u1 h120 h127)
    have v476:= L2 F 112 236 (fun u0 u1 => p6700 u0 h88 h104 h116 u1 h120 h128)
    have v7:= L2 F 112 238 (fun u0 u1 => p6701 u0 h88 h104 h116 u1 h120 h128)
    have v296:= L2 F 215 247 (fun u0 u1 => p6801 u0 u1 h124 h127)
    have v366:= L3 F 120 216 244 (fun u0 u1 u2 => p6873 u0 h92 u1 h116 u2 h124 h128)
    have v133:= L3 F 120 216 246 (fun u0 u1 u2 => p6874 u0 h92 u1 h116 u2 h124 h128)
    have v128:= L4 F 120 216 244 246 (fun u0 u1 u2 u3 => p6876 u0 h92 u1 u2 u3 h124 h128)
    have v437:= L3 F 120 244 246 (fun u0 u1 u2 => p6877 u0 h92 h116 u1 u2 h124 h128)
    have v47:= L2 F 239 247 (fun u0 u1 => p6991 h95 u0 u1 h127)
    have v277:= L5 F 41 87 97 169 215 (fun u0 u1 u2 u3 u4 => p10948 u0 u1 u2 u3 u4 h112)
    have v2:= L2 F 24 152 (fun u0 u1 => p17171 u0 u1 h97)
    have v0:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
    have v1:= L2 F 72 200 (fun u0 u1 => p17306 u0 h97 u1)
    have v30:= L2 F 76 204 (fun u0 u1 => p17308 u0 h97 u1)
    have v33:= L2 F 78 206 (fun u0 u1 => p17310 u0 h97 u1)
    have v77:= L2 F 86 214 (fun u0 u1 => p17314 u0 h97 u1)
    have v54:= L2 F 4 516 (fun u0 u1 => p18043 u0 h66 u1)
    have v45:= L2 F 517 1322 p18045
    have v53:= L2 F 6 518 (fun u0 u1 => p18064 u0 h67 u1)
    have v42:= L3 F 519 1323 1344 p18068
    have v41:= L2 F 1345 1366 (fun u0 u1 => p18091 h261 u0 u1)
    have v40:= L2 F 1367 1386 p18111
    have v39:= L2 F 1387 1408 (fun u0 u1 => p18135 h265 u0 u1)
    have v43:= L2 F 1409 1428 p18155
    have v24:= L2 F 28 540 (fun u0 u1 => p18169 u0 h78 u1)
    have v101:= L2 F 1429 1448 p18176
    have v38:= L3 F 541 1429 1450 p18179
    have v51:= L2 F 30 542 (fun u0 u1 => p18190 u0 h79 u1)
    have v103:= L2 F 1451 1470 p18199
    have v102:= L3 F 543 1449 1470 p18200
    have v397:= L3 F 543 1451 1472 p18202
    have v264:= L2 F 1471 1492 (fun u0 u1 => p18223 h273 u0 u1)
    have v104:= L2 F 1473 1494 (fun u0 u1 => p18225 h273 u0 u1)
    have v262:= L2 F 1493 1512 p18243
    have v105:= L2 F 1495 1514 p18245
    have v260:= L2 F 1513 1532 p18264
    have v107:= L2 F 1515 1534 p18266
    have v258:= L2 F 1533 1552 p18285
    have v108:= L2 F 1535 1554 p18287
    have v256:= L2 F 1553 1572 p18306
    have v109:= L2 F 1555 1574 p18308
    have v254:= L2 F 1573 1592 p18327
    have v110:= L2 F 1575 1594 p18329
    have v252:= L2 F 58 570 (fun u0 u1 => p18337 u0 h93 u1)
    have v69:= L2 F 1595 1614 p18350
    have v253:= L3 F 571 1593 1614 p18351
    have v113:= L2 F 1615 1634 p18371
    have v114:= L2 F 1635 1654 p18392
    have v115:= L2 F 1655 1674 p18413
    have v116:= L2 F 1675 1694 p18434
    have v117:= L2 F 1695 1714 p18455
    have v118:= L2 F 1715 1734 p18476
    have v125:= L2 F 1735 1754 p18497
    have v126:= L2 F 1755 1774 p18518
    have v61:= L2 F 1775 1794 p18539
    have v25:= L2 F 100 612 (fun u0 u1 => p18547 u0 h114 u1)
    have v56:= L2 F 1795 1814 p18560
    have v94:= L3 F 613 1795 1816 p18563
    have v19:= L2 F 102 614 (fun u0 u1 => p18568 u0 h115 u1)
    have v463:= L2 F 1817 1836 p18583
    have v151:= L3 F 615 1815 1836 p18584
    have v464:= L3 F 615 1817 1838 p18586
    have v18:= L2 F 106 618 (fun u0 u1 => p18589 u0 h117 u1)
    have v465:= L2 F 1839 1858 p18606
    have v46:= L3 F 619 1837 1858 p18607
    have v466:= L2 F 619 1839 (fun u0 u1 => p18609 u0 u1 h930)
    have v63:= L2 F 1859 1878 p18627
    have v48:= L2 F 114 626 (fun u0 u1 => p18631 u0 h121 u1)
    have v64:= L2 F 627 1879 (fun u0 u1 => p18651 u0 u1 h950)
    have v74:= R v106 v6 19
    have v92:= R v63 (R v48 v64 313) 939
    have v55:= R (R (R (R v19 (R v18 (R v48 (R v151 (R v46 (R v63 v64 939) 929) 918) 313) 309) 307) v145 57) v147 53) v149 51
    have v4:= R v161 v162 19
    have v26:= R v1 v272 100
    have v27:= R v33 v339 103
    have v5:= R v33 (R v447 v82 119) 103
    have v31:= R v1 (R v248 v8 35) 36
    have v76:= R v174 v13 68
    have v89:= R v1 (R v363 v13 68) 100
    have v32:= R v77 (R v295 v296 123) 107
    have v84:= R v264 (R v262 (R v260 (R v258 (R v256 (R v254 (R v252 v253 285) 796) 786) 776) 766) 756) 746
    have v44:= R v38 (R v51 v397 271) 725
    have v95:= R v94 v464 908
    have v66:= R v104 v105 747
    have v70:= R v107 v108 767
    have v68:= R v109 v110 787
    have v57:= R v113 v114 817
    have v58:= R v115 v116 837
    have v59:= R v117 v118 857
    have v60:= R v125 v126 877
    have v62:= R v18 (R v19 (R v25 (R v95 v466 919) 306) 307) 309
    have v3:= R v77 (R v32 v316 108) 107
    have v14:= R (R v28 v79 7) v6 19
    have v35:= R (R v7 v78 56) v81 119
    have v83:= R v0 (R v36 v12 68) 84
    have v34:= R v93 v435 110
    have v17:= R v128 v129 122
    have v75:= R (R v133 (R v7 v47 119) 123) (R v89 (R v83 v423 20) 36) 60
    have v16:= R v2 (R (R v2 (R v3 (R (R (R v2 (R v0 (R (R v3 (R v2 (R v0 (R (R v3 (R v2 (R v0 (R (R v23 (R v22 (R (R v20 (R (R (R v0 (R (R (R v0 v74 20) (R (R v131 (R v17 v130 60) 59) v136 155) 148) v6 19) 20) (R v17 v49 60) 28) v50 123) 107) v21 11) 74) 75) (R (R (R v27 v31 39) v13 100) v67 71) 68) 20) 76) 43) (R (R (R (R v23 (R v22 (R (R v20 (R v17 v50 123) 107) v21 11) 74) 75) (R (R v0 (R (R (R v28 (R v233 (R (R (R v71 (R v3 (R (R (R v1 v13 100) (R (R (R v27 (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R v54 v45 258) (R v53 v42 259) 661) (R v41 v40 683) 672) v39 693) v43 704) (R (R v286 v287 131) v97 11) 3) (R (R (R (R (R (R (R v24 v44 270) (R (R v24 (R v38 v103 725) 270) (R v84 v347 29) 735) 15) v66 736) v70 757) v68 777) v69 797) (R (R (R (R v51 (R v101 v102 724) 271) v84 735) v357 15) v359 29) 14) 714) v57 807) v58 827) v59 847) v60 867) v61 887) v62 897) v201 51) v8 35) 39) v205 50) (R v71 v452 18) 2) 36) v67 71) 43) 18) v72 148) v232 53) 21) 55) v9 151) v6 19) 20) v240 7) 68) (R v74 v49 28) 60) v72 148) 164) 20) 76) 43) (R v75 (R v26 v52 36) 56) 52) 20) 76) v4 83) (R (R v23 (R v22 (R (R v20 (R v3 (R (R v29 (R (R v381 v382 82) v277 20) 48) v4 83) 43) 107) v21 11) 74) 75) (R v2 v12 76) 68) 84) 43) 76) v10 108) 76
    have v85:= R v30 v34 102
    have v88:= R v387 (R v85 v87 38) 34
    have v80:= R (R (R v5 (R v32 (R (R v0 (R (R v36 v4 83) v12 68) 84) (R (R v31 (R (R v14 (R v7 v81 119) 55) v9 151) 164) v76 100) 20) 43) 39) v10 108) (R (R v75 v10 108) v4 83) 52
    have v90:= R (R v80 (R (R (R v32 (R v5 (R (R (R v31 (R (R v83 (R (R (R v28 (R v27 v340 71) 7) v14 39) v6 19) 20) v9 151) 164) v78 55) v4 83) 39) 43) v76 100) (R v80 (R (R (R v366 (R (R v0 (R (R v266 v73 82) v12 68) 84) (R (R v1 (R v89 v11 108) 100) v52 36) 20) 122) (R v26 v501 36) 60) v10 108) 56) 52) 56) v10 108
    exact finish (R (R v5 (R (R (R (R v3 (R (R v1 (R v26 v11 108) 100) (R (R (R v476 (R (R (R (R (R (R (R (R (R (R (R (R (R (R v2 (R (R v210 (R v65 (R (R (R (R v54 (R v24 (R v53 (R v45 (R v42 (R v41 (R v40 (R v39 (R v43 v44 714) 704) 693) 683) 672) 661) 259) 270) 258) v411 2) v413 3) v415 15) 10) 11) (R (R v65 v344 10) v346 16) 14) 12) v90 76) v66 736) v70 757) v68 777) v69 797) v57 807) v58 827) v59 847) v60 867) v61 887) (R v56 (R (R v56 (R (R v62 (R (R v18 (R v25 (R (R v94 v463 908) v46 918) 306) 309) (R v92 v449 57) 929) 51) v55 50) 907) (R (R (R (R (R v19 (R v25 (R v95 v465 919) 306) 307) v92 929) v430 57) v432 51) v55 50) 53) 907) 897) (R (R (R v30 (R v319 v320 54) 38) v34 102) (R (R v33 (R v301 v302 47) 39) v469 167) 48) 140) (R v7 v82 119) 103) 118) (R (R v7 (R (R v2 (R (R (R v0 (R v86 (R (R v437 v47 123) v73 122) 82) 84) v442 20) v444 60) 12) v90 76) 119) v4 83) 28) v8 35) 36) 43) (R v16 (R (R v29 (R v16 (R (R v5 (R v3 (R (R v1 (R (R (R v0 (R (R v14 (R v88 v9 164) 151) v35 55) 20) (R v3 (R v16 (R (R v5 (R (R v1 (R (R v88 (R v16 (R (R v5 (R (R (R (R (R (R v86 (R (R v85 (R (R v427 v91 6) v37 54) 38) v374 18) 82) v14 20) v378 150) v9 151) v4 83) v35 55) 39) v15 48) 12) 164) v8 35) 36) v11 100) 39) v15 48) 12) 43) 84) v8 35) 36) v11 100) 43) 39) v15 48) 12) 108) v15 48) 12) 16) v79 7) v35 55) 39) (R (R (R v29 (R v93 (R (R (R (R v1 (R v30 (R (R (R (R v281 (R v279 v280 166) 164) v37 54) v91 6) v87 34) 38) 36) v490 46) v11 100) v34 102) 110) 108) v496 52) v498 48) 56)
  have p602830 : (¬f 4 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → f 64 → ¬f 80 → ¬f 88 → f 96 → f 97 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → f 140 → False):= by
    intro h4 h35 h36 h40 h42 h43 h44 h64 h80 h88 h96 h97 h112 h116 h120 h124 h127 h140
    have h136 : ¬f 136:= fun tmp => p684 tmp h140
    have h148 : ¬f 148:= fun tmp => p1144 h140 tmp
    have h150 : ¬f 150:= fun tmp => p1263 h140 tmp
    have h151 : ¬f 151:= fun tmp => p1321 h140 tmp
    have h154 : ¬f 154:= fun tmp => p1500 h140 tmp
    have h155 : ¬f 155:= fun tmp => p1560 h140 tmp
    have h164 : ¬f 164:= fun tmp => p2128 h140 tmp
    have h167 : ¬f 167:= fun tmp => p2329 h140 tmp
    have h170 : ¬f 170:= fun tmp => p2532 h140 tmp
    have h171 : ¬f 171:= fun tmp => p2600 h140 tmp
    have h190 : ¬f 190:= fun tmp => p3949 h140 tmp
    have h66 : ¬f 66:= fun tmp => p4135 tmp h97
    have h67 : ¬f 67:= fun tmp => p4145 tmp h97
    have h98 : ¬f 98:= fun tmp => p5637 h97 tmp
    have h99 : ¬f 99:= fun tmp => p5647 h97 tmp
    have h101 : ¬f 101:= fun tmp => p5653 h97 tmp
    have h33 : ¬f 33:= fun tmp => p5659 tmp h97
    have h104 : ¬f 104:= fun tmp => p5987 tmp h112 h120
    have h114 : ¬f 114:= fun tmp => p6366 h97 tmp
    have h115 : ¬f 115:= fun tmp => p6376 h97 tmp
    have h117 : ¬f 117:= fun tmp => p6382 h97 tmp
    have h121 : ¬f 121:= fun tmp => p6385 h97 tmp
    have h128 : ¬f 128:= fun tmp => p7012 h120 h124 h127 tmp
    have h5 : ¬f 5:= fun tmp => p17074 tmp h97
    have h69 : ¬f 69:= fun tmp => p17076 tmp h97
    have h9 : ¬f 9:= fun tmp => p17139 tmp h97
    have h73 : ¬f 73:= fun tmp => p17141 tmp h97
    have h17 : ¬f 17:= fun tmp => p17195 tmp h97
    have h81 : ¬f 81:= fun tmp => p17197 tmp h97
    let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
    have v678:= L3 F 4 6 258 (fun u0 u1 u2 => p50 u0 u1 h5 h9 h17 h33 u2)
    have v141:= L3 F 13 29 45 p318
    have v143:= L3 F 13 45 77 p321
    have v401:= L2 F 13 141 p344
    have v15:= L3 F 15 47 79 p365
    have v582:= L2 F 15 143 p398
    have v639:= L2 F 13 15 p412
    have v684:= L2 F 33 49 p440
    have v70:= L4 F 12 14 32 48 (fun u0 u1 u2 u3 => p449 h4 u0 u1 u2 u3 h40 h136)
    have v45:= L3 F 21 25 53 (fun u0 u1 u2 => p542 u0 u1 u2 h42)
    have v638:= L3 F 21 53 149 (fun u0 u1 u2 => p554 u0 u1 h42 u2)
    have v111:= L3 F 23 25 55 (fun u0 u1 u2 => p588 u0 u1 u2 h43)
    have v55:= L3 F 23 55 151 (fun u0 u1 u2 => p610 u0 u1 h43 u2)
    have v634:= L5 F 28 30 58 90 282 (fun u0 u1 u2 u3 u4 => p727 h5 h9 u0 u1 u2 u3 u4)
    have v151:= L2 F 31 159 p734
    have v47:= L3 F 25 33 65 p878
    have v119:= L3 F 25 33 97 p879
    have v98:= L3 F 33 65 97 p884
    have v241:= L4 F 37 41 45 53 p985
    have v730:= L4 F 37 45 53 165 p997
    have v35:= L4 F 39 41 47 55 p1035
    have v504:= L4 F 7 39 47 55 p1055
    have v188:= L4 F 39 47 55 103 p1056
    have v92:= L4 F 39 47 55 167 p1057
    have v552:= L4 F 37 39 41 105 p1094
    have v192:= L6 F 38 41 48 56 104 168 (fun u0 u1 u2 u3 u4 u5 => p1127 h4 u0 u1 u2 u3 u4 u5 h148)
    have v139:= L4 F 43 45 47 59 p1149
    have v137:= L4 F 43 45 47 107 p1151
    have v598:= L7 F 12 42 45 48 60 108 172 (fun u0 u1 u2 u3 u4 u5 u6 => p1247 u0 u1 u2 u3 u4 u5 u6 h150)
    have v36:= L7 F 14 38 47 48 62 110 174 (fun u0 u1 u2 u3 u4 u5 u6 => p1304 u0 u1 u2 u3 u4 u5 u6 h151)
    have v90:= L7 F 14 42 47 48 62 110 174 (fun u0 u1 u2 u3 u4 u5 u6 => p1305 u0 u1 u2 u3 u4 u5 u6 h151)
    have v123:= L3 F 41 47 49 p1333
    have v101:= L3 F 47 49 65 p1336
    have v102:= L7 F 20 36 53 56 60 116 180 (fun u0 u1 u2 u3 u4 u5 u6 => p1482 u0 u1 u2 u3 u4 u5 u6 h154)
    have v406:= L7 F 20 50 53 56 60 116 180 (fun u0 u1 u2 u3 u4 u5 u6 => p1485 u0 u1 u2 u3 u4 u5 u6 h154)
    have v611:= L7 F 22 38 55 56 62 118 182 (fun u0 u1 u2 u3 u4 u5 u6 => p1543 u0 u1 u2 u3 u4 u5 u6 h155)
    have v802:= L4 F 41 53 55 57 p1569
    have v115:= L4 F 25 41 55 57 p1577
    have v260:= L4 F 41 55 57 121 p1578
    have v591:= L4 F 25 53 57 65 p1584
    have v99:= L4 F 53 61 65 125 p1705
    have v243:= L4 F 45 53 61 125 p1714
    have v364:= L4 F 53 61 125 189 p1718
    have v215:= L3 F 61 65 125 (fun u0 u1 u2 => p1730 u0 u1 u2 h64)
    have v78:= L2 F 63 65 (fun u0 u1 => p1821 u0 u1 h64 h96)
    have v211:= L2 F 49 65 (fun u0 u1 => p1840 u0 u1 h64 h96)
    have v16:= L2 F 69 77 (fun u0 u1 => p1953 u0 h36 u1 h42)
    have v642:= L2 F 69 101 (fun u0 u1 => p1957 u0 h36 h42 u1)
    have v644:= L2 F 5 69 (fun u0 u1 => p1958 u0 u1 h36 h42)
    have v286:= L3 F 68 104 200 (fun u0 u1 u2 => p2110 h4 u0 h36 h40 h44 u1 u2 h164)
    have v39:= L2 F 104 200 (fun u0 u1 => p2111 h4 h35 h36 h40 h44 u0 u1 h164)
    have v19:= L2 F 68 200 (fun u0 u1 => p2114 h4 u0 h35 h36 h40 h44 u1 h164)
    have v107:= L2 F 68 104 (fun u0 u1 => p2116 h4 u0 h35 h36 h40 h44 u1 h164)
    have v632:= L5 F 75 76 90 106 330 (fun u0 u1 u2 u3 u4 => p2176 h5 h33 u0 u1 u2 u3 h101 u4)
    have v633:= L2 F 283 331 p2198
    have v73:= L5 F 14 79 94 110 206 (fun u0 u1 u2 u3 u4 => p2312 u0 h35 u1 h40 u2 u3 u4 h167)
    have v48:= L5 F 14 74 79 110 206 (fun u0 u1 u2 u3 u4 => p2314 u0 h35 u1 u2 h40 u3 u4 h167)
    have v779:= L2 F 83 115 (fun u0 u1 => p2409 u0 h42 h43 u1)
    have v122:= L5 F 20 68 92 116 212 (fun u0 u1 u2 u3 u4 => p2514 u0 u1 h42 h44 u2 u3 u4 h170)
    have v776:= L4 F 22 82 118 214 (fun u0 u1 u2 u3 => p2584 u0 h35 u1 h43 h44 u2 u3 h171)
    have v108:= L3 F 77 93 125 (fun u0 u1 u2 => p2777 u0 h42 u1 u2)
    have v112:= L3 F 93 125 221 (fun u0 u1 u2 => p2781 h42 u0 u1 u2)
    have v458:= L3 F 79 95 97 (fun u0 u1 u2 => p2824 u0 h43 u1 u2)
    have v135:= L3 F 79 91 95 (fun u0 u1 u2 => p2834 u0 h43 u1 u2)
    have v94:= L5 F 100 102 106 114 354 (fun u0 u1 u2 u3 u4 => p2994 h17 h33 u0 u1 u2 u3 u4)
    have v679:= L2 F 259 355 p3005
    have v377:= L3 F 37 101 105 p3032
    have v380:= L3 F 39 103 105 p3104
    have v82:= L3 F 105 113 121 (fun u0 u1 u2 => p3199 h36 u0 u1 u2)
    have v22:= L3 F 41 105 113 (fun u0 u1 u2 => p3202 u0 h36 u1 u2)
    have v25:= L3 F 41 105 121 (fun u0 u1 u2 => p3205 u0 h36 u1 u2)
    have v727:= L7 F 40 100 102 105 112 120 360 (fun u0 u1 u2 u3 u4 u5 u6 => p3213 u0 u1 u2 u3 u4 u5 h116 u6)
    have v505:= L2 F 355 361 p3243
    have v394:= L3 F 75 107 123 p3269
    have v508:= L3 F 43 75 107 p3272
    have v669:= L4 F 77 109 125 237 p3350
    have v523:= L4 F 47 79 111 113 p3401
    have v106:= L2 F 105 113 (fun u0 u1 => p3488 u0 u1 h64 h120)
    have v396:= L3 F 51 115 123 p3557
    have v46:= L3 F 53 117 125 (fun u0 u1 u2 => p3635 u0 h42 u1 u2)
    have v227:= L3 F 117 125 245 (fun u0 u1 u2 => p3636 h42 u0 u1 u2)
    have v133:= L3 F 55 119 121 (fun u0 u1 u2 => p3692 u0 h43 u1 u2)
    have v777:= L3 F 55 115 119 (fun u0 u1 u2 => p3702 u0 h43 u1 u2)
    have v403:= L3 F 55 119 247 (fun u0 u1 u2 => p3714 u0 h43 u1 u2)
    have v397:= L7 F 60 92 108 116 122 125 252 (fun u0 u1 u2 u3 u4 u5 u6 => p3937 u0 u1 u2 u3 u4 u5 u6 h190)
    have v218:= L3 F 65 125 127 (fun u0 u1 u2 => p4051 u0 u1 u2 h64)
    have v594:= L3 F 65 121 125 (fun u0 u1 u2 => p4065 u0 u1 u2 h64)
    have v820:= L3 F 97 113 125 (fun u0 u1 u2 => p4067 u0 u1 u2 h64)
    have v77:= L3 F 65 113 125 (fun u0 u1 u2 => p4068 u0 u1 u2 h64)
    have v79:= L3 F 65 97 125 (fun u0 u1 u2 => p4070 u0 u1 u2 h64)
    have v21:= L3 F 137 153 169 p4307
    have v57:= L3 F 137 153 201 p4308
    have v113:= L3 F 137 169 201 p4310
    have v254:= L3 F 141 157 205 p4402
    have v631:= L3 F 141 173 205 p4404
    have v636:= L4 F 21 149 153 181 p4598
    have v825:= L5 F 20 149 156 180 212 (fun u0 u1 u2 u3 u4 => p4611 u0 h66 h73 u1 u2 u3 u4)
    have v109:= L5 F 22 151 158 182 214 (fun u0 u1 u2 u3 u4 => p4658 u0 h67 h73 u1 u2 u3 u4)
    have v27:= L6 F 24 136 148 153 184 216 (fun u0 u1 u2 u3 u4 u5 => p4706 u0 u1 u2 u3 h80 u4 u5)
    have v38:= L6 F 24 136 150 153 184 216 (fun u0 u1 u2 u3 u4 u5 => p4707 u0 u1 u2 u3 h80 u4 u5)
    have v308:= L6 F 24 148 150 153 184 216 (fun u0 u1 u2 u3 u4 u5 => p4709 u0 u1 u2 u3 h80 u4 u5)
    have v58:= L4 F 156 158 186 218 (fun u0 u1 u2 u3 => p4757 h69 h73 u0 u1 u2 u3)
    have v829:= L3 F 149 157 189 p4770
    have v309:= L3 F 149 157 221 p4771
    have v513:= L3 F 141 157 189 p4773
    have v87:= L3 F 157 189 221 p4776
    have v489:= L3 F 151 159 191 p4825
    have v671:= L3 F 151 159 223 p4826
    have v283:= L3 F 159 191 223 p4831
    have v729:= L4 F 36 165 172 180 (fun u0 u1 u2 u3 => p4985 u0 h66 h81 u1 u2 u3 h114)
    have v186:= L4 F 39 167 169 175 p5005
    have v788:= L4 F 39 167 169 183 p5008
    have v91:= L4 F 38 167 174 182 (fun u0 u1 u2 u3 => p5032 u0 h67 h81 u1 u2 u3 h115)
    have v126:= L4 F 137 165 167 169 p5047
    have v80:= L5 F 40 136 164 169 184 (fun u0 u1 u2 u3 u4 => p5080 u0 u1 u2 u3 h88 u4 h116)
    have v37:= L5 F 40 136 166 169 184 (fun u0 u1 u2 u3 u4 => p5081 u0 u1 u2 u3 h88 u4 h116)
    have v301:= L5 F 40 164 166 169 184 (fun u0 u1 u2 u3 u4 => p5084 u0 u1 u2 u3 h88 u4 h116)
    have v331:= L6 F 40 136 164 166 169 184 (fun u0 u1 u2 u3 u4 u5 => p5085 u0 u1 u2 u3 u4 h88 u5)
    have v303:= L4 F 165 173 189 237 p5164
    have v800:= L4 F 167 175 191 239 p5209
    have v826:= L4 F 149 165 181 189 p5344
    have v250:= L4 F 149 181 189 245 p5347
    have v797:= L4 F 149 165 181 245 p5350
    have v734:= L4 F 151 167 183 191 p5389
    have v491:= L4 F 55 151 183 191 p5393
    have v787:= L3 F 169 183 185 (fun u0 u1 u2 => p5414 u0 u1 u2 h96)
    have v464:= L3 F 153 181 185 (fun u0 u1 u2 => p5425 u0 u1 u2 h96)
    have v66:= L2 F 181 185 (fun u0 u1 => p5426 u0 u1 h96 h124)
    have v43:= L3 F 153 169 185 (fun u0 u1 u2 => p5434 u0 u1 u2 h96)
    have v53:= L2 F 169 185 (fun u0 u1 => p5435 u0 u1 h96 h124)
    have v7:= L2 F 153 185 (fun u0 u1 => p5437 u0 u1 h96 h124)
    have v655:= L2 F 57 185 (fun u0 u1 => p5439 u0 u1 h96 h124)
    have v288:= L3 F 187 189 191 p5454
    have v757:= L3 F 181 187 189 (fun u0 u1 u2 => p5497 u0 u1 u2 h96)
    have v156:= L3 F 173 181 189 (fun u0 u1 u2 => p5512 u0 u1 u2 h96)
    have v130:= L3 F 157 181 189 (fun u0 u1 u2 => p5513 u0 u1 u2 h96)
    have v755:= L3 F 173 189 253 (fun u0 u1 u2 => p5517 u0 u1 h96 u2)
    have v256:= L7 F 60 156 172 180 186 189 252 p5533
    have v344:= L2 F 187 191 (fun u0 u1 => p5543 u0 u1 h96 h127)
    have v10:= L2 F 183 191 (fun u0 u1 => p5547 u0 u1 h96 h127)
    have v18:= L2 F 175 191 (fun u0 u1 => p5550 u0 u1 h96 h127)
    have v342:= L2 F 159 191 (fun u0 u1 => p5552 u0 u1 h96 h127)
    have v42:= L2 F 63 191 (fun u0 u1 => p5554 u0 u1 h96 h127)
    have v13:= L3 F 64 184 188 (fun u0 u1 u2 => p5618 u0 h80 h88 u1 u2 h96 h128)
    have v4:= L3 F 64 184 190 (fun u0 u1 u2 => p5619 u0 h80 h88 u1 u2 h96 h128)
    have v31:= L3 F 184 188 190 (fun u0 u1 u2 => p5624 h80 h88 u0 u1 u2 h96 h128)
    have v56:= L3 F 136 201 216 (fun u0 u1 u2 => p5814 u0 h98 h99 u1 h104 u2 h116)
    have v630:= L4 F 76 140 205 236 (fun u0 u1 u2 u3 => p5904 u0 u1 h98 h101 u2 h104 u3)
    have v86:= L4 F 76 140 205 220 (fun u0 u1 u2 u3 => p5905 u0 u1 h98 h101 u2 h104 u3)
    have v626:= L4 F 76 205 220 236 (fun u0 u1 u2 u3 => p5906 u0 h98 h101 u1 h104 u2 u3)
    have v550:= L4 F 78 142 207 222 (fun u0 u1 u2 u3 => p5950 u0 u1 h99 h101 u2 h104 u3)
    have v780:= L4 F 78 207 222 238 (fun u0 u1 u2 u3 => p5951 u0 h99 h101 u1 h104 u2 u3)
    have v760:= L3 F 149 213 221 (fun u0 u1 u2 => p6077 h42 u0 u1 u2)
    have v224:= L3 F 149 213 245 (fun u0 u1 u2 => p6081 h42 u0 u1 u2)
    have v421:= L3 F 151 215 223 (fun u0 u1 u2 => p6122 h43 u0 u1 u2)
    have v267:= L3 F 151 215 247 (fun u0 u1 u2 => p6126 h43 u0 u1 u2)
    have v183:= L2 F 215 217 (fun u0 u1 => p6143 u0 u1 h112 h124)
    have v465:= L3 F 201 213 217 (fun u0 u1 u2 => p6152 u0 u1 u2 h112)
    have v28:= L2 F 201 217 (fun u0 u1 => p6162 u0 u1 h112 h124)
    have v649:= L3 F 153 201 217 (fun u0 u1 u2 => p6163 u0 u1 u2 h112)
    have v5:= L2 F 153 217 (fun u0 u1 => p6165 u0 u1 h112 h124)
    have v605:= L3 F 219 221 223 p6183
    have v615:= L3 F 219 221 251 p6192
    have v613:= L3 F 219 223 251 p6202
    have v291:= L3 F 205 219 221 (fun u0 u1 u2 => p6226 u0 u1 u2 h112)
    have v586:= L3 F 219 221 253 (fun u0 u1 u2 => p6227 u0 u1 h112 u2)
    have v694:= L3 F 157 213 221 (fun u0 u1 u2 => p6242 u0 u1 u2 h112)
    have v563:= L3 F 205 221 253 (fun u0 u1 u2 => p6244 u0 u1 h112 u2)
    have v96:= L3 F 157 205 221 (fun u0 u1 u2 => p6245 u0 u1 u2 h112)
    have v584:= L3 F 157 221 253 (fun u0 u1 u2 => p6247 u0 u1 h112 u2)
    have v29:= L2 F 219 223 (fun u0 u1 => p6270 u0 u1 h112 h127)
    have v827:= L2 F 215 223 (fun u0 u1 => p6274 u0 u1 h112 h127)
    have v40:= L2 F 207 223 (fun u0 u1 => p6277 u0 u1 h112 h127)
    have v95:= L2 F 95 223 (fun u0 u1 => p6281 u0 u1 h112 h127)
    have v519:= L3 F 217 221 223 (fun u0 u1 u2 => p6311 u0 u1 u2 h112)
    have v41:= L3 F 96 216 220 (fun u0 u1 u2 => p6346 u0 h80 h104 u1 u2 h112 h128)
    have v9:= L3 F 96 216 222 (fun u0 u1 u2 => p6347 u0 h80 h104 u1 u2 h112 h128)
    have v114:= L3 F 96 220 222 (fun u0 u1 u2 => p6348 u0 h80 h104 u1 u2 h112 h128)
    have v146:= L3 F 205 237 253 (fun u0 u1 u2 => p6598 u0 u1 h120 u2)
    have v546:= L3 F 173 205 237 (fun u0 u1 u2 => p6601 u0 u1 u2 h120)
    have v668:= L3 F 109 205 237 (fun u0 u1 u2 => p6602 u0 u1 u2 h120)
    have v304:= L5 F 108 172 204 237 252 (fun u0 u1 u2 u3 u4 => p6615 u0 u1 u2 h114 h117 u3 u4)
    have v30:= L2 F 207 239 (fun u0 u1 => p6631 u0 u1 h120 h127)
    have v34:= L2 F 175 239 (fun u0 u1 => p6632 u0 u1 h120 h127)
    have v11:= L2 F 111 239 (fun u0 u1 => p6633 u0 u1 h120 h127)
    have v52:= L2 F 112 236 (fun u0 u1 => p6700 u0 h88 h104 h116 u1 h120 h128)
    have v2:= L2 F 112 238 (fun u0 u1 => p6701 u0 h88 h104 h116 u1 h120 h128)
    have v532:= L3 F 181 245 253 (fun u0 u1 u2 => p6769 u0 u1 h124 u2)
    have v796:= L5 F 116 180 212 245 252 (fun u0 u1 u2 u3 u4 => p6788 u0 u1 u2 h114 h121 u3 u4)
    have v164:= L2 F 183 247 (fun u0 u1 => p6802 u0 u1 h124 h127)
    have v81:= L4 F 120 184 216 244 (fun u0 u1 u2 u3 => p6873 u0 u1 u2 h116 u3 h124 h128)
    have v44:= L4 F 120 184 216 246 (fun u0 u1 u2 u3 => p6874 u0 u1 u2 h116 u3 h124 h128)
    have v251:= L5 F 120 184 216 244 246 (fun u0 u1 u2 u3 u4 => p6876 u0 u1 u2 u3 u4 h124 h128)
    have v375:= L3 F 223 239 247 (fun u0 u1 u2 => p6990 u0 u1 u2 h127)
    have v83:= L3 F 191 239 247 (fun u0 u1 u2 => p6991 u0 u1 u2 h127)
    have v178:= L3 F 191 223 239 (fun u0 u1 u2 => p6996 u0 u1 u2 h127)
    have v339:= L5 F 126 190 222 246 250 (fun u0 u1 u2 u3 u4 => p7003 u0 u1 u2 u3 u4 h127 h128)
    have v337:= L4 F 21 97 149 215 (fun u0 u1 u2 u3 => p7793 u0 h43 u1 u2 u3 h112)
    have v617:= L6 F 25 41 55 153 169 183 p8689
    have v117:= L5 F 25 41 65 153 169 (fun u0 u1 u2 u3 u4 => p8693 u0 u1 u2 u3 u4 h96)
    have v794:= L5 F 25 65 95 153 223 (fun u0 u1 u2 u3 u4 => p8990 u0 u1 u2 u3 h96 u4)
    have v813:= L4 F 25 65 97 153 (fun u0 u1 u2 u3 => p8991 u0 u1 u2 u3 h96 h112)
    have v790:= L4 F 25 65 113 153 (fun u0 u1 u2 u3 => p8995 u0 u1 u2 u3 h96 h120)
    have v576:= L4 F 25 65 121 153 (fun u0 u1 u2 u3 => p8998 u0 u1 u2 u3 h96 h124)
    have v574:= L4 F 25 97 121 153 (fun u0 u1 u2 u3 => p9219 u0 u1 u2 u3 h112 h124)
    have v335:= L4 F 41 97 169 215 (fun u0 u1 u2 u3 => p10948 u0 h43 u1 u2 u3 h112)
    have v735:= L3 F 65 97 213 (fun u0 u1 u2 => p14893 u0 h42 u1 h96 u2 h112)
    have v333:= L3 F 97 213 215 (fun u0 u1 u2 => p16372 h42 h43 u0 u1 u2 h112)
    have v6:= L2 F 24 152 (fun u0 u1 => p17171 u0 u1 h97)
    have v0:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
    have v49:= L2 F 44 172 (fun u0 u1 => p17240 u0 u1 h97)
    have v1:= L2 F 46 174 (fun u0 u1 => p17255 u0 u1 h97)
    have v17:= L2 F 52 180 (fun u0 u1 => p17269 u0 u1 h97)
    have v3:= L2 F 54 182 (fun u0 u1 => p17282 u0 u1 h97)
    have v8:= L2 F 76 204 (fun u0 u1 => p17308 u0 h97 u1)
    have v20:= L2 F 78 206 (fun u0 u1 => p17310 u0 h97 u1)
    have v14:= L2 F 124 252 (fun u0 u1 => p17322 u0 h97 u1)
    have v97:= R v9 v827 111
    have v62:= R v4 v10 95
    have v23:= R (R v58 v342 79) v344 93
    have v100:= R v4 (R v13 v288 94) 95
    have v116:= R v4 v7 92
    have v69:= R (R v192 v35 19) v123 24
    have v84:= R v0 v80 84
    have v110:= R v8 v86 102
    have v51:= R (R v8 v669 38) v668 102
    have v33:= R v2 v34 119
    have v74:= R v73 v15 7
    have v75:= R v1 v74 23
    have v93:= R (R (R v20 v75 39) v34 87) v11 55
    have v63:= R v4 v18 95
    have v12:= R v20 (R (R v20 (R v780 v30 119) 103) v40 111) 103
    have v32:= R v2 v30 119
    have v85:= R v0 v21 84
    have v89:= R (R v109 v489 79) v491 91
    have v118:= R v37 v21 68
    have v71:= R v37 v113 68
    have v76:= R v3 (R v1 (R v91 v92 19) 23) 27
    have v24:= R (R v76 v18 87) v10 91
    have v127:= R v0 (R (R v3 v788 91) (R (R v1 v186 87) v92 23) 27) 84
    have v64:= R v20 (R v73 v458 47) 39
    have v67:= R v9 (R v41 (R (R v13 (R v4 (R (R (R v58 v283 79) v87 78) v100 93) 95) 94) v605 109) 110) 111
    have v61:= R (R v2 v523 56) v11 119
    have v60:= R (R v825 v826 90) v829 78
    have v121:= R v1 (R (R v36 v35 19) v15 7) 23
    have v59:= R v114 (R (R v23 v96 78) v291 109) 110
    have v120:= R (R v6 (R (R v3 (R (R v6 (R (R v3 (R (R (R (R v6 (R (R v0 (R (R (R v3 (R (R v1 (R v6 (R (R v0 (R (R v38 (R v27 (R (R v89 (R (R (R (R v3 (R (R v1 (R v0 (R v17 (R v69 v802 28) 26) 20) 23) v18 87) 27) v10 91) (R (R v3 (R v0 v69 20) 27) (R (R v251 (R (R v13 v464 92) v250 94) 122) v260 60) 28) 90) v267 123) 107) v55 11) 74) 75) (R v39 v57 100) 68) 20) v7 92) 76) 23) v18 87) 27) v10 91) (R (R (R v44 (R v2 v83 119) 123) (R (R v0 (R v118 v43 92) 84) v25 20) 60) v22 56) 52) 20) v7 92) 76) v24 83) (R (R v41 (R v9 (R (R (R (R v23 (R v308 v309 74) 78) (R (R v109 v671 79) v55 11) 75) v29 109) v97 107) 111) 110) v98 48) 32) v7 92) 27) v10 91) 76) (R (R (R v38 (R v27 (R (R v89 (R (R (R (R v13 (R (R v9 (R (R (R (R v331 v60 82) v333 106) v335 20) v337 10) 48) v24 83) 94) (R v97 v98 48) 32) v43 92) v421 111) 107) v55 11) 74) 75) v43 92) (R v6 v21 76) 68) 84) 27) v10 91) 76) (R v6 v5 76) 108
    have v68:= R v8 (R (R v8 (R (R v8 v626 102) v563 110) 102) v146 118) 102
    have v88:= R v8 (R (R v630 v631 70) v546 118) 102
    have v65:= R (R (R v12 (R v9 (R (R (R (R v2 (R (R v75 v34 87) v11 55) 119) v790 56) (R v9 v40 111) 103) v794 47) 111) 39) v5 108) v813 48
    have v54:= R (R (R (R (R (R v0 (R (R (R (R v1 (R v0 (R (R v3 (R v69 v115 28) 27) v62 91) 20) 23) v63 87) v65 32) (R (R v44 (R v2 (R v4 v83 95) 119) 123) v22 56) 52) 20) v5 108) v65 32) (R (R (R v67 v574 48) v576 32) v5 108) 60) (R (R (R v4 v53 92) (R (R (R v3 (R (R v37 (R (R v116 (R (R (R (R (R (R v116 (R (R (R (R v611 (R (R v44 v403 123) v133 60) 59) v617 91) v115 28) v42 31) 95) v117 32) v43 92) v111 11) v5 108) (R (R v1 v18 87) v35 23) 19) 95) v117 32) 20) v21 68) 27) (R v62 v787 92) 91) v24 83) 95) v65 32) 84) v7 92
    have v125:= R (R v17 v636 90) v638 26
    have v128:= R (R v84 v85 68) v25 20
    have v129:= R (R (R (R v0 v37 84) v25 20) v85 68) v25 20
    have v124:= R (R v91 v800 87) v734 91
    have v50:= R v1 (R (R (R (R v36 (R v20 (R (R v550 v40 111) v582 71) 103) 7) v121 39) v123 24) v35 19) 23
    have v26:= R (R (R v39 (R v56 v57 68) 100) (R (R (R v39 (R (R v56 v649 108) v57 68) 100) (R (R v12 (R (R v2 (R (R (R (R v1 (R (R (R v44 (R (R v9 v64 48) v375 111) 123) (R (R (R v41 (R (R (R (R v129 (R (R v128 (R v2 (R (R v0 (R (R v38 (R v27 (R (R (R (R v31 v60 94) v760 106) v125 10) v124 95) 74) 75) v126 68) 84) v127 19) 119) 82) v25 20) 83) v54 12) v7 92) v5 108) 110) (R (R (R (R v129 (R (R v128 (R v2 (R (R v0 (R (R v38 (R v27 (R (R (R v4 (R v31 (R v60 v735 106) 94) 32) v124 95) v125 10) 74) 75) v126 68) 84) v127 19) 119) 82) v25 20) 83) v54 12) v7 92) v5 108) 48) v5 108) 60) v15 7) 23) v11 55) v33 87) v32 103) 119) v7 92) 39) v5 108) 52) (R (R (R (R (R (R (R v0 v118 84) v22 20) (R (R v14 (R (R (R (R (R (R v0 (R v81 (R (R v80 (R (R v27 (R (R v796 v797 90) v224 106) 74) v227 58) 82) v21 68) 122) 84) v22 20) v82 60) v54 12) v7 92) v5 108) 62) (R v81 (R v0 (R (R (R (R (R v84 (R v49 (R v17 (R v729 v730 18) 26) 22) 82) v21 68) v532 90) (R v31 v755 94) 86) v24 95) 84) 122) 126) 83) v22 20) v82 60) v7 92) v5 108) 56) 52) v5 108
    have v72:= R (R v20 v74 39) (R (R v9 v95 111) v64 48) 47
    have v104:= R v12 (R (R v1 (R (R (R v72 v15 7) v11 55) v30 103) 23) v34 87) 39
    have v105:= R (R v68 (R v107 v16 34) 38) (R v68 (R (R (R v68 (R (R v19 (R (R v2 v104 119) v28 108) 100) v16 34) 38) (R (R v0 (R v19 (R (R v56 v113 68) v28 108) 100) 84) v22 20) 56) v16 34) 38) 52
    have v103:= R v12 (R v14 (R (R v6 (R (R v14 (R v13 (R v4 (R (R v23 (R (R (R v12 (R (R v1 (R (R (R v2 (R v52 (R (R (R (R v14 (R (R v4 (R v13 (R (R (R (R (R v3 (R (R v304 (R (R (R v0 v301 84) v50 20) v303 82) 86) v59 102) 27) v178 111) v24 83) v10 91) v42 31) 94) 95) v51 54) 62) v11 55) v64 48) v32 103) 118) 119) v15 7) v61 55) 23) v63 87) 39) (R (R (R v67 (R (R (R v8 (R v286 v16 34) 38) v28 100) v59 102) 108) v106 52) v820 48) 56) v29 111) 109) v130 78) 95) 94) 62) (R (R (R (R (R (R (R (R v2 (R v52 (R (R v1 (R (R (R (R (R v3 (R (R (R (R v1 v90 23) (R v36 (R (R v48 (R v72 (R (R (R (R v0 (R (R (R v19 (R (R (R (R v94 (R v678 v679 129) 177) v642 50) v644 2) (R (R v776 v777 59) v779 41) 57) 34) v183 107) v71 100) 84) v504 3) v188 51) v508 53) 108) 37) v50 20) 19) 21) v111 11) v76 83) 27) (R v12 (R (R v1 (R (R v2 (R (R (R (R v6 (R (R (R (R (R v31 (R (R (R v58 v130 78) v757 93) (R (R v70 (R (R v49 (R (R v598 (R v90 v639 7) 6) (R (R v2 (R v93 v30 103) 119) (R v48 (R (R (R (R (R (R v634 (R v632 v633 165) 141) v135 45) v137 53) v139 29) v141 14) v143 38) 37) 47) 21) 22) v151 15) 6) v156 86) 79) 94) (R (R v339 (R (R v114 v613 111) v615 110) 125) v29 111) 109) v10 95) v164 123) (R (R v4 v47 32) (R v120 (R (R (R (R v67 (R v41 (R v9 (R (R (R (R v17 (R v14 (R v23 (R (R (R (R (R (R v122 (R v8 v16 38) 34) v96 102) v694 106) v112 46) v46 58) v45 10) 78) 62) 26) v29 109) (R (R v23 v584 78) v586 109) 126) v66 90) 111) 110) 92) (R v12 (R (R v3 (R (R v1 (R (R (R (R v0 (R v121 v61 55) 20) (R v120 (R (R (R (R (R v13 (R v19 (R (R v8 (R v59 (R (R (R v110 (R v23 v513 78) 70) v29 109) v519 110) 111) 102) v16 38) 34) 94) v53 92) v47 32) v28 100) v119 48) 12) 84) v684 24) v42 31) 23) v18 87) 27) v10 91) 39) 108) v47 32) v119 48) 12) 95) 16) 12) v26 76) v32 103) v11 55) 119) v15 7) 23) v33 87) 39) 91) v15 7) v51 54) v11 55) 23) v32 103) 118) 119) v33 87) v77 56) v211 24) v78 31) v215 30) v79 48) v218 63) 32) 12) v26 76) 62) 39
    exact finish (R (R v14 v105 126) (R (R v6 (R (R (R v14 (R v12 (R (R v6 (R (R v17 (R (R (R (R (R v17 (R v12 (R v14 (R v13 (R (R v4 (R (R (R (R (R (R (R v8 (R (R v256 (R (R v86 v254 70) v87 110) 78) v88 86) 102) (R v3 (R v1 (R (R (R (R v19 (R v0 v71 84) 100) v50 20) v61 55) v16 34) 23) 27) 38) v24 83) v42 31) v63 87) v62 91) v100 93) 95) (R (R v13 v364 94) v99 32) 30) 94) 62) 39) 26) v103 90) (R (R (R (R (R (R (R (R v2 (R v52 (R v102 (R v1 (R (R (R (R (R v406 (R (R (R v48 (R v70 (R (R (R v397 (R (R (R v1 (R (R (R v9 (R v36 (R (R v39 v28 100) (R (R (R (R v727 (R v94 v505 177) 180) v377 50) v552 20) v380 51) 52) 19) 108) v78 31) v101 24) 23) v394 53) v396 57) 61) (R (R v110 v112 110) v108 38) 46) v401 70) 6) 37) v15 7) v101 24) 25) v51 54) (R (R v93 v40 103) v95 47) 111) v11 55) v30 103) 23) 18) 118) 119) v33 87) v591 28) v77 56) v594 60) v99 30) v79 48) v47 16) 32) v46 58) v45 10) 26) v103 90) 12) v26 76) 39) 62) v105 126) (R (R v17 (R (R (R v49 (R v88 (R (R (R v107 (R (R (R v122 v46 58) v45 10) (R (R v2 (R v104 (R v19 v465 100) 108) 119) v106 56) 106) 52) v108 46) v16 34) 38) 86) (R (R v6 (R (R (R (R v0 (R v17 (R (R (R v102 v45 10) v241 18) v243 30) 26) 20) v66 90) v655 28) v53 84) 12) v26 76) 22) v46 58) 26) v66 90) 92) 12) v26 76) 62)
  have p591297 : (f 32 → f 52 → ¬f 92 → f 97 → f 112 → f 124 → f 126 → f 127 → False):= by
    intro h32 h52 h92 h97 h112 h124 h126 h127
    have h66 : ¬f 66:= fun tmp => p4135 tmp h97
    have h67 : ¬f 67:= fun tmp => p4145 tmp h97
    have h98 : ¬f 98:= fun tmp => p5637 h97 tmp
    have h99 : ¬f 99:= fun tmp => p5647 h97 tmp
    have h101 : ¬f 101:= fun tmp => p5653 h97 tmp
    have h105 : ¬f 105:= fun tmp => p5656 h97 tmp
    have h33 : ¬f 33:= fun tmp => p5659 tmp h97
    have h114 : ¬f 114:= fun tmp => p6366 h97 tmp
    have h115 : ¬f 115:= fun tmp => p6376 h97 tmp
    have h128 : ¬f 128:= fun tmp => p7007 h124 h126 h127 tmp
    have h5 : ¬f 5:= fun tmp => p17074 tmp h97
    have h69 : ¬f 69:= fun tmp => p17076 tmp h97
    have h9 : ¬f 9:= fun tmp => p17139 tmp h97
    have h73 : ¬f 73:= fun tmp => p17141 tmp h97
    have h17 : ¬f 17:= fun tmp => p17195 tmp h97
    have h81 : ¬f 81:= fun tmp => p17197 tmp h97
    let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
    have v288:= L3 F 4 6 258 (fun u0 u1 u2 => p50 u0 u1 h5 h9 h17 h33 u2)
    have v1005:= L3 F 7 9 73 p194
    have v181:= L3 F 5 9 73 p204
    have v194:= L3 F 9 25 41 p212
    have v54:= L3 F 9 25 73 p213
    have v195:= L3 F 9 41 73 p215
    have v103:= L2 F 9 137 p232
    have v259:= L3 F 5 13 77 p316
    have v1841:= L3 F 13 29 77 p319
    have v50:= L3 F 13 45 77 p321
    have v1374:= L2 F 13 141 p344
    have v43:= L3 F 15 47 79 p365
    have v164:= L2 F 15 143 p398
    have v241:= L2 F 15 33 p419
    have v747:= L2 F 13 33 p429
    have v144:= L7 F 8 12 14 32 48 80 272 p449
    have v162:= L4 F 21 25 53 85 p542
    have v203:= L4 F 21 25 85 149 p544
    have v90:= L4 F 21 53 85 149 p554
    have v56:= L4 F 23 25 55 87 p588
    have v632:= L4 F 23 55 87 151 p610
    have v656:= L4 F 23 25 151 153 p621
    have v1647:= L8 F 8 20 25 32 56 88 152 280 p668
    have v169:= L8 F 8 22 25 32 56 88 152 280 p669
    have v597:= L8 F 8 20 22 25 32 56 88 280 p674
    have v639:= L2 F 273 281 p684
    have v293:= L5 F 28 30 58 90 282 (fun u0 u1 u2 u3 u4 => p727 h5 h9 u0 u1 u2 u3 u4)
    have v263:= L2 F 29 157 p731
    have v1839:= L2 F 59 187 p736
    have v1707:= L2 F 259 283 p738
    have v1290:= L3 F 13 29 61 p753
    have v15:= L2 F 25 33 (fun u0 u1 => p878 u0 u1 h32)
    have v86:= L2 F 33 97 (fun u0 u1 => p884 u0 h32 u1)
    have v1660:= L4 F 37 45 53 165 p997
    have v251:= L4 F 39 41 47 55 p1035
    have v170:= L4 F 39 47 55 167 p1057
    have v400:= L8 F 12 36 45 48 60 108 172 300 p1245
    have v185:= L8 F 14 38 47 48 62 110 174 302 p1304
    have v93:= L2 F 47 49 (fun u0 u1 => p1336 u0 u1 h32)
    have v948:= L2 F 41 49 (fun u0 u1 => p1352 u0 u1 h32)
    have v30:= L2 F 49 113 (fun u0 u1 => p1358 u0 h32 u1)
    have v1861:= L8 F 22 38 55 56 62 118 182 310 p1543
    have v1268:= L3 F 55 57 63 (fun u0 u1 u2 => p1549 u0 u1 u2 h32)
    have v242:= L3 F 53 55 57 (fun u0 u1 u2 => p1568 u0 u1 u2 h32)
    have v1441:= L3 F 41 55 57 (fun u0 u1 u2 => p1573 u0 u1 u2 h32)
    have v88:= L3 F 25 55 57 (fun u0 u1 u2 => p1574 u0 u1 u2 h32)
    have v605:= L3 F 25 53 57 (fun u0 u1 u2 => p1584 u0 u1 u2 h32)
    have v394:= L3 F 45 59 61 (fun u0 u1 u2 => p1689 u0 u1 u2 h32)
    have v392:= L3 F 29 45 61 (fun u0 u1 u2 => p1707 u0 u1 u2 h32)
    have v1300:= L3 F 55 59 63 (fun u0 u1 u2 => p1747 u0 u1 u2 h32)
    have v421:= L3 F 47 59 63 (fun u0 u1 u2 => p1748 u0 u1 u2 h32)
    have v91:= L3 F 47 55 63 (fun u0 u1 u2 => p1752 u0 u1 u2 h32)
    have v1298:= L3 F 31 55 63 (fun u0 u1 u2 => p1753 u0 u1 u2 h32)
    have v1654:= L3 F 55 63 127 (fun u0 u1 u2 => p1754 u0 u1 h32 u2)
    have v182:= L3 F 31 47 63 (fun u0 u1 u2 => p1756 u0 u1 u2 h32)
    have v269:= L7 F 32 48 56 60 128 192 320 (fun u0 u1 u2 u3 u4 u5 u6 => p1842 u0 u1 u2 u3 h32 u4 u5 u6)
    have v117:= L7 F 32 48 56 62 128 192 320 (fun u0 u1 u2 u3 u4 u5 u6 => p1843 u0 u1 u2 u3 h32 u4 u5 u6)
    have v1267:= L7 F 32 48 60 62 128 192 320 (fun u0 u1 u2 u3 u4 u5 u6 => p1844 u0 u1 u2 u3 h32 u4 u5 u6)
    have v1311:= L2 F 281 321 p1855
    have v12:= L4 F 69 73 77 85 p1953
    have v11:= L4 F 71 73 79 87 p2011
    have v1542:= L4 F 7 71 73 79 p2013
    have v226:= L4 F 7 71 73 87 p2016
    have v13:= L8 F 8 68 70 73 80 88 200 328 p2114
    have v1832:= L2 F 273 329 p2126
    have v52:= L2 F 281 329 p2128
    have v1443:= L2 F 311 329 p2136
    have v1682:= L2 F 321 329 p2138
    have v859:= L4 F 75 77 93 109 p2219
    have v1790:= L4 F 13 77 93 109 p2241
    have v106:= L8 F 12 68 77 80 92 108 204 332 p2245
    have v743:= L8 F 12 68 74 77 80 108 204 332 p2248
    have v228:= L8 F 68 74 77 80 92 108 204 332 p2250
    have v891:= L2 F 281 333 p2263
    have v408:= L2 F 301 333 p2268
    have v406:= L2 F 303 333 p2269
    have v92:= L2 F 329 333 p2275
    have v1046:= L4 F 71 75 79 111 p2292
    have v229:= L4 F 75 79 95 111 p2295
    have v1044:= L4 F 71 79 95 111 p2301
    have v270:= L4 F 15 79 95 111 p2307
    have v60:= L8 F 14 70 79 80 94 110 206 334 p2312
    have v860:= L8 F 14 70 74 79 80 110 206 334 p2314
    have v506:= L2 F 281 335 p2329
    have v1805:= L2 F 303 335 p2335
    have v94:= L2 F 329 335 p2341
    have v403:= L2 F 333 335 p2342
    have v130:= L3 F 77 79 81 p2346
    have v108:= L3 F 73 79 81 p2350
    have v160:= L3 F 73 77 81 p2360
    have v25:= L3 F 73 81 113 p2371
    have v196:= L4 F 83 85 87 115 p2409
    have v198:= L8 F 20 68 85 88 92 116 212 340 p2514
    have v1078:= L8 F 20 68 82 85 88 92 212 340 p2518
    have v1722:= L8 F 68 82 85 88 92 116 212 340 p2519
    have v1792:= L2 F 281 341 p2532
    have v1680:= L2 F 329 341 p2544
    have v1003:= L4 F 71 83 87 95 p2562
    have v138:= L8 F 22 70 87 88 94 118 214 342 p2583
    have v564:= L8 F 22 70 82 87 88 118 214 342 p2584
    have v271:= L2 F 281 343 p2600
    have v151:= L2 F 329 343 p2612
    have v24:= L4 F 73 85 87 89 p2617
    have v643:= L4 F 25 85 87 89 p2619
    have v384:= L4 F 85 87 89 217 p2620
    have v163:= L4 F 73 85 89 97 p2631
    have v1778:= L4 F 25 73 85 89 p2636
    have v382:= L4 F 73 85 89 217 p2637
    have v429:= L4 F 77 85 91 93 p2757
    have v77:= L4 F 77 85 93 97 p2767
    have v561:= L4 F 85 93 97 221 p2770
    have v431:= L4 F 29 77 85 93 p2778
    have v1835:= L4 F 87 91 95 97 p2819
    have v176:= L4 F 79 87 95 97 p2824
    have v1837:= L4 F 31 87 95 97 p2826
    have v180:= L4 F 79 87 91 95 p2834
    have v112:= L8 F 32 80 88 92 94 97 128 352 p2928
    have v230:= L2 F 329 353 p2947
    have v1041:= L2 F 333 353 p2948
    have v294:= L5 F 100 102 106 114 354 (fun u0 u1 u2 u3 u4 => p2994 h17 h33 u0 u1 u2 u3 u4)
    have v1612:= L2 F 259 355 p3005
    have v1701:= L2 F 283 355 p3011
    have v266:= L3 F 73 103 113 (fun u0 u1 u2 => p3180 u0 u1 h52 u2)
    have v265:= L3 F 73 101 113 (fun u0 u1 u2 => p3190 u0 u1 h52 u2)
    have v22:= L3 F 73 113 121 (fun u0 u1 u2 => p3199 u0 h52 u1 u2)
    have v1580:= L3 F 41 113 121 (fun u0 u1 u2 => p3200 u0 h52 u1 u2)
    have v410:= L3 F 113 121 233 (fun u0 u1 u2 => p3201 h52 u0 u1 u2)
    have v9:= L3 F 41 73 113 (fun u0 u1 u2 => p3202 u0 u1 h52 u2)
    have v1869:= L3 F 73 113 233 (fun u0 u1 u2 => p3203 u0 h52 u1 u2)
    have v215:= L3 F 41 113 233 (fun u0 u1 u2 => p3204 u0 h52 u1 u2)
    have v154:= L3 F 41 73 121 (fun u0 u1 u2 => p3205 u0 u1 h52 u2)
    have v1584:= L3 F 113 233 241 (fun u0 u1 u2 => p3217 h52 u0 u1 u2)
    have v1803:= L4 F 77 107 109 113 p3320
    have v133:= L4 F 77 109 113 125 p3337
    have v218:= L4 F 45 109 113 125 p3338
    have v1885:= L4 F 109 113 125 237 p3339
    have v83:= L4 F 45 77 109 113 p3340
    have v158:= L4 F 77 109 113 237 p3341
    have v1561:= L4 F 45 109 113 237 p3342
    have v1556:= L4 F 45 77 109 237 p3352
    have v1294:= L4 F 79 107 111 113 p3391
    have v794:= L4 F 79 111 113 127 p3398
    have v87:= L4 F 47 79 111 113 p3401
    have v1686:= L3 F 109 111 113 (fun u0 u1 u2 => p3461 h52 u0 u1 u2)
    have v998:= L3 F 111 113 129 (fun u0 u1 u2 => p3466 h52 u0 u1 u2)
    have v996:= L3 F 109 113 129 (fun u0 u1 u2 => p3476 h52 u0 u1 u2)
    have v45:= L8 F 48 80 108 110 113 128 240 368 p3498
    have v640:= L2 F 273 369 p3507
    have v68:= L2 F 281 369 p3509
    have v233:= L2 F 329 369 p3521
    have v1744:= L2 F 341 369 p3524
    have v223:= L2 F 353 369 p3527
    have v565:= L4 F 55 87 115 119 p3702
    have v256:= L3 F 113 127 129 (fun u0 u1 u2 => p4058 h32 u0 u1 u2)
    have v227:= L3 F 113 125 129 (fun u0 u1 u2 => p4068 h32 u0 u1 u2)
    have v85:= L3 F 97 113 129 (fun u0 u1 u2 => p4079 h32 u0 u1 u2)
    have v23:= L3 F 137 153 169 p4307
    have v287:= L3 F 137 153 201 p4308
    have v143:= L3 F 137 169 201 p4310
    have v1719:= L3 F 141 157 173 p4401
    have v1407:= L3 F 141 157 205 p4402
    have v65:= L3 F 141 173 205 p4404
    have v224:= L3 F 143 159 207 p4440
    have v209:= L2 F 141 143 p4482
    have v155:= L2 F 137 143 p4486
    have v140:= L2 F 143 161 p4489
    have v213:= L2 F 143 177 p4491
    have v153:= L2 F 143 209 p4492
    have v76:= L2 F 137 141 p4496
    have v210:= L2 F 141 161 p4499
    have v276:= L2 F 141 177 p4501
    have v157:= L2 F 141 209 p4502
    have v502:= L2 F 137 161 p4505
    have v75:= L2 F 137 177 p4507
    have v78:= L2 F 137 209 p4508
    have v1255:= L2 F 161 177 p4510
    have v152:= L2 F 161 209 p4511
    have v105:= L2 F 177 209 p4512
    have v373:= L4 F 21 149 153 181 p4598
    have v99:= L5 F 20 149 156 180 212 (fun u0 u1 u2 u3 u4 => p4611 u0 h66 h73 u1 u2 u3 u4)
    have v246:= L5 F 20 149 152 180 212 (fun u0 u1 u2 u3 u4 => p4612 u0 h66 h73 u1 u2 u3 u4)
    have v1856:= L4 F 151 153 183 215 p4635
    have v1879:= L4 F 23 151 153 183 p4636
    have v634:= L4 F 23 151 153 215 p4637
    have v63:= L5 F 22 151 158 182 214 (fun u0 u1 u2 u3 u4 => p4658 u0 h67 h73 u1 u2 u3 u4)
    have v59:= L6 F 24 136 148 153 160 216 (fun u0 u1 u2 u3 u4 u5 => p4706 u0 u1 u2 u3 u4 h92 u5)
    have v34:= L6 F 24 136 150 153 160 216 (fun u0 u1 u2 u3 u4 u5 => p4707 u0 u1 u2 u3 u4 h92 u5)
    have v202:= L6 F 136 148 150 153 160 216 (fun u0 u1 u2 u3 u4 u5 => p4712 u0 u1 u2 u3 u4 h92 u5)
    have v1019:= L2 F 157 159 p4720
    have v95:= L4 F 156 158 186 218 (fun u0 u1 u2 u3 => p4757 h69 h73 u0 u1 u2 u3)
    have v619:= L3 F 149 157 221 p4771
    have v247:= L7 F 28 140 148 157 160 188 220 p4799
    have v1571:= L3 F 151 159 191 p4825
    have v1610:= L3 F 151 159 223 p4826
    have v1753:= L2 F 159 161 (fun u0 u1 => p4864 u0 u1 h112)
    have v17:= L2 F 153 161 (fun u0 u1 => p4880 u0 u1 h112)
    have v21:= L2 F 161 193 (fun u0 u1 => p4885 u0 u1 h112)
    have v291:= L4 F 165 169 173 181 p4964
    have v442:= L4 F 37 165 169 181 p4970
    have v1659:= L4 F 36 165 172 180 (fun u0 u1 u2 u3 => p4985 u0 h66 h81 u1 u2 u3 h114)
    have v1886:= L4 F 167 169 175 183 p5002
    have v1467:= L4 F 39 167 169 175 p5005
    have v1878:= L4 F 39 167 169 183 p5008
    have v305:= L4 F 38 167 174 182 (fun u0 u1 u2 u3 => p5032 u0 h67 h81 u1 u2 u3 h115)
    have v1811:= L4 F 165 167 169 233 p5048
    have v58:= L6 F 40 136 164 169 176 232 (fun u0 u1 u2 u3 u4 u5 => p5080 u0 u1 u2 u3 u4 h92 u5)
    have v38:= L6 F 40 136 166 169 176 232 (fun u0 u1 u2 u3 u4 u5 => p5081 u0 u1 u2 u3 u4 h92 u5)
    have v462:= L6 F 40 136 164 166 169 232 (fun u0 u1 u2 u3 u4 u5 => p5082 u0 u1 u2 u3 u4 h92 u5)
    have v290:= L7 F 44 140 164 173 176 188 236 p5173
    have v238:= L7 F 44 140 170 173 176 188 236 p5175
    have v237:= L4 F 167 171 175 239 p5200
    have v297:= L7 F 46 142 166 175 176 190 238 p5219
    have v189:= L3 F 169 175 177 p5234
    have v179:= L3 F 175 177 241 p5240
    have v1238:= L3 F 169 173 177 p5244
    have v1690:= L3 F 173 177 193 p5247
    have v212:= L3 F 169 177 193 p5253
    have v70:= L3 F 169 177 241 p5256
    have v211:= L3 F 177 193 241 p5259
    have v120:= L4 F 149 165 181 245 p5350
    have v1573:= L4 F 55 151 183 191 p5393
    have v317:= L4 F 151 167 183 247 p5395
    have v460:= L4 F 55 151 167 183 p5396
    have v221:= L3 F 187 189 193 (fun u0 u1 u2 => p5500 u0 u1 u2 h126)
    have v1400:= L3 F 181 187 189 (fun u0 u1 u2 => p5504 u0 u1 u2 h126)
    have v111:= L3 F 181 189 193 (fun u0 u1 u2 => p5514 u0 u1 u2 h126)
    have v1717:= L4 F 157 173 189 193 p5516
    have v84:= L3 F 173 189 193 (fun u0 u1 u2 => p5517 u0 u1 u2 h126)
    have v147:= L3 F 157 189 193 (fun u0 u1 u2 => p5519 u0 u1 u2 h126)
    have v568:= L3 F 173 181 189 (fun u0 u1 u2 => p5523 u0 u1 u2 h126)
    have v1605:= L3 F 61 173 189 (fun u0 u1 u2 => p5530 u0 u1 u2 h126)
    have v289:= L3 F 187 191 193 (fun u0 u1 u2 => p5543 u0 u1 u2 h127)
    have v57:= L3 F 183 191 193 (fun u0 u1 u2 => p5547 u0 u1 u2 h127)
    have v69:= L3 F 175 191 193 (fun u0 u1 u2 => p5550 u0 u1 u2 h127)
    have v282:= L3 F 159 191 193 (fun u0 u1 u2 => p5552 u0 u1 u2 h127)
    have v1826:= L3 F 183 187 191 (fun u0 u1 u2 => p5557 u0 u1 u2 h127)
    have v1816:= L3 F 175 187 191 (fun u0 u1 u2 => p5560 u0 u1 u2 h127)
    have v614:= L3 F 175 183 191 (fun u0 u1 u2 => p5566 u0 u1 u2 h127)
    have v1814:= L3 F 159 175 191 (fun u0 u1 u2 => p5571 u0 u1 u2 h127)
    have v841:= L3 F 63 175 191 (fun u0 u1 u2 => p5573 u0 u1 u2 h127)
    have v1635:= L3 F 189 191 193 (fun u0 u1 u2 => p5587 h32 u0 u1 u2)
    have v40:= L5 F 160 176 188 190 193 (fun u0 u1 u2 u3 u4 => p5624 u0 u1 h92 u2 u3 u4 h128)
    have v637:= L5 F 72 136 201 216 232 (fun u0 u1 u2 u3 u4 => p5810 u0 u1 h98 h99 u2 u3 u4)
    have v123:= L5 F 72 136 201 208 232 (fun u0 u1 u2 u3 u4 => p5811 u0 u1 h98 h99 u2 u3 u4)
    have v1758:= L5 F 72 136 201 208 216 (fun u0 u1 u2 u3 u4 => p5812 u0 u1 h98 h99 u2 u3 u4)
    have v636:= L5 F 72 201 208 216 232 (fun u0 u1 u2 u3 u4 => p5813 u0 h98 h99 u1 u2 u3 u4)
    have v132:= L5 F 136 201 208 216 232 (fun u0 u1 u2 u3 u4 => p5814 u0 h98 h99 u1 u2 u3 u4)
    have v286:= L5 F 76 140 205 208 236 (fun u0 u1 u2 u3 u4 => p5904 u0 u1 h98 h101 u2 u3 u4)
    have v285:= L5 F 76 140 205 208 220 (fun u0 u1 u2 u3 u4 => p5905 u0 u1 h98 h101 u2 u3 u4)
    have v260:= L5 F 76 205 208 220 236 (fun u0 u1 u2 u3 u4 => p5906 u0 h98 h101 u1 u2 u3 u4)
    have v1585:= L5 F 140 205 208 220 236 (fun u0 u1 u2 u3 u4 => p5907 u0 h98 h101 u1 u2 u3 u4)
    have v1599:= L3 F 205 221 237 (fun u0 u1 u2 => p5910 u0 u1 u2 h126)
    have v1727:= L5 F 78 142 207 222 238 (fun u0 u1 u2 u3 u4 => p5946 u0 u1 h99 h101 u2 u3 u4)
    have v208:= L5 F 78 142 207 208 238 (fun u0 u1 u2 u3 u4 => p5949 u0 u1 h99 h101 u2 u3 u4)
    have v142:= L5 F 78 142 207 208 222 (fun u0 u1 u2 u3 u4 => p5950 u0 u1 h99 h101 u2 u3 u4)
    have v292:= L5 F 78 207 208 222 238 (fun u0 u1 u2 u3 u4 => p5951 u0 h99 h101 u1 u2 u3 u4)
    have v368:= L3 F 205 207 209 p5959
    have v55:= L2 F 207 209 (fun u0 u1 => p5966 u0 u1 h112)
    have v1696:= L3 F 207 209 241 p5968
    have v32:= L2 F 205 209 (fun u0 u1 => p5976 u0 u1 h112)
    have v268:= L3 F 205 209 241 p5978
    have v167:= L2 F 201 209 (fun u0 u1 => p5982 u0 u1 h112)
    have v177:= L3 F 201 209 241 p5984
    have v31:= L2 F 209 241 (fun u0 u1 => p5987 u0 h112 u1)
    have v1355:= L4 F 85 149 213 221 p6077
    have v1029:= L4 F 85 149 213 245 p6081
    have v1854:= L5 F 84 213 216 220 244 (fun u0 u1 u2 u3 u4 => p6087 u0 h98 h105 u1 u2 u3 u4)
    have v311:= L4 F 151 215 223 247 p6120
    have v933:= L5 F 86 150 215 216 246 (fun u0 u1 u2 u3 u4 => p6129 u0 u1 h99 h105 u2 u3 u4)
    have v928:= L5 F 86 150 215 216 222 (fun u0 u1 u2 u3 u4 => p6131 u0 u1 h99 h105 u2 u3 u4)
    have v1828:= L5 F 86 215 216 222 246 (fun u0 u1 u2 u3 u4 => p6132 u0 h99 h105 u1 u2 u3 u4)
    have v934:= L3 F 215 223 247 (fun u0 u1 u2 => p6136 u0 u1 u2 h127)
    have v110:= L2 F 215 217 (fun u0 u1 => p6143 u0 u1 h112 h124)
    have v1810:= L3 F 153 215 217 (fun u0 u1 u2 => p6144 u0 u1 u2 h112)
    have v168:= L3 F 153 215 217 (fun u0 u1 u2 => p6149 u0 u1 u2 h124)
    have v378:= L3 F 89 215 217 (fun u0 u1 u2 => p6150 u0 u1 u2 h124)
    have v156:= L2 F 213 217 (fun u0 u1 => p6153 u0 u1 h112 h124)
    have v73:= L2 F 201 217 (fun u0 u1 => p6162 u0 u1 h112 h124)
    have v1608:= L3 F 153 201 217 (fun u0 u1 u2 => p6163 u0 u1 u2 h112)
    have v10:= L2 F 153 217 (fun u0 u1 => p6165 u0 u1 h112 h124)
    have v661:= L2 F 89 217 (fun u0 u1 => p6166 u0 u1 h112 h124)
    have v1532:= L3 F 153 201 217 (fun u0 u1 u2 => p6168 u0 u1 u2 h124)
    have v380:= L3 F 89 201 217 (fun u0 u1 u2 => p6169 u0 u1 u2 h124)
    have v79:= L2 F 219 221 (fun u0 u1 => p6227 u0 u1 h112 h126)
    have v134:= L2 F 213 221 (fun u0 u1 => p6241 u0 u1 h112 h126)
    have v64:= L2 F 205 221 (fun u0 u1 => p6244 u0 u1 h112 h126)
    have v53:= L2 F 157 221 (fun u0 u1 => p6247 u0 u1 h112 h126)
    have v107:= L2 F 93 221 (fun u0 u1 => p6248 u0 u1 h112 h126)
    have v186:= L2 F 219 223 (fun u0 u1 => p6270 u0 u1 h112 h127)
    have v136:= L2 F 215 223 (fun u0 u1 => p6274 u0 u1 h112 h127)
    have v39:= L2 F 207 223 (fun u0 u1 => p6277 u0 u1 h112 h127)
    have v137:= L2 F 159 223 (fun u0 u1 => p6280 u0 u1 h112 h127)
    have v48:= L2 F 95 223 (fun u0 u1 => p6281 u0 u1 h112 h127)
    have v1818:= L3 F 209 221 223 (fun u0 u1 u2 => p6312 u0 u1 u2 h112)
    have v1820:= L3 F 209 217 221 (fun u0 u1 u2 => p6326 u0 u1 u2 h112)
    have v104:= L5 F 96 160 208 216 220 (fun u0 u1 u2 u3 u4 => p6346 u0 u1 u2 u3 u4 h112 h128)
    have v44:= L5 F 96 160 208 216 222 (fun u0 u1 u2 u3 u4 => p6347 u0 u1 u2 u3 u4 h112 h128)
    have v49:= L5 F 96 160 208 220 222 (fun u0 u1 u2 u3 u4 => p6348 u0 u1 u2 u3 u4 h112 h128)
    have v113:= L5 F 96 160 216 220 222 (fun u0 u1 u2 u3 u4 => p6349 u0 u1 u2 u3 u4 h112 h128)
    have v1859:= L5 F 96 208 216 220 222 (fun u0 u1 u2 u3 u4 => p6351 u0 u1 u2 u3 u4 h112 h128)
    have v171:= L5 F 160 208 216 220 222 (fun u0 u1 u2 u3 u4 => p6352 u0 u1 u2 u3 u4 h112 h128)
    have v1870:= L3 F 201 233 241 (fun u0 u1 u2 => p6516 u0 u1 u2 h124)
    have v562:= L3 F 169 233 241 (fun u0 u1 u2 => p6517 u0 u1 u2 h124)
    have v235:= L2 F 233 241 (fun u0 u1 => p6518 h52 u0 u1 h124)
    have v371:= L4 F 169 201 233 241 p6519
    have v1849:= L3 F 169 201 233 (fun u0 u1 u2 => p6522 u0 u1 u2 h124)
    have v1867:= L2 F 201 233 (fun u0 u1 => p6523 h52 u0 u1 h124)
    have v119:= L3 F 205 237 241 (fun u0 u1 u2 => p6598 u0 u1 u2 h126)
    have v255:= L3 F 173 237 241 (fun u0 u1 u2 => p6599 u0 u1 u2 h126)
    have v654:= L3 F 109 237 241 (fun u0 u1 u2 => p6600 u0 u1 u2 h126)
    have v283:= L3 F 173 205 237 (fun u0 u1 u2 => p6610 u0 u1 u2 h126)
    have v1570:= L3 F 109 205 237 (fun u0 u1 u2 => p6611 u0 u1 u2 h126)
    have v1568:= L3 F 109 173 237 (fun u0 u1 u2 => p6612 u0 u1 u2 h126)
    have v72:= L3 F 207 239 241 (fun u0 u1 u2 => p6631 u0 u1 u2 h127)
    have v139:= L3 F 175 239 241 (fun u0 u1 u2 => p6632 u0 u1 u2 h127)
    have v125:= L3 F 111 239 241 (fun u0 u1 u2 => p6633 u0 u1 u2 h127)
    have v236:= L3 F 175 207 239 (fun u0 u1 u2 => p6653 u0 u1 u2 h127)
    have v122:= L3 F 111 207 239 (fun u0 u1 u2 => p6654 u0 u1 u2 h127)
    have v797:= L3 F 111 175 239 (fun u0 u1 u2 => p6655 u0 u1 u2 h127)
    have v161:= L6 F 112 176 208 232 236 241 (fun u0 u1 u2 u3 u4 u5 => p6700 u0 u1 u2 u3 u4 u5 h128)
    have v1695:= L6 F 112 176 208 232 238 241 (fun u0 u1 u2 u3 u4 u5 => p6701 u0 u1 u2 u3 u4 u5 h128)
    have v343:= L6 F 176 208 232 236 238 241 (fun u0 u1 u2 u3 u4 u5 => p6706 u0 u1 u2 u3 u4 u5 h128)
    have v135:= L2 F 213 245 (fun u0 u1 => p6768 u0 u1 h124 h126)
    have v29:= L2 F 181 245 (fun u0 u1 => p6769 u0 u1 h124 h126)
    have v199:= L2 F 117 245 (fun u0 u1 => p6770 u0 u1 h124 h126)
    have v41:= L2 F 215 247 (fun u0 u1 => p6801 u0 u1 h124 h127)
    have v46:= L2 F 183 247 (fun u0 u1 => p6802 u0 u1 h124 h127)
    have v102:= L2 F 119 247 (fun u0 u1 => p6803 u0 u1 h124 h127)
    have v27:= L4 F 120 216 232 244 (fun u0 u1 u2 u3 => p6873 u0 h92 u1 u2 u3 h124 h128)
    have v26:= L4 F 120 216 232 246 (fun u0 u1 u2 u3 => p6874 u0 h92 u1 u2 u3 h124 h128)
    have v200:= L4 F 120 216 244 246 (fun u0 u1 u2 u3 => p6876 u0 h92 u1 u2 u3 h124 h128)
    have v278:= L4 F 120 232 244 246 (fun u0 u1 u2 u3 => p6877 u0 h92 u1 u2 u3 h124 h128)
    have v475:= L4 F 216 232 244 246 (fun u0 u1 u2 u3 => p6879 h92 u0 u1 u2 u3 h124 h128)
    have v1545:= L2 F 219 251 (fun u0 u1 => p6882 u0 u1 h126 h127)
    have v264:= L2 F 187 251 (fun u0 u1 => p6883 u0 u1 h126 h127)
    have v296:= L3 F 221 245 251 (fun u0 u1 u2 => p6929 u0 u1 u2 h126)
    have v1824:= L3 F 189 221 251 (fun u0 u1 u2 => p6935 u0 u1 u2 h126)
    have v175:= L3 F 221 237 245 (fun u0 u1 u2 => p6948 u0 u1 u2 h126)
    have v244:= L3 F 189 221 245 (fun u0 u1 u2 => p6951 u0 u1 u2 h126)
    have v678:= L3 F 125 221 245 (fun u0 u1 u2 => p6952 u0 u1 u2 h126)
    have v680:= L3 F 125 189 245 (fun u0 u1 u2 => p6953 u0 u1 u2 h126)
    have v685:= L3 F 125 189 221 (fun u0 u1 u2 => p6957 u0 u1 u2 h126)
    have v1099:= L5 F 124 188 220 236 244 (fun u0 u1 u2 u3 u4 => p6958 u0 u1 u2 u3 u4 h126 h128)
    have v245:= L5 F 124 188 220 236 250 (fun u0 u1 u2 u3 u4 => p6960 u0 u1 u2 u3 u4 h126 h128)
    have v1399:= L5 F 124 188 220 244 250 (fun u0 u1 u2 u3 u4 => p6961 u0 u1 u2 u3 u4 h126 h128)
    have v900:= L3 F 191 223 251 (fun u0 u1 u2 => p6987 u0 u1 u2 h127)
    have v121:= L3 F 223 239 247 (fun u0 u1 u2 => p6990 u0 u1 u2 h127)
    have v219:= L3 F 191 223 247 (fun u0 u1 u2 => p6993 u0 u1 u2 h127)
    have v589:= L5 F 126 190 222 238 246 (fun u0 u1 u2 u3 u4 => p7001 u0 u1 u2 u3 u4 h127 h128)
    have v295:= L5 F 126 190 222 238 250 (fun u0 u1 u2 u3 u4 => p7002 u0 u1 u2 u3 u4 h127 h128)
    have v1825:= L5 F 126 190 222 246 250 (fun u0 u1 u2 u3 u4 => p7003 u0 u1 u2 u3 u4 h127 h128)
    have v262:= L4 F 21 97 149 193 (fun u0 u1 u2 u3 => p7622 u0 h32 u1 u2 u3 h112)
    have v1514:= L4 F 23 97 151 193 (fun u0 u1 u2 u3 => p8325 u0 h32 u1 u2 u3 h112)
    have v337:= L5 F 25 97 113 153 241 (fun u0 u1 u2 u3 u4 => p9216 u0 u1 u2 u3 h112 u4)
    have v257:= L4 F 73 97 193 201 (fun u0 u1 u2 u3 => p14803 h32 u0 u1 u2 u3 h112)
    have v1052:= L4 F 77 97 193 205 (fun u0 u1 u2 u3 => p14842 h32 u0 u1 u2 u3 h112)
    have v166:= L4 F 85 97 193 213 (fun u0 u1 u2 u3 => p14893 h32 u0 u1 u2 u3 h112)
    have v1516:= L4 F 87 97 193 215 (fun u0 u1 u2 u3 => p14908 h32 u0 u1 u2 u3 h112)
    have v1113:= L4 F 97 109 193 237 (fun u0 u1 u2 u3 => p14960 h32 u0 u1 u2 h112 u3)
    have v1071:= L4 F 97 111 193 239 (fun u0 u1 u2 u3 => p14961 h32 u0 u1 u2 h112 u3)
    have v1124:= L3 F 97 125 193 (fun u0 u1 u2 => p14967 h32 u0 u1 u2 h112 h126)
    have v339:= L4 F 97 113 121 241 (fun u0 u1 u2 u3 => p16858 u0 u1 u2 h112 u3 h124)
    have v3:= L2 F 24 152 (fun u0 u1 => p17171 u0 u1 h97)
    have v2:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
    have v14:= L2 F 44 172 (fun u0 u1 => p17240 u0 u1 h97)
    have v1559:= L4 F 44 76 172 204 p17242
    have v1557:= L4 F 44 112 172 240 p17247
    have v16:= L2 F 46 174 (fun u0 u1 => p17255 u0 u1 h97)
    have v20:= L2 F 52 180 (fun u0 u1 => p17269 u0 u1 h97)
    have v4:= L2 F 54 182 (fun u0 u1 => p17282 u0 u1 h97)
    have v19:= L2 F 72 200 (fun u0 u1 => p17306 u0 h97 u1)
    have v7:= L2 F 76 204 (fun u0 u1 => p17308 u0 h97 u1)
    have v18:= L2 F 78 206 (fun u0 u1 => p17310 u0 h97 u1)
    have v239:= L2 F 84 212 (fun u0 u1 => p17312 u0 h97 u1)
    have v28:= L2 F 86 214 (fun u0 u1 => p17314 u0 h97 u1)
    have v1:= L2 F 112 240 (fun u0 u1 => p17318 u0 h97 u1)
    have v377:= L4 F 72 86 200 214 p17328
    have v1555:= L4 F 76 112 204 240 p17338
    have v172:= R (R v38 v562 116) v70 88
    have v284:= R (R v28 v632 43) v634 107
    have v116:= R (R v95 v282 79) v289 93
    have v220:= R v40 v116 95
    have v216:= R (R (R (R v1557 (R v1555 v1556 38) 22) (R (R v1559 v158 38) v1561 22) 56) v1568 86) v1570 102
    have v252:= R (R v26 v41 123) v168 108
    have v35:= R v14 (R v20 (R v1659 v1660 18) 26) 22
    have v82:= R (R v40 v84 94) v1690 88
    have v71:= R v1695 v31 104
    have v124:= R v293 (R v288 v1707 129) 141
    have v248:= R v278 v29 122
    have v240:= R (R v117 v1654 31) v30 24
    have v100:= R v1859 (R v113 v152 80) 104
    have v51:= R v2 v58 84
    have v145:= R v7 (R v285 v32 104) 102
    have v141:= R v18 v142 103
    have v126:= R v71 v139 119
    have v118:= R v19 (R v637 (R v636 v78 104) 68) 100
    have v187:= R v16 (R v305 v170 19) 23
    have v178:= R v123 v177 104
    have v207:= R v19 (R v178 v371 116) 100
    have v0:= R v239 (R (R v239 (R (R v1854 v135 122) v156 108) 106) v134 110) 106
    have v279:= R v19 (R (R v123 v75 68) v105 104) 100
    have v109:= R v28 (R (R v1828 v136 111) v41 123) 107
    have v231:= R v7 (R v260 v32 104) 102
    have v89:= R (R v63 v1610 79) v284 11
    have v250:= R v185 v1805 151
    have v33:= R v26 v46 123
    have v127:= R v278 v46 123
    have v80:= R v18 (R (R v292 (R v1727 v153 71) 104) v39 111) 103
    have v128:= R (R (R (R v2 v207 84) v194 20) v54 36) v103 68
    have v146:= R v49 (R (R v95 v186 109) (R (R v49 v137 111) v1753 80) 79) 111
    have v61:= R v18 (R (R (R v292 v1696 104) v72 119) v39 111) 103
    have v275:= R v51 v35 82
    have v190:= R v144 v1832 136
    have v6:= R (R v19 v1867 100) v1869 36
    have v37:= R (R (R (R v132 v167 104) v1849 116) v143 68) v73 108
    have v5:= R v19 (R v118 v73 108) 100
    have v36:= R v4 v187 27
    have v281:= R (R (R v19 (R v3 (R (R (R v1758 v167 104) v287 68) v73 108) 76) 100) v194 12) v195 36
    have v165:= R v144 v639 136
    have v222:= R v144 v640 136
    have v96:= R v216 v654 120
    have v217:= R (R (R v4 (R v3 v1879 76) 91) v284 27) v656 12
    have v101:= R v3 v217 76
    have v114:= R v0 (R (R v109 v24 43) v661 108) 42
    have v205:= R (R v169 v88 28) v56 11
    have v62:= R v205 v15 16
    have v243:= R (R v27 (R v4 (R (R (R v3 (R v28 v62 43) 12) v110 107) v10 76) 27) 108) v127 91
    have v225:= R (R v40 (R (R (R (R v146 (R v2 (R (R (R v40 (R v58 (R v35 v84 86) 82) 94) v78 68) v152 80) 84) 104) v111 90) v147 78) v221 93) 94) v21 80
    have v67:= R v7 (R v231 v64 110) 102
    have v234:= R v106 (R v14 v50 22) 6
    have v159:= R (R v116 v53 78) v79 109
    have v258:= R (R (R (R (R v0 (R (R (R (R (R v7 (R (R (R v234 v82 86) v12 34) v116 95) 38) v53 78) v64 102) v107 46) v79 109) 42) v21 80) (R (R (R v40 (R v243 v244 122) 94) v891 140) v159 95) 166) v21 80) v114 44
    have v261:= R v1 (R (R v0 (R (R (R (R (R v2 (R (R (R v225 (R (R (R (R (R (R v38 (R (R (R (R v49 (R v104 (R v146 (R v3 (R (R (R (R (R v247 (R v246 v203 10) 74) v248 90) v263 14) v156 106) v219 123) 12) 78) 108) 111) v23 76) v76 70) v78 104) 68) v36 83) v57 91) v69 87) v289 93) v1635 94) 95) v258 110) (R v2 (R (R (R v67 (R (R v14 (R (R v82 (R (R (R (R (R v245 (R v38 (R (R v49 v78 104) v900 111) 68) 125) v36 83) v159 110) v57 91) v69 87) 95) v84 94) 86) v83 22) 38) v96 118) v21 80) 84) 54) 84) v9 20) v6 116) (R (R v1 (R (R (R (R (R (R (R (R (R v27 (R v26 (R (R (R v40 (R v100 v219 111) 95) v678 110) v680 94) 123) 122) v21 80) (R (R (R v3 (R v28 (R (R (R (R v18 (R v225 (R (R (R v4 (R v16 (R (R (R (R v169 (R v45 v68 184) 140) v87 55) v56 11) v88 28) 23) 27) v69 87) v57 91) 95) 39) (R (R (R v49 v39 111) v55 104) v21 80) 103) (R (R (R (R v220 v53 78) v685 94) v79 109) v21 80) 110) v15 16) 43) 12) v110 107) v10 76) 108) v9 20) v6 116) (R (R (R (R (R (R v14 (R v7 (R v286 v65 70) 102) 86) v218 22) v133 38) v1885 118) (R v7 v32 102) 104) v133 38) 54) v227 64) v30 24) v25 40) 56) v114 44) 62) v21 80) 42) v25 40) 56
    have v277:= R v5 v6 116
    have v197:= R v99 (R v20 v90 26) 10
    have v280:= R (R v19 v37 100) v54 36
    have v47:= R v7 (R v286 (R v285 v1599 110) 118) 102
    have v249:= R (R v1 (R v277 (R v1 (R (R (R (R v1 v277 56) (R v261 (R v1 (R v0 (R (R (R (R (R (R v2 (R (R v1 (R v261 (R (R (R (R (R (R (R v0 (R (R (R v45 (R (R v80 (R (R v16 (R (R (R v40 (R v14 (R (R (R (R v145 (R v51 v76 68) 70) v35 82) (R (R (R (R (R (R (R (R v13 (R (R v106 v50 6) v92 166) 164) (R (R (R v228 (R v112 v1041 176) 166) v1044 47) v1046 37) 35) v1052 102) v12 34) v77 46) v163 44) v86 16) v257 100) 38) v111 90) 22) 94) v82 86) v69 95) 87) v87 23) 39) v1071 119) 55) (R v0 (R (R (R (R (R (R (R (R (R v243 (R (R (R v20 (R (R v7 (R v67 (R v145 (R (R v275 v76 68) v283 86) 70) 118) 102) (R v0 (R (R (R (R v1722 (R v112 (R v198 (R v13 (R (R (R v28 (R v109 (R v3 v168 76) 108) 107) v162 12) v1003 43) 35) 10) 47) 41) v12 34) v77 46) v163 44) 42) 38) 26) v29 90) v199 58) 122) v233 164) v223 176) v1744 170) v68 140) v163 44) v86 16) v257 100) v166 106) 42) 184) v258 110) 42) v30 24) v25 40) v85 64) v21 80) v6 116) v9 20) 48) 56) (R (R v67 (R (R v14 (R (R v82 (R (R (R (R (R (R v1 (R (R (R v231 (R (R v14 (R (R v245 (R (R v82 v116 95) v1545 109) 125) v84 94) 86) v83 22) 38) (R (R (R v14 (R v7 (R v145 v65 70) 102) 86) v133 38) v218 22) 62) v216 118) 56) (R v1099 (R v38 (R (R (R (R v247 v1717 94) v1719 70) (R (R (R v246 v262 10) v23 76) v29 90) 74) v263 14) 68) 122) 78) v36 83) v159 110) v57 91) v69 87) 95) v84 94) 86) v83 22) 38) v1113 118) 54) 84) v9 20) v6 116) v166 106) v1124 62) v21 80) 42) 56) 48) 36) (R (R (R (R v2 (R (R (R v3 (R (R v59 (R v34 (R (R (R v100 (R (R (R (R (R v63 (R v40 v57 95) 91) (R (R v95 v147 78) v221 93) 94) v136 107) v137 79) v186 109) 111) (R (R v0 (R (R (R (R v197 (R v220 v111 94) 90) v53 78) v134 106) v79 109) 42) v21 80) 110) v101 11) 75) 74) v10 108) 76) v21 80) v280 12) 84) v281 20) v103 68) (R (R (R v2 (R (R v0 (R (R (R v3 (R (R v59 (R v109 (R v34 (R (R (R (R (R v40 (R (R v63 v57 91) v282 79) 95) (R (R v99 v111 90) v147 78) 94) v1514 11) v1516 107) v262 10) 75) 43) 74) v10 108) 76) v21 80) v166 106) 42) v280 12) 84) v281 20) v103 68) 48) 4) v22 60) 56) 36) 56) (R (R v1 (R (R v2 (R (R v279 v215 116) (R (R (R v2 (R v1 v9 56) 20) v211 120) v212 84) 36) 20) v212 84) 56) v211 120) 88
    have v148:= R (R v95 v53 78) v79 109
    have v8:= R v28 (R v109 v110 108) 107
    have v150:= R (R v112 v176 47) v77 46
    have v272:= R v67 v96 118
    have v149:= R (R (R v44 (R v3 v10 76) 108) v15 12) v86 48
    have v254:= R v0 v197 42
    have v201:= R v4 (R (R v138 (R (R v589 v102 123) (R (R v63 v1571 79) v1573 91) 95) 59) v89 111) 27
    have v204:= R v34 (R v201 v101 11) 75
    have v115:= R v0 (R v4 (R v204 (R (R (R v597 (R (R v202 v203 74) v201 75) 10) v56 11) v88 28) 12) 27) 42
    have v74:= R (R v1647 v162 10) v605 28
    have v81:= R v0 (R v3 (R (R (R v0 (R v3 (R (R v20 (R (R v200 (R (R v4 v205 27) v46 91) 123) v29 122) 90) v74 26) 12) 42) v15 16) v643 44) 12) 42
    have v232:= R (R v0 (R v5 (R (R v8 (R (R v13 (R (R (R (R (R v26 (R (R (R v8 (R v0 (R (R v115 (R (R (R v113 (R v228 v107 46) 110) v229 37) v48 111) 47) v150 48) 42) 43) (R (R (R v743 (R v204 v229 47) 37) v15 12) v747 6) 16) v41 107) 123) v52 140) v92 166) v230 176) v151 171) 164) v24 44) 43) v12 34) 36) 42) v37 100
    have v274:= R v18 (R (R (R v141 (R (R v80 (R (R v2 (R (R v38 v36 83) v33 91) 84) v236 87) 119) v155 68) 71) v39 111) v55 104) 103
    have v253:= R v18 (R (R (R v141 (R v44 v140 80) 71) v55 104) v39 111) 103
    have v267:= R v1 (R (R v5 (R (R (R v0 (R (R v0 (R v1 (R (R v5 (R (R (R v2 (R (R (R (R v8 (R (R (R v0 (R v1 (R (R v5 (R (R (R v2 (R (R (R (R v8 (R (R (R (R v0 (R v1 (R (R v5 (R (R (R v2 (R (R (R (R v8 (R (R (R (R v13 (R (R (R v45 (R v81 (R (R (R v38 (R v36 (R (R v80 (R (R (R (R v2 (R (R (R v27 (R (R v51 (R (R v232 (R v35 (R (R (R v1585 v283 118) v65 70) v64 110) 86) 102) v29 90) 82) v33 91) 122) v23 68) v17 80) 84) (R v16 (R (R v0 (R v5 (R (R v8 (R (R v13 (R (R (R (R (R (R (R v4 (R (R v3 v62 12) v232 76) 27) (R (R v297 v1886 83) v614 95) 91) v32 102) v78 68) v153 71) v152 80) v52 140) 164) v24 44) 43) v12 34) 36) 42) v37 100) 87) 104) v794 63) v87 23) 39) v797 119) 87) 83) v33 91) v23 68) 76) 55) v233 184) v52 140) 164) (R v1 (R (R v5 (R (R v0 (R v8 (R (R (R (R (R v18 (R v80 (R (R (R (R v141 (R v45 (R (R (R (R (R v44 (R v171 (R (R v148 (R (R v112 (R v222 (R (R (R (R (R v124 v1835 45) v1837 15) v1839 29) v1841 14) v259 2) 6) 47) v77 46) 93) v149 16) 110) 48) v223 176) v224 79) v164 7) v140 80) 184) 71) v122 55) v55 104) v39 111) 119) 103) v226 3) v11 39) v30 24) v24 44) 43) 42) v25 40) 36) v6 116) 56) 35) v30 24) v24 44) 43) v22 60) v25 40) v37 100) 84) v9 20) v12 34) 36) v6 116) 56) 42) (R (R v274 (R (R v13 (R (R (R (R (R (R (R v81 (R (R (R v27 (R v26 (R (R v38 (R (R (R v4 (R v20 (R (R (R (R v4 (R (R (R v8 (R v0 (R (R (R v44 (R (R v115 v121 119) v48 47) 111) v240 63) v150 48) 42) 43) v17 80) v41 107) 27) (R (R v149 (R v34 v89 75) 111) v15 12) 16) (R v20 (R v4 (R (R v8 (R v81 (R (R (R (R (R (R (R (R v36 (R v4 (R v8 (R v81 (R (R (R v14 (R (R v0 (R (R (R v117 (R v269 (R (R (R (R v238 (R (R v115 (R (R v100 v48 111) (R (R (R (R (R v297 (R v295 (R (R (R v290 (R v27 v1811 116) 82) v296 122) v1824 94) 125) 83) v1818 111) v1820 108) v157 70) v153 71) 110) 47) v237 119) 85) v1605 94) v841 95) v240 63) 30) 31) (R (R v117 v91 31) v93 24) 23) v150 48) 42) v30 24) 86) v17 80) v23 68) 76) 43) 27) 87) v157 70) (R (R (R (R v860 (R (R v20 (R v0 (R v34 (R v59 (R (R (R (R v100 (R (R (R v63 (R (R v200 (R (R v198 v199 58) v135 106) 122) v46 123) 91) v136 107) v137 79) 111) (R v0 (R v20 (R (R (R v99 v134 106) v53 78) v90 10) 26) 42) 110) v90 10) v101 11) 74) 75) 42) 26) v859 46) 37) v15 12) v86 48) v241 7) 16) v55 103) v158 118) v83 22) v17 80) v23 68) 76) 43) v242 28) 27) 26) 104) v242 28) 26) 27) v41 107) v29 90) 83) v33 91) 123) 122) v23 68) v17 80) 76) v151 171) v230 176) v94 167) v1680 170) v52 140) v1682 160) 164) v11 35) 39) v1686 55) 54) v249 96) v24 44) 43) v22 60) v25 40) v37 100) 84) v9 20) v12 34) 36) v6 116) 56) 42) (R (R (R (R (R v253 (R (R v13 (R (R (R (R (R v81 (R (R (R v27 (R v26 (R (R v51 (R v38 (R (R (R (R v4 (R v35 (R (R v104 (R v44 (R (R (R v202 v254 74) v89 75) v53 78) 111) 110) (R v36 (R (R (R v253 (R v8 (R (R (R (R v113 (R (R v295 v296 125) (R (R v148 v1814 79) v1816 93) 95) 110) (R (R v60 (R v115 v241 16) 7) v48 47) 111) (R (R (R (R (R v113 (R (R (R (R v106 (R v238 v50 22) 6) v244 94) v175 118) v107 46) 110) v237 85) v121 111) v157 70) v32 102) 119) v55 103) 43) 39) v17 80) v41 107) 87) 104) 86) 27) v41 107) v29 90) v135 106) 83) 82) v33 91) 123) 122) v23 68) v17 80) 76) v151 171) v94 167) v92 166) v52 140) 164) v11 35) 39) v85 48) v256 63) v996 54) v998 55) 64) v24 44) 43) v22 60) v25 40) v37 100) 84) v9 20) v12 34) 36) v6 116) 56) 42) (R (R (R v27 (R v26 (R (R v51 (R v3 (R (R (R v59 (R v34 (R (R (R (R v254 (R v63 v1019 79) 78) v101 11) v120 90) v1029 106) 75) 74) v17 80) v41 107) 76) 82) v33 91) 123) 122) v54 12) v103 68) 4) 42) v22 60) v9 20) 36) v6 116) 56
    have v192:= R v13 (R (R (R (R v4 (R v20 (R v127 v29 122) 90) 91) v62 27) v74 26) v52 140) 164
    have v66:= R v1 (R (R v5 (R (R v2 (R (R (R (R (R v0 (R (R (R v0 (R v1 (R (R v5 (R (R (R v2 (R (R (R (R v8 (R (R v267 (R (R v3 (R (R (R v192 (R v267 (R (R v3 (R v1 (R (R v5 (R (R (R v0 (R (R (R v2 (R (R (R (R v8 (R (R (R (R (R v18 (R v80 (R (R (R v142 (R (R (R (R (R (R (R (R (R (R v45 (R (R (R v49 (R v148 (R (R (R (R v2 v38 84) v36 83) (R (R v1825 v1826 95) v46 123) 91) v264 125) 93) 110) v85 48) v256 63) 64) (R v3 (R (R (R v0 (R (R (R (R v14 (R (R v20 (R v74 (R (R (R v165 (R (R (R (R v294 (R v288 v1612 129) 177) (R v1078 v196 41) 57) v1790 46) v259 2) 6) v1792 170) v162 10) 140) 26) (R (R v290 v291 82) v568 94) 90) 86) v83 22) v1803 53) v158 118) 42) v30 24) v15 16) 12) 54) (R (R (R v3 (R (R v2 (R v0 (R (R v222 (R (R (R v20 (R v58 (R v14 v291 86) 82) 90) v50 22) v74 26) 6) v68 140) 42) 84) v15 16) 12) v155 68) v164 7) 184) v224 79) v209 70) v164 7) v155 68) v140 80) v236 87) v122 55) 71) v55 104) v39 111) 119) 103) v226 3) v11 39) v30 24) v24 44) 43) v25 40) v265 50) v266 51) 84) v9 20) v12 34) 42) v156 106) v54 4) 36) v6 116) 56) 12) v10 76) 108) 35) v15 16) v54 4) 12) v10 76) 108) v24 44) 43) v22 60) v25 40) v37 100) 84) v9 20) v12 34) 36) v6 116) 56) 42) (R (R (R (R (R (R (R v18 (R v142 v39 111) 103) v105 104) v213 71) (R (R (R v16 (R v14 (R (R (R (R (R v8 (R (R v0 (R (R v13 (R (R v190 (R v149 (R (R v60 v39 103) v48 47) 111) 16) v94 167) 164) v24 44) 42) v11 35) 43) (R (R v3 (R (R v59 (R v34 (R v27 (R (R v4 (R (R v2 (R v462 (R v58 (R (R v187 v189 87) v460 91) 88) 83) 84) (R v35 v120 90) 82) 27) v33 91) 122) 75) 74) v10 108) 76) v54 12) 4) v50 6) v43 7) v87 55) 22) 23) v1238 86) v189 87) 39) v75 68) v105 104) v1255 80) 88) v12 34) 42) v30 24) v22 60) v25 40) v37 100) 84) v9 20) 36) v6 116) 56
    have v273:= R (R v7 (R (R v1 (R (R v5 (R (R v2 (R (R (R v51 (R v27 (R v47 (R (R v35 v65 86) v29 90) 70) 122) 82) v23 68) v22 60) 84) v9 20) 36) v6 116) 56) v32 104) 102) v66 38
    have v98:= R (R v7 (R (R (R v1 (R (R v5 (R (R (R v7 (R (R v1 (R (R v5 (R (R (R (R (R v7 (R (R v1 (R (R v1 (R (R v5 (R (R (R v274 (R (R v3 (R (R v8 (R v1 (R (R v5 (R (R (R (R (R (R (R (R v0 (R (R (R (R v26 (R (R (R (R v4 (R v62 (R (R (R (R (R (R v117 (R (R v138 (R (R v269 (R v1267 v1268 31) 28) (R v45 (R (R (R (R (R (R (R v294 (R v293 v1701 141) 177) (R v165 v1290 6) 14) v1294 53) v270 7) v180 45) v1298 15) v1300 29) 55) 30) 47) (R (R v564 v565 59) v196 41) 57) 31) v68 184) v271 171) v1311 160) v56 11) v88 28) 140) 27) v102 59) v41 107) v33 91) 123) v30 24) v249 96) v24 44) 42) v22 60) v25 40) v265 50) v266 51) v272 54) v66 38) v11 35) 36) v6 116) 56) 43) v15 16) 12) v273 76) 39) v22 60) v9 20) 36) v6 116) 56) (R (R (R v47 (R v104 v210 80) 70) v64 110) v85 48) 64) 56) v32 104) 102) v66 38) (R (R v3 (R (R (R (R v7 (R (R v1 (R (R (R v5 (R (R (R (R v0 (R v8 (R (R (R v47 (R (R (R (R v51 (R v35 (R v248 (R (R (R v4 (R v62 (R (R (R (R v165 (R v45 (R (R v7 (R v18 (R (R (R v47 (R v208 v209 71) 70) v122 119) v368 104) 103) 102) (R (R v138 v270 47) v11 35) 39) 55) 7) v68 184) v271 171) v56 11) 140) 27) v102 59) v46 91) 123) 90) 82) v65 86) v76 68) v1374 6) 70) v30 24) v24 44) 43) 42) v22 60) v25 40) v9 20) 36) v6 116) v272 54) 56) v32 104) 102) v66 38) v110 107) v15 16) 12) v10 76) 108) (R (R (R v47 (R (R (R (R (R (R v146 (R (R v275 (R (R v1399 v1400 94) v29 122) 90) v264 125) 93) v65 86) v1407 78) v76 68) v210 80) v64 110) 70) v85 48) v227 62) 64) v9 20) 36) v6 116) 56) v32 104) 102) v66 38) (R (R v3 (R v273 v10 108) 76) v54 12) 4) 36) v6 116) 56) (R v47 v276 70) 88) v32 104) 102) v66 38
    have v214:= R v19 (R v118 v1532 108) 100
    have v188:= R (R v132 v1608 108) v167 104
    have v191:= R (R v161 v255 118) v31 104
    have v183:= R (R v60 v11 35) v108 40
    have v173:= R (R v214 v215 116) v9 36
    have v193:= R (R (R v19 v178 100) v154 36) v235 116
    have v42:= R (R v1 v6 56) v235 120
    have v131:= R v7 (R v67 v119 118) 102
    have v206:= R (R v18 (R (R (R v60 v43 7) v11 35) v108 40) 39) (R (R v44 v48 111) (R v18 (R v60 v176 47) 39) 48) 47
    have v184:= R (R v13 v1542 35) v1005 4
    have v174:= R v1 (R (R (R (R v1 (R (R v2 (R (R (R v58 (R v1 (R v172 (R (R v0 (R v1 (R (R v7 (R (R v19 (R v207 v143 68) 100) (R (R (R (R (R (R (R v61 (R (R v71 (R (R (R v161 v31 104) (R (R v16 (R v36 (R (R (R v14 (R v35 (R (R (R (R (R v28 (R (R v28 (R (R v28 (R v928 (R v933 v934 123) 111) 107) v1856 75) 107) v1810 108) 107) (R (R (R (R (R (R v0 (R v7 (R (R (R (R v234 v255 86) v96 54) v160 40) v12 34) 38) 42) (R (R (R (R (R v49 (R (R (R (R v60 v250 167) v43 7) (R v183 (R (R (R (R (R v13 (R v124 v181 2) 4) v184 3) v94 164) v421 29) v182 15) 167) 31) v48 47) 111) v429 45) v431 14) (R v0 (R (R (R v7 (R (R v260 v119 118) v268 104) 102) v77 38) v561 110) 42) 48) (R (R v106 v107 46) v64 102) 110) 46) (R (R v16 (R (R (R v14 (R (R (R (R (R v400 (R v185 (R (R v13 (R v183 (R (R (R (R (R v124 v180 45) v181 2) v182 15) v392 14) v394 29) 47) 4) v184 3) 31) 30) v403 167) v92 164) v406 151) v408 150) 22) v93 24) v43 7) 23) v11 35) 166) v11 35) v442 18) v50 6) 43) v43 7) v93 24) v96 54) 90) 22) v125 55) v72 103) 91) 23) v188 100) 118) v191 86) 119) v126 87) 39) v31 104) v17 80) v23 68) v114 44) v160 40) v12 34) 36) 38) (R (R v161 v119 118) v268 104) 102) 120) 42) (R v2 (R (R v4 v1878 91) (R (R v16 v1467 87) v170 23) 27) 84) 19) 83) 120) 82) v23 68) v42 116) 84) (R (R v1 (R (R v28 (R (R v214 (R (R (R v61 (R (R v71 (R (R (R (R (R v16 (R (R (R v4 (R (R (R (R v206 v250 167) (R (R (R v16 (R v71 v179 88) 87) (R (R v16 v139 87) v91 23) 119) v91 23) 31) v251 19) v43 7) 27) v125 55) v72 103) 23) v11 35) v108 40) v33 91) v10 108) 119) v126 87) 39) v31 104) v17 80) 36) v948 24) 43) v252 107) 120) (R (R v193 (R v19 v287 100) 68) v154 36) 60) 20) 120) v42 116) (R (R (R (R (R (R (R v279 (R v2 (R v16 (R (R v47 (R (R v18 (R v208 v72 119) 103) (R v0 (R (R (R (R (R (R v28 (R (R (R (R (R v26 (R v13 (R v4 (R (R (R (R (R (R v1861 v91 31) v251 19) (R (R (R (R v34 v10 108) v17 80) v56 12) v217 75) 11) v1441 28) v1443 155) v102 59) 27) 164) 123) v33 91) v188 100) v10 108) v11 35) 43) v252 107) v195 4) v114 44) v160 40) v12 34) 42) 39) 38) v154 60) 23) 20) 36) v179 87) v70 84) v276 70) v213 71) v75 68) v105 104) 88) v42 116) 120
    have v97:= R v98 (R (R (R (R (R v104 v17 80) v10 108) (R (R (R v44 (R v174 (R (R (R (R (R v2 (R v26 (R v27 (R (R (R (R v343 v175 118) v121 119) v31 104) v70 88) 122) 123) 84) v173 20) v42 116) (R (R v118 v22 36) v410 116) 60) v10 108) 56) 111) v10 108) v17 80) 110) (R v174 (R (R (R (R (R (R v0 (R (R (R v2 (R (R (R v34 (R v172 (R v59 (R v27 (R v26 (R v58 (R (R (R (R (R v4 (R v171 (R v89 v311 107) 111) 27) (R (R v99 v619 78) v1355 106) 110) v317 91) v120 90) (R v0 (R (R v20 v373 90) v90 26) 42) 10) 82) 123) 122) 74) 83) 75) v70 88) v23 68) 84) v173 20) v42 116) 42) v17 80) v10 108) v31 104) v337 12) v339 60) 56) 48) v31 104) 120
    have v129:= R (R v3 (R v0 (R (R (R v19 (R v118 v1870 116) 100) v1778 36) (R (R (R (R v377 v378 107) v380 100) v382 36) v384 43) 108) 42) 12) v97 76
    exact finish (R v98 (R v61 (R v131 (R (R v8 (R (R (R v3 (R (R (R v0 (R (R v5 (R (R (R (R v0 (R v98 (R v131 (R (R v5 (R (R v8 (R v61 (R (R (R (R (R (R v3 (R (R (R v0 (R v98 (R v131 (R (R v5 (R (R v8 (R v61 (R (R (R (R (R v3 (R (R (R (R (R v20 (R v4 (R (R (R v127 (R v475 (R (R (R (R (R v13 (R v16 (R v14 (R (R (R v190 v50 6) v43 7) v93 24) 22) 23) 164) v191 86) v126 87) v73 100) (R (R (R v2 v193 20) v70 84) v75 68) 88) 108) 60) v46 123) v29 122) 91) 90) v62 27) v74 26) v15 16) v128 4) 12) v97 76) v129 44) v130 40) v11 35) 39) 43) v12 34) 36) v42 116) 38) 120) 42) (R (R (R v13 (R (R v132 (R (R (R v71 (R v61 (R (R (R (R (R (R (R v16 (R v206 v43 7) 23) v125 55) v72 103) v139 87) v31 104) v108 40) v11 35) 39) 119) v75 88) v502 80) 68) v73 108) 100) v506 167) v52 164) 140) v128 4) 12) v97 76) v129 44) v31 104) v130 40) v11 35) 39) 43) v12 34) 36) v42 116) 38) 120) 42) (R (R (R v2 (R v192 v37 100) 84) (R (R v5 v9 36) v6 116) 20) (R (R (R (R v19 (R v2 (R (R v123 v143 68) v177 104) 84) 100) v1580 20) v22 36) v1584 116) 60) 56) v12 34) v11 35) 36) v42 116) 42) v15 16) v128 4) 12) v97 76) v129 44) 43) v130 40) 38) 39) 120)
  dsimp only
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact p196137
  · exact p603192
  · exact p602549
  · exact p602104
  · exact p602830
  · exact p591297
