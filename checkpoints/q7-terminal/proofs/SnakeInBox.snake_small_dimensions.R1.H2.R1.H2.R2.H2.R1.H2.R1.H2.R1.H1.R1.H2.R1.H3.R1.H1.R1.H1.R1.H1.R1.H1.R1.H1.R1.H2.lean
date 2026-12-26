import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2:= by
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
  have twice8 (x : Nat) (ok : adjacent 0 x = true ∧ x ≠ 8 ∧
      ((List.range 64).filter odd).countP (fun u => (adjacent 0 u && (u != x && u != 8)) || adjacent 12 u || adjacent 48 u || u == 64 || u == 64) = 14)
      (mx : x ∈ w) (my : 8 ∈ w) : False:= by
    let trim:= fun v u => adjacent v u && (v != 0 || (u != x && u != 8))
    have cut (l : List Nat) : l.countP (trim 0) + (if x ∈ l then 1 else 0) + (if 8 ∈ l then 1 else 0) ≤ l.countP (adjacent 0):= by
      induction l with
      | nil => simp
      | cons u l ih =>
        have ne:= ok.2.1
        have nx:= ne.symm
        by_cases e : u = x
        · subst u; simp [List.countP_cons,trim,ok.1,ne,nx] at *; omega
        by_cases b : u = 8
        · subst u; simp [List.countP_cons,trim,show adjacent 0 8 = true by decide,ne,nx] at *; omega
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
  have twice16 (x : Nat) (ok : adjacent 0 x = true ∧ x ≠ 16 ∧
      ((List.range 64).filter odd).countP (fun u => (adjacent 0 u && (u != x && u != 16)) || adjacent 12 u || adjacent 48 u || u == 64 || u == 64) = 14)
      (mx : x ∈ w) (my : 16 ∈ w) : False:= by
    let trim:= fun v u => adjacent v u && (v != 0 || (u != x && u != 16))
    have cut (l : List Nat) : l.countP (trim 0) + (if x ∈ l then 1 else 0) + (if 16 ∈ l then 1 else 0) ≤ l.countP (adjacent 0):= by
      induction l with
      | nil => simp
      | cons u l ih =>
        have ne:= ok.2.1
        have nx:= ne.symm
        by_cases e : u = x
        · subst u; simp [List.countP_cons,trim,ok.1,ne,nx] at *; omega
        by_cases b : u = 16
        · subst u; simp [List.countP_cons,trim,show adjacent 0 16 = true by decide,ne,nx] at *; omega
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
  have p17 : (f 2 → f 5 → False):= fun t2 t5 => upper 1 2 5 65 (by decide) (basePin 0 (by simp) (by decide)) t2 t5 (alt 0 (by simp) (by decide))
  have p20 : (f 2 → f 9 → False):= fun t2 t9 => upper 1 2 9 65 (by decide) (basePin 0 (by simp) (by decide)) t2 t9 (alt 0 (by simp) (by decide))
  have p22 : (f 2 → f 17 → False):= fun t2 t17 => upper 1 2 17 65 (by decide) (basePin 0 (by simp) (by decide)) t2 t17 (alt 0 (by simp) (by decide))
  have p23 : (f 2 → f 33 → False):= fun t2 t33 => upper 1 2 33 65 (by decide) (basePin 0 (by simp) (by decide)) t2 t33 (alt 0 (by simp) (by decide))
  have p61 : (f 3 → f 67 → False):= fun n3 n67 => square 1 3 65 67 (by unfold near; decide) (basePin 0 (by simp) (by decide)) n3 (alt 0 (by simp) (by decide)) n67
  have p73 : (f 2 → f 4 → f 10 → False):= fun t2 t4 t10 => upper 2 1 4 10 (by decide) t2 (basePin 0 (by simp) (by decide)) t4 t10
  have p74 : (f 2 → f 4 → f 18 → False):= fun t2 t4 t18 => upper 2 1 4 18 (by decide) t2 (basePin 0 (by simp) (by decide)) t4 t18
  have p81 : (f 2 → f 10 → f 18 → False):= fun t2 t10 t18 => upper 2 1 10 18 (by decide) t2 (basePin 0 (by simp) (by decide)) t10 t18
  have p82 : (f 2 → f 10 → f 34 → False):= fun t2 t10 t34 => upper 2 1 10 34 (by decide) t2 (basePin 0 (by simp) (by decide)) t10 t34
  have p84 : (f 2 → f 18 → f 34 → False):= fun t2 t18 t34 => upper 2 1 18 34 (by decide) t2 (basePin 0 (by simp) (by decide)) t18 t34
  have p107 : (f 2 → ¬f 4 → ¬f 6 → ¬f 10 → ¬f 18 → ¬f 34 → ¬f 66 → ¬f 130 → False):= fun n2 n4 n6 n10 n18 n34 n66 n130 => lowFive 1 3 5 9 17 33 0 (by decide +kernel) n2 n66 n130 n4 n6 n10 n18 n34
  have p202 : (f 2 → f 4 → f 12 → False):= fun t2 t4 t12 => upper 4 2 8 12 (by decide) t4 t2 (basePin 7 (by simp) (by decide)) t12
  have p203 : (f 2 → f 4 → f 20 → False):= fun t2 t4 t20 => upper 4 2 8 20 (by decide) t4 t2 (basePin 7 (by simp) (by decide)) t20
  have p204 : (f 2 → f 4 → f 36 → False):= fun t2 t4 t36 => upper 4 2 8 36 (by decide) t4 t2 (basePin 7 (by simp) (by decide)) t36
  have p212 : (f 4 → f 12 → f 20 → False):= fun t4 t12 t20 => upper 4 8 12 20 (by decide) t4 (basePin 7 (by simp) (by decide)) t12 t20
  have p213 : (f 4 → f 12 → f 36 → False):= fun t4 t12 t36 => upper 4 8 12 36 (by decide) t4 (basePin 7 (by simp) (by decide)) t12 t36
  have p215 : (f 4 → f 20 → f 36 → False):= fun t4 t20 t36 => upper 4 8 20 36 (by decide) t4 (basePin 7 (by simp) (by decide)) t20 t36
  have p344 : (f 6 → f 70 → False):= fun n6 n70 => square 6 8 70 72 (by unfold near; decide) n6 (basePin 7 (by simp) (by decide)) n70 (alt 7 (by simp) (by decide))
  have p362 : (f 7 → f 15 → f 23 → False):= fun t7 t15 t23 => upper 7 8 15 23 (by decide) t7 (basePin 7 (by simp) (by decide)) t15 t23
  have p419 : (f 7 → f 16 → False):= fun t7 t16 => upper 8 7 16 72 (by decide) (basePin 7 (by simp) (by decide)) t7 t16 (alt 7 (by simp) (by decide))
  have p435 : (f 4 → f 16 → False):= fun t4 t16 => upper 8 4 16 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t16 (alt 7 (by simp) (by decide))
  have p437 : (f 4 → f 24 → False):= fun t4 t24 => upper 8 4 24 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t24 (alt 7 (by simp) (by decide))
  have p440 : (f 16 → f 24 → False):= fun t16 t24 => upper 8 16 24 72 (by decide) (basePin 7 (by simp) (by decide)) t16 t24 (alt 7 (by simp) (by decide))
  have p442 : (f 24 → f 40 → False):= fun t24 t40 => upper 8 24 40 72 (by decide) (basePin 7 (by simp) (by decide)) t24 t40 (alt 7 (by simp) (by decide))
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
  have p454 : (f 24 → f 88 → False):= fun n24 n88 => square 8 24 72 88 (by unfold near; decide) (basePin 7 (by simp) (by decide)) n24 (alt 7 (by simp) (by decide)) n88
  have p464 : (f 9 → f 10 → False):= fun t9 t10 => upper 9 1 10 13 (by decide) t9 (basePin 0 (by simp) (by decide)) t10 (basePin 12 (by simp) (by decide))
  have p539 : (f 2 → f 10 → f 12 → f 26 → False):= fun t2 t10 t12 t26 => upper 10 2 12 26 (by decide) t10 t2 t12 t26
  have p540 : (f 2 → f 10 → f 12 → f 42 → False):= fun t2 t10 t12 t42 => upper 10 2 12 42 (by decide) t10 t2 t12 t42
  have p541 : (f 2 → f 10 → f 12 → f 74 → False):= fun t2 t10 t12 t74 => upper 10 2 12 74 (by decide) t10 t2 t12 t74
  have p542 : (f 10 → f 12 → f 26 → f 42 → False):= fun t10 t12 t26 t42 => upper 10 12 26 42 (by decide) t10 t12 t26 t42
  have p551 : (f 2 → f 10 → f 26 → f 42 → False):= fun t2 t10 t26 t42 => upper 10 2 26 42 (by decide) t10 t2 t26 t42
  have p552 : (f 2 → f 10 → f 26 → f 74 → False):= fun t2 t10 t26 t74 => upper 10 2 26 74 (by decide) t10 t2 t26 t74
  have p553 : (f 2 → f 10 → f 42 → f 74 → False):= fun t2 t10 t42 t74 => upper 10 2 42 74 (by decide) t10 t2 t42 t74
  have p554 : (f 10 → f 26 → f 42 → f 74 → False):= fun t10 t26 t42 t74 => upper 10 26 42 74 (by decide) t10 t26 t42 t74
  have p565 : (f 10 → f 12 → f 74 → f 76 → False):= square 10 12 74 76 (by unfold near; decide)
  have p585 : (f 3 → f 11 → f 12 → f 27 → False):= fun t3 t11 t12 t27 => upper 11 3 12 27 (by decide) t11 t3 t12 t27
  have p588 : (f 11 → f 12 → f 27 → f 43 → False):= fun t11 t12 t27 t43 => upper 11 12 27 43 (by decide) t11 t12 t27 t43
  have p589 : (f 11 → f 12 → f 27 → f 75 → False):= fun t11 t12 t27 t75 => upper 11 12 27 75 (by decide) t11 t12 t27 t75
  have p590 : (f 11 → f 12 → f 43 → f 75 → False):= fun t11 t12 t43 t75 => upper 11 12 43 75 (by decide) t11 t12 t43 t75
  have p604 : (f 11 → f 15 → f 27 → f 43 → False):= fun t11 t15 t27 t43 => upper 11 15 27 43 (by decide) t11 t15 t27 t43
  have p619 : (f 11 → f 12 → f 27 → f 28 → False):= square 11 12 27 28 (by unfold near; decide)
  have p621 : (f 11 → f 12 → f 75 → f 76 → False):= square 11 12 75 76 (by unfold near; decide)
  have p651 : (f 10 → f 12 → f 16 → f 76 → False):= fun t10 t12 t16 t76 => upper 12 10 16 76 (by decide) t12 t10 t16 t76
  have p668 : (¬f 4 → ¬f 10 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n4 n10 n12 n16 n28 n44 n76 n140 => lowFive 11 3 9 15 27 43 10 (by decide +kernel) n12 n76 n140 n4 n10 n16 n28 n44
  have p669 : (¬f 4 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n4 n11 n12 n16 n28 n44 n76 n140 => lowFive 11 3 10 15 27 43 9 (by decide +kernel) n12 n76 n140 n4 n11 n16 n28 n44
  have p672 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n4 n10 n11 n12 n16 n44 n76 n140 => lowFive 11 3 9 10 15 43 27 (by decide +kernel) n12 n76 n140 n4 n10 n11 n16 n44
  have p674 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 140 → False):= fun n4 n10 n11 n12 n16 n28 n44 n140 => lowSix 11 3 9 10 15 27 43 (by decide +kernel) n12 n140 n4 n10 n11 n16 n28 n44
  have p681 : (f 130 → f 140 → False):= exclude 1 11 (by decide +kernel)
  have p690 : (f 14 → f 15 → False):= fun t14 t15 => upper 13 14 15 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t15 (alt 12 (by simp) (by decide))
  have p699 : (f 14 → f 29 → False):= fun t14 t29 => upper 13 14 29 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t29 (alt 12 (by simp) (by decide))
  have p700 : (f 14 → f 45 → False):= fun t14 t45 => upper 13 14 45 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t45 (alt 12 (by simp) (by decide))
  have p709 : (f 15 → f 29 → False):= fun t15 t29 => upper 13 15 29 77 (by decide) (basePin 12 (by simp) (by decide)) t15 t29 (alt 12 (by simp) (by decide))
  have p710 : (f 15 → f 45 → False):= fun t15 t45 => upper 13 15 45 77 (by decide) (basePin 12 (by simp) (by decide)) t15 t45 (alt 12 (by simp) (by decide))
  have p720 : (f 29 → f 45 → False):= fun t29 t45 => upper 13 29 45 77 (by decide) (basePin 12 (by simp) (by decide)) t29 t45 (alt 12 (by simp) (by decide))
  have p731 : (f 14 → f 78 → False):= fun n14 n78 => square 13 14 77 78 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n14 (alt 12 (by simp) (by decide)) n78
  have p734 : (f 15 → f 79 → False):= fun n15 n79 => square 13 15 77 79 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n15 (alt 12 (by simp) (by decide)) n79
  have p736 : (f 29 → f 93 → False):= fun n29 n93 => square 13 29 77 93 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n29 (alt 12 (by simp) (by decide)) n93
  have p779 : (¬f 6 → ¬f 10 → f 14 → ¬f 16 → ¬f 30 → ¬f 46 → ¬f 78 → ¬f 142 → False):= fun n6 n10 n14 n16 n30 n46 n78 n142 => lowFive 13 5 9 15 29 45 12 (by decide +kernel) n14 n78 n142 n6 n10 n16 n30 n46
  have p834 : (¬f 7 → ¬f 11 → f 15 → ¬f 16 → ¬f 31 → ¬f 47 → ¬f 79 → ¬f 143 → False):= fun n7 n11 n15 n16 n31 n47 n79 n143 => lowFive 14 6 10 15 30 46 12 (by decide +kernel) n15 n79 n143 n7 n11 n16 n31 n47
  have p863 : (f 15 → f 16 → f 48 → False):= fun t15 t16 t48 => upper 16 8 15 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t15 t48
  have p873 : (f 14 → f 16 → f 48 → False):= fun t14 t16 t48 => upper 16 8 14 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t14 t48
  have p878 : (f 12 → f 16 → f 32 → False):= fun t12 t16 t32 => upper 16 8 12 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t32
  have p879 : (f 12 → f 16 → f 48 → False):= fun t12 t16 t48 => upper 16 8 12 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t48
  have p884 : (f 16 → f 32 → f 48 → False):= fun t16 t32 t48 => upper 16 8 32 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t32 t48
  have p985 : (f 18 → f 20 → f 22 → f 26 → False):= fun t18 t20 t22 t26 => upper 18 20 22 26 (by decide) t18 t20 t22 t26
  have p986 : (f 2 → f 18 → f 20 → f 22 → False):= fun t2 t18 t20 t22 => upper 18 2 20 22 (by decide) t18 t2 t20 t22
  have p989 : (f 2 → f 18 → f 20 → f 26 → False):= fun t2 t18 t20 t26 => upper 18 2 20 26 (by decide) t18 t2 t20 t26
  have p991 : (f 18 → f 20 → f 26 → f 82 → False):= fun t18 t20 t26 t82 => upper 18 20 26 82 (by decide) t18 t20 t26 t82
  have p995 : (f 2 → f 18 → f 22 → f 26 → False):= fun t2 t18 t22 t26 => upper 18 2 22 26 (by decide) t18 t2 t22 t26
  have p997 : (f 18 → f 22 → f 26 → f 82 → False):= fun t18 t22 t26 t82 => upper 18 22 26 82 (by decide) t18 t22 t26 t82
  have p999 : (f 2 → f 18 → f 22 → f 82 → False):= fun t2 t18 t22 t82 => upper 18 2 22 82 (by decide) t18 t2 t22 t82
  have p1002 : (f 2 → f 18 → f 26 → f 82 → False):= fun t2 t18 t26 t82 => upper 18 2 26 82 (by decide) t18 t2 t26 t82
  have p1015 : (f 18 → f 20 → f 82 → f 84 → False):= square 18 20 82 84 (by unfold near; decide)
  have p1016 : (f 18 → f 22 → f 26 → f 30 → False):= square 18 22 26 30 (by unfold near; decide)
  have p1035 : (f 19 → f 20 → f 23 → f 27 → False):= fun t19 t20 t23 t27 => upper 19 20 23 27 (by decide) t19 t20 t23 t27
  have p1040 : (f 19 → f 20 → f 27 → f 51 → False):= fun t19 t20 t27 t51 => upper 19 20 27 51 (by decide) t19 t20 t27 t51
  have p1075 : (f 19 → f 20 → f 83 → f 84 → False):= square 19 20 83 84 (by unfold near; decide)
  have p1105 : (f 19 → f 20 → f 52 → f 84 → False):= fun t19 t20 t52 t84 => upper 20 19 52 84 (by decide) t20 t19 t52 t84
  have p1112 : (f 18 → f 20 → f 28 → f 84 → False):= fun t18 t20 t28 t84 => upper 20 18 28 84 (by decide) t20 t18 t28 t84
  have p1115 : (f 18 → f 20 → f 52 → f 84 → False):= fun t18 t20 t52 t84 => upper 20 18 52 84 (by decide) t20 t18 t52 t84
  have p1118 : (f 20 → f 24 → f 28 → f 84 → False):= fun t20 t24 t28 t84 => upper 20 24 28 84 (by decide) t20 t24 t28 t84
  have p1121 : (f 20 → f 24 → f 52 → f 84 → False):= fun t20 t24 t52 t84 => upper 20 24 52 84 (by decide) t20 t24 t52 t84
  have p1124 : (f 20 → f 28 → f 52 → f 84 → False):= fun t20 t28 t52 t84 => upper 20 28 52 84 (by decide) t20 t28 t52 t84
  have p1132 : (¬f 4 → ¬f 18 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 148 → False):= fun n4 n18 n19 n20 n24 n28 n52 n148 => lowSix 19 3 17 18 23 27 51 (by decide +kernel) n20 n148 n4 n18 n19 n24 n28 n52
  have p1136 : (f 20 → f 28 → f 52 → f 60 → False):= square 20 28 52 60 (by unfold near; decide)
  have p1149 : (f 21 → f 22 → f 23 → f 29 → False):= fun t21 t22 t23 t29 => upper 21 22 23 29 (by decide) t21 t22 t23 t29
  have p1151 : (f 21 → f 22 → f 23 → f 53 → False):= fun t21 t22 t23 t53 => upper 21 22 23 53 (by decide) t21 t22 t23 t53
  have p1152 : (f 21 → f 22 → f 23 → f 85 → False):= fun t21 t22 t23 t85 => upper 21 22 23 85 (by decide) t21 t22 t23 t85
  have p1162 : (f 21 → f 22 → f 53 → f 85 → False):= fun t21 t22 t53 t85 => upper 21 22 53 85 (by decide) t21 t22 t53 t85
  have p1196 : (f 21 → f 23 → f 85 → f 87 → False):= square 21 23 85 87 (by unfold near; decide)
  have p1245 : (¬f 6 → ¬f 18 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False):= fun n6 n18 n22 n24 n30 n54 n86 n150 => lowFive 21 5 17 23 29 53 20 (by decide +kernel) n22 n86 n150 n6 n18 n24 n30 n54
  have p1246 : (¬f 6 → ¬f 18 → ¬f 21 → f 22 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False):= fun n6 n18 n21 n22 n30 n54 n86 n150 => lowFive 21 5 17 20 29 53 23 (by decide +kernel) n22 n86 n150 n6 n18 n21 n30 n54
  have p1247 : (¬f 6 → ¬f 21 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False):= fun n6 n21 n22 n24 n30 n54 n86 n150 => lowFive 21 5 20 23 29 53 17 (by decide +kernel) n22 n86 n150 n6 n21 n24 n30 n54
  have p1248 : (¬f 6 → ¬f 18 → ¬f 21 → f 22 → ¬f 24 → ¬f 54 → ¬f 86 → ¬f 150 → False):= fun n6 n18 n21 n22 n24 n54 n86 n150 => lowFive 21 5 17 20 23 53 29 (by decide +kernel) n22 n86 n150 n6 n18 n21 n24 n54
  have p1250 : (¬f 6 → ¬f 18 → ¬f 21 → f 22 → ¬f 24 → ¬f 30 → ¬f 86 → ¬f 150 → False):= fun n6 n18 n21 n22 n24 n30 n86 n150 => lowFive 21 5 17 20 23 29 53 (by decide +kernel) n22 n86 n150 n6 n18 n21 n24 n30
  have p1255 : (f 22 → f 30 → f 54 → f 62 → False):= square 22 30 54 62 (by unfold near; decide)
  have p1258 : (f 130 → f 150 → False):= exclude 1 21 (by decide +kernel)
  have p1263 : (f 140 → f 150 → False):= exclude 11 21 (by decide +kernel)
  have p1267 : (f 148 → f 150 → False):= exclude 19 21 (by decide +kernel)
  have p1288 : (f 21 → f 23 → f 31 → f 55 → False):= fun t21 t23 t31 t55 => upper 23 21 31 55 (by decide) t23 t21 t31 t55
  have p1290 : (f 7 → f 21 → f 23 → f 55 → False):= fun t7 t21 t23 t55 => upper 23 7 21 55 (by decide) t23 t7 t21 t55
  have p1308 : (¬f 7 → ¬f 19 → ¬f 21 → f 23 → ¬f 24 → ¬f 31 → ¬f 87 → ¬f 151 → False):= fun n7 n19 n21 n23 n24 n31 n87 n151 => lowFive 22 6 18 20 23 30 54 (by decide +kernel) n23 n87 n151 n7 n19 n21 n24 n31
  have p1316 : (f 130 → f 151 → False):= exclude 1 22 (by decide +kernel)
  have p1326 : (f 150 → f 151 → False):= exclude 21 22 (by decide +kernel)
  have p1329 : (f 22 → f 23 → f 24 → False):= fun t22 t23 t24 => upper 24 8 22 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t23
  have p1333 : (f 20 → f 23 → f 24 → False):= fun t20 t23 t24 => upper 24 8 20 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t23
  have p1336 : (f 23 → f 24 → f 32 → False):= fun t23 t24 t32 => upper 24 8 23 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t32
  have p1339 : (f 23 → f 24 → f 56 → False):= fun t23 t24 t56 => upper 24 8 23 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t56
  have p1343 : (f 20 → f 22 → f 24 → False):= fun t20 t22 t24 => upper 24 8 20 22 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t22
  have p1346 : (f 22 → f 24 → f 32 → False):= fun t22 t24 t32 => upper 24 8 22 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t32
  have p1349 : (f 22 → f 24 → f 56 → False):= fun t22 t24 t56 => upper 24 8 22 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t56
  have p1352 : (f 20 → f 24 → f 32 → False):= fun t20 t24 t32 => upper 24 8 20 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t32
  have p1355 : (f 20 → f 24 → f 56 → False):= fun t20 t24 t56 => upper 24 8 20 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t56
  have p1358 : (f 24 → f 32 → f 56 → False):= fun t24 t32 t56 => upper 24 8 32 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t32 t56
  have p1383 : (f 25 → f 26 → f 27 → f 29 → False):= fun t25 t26 t27 t29 => upper 25 26 27 29 (by decide) t25 t26 t27 t29
  have p1386 : (f 25 → f 26 → f 27 → f 57 → False):= fun t25 t26 t27 t57 => upper 25 26 27 57 (by decide) t25 t26 t27 t57
  have p1481 : (f 10 → f 26 → f 58 → f 90 → False):= fun t10 t26 t58 t90 => upper 26 10 58 90 (by decide) t26 t10 t58 t90
  have p1482 : (¬f 10 → ¬f 18 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False):= fun n10 n18 n26 n28 n30 n58 n90 n154 => lowFive 25 9 17 27 29 57 24 (by decide +kernel) n26 n90 n154 n10 n18 n28 n30 n58
  have p1484 : (¬f 10 → ¬f 18 → ¬f 25 → f 26 → ¬f 28 → ¬f 58 → ¬f 90 → ¬f 154 → False):= fun n10 n18 n25 n26 n28 n58 n90 n154 => lowFive 25 9 17 24 27 57 29 (by decide +kernel) n26 n90 n154 n10 n18 n25 n28 n58
  have p1487 : (¬f 10 → ¬f 18 → ¬f 25 → f 26 → ¬f 28 → ¬f 30 → ¬f 90 → ¬f 154 → False):= fun n10 n18 n25 n26 n28 n30 n90 n154 => lowFive 25 9 17 24 27 29 57 (by decide +kernel) n26 n90 n154 n10 n18 n25 n28 n30
  have p1488 : (¬f 10 → ¬f 18 → ¬f 25 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 154 → False):= fun n10 n18 n25 n26 n28 n30 n58 n154 => lowSix 25 9 17 24 27 29 57 (by decide +kernel) n26 n154 n10 n18 n25 n28 n30 n58
  have p1490 : (f 26 → f 28 → f 58 → f 60 → False):= square 26 28 58 60 (by unfold near; decide)
  have p1492 : (f 26 → f 30 → f 58 → f 62 → False):= square 26 30 58 62 (by unfold near; decide)
  have p1495 : (f 130 → f 154 → False):= exclude 1 25 (by decide +kernel)
  have p1500 : (f 140 → f 154 → False):= exclude 11 25 (by decide +kernel)
  have p1504 : (f 148 → f 154 → False):= exclude 19 25 (by decide +kernel)
  have p1505 : (f 150 → f 154 → False):= exclude 21 25 (by decide +kernel)
  have p1538 : (f 11 → f 19 → f 27 → f 59 → False):= fun t11 t19 t27 t59 => upper 27 11 19 59 (by decide) t27 t11 t19 t59
  have p1543 : (¬f 11 → ¬f 19 → f 27 → ¬f 28 → ¬f 31 → ¬f 59 → ¬f 91 → ¬f 155 → False):= fun n11 n19 n27 n28 n31 n59 n91 n155 => lowFive 26 10 18 27 30 58 24 (by decide +kernel) n27 n91 n155 n11 n19 n28 n31 n59
  have p1544 : (¬f 11 → ¬f 19 → ¬f 25 → f 27 → ¬f 28 → ¬f 59 → ¬f 91 → ¬f 155 → False):= fun n11 n19 n25 n27 n28 n59 n91 n155 => lowFive 26 10 18 24 27 58 30 (by decide +kernel) n27 n91 n155 n11 n19 n25 n28 n59
  have p1545 : (¬f 11 → ¬f 25 → f 27 → ¬f 28 → ¬f 31 → ¬f 59 → ¬f 91 → ¬f 155 → False):= fun n11 n25 n27 n28 n31 n59 n91 n155 => lowFive 26 10 24 27 30 58 18 (by decide +kernel) n27 n91 n155 n11 n25 n28 n31 n59
  have p1546 : (¬f 19 → ¬f 25 → f 27 → ¬f 28 → ¬f 31 → ¬f 59 → ¬f 91 → ¬f 155 → False):= fun n19 n25 n27 n28 n31 n59 n91 n155 => lowFive 26 18 24 27 30 58 10 (by decide +kernel) n27 n91 n155 n19 n25 n28 n31 n59
  have p1547 : (¬f 11 → ¬f 19 → ¬f 25 → f 27 → ¬f 28 → ¬f 31 → ¬f 91 → ¬f 155 → False):= fun n11 n19 n25 n27 n28 n31 n91 n155 => lowFive 26 10 18 24 27 30 58 (by decide +kernel) n27 n91 n155 n11 n19 n25 n28 n31
  have p1550 : (f 27 → f 28 → f 59 → f 60 → False):= square 27 28 59 60 (by unfold near; decide)
  have p1555 : (f 130 → f 155 → False):= exclude 1 26 (by decide +kernel)
  have p1560 : (f 140 → f 155 → False):= exclude 11 26 (by decide +kernel)
  have p1564 : (f 148 → f 155 → False):= exclude 19 26 (by decide +kernel)
  have p1568 : (f 26 → f 27 → f 28 → f 32 → False):= fun t26 t27 t28 t32 => upper 28 26 27 32 (by decide) t28 t26 t27 t32
  have p1569 : (f 20 → f 26 → f 27 → f 28 → False):= fun t20 t26 t27 t28 => upper 28 20 26 27 (by decide) t28 t20 t26 t27
  have p1570 : (f 12 → f 26 → f 27 → f 28 → False):= fun t12 t26 t27 t28 => upper 28 12 26 27 (by decide) t28 t12 t26 t27
  have p1571 : (f 26 → f 27 → f 28 → f 60 → False):= fun t26 t27 t28 t60 => upper 28 26 27 60 (by decide) t28 t26 t27 t60
  have p1574 : (f 12 → f 27 → f 28 → f 32 → False):= fun t12 t27 t28 t32 => upper 28 12 27 32 (by decide) t28 t12 t27 t32
  have p1575 : (f 27 → f 28 → f 32 → f 60 → False):= fun t27 t28 t32 t60 => upper 28 27 32 60 (by decide) t28 t27 t32 t60
  have p1577 : (f 12 → f 20 → f 27 → f 28 → False):= fun t12 t20 t27 t28 => upper 28 12 20 27 (by decide) t28 t12 t20 t27
  have p1578 : (f 20 → f 27 → f 28 → f 60 → False):= fun t20 t27 t28 t60 => upper 28 20 27 60 (by decide) t28 t20 t27 t60
  have p1580 : (f 12 → f 27 → f 28 → f 60 → False):= fun t12 t27 t28 t60 => upper 28 12 27 60 (by decide) t28 t12 t27 t60
  have p1583 : (f 20 → f 26 → f 28 → f 32 → False):= fun t20 t26 t28 t32 => upper 28 20 26 32 (by decide) t28 t20 t26 t32
  have p1584 : (f 12 → f 26 → f 28 → f 32 → False):= fun t12 t26 t28 t32 => upper 28 12 26 32 (by decide) t28 t12 t26 t32
  have p1585 : (f 26 → f 28 → f 32 → f 60 → False):= fun t26 t28 t32 t60 => upper 28 26 32 60 (by decide) t28 t26 t32 t60
  have p1587 : (f 12 → f 20 → f 26 → f 28 → False):= fun t12 t20 t26 t28 => upper 28 12 20 26 (by decide) t28 t12 t20 t26
  have p1588 : (f 20 → f 26 → f 28 → f 60 → False):= fun t20 t26 t28 t60 => upper 28 20 26 60 (by decide) t28 t20 t26 t60
  have p1590 : (f 12 → f 26 → f 28 → f 60 → False):= fun t12 t26 t28 t60 => upper 28 12 26 60 (by decide) t28 t12 t26 t60
  have p1593 : (f 12 → f 20 → f 28 → f 32 → False):= fun t12 t20 t28 t32 => upper 28 12 20 32 (by decide) t28 t12 t20 t32
  have p1594 : (f 20 → f 28 → f 32 → f 60 → False):= fun t20 t28 t32 t60 => upper 28 20 32 60 (by decide) t28 t20 t32 t60
  have p1596 : (f 12 → f 28 → f 32 → f 60 → False):= fun t12 t28 t32 t60 => upper 28 12 32 60 (by decide) t28 t12 t32 t60
  have p1599 : (f 12 → f 20 → f 28 → f 60 → False):= fun t12 t20 t28 t60 => upper 28 12 20 60 (by decide) t28 t12 t20 t60
  have p1688 : (f 26 → f 29 → f 30 → f 32 → False):= fun t26 t29 t30 t32 => upper 30 26 29 32 (by decide) t30 t26 t29 t32
  have p1698 : (f 22 → f 29 → f 30 → f 62 → False):= fun t22 t29 t30 t62 => upper 30 22 29 62 (by decide) t30 t22 t29 t62
  have p1703 : (f 22 → f 26 → f 30 → f 32 → False):= fun t22 t26 t30 t32 => upper 30 22 26 32 (by decide) t30 t22 t26 t32
  have p1705 : (f 26 → f 30 → f 32 → f 62 → False):= fun t26 t30 t32 t62 => upper 30 26 32 62 (by decide) t30 t26 t32 t62
  have p1706 : (f 26 → f 30 → f 32 → f 94 → False):= fun t26 t30 t32 t94 => upper 30 26 32 94 (by decide) t30 t26 t32 t94
  have p1708 : (f 22 → f 30 → f 32 → f 62 → False):= fun t22 t30 t32 t62 => upper 30 22 32 62 (by decide) t30 t22 t32 t62
  have p1714 : (f 22 → f 26 → f 30 → f 62 → False):= fun t22 t26 t30 t62 => upper 30 22 26 62 (by decide) t30 t22 t26 t62
  have p1715 : (f 22 → f 26 → f 30 → f 94 → False):= fun t22 t26 t30 t94 => upper 30 22 26 94 (by decide) t30 t22 t26 t94
  have p1718 : (f 26 → f 30 → f 62 → f 94 → False):= fun t26 t30 t62 t94 => upper 30 26 62 94 (by decide) t30 t26 t62 t94
  have p1719 : (f 14 → f 22 → f 30 → f 62 → False):= fun t14 t22 t30 t62 => upper 30 14 22 62 (by decide) t30 t14 t22 t62
  have p1721 : (f 22 → f 30 → f 62 → f 94 → False):= fun t22 t30 t62 t94 => upper 30 22 62 94 (by decide) t30 t22 t62 t94
  have p1731 : (f 30 → f 32 → f 94 → f 96 → False):= square 30 32 94 96 (by unfold near; decide)
  have p1752 : (f 23 → f 27 → f 31 → f 32 → False):= fun t23 t27 t31 t32 => upper 31 23 27 32 (by decide) t31 t23 t27 t32
  have p1762 : (f 23 → f 27 → f 29 → f 31 → False):= fun t23 t27 t29 t31 => upper 31 23 27 29 (by decide) t31 t23 t27 t29
  have p1772 : (f 15 → f 23 → f 27 → f 31 → False):= fun t15 t23 t27 t31 => upper 31 15 23 27 (by decide) t31 t15 t23 t27
  have p1774 : (f 23 → f 27 → f 31 → f 95 → False):= fun t23 t27 t31 t95 => upper 31 23 27 95 (by decide) t31 t23 t27 t95
  have p1790 : (f 31 → f 32 → f 95 → f 96 → False):= square 31 32 95 96 (by unfold near; decide)
  have p1825 : (f 28 → f 30 → f 32 → f 96 → False):= fun t28 t30 t32 t96 => upper 32 28 30 96 (by decide) t32 t28 t30 t96
  have p1848 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 160 → False):= fun n16 n24 n28 n30 n31 n32 n64 n160 => lowSix 31 15 23 27 29 30 63 (by decide +kernel) n32 n160 n16 n24 n28 n30 n31 n64
  have p1855 : (f 140 → f 160 → False):= exclude 11 31 (by decide +kernel)
  have p1860 : (f 150 → f 160 → False):= exclude 21 31 (by decide +kernel)
  have p1877 : (f 33 → f 34 → False):= fun t33 t34 => upper 33 1 34 49 (by decide) t33 (basePin 0 (by simp) (by decide)) t34 (basePin 48 (by simp) (by decide))
  have p1953 : (f 34 → f 36 → f 38 → f 42 → False):= fun t34 t36 t38 t42 => upper 34 36 38 42 (by decide) t34 t36 t38 t42
  have p1955 : (f 2 → f 34 → f 36 → f 38 → False):= fun t2 t34 t36 t38 => upper 34 2 36 38 (by decide) t34 t2 t36 t38
  have p1956 : (f 34 → f 36 → f 38 → f 98 → False):= fun t34 t36 t38 t98 => upper 34 36 38 98 (by decide) t34 t36 t38 t98
  have p1957 : (f 34 → f 36 → f 42 → f 50 → False):= fun t34 t36 t42 t50 => upper 34 36 42 50 (by decide) t34 t36 t42 t50
  have p1958 : (f 2 → f 34 → f 36 → f 42 → False):= fun t2 t34 t36 t42 => upper 34 2 36 42 (by decide) t34 t2 t36 t42
  have p1960 : (f 2 → f 34 → f 36 → f 50 → False):= fun t2 t34 t36 t50 => upper 34 2 36 50 (by decide) t34 t2 t36 t50
  have p1962 : (f 2 → f 34 → f 36 → f 98 → False):= fun t2 t34 t36 t98 => upper 34 2 36 98 (by decide) t34 t2 t36 t98
  have p1964 : (f 2 → f 34 → f 38 → f 42 → False):= fun t2 t34 t38 t42 => upper 34 2 38 42 (by decide) t34 t2 t38 t42
  have p1965 : (f 34 → f 38 → f 42 → f 98 → False):= fun t34 t38 t42 t98 => upper 34 38 42 98 (by decide) t34 t38 t42 t98
  have p1968 : (f 2 → f 34 → f 38 → f 98 → False):= fun t2 t34 t38 t98 => upper 34 2 38 98 (by decide) t34 t2 t38 t98
  have p1971 : (f 2 → f 34 → f 42 → f 98 → False):= fun t2 t34 t42 t98 => upper 34 2 42 98 (by decide) t34 t2 t42 t98
  have p1983 : (f 34 → f 36 → f 98 → f 100 → False):= square 34 36 98 100 (by unfold near; decide)
  have p2015 : (f 35 → f 36 → f 43 → f 51 → False):= fun t35 t36 t43 t51 => upper 35 36 43 51 (by decide) t35 t36 t43 t51
  have p2039 : (f 3 → f 35 → f 43 → f 99 → False):= fun t3 t35 t43 t99 => upper 35 3 43 99 (by decide) t35 t3 t43 t99
  have p2079 : (f 34 → f 35 → f 36 → f 100 → False):= fun t34 t35 t36 t100 => upper 36 34 35 100 (by decide) t36 t34 t35 t100
  have p2098 : (f 34 → f 36 → f 52 → f 100 → False):= fun t34 t36 t52 t100 => upper 36 34 52 100 (by decide) t36 t34 t52 t100
  have p2110 : (¬f 4 → ¬f 34 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False):= fun n4 n34 n36 n40 n44 n52 n100 n164 => lowFive 35 3 33 39 43 51 34 (by decide +kernel) n36 n100 n164 n4 n34 n40 n44 n52
  have p2111 : (¬f 4 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False):= fun n4 n35 n36 n40 n44 n52 n100 n164 => lowFive 35 3 34 39 43 51 33 (by decide +kernel) n36 n100 n164 n4 n35 n40 n44 n52
  have p2116 : (¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 164 → False):= fun n4 n34 n35 n36 n40 n44 n52 n164 => lowSix 35 3 33 34 39 43 51 (by decide +kernel) n36 n164 n4 n34 n35 n40 n44 n52
  have p2123 : (f 130 → f 164 → False):= exclude 1 35 (by decide +kernel)
  have p2128 : (f 140 → f 164 → False):= exclude 11 35 (by decide +kernel)
  have p2133 : (f 150 → f 164 → False):= exclude 21 35 (by decide +kernel)
  have p2138 : (f 160 → f 164 → False):= exclude 31 35 (by decide +kernel)
  have p2245 : (¬f 6 → ¬f 34 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n6 n34 n38 n40 n46 n54 n102 n166 => lowFive 37 5 33 39 45 53 36 (by decide +kernel) n38 n102 n166 n6 n34 n40 n46 n54
  have p2258 : (f 130 → f 166 → False):= exclude 1 37 (by decide +kernel)
  have p2275 : (f 164 → f 166 → False):= exclude 35 37 (by decide +kernel)
  have p2407 : (f 41 → f 42 → f 43 → f 45 → False):= fun t41 t42 t43 t45 => upper 41 42 43 45 (by decide) t41 t42 t43 t45
  have p2514 : (¬f 10 → ¬f 34 → f 42 → ¬f 44 → ¬f 46 → ¬f 58 → ¬f 106 → ¬f 170 → False):= fun n10 n34 n42 n44 n46 n58 n106 n170 => lowFive 41 9 33 43 45 57 40 (by decide +kernel) n42 n106 n170 n10 n34 n44 n46 n58
  have p2518 : (¬f 10 → ¬f 34 → ¬f 41 → f 42 → ¬f 44 → ¬f 46 → ¬f 106 → ¬f 170 → False):= fun n10 n34 n41 n42 n44 n46 n106 n170 => lowFive 41 9 33 40 43 45 57 (by decide +kernel) n42 n106 n170 n10 n34 n41 n44 n46
  have p2527 : (f 130 → f 170 → False):= exclude 1 41 (by decide +kernel)
  have p2544 : (f 164 → f 170 → False):= exclude 35 41 (by decide +kernel)
  have p2578 : (f 11 → f 35 → f 43 → f 59 → False):= fun t11 t35 t43 t59 => upper 43 11 35 59 (by decide) t43 t11 t35 t59
  have p2644 : (f 12 → f 44 → f 48 → f 60 → False):= fun t12 t44 t48 t60 => upper 44 12 48 60 (by decide) t44 t12 t48 t60
  have p2752 : (f 42 → f 45 → f 46 → f 48 → False):= fun t42 t45 t46 t48 => upper 46 42 45 48 (by decide) t46 t42 t45 t48
  have p2753 : (f 38 → f 45 → f 46 → f 48 → False):= fun t38 t45 t46 t48 => upper 46 38 45 48 (by decide) t46 t38 t45 t48
  have p2767 : (f 38 → f 42 → f 46 → f 48 → False):= fun t38 t42 t46 t48 => upper 46 38 42 48 (by decide) t46 t38 t42 t48
  have p2768 : (f 42 → f 46 → f 48 → f 62 → False):= fun t42 t46 t48 t62 => upper 46 42 48 62 (by decide) t46 t42 t48 t62
  have p2769 : (f 14 → f 42 → f 46 → f 48 → False):= fun t14 t42 t46 t48 => upper 46 14 42 48 (by decide) t46 t14 t42 t48
  have p2770 : (f 42 → f 46 → f 48 → f 110 → False):= fun t42 t46 t48 t110 => upper 46 42 48 110 (by decide) t46 t42 t48 t110
  have p2771 : (f 38 → f 46 → f 48 → f 62 → False):= fun t38 t46 t48 t62 => upper 46 38 48 62 (by decide) t46 t38 t48 t62
  have p2772 : (f 14 → f 38 → f 46 → f 48 → False):= fun t14 t38 t46 t48 => upper 46 14 38 48 (by decide) t46 t14 t38 t48
  have p2773 : (f 38 → f 46 → f 48 → f 110 → False):= fun t38 t46 t48 t110 => upper 46 38 48 110 (by decide) t46 t38 t48 t110
  have p2774 : (f 14 → f 46 → f 48 → f 62 → False):= fun t14 t46 t48 t62 => upper 46 14 48 62 (by decide) t46 t14 t48 t62
  have p2775 : (f 46 → f 48 → f 62 → f 110 → False):= fun t46 t48 t62 t110 => upper 46 48 62 110 (by decide) t46 t48 t62 t110
  have p2777 : (f 38 → f 42 → f 46 → f 62 → False):= fun t38 t42 t46 t62 => upper 46 38 42 62 (by decide) t46 t38 t42 t62
  have p2821 : (f 45 → f 47 → f 48 → f 63 → False):= fun t45 t47 t48 t63 => upper 47 45 48 63 (by decide) t47 t45 t48 t63
  have p2824 : (f 39 → f 43 → f 47 → f 48 → False):= fun t39 t43 t47 t48 => upper 47 39 43 48 (by decide) t47 t39 t43 t48
  have p2825 : (f 43 → f 47 → f 48 → f 63 → False):= fun t43 t47 t48 t63 => upper 47 43 48 63 (by decide) t47 t43 t48 t63
  have p2827 : (f 43 → f 47 → f 48 → f 111 → False):= fun t43 t47 t48 t111 => upper 47 43 48 111 (by decide) t47 t43 t48 t111
  have p2828 : (f 39 → f 47 → f 48 → f 63 → False):= fun t39 t47 t48 t63 => upper 47 39 48 63 (by decide) t47 t39 t48 t63
  have p2830 : (f 39 → f 47 → f 48 → f 111 → False):= fun t39 t47 t48 t111 => upper 47 39 48 111 (by decide) t47 t39 t48 t111
  have p2831 : (f 15 → f 47 → f 48 → f 63 → False):= fun t15 t47 t48 t63 => upper 47 15 48 63 (by decide) t47 t15 t48 t63
  have p2832 : (f 47 → f 48 → f 63 → f 111 → False):= fun t47 t48 t63 t111 => upper 47 48 63 111 (by decide) t47 t48 t63 t111
  have p2922 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False):= fun n16 n40 n44 n46 n48 n64 n112 n176 => lowFive 47 15 39 43 45 63 46 (by decide +kernel) n48 n112 n176 n16 n40 n44 n46 n64
  have p2923 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 47 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False):= fun n16 n40 n44 n47 n48 n64 n112 n176 => lowFive 47 15 39 43 46 63 45 (by decide +kernel) n48 n112 n176 n16 n40 n44 n47 n64
  have p2926 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 112 → ¬f 176 → False):= fun n16 n40 n44 n46 n47 n48 n112 n176 => lowFive 47 15 39 43 45 46 63 (by decide +kernel) n48 n112 n176 n16 n40 n44 n46 n47
  have p2927 : (¬f 40 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False):= fun n40 n44 n46 n47 n48 n64 n112 n176 => lowFive 47 39 43 45 46 63 15 (by decide +kernel) n48 n112 n176 n40 n44 n46 n47 n64
  have p2930 : (f 130 → f 176 → False):= exclude 1 47 (by decide +kernel)
  have p2933 : (f 136 → f 176 → False):= exclude 7 47 (by decide +kernel)
  have p2935 : (f 140 → f 176 → False):= exclude 11 47 (by decide +kernel)
  have p2936 : (f 142 → f 176 → False):= exclude 13 47 (by decide +kernel)
  have p2937 : (f 143 → f 176 → False):= exclude 14 47 (by decide +kernel)
  have p2939 : (f 148 → f 176 → False):= exclude 19 47 (by decide +kernel)
  have p2940 : (f 150 → f 176 → False):= exclude 21 47 (by decide +kernel)
  have p2942 : (f 154 → f 176 → False):= exclude 25 47 (by decide +kernel)
  have p2943 : (f 155 → f 176 → False):= exclude 26 47 (by decide +kernel)
  have p2945 : (f 160 → f 176 → False):= exclude 31 47 (by decide +kernel)
  have p2947 : (f 164 → f 176 → False):= exclude 35 47 (by decide +kernel)
  have p2948 : (f 166 → f 176 → False):= exclude 37 47 (by decide +kernel)
  have p2950 : (f 170 → f 176 → False):= exclude 41 47 (by decide +kernel)
  have p2957 : (f 50 → f 51 → False):= fun t50 t51 => upper 49 50 51 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t51 (alt 48 (by simp) (by decide))
  have p2961 : (f 50 → f 53 → False):= fun t50 t53 => upper 49 50 53 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t53 (alt 48 (by simp) (by decide))
  have p2964 : (f 50 → f 57 → False):= fun t50 t57 => upper 49 50 57 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t57 (alt 48 (by simp) (by decide))
  have p2966 : (f 33 → f 50 → False):= fun t33 t50 => upper 49 33 50 113 (by decide) (basePin 48 (by simp) (by decide)) t33 t50 (alt 48 (by simp) (by decide))
  have p2971 : (f 51 → f 53 → False):= fun t51 t53 => upper 49 51 53 113 (by decide) (basePin 48 (by simp) (by decide)) t51 t53 (alt 48 (by simp) (by decide))
  have p2974 : (f 51 → f 57 → False):= fun t51 t57 => upper 49 51 57 113 (by decide) (basePin 48 (by simp) (by decide)) t51 t57 (alt 48 (by simp) (by decide))
  have p2976 : (f 33 → f 51 → False):= fun t33 t51 => upper 49 33 51 113 (by decide) (basePin 48 (by simp) (by decide)) t33 t51 (alt 48 (by simp) (by decide))
  have p2980 : (f 53 → f 57 → False):= fun t53 t57 => upper 49 53 57 113 (by decide) (basePin 48 (by simp) (by decide)) t53 t57 (alt 48 (by simp) (by decide))
  have p2982 : (f 33 → f 53 → False):= fun t33 t53 => upper 49 33 53 113 (by decide) (basePin 48 (by simp) (by decide)) t33 t53 (alt 48 (by simp) (by decide))
  have p2985 : (f 33 → f 57 → False):= fun t33 t57 => upper 49 33 57 113 (by decide) (basePin 48 (by simp) (by decide)) t33 t57 (alt 48 (by simp) (by decide))
  have p3001 : (f 51 → f 115 → False):= fun n51 n115 => square 49 51 113 115 (by unfold near; decide) (basePin 48 (by simp) (by decide)) n51 (alt 48 (by simp) (by decide)) n115
  have p3003 : (f 53 → f 117 → False):= fun n53 n117 => square 49 53 113 117 (by unfold near; decide) (basePin 48 (by simp) (by decide)) n53 (alt 48 (by simp) (by decide)) n117
  have p3137 : (¬f 19 → ¬f 35 → f 51 → ¬f 52 → ¬f 55 → ¬f 59 → ¬f 115 → ¬f 179 → False):= fun n19 n35 n51 n52 n55 n59 n115 n179 => lowFive 50 18 34 51 54 58 48 (by decide +kernel) n51 n115 n179 n19 n35 n52 n55 n59
  have p3158 : (f 148 → f 179 → False):= exclude 19 50 (by decide +kernel)
  have p3179 : (f 51 → f 52 → f 56 → f 60 → False):= fun t51 t52 t56 t60 => upper 52 51 56 60 (by decide) t52 t51 t56 t60
  have p3180 : (f 36 → f 51 → f 52 → f 56 → False):= fun t36 t51 t52 t56 => upper 52 36 51 56 (by decide) t52 t36 t51 t56
  have p3186 : (f 20 → f 36 → f 51 → f 52 → False):= fun t20 t36 t51 t52 => upper 52 20 36 51 (by decide) t52 t20 t36 t51
  have p3189 : (f 50 → f 52 → f 56 → f 60 → False):= fun t50 t52 t56 t60 => upper 52 50 56 60 (by decide) t52 t50 t56 t60
  have p3190 : (f 36 → f 50 → f 52 → f 56 → False):= fun t36 t50 t52 t56 => upper 52 36 50 56 (by decide) t52 t36 t50 t56
  have p3196 : (f 20 → f 36 → f 50 → f 52 → False):= fun t20 t36 t50 t52 => upper 52 20 36 50 (by decide) t52 t20 t36 t50
  have p3199 : (f 36 → f 52 → f 56 → f 60 → False):= fun t36 t52 t56 t60 => upper 52 36 56 60 (by decide) t52 t36 t56 t60
  have p3200 : (f 20 → f 52 → f 56 → f 60 → False):= fun t20 t52 t56 t60 => upper 52 20 56 60 (by decide) t52 t20 t56 t60
  have p3201 : (f 52 → f 56 → f 60 → f 116 → False):= fun t52 t56 t60 t116 => upper 52 56 60 116 (by decide) t52 t56 t60 t116
  have p3202 : (f 20 → f 36 → f 52 → f 56 → False):= fun t20 t36 t52 t56 => upper 52 20 36 56 (by decide) t52 t20 t36 t56
  have p3203 : (f 36 → f 52 → f 56 → f 116 → False):= fun t36 t52 t56 t116 => upper 52 36 56 116 (by decide) t52 t36 t56 t116
  have p3205 : (f 20 → f 36 → f 52 → f 60 → False):= fun t20 t36 t52 t60 => upper 52 20 36 60 (by decide) t52 t20 t36 t60
  have p3206 : (f 36 → f 52 → f 60 → f 116 → False):= fun t36 t52 t60 t116 => upper 52 36 60 116 (by decide) t52 t36 t60 t116
  have p3208 : (f 20 → f 36 → f 52 → f 116 → False):= fun t20 t36 t52 t116 => upper 52 20 36 116 (by decide) t52 t20 t36 t116
  have p3251 : (f 21 → f 53 → f 54 → False):= fun t21 t53 t54 => upper 53 21 49 54 (by decide) t53 t21 (basePin 48 (by simp) (by decide)) t54
  have p3319 : (f 53 → f 54 → f 56 → f 62 → False):= fun t53 t54 t56 t62 => upper 54 53 56 62 (by decide) t54 t53 t56 t62
  have p3327 : (f 38 → f 53 → f 54 → f 62 → False):= fun t38 t53 t54 t62 => upper 54 38 53 62 (by decide) t54 t38 t53 t62
  have p3337 : (f 38 → f 54 → f 56 → f 62 → False):= fun t38 t54 t56 t62 => upper 54 38 56 62 (by decide) t54 t38 t56 t62
  have p3338 : (f 22 → f 54 → f 56 → f 62 → False):= fun t22 t54 t56 t62 => upper 54 22 56 62 (by decide) t54 t22 t56 t62
  have p3340 : (f 22 → f 38 → f 54 → f 56 → False):= fun t22 t38 t54 t56 => upper 54 22 38 56 (by decide) t54 t22 t38 t56
  have p3349 : (f 22 → f 38 → f 54 → f 62 → False):= fun t22 t38 t54 t62 => upper 54 22 38 62 (by decide) t54 t22 t38 t62
  have p3350 : (f 38 → f 54 → f 62 → f 118 → False):= fun t38 t54 t62 t118 => upper 54 38 62 118 (by decide) t54 t38 t62 t118
  have p3351 : (f 22 → f 54 → f 62 → f 118 → False):= fun t22 t54 t62 t118 => upper 54 22 62 118 (by decide) t54 t22 t62 t118
  have p3352 : (f 22 → f 38 → f 54 → f 118 → False):= fun t22 t38 t54 t118 => upper 54 22 38 118 (by decide) t54 t22 t38 t118
  have p3361 : (f 54 → f 56 → f 118 → f 120 → False):= square 54 56 118 120 (by unfold near; decide)
  have p3390 : (f 53 → f 55 → f 56 → f 63 → False):= fun t53 t55 t56 t63 => upper 55 53 56 63 (by decide) t55 t53 t56 t63
  have p3392 : (f 23 → f 53 → f 55 → f 56 → False):= fun t23 t53 t55 t56 => upper 55 23 53 56 (by decide) t55 t23 t53 t56
  have p3394 : (f 51 → f 55 → f 56 → f 63 → False):= fun t51 t55 t56 t63 => upper 55 51 56 63 (by decide) t55 t51 t56 t63
  have p3396 : (f 23 → f 51 → f 55 → f 56 → False):= fun t23 t51 t55 t56 => upper 55 23 51 56 (by decide) t55 t23 t51 t56
  have p3479 : (f 52 → f 54 → f 56 → f 120 → False):= fun t52 t54 t56 t120 => upper 56 52 54 120 (by decide) t56 t52 t54 t120
  have p3491 : (f 24 → f 52 → f 56 → f 120 → False):= fun t24 t52 t56 t120 => upper 56 24 52 120 (by decide) t56 t24 t52 t120
  have p3502 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 184 → False):= fun n24 n40 n52 n54 n55 n56 n64 n184 => lowSix 55 23 39 51 53 54 63 (by decide +kernel) n56 n184 n24 n40 n52 n54 n55 n64
  have p3527 : (f 176 → f 184 → False):= exclude 47 55 (by decide +kernel)
  have p3532 : (f 57 → f 58 → f 59 → False):= fun t57 t58 t59 => upper 57 49 58 59 (by decide) t57 (basePin 48 (by simp) (by decide)) t58 t59
  have p3614 : (f 26 → f 57 → f 58 → f 62 → False):= fun t26 t57 t58 t62 => upper 58 26 57 62 (by decide) t58 t26 t57 t62
  have p3622 : (f 50 → f 58 → f 60 → f 62 → False):= fun t50 t58 t60 t62 => upper 58 50 60 62 (by decide) t58 t50 t60 t62
  have p3623 : (f 42 → f 58 → f 60 → f 62 → False):= fun t42 t58 t60 t62 => upper 58 42 60 62 (by decide) t58 t42 t60 t62
  have p3624 : (f 26 → f 58 → f 60 → f 62 → False):= fun t26 t58 t60 t62 => upper 58 26 60 62 (by decide) t58 t26 t60 t62
  have p3625 : (f 58 → f 60 → f 62 → f 122 → False):= fun t58 t60 t62 t122 => upper 58 60 62 122 (by decide) t58 t60 t62 t122
  have p3629 : (f 26 → f 42 → f 58 → f 60 → False):= fun t26 t42 t58 t60 => upper 58 26 42 60 (by decide) t58 t26 t42 t60
  have p3630 : (f 42 → f 58 → f 60 → f 122 → False):= fun t42 t58 t60 t122 => upper 58 42 60 122 (by decide) t58 t42 t60 t122
  have p3631 : (f 26 → f 58 → f 60 → f 122 → False):= fun t26 t58 t60 t122 => upper 58 26 60 122 (by decide) t58 t26 t60 t122
  have p3635 : (f 26 → f 42 → f 58 → f 62 → False):= fun t26 t42 t58 t62 => upper 58 26 42 62 (by decide) t58 t26 t42 t62
  have p3636 : (f 42 → f 58 → f 62 → f 122 → False):= fun t42 t58 t62 t122 => upper 58 42 62 122 (by decide) t58 t42 t62 t122
  have p3637 : (f 26 → f 58 → f 62 → f 122 → False):= fun t26 t58 t62 t122 => upper 58 26 62 122 (by decide) t58 t26 t62 t122
  have p3641 : (f 26 → f 42 → f 58 → f 122 → False):= fun t26 t42 t58 t122 => upper 58 26 42 122 (by decide) t58 t26 t42 t122
  have p3686 : (f 43 → f 59 → f 60 → f 63 → False):= fun t43 t59 t60 t63 => upper 59 43 60 63 (by decide) t59 t43 t60 t63
  have p3687 : (f 27 → f 59 → f 60 → f 63 → False):= fun t27 t59 t60 t63 => upper 59 27 60 63 (by decide) t59 t27 t60 t63
  have p3692 : (f 27 → f 43 → f 59 → f 60 → False):= fun t27 t43 t59 t60 => upper 59 27 43 60 (by decide) t59 t27 t43 t60
  have p3693 : (f 43 → f 59 → f 60 → f 123 → False):= fun t43 t59 t60 t123 => upper 59 43 60 123 (by decide) t59 t43 t60 t123
  have p3694 : (f 27 → f 59 → f 60 → f 123 → False):= fun t27 t59 t60 t123 => upper 59 27 60 123 (by decide) t59 t27 t60 t123
  have p3702 : (f 27 → f 43 → f 57 → f 59 → False):= fun t27 t43 t57 t59 => upper 59 27 43 57 (by decide) t59 t27 t43 t57
  have p3711 : (f 27 → f 43 → f 51 → f 59 → False):= fun t27 t43 t51 t59 => upper 59 27 43 51 (by decide) t59 t27 t43 t51
  have p3714 : (f 27 → f 43 → f 59 → f 123 → False):= fun t27 t43 t59 t123 => upper 59 27 43 123 (by decide) t59 t27 t43 t123
  have p3723 : (f 59 → f 60 → f 123 → f 124 → False):= square 59 60 123 124 (by unfold near; decide)
  have p3775 : (f 52 → f 58 → f 60 → f 124 → False):= fun t52 t58 t60 t124 => upper 60 52 58 124 (by decide) t60 t52 t58 t124
  have p3787 : (f 28 → f 52 → f 60 → f 124 → False):= fun t28 t52 t60 t124 => upper 60 28 52 124 (by decide) t60 t28 t52 t124
  have p3789 : (¬f 28 → ¬f 44 → ¬f 52 → ¬f 58 → f 60 → ¬f 64 → ¬f 124 → ¬f 188 → False):= fun n28 n44 n52 n58 n60 n64 n124 n188 => lowFive 59 27 43 51 57 63 58 (by decide +kernel) n60 n124 n188 n28 n44 n52 n58 n64
  have p3790 : (¬f 28 → ¬f 44 → ¬f 52 → ¬f 59 → f 60 → ¬f 64 → ¬f 124 → ¬f 188 → False):= fun n28 n44 n52 n59 n60 n64 n124 n188 => lowFive 59 27 43 51 58 63 57 (by decide +kernel) n60 n124 n188 n28 n44 n52 n59 n64
  have p3792 : (¬f 28 → ¬f 44 → ¬f 58 → ¬f 59 → f 60 → ¬f 64 → ¬f 124 → ¬f 188 → False):= fun n28 n44 n58 n59 n60 n64 n124 n188 => lowFive 59 27 43 57 58 63 51 (by decide +kernel) n60 n124 n188 n28 n44 n58 n59 n64
  have p3794 : (¬f 44 → ¬f 52 → ¬f 58 → ¬f 59 → f 60 → ¬f 64 → ¬f 124 → ¬f 188 → False):= fun n44 n52 n58 n59 n60 n64 n124 n188 => lowFive 59 43 51 57 58 63 27 (by decide +kernel) n60 n124 n188 n44 n52 n58 n59 n64
  have p3795 : (¬f 28 → ¬f 44 → ¬f 52 → ¬f 58 → ¬f 59 → f 60 → ¬f 64 → ¬f 188 → False):= fun n28 n44 n52 n58 n59 n60 n64 n188 => lowSix 59 27 43 51 57 58 63 (by decide +kernel) n60 n188 n28 n44 n52 n58 n59 n64
  have p3802 : (f 140 → f 188 → False):= exclude 11 59 (by decide +kernel)
  have p3806 : (f 148 → f 188 → False):= exclude 19 59 (by decide +kernel)
  have p3807 : (f 150 → f 188 → False):= exclude 21 59 (by decide +kernel)
  have p3809 : (f 154 → f 188 → False):= exclude 25 59 (by decide +kernel)
  have p3812 : (f 160 → f 188 → False):= exclude 31 59 (by decide +kernel)
  have p3814 : (f 164 → f 188 → False):= exclude 35 59 (by decide +kernel)
  have p3815 : (f 166 → f 188 → False):= exclude 37 59 (by decide +kernel)
  have p3817 : (f 170 → f 188 → False):= exclude 41 59 (by decide +kernel)
  have p3820 : (f 176 → f 188 → False):= exclude 47 59 (by decide +kernel)
  have p3926 : (f 46 → f 54 → f 58 → f 62 → False):= fun t46 t54 t58 t62 => upper 62 46 54 58 (by decide) t62 t46 t54 t58
  have p3929 : (f 30 → f 46 → f 58 → f 62 → False):= fun t30 t46 t58 t62 => upper 62 30 46 58 (by decide) t62 t30 t46 t58
  have p3936 : (¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n46 n54 n58 n62 n64 n126 n190 => lowFive 61 29 45 53 57 63 60 (by decide +kernel) n62 n126 n190 n30 n46 n54 n58 n64
  have p3954 : (f 150 → f 190 → False):= exclude 21 61 (by decide +kernel)
  have p3956 : (f 154 → f 190 → False):= exclude 25 61 (by decide +kernel)
  have p3967 : (f 176 → f 190 → False):= exclude 47 61 (by decide +kernel)
  have p4073 : (f 48 → f 56 → f 60 → f 64 → False):= fun t48 t56 t60 t64 => upper 64 48 56 60 (by decide) t64 t48 t56 t60
  have p4125 : (f 66 → f 67 → False):= fun t66 t67 => upper 65 1 66 67 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t66 t67
  have p4139 : (f 67 → f 69 → False):= fun t67 t69 => upper 65 1 67 69 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t69
  have p4144 : (f 67 → f 81 → False):= fun t67 t81 => upper 65 1 67 81 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t81
  have p4145 : (f 67 → f 97 → False):= fun t67 t97 => upper 65 1 67 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t97
  have p4162 : (¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 81 → ¬f 97 → False):= by
    intro n66 n67 n69 n73 n81 n97
    have n65:= alt 0 (by simp) (by decide)
    have r:= n65
    change ∃ i, (z i).2.val=0 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩:= r
    have diff : (z i).1 ≠ (z 0).1:= by intro eq; simp [eq] at si
    have l : i ≠ 0:= by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51:= by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (0 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (0 ^^^ q.val) = true →
            q.val=1 ∨ q.val=2 ∨ q.val=4 ∨ q.val=8 ∨ q.val=16 ∨ q.val=32:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n66 ⟨j,t,sj⟩).elim
        · exact (n67 ⟨j,t,sj⟩).elim
        · exact (n69 ⟨j,t,sj⟩).elim
        · exact (n73 ⟨j,t,sj⟩).elim
        · exact (n81 ⟨j,t,sj⟩).elim
        · exact (n97 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1:= by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p4249 : (f 67 → f 75 → f 83 → False):= fun t67 t75 t83 => upper 67 65 75 83 (by decide) t67 (alt 0 (by simp) (by decide)) t75 t83
  have p4252 : (f 67 → f 83 → f 99 → False):= fun t67 t83 t99 => upper 67 65 83 99 (by decide) t67 (alt 0 (by simp) (by decide)) t83 t99
  have p4266 : (¬f 3 → f 67 → ¬f 68 → ¬f 71 → ¬f 75 → ¬f 83 → ¬f 99 → False):= fun n3 n67 n68 n71 n75 n83 n99 => sideFive 2 3 6 10 18 34 0 (by decide +kernel) n67 n3 n68 n71 n75 n83 n99
  have p4335 : (f 69 → f 70 → False):= fun t69 t70 => upper 69 65 70 77 (by decide) t69 (alt 0 (by simp) (by decide)) t70 (alt 12 (by simp) (by decide))
  have p4401 : (f 70 → f 78 → f 86 → False):= fun t70 t78 t86 => upper 70 72 78 86 (by decide) t70 (alt 7 (by simp) (by decide)) t78 t86
  have p4402 : (f 70 → f 78 → f 102 → False):= fun t70 t78 t102 => upper 70 72 78 102 (by decide) t70 (alt 7 (by simp) (by decide)) t78 t102
  have p4404 : (f 70 → f 86 → f 102 → False):= fun t70 t86 t102 => upper 70 72 86 102 (by decide) t70 (alt 7 (by simp) (by decide)) t86 t102
  have p4418 : (¬f 6 → ¬f 66 → ¬f 69 → f 70 → ¬f 78 → ¬f 86 → ¬f 102 → False):= fun n6 n66 n69 n70 n78 n86 n102 => sideFive 5 1 4 13 21 37 7 (by decide +kernel) n70 n6 n66 n69 n78 n86 n102
  have p4489 : (f 71 → f 80 → False):= fun t71 t80 => upper 72 8 71 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t80
  have p4496 : (f 68 → f 70 → False):= fun t68 t70 => upper 72 8 68 70 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t70
  have p4499 : (f 70 → f 80 → False):= fun t70 t80 => upper 72 8 70 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t80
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
  have p4528 : (f 73 → f 74 → False):= fun t73 t74 => upper 73 65 74 77 (by decide) t73 (alt 0 (by simp) (by decide)) t74 (alt 12 (by simp) (by decide))
  have p4591 : (f 74 → f 76 → f 78 → f 90 → False):= fun t74 t76 t78 t90 => upper 74 76 78 90 (by decide) t74 t76 t78 t90
  have p4592 : (f 74 → f 76 → f 78 → f 106 → False):= fun t74 t76 t78 t106 => upper 74 76 78 106 (by decide) t74 t76 t78 t106
  have p4593 : (f 10 → f 74 → f 76 → f 78 → False):= fun t10 t74 t76 t78 => upper 74 10 76 78 (by decide) t74 t10 t76 t78
  have p4597 : (f 74 → f 76 → f 90 → f 106 → False):= fun t74 t76 t90 t106 => upper 74 76 90 106 (by decide) t74 t76 t90 t106
  have p4598 : (f 10 → f 74 → f 76 → f 90 → False):= fun t10 t74 t76 t90 => upper 74 10 76 90 (by decide) t74 t10 t76 t90
  have p4599 : (f 10 → f 74 → f 76 → f 106 → False):= fun t10 t74 t76 t106 => upper 74 10 76 106 (by decide) t74 t10 t76 t106
  have p4611 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 78 → ¬f 90 → ¬f 106 → False):= fun n10 n66 n73 n74 n78 n90 n106 => sideFive 9 1 8 13 25 41 11 (by decide +kernel) n74 n10 n66 n73 n78 n90 n106
  have p4615 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 76 → ¬f 78 → ¬f 90 → False):= fun n10 n66 n73 n74 n76 n78 n90 => sideFive 9 1 8 11 13 25 41 (by decide +kernel) n74 n10 n66 n73 n76 n78 n90
  have p4619 : (f 74 → f 76 → f 106 → f 108 → False):= square 74 76 106 108 (by unfold near; decide)
  have p4622 : (f 74 → f 90 → f 106 → f 122 → False):= square 74 90 106 122 (by unfold near; decide)
  have p4632 : (f 67 → f 75 → f 76 → f 91 → False):= fun t67 t75 t76 t91 => upper 75 67 76 91 (by decide) t75 t67 t76 t91
  have p4634 : (f 11 → f 67 → f 75 → f 76 → False):= fun t11 t67 t75 t76 => upper 75 11 67 76 (by decide) t75 t11 t67 t76
  have p4655 : (f 11 → f 67 → f 75 → f 91 → False):= fun t11 t67 t75 t91 => upper 75 11 67 91 (by decide) t75 t11 t67 t91
  have p4685 : (f 12 → f 75 → f 76 → f 108 → False):= fun t12 t75 t76 t108 => upper 76 12 75 108 (by decide) t76 t12 t75 t108
  have p4706 : (¬f 12 → ¬f 68 → ¬f 74 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n12 n68 n74 n76 n80 n92 n108 => sideFive 11 3 9 15 27 43 10 (by decide +kernel) n76 n12 n68 n74 n80 n92 n108
  have p4707 : (¬f 12 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n12 n68 n75 n76 n80 n92 n108 => sideFive 11 3 10 15 27 43 9 (by decide +kernel) n76 n12 n68 n75 n80 n92 n108
  have p4708 : (¬f 12 → ¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 92 → ¬f 108 → False):= fun n12 n68 n74 n75 n76 n92 n108 => sideFive 11 3 9 10 27 43 15 (by decide +kernel) n76 n12 n68 n74 n75 n92 n108
  have p4711 : (¬f 12 → ¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → False):= fun n12 n68 n74 n75 n76 n80 n92 => sideFive 11 3 9 10 15 27 43 (by decide +kernel) n76 n12 n68 n74 n75 n80 n92
  have p4712 : (¬f 68 → ¬f 74 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n68 n74 n75 n76 n80 n92 n108 => sideSix 11 3 9 10 15 27 43 (by decide +kernel) n76 n68 n74 n75 n80 n92 n108
  have p4729 : (f 78 → f 93 → False):= fun t78 t93 => upper 77 13 78 93 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t93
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
  have p4773 : (f 70 → f 78 → f 94 → False):= fun t70 t78 t94 => upper 78 70 77 94 (by decide) t78 t70 (alt 12 (by simp) (by decide)) t94
  have p4774 : (f 70 → f 78 → f 110 → False):= fun t70 t78 t110 => upper 78 70 77 110 (by decide) t78 t70 (alt 12 (by simp) (by decide)) t110
  have p4776 : (f 78 → f 94 → f 110 → False):= fun t78 t94 t110 => upper 78 77 94 110 (by decide) t78 (alt 12 (by simp) (by decide)) t94 t110
  have p4863 : (f 79 → f 80 → f 96 → False):= fun t79 t80 t96 => upper 80 72 79 96 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t96
  have p4873 : (f 78 → f 80 → f 96 → False):= fun t78 t80 t96 => upper 80 72 78 96 (by decide) t80 (alt 7 (by simp) (by decide)) t78 t96
  have p4879 : (f 76 → f 80 → f 96 → False):= fun t76 t80 t96 => upper 80 72 76 96 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t96
  have p4885 : (f 80 → f 96 → f 112 → False):= fun t80 t96 t112 => upper 80 72 96 112 (by decide) t80 (alt 7 (by simp) (by decide)) t96 t112
  have p4964 : (f 82 → f 84 → f 86 → f 90 → False):= fun t82 t84 t86 t90 => upper 82 84 86 90 (by decide) t82 t84 t86 t90
  have p4966 : (f 82 → f 84 → f 86 → f 114 → False):= fun t82 t84 t86 t114 => upper 82 84 86 114 (by decide) t82 t84 t86 t114
  have p4967 : (f 18 → f 82 → f 84 → f 86 → False):= fun t18 t82 t84 t86 => upper 82 18 84 86 (by decide) t82 t18 t84 t86
  have p4969 : (f 82 → f 84 → f 90 → f 114 → False):= fun t82 t84 t90 t114 => upper 82 84 90 114 (by decide) t82 t84 t90 t114
  have p4970 : (f 18 → f 82 → f 84 → f 90 → False):= fun t18 t82 t84 t90 => upper 82 18 84 90 (by decide) t82 t18 t84 t90
  have p4985 : (¬f 18 → ¬f 66 → ¬f 81 → f 82 → ¬f 86 → ¬f 90 → ¬f 114 → False):= fun n18 n66 n81 n82 n86 n90 n114 => sideFive 17 1 16 21 25 49 19 (by decide +kernel) n82 n18 n66 n81 n86 n90 n114
  have p5002 : (f 83 → f 84 → f 87 → f 91 → False):= fun t83 t84 t87 t91 => upper 83 84 87 91 (by decide) t83 t84 t87 t91
  have p5003 : (f 67 → f 83 → f 84 → f 87 → False):= fun t67 t83 t84 t87 => upper 83 67 84 87 (by decide) t83 t67 t84 t87
  have p5006 : (f 67 → f 83 → f 84 → f 91 → False):= fun t67 t83 t84 t91 => upper 83 67 84 91 (by decide) t83 t67 t84 t91
  have p5009 : (f 67 → f 83 → f 84 → f 115 → False):= fun t67 t83 t84 t115 => upper 83 67 84 115 (by decide) t83 t67 t84 t115
  have p5010 : (f 19 → f 67 → f 83 → f 84 → False):= fun t19 t67 t83 t84 => upper 83 19 67 84 (by decide) t83 t19 t67 t84
  have p5080 : (¬f 20 → ¬f 68 → ¬f 82 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False):= fun n20 n68 n82 n84 n88 n92 n116 => sideFive 19 3 17 23 27 51 18 (by decide +kernel) n84 n20 n68 n82 n88 n92 n116
  have p5081 : (¬f 20 → ¬f 68 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False):= fun n20 n68 n83 n84 n88 n92 n116 => sideFive 19 3 18 23 27 51 17 (by decide +kernel) n84 n20 n68 n83 n88 n92 n116
  have p5083 : (¬f 20 → ¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 88 → ¬f 116 → False):= fun n20 n68 n82 n83 n84 n88 n116 => sideFive 19 3 17 18 23 51 27 (by decide +kernel) n84 n20 n68 n82 n83 n88 n116
  have p5085 : (¬f 20 → ¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → False):= fun n20 n68 n82 n83 n84 n88 n92 => sideFive 19 3 17 18 23 27 51 (by decide +kernel) n84 n20 n68 n82 n83 n88 n92
  have p5086 : (¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False):= fun n68 n82 n83 n84 n88 n92 n116 => sideSix 19 3 17 18 23 27 51 (by decide +kernel) n84 n68 n82 n83 n88 n92 n116
  have p5101 : (f 21 → f 85 → f 86 → f 93 → False):= fun t21 t85 t86 t93 => upper 85 21 86 93 (by decide) t85 t21 t86 t93
  have p5111 : (f 21 → f 85 → f 87 → f 93 → False):= fun t21 t85 t87 t93 => upper 85 21 87 93 (by decide) t85 t21 t87 t93
  have p5123 : (f 21 → f 85 → f 93 → f 117 → False):= fun t21 t85 t93 t117 => upper 85 21 93 117 (by decide) t85 t21 t93 t117
  have p5126 : (¬f 21 → ¬f 69 → ¬f 81 → f 85 → ¬f 86 → ¬f 93 → ¬f 117 → False):= fun n21 n69 n81 n85 n86 n93 n117 => sideFive 20 4 16 21 28 52 22 (by decide +kernel) n85 n21 n69 n81 n86 n93 n117
  have p5128 : (¬f 21 → ¬f 69 → ¬f 81 → f 85 → ¬f 86 → ¬f 87 → ¬f 117 → False):= fun n21 n69 n81 n85 n86 n87 n117 => sideFive 20 4 16 21 22 52 28 (by decide +kernel) n85 n21 n69 n81 n86 n87 n117
  have p5148 : (f 85 → f 86 → f 94 → f 118 → False):= fun t85 t86 t94 t118 => upper 86 85 94 118 (by decide) t86 t85 t94 t118
  have p5163 : (f 70 → f 82 → f 86 → f 94 → False):= fun t70 t82 t86 t94 => upper 86 70 82 94 (by decide) t86 t70 t82 t94
  have p5165 : (f 22 → f 82 → f 86 → f 94 → False):= fun t22 t82 t86 t94 => upper 86 22 82 94 (by decide) t86 t22 t82 t94
  have p5166 : (f 70 → f 82 → f 86 → f 118 → False):= fun t70 t82 t86 t118 => upper 86 70 82 118 (by decide) t86 t70 t82 t118
  have p5168 : (f 22 → f 82 → f 86 → f 118 → False):= fun t22 t82 t86 t118 => upper 86 22 82 118 (by decide) t86 t22 t82 t118
  have p5219 : (¬f 23 → ¬f 71 → ¬f 83 → f 87 → ¬f 88 → ¬f 95 → ¬f 119 → False):= fun n23 n71 n83 n87 n88 n95 n119 => sideFive 22 6 18 23 30 54 20 (by decide +kernel) n87 n23 n71 n83 n88 n95 n119
  have p5220 : (¬f 23 → ¬f 71 → ¬f 85 → f 87 → ¬f 88 → ¬f 95 → ¬f 119 → False):= fun n23 n71 n85 n87 n88 n95 n119 => sideFive 22 6 20 23 30 54 18 (by decide +kernel) n87 n23 n71 n85 n88 n95 n119
  have p5221 : (¬f 23 → ¬f 71 → ¬f 83 → ¬f 85 → f 87 → ¬f 88 → ¬f 119 → False):= fun n23 n71 n83 n85 n87 n88 n119 => sideFive 22 6 18 20 23 54 30 (by decide +kernel) n87 n23 n71 n83 n85 n88 n119
  have p5224 : (¬f 71 → ¬f 83 → ¬f 85 → f 87 → ¬f 88 → ¬f 95 → ¬f 119 → False):= fun n71 n83 n85 n87 n88 n95 n119 => sideSix 22 6 18 20 23 30 54 (by decide +kernel) n87 n71 n83 n85 n88 n95 n119
  have p5253 : (f 84 → f 88 → f 96 → False):= fun t84 t88 t96 => upper 88 72 84 96 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t96
  have p5274 : (f 89 → f 90 → f 91 → f 121 → False):= fun t89 t90 t91 t121 => upper 89 90 91 121 (by decide) t89 t90 t91 t121
  have p5278 : (f 89 → f 90 → f 93 → f 121 → False):= fun t89 t90 t93 t121 => upper 89 90 93 121 (by decide) t89 t90 t93 t121
  have p5306 : (¬f 25 → ¬f 73 → ¬f 81 → f 89 → ¬f 91 → ¬f 93 → ¬f 121 → False):= fun n25 n73 n81 n89 n91 n93 n121 => sideFive 24 8 16 26 28 56 25 (by decide +kernel) n89 n25 n73 n81 n91 n93 n121
  have p5324 : (f 82 → f 89 → f 90 → f 94 → False):= fun t82 t89 t90 t94 => upper 90 82 89 94 (by decide) t90 t82 t89 t94
  have p5326 : (f 89 → f 90 → f 94 → f 122 → False):= fun t89 t90 t94 t122 => upper 90 89 94 122 (by decide) t90 t89 t94 t122
  have p5344 : (f 74 → f 82 → f 90 → f 94 → False):= fun t74 t82 t90 t94 => upper 90 74 82 94 (by decide) t90 t74 t82 t94
  have p5349 : (f 26 → f 90 → f 94 → f 122 → False):= fun t26 t90 t94 t122 => upper 90 26 94 122 (by decide) t90 t26 t94 t122
  have p5350 : (f 74 → f 82 → f 90 → f 122 → False):= fun t74 t82 t90 t122 => upper 90 74 82 122 (by decide) t90 t74 t82 t122
  have p5351 : (f 26 → f 74 → f 82 → f 90 → False):= fun t26 t74 t82 t90 => upper 90 26 74 82 (by decide) t90 t26 t74 t82
  have p5352 : (f 26 → f 82 → f 90 → f 122 → False):= fun t26 t82 t90 t122 => upper 90 26 82 122 (by decide) t90 t26 t82 t122
  have p5354 : (¬f 26 → ¬f 74 → ¬f 82 → f 90 → ¬f 92 → ¬f 94 → ¬f 122 → False):= fun n26 n74 n82 n90 n92 n94 n122 => sideFive 25 9 17 27 29 57 24 (by decide +kernel) n90 n26 n74 n82 n92 n94 n122
  have p5357 : (¬f 26 → ¬f 74 → ¬f 89 → f 90 → ¬f 92 → ¬f 94 → ¬f 122 → False):= fun n26 n74 n89 n90 n92 n94 n122 => sideFive 25 9 24 27 29 57 17 (by decide +kernel) n90 n26 n74 n89 n92 n94 n122
  have p5358 : (¬f 26 → ¬f 82 → ¬f 89 → f 90 → ¬f 92 → ¬f 94 → ¬f 122 → False):= fun n26 n82 n89 n90 n92 n94 n122 => sideFive 25 17 24 27 29 57 9 (by decide +kernel) n90 n26 n82 n89 n92 n94 n122
  have p5359 : (¬f 26 → ¬f 74 → ¬f 82 → ¬f 89 → f 90 → ¬f 92 → ¬f 94 → False):= fun n26 n74 n82 n89 n90 n92 n94 => sideFive 25 9 17 24 27 29 57 (by decide +kernel) n90 n26 n74 n82 n89 n92 n94
  have p5363 : (f 90 → f 94 → f 122 → f 126 → False):= square 90 94 122 126 (by unfold near; decide)
  have p5380 : (f 75 → f 89 → f 91 → f 95 → False):= fun t75 t89 t91 t95 => upper 91 75 89 95 (by decide) t91 t75 t89 t95
  have p5381 : (f 89 → f 91 → f 95 → f 123 → False):= fun t89 t91 t95 t123 => upper 91 89 95 123 (by decide) t91 t89 t95 t123
  have p5389 : (f 75 → f 83 → f 91 → f 95 → False):= fun t75 t83 t91 t95 => upper 91 75 83 95 (by decide) t91 t75 t83 t95
  have p5400 : (¬f 27 → ¬f 75 → ¬f 83 → f 91 → ¬f 92 → ¬f 95 → ¬f 123 → False):= fun n27 n75 n83 n91 n92 n95 n123 => sideFive 26 10 18 27 30 58 24 (by decide +kernel) n91 n27 n75 n83 n92 n95 n123
  have p5401 : (¬f 27 → ¬f 75 → ¬f 83 → ¬f 89 → f 91 → ¬f 92 → ¬f 123 → False):= fun n27 n75 n83 n89 n91 n92 n123 => sideFive 26 10 18 24 27 58 30 (by decide +kernel) n91 n27 n75 n83 n89 n92 n123
  have p5402 : (¬f 27 → ¬f 75 → ¬f 89 → f 91 → ¬f 92 → ¬f 95 → ¬f 123 → False):= fun n27 n75 n89 n91 n92 n95 n123 => sideFive 26 10 24 27 30 58 18 (by decide +kernel) n91 n27 n75 n89 n92 n95 n123
  have p5403 : (¬f 27 → ¬f 83 → ¬f 89 → f 91 → ¬f 92 → ¬f 95 → ¬f 123 → False):= fun n27 n83 n89 n91 n92 n95 n123 => sideFive 26 18 24 27 30 58 10 (by decide +kernel) n91 n27 n83 n89 n92 n95 n123
  have p5404 : (¬f 27 → ¬f 75 → ¬f 83 → ¬f 89 → f 91 → ¬f 92 → ¬f 95 → False):= fun n27 n75 n83 n89 n91 n92 n95 => sideFive 26 10 18 24 27 30 58 (by decide +kernel) n91 n27 n75 n83 n89 n92 n95
  have p5408 : (f 91 → f 95 → f 123 → f 127 → False):= square 91 95 123 127 (by unfold near; decide)
  have p5414 : (f 84 → f 91 → f 92 → f 96 → False):= fun t84 t91 t92 t96 => upper 92 84 91 96 (by decide) t92 t84 t91 t96
  have p5424 : (f 84 → f 90 → f 92 → f 96 → False):= fun t84 t90 t92 t96 => upper 92 84 90 96 (by decide) t92 t84 t90 t96
  have p5435 : (f 84 → f 92 → f 96 → f 124 → False):= fun t84 t92 t96 t124 => upper 92 84 96 124 (by decide) t92 t84 t96 t124
  have p5436 : (f 28 → f 84 → f 92 → f 96 → False):= fun t28 t84 t92 t96 => upper 92 28 84 96 (by decide) t92 t28 t84 t96
  have p5454 : (f 93 → f 94 → f 95 → False):= fun t93 t94 t95 => upper 93 77 94 95 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t95
  have p5468 : (f 89 → f 93 → f 95 → False):= fun t89 t93 t95 => upper 93 77 89 95 (by decide) t93 (alt 12 (by simp) (by decide)) t89 t95
  have p5474 : (f 93 → f 95 → f 125 → False):= fun t93 t95 t125 => upper 93 77 95 125 (by decide) t93 (alt 12 (by simp) (by decide)) t95 t125
  have p5480 : (f 89 → f 93 → f 125 → False):= fun t89 t93 t125 => upper 93 77 89 125 (by decide) t93 (alt 12 (by simp) (by decide)) t89 t125
  have p5483 : (f 85 → f 93 → f 125 → False):= fun t85 t93 t125 => upper 93 77 85 125 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t125
  have p5491 : (¬f 29 → ¬f 85 → ¬f 89 → f 93 → ¬f 94 → ¬f 95 → ¬f 125 → False):= fun n29 n85 n89 n93 n94 n95 n125 => sideFive 28 20 24 29 30 60 12 (by decide +kernel) n93 n29 n85 n89 n94 n95 n125
  have p5497 : (f 90 → f 93 → f 94 → f 96 → False):= fun t90 t93 t94 t96 => upper 94 90 93 96 (by decide) t94 t90 t93 t96
  have p5498 : (f 86 → f 93 → f 94 → f 96 → False):= fun t86 t93 t94 t96 => upper 94 86 93 96 (by decide) t94 t86 t93 t96
  have p5500 : (f 93 → f 94 → f 96 → f 126 → False):= fun t93 t94 t96 t126 => upper 94 93 96 126 (by decide) t94 t93 t96 t126
  have p5504 : (f 90 → f 93 → f 94 → f 126 → False):= fun t90 t93 t94 t126 => upper 94 90 93 126 (by decide) t94 t90 t93 t126
  have p5507 : (f 86 → f 93 → f 94 → f 126 → False):= fun t86 t93 t94 t126 => upper 94 86 93 126 (by decide) t94 t86 t93 t126
  have p5512 : (f 86 → f 90 → f 94 → f 96 → False):= fun t86 t90 t94 t96 => upper 94 86 90 96 (by decide) t94 t86 t90 t96
  have p5513 : (f 78 → f 90 → f 94 → f 96 → False):= fun t78 t90 t94 t96 => upper 94 78 90 96 (by decide) t94 t78 t90 t96
  have p5514 : (f 90 → f 94 → f 96 → f 126 → False):= fun t90 t94 t96 t126 => upper 94 90 96 126 (by decide) t94 t90 t96 t126
  have p5515 : (f 30 → f 90 → f 94 → f 96 → False):= fun t30 t90 t94 t96 => upper 94 30 90 96 (by decide) t94 t30 t90 t96
  have p5516 : (f 78 → f 86 → f 94 → f 96 → False):= fun t78 t86 t94 t96 => upper 94 78 86 96 (by decide) t94 t78 t86 t96
  have p5517 : (f 86 → f 94 → f 96 → f 126 → False):= fun t86 t94 t96 t126 => upper 94 86 96 126 (by decide) t94 t86 t96 t126
  have p5518 : (f 30 → f 86 → f 94 → f 96 → False):= fun t30 t86 t94 t96 => upper 94 30 86 96 (by decide) t94 t30 t86 t96
  have p5519 : (f 78 → f 94 → f 96 → f 126 → False):= fun t78 t94 t96 t126 => upper 94 78 96 126 (by decide) t94 t78 t96 t126
  have p5521 : (f 30 → f 94 → f 96 → f 126 → False):= fun t30 t94 t96 t126 => upper 94 30 96 126 (by decide) t94 t30 t96 t126
  have p5523 : (f 86 → f 90 → f 94 → f 126 → False):= fun t86 t90 t94 t126 => upper 94 86 90 126 (by decide) t94 t86 t90 t126
  have p5525 : (f 78 → f 90 → f 94 → f 126 → False):= fun t78 t90 t94 t126 => upper 94 78 90 126 (by decide) t94 t78 t90 t126
  have p5533 : (¬f 30 → ¬f 78 → ¬f 86 → ¬f 90 → ¬f 93 → f 94 → ¬f 126 → False):= fun n30 n78 n86 n90 n93 n94 n126 => sideFive 29 13 21 25 28 61 31 (by decide +kernel) n94 n30 n78 n86 n90 n93 n126
  have p5540 : (f 91 → f 93 → f 95 → f 96 → False):= fun t91 t93 t95 t96 => upper 95 91 93 96 (by decide) t95 t91 t93 t96
  have p5541 : (f 87 → f 93 → f 95 → f 96 → False):= fun t87 t93 t95 t96 => upper 95 87 93 96 (by decide) t95 t87 t93 t96
  have p5543 : (f 93 → f 95 → f 96 → f 127 → False):= fun t93 t95 t96 t127 => upper 95 93 96 127 (by decide) t95 t93 t96 t127
  have p5545 : (f 87 → f 91 → f 95 → f 96 → False):= fun t87 t91 t95 t96 => upper 95 87 91 96 (by decide) t95 t87 t91 t96
  have p5547 : (f 91 → f 95 → f 96 → f 127 → False):= fun t91 t95 t96 t127 => upper 95 91 96 127 (by decide) t95 t91 t96 t127
  have p5550 : (f 87 → f 95 → f 96 → f 127 → False):= fun t87 t95 t96 t127 => upper 95 87 96 127 (by decide) t95 t87 t96 t127
  have p5554 : (f 31 → f 95 → f 96 → f 127 → False):= fun t31 t95 t96 t127 => upper 95 31 96 127 (by decide) t95 t31 t96 t127
  have p5560 : (f 87 → f 93 → f 95 → f 127 → False):= fun t87 t93 t95 t127 => upper 95 87 93 127 (by decide) t95 t87 t93 t127
  have p5566 : (f 87 → f 91 → f 95 → f 127 → False):= fun t87 t91 t95 t127 => upper 95 87 91 127 (by decide) t95 t87 t91 t127
  have p5618 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → f 96 → ¬f 128 → False):= fun n32 n80 n88 n92 n94 n96 n128 => sideFive 31 15 23 27 29 63 30 (by decide +kernel) n96 n32 n80 n88 n92 n94 n128
  have p5619 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 95 → f 96 → ¬f 128 → False):= fun n32 n80 n88 n92 n95 n96 n128 => sideFive 31 15 23 27 30 63 29 (by decide +kernel) n96 n32 n80 n88 n92 n95 n128
  have p5620 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False):= fun n32 n80 n88 n94 n95 n96 n128 => sideFive 31 15 23 29 30 63 27 (by decide +kernel) n96 n32 n80 n88 n94 n95 n128
  have p5622 : (¬f 32 → ¬f 88 → ¬f 92 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False):= fun n32 n88 n92 n94 n95 n96 n128 => sideFive 31 23 27 29 30 63 15 (by decide +kernel) n96 n32 n88 n92 n94 n95 n128
  have p5624 : (¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False):= fun n80 n88 n92 n94 n95 n96 n128 => sideSix 31 15 23 27 29 30 63 (by decide +kernel) n96 n80 n88 n92 n94 n95 n128
  have p5692 : (f 98 → f 100 → f 102 → f 106 → False):= fun t98 t100 t102 t106 => upper 98 100 102 106 (by decide) t98 t100 t102 t106
  have p5695 : (f 34 → f 98 → f 100 → f 102 → False):= fun t34 t98 t100 t102 => upper 98 34 100 102 (by decide) t98 t34 t100 t102
  have p5698 : (f 34 → f 98 → f 100 → f 106 → False):= fun t34 t98 t100 t106 => upper 98 34 100 106 (by decide) t98 t34 t100 t106
  have p5700 : (f 34 → f 98 → f 100 → f 114 → False):= fun t34 t98 t100 t114 => upper 98 34 100 114 (by decide) t98 t34 t100 t114
  have p5703 : (f 66 → f 98 → f 102 → f 106 → False):= fun t66 t98 t102 t106 => upper 98 66 102 106 (by decide) t98 t66 t102 t106
  have p5713 : (¬f 34 → ¬f 66 → ¬f 97 → f 98 → ¬f 102 → ¬f 106 → ¬f 114 → False):= fun n34 n66 n97 n98 n102 n106 n114 => sideFive 33 1 32 37 41 49 35 (by decide +kernel) n98 n34 n66 n97 n102 n106 n114
  have p5715 : (¬f 34 → ¬f 66 → ¬f 97 → f 98 → ¬f 100 → ¬f 102 → ¬f 114 → False):= fun n34 n66 n97 n98 n100 n102 n114 => sideFive 33 1 32 35 37 49 41 (by decide +kernel) n98 n34 n66 n97 n100 n102 n114
  have p5720 : (f 98 → f 100 → f 106 → f 108 → False):= square 98 100 106 108 (by unfold near; decide)
  have p5750 : (f 99 → f 103 → f 107 → f 115 → False):= fun t99 t103 t107 t115 => upper 99 103 107 115 (by decide) t99 t103 t107 t115
  have p5751 : (f 67 → f 99 → f 103 → f 107 → False):= fun t67 t99 t103 t107 => upper 99 67 103 107 (by decide) t99 t67 t103 t107
  have p5762 : (¬f 35 → ¬f 67 → ¬f 97 → f 99 → ¬f 100 → ¬f 107 → ¬f 115 → False):= fun n35 n67 n97 n99 n100 n107 n115 => sideFive 34 2 32 35 42 50 38 (by decide +kernel) n99 n35 n67 n97 n100 n107 n115
  have p5808 : (¬f 36 → ¬f 68 → ¬f 98 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False):= fun n36 n68 n98 n100 n104 n108 n116 => sideFive 35 3 33 39 43 51 34 (by decide +kernel) n100 n36 n68 n98 n104 n108 n116
  have p5809 : (¬f 36 → ¬f 68 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False):= fun n36 n68 n99 n100 n104 n108 n116 => sideFive 35 3 34 39 43 51 33 (by decide +kernel) n100 n36 n68 n99 n104 n108 n116
  have p5811 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 116 → False):= fun n36 n68 n98 n99 n100 n104 n116 => sideFive 35 3 33 34 39 51 43 (by decide +kernel) n100 n36 n68 n98 n99 n104 n116
  have p5812 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → False):= fun n36 n68 n98 n99 n100 n104 n108 => sideFive 35 3 33 34 39 43 51 (by decide +kernel) n100 n36 n68 n98 n99 n104 n108
  have p5814 : (¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False):= fun n68 n98 n99 n100 n104 n108 n116 => sideSix 35 3 33 34 39 43 51 (by decide +kernel) n100 n68 n98 n99 n104 n108 n116
  have p5817 : (f 100 → f 108 → f 116 → f 124 → False):= square 100 108 116 124 (by unfold near; decide)
  have p5819 : (f 101 → f 102 → f 103 → f 109 → False):= fun t101 t102 t103 t109 => upper 101 102 103 109 (by decide) t101 t102 t103 t109
  have p5820 : (f 101 → f 102 → f 103 → f 117 → False):= fun t101 t102 t103 t117 => upper 101 102 103 117 (by decide) t101 t102 t103 t117
  have p5837 : (f 101 → f 103 → f 109 → f 117 → False):= fun t101 t103 t109 t117 => upper 101 103 109 117 (by decide) t101 t103 t109 t117
  have p5872 : (f 98 → f 101 → f 102 → f 118 → False):= fun t98 t101 t102 t118 => upper 102 98 101 118 (by decide) t102 t98 t101 t118
  have p5873 : (f 70 → f 98 → f 101 → f 102 → False):= fun t70 t98 t101 t102 => upper 102 70 98 101 (by decide) t102 t70 t98 t101
  have p5876 : (f 70 → f 101 → f 102 → f 110 → False):= fun t70 t101 t102 t110 => upper 102 70 101 110 (by decide) t102 t70 t101 t110
  have p5878 : (f 70 → f 101 → f 102 → f 118 → False):= fun t70 t101 t102 t118 => upper 102 70 101 118 (by decide) t102 t70 t101 t118
  have p5880 : (f 38 → f 70 → f 101 → f 102 → False):= fun t38 t70 t101 t102 => upper 102 38 70 101 (by decide) t102 t38 t70 t101
  have p5894 : (f 70 → f 98 → f 102 → f 118 → False):= fun t70 t98 t102 t118 => upper 102 70 98 118 (by decide) t102 t70 t98 t118
  have p5897 : (f 70 → f 102 → f 110 → f 118 → False):= fun t70 t102 t110 t118 => upper 102 70 110 118 (by decide) t102 t70 t110 t118
  have p5901 : (¬f 38 → ¬f 70 → ¬f 98 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False):= fun n38 n70 n98 n102 n104 n110 n118 => sideFive 37 5 33 39 45 53 36 (by decide +kernel) n102 n38 n70 n98 n104 n110 n118
  have p5903 : (¬f 38 → ¬f 70 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False):= fun n38 n70 n101 n102 n104 n110 n118 => sideFive 37 5 36 39 45 53 33 (by decide +kernel) n102 n38 n70 n101 n104 n110 n118
  have p5905 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → False):= fun n38 n70 n98 n101 n102 n104 n110 => sideFive 37 5 33 36 39 45 53 (by decide +kernel) n102 n38 n70 n98 n101 n104 n110
  have p5910 : (f 102 → f 110 → f 118 → f 126 → False):= square 102 110 118 126 (by unfold near; decide)
  have p5947 : (¬f 39 → ¬f 71 → ¬f 99 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False):= fun n39 n71 n99 n103 n104 n111 n119 => sideFive 38 6 34 39 46 54 36 (by decide +kernel) n103 n39 n71 n99 n104 n111 n119
  have p5948 : (¬f 39 → ¬f 71 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False):= fun n39 n71 n101 n103 n104 n111 n119 => sideFive 38 6 36 39 46 54 34 (by decide +kernel) n103 n39 n71 n101 n104 n111 n119
  have p5949 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 119 → False):= fun n39 n71 n99 n101 n103 n104 n119 => sideFive 38 6 34 36 39 54 46 (by decide +kernel) n103 n39 n71 n99 n101 n104 n119
  have p5950 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → False):= fun n39 n71 n99 n101 n103 n104 n111 => sideFive 38 6 34 36 39 46 54 (by decide +kernel) n103 n39 n71 n99 n101 n104 n111
  have p5968 : (f 103 → f 104 → f 120 → False):= fun t103 t104 t120 => upper 104 72 103 120 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t120
  have p6082 : (¬f 42 → ¬f 74 → ¬f 98 → f 106 → ¬f 108 → ¬f 110 → ¬f 122 → False):= fun n42 n74 n98 n106 n108 n110 n122 => sideFive 41 9 33 43 45 57 40 (by decide +kernel) n106 n42 n74 n98 n108 n110 n122
  have p6086 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → False):= fun n42 n74 n98 n105 n106 n108 n110 => sideFive 41 9 33 40 43 45 57 (by decide +kernel) n106 n42 n74 n98 n105 n108 n110
  have p6090 : (f 106 → f 108 → f 122 → f 124 → False):= square 106 108 122 124 (by unfold near; decide)
  have p6091 : (f 106 → f 110 → f 122 → f 126 → False):= square 106 110 122 126 (by unfold near; decide)
  have p6156 : (f 100 → f 106 → f 108 → f 124 → False):= fun t100 t106 t108 t124 => upper 108 100 106 124 (by decide) t108 t100 t106 t124
  have p6157 : (f 76 → f 100 → f 106 → f 108 → False):= fun t76 t100 t106 t108 => upper 108 76 100 106 (by decide) t108 t76 t100 t106
  have p6159 : (f 76 → f 106 → f 108 → f 124 → False):= fun t76 t106 t108 t124 => upper 108 76 106 124 (by decide) t108 t76 t106 t124
  have p6168 : (f 76 → f 100 → f 108 → f 124 → False):= fun t76 t100 t108 t124 => upper 108 76 100 124 (by decide) t108 t76 t100 t124
  have p6173 : (¬f 44 → ¬f 76 → ¬f 100 → ¬f 107 → f 108 → ¬f 112 → ¬f 124 → False):= fun n44 n76 n100 n107 n108 n112 n124 => sideFive 43 11 35 42 47 59 41 (by decide +kernel) n108 n44 n76 n100 n107 n112 n124
  have p6175 : (¬f 44 → ¬f 76 → ¬f 106 → ¬f 107 → f 108 → ¬f 112 → ¬f 124 → False):= fun n44 n76 n106 n107 n108 n112 n124 => sideFive 43 11 41 42 47 59 35 (by decide +kernel) n108 n44 n76 n106 n107 n112 n124
  have p6176 : (¬f 44 → ¬f 76 → ¬f 100 → ¬f 106 → ¬f 107 → f 108 → ¬f 112 → False):= fun n44 n76 n100 n106 n107 n108 n112 => sideFive 43 11 35 41 42 47 59 (by decide +kernel) n108 n44 n76 n100 n106 n107 n112
  have p6177 : (¬f 44 → ¬f 100 → ¬f 106 → ¬f 107 → f 108 → ¬f 112 → ¬f 124 → False):= fun n44 n100 n106 n107 n108 n112 n124 => sideFive 43 35 41 42 47 59 11 (by decide +kernel) n108 n44 n100 n106 n107 n112 n124
  have p6200 : (f 101 → f 109 → f 111 → False):= fun t101 t109 t111 => upper 109 77 101 111 (by decide) t109 (alt 12 (by simp) (by decide)) t101 t111
  have p6230 : (f 102 → f 106 → f 109 → f 110 → False):= fun t102 t106 t109 t110 => upper 110 102 106 109 (by decide) t110 t102 t106 t109
  have p6234 : (f 102 → f 109 → f 110 → f 126 → False):= fun t102 t109 t110 t126 => upper 110 102 109 126 (by decide) t110 t102 t109 t126
  have p6250 : (f 102 → f 106 → f 110 → f 126 → False):= fun t102 t106 t110 t126 => upper 110 102 106 126 (by decide) t110 t102 t106 t126
  have p6251 : (f 78 → f 102 → f 106 → f 110 → False):= fun t78 t102 t106 t110 => upper 110 78 102 106 (by decide) t110 t78 t102 t106
  have p6252 : (f 46 → f 102 → f 106 → f 110 → False):= fun t46 t102 t106 t110 => upper 110 46 102 106 (by decide) t110 t46 t102 t106
  have p6253 : (f 78 → f 106 → f 110 → f 126 → False):= fun t78 t106 t110 t126 => upper 110 78 106 126 (by decide) t110 t78 t106 t126
  have p6254 : (f 46 → f 106 → f 110 → f 126 → False):= fun t46 t106 t110 t126 => upper 110 46 106 126 (by decide) t110 t46 t106 t126
  have p6257 : (f 46 → f 102 → f 110 → f 126 → False):= fun t46 t102 t110 t126 => upper 110 46 102 126 (by decide) t110 t46 t102 t126
  have p6277 : (f 103 → f 111 → f 112 → f 127 → False):= fun t103 t111 t112 t127 => upper 111 103 112 127 (by decide) t111 t103 t112 t127
  have p6283 : (f 103 → f 107 → f 109 → f 111 → False):= fun t103 t107 t109 t111 => upper 111 103 107 109 (by decide) t111 t103 t107 t109
  have p6293 : (f 103 → f 107 → f 111 → f 127 → False):= fun t103 t107 t111 t127 => upper 111 103 107 127 (by decide) t111 t103 t107 t127
  have p6297 : (f 47 → f 107 → f 111 → f 127 → False):= fun t47 t107 t111 t127 => upper 111 47 107 127 (by decide) t111 t47 t107 t127
  have p6299 : (f 79 → f 103 → f 111 → f 127 → False):= fun t79 t103 t111 t127 => upper 111 79 103 127 (by decide) t111 t79 t103 t127
  have p6300 : (f 47 → f 103 → f 111 → f 127 → False):= fun t47 t103 t111 t127 => upper 111 47 103 127 (by decide) t111 t47 t103 t127
  have p6357 : (f 114 → f 115 → False):= fun t114 t115 => upper 113 49 114 115 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t114 t115
  have p6361 : (f 114 → f 117 → False):= fun t114 t117 => upper 113 49 114 117 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t114 t117
  have p6364 : (f 114 → f 121 → False):= fun t114 t121 => upper 113 49 114 121 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t114 t121
  have p6371 : (f 115 → f 117 → False):= fun t115 t117 => upper 113 49 115 117 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t115 t117
  have p6374 : (f 115 → f 121 → False):= fun t115 t121 => upper 113 49 115 121 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t115 t121
  have p6380 : (f 117 → f 121 → False):= fun t117 t121 => upper 113 49 117 121 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t117 t121
  have p6394 : (¬f 81 → ¬f 97 → ¬f 114 → ¬f 115 → ¬f 117 → ¬f 121 → False):= sideSix 48 16 32 49 50 52 56 (by decide +kernel) (alt 48 (by simp) (by decide))
  have p6404 : (f 82 → f 114 → f 116 → False):= fun t82 t114 t116 => upper 114 82 113 116 (by decide) t114 t82 (alt 48 (by simp) (by decide)) t116
  have p6406 : (f 114 → f 118 → f 122 → False):= fun t114 t118 t122 => upper 114 113 118 122 (by decide) t114 (alt 48 (by simp) (by decide)) t118 t122
  have p6407 : (f 98 → f 114 → f 118 → False):= fun t98 t114 t118 => upper 114 98 113 118 (by decide) t114 t98 (alt 48 (by simp) (by decide)) t118
  have p6408 : (f 82 → f 114 → f 118 → False):= fun t82 t114 t118 => upper 114 82 113 118 (by decide) t114 t82 (alt 48 (by simp) (by decide)) t118
  have p6410 : (f 98 → f 114 → f 122 → False):= fun t98 t114 t122 => upper 114 98 113 122 (by decide) t114 t98 (alt 48 (by simp) (by decide)) t122
  have p6411 : (f 82 → f 114 → f 122 → False):= fun t82 t114 t122 => upper 114 82 113 122 (by decide) t114 t82 (alt 48 (by simp) (by decide)) t122
  have p6413 : (f 82 → f 98 → f 114 → False):= fun t82 t98 t114 => upper 114 82 98 113 (by decide) t114 t82 t98 (alt 48 (by simp) (by decide))
  have p6463 : (f 83 → f 115 → f 119 → False):= fun t83 t115 t119 => upper 115 83 113 119 (by decide) t115 t83 (alt 48 (by simp) (by decide)) t119
  have p6468 : (f 83 → f 99 → f 115 → False):= fun t83 t99 t115 => upper 115 83 99 113 (by decide) t115 t83 t99 (alt 48 (by simp) (by decide))
  have p6482 : (¬f 51 → ¬f 83 → ¬f 99 → f 115 → ¬f 116 → ¬f 119 → ¬f 123 → False):= fun n51 n83 n99 n115 n116 n119 n123 => sideFive 50 18 34 51 54 58 48 (by decide +kernel) n115 n51 n83 n99 n116 n119 n123
  have p6496 : (f 115 → f 116 → f 120 → f 124 → False):= fun t115 t116 t120 t124 => upper 116 115 120 124 (by decide) t116 t115 t120 t124
  have p6498 : (f 84 → f 115 → f 116 → f 120 → False):= fun t84 t115 t116 t120 => upper 116 84 115 120 (by decide) t116 t84 t115 t120
  have p6501 : (f 84 → f 115 → f 116 → f 124 → False):= fun t84 t115 t116 t124 => upper 116 84 115 124 (by decide) t116 t84 t115 t124
  have p6506 : (f 114 → f 116 → f 120 → f 124 → False):= fun t114 t116 t120 t124 => upper 116 114 120 124 (by decide) t116 t114 t120 t124
  have p6508 : (f 84 → f 114 → f 116 → f 120 → False):= fun t84 t114 t116 t120 => upper 116 84 114 120 (by decide) t116 t84 t114 t120
  have p6516 : (f 100 → f 116 → f 120 → f 124 → False):= fun t100 t116 t120 t124 => upper 116 100 120 124 (by decide) t116 t100 t120 t124
  have p6517 : (f 84 → f 116 → f 120 → f 124 → False):= fun t84 t116 t120 t124 => upper 116 84 120 124 (by decide) t116 t84 t120 t124
  have p6519 : (f 84 → f 100 → f 116 → f 120 → False):= fun t84 t100 t116 t120 => upper 116 84 100 120 (by decide) t116 t84 t100 t120
  have p6521 : (f 52 → f 84 → f 116 → f 120 → False):= fun t52 t84 t116 t120 => upper 116 52 84 120 (by decide) t116 t52 t84 t120
  have p6522 : (f 84 → f 100 → f 116 → f 124 → False):= fun t84 t100 t116 t124 => upper 116 84 100 124 (by decide) t116 t84 t100 t124
  have p6540 : (f 101 → f 117 → f 118 → False):= fun t101 t117 t118 => upper 117 101 113 118 (by decide) t117 t101 (alt 48 (by simp) (by decide)) t118
  have p6559 : (f 101 → f 117 → f 125 → False):= fun t101 t117 t125 => upper 117 101 113 125 (by decide) t117 t101 (alt 48 (by simp) (by decide)) t125
  have p6580 : (f 117 → f 118 → f 120 → f 126 → False):= fun t117 t118 t120 t126 => upper 118 117 120 126 (by decide) t118 t117 t120 t126
  have p6581 : (f 102 → f 117 → f 118 → f 120 → False):= fun t102 t117 t118 t120 => upper 118 102 117 120 (by decide) t118 t102 t117 t120
  have p6582 : (f 86 → f 117 → f 118 → f 120 → False):= fun t86 t117 t118 t120 => upper 118 86 117 120 (by decide) t118 t86 t117 t120
  have p6588 : (f 102 → f 117 → f 118 → f 126 → False):= fun t102 t117 t118 t126 => upper 118 102 117 126 (by decide) t118 t102 t117 t126
  have p6594 : (f 114 → f 118 → f 120 → f 126 → False):= fun t114 t118 t120 t126 => upper 118 114 120 126 (by decide) t118 t114 t120 t126
  have p6598 : (f 102 → f 118 → f 120 → f 126 → False):= fun t102 t118 t120 t126 => upper 118 102 120 126 (by decide) t118 t102 t120 t126
  have p6599 : (f 86 → f 118 → f 120 → f 126 → False):= fun t86 t118 t120 t126 => upper 118 86 120 126 (by decide) t118 t86 t120 t126
  have p6600 : (f 54 → f 118 → f 120 → f 126 → False):= fun t54 t118 t120 t126 => upper 118 54 120 126 (by decide) t118 t54 t120 t126
  have p6601 : (f 86 → f 102 → f 118 → f 120 → False):= fun t86 t102 t118 t120 => upper 118 86 102 120 (by decide) t118 t86 t102 t120
  have p6602 : (f 54 → f 102 → f 118 → f 120 → False):= fun t54 t102 t118 t120 => upper 118 54 102 120 (by decide) t118 t54 t102 t120
  have p6603 : (f 54 → f 86 → f 118 → f 120 → False):= fun t54 t86 t118 t120 => upper 118 54 86 120 (by decide) t118 t54 t86 t120
  have p6631 : (f 103 → f 119 → f 120 → f 127 → False):= fun t103 t119 t120 t127 => upper 119 103 120 127 (by decide) t119 t103 t120 t127
  have p6641 : (f 103 → f 117 → f 119 → f 127 → False):= fun t103 t117 t119 t127 => upper 119 103 117 127 (by decide) t119 t103 t117 t127
  have p6647 : (f 103 → f 115 → f 119 → f 127 → False):= fun t103 t115 t119 t127 => upper 119 103 115 127 (by decide) t119 t103 t115 t127
  have p6650 : (f 87 → f 103 → f 115 → f 119 → False):= fun t87 t103 t115 t119 => upper 119 87 103 115 (by decide) t119 t87 t103 t115
  have p6653 : (f 87 → f 103 → f 119 → f 127 → False):= fun t87 t103 t119 t127 => upper 119 87 103 127 (by decide) t119 t87 t103 t127
  have p6683 : (f 56 → f 116 → f 118 → f 120 → False):= fun t56 t116 t118 t120 => upper 120 56 116 118 (by decide) t120 t56 t116 t118
  have p6700 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 118 → f 120 → ¬f 128 → False):= fun n56 n88 n104 n116 n118 n120 n128 => sideFive 55 23 39 51 53 63 54 (by decide +kernel) n120 n56 n88 n104 n116 n118 n128
  have p6701 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 119 → f 120 → ¬f 128 → False):= fun n56 n88 n104 n116 n119 n120 n128 => sideFive 55 23 39 51 54 63 53 (by decide +kernel) n120 n56 n88 n104 n116 n119 n128
  have p6702 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 118 → ¬f 119 → f 120 → ¬f 128 → False):= fun n56 n88 n104 n118 n119 n120 n128 => sideFive 55 23 39 53 54 63 51 (by decide +kernel) n120 n56 n88 n104 n118 n119 n128
  have p6703 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 118 → ¬f 119 → f 120 → False):= fun n56 n88 n104 n116 n118 n119 n120 => sideFive 55 23 39 51 53 54 63 (by decide +kernel) n120 n56 n88 n104 n116 n118 n119
  have p6705 : (¬f 56 → ¬f 104 → ¬f 116 → ¬f 118 → ¬f 119 → f 120 → ¬f 128 → False):= fun n56 n104 n116 n118 n119 n120 n128 => sideFive 55 39 51 53 54 63 23 (by decide +kernel) n120 n56 n104 n116 n118 n119 n128
  have p6706 : (¬f 88 → ¬f 104 → ¬f 116 → ¬f 118 → ¬f 119 → f 120 → ¬f 128 → False):= fun n88 n104 n116 n118 n119 n120 n128 => sideSix 55 23 39 51 53 54 63 (by decide +kernel) n120 n88 n104 n116 n118 n119 n128
  have p6716 : (f 105 → f 121 → f 122 → False):= fun t105 t121 t122 => upper 121 105 113 122 (by decide) t121 t105 (alt 48 (by simp) (by decide)) t122
  have p6727 : (f 89 → f 121 → f 123 → False):= fun t89 t121 t123 => upper 121 89 113 123 (by decide) t121 t89 (alt 48 (by simp) (by decide)) t123
  have p6733 : (f 89 → f 121 → f 125 → False):= fun t89 t121 t125 => upper 121 89 113 125 (by decide) t121 t89 (alt 48 (by simp) (by decide)) t125
  have p6752 : (f 121 → f 122 → f 124 → f 126 → False):= fun t121 t122 t124 t126 => upper 122 121 124 126 (by decide) t122 t121 t124 t126
  have p6755 : (f 90 → f 121 → f 122 → f 124 → False):= fun t90 t121 t122 t124 => upper 122 90 121 124 (by decide) t122 t90 t121 t124
  have p6758 : (f 106 → f 121 → f 122 → f 126 → False):= fun t106 t121 t122 t126 => upper 122 106 121 126 (by decide) t122 t106 t121 t126
  have p6760 : (f 58 → f 121 → f 122 → f 126 → False):= fun t58 t121 t122 t126 => upper 122 58 121 126 (by decide) t122 t58 t121 t126
  have p6764 : (f 90 → f 106 → f 121 → f 122 → False):= fun t90 t106 t121 t122 => upper 122 90 106 121 (by decide) t122 t90 t106 t121
  have p6768 : (f 106 → f 122 → f 124 → f 126 → False):= fun t106 t122 t124 t126 => upper 122 106 124 126 (by decide) t122 t106 t124 t126
  have p6769 : (f 90 → f 122 → f 124 → f 126 → False):= fun t90 t122 t124 t126 => upper 122 90 124 126 (by decide) t122 t90 t124 t126
  have p6770 : (f 58 → f 122 → f 124 → f 126 → False):= fun t58 t122 t124 t126 => upper 122 58 124 126 (by decide) t122 t58 t124 t126
  have p6774 : (f 90 → f 106 → f 122 → f 124 → False):= fun t90 t106 t122 t124 => upper 122 90 106 124 (by decide) t122 t90 t106 t124
  have p6775 : (f 58 → f 106 → f 122 → f 124 → False):= fun t58 t106 t122 t124 => upper 122 58 106 124 (by decide) t122 t58 t106 t124
  have p6776 : (f 58 → f 90 → f 122 → f 124 → False):= fun t58 t90 t122 t124 => upper 122 58 90 124 (by decide) t122 t58 t90 t124
  have p6777 : (f 106 → f 114 → f 122 → f 126 → False):= fun t106 t114 t122 t126 => upper 122 106 114 126 (by decide) t122 t106 t114 t126
  have p6780 : (f 90 → f 106 → f 122 → f 126 → False):= fun t90 t106 t122 t126 => upper 122 90 106 126 (by decide) t122 t90 t106 t126
  have p6781 : (f 58 → f 106 → f 122 → f 126 → False):= fun t58 t106 t122 t126 => upper 122 58 106 126 (by decide) t122 t58 t106 t126
  have p6782 : (f 58 → f 90 → f 122 → f 126 → False):= fun t58 t90 t122 t126 => upper 122 58 90 126 (by decide) t122 t58 t90 t126
  have p6786 : (f 58 → f 90 → f 106 → f 122 → False):= fun t58 t90 t106 t122 => upper 122 58 90 106 (by decide) t122 t58 t90 t106
  have p6795 : (f 121 → f 123 → f 124 → f 127 → False):= fun t121 t123 t124 t127 => upper 123 121 124 127 (by decide) t123 t121 t124 t127
  have p6798 : (f 91 → f 121 → f 123 → f 124 → False):= fun t91 t121 t123 t124 => upper 123 91 121 124 (by decide) t123 t91 t121 t124
  have p6800 : (f 115 → f 123 → f 124 → f 127 → False):= fun t115 t123 t124 t127 => upper 123 115 124 127 (by decide) t123 t115 t124 t127
  have p6802 : (f 91 → f 123 → f 124 → f 127 → False):= fun t91 t123 t124 t127 => upper 123 91 124 127 (by decide) t123 t91 t124 t127
  have p6805 : (f 91 → f 115 → f 123 → f 124 → False):= fun t91 t115 t123 t124 => upper 123 91 115 124 (by decide) t123 t91 t115 t124
  have p6812 : (f 91 → f 121 → f 123 → f 127 → False):= fun t91 t121 t123 t127 => upper 123 91 121 127 (by decide) t123 t91 t121 t127
  have p6813 : (f 59 → f 121 → f 123 → f 127 → False):= fun t59 t121 t123 t127 => upper 123 59 121 127 (by decide) t123 t59 t121 t127
  have p6821 : (f 91 → f 115 → f 123 → f 127 → False):= fun t91 t115 t123 t127 => upper 123 91 115 127 (by decide) t123 t91 t115 t127
  have p6822 : (f 59 → f 115 → f 123 → f 127 → False):= fun t59 t115 t123 t127 => upper 123 59 115 127 (by decide) t123 t59 t115 t127
  have p6824 : (f 59 → f 107 → f 123 → f 127 → False):= fun t59 t107 t123 t127 => upper 123 59 107 127 (by decide) t123 t59 t107 t127
  have p6825 : (f 59 → f 91 → f 123 → f 127 → False):= fun t59 t91 t123 t127 => upper 123 59 91 127 (by decide) t123 t59 t91 t127
  have p6832 : (¬f 59 → ¬f 91 → ¬f 107 → ¬f 115 → ¬f 121 → f 123 → ¬f 124 → False):= fun n59 n91 n107 n115 n121 n123 n124 => sideFive 58 26 42 50 56 59 62 (by decide +kernel) n123 n59 n91 n107 n115 n121 n124
  have p6849 : (f 60 → f 116 → f 123 → f 124 → False):= fun t60 t116 t123 t124 => upper 124 60 116 123 (by decide) t124 t60 t116 t123
  have p6873 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n116 n122 n124 n128 => sideFive 59 27 43 51 57 63 58 (by decide +kernel) n124 n60 n92 n108 n116 n122 n128
  have p6874 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n116 n123 n124 n128 => sideFive 59 27 43 51 58 63 57 (by decide +kernel) n124 n60 n92 n108 n116 n123 n128
  have p6876 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n122 n123 n124 n128 => sideFive 59 27 43 57 58 63 51 (by decide +kernel) n124 n60 n92 n108 n122 n123 n128
  have p6877 : (¬f 60 → ¬f 92 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n116 n122 n123 n124 n128 => sideFive 59 27 51 57 58 63 43 (by decide +kernel) n124 n60 n92 n116 n122 n123 n128
  have p6879 : (¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n92 n108 n116 n122 n123 n124 n128 => sideSix 59 27 43 51 57 58 63 (by decide +kernel) n124 n92 n108 n116 n122 n123 n128
  have p6880 : (f 121 → f 125 → f 126 → f 127 → False):= fun t121 t125 t126 t127 => upper 125 121 126 127 (by decide) t125 t121 t126 t127
  have p6881 : (f 117 → f 125 → f 126 → f 127 → False):= fun t117 t125 t126 t127 => upper 125 117 126 127 (by decide) t125 t117 t126 t127
  have p6882 : (f 109 → f 125 → f 126 → f 127 → False):= fun t109 t125 t126 t127 => upper 125 109 126 127 (by decide) t125 t109 t126 t127
  have p6883 : (f 93 → f 125 → f 126 → f 127 → False):= fun t93 t125 t126 t127 => upper 125 93 126 127 (by decide) t125 t93 t126 t127
  have p6887 : (f 93 → f 121 → f 125 → f 126 → False):= fun t93 t121 t125 t126 => upper 125 93 121 126 (by decide) t125 t93 t121 t126
  have p6890 : (f 93 → f 117 → f 125 → f 126 → False):= fun t93 t117 t125 t126 => upper 125 93 117 126 (by decide) t125 t93 t117 t126
  have p6897 : (f 93 → f 121 → f 125 → f 127 → False):= fun t93 t121 t125 t127 => upper 125 93 121 127 (by decide) t125 t93 t121 t127
  have p6900 : (f 93 → f 117 → f 125 → f 127 → False):= fun t93 t117 t125 t127 => upper 125 93 117 127 (by decide) t125 t93 t117 t127
  have p6958 : (¬f 62 → ¬f 94 → ¬f 110 → ¬f 118 → ¬f 122 → f 126 → ¬f 128 → False):= fun n62 n94 n110 n118 n122 n126 n128 => sideFive 61 29 45 53 57 63 60 (by decide +kernel) n126 n62 n94 n110 n118 n122 n128
  have p6960 : (¬f 62 → ¬f 94 → ¬f 110 → ¬f 118 → ¬f 125 → f 126 → ¬f 128 → False):= fun n62 n94 n110 n118 n125 n126 n128 => sideFive 61 29 45 53 60 63 57 (by decide +kernel) n126 n62 n94 n110 n118 n125 n128
  have p6961 : (¬f 62 → ¬f 94 → ¬f 110 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False):= fun n62 n94 n110 n122 n125 n126 n128 => sideFive 61 29 45 57 60 63 53 (by decide +kernel) n126 n62 n94 n110 n122 n125 n128
  have p6962 : (¬f 62 → ¬f 94 → ¬f 118 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False):= fun n62 n94 n118 n122 n125 n126 n128 => sideFive 61 29 53 57 60 63 45 (by decide +kernel) n126 n62 n94 n118 n122 n125 n128
  have p6963 : (¬f 62 → ¬f 110 → ¬f 118 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False):= fun n62 n110 n118 n122 n125 n126 n128 => sideFive 61 45 53 57 60 63 29 (by decide +kernel) n126 n62 n110 n118 n122 n125 n128
  have p6982 : (f 95 → f 123 → f 125 → f 127 → False):= fun t95 t123 t125 t127 => upper 127 95 123 125 (by decide) t127 t95 t123 t125
  have p6987 : (f 95 → f 111 → f 125 → f 127 → False):= fun t95 t111 t125 t127 => upper 127 95 111 125 (by decide) t127 t95 t111 t125
  have p6993 : (f 95 → f 111 → f 123 → f 127 → False):= fun t95 t111 t123 t127 => upper 127 95 111 123 (by decide) t127 t95 t111 t123
  have p7003 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 123 → ¬f 125 → f 127 → ¬f 128 → False):= fun n63 n95 n111 n123 n125 n127 n128 => sideFive 62 30 46 58 60 63 54 (by decide +kernel) n127 n63 n95 n111 n123 n125 n128
  have p7004 : (¬f 63 → ¬f 95 → ¬f 119 → ¬f 123 → ¬f 125 → f 127 → ¬f 128 → False):= fun n63 n95 n119 n123 n125 n127 n128 => sideFive 62 30 54 58 60 63 46 (by decide +kernel) n127 n63 n95 n119 n123 n125 n128
  have p7010 : (f 96 → f 126 → f 127 → f 128 → False):= fun t96 t126 t127 t128 => upper 128 96 126 127 (by decide) t128 t96 t126 t127
  have p7017 : (f 96 → f 120 → f 127 → f 128 → False):= fun t96 t120 t127 t128 => upper 128 96 120 127 (by decide) t128 t96 t120 t127
  have p7629 : (f 10 → f 32 → f 60 → f 74 → f 96 → f 124 → False):= triple 9 31 59 (by decide +kernel)
  have p7695 : (f 10 → f 36 → f 60 → f 74 → f 100 → f 124 → False):= triple 9 35 59 (by decide +kernel)
  have p8044 : (f 11 → f 20 → f 56 → f 75 → f 84 → f 120 → False):= triple 10 19 55 (by decide +kernel)
  have p8693 : (f 12 → f 20 → f 32 → f 76 → f 84 → f 96 → False):= triple 11 19 31 (by decide +kernel)
  have p8710 : (f 12 → f 20 → f 56 → f 76 → f 84 → f 120 → False):= triple 11 19 55 (by decide +kernel)
  have p8713 : (f 12 → f 20 → f 60 → f 76 → f 84 → f 124 → False):= triple 11 19 59 (by decide +kernel)
  have p8819 : (f 12 → f 25 → f 32 → f 76 → f 89 → f 96 → False):= triple 11 24 31 (by decide +kernel)
  have p8848 : (f 12 → f 26 → f 32 → f 76 → f 90 → f 96 → False):= triple 11 25 31 (by decide +kernel)
  have p8876 : (f 12 → f 27 → f 32 → f 76 → f 91 → f 96 → False):= triple 11 26 31 (by decide +kernel)
  have p8946 : (f 12 → f 30 → f 56 → f 76 → f 94 → f 120 → False):= triple 11 29 55 (by decide +kernel)
  have p8981 : (f 12 → f 32 → f 36 → f 76 → f 96 → f 100 → False):= triple 11 31 35 (by decide +kernel)
  have p8986 : (f 12 → f 32 → f 42 → f 76 → f 96 → f 106 → False):= triple 11 31 41 (by decide +kernel)
  have p8995 : (f 12 → f 32 → f 56 → f 76 → f 96 → f 120 → False):= triple 11 31 55 (by decide +kernel)
  have p8998 : (f 12 → f 32 → f 60 → f 76 → f 96 → f 124 → False):= triple 11 31 59 (by decide +kernel)
  have p9000 : (f 12 → f 32 → f 62 → f 76 → f 96 → f 126 → False):= triple 11 31 61 (by decide +kernel)
  have p9021 : (f 12 → f 34 → f 60 → f 76 → f 98 → f 124 → False):= triple 11 33 59 (by decide +kernel)
  have p9061 : (f 12 → f 36 → f 56 → f 76 → f 100 → f 120 → False):= triple 11 35 55 (by decide +kernel)
  have p9064 : (f 12 → f 36 → f 60 → f 76 → f 100 → f 124 → False):= triple 11 35 59 (by decide +kernel)
  have p9253 : (f 12 → f 56 → f 60 → f 76 → f 120 → f 124 → False):= triple 11 55 59 (by decide +kernel)
  have p9255 : (f 12 → f 56 → f 62 → f 76 → f 120 → f 126 → False):= triple 11 55 61 (by decide +kernel)
  have p9625 : (f 18 → f 32 → f 56 → f 82 → f 96 → f 120 → False):= triple 17 31 55 (by decide +kernel)
  have p9694 : (f 18 → f 36 → f 60 → f 82 → f 100 → f 124 → False):= triple 17 35 59 (by decide +kernel)
  have p10289 : (f 19 → f 36 → f 60 → f 83 → f 100 → f 124 → False):= triple 18 35 59 (by decide +kernel)
  have p10544 : (f 20 → f 22 → f 32 → f 84 → f 86 → f 96 → False):= triple 19 21 31 (by decide +kernel)
  have p10605 : (f 20 → f 25 → f 32 → f 84 → f 89 → f 96 → False):= triple 19 24 31 (by decide +kernel)
  have p10634 : (f 20 → f 26 → f 32 → f 84 → f 90 → f 96 → False):= triple 19 25 31 (by decide +kernel)
  have p10679 : (f 20 → f 27 → f 56 → f 84 → f 91 → f 120 → False):= triple 19 26 55 (by decide +kernel)
  have p10720 : (f 20 → f 30 → f 38 → f 84 → f 94 → f 102 → False):= triple 19 29 37 (by decide +kernel)
  have p10732 : (f 20 → f 30 → f 56 → f 84 → f 94 → f 120 → False):= triple 19 29 55 (by decide +kernel)
  have p10767 : (f 20 → f 32 → f 36 → f 84 → f 96 → f 100 → False):= triple 19 31 35 (by decide +kernel)
  have p10781 : (f 20 → f 32 → f 56 → f 84 → f 96 → f 120 → False):= triple 19 31 55 (by decide +kernel)
  have p10784 : (f 20 → f 32 → f 60 → f 84 → f 96 → f 124 → False):= triple 19 31 59 (by decide +kernel)
  have p10786 : (f 20 → f 32 → f 62 → f 84 → f 96 → f 126 → False):= triple 19 31 61 (by decide +kernel)
  have p10847 : (f 20 → f 36 → f 56 → f 84 → f 100 → f 120 → False):= triple 19 35 55 (by decide +kernel)
  have p10850 : (f 20 → f 36 → f 60 → f 84 → f 100 → f 124 → False):= triple 19 35 59 (by decide +kernel)
  have p11874 : (f 22 → f 36 → f 60 → f 86 → f 100 → f 124 → False):= triple 21 35 59 (by decide +kernel)
  have p12270 : (f 23 → f 32 → f 56 → f 87 → f 96 → f 120 → False):= triple 22 31 55 (by decide +kernel)
  have p12705 : (f 25 → f 32 → f 56 → f 89 → f 96 → f 120 → False):= triple 24 31 55 (by decide +kernel)
  have p12774 : (f 25 → f 36 → f 60 → f 89 → f 100 → f 124 → False):= triple 24 35 59 (by decide +kernel)
  have p13111 : (f 26 → f 32 → f 56 → f 90 → f 96 → f 120 → False):= triple 25 31 55 (by decide +kernel)
  have p13489 : (f 27 → f 32 → f 56 → f 91 → f 96 → f 120 → False):= triple 26 31 55 (by decide +kernel)
  have p14807 : (f 32 → f 36 → f 56 → f 96 → f 100 → f 120 → False):= triple 31 35 55 (by decide +kernel)
  have p14846 : (f 32 → f 38 → f 56 → f 96 → f 102 → f 120 → False):= triple 31 37 55 (by decide +kernel)
  have p14939 : (f 32 → f 46 → f 56 → f 96 → f 110 → f 120 → False):= triple 31 45 55 (by decide +kernel)
  have p14998 : (f 32 → f 56 → f 59 → f 96 → f 120 → f 123 → False):= triple 31 55 58 (by decide +kernel)
  have p14999 : (f 32 → f 56 → f 60 → f 96 → f 120 → f 124 → False):= triple 31 55 59 (by decide +kernel)
  have p15001 : (f 32 → f 56 → f 62 → f 96 → f 120 → f 126 → False):= triple 31 55 61 (by decide +kernel)
  have p15693 : (f 36 → f 56 → f 60 → f 100 → f 120 → f 124 → False):= triple 35 55 59 (by decide +kernel)
  have p17051 : (f 5 → f 9 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    change ∃ j, (z j).2.val=8 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice8 4 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17055 : (f 5 → ¬f 12 → ¬f 76 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 4 11 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 11 (by decide) lo hi)
  have p17057 : (f 5 → f 17 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    change ∃ j, (z j).2.val=16 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice16 4 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17063 : (f 5 → ¬f 22 → ¬f 86 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 4 21 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 21 (by decide) lo hi)
  have p17065 : (f 5 → ¬f 23 → ¬f 87 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 4 22 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 22 (by decide) lo hi)
  have p17067 : (f 5 → ¬f 26 → ¬f 90 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 4 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have p17069 : (f 5 → ¬f 27 → ¬f 91 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 4 26 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 26 (by decide) lo hi)
  have p17077 : (f 5 → ¬f 36 → ¬f 100 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 4 35 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 35 (by decide) lo hi)
  have p17078 : (¬f 36 → f 69 → ¬f 100 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 4 35 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 35 (by decide) lo hi)
  have p17079 : (f 5 → ¬f 38 → ¬f 102 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 4 37 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 37 (by decide) lo hi)
  have p17083 : (f 5 → ¬f 42 → ¬f 106 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 4 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have p17085 : (f 5 → ¬f 43 → ¬f 107 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 4 42 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 42 (by decide) lo hi)
  have p17091 : (f 5 → ¬f 60 → ¬f 124 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 4 59 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 59 (by decide) lo hi)
  have p17093 : (f 5 → ¬f 62 → ¬f 126 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 4 61 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 61 (by decide) lo hi)
  have p17120 : (f 9 → ¬f 12 → ¬f 76 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 8 11 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 11 (by decide) lo hi)
  have p17122 : (f 9 → f 17 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    change ∃ j, (z j).2.val=16 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice16 8 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17128 : (f 9 → ¬f 22 → ¬f 86 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 8 21 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 21 (by decide) lo hi)
  have p17130 : (f 9 → ¬f 23 → ¬f 87 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 8 22 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 22 (by decide) lo hi)
  have p17132 : (f 9 → ¬f 26 → ¬f 90 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 8 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have p17134 : (f 9 → ¬f 27 → ¬f 91 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 8 26 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 26 (by decide) lo hi)
  have p17142 : (f 9 → ¬f 36 → ¬f 100 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 8 35 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 35 (by decide) lo hi)
  have p17143 : (¬f 36 → f 73 → ¬f 100 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 8 35 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 35 (by decide) lo hi)
  have p17144 : (f 9 → ¬f 38 → ¬f 102 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 8 37 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 37 (by decide) lo hi)
  have p17148 : (f 9 → ¬f 42 → ¬f 106 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 8 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have p17150 : (f 9 → ¬f 43 → ¬f 107 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 8 42 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 42 (by decide) lo hi)
  have p17156 : (f 9 → ¬f 60 → ¬f 124 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 8 59 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 59 (by decide) lo hi)
  have p17158 : (f 9 → ¬f 62 → ¬f 126 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 8 61 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 61 (by decide) lo hi)
  have p17162 : (¬f 12 → f 17 → ¬f 76 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 16 11 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 11 (by decide) lo hi)
  have p17165 : (¬f 12 → ¬f 22 → ¬f 76 → ¬f 86 → False):= pair 11 21 (by decide +kernel)
  have p17166 : (¬f 12 → ¬f 23 → ¬f 76 → ¬f 87 → False):= pair 11 22 (by decide +kernel)
  have p17167 : (¬f 12 → ¬f 26 → ¬f 76 → ¬f 90 → False):= pair 11 25 (by decide +kernel)
  have p17168 : (¬f 12 → ¬f 27 → ¬f 76 → ¬f 91 → False):= pair 11 26 (by decide +kernel)
  have p17170 : (¬f 12 → f 33 → ¬f 76 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 11 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 11 (by decide) lo hi)
  have p17172 : (¬f 12 → ¬f 36 → ¬f 76 → ¬f 100 → False):= pair 11 35 (by decide +kernel)
  have p17173 : (¬f 12 → ¬f 38 → ¬f 76 → ¬f 102 → False):= pair 11 37 (by decide +kernel)
  have p17175 : (¬f 12 → ¬f 42 → ¬f 76 → ¬f 106 → False):= pair 11 41 (by decide +kernel)
  have p17176 : (¬f 12 → ¬f 43 → ¬f 76 → ¬f 107 → False):= pair 11 42 (by decide +kernel)
  have p17179 : (¬f 12 → ¬f 60 → ¬f 76 → ¬f 124 → False):= pair 11 59 (by decide +kernel)
  have p17180 : (¬f 12 → ¬f 62 → ¬f 76 → ¬f 126 → False):= pair 11 61 (by decide +kernel)
  have p17184 : (f 17 → ¬f 22 → ¬f 86 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 16 21 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 21 (by decide) lo hi)
  have p17186 : (f 17 → ¬f 23 → ¬f 87 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 16 22 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 22 (by decide) lo hi)
  have p17188 : (f 17 → ¬f 26 → ¬f 90 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 16 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have p17189 : (¬f 26 → f 81 → ¬f 90 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 16 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have p17190 : (f 17 → ¬f 27 → ¬f 91 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 16 26 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 26 (by decide) lo hi)
  have p17198 : (f 17 → ¬f 36 → ¬f 100 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 16 35 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 35 (by decide) lo hi)
  have p17199 : (¬f 36 → f 81 → ¬f 100 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 16 35 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 35 (by decide) lo hi)
  have p17200 : (f 17 → ¬f 38 → ¬f 102 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 16 37 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 37 (by decide) lo hi)
  have p17204 : (f 17 → ¬f 42 → ¬f 106 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 16 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have p17205 : (¬f 42 → f 81 → ¬f 106 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 16 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have p17206 : (f 17 → ¬f 43 → ¬f 107 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 16 42 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 42 (by decide) lo hi)
  have p17212 : (f 17 → ¬f 60 → ¬f 124 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 16 59 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 59 (by decide) lo hi)
  have p17214 : (f 17 → ¬f 62 → ¬f 126 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 16 61 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 61 (by decide) lo hi)
  have p17225 : (¬f 20 → ¬f 36 → ¬f 84 → ¬f 100 → False):= pair 19 35 (by decide +kernel)
  have p17235 : (¬f 22 → ¬f 23 → ¬f 86 → ¬f 87 → False):= pair 21 22 (by decide +kernel)
  have p17236 : (¬f 22 → ¬f 26 → ¬f 86 → ¬f 90 → False):= pair 21 25 (by decide +kernel)
  have p17237 : (¬f 22 → ¬f 27 → ¬f 86 → ¬f 91 → False):= pair 21 26 (by decide +kernel)
  have p17239 : (¬f 22 → f 33 → ¬f 86 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 21 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 21 (by decide) lo hi)
  have p17241 : (¬f 22 → ¬f 36 → ¬f 86 → ¬f 100 → False):= pair 21 35 (by decide +kernel)
  have p17242 : (¬f 22 → ¬f 38 → ¬f 86 → ¬f 102 → False):= pair 21 37 (by decide +kernel)
  have p17244 : (¬f 22 → ¬f 42 → ¬f 86 → ¬f 106 → False):= pair 21 41 (by decide +kernel)
  have p17245 : (¬f 22 → ¬f 43 → ¬f 86 → ¬f 107 → False):= pair 21 42 (by decide +kernel)
  have p17248 : (¬f 22 → ¬f 60 → ¬f 86 → ¬f 124 → False):= pair 21 59 (by decide +kernel)
  have p17249 : (¬f 22 → ¬f 62 → ¬f 86 → ¬f 126 → False):= pair 21 61 (by decide +kernel)
  have p17251 : (¬f 23 → ¬f 26 → ¬f 87 → ¬f 90 → False):= pair 22 25 (by decide +kernel)
  have p17252 : (¬f 23 → ¬f 27 → ¬f 87 → ¬f 91 → False):= pair 22 26 (by decide +kernel)
  have p17254 : (¬f 23 → f 33 → ¬f 87 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 22 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 22 (by decide) lo hi)
  have p17256 : (¬f 23 → ¬f 36 → ¬f 87 → ¬f 100 → False):= pair 22 35 (by decide +kernel)
  have p17257 : (¬f 23 → ¬f 38 → ¬f 87 → ¬f 102 → False):= pair 22 37 (by decide +kernel)
  have p17259 : (¬f 23 → ¬f 42 → ¬f 87 → ¬f 106 → False):= pair 22 41 (by decide +kernel)
  have p17260 : (¬f 23 → ¬f 43 → ¬f 87 → ¬f 107 → False):= pair 22 42 (by decide +kernel)
  have p17263 : (¬f 23 → ¬f 60 → ¬f 87 → ¬f 124 → False):= pair 22 59 (by decide +kernel)
  have p17264 : (¬f 23 → ¬f 62 → ¬f 87 → ¬f 126 → False):= pair 22 61 (by decide +kernel)
  have p17266 : (¬f 26 → ¬f 27 → ¬f 90 → ¬f 91 → False):= pair 25 26 (by decide +kernel)
  have p17268 : (¬f 26 → f 33 → ¬f 90 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have p17269 : (¬f 26 → ¬f 90 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have p17270 : (¬f 26 → ¬f 36 → ¬f 90 → ¬f 100 → False):= pair 25 35 (by decide +kernel)
  have p17271 : (¬f 26 → ¬f 38 → ¬f 90 → ¬f 102 → False):= pair 25 37 (by decide +kernel)
  have p17273 : (¬f 26 → ¬f 42 → ¬f 90 → ¬f 106 → False):= pair 25 41 (by decide +kernel)
  have p17274 : (¬f 26 → ¬f 43 → ¬f 90 → ¬f 107 → False):= pair 25 42 (by decide +kernel)
  have p17277 : (¬f 26 → ¬f 60 → ¬f 90 → ¬f 124 → False):= pair 25 59 (by decide +kernel)
  have p17278 : (¬f 26 → ¬f 62 → ¬f 90 → ¬f 126 → False):= pair 25 61 (by decide +kernel)
  have p17281 : (¬f 27 → f 33 → ¬f 91 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 26 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 26 (by decide) lo hi)
  have p17283 : (¬f 27 → ¬f 36 → ¬f 91 → ¬f 100 → False):= pair 26 35 (by decide +kernel)
  have p17284 : (¬f 27 → ¬f 38 → ¬f 91 → ¬f 102 → False):= pair 26 37 (by decide +kernel)
  have p17286 : (¬f 27 → ¬f 42 → ¬f 91 → ¬f 106 → False):= pair 26 41 (by decide +kernel)
  have p17287 : (¬f 27 → ¬f 43 → ¬f 91 → ¬f 107 → False):= pair 26 42 (by decide +kernel)
  have p17290 : (¬f 27 → ¬f 60 → ¬f 91 → ¬f 124 → False):= pair 26 59 (by decide +kernel)
  have p17291 : (¬f 27 → ¬f 62 → ¬f 91 → ¬f 126 → False):= pair 26 61 (by decide +kernel)
  have p17295 : (¬f 32 → ¬f 36 → ¬f 96 → ¬f 100 → False):= pair 31 35 (by decide +kernel)
  have p17305 : (f 33 → ¬f 36 → ¬f 100 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 35 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 35 (by decide) lo hi)
  have p17306 : (¬f 36 → f 97 → ¬f 100 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 35 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 35 (by decide) lo hi)
  have p17307 : (f 33 → ¬f 38 → ¬f 102 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 37 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 37 (by decide) lo hi)
  have p17311 : (f 33 → ¬f 42 → ¬f 106 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have p17312 : (¬f 42 → f 97 → ¬f 106 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have p17313 : (f 33 → ¬f 43 → ¬f 107 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 42 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 42 (by decide) lo hi)
  have p17319 : (f 33 → ¬f 60 → ¬f 124 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 59 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 59 (by decide) lo hi)
  have p17321 : (f 33 → ¬f 62 → ¬f 126 → False):= by
    intro hit lo hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 61 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 61 (by decide) lo hi)
  have p17325 : (¬f 36 → ¬f 38 → ¬f 100 → ¬f 102 → False):= pair 35 37 (by decide +kernel)
  have p17326 : (¬f 36 → ¬f 39 → ¬f 100 → ¬f 103 → False):= pair 35 38 (by decide +kernel)
  have p17327 : (¬f 36 → ¬f 42 → ¬f 100 → ¬f 106 → False):= pair 35 41 (by decide +kernel)
  have p17328 : (¬f 36 → ¬f 43 → ¬f 100 → ¬f 107 → False):= pair 35 42 (by decide +kernel)
  have p17329 : (¬f 36 → ¬f 48 → ¬f 100 → ¬f 112 → False):= pair 35 47 (by decide +kernel)
  have p17331 : (¬f 36 → ¬f 60 → ¬f 100 → ¬f 124 → False):= pair 35 59 (by decide +kernel)
  have p17332 : (¬f 36 → ¬f 62 → ¬f 100 → ¬f 126 → False):= pair 35 61 (by decide +kernel)
  have p17335 : (¬f 38 → ¬f 42 → ¬f 102 → ¬f 106 → False):= pair 37 41 (by decide +kernel)
  have p17336 : (¬f 38 → ¬f 43 → ¬f 102 → ¬f 107 → False):= pair 37 42 (by decide +kernel)
  have p17339 : (¬f 38 → ¬f 60 → ¬f 102 → ¬f 124 → False):= pair 37 59 (by decide +kernel)
  have p17340 : (¬f 38 → ¬f 62 → ¬f 102 → ¬f 126 → False):= pair 37 61 (by decide +kernel)
  have p17349 : (¬f 42 → ¬f 43 → ¬f 106 → ¬f 107 → False):= pair 41 42 (by decide +kernel)
  have p17352 : (¬f 42 → ¬f 60 → ¬f 106 → ¬f 124 → False):= pair 41 59 (by decide +kernel)
  have p17353 : (¬f 42 → ¬f 62 → ¬f 106 → ¬f 126 → False):= pair 41 61 (by decide +kernel)
  have p17357 : (¬f 43 → ¬f 60 → ¬f 107 → ¬f 124 → False):= pair 42 59 (by decide +kernel)
  have p17358 : (¬f 43 → ¬f 62 → ¬f 107 → ¬f 126 → False):= pair 42 61 (by decide +kernel)
  have p17367 : (¬f 60 → ¬f 62 → ¬f 124 → ¬f 126 → False):= pair 59 61 (by decide +kernel)
  have p18043 : (¬f 2 → ¬f 66 → ¬(1 ∉ w) → False):= fun a b n => n (absent 1 (by decide) a b)
  have p18045 : (1 ∉ w) → ¬c 1 1 → False:= fun u h => h (advance 0 0 (by decide) u (Nat.zero_le _))
  have p18064 : (¬f 3 → ¬f 67 → ¬(2 ∉ w) → False):= fun a b n => n (absent 2 (by decide) a b)
  have p18065 : (c 1 1 → ¬c 2 1 → False):= fun u h => h (stay 1 1 (by decide) u)
  have p18066 : (2 ∉ w) → ¬c 2 1 → False:= fun u h => h (advance 1 0 (by decide) u (Nat.zero_le _))
  have p18085 : (¬f 5 → ¬f 69 → ¬(4 ∉ w) → False):= fun a b n => n (absent 4 (by decide) a b)
  have p18086 : (c 2 1 → ¬c 3 1 → False):= fun u h => h (stay 2 1 (by decide) u)
  have p18087 : ((4 ∉ w) → ¬c 3 1 → False):= fun u h => h (advance 2 0 (by decide) u (Nat.zero_le _))
  have p18089 : ((4 ∉ w) → c 2 1 → ¬c 3 2 → False):= fun m u h => h (advance 2 1 (by decide) m u)
  have p18107 : (c 3 1 → ¬c 4 1 → False):= fun u h => h (stay 3 1 (by decide) u)
  have p18109 : (c 3 2 → ¬c 4 2 → False):= fun u h => h (stay 3 2 (by decide) u)
  have p18127 : (¬f 9 → ¬f 73 → ¬(8 ∉ w) → False):= fun a b n => n (absent 8 (by decide) a b)
  have p18130 : (c 4 2 → ¬c 5 2 → False):= fun u h => h (stay 4 2 (by decide) u)
  have p18131 : ((8 ∉ w) → c 4 1 → ¬c 5 2 → False):= fun m u h => h (advance 4 1 (by decide) m u)
  have p18133 : ((8 ∉ w) → c 4 2 → ¬c 5 3 → False):= fun m u h => h (advance 4 2 (by decide) m u)
  have p18148 : (¬f 12 → ¬f 76 → ¬(11 ∉ w) → False):= fun a b n => n (absent 11 (by decide) a b)
  have p18151 : (c 5 2 → ¬c 6 2 → False):= fun u h => h (stay 5 2 (by decide) u)
  have p18153 : (c 5 3 → ¬c 6 3 → False):= fun u h => h (stay 5 3 (by decide) u)
  have p18154 : ((11 ∉ w) → c 5 2 → ¬c 6 3 → False):= fun m u h => h (advance 5 2 (by decide) m u)
  have p18156 : ((11 ∉ w) → c 5 3 → ¬c 6 4 → False):= fun m u h => h (advance 5 3 (by decide) m u)
  have p18169 : (¬f 14 → ¬f 78 → ¬(13 ∉ w) → False):= fun a b n => n (absent 13 (by decide) a b)
  have p18172 : (c 6 2 → ¬c 7 2 → False):= fun u h => h (stay 6 2 (by decide) u)
  have p18174 : (c 6 3 → ¬c 7 3 → False):= fun u h => h (stay 6 3 (by decide) u)
  have p18175 : ((13 ∉ w) → c 6 2 → ¬c 7 3 → False):= fun m u h => h (advance 6 2 (by decide) m u)
  have p18176 : (c 6 4 → ¬c 7 4 → False):= fun u h => h (stay 6 4 (by decide) u)
  have p18177 : ((13 ∉ w) → c 6 3 → ¬c 7 4 → False):= fun m u h => h (advance 6 3 (by decide) m u)
  have p18179 : ((13 ∉ w) → c 6 4 → ¬c 7 5 → False):= fun m u h => h (advance 6 4 (by decide) m u)
  have p18190 : (¬f 15 → ¬f 79 → ¬(14 ∉ w) → False):= fun a b n => n (absent 14 (by decide) a b)
  have p18193 : (c 7 2 → ¬c 8 2 → False):= fun u h => h (stay 7 2 (by decide) u)
  have p18195 : (c 7 3 → ¬c 8 3 → False):= fun u h => h (stay 7 3 (by decide) u)
  have p18196 : ((14 ∉ w) → c 7 2 → ¬c 8 3 → False):= fun m u h => h (advance 7 2 (by decide) m u)
  have p18197 : (c 7 4 → ¬c 8 4 → False):= fun u h => h (stay 7 4 (by decide) u)
  have p18198 : ((14 ∉ w) → c 7 3 → ¬c 8 4 → False):= fun m u h => h (advance 7 3 (by decide) m u)
  have p18199 : (c 7 5 → ¬c 8 5 → False):= fun u h => h (stay 7 5 (by decide) u)
  have p18200 : ((14 ∉ w) → c 7 4 → ¬c 8 5 → False):= fun m u h => h (advance 7 4 (by decide) m u)
  have p18202 : ((14 ∉ w) → c 7 5 → ¬c 8 6 → False):= fun m u h => h (advance 7 5 (by decide) m u)
  have p18211 : (¬f 17 → ¬f 81 → ¬(16 ∉ w) → False):= fun a b n => n (absent 16 (by decide) a b)
  have p18216 : (c 8 3 → ¬c 9 3 → False):= fun u h => h (stay 8 3 (by decide) u)
  have p18217 : ((16 ∉ w) → c 8 2 → ¬c 9 3 → False):= fun m u h => h (advance 8 2 (by decide) m u)
  have p18219 : ((16 ∉ w) → c 8 3 → ¬c 9 4 → False):= fun m u h => h (advance 8 3 (by decide) m u)
  have p18221 : ((16 ∉ w) → c 8 4 → ¬c 9 5 → False):= fun m u h => h (advance 8 4 (by decide) m u)
  have p18223 : ((16 ∉ w) → c 8 5 → ¬c 9 6 → False):= fun m u h => h (advance 8 5 (by decide) m u)
  have p18225 : ((16 ∉ w) → c 8 6 → ¬c 9 7 → False):= fun m u h => h (advance 8 6 (by decide) m u)
  have p18237 : (c 9 3 → ¬c 10 3 → False):= fun u h => h (stay 9 3 (by decide) u)
  have p18239 : (c 9 4 → ¬c 10 4 → False):= fun u h => h (stay 9 4 (by decide) u)
  have p18241 : (c 9 5 → ¬c 10 5 → False):= fun u h => h (stay 9 5 (by decide) u)
  have p18243 : (c 9 6 → ¬c 10 6 → False):= fun u h => h (stay 9 6 (by decide) u)
  have p18245 : (c 9 7 → ¬c 10 7 → False):= fun u h => h (stay 9 7 (by decide) u)
  have p18253 : (¬f 22 → ¬f 86 → ¬(21 ∉ w) → False):= fun a b n => n (absent 21 (by decide) a b)
  have p18258 : (c 10 3 → ¬c 11 3 → False):= fun u h => h (stay 10 3 (by decide) u)
  have p18260 : (c 10 4 → ¬c 11 4 → False):= fun u h => h (stay 10 4 (by decide) u)
  have p18261 : ((21 ∉ w) → c 10 3 → ¬c 11 4 → False):= fun m u h => h (advance 10 3 (by decide) m u)
  have p18262 : (c 10 5 → ¬c 11 5 → False):= fun u h => h (stay 10 5 (by decide) u)
  have p18263 : ((21 ∉ w) → c 10 4 → ¬c 11 5 → False):= fun m u h => h (advance 10 4 (by decide) m u)
  have p18264 : (c 10 6 → ¬c 11 6 → False):= fun u h => h (stay 10 6 (by decide) u)
  have p18265 : ((21 ∉ w) → c 10 5 → ¬c 11 6 → False):= fun m u h => h (advance 10 5 (by decide) m u)
  have p18266 : (c 10 7 → ¬c 11 7 → False):= fun u h => h (stay 10 7 (by decide) u)
  have p18267 : ((21 ∉ w) → c 10 6 → ¬c 11 7 → False):= fun m u h => h (advance 10 6 (by decide) m u)
  have p18274 : (¬f 23 → ¬f 87 → ¬(22 ∉ w) → False):= fun a b n => n (absent 22 (by decide) a b)
  have p18279 : (c 11 3 → ¬c 12 3 → False):= fun u h => h (stay 11 3 (by decide) u)
  have p18281 : (c 11 4 → ¬c 12 4 → False):= fun u h => h (stay 11 4 (by decide) u)
  have p18283 : (c 11 5 → ¬c 12 5 → False):= fun u h => h (stay 11 5 (by decide) u)
  have p18284 : ((22 ∉ w) → c 11 4 → ¬c 12 5 → False):= fun m u h => h (advance 11 4 (by decide) m u)
  have p18285 : (c 11 6 → ¬c 12 6 → False):= fun u h => h (stay 11 6 (by decide) u)
  have p18286 : ((22 ∉ w) → c 11 5 → ¬c 12 6 → False):= fun m u h => h (advance 11 5 (by decide) m u)
  have p18287 : (c 11 7 → ¬c 12 7 → False):= fun u h => h (stay 11 7 (by decide) u)
  have p18288 : ((22 ∉ w) → c 11 6 → ¬c 12 7 → False):= fun m u h => h (advance 11 6 (by decide) m u)
  have p18295 : (¬f 26 → ¬f 90 → ¬(25 ∉ w) → False):= fun a b n => n (absent 25 (by decide) a b)
  have p18300 : (c 12 3 → ¬c 13 3 → False):= fun u h => h (stay 12 3 (by decide) u)
  have p18302 : (c 12 4 → ¬c 13 4 → False):= fun u h => h (stay 12 4 (by decide) u)
  have p18304 : (c 12 5 → ¬c 13 5 → False):= fun u h => h (stay 12 5 (by decide) u)
  have p18305 : ((25 ∉ w) → c 12 4 → ¬c 13 5 → False):= fun m u h => h (advance 12 4 (by decide) m u)
  have p18306 : (c 12 6 → ¬c 13 6 → False):= fun u h => h (stay 12 6 (by decide) u)
  have p18307 : ((25 ∉ w) → c 12 5 → ¬c 13 6 → False):= fun m u h => h (advance 12 5 (by decide) m u)
  have p18308 : (c 12 7 → ¬c 13 7 → False):= fun u h => h (stay 12 7 (by decide) u)
  have p18309 : ((25 ∉ w) → c 12 6 → ¬c 13 7 → False):= fun m u h => h (advance 12 6 (by decide) m u)
  have p18316 : (¬f 27 → ¬f 91 → ¬(26 ∉ w) → False):= fun a b n => n (absent 26 (by decide) a b)
  have p18321 : (c 13 3 → ¬c 14 3 → False):= fun u h => h (stay 13 3 (by decide) u)
  have p18323 : (c 13 4 → ¬c 14 4 → False):= fun u h => h (stay 13 4 (by decide) u)
  have p18325 : (c 13 5 → ¬c 14 5 → False):= fun u h => h (stay 13 5 (by decide) u)
  have p18326 : ((26 ∉ w) → c 13 4 → ¬c 14 5 → False):= fun m u h => h (advance 13 4 (by decide) m u)
  have p18327 : (c 13 6 → ¬c 14 6 → False):= fun u h => h (stay 13 6 (by decide) u)
  have p18328 : ((26 ∉ w) → c 13 5 → ¬c 14 6 → False):= fun m u h => h (advance 13 5 (by decide) m u)
  have p18329 : (c 13 7 → ¬c 14 7 → False):= fun u h => h (stay 13 7 (by decide) u)
  have p18330 : ((26 ∉ w) → c 13 6 → ¬c 14 7 → False):= fun m u h => h (advance 13 6 (by decide) m u)
  have p18337 : (¬f 29 → ¬f 93 → ¬(28 ∉ w) → False):= fun a b n => n (absent 28 (by decide) a b)
  have p18344 : (c 14 4 → ¬c 15 4 → False):= fun u h => h (stay 14 4 (by decide) u)
  have p18345 : ((28 ∉ w) → c 14 3 → ¬c 15 4 → False):= fun m u h => h (advance 14 3 (by decide) m u)
  have p18346 : (c 14 5 → ¬c 15 5 → False):= fun u h => h (stay 14 5 (by decide) u)
  have p18347 : ((28 ∉ w) → c 14 4 → ¬c 15 5 → False):= fun m u h => h (advance 14 4 (by decide) m u)
  have p18348 : (c 14 6 → ¬c 15 6 → False):= fun u h => h (stay 14 6 (by decide) u)
  have p18349 : ((28 ∉ w) → c 14 5 → ¬c 15 6 → False):= fun m u h => h (advance 14 5 (by decide) m u)
  have p18350 : (c 14 7 → ¬c 15 7 → False):= fun u h => h (stay 14 7 (by decide) u)
  have p18351 : ((28 ∉ w) → c 14 6 → ¬c 15 7 → False):= fun m u h => h (advance 14 6 (by decide) m u)
  have p18365 : (c 15 4 → ¬c 16 4 → False):= fun u h => h (stay 15 4 (by decide) u)
  have p18367 : (c 15 5 → ¬c 16 5 → False):= fun u h => h (stay 15 5 (by decide) u)
  have p18369 : (c 15 6 → ¬c 16 6 → False):= fun u h => h (stay 15 6 (by decide) u)
  have p18371 : (c 15 7 → ¬c 16 7 → False):= fun u h => h (stay 15 7 (by decide) u)
  have p18379 : (¬f 33 → ¬f 97 → ¬(32 ∉ w) → False):= fun a b n => n (absent 32 (by decide) a b)
  have p18389 : ((32 ∉ w) → c 16 4 → ¬c 17 5 → False):= fun m u h => h (advance 16 4 (by decide) m u)
  have p18391 : ((32 ∉ w) → c 16 5 → ¬c 17 6 → False):= fun m u h => h (advance 16 5 (by decide) m u)
  have p18392 : (c 16 7 → ¬c 17 7 → False):= fun u h => h (stay 16 7 (by decide) u)
  have p18393 : ((32 ∉ w) → c 16 6 → ¬c 17 7 → False):= fun m u h => h (advance 16 6 (by decide) m u)
  have p18395 : ((32 ∉ w) → c 16 7 → ¬c 17 8 → False):= fun m u h => h (advance 16 7 (by decide) m u)
  have p18400 : (¬f 36 → ¬f 100 → ¬(35 ∉ w) → False):= fun a b n => n (absent 35 (by decide) a b)
  have p18409 : (c 17 5 → ¬c 18 5 → False):= fun u h => h (stay 17 5 (by decide) u)
  have p18411 : (c 17 6 → ¬c 18 6 → False):= fun u h => h (stay 17 6 (by decide) u)
  have p18413 : (c 17 7 → ¬c 18 7 → False):= fun u h => h (stay 17 7 (by decide) u)
  have p18414 : ((35 ∉ w) → c 17 6 → ¬c 18 7 → False):= fun m u h => h (advance 17 6 (by decide) m u)
  have p18415 : (c 17 8 → ¬c 18 8 → False):= fun u h => h (stay 17 8 (by decide) u)
  have p18416 : ((35 ∉ w) → c 17 7 → ¬c 18 8 → False):= fun m u h => h (advance 17 7 (by decide) m u)
  have p18421 : (¬f 38 → ¬f 102 → ¬(37 ∉ w) → False):= fun a b n => n (absent 37 (by decide) a b)
  have p18430 : (c 18 5 → ¬c 19 5 → False):= fun u h => h (stay 18 5 (by decide) u)
  have p18432 : (c 18 6 → ¬c 19 6 → False):= fun u h => h (stay 18 6 (by decide) u)
  have p18434 : (c 18 7 → ¬c 19 7 → False):= fun u h => h (stay 18 7 (by decide) u)
  have p18435 : ((37 ∉ w) → c 18 6 → ¬c 19 7 → False):= fun m u h => h (advance 18 6 (by decide) m u)
  have p18436 : (c 18 8 → ¬c 19 8 → False):= fun u h => h (stay 18 8 (by decide) u)
  have p18437 : ((37 ∉ w) → c 18 7 → ¬c 19 8 → False):= fun m u h => h (advance 18 7 (by decide) m u)
  have p18451 : (c 19 5 → ¬c 20 5 → False):= fun u h => h (stay 19 5 (by decide) u)
  have p18453 : (c 19 6 → ¬c 20 6 → False):= fun u h => h (stay 19 6 (by decide) u)
  have p18455 : (c 19 7 → ¬c 20 7 → False):= fun u h => h (stay 19 7 (by decide) u)
  have p18457 : (c 19 8 → ¬c 20 8 → False):= fun u h => h (stay 19 8 (by decide) u)
  have p18463 : (¬f 42 → ¬f 106 → ¬(41 ∉ w) → False):= fun a b n => n (absent 41 (by decide) a b)
  have p18472 : (c 20 5 → ¬c 21 5 → False):= fun u h => h (stay 20 5 (by decide) u)
  have p18474 : (c 20 6 → ¬c 21 6 → False):= fun u h => h (stay 20 6 (by decide) u)
  have p18476 : (c 20 7 → ¬c 21 7 → False):= fun u h => h (stay 20 7 (by decide) u)
  have p18477 : ((41 ∉ w) → c 20 6 → ¬c 21 7 → False):= fun m u h => h (advance 20 6 (by decide) m u)
  have p18478 : (c 20 8 → ¬c 21 8 → False):= fun u h => h (stay 20 8 (by decide) u)
  have p18479 : ((41 ∉ w) → c 20 7 → ¬c 21 8 → False):= fun m u h => h (advance 20 7 (by decide) m u)
  have p18484 : (¬f 43 → ¬f 107 → ¬(42 ∉ w) → False):= fun a b n => n (absent 42 (by decide) a b)
  have p18493 : (c 21 5 → ¬c 22 5 → False):= fun u h => h (stay 21 5 (by decide) u)
  have p18495 : (c 21 6 → ¬c 22 6 → False):= fun u h => h (stay 21 6 (by decide) u)
  have p18497 : (c 21 7 → ¬c 22 7 → False):= fun u h => h (stay 21 7 (by decide) u)
  have p18498 : ((42 ∉ w) → c 21 6 → ¬c 22 7 → False):= fun m u h => h (advance 21 6 (by decide) m u)
  have p18499 : (c 21 8 → ¬c 22 8 → False):= fun u h => h (stay 21 8 (by decide) u)
  have p18500 : ((42 ∉ w) → c 21 7 → ¬c 22 8 → False):= fun m u h => h (advance 21 7 (by decide) m u)
  have p18505 : (¬f 45 → ¬f 109 → ¬(44 ∉ w) → False):= fun a b n => n (absent 44 (by decide) a b)
  have p18516 : (c 22 6 → ¬c 23 6 → False):= fun u h => h (stay 22 6 (by decide) u)
  have p18517 : ((44 ∉ w) → c 22 5 → ¬c 23 6 → False):= fun m u h => h (advance 22 5 (by decide) m u)
  have p18518 : (c 22 7 → ¬c 23 7 → False):= fun u h => h (stay 22 7 (by decide) u)
  have p18519 : ((44 ∉ w) → c 22 6 → ¬c 23 7 → False):= fun m u h => h (advance 22 6 (by decide) m u)
  have p18520 : (c 22 8 → ¬c 23 8 → False):= fun u h => h (stay 22 8 (by decide) u)
  have p18521 : ((44 ∉ w) → c 22 7 → ¬c 23 8 → False):= fun m u h => h (advance 22 7 (by decide) m u)
  have p18537 : (c 23 6 → ¬c 24 6 → False):= fun u h => h (stay 23 6 (by decide) u)
  have p18539 : (c 23 7 → ¬c 24 7 → False):= fun u h => h (stay 23 7 (by decide) u)
  have p18541 : (c 23 8 → ¬c 24 8 → False):= fun u h => h (stay 23 8 (by decide) u)
  have p18547 : (¬f 50 → ¬f 114 → ¬(49 ∉ w) → False):= fun a b n => n (absent 49 (by decide) a b)
  have p18558 : (c 24 6 → ¬c 25 6 → False):= fun u h => h (stay 24 6 (by decide) u)
  have p18560 : (c 24 7 → ¬c 25 7 → False):= fun u h => h (stay 24 7 (by decide) u)
  have p18561 : ((49 ∉ w) → c 24 6 → ¬c 25 7 → False):= fun m u h => h (advance 24 6 (by decide) m u)
  have p18562 : (c 24 8 → ¬c 25 8 → False):= fun u h => h (stay 24 8 (by decide) u)
  have p18563 : ((49 ∉ w) → c 24 7 → ¬c 25 8 → False):= fun m u h => h (advance 24 7 (by decide) m u)
  have p18565 : ((49 ∉ w) → c 24 8 → ¬c 25 9 → False):= fun m u h => h (advance 24 8 (by decide) m u)
  have p18568 : (¬f 51 → ¬f 115 → ¬(50 ∉ w) → False):= fun a b n => n (absent 50 (by decide) a b)
  have p18581 : (c 25 7 → ¬c 26 7 → False):= fun u h => h (stay 25 7 (by decide) u)
  have p18582 : ((50 ∉ w) → c 25 6 → ¬c 26 7 → False):= fun m u h => h (advance 25 6 (by decide) m u)
  have p18583 : (c 25 8 → ¬c 26 8 → False):= fun u h => h (stay 25 8 (by decide) u)
  have p18584 : ((50 ∉ w) → c 25 7 → ¬c 26 8 → False):= fun m u h => h (advance 25 7 (by decide) m u)
  have p18585 : (c 25 9 → ¬c 26 9 → False):= fun u h => h (stay 25 9 (by decide) u)
  have p18586 : ((50 ∉ w) → c 25 8 → ¬c 26 9 → False):= fun m u h => h (advance 25 8 (by decide) m u)
  have p18588 : ((50 ∉ w) → c 25 9 → ¬c 26 10 → False):= fun m u h => h (advance 25 9 (by decide) m u)
  have p18589 : (¬f 53 → ¬f 117 → ¬(52 ∉ w) → False):= fun a b n => n (absent 52 (by decide) a b)
  have p18604 : (c 26 8 → ¬c 27 8 → False):= fun u h => h (stay 26 8 (by decide) u)
  have p18605 : ((52 ∉ w) → c 26 7 → ¬c 27 8 → False):= fun m u h => h (advance 26 7 (by decide) m u)
  have p18606 : (c 26 9 → ¬c 27 9 → False):= fun u h => h (stay 26 9 (by decide) u)
  have p18607 : ((52 ∉ w) → c 26 8 → ¬c 27 9 → False):= fun m u h => h (advance 26 8 (by decide) m u)
  have p18608 : (c 26 10 → ¬c 27 10 → False):= fun u h => h (stay 26 10 (by decide) u)
  have p18609 : ((52 ∉ w) → c 26 9 → ¬c 27 10 → False):= fun m u h => h (advance 26 9 (by decide) m u)
  have p18625 : (c 27 8 → ¬c 28 8 → False):= fun u h => h (stay 27 8 (by decide) u)
  have p18627 : (c 27 9 → ¬c 28 9 → False):= fun u h => h (stay 27 9 (by decide) u)
  have p18629 : (c 27 10 → ¬c 28 10 → False):= fun u h => h (stay 27 10 (by decide) u)
  have p18631 : (¬f 57 → ¬f 121 → ¬(56 ∉ w) → False):= fun a b n => n (absent 56 (by decide) a b)
  have p18648 : (c 28 9 → ¬c 29 9 → False):= fun u h => h (stay 28 9 (by decide) u)
  have p18649 : ((56 ∉ w) → c 28 8 → ¬c 29 9 → False):= fun m u h => h (advance 28 8 (by decide) m u)
  have p18650 : (c 28 10 → ¬c 29 10 → False):= fun u h => h (stay 28 10 (by decide) u)
  have p18651 : ((56 ∉ w) → c 28 9 → ¬c 29 10 → False):= fun m u h => h (advance 28 9 (by decide) m u)
  have p18652 : (¬f 60 → ¬f 124 → ¬(59 ∉ w) → False):= fun a b n => n (absent 59 (by decide) a b)
  have p18669 : (c 29 9 → ¬c 30 9 → False):= fun u h => h (stay 29 9 (by decide) u)
  have p18671 : (c 29 10 → ¬c 30 10 → False):= fun u h => h (stay 29 10 (by decide) u)
  have p18672 : ((59 ∉ w) → c 29 9 → ¬c 30 10 → False):= fun m u h => h (advance 29 9 (by decide) m u)
  have p18673 : (¬f 62 → ¬f 126 → ¬(61 ∉ w) → False):= fun a b n => n (absent 61 (by decide) a b)
  have p18692 : (c 30 10 → ¬c 31 10 → False):= fun u h => h (stay 30 10 (by decide) u)
  have p18693 : ((61 ∉ w) → c 30 9 → ¬c 31 10 → False):= fun m u h => h (advance 30 9 (by decide) m u)
  have p18713 : (c 31 10 → ¬c 32 10 → False):= fun u h => h (stay 31 10 (by decide) u)
  have p18715 : c 32 10 → False:= tooMany
  have p5421057 : (¬f 39 → ¬f 40 → ¬f 44 → f 48 → ¬f 64 → f 67 → ¬f 68 → ¬f 71 → ¬f 73 → ¬f 80 → f 84 → ¬f 92 → f 96 → ¬f 99 → f 103 → f 120 → f 127 → False):= by
    intro h39 h40 h44 h48 h64 h67 h68 h71 h73 h80 h84 h92 h96 h99 h103 h120 h127
    have h3 : ¬f 3:= fun tmp => p61 tmp h67
    have h66 : ¬f 66:= fun tmp => p4125 tmp h67
    have h69 : ¬f 69:= fun tmp => p4139 h67 tmp
    have h81 : ¬f 81:= fun tmp => p4144 h67 tmp
    have h97 : ¬f 97:= fun tmp => p4145 h67 tmp
    have h88 : ¬f 88:= fun tmp => p5253 h84 tmp h96
    have h104 : ¬f 104:= fun tmp => p5968 h103 tmp h120
    have h119 : ¬f 119:= fun tmp => p6631 h103 tmp h120 h127
    have h128 : ¬f 128:= fun tmp => p7017 h96 h120 h127 tmp
    have h980 : ¬c 32 10:= fun tmp => p18715 tmp
    have h70 : f 70:= Classical.byContradiction (fun tmp => p4519 h68 tmp h71 h80 h88 h104)
    have h111 : f 111:= Classical.byContradiction (fun tmp => p5947 h39 h71 h99 h103 h104 tmp h119)
    have h101 : f 101:= Classical.byContradiction (fun tmp => p5949 h39 h71 h99 tmp h103 h104 h119)
    have h109 : ¬f 109:= fun tmp => p6200 h101 tmp h111
    have h112 : ¬f 112:= fun tmp => p6277 h103 h111 tmp h127
    have h107 : ¬f 107:= fun tmp => p6293 h103 tmp h111 h127
    have h79 : ¬f 79:= fun tmp => p6299 tmp h103 h111 h127
    have h47 : ¬f 47:= fun tmp => p6300 tmp h103 h111 h127
    have h970 : ¬c 31 10:= fun tmp => p18713 tmp h980
    have h6 : ¬f 6:= fun tmp => p344 tmp h70
    have h960 : ¬c 30 10:= fun tmp => p18692 tmp h970
    have h950 : ¬c 29 10:= fun tmp => p18671 tmp h960
    have h940 : ¬c 28 10:= fun tmp => p18650 tmp h950
    have h930 : ¬c 27 10:= fun tmp => p18629 tmp h940
    have h920 : ¬c 26 10:= fun tmp => p18608 tmp h930
    let F:= fun n : Nat => if n < 257 then f n else if n < 321 then n-257 ∉ w else if n < 651 then ce ((n-321)/10) ((n-321)%10+1) else c ((n-651)/10) ((n-651)%10+1)
    have v4464:= L2 F 5 11 p17
    have v7471:= L2 F 5 19 p20
    have v538:= L2 F 5 35 p22
    have v491:= L2 F 5 67 p23
    have v2952:= L3 F 5 9 21 p73
    have v6684:= L3 F 5 9 37 p74
    have v612:= L3 F 5 21 37 p81
    have v242:= L3 F 5 21 69 p82
    have v202:= L3 F 5 37 69 p84
    have v275:= L6 F 5 8 20 36 68 260 (fun u0 u1 u2 u3 u4 u5 => p107 u0 u1 h6 u2 u3 u4 h66 u5)
    have v2:= L3 F 5 9 25 p202
    have v108:= L3 F 5 9 41 p203
    have v34:= L3 F 5 9 73 p204
    have v1729:= L3 F 9 25 41 p212
    have v400:= L3 F 9 25 73 p213
    have v371:= L3 F 9 41 73 p215
    have v8269:= L3 F 15 31 47 p362
    have v1012:= L2 F 15 33 p419
    have v499:= L2 F 9 33 p435
    have v227:= L2 F 9 49 p437
    have v189:= L2 F 33 49 p440
    have v7317:= L5 F 8 14 32 48 272 (fun u0 u1 u2 u3 u4 => p449 u0 h6 u1 u2 u3 h40 u4)
    have v4026:= L2 F 19 21 p464
    have v31:= L4 F 5 21 25 53 p539
    have v81:= L4 F 5 21 25 85 p540
    have v670:= L4 F 5 21 25 149 p541
    have v4024:= L4 F 21 25 53 85 p542
    have v61:= L4 F 5 21 53 85 p551
    have v399:= L4 F 5 21 53 149 p552
    have v609:= L4 F 5 21 85 149 p553
    have v6579:= L4 F 21 53 85 149 p554
    have v6070:= L4 F 21 25 149 153 p565
    have v281:= L4 F 23 25 55 87 p588
    have v4428:= L4 F 23 25 55 151 p589
    have v4424:= L4 F 23 25 87 151 p590
    have v4617:= L4 F 23 31 55 87 p604
    have v2217:= L4 F 23 25 55 57 p619
    have v4854:= L4 F 23 25 151 153 p621
    have v4071:= L4 F 21 25 33 153 p651
    have v86:= L7 F 8 20 25 32 56 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => p668 u0 u1 u2 u3 u4 h44 u5 u6)
    have v276:= L7 F 8 22 25 32 56 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => p669 u0 u1 u2 u3 u4 h44 u5 u6)
    have v507:= L7 F 8 20 22 25 32 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => p672 u0 u1 u2 u3 u4 h44 u5 u6)
    have v595:= L7 F 8 20 22 25 32 56 280 (fun u0 u1 u2 u3 u4 u5 u6 => p674 u0 u1 u2 u3 u4 u5 h44 u6)
    have v7292:= L2 F 261 281 p681
    have v288:= L2 F 29 31 p690
    have v999:= L2 F 29 59 p699
    have v229:= L2 F 29 91 p700
    have v205:= L2 F 31 59 p709
    have v112:= L2 F 31 91 p710
    have v226:= L2 F 59 91 p720
    have v4070:= L2 F 29 157 p731
    have v8610:= L2 F 59 187 p736
    have v7323:= L7 F 20 29 32 60 92 156 284 (fun u0 u1 u2 u3 u4 u5 u6 => p779 h6 u0 u1 u2 u3 u4 u5 u6)
    have v7326:= L6 F 14 22 31 32 62 286 (fun u0 u1 u2 u3 u4 u5 => p834 u0 u1 u2 u3 u4 h47 h79 u5)
    have v734:= L2 F 31 33 (fun u0 u1 => p863 u0 u1 h48)
    have v751:= L2 F 29 33 (fun u0 u1 => p873 u0 u1 h48)
    have v152:= L3 F 25 33 65 p878
    have v1:= L2 F 25 33 (fun u0 u1 => p879 u0 u1 h48)
    have v8:= L2 F 33 65 (fun u0 u1 => p884 u0 u1 h48)
    have v601:= L4 F 37 41 45 53 p985
    have v181:= L4 F 5 37 41 45 p986
    have v122:= L4 F 5 37 41 53 p989
    have v8076:= L4 F 37 41 53 165 p991
    have v237:= L4 F 5 37 45 53 p995
    have v4083:= L4 F 37 45 53 165 p997
    have v490:= L4 F 5 37 45 165 p999
    have v525:= L4 F 5 37 53 165 p1002
    have v2502:= L3 F 37 41 165 (fun u0 u1 u2 => p1015 u0 u1 u2 h84)
    have v1469:= L4 F 37 45 53 61 p1016
    have v369:= L4 F 39 41 47 55 p1035
    have v1129:= L4 F 39 41 55 103 p1040
    have v884:= L3 F 39 41 167 (fun u0 u1 u2 => p1075 u0 u1 u2 h84)
    have v3763:= L3 F 39 41 105 (fun u0 u1 u2 => p1105 u0 u1 u2 h84)
    have v3010:= L3 F 37 41 57 (fun u0 u1 u2 => p1112 u0 u1 u2 h84)
    have v1114:= L3 F 37 41 105 (fun u0 u1 u2 => p1115 u0 u1 u2 h84)
    have v1054:= L3 F 41 49 57 (fun u0 u1 u2 => p1118 u0 u1 u2 h84)
    have v521:= L3 F 41 49 105 (fun u0 u1 u2 => p1121 u0 u1 u2 h84)
    have v937:= L3 F 41 57 105 (fun u0 u1 u2 => p1124 u0 u1 u2 h84)
    have v566:= L8 F 8 36 38 41 48 56 104 296 p1132
    have v6484:= L4 F 41 57 105 121 p1136
    have v582:= L4 F 43 45 47 59 p1149
    have v698:= L4 F 43 45 47 107 p1151
    have v6206:= L4 F 43 45 47 171 p1152
    have v1552:= L4 F 43 45 107 171 p1162
    have v2758:= L4 F 43 47 171 175 p1196
    have v54:= L7 F 36 45 48 60 108 172 300 (fun u0 u1 u2 u3 u4 u5 u6 => p1245 h6 u0 u1 u2 u3 u4 u5 u6)
    have v2756:= L7 F 36 42 45 60 108 172 300 (fun u0 u1 u2 u3 u4 u5 u6 => p1246 h6 u0 u1 u2 u3 u4 u5 u6)
    have v821:= L7 F 42 45 48 60 108 172 300 (fun u0 u1 u2 u3 u4 u5 u6 => p1247 h6 u0 u1 u2 u3 u4 u5 u6)
    have v822:= L7 F 36 42 45 48 108 172 300 (fun u0 u1 u2 u3 u4 u5 u6 => p1248 h6 u0 u1 u2 u3 u4 u5 u6)
    have v473:= L7 F 36 42 45 48 60 172 300 (fun u0 u1 u2 u3 u4 u5 u6 => p1250 h6 u0 u1 u2 u3 u4 u5 u6)
    have v4078:= L4 F 45 61 109 125 p1255
    have v7299:= L2 F 261 301 p1258
    have v991:= L2 F 281 301 p1263
    have v5650:= L2 F 297 301 p1267
    have v5629:= L4 F 43 47 63 111 p1288
    have v1002:= L4 F 15 43 47 111 p1290
    have v840:= L8 F 14 38 42 47 48 62 174 302 p1308
    have v7298:= L2 F 261 303 p1316
    have v1545:= L2 F 301 303 p1326
    have v223:= L3 F 45 47 49 p1329
    have v333:= L3 F 41 47 49 p1333
    have v127:= L3 F 47 49 65 p1336
    have v324:= L3 F 47 49 113 p1339
    have v344:= L3 F 41 45 49 p1343
    have v207:= L3 F 45 49 65 p1346
    have v837:= L3 F 45 49 113 p1349
    have v353:= L3 F 41 49 65 p1352
    have v477:= L3 F 41 49 113 p1355
    have v427:= L3 F 49 65 113 p1358
    have v5252:= L4 F 51 53 55 59 p1383
    have v541:= L4 F 51 53 55 115 p1386
    have v1916:= L4 F 21 53 117 181 p1481
    have v134:= L8 F 20 36 53 56 60 116 180 308 p1482
    have v1075:= L8 F 20 36 50 53 56 116 180 308 p1484
    have v4632:= L8 F 20 36 50 53 56 60 180 308 p1487
    have v3788:= L8 F 20 36 50 53 56 60 116 308 p1488
    have v1439:= L4 F 53 57 117 121 p1490
    have v4631:= L4 F 53 61 117 125 p1492
    have v7300:= L2 F 261 309 p1495
    have v988:= L2 F 281 309 p1500
    have v1132:= L2 F 297 309 p1504
    have v974:= L2 F 301 309 p1505
    have v2177:= L4 F 23 39 55 119 p1538
    have v672:= L8 F 22 38 55 56 62 118 182 310 p1543
    have v8959:= L8 F 22 38 50 55 56 118 182 310 p1544
    have v4755:= L8 F 22 50 55 56 62 118 182 310 p1545
    have v6865:= L8 F 38 50 55 56 62 118 182 310 p1546
    have v5249:= L8 F 22 38 50 55 56 62 182 310 p1547
    have v1081:= L4 F 55 57 119 121 p1550
    have v7296:= L2 F 261 311 p1555
    have v2835:= L2 F 281 311 p1560
    have v1115:= L2 F 297 311 p1564
    have v643:= L4 F 53 55 57 65 p1568
    have v301:= L4 F 41 53 55 57 p1569
    have v378:= L4 F 25 53 55 57 p1570
    have v198:= L4 F 53 55 57 121 p1571
    have v504:= L4 F 25 55 57 65 p1574
    have v135:= L4 F 55 57 65 121 p1575
    have v484:= L4 F 25 41 55 57 p1577
    have v557:= L4 F 41 55 57 121 p1578
    have v77:= L4 F 25 55 57 121 p1580
    have v351:= L4 F 41 53 57 65 p1583
    have v870:= L4 F 25 53 57 65 p1584
    have v209:= L4 F 53 57 65 121 p1585
    have v717:= L4 F 25 41 53 57 p1587
    have v453:= L4 F 41 53 57 121 p1588
    have v178:= L4 F 25 53 57 121 p1590
    have v900:= L4 F 25 41 57 65 p1593
    have v177:= L4 F 41 57 65 121 p1594
    have v151:= L4 F 25 57 65 121 p1596
    have v563:= L4 F 25 41 57 121 p1599
    have v4779:= L4 F 53 59 61 65 p1688
    have v4077:= L4 F 45 59 61 125 p1698
    have v235:= L4 F 45 53 61 65 p1703
    have v230:= L4 F 53 61 65 125 p1705
    have v6758:= L4 F 53 61 65 189 p1706
    have v64:= L4 F 45 61 65 125 p1708
    have v352:= L4 F 45 53 61 125 p1714
    have v6076:= L4 F 45 53 61 189 p1715
    have v5550:= L4 F 53 61 125 189 p1718
    have v4068:= L4 F 29 45 61 125 p1719
    have v691:= L4 F 45 61 125 189 p1721
    have v8640:= L3 F 61 65 189 (fun u0 u1 u2 => p1731 u0 u1 u2 h96)
    have v206:= L4 F 47 55 63 65 p1752
    have v5445:= L4 F 47 55 59 63 p1762
    have v4619:= L4 F 31 47 55 63 p1772
    have v2832:= L4 F 47 55 63 191 p1774
    have v328:= L3 F 63 65 191 (fun u0 u1 u2 => p1790 u0 u1 u2 h96)
    have v5298:= L3 F 57 61 65 (fun u0 u1 u2 => p1825 u0 u1 u2 h96)
    have v154:= L7 F 32 48 56 60 62 65 320 (fun u0 u1 u2 u3 u4 u5 u6 => p1848 u0 u1 u2 u3 u4 u5 h64 u6)
    have v3192:= L2 F 281 321 p1855
    have v356:= L2 F 301 321 p1860
    have v1175:= L2 F 67 69 p1877
    have v600:= L4 F 69 73 77 85 p1953
    have v36:= L4 F 5 69 73 77 p1955
    have v4980:= L4 F 69 73 77 197 p1956
    have v4600:= L4 F 69 73 85 101 p1957
    have v35:= L4 F 5 69 73 85 p1958
    have v711:= L4 F 5 69 73 101 p1960
    have v649:= L4 F 5 69 73 197 p1962
    have v183:= L4 F 5 69 77 85 p1964
    have v1447:= L4 F 69 77 85 197 p1965
    have v646:= L4 F 5 69 77 197 p1968
    have v598:= L4 F 5 69 85 197 p1971
    have v1189:= L4 F 69 73 197 201 p1983
    have v710:= L4 F 71 73 87 103 p2015
    have v1191:= L4 F 69 71 73 201 p2079
    have v1398:= L4 F 69 73 105 201 p2098
    have v29:= L6 F 8 68 73 104 200 328 (fun u0 u1 u2 u3 u4 u5 => p2110 u0 u1 u2 h40 h44 u3 u4 u5)
    have v712:= L6 F 8 70 73 104 200 328 (fun u0 u1 u2 u3 u4 u5 => p2111 u0 u1 u2 h40 h44 u3 u4 u5)
    have v1190:= L6 F 8 68 70 73 104 328 (fun u0 u1 u2 u3 u4 u5 => p2116 u0 u1 u2 u3 h40 h44 u4 u5)
    have v7304:= L2 F 261 329 p2123
    have v4917:= L2 F 281 329 p2128
    have v418:= L2 F 301 329 p2133
    have v972:= L2 F 321 329 p2138
    have v231:= L6 F 68 77 92 108 204 332 (fun u0 u1 u2 u3 u4 u5 => p2245 h6 u0 u1 h40 u2 u3 u4 u5)
    have v7295:= L2 F 261 333 p2258
    have v311:= L2 F 329 333 p2275
    have v2243:= L4 F 83 85 87 91 p2407
    have v287:= L7 F 20 68 85 92 116 212 340 (fun u0 u1 u2 u3 u4 u5 u6 => p2514 u0 u1 u2 h44 u3 u4 u5 u6)
    have v2247:= L7 F 20 68 82 85 92 212 340 (fun u0 u1 u2 u3 u4 u5 u6 => p2518 u0 u1 u2 u3 h44 u4 u5 u6)
    have v7294:= L2 F 261 341 p2527
    have v1643:= L2 F 329 341 p2544
    have v8873:= L4 F 23 71 87 119 p2578
    have v3818:= L3 F 85 91 93 (fun u0 u1 u2 => p2752 u0 u1 u2 h48)
    have v5265:= L3 F 77 91 93 (fun u0 u1 u2 => p2753 u0 u1 u2 h48)
    have v169:= L3 F 77 85 93 (fun u0 u1 u2 => p2767 u0 u1 u2 h48)
    have v98:= L3 F 85 93 125 (fun u0 u1 u2 => p2768 u0 u1 h48 u2)
    have v2537:= L3 F 29 85 93 (fun u0 u1 u2 => p2769 u0 u1 u2 h48)
    have v8244:= L3 F 85 93 221 (fun u0 u1 u2 => p2770 u0 u1 h48 u2)
    have v193:= L3 F 77 93 125 (fun u0 u1 u2 => p2771 u0 u1 h48 u2)
    have v732:= L3 F 77 93 221 (fun u0 u1 u2 => p2773 u0 u1 h48 u2)
    have v4064:= L3 F 29 93 125 (fun u0 u1 u2 => p2774 u0 u1 h48 u2)
    have v4483:= L3 F 93 125 221 (fun u0 u1 u2 => p2775 u0 h48 u1 u2)
    have v803:= L4 F 77 85 93 125 p2777
    have v192:= L3 F 32 92 352 (fun u0 u1 u2 => p2922 u0 h40 h44 u1 h48 h64 h112 u2)
    have v85:= L2 F 32 352 (fun u0 u1 => p2923 u0 h40 h44 h47 h48 h64 h112 u1)
    have v922:= L3 F 32 92 352 (fun u0 u1 u2 => p2926 u0 h40 h44 u1 h47 h48 h112 u2)
    have v345:= L2 F 92 352 (fun u0 u1 => p2927 h40 h44 u0 h47 h48 h64 h112 u1)
    have v7297:= L2 F 261 353 p2930
    have v7318:= L2 F 273 353 p2933
    have v16:= L2 F 281 353 p2935
    have v7324:= L2 F 285 353 p2936
    have v7327:= L2 F 287 353 p2937
    have v476:= L2 F 297 353 p2939
    have v55:= L2 F 301 353 p2940
    have v465:= L2 F 309 353 p2942
    have v493:= L2 F 311 353 p2943
    have v265:= L2 F 321 353 p2945
    have v10:= L2 F 329 353 p2947
    have v219:= L2 F 333 353 p2948
    have v326:= L2 F 341 353 p2950
    have v722:= L2 F 101 103 p2957
    have v723:= L2 F 101 107 p2961
    have v724:= L2 F 101 115 p2964
    have v7479:= L2 F 67 101 p2966
    have v550:= L2 F 103 107 p2971
    have v552:= L2 F 103 115 p2974
    have v7477:= L2 F 67 103 p2976
    have v720:= L2 F 107 115 p2980
    have v7481:= L2 F 67 107 p2982
    have v7475:= L2 F 67 115 p2985
    have v725:= L2 F 103 231 p3001
    have v1550:= L2 F 107 235 p3003
    have v7344:= L8 F 38 70 103 104 110 118 230 358 p3137
    have v7345:= L2 F 297 359 p3158
    have v2347:= L4 F 103 105 113 121 p3179
    have v1000:= L4 F 73 103 105 113 p3180
    have v3765:= L4 F 41 73 103 105 p3186
    have v2345:= L4 F 101 105 113 121 p3189
    have v1001:= L4 F 73 101 105 113 p3190
    have v3767:= L4 F 41 73 101 105 p3196
    have v66:= L4 F 73 105 113 121 p3199
    have v201:= L4 F 41 105 113 121 p3200
    have v3068:= L4 F 105 113 121 233 p3201
    have v74:= L4 F 41 73 105 113 p3202
    have v3958:= L4 F 73 105 113 233 p3203
    have v59:= L4 F 41 73 105 121 p3205
    have v599:= L4 F 73 105 121 233 p3206
    have v5075:= L4 F 41 73 105 233 p3208
    have v2636:= L3 F 43 107 109 p3251
    have v3881:= L4 F 107 109 113 125 p3319
    have v3743:= L4 F 77 107 109 125 p3327
    have v1064:= L4 F 77 109 113 125 p3337
    have v139:= L4 F 45 109 113 125 p3338
    have v355:= L4 F 45 77 109 113 p3340
    have v417:= L4 F 45 77 109 125 p3349
    have v986:= L4 F 77 109 125 237 p3350
    have v549:= L4 F 45 109 125 237 p3351
    have v4066:= L4 F 45 77 109 237 p3352
    have v7205:= L3 F 109 113 237 (fun u0 u1 u2 => p3361 u0 u1 u2 h120)
    have v4661:= L4 F 107 111 113 127 p3390
    have v1017:= L4 F 47 107 111 113 p3392
    have v4659:= L4 F 103 111 113 127 p3394
    have v8885:= L4 F 47 103 111 113 p3396
    have v760:= L3 F 105 109 113 (fun u0 u1 u2 => p3479 u0 u1 u2 h120)
    have v7315:= L3 F 49 105 113 (fun u0 u1 u2 => p3491 u0 u1 u2 h120)
    have v513:= L6 F 48 104 108 110 113 368 (fun u0 u1 u2 u3 u4 u5 => p3502 u0 h40 u1 u2 u3 u4 h64 u5)
    have v510:= L2 F 353 369 p3527
    have v2383:= L3 F 115 117 119 p3532
    have v3790:= L4 F 53 115 117 125 p3614
    have v2386:= L4 F 101 117 121 125 p3622
    have v116:= L4 F 85 117 121 125 p3623
    have v107:= L4 F 53 117 121 125 p3624
    have v668:= L4 F 117 121 125 245 p3625
    have v338:= L4 F 53 85 117 121 p3629
    have v1006:= L4 F 85 117 121 245 p3630
    have v719:= L4 F 53 117 121 245 p3631
    have v486:= L4 F 53 85 117 125 p3635
    have v4062:= L4 F 85 117 125 245 p3636
    have v715:= L4 F 53 117 125 245 p3637
    have v4650:= L4 F 53 85 117 245 p3641
    have v4467:= L4 F 87 119 121 127 p3686
    have v166:= L4 F 55 87 119 121 p3692
    have v1172:= L4 F 87 119 121 247 p3693
    have v1173:= L4 F 55 119 121 247 p3694
    have v3826:= L4 F 55 87 115 119 p3702
    have v5634:= L4 F 55 87 103 119 p3711
    have v7781:= L4 F 55 87 119 247 p3714
    have v6901:= L4 F 119 121 247 249 p3723
    have v1156:= L4 F 105 117 121 249 p3775
    have v765:= L4 F 57 105 121 249 p3787
    have v100:= L6 F 56 104 116 121 248 376 (fun u0 u1 u2 u3 u4 u5 => p3789 u0 h44 u1 u2 u3 h64 u4 u5)
    have v170:= L6 F 56 104 118 121 248 376 (fun u0 u1 u2 u3 u4 u5 => p3790 u0 h44 u1 u2 u3 h64 u4 u5)
    have v437:= L6 F 56 116 118 121 248 376 (fun u0 u1 u2 u3 u4 u5 => p3792 u0 h44 u1 u2 u3 h64 u4 u5)
    have v397:= L6 F 104 116 118 121 248 376 (fun u0 u1 u2 u3 u4 u5 => p3794 h44 u0 u1 u2 u3 h64 u4 u5)
    have v7947:= L6 F 56 104 116 118 121 376 (fun u0 u1 u2 u3 u4 u5 => p3795 u0 h44 u1 u2 u3 u4 h64 u5)
    have v241:= L2 F 281 377 p3802
    have v5999:= L2 F 297 377 p3806
    have v634:= L2 F 301 377 p3807
    have v354:= L2 F 309 377 p3809
    have v1091:= L2 F 321 377 p3812
    have v115:= L2 F 329 377 p3814
    have v758:= L2 F 333 377 p3815
    have v757:= L2 F 341 377 p3817
    have v37:= L2 F 353 377 p3820
    have v1250:= L4 F 93 109 117 125 p3926
    have v780:= L4 F 61 93 117 125 p3929
    have v408:= L7 F 60 92 108 116 125 252 380 (fun u0 u1 u2 u3 u4 u5 u6 => p3936 u0 u1 u2 u3 u4 h64 u5 u6)
    have v1171:= L2 F 301 381 p3954
    have v2056:= L2 F 309 381 p3956
    have v346:= L2 F 353 381 p3967
    have v3:= L2 F 151 167 (fun u0 u1 => p4249 h67 u0 u1)
    have v286:= L2 F 150 166 (fun u0 u1 => p4266 h3 h67 h68 h71 u0 u1 h99)
    have v631:= L2 F 157 173 (fun u0 u1 => p4401 h70 u0 u1)
    have v184:= L2 F 157 205 (fun u0 u1 => p4402 h70 u0 u1)
    have v20:= L2 F 173 205 (fun u0 u1 => p4404 h70 u0 u1)
    have v294:= L3 F 156 172 204 (fun u0 u1 u2 => p4418 h6 h66 h69 h70 u0 u1 u2)
    have v524:= L4 F 149 153 157 181 p4591
    have v3915:= L4 F 149 153 157 213 p4592
    have v7466:= L4 F 21 149 153 157 p4593
    have v254:= L4 F 149 153 181 213 p4597
    have v7473:= L4 F 21 149 153 181 p4598
    have v6765:= L4 F 21 149 153 213 p4599
    have v280:= L5 F 20 149 156 180 212 (fun u0 u1 u2 u3 u4 => p4611 u0 h66 h73 u1 u2 u3 u4)
    have v4326:= L5 F 20 149 152 156 180 (fun u0 u1 u2 u3 u4 => p4615 u0 h66 h73 u1 u2 u3 u4)
    have v271:= L4 F 149 153 213 217 p4619
    have v4374:= L4 F 149 181 213 245 p4622
    have v124:= L3 F 151 153 183 (fun u0 u1 u2 => p4632 h67 u0 u1 u2)
    have v540:= L3 F 23 151 153 (fun u0 u1 u2 => p4634 u0 h67 u1 u2)
    have v4426:= L3 F 23 151 183 (fun u0 u1 u2 => p4655 u0 h67 u1 u2)
    have v2829:= L4 F 25 151 153 217 p4685
    have v262:= L4 F 24 148 153 216 (fun u0 u1 u2 u3 => p4706 u0 h68 u1 u2 h80 h92 u3)
    have v168:= L4 F 24 150 153 216 (fun u0 u1 u2 u3 => p4707 u0 h68 u1 u2 h80 h92 u3)
    have v823:= L5 F 24 148 150 153 216 (fun u0 u1 u2 u3 u4 => p4708 u0 h68 u1 u2 u3 h92 u4)
    have v33:= L4 F 24 148 150 153 (fun u0 u1 u2 u3 => p4711 u0 h68 u1 u2 u3 h80 h92)
    have v747:= L4 F 148 150 153 216 (fun u0 u1 u2 u3 => p4712 h68 u0 u1 u2 h80 h92 u3)
    have v130:= L2 F 157 187 p4729
    have v84:= L2 F 156 186 (fun u0 u1 => p4757 h69 h73 u0 h79 u1 h109)
    have v234:= L2 F 149 157 (fun u0 u1 => p4769 h70 u0 u1)
    have v435:= L3 F 149 157 189 p4770
    have v647:= L3 F 149 157 221 p4771
    have v753:= L2 F 157 189 (fun u0 u1 => p4773 h70 u0 u1)
    have v1079:= L2 F 157 221 (fun u0 u1 => p4774 h70 u0 u1)
    have v5681:= L3 F 157 189 221 p4776
    have v157:= L3 F 165 173 181 (fun u0 u1 u2 => p4964 u0 h84 u1 u2)
    have v671:= L3 F 165 173 229 (fun u0 u1 u2 => p4966 u0 h84 u1 u2)
    have v409:= L3 F 37 165 173 (fun u0 u1 u2 => p4967 u0 u1 h84 u2)
    have v648:= L3 F 165 181 229 (fun u0 u1 u2 => p4969 u0 h84 u1 u2)
    have v197:= L3 F 37 165 181 (fun u0 u1 u2 => p4970 u0 u1 h84 u2)
    have v238:= L5 F 36 165 172 180 228 (fun u0 u1 u2 u3 u4 => p4985 u0 h66 h81 u1 u2 u3 u4)
    have v973:= L3 F 167 175 183 (fun u0 u1 u2 => p5002 u0 h84 u1 u2)
    have v214:= L2 F 167 175 (fun u0 u1 => p5003 h67 u0 h84 u1)
    have v30:= L2 F 167 183 (fun u0 u1 => p5006 h67 u0 h84 u1)
    have v686:= L2 F 167 231 (fun u0 u1 => p5009 h67 u0 h84 u1)
    have v415:= L2 F 39 167 (fun u0 u1 => p5010 u0 h67 u1 h84)
    have v13:= L3 F 40 164 232 (fun u0 u1 u2 => p5080 u0 h68 u1 h84 h88 h92 u2)
    have v14:= L3 F 40 166 232 (fun u0 u1 u2 => p5081 u0 h68 u1 h84 h88 h92 u2)
    have v5024:= L4 F 40 164 166 232 (fun u0 u1 u2 u3 => p5083 u0 h68 u1 u2 h84 h88 u3)
    have v79:= L3 F 40 164 166 (fun u0 u1 u2 => p5085 u0 h68 u1 u2 h84 h88 h92)
    have v212:= L3 F 164 166 232 (fun u0 u1 u2 => p5086 h68 u0 u1 h84 h88 h92 u2)
    have v1558:= L4 F 43 171 173 187 p5101
    have v1560:= L4 F 43 171 175 187 p5111
    have v1556:= L4 F 43 171 187 235 p5123
    have v1551:= L5 F 42 171 172 186 234 (fun u0 u1 u2 u3 u4 => p5126 u0 h69 h81 u1 u2 u3 u4)
    have v6205:= L5 F 42 171 172 174 234 (fun u0 u1 u2 u3 u4 => p5128 u0 h69 h81 u1 u2 u3 u4)
    have v8392:= L4 F 171 173 189 237 p5148
    have v436:= L3 F 165 173 189 (fun u0 u1 u2 => p5163 h70 u0 u1 u2)
    have v8370:= L4 F 45 165 173 189 p5165
    have v7700:= L3 F 165 173 237 (fun u0 u1 u2 => p5166 h70 u0 u1 u2)
    have v7425:= L4 F 45 165 173 237 p5168
    have v359:= L4 F 46 166 175 190 (fun u0 u1 u2 u3 => p5219 u0 h71 u1 u2 h88 u3 h119)
    have v921:= L4 F 46 170 175 190 (fun u0 u1 u2 u3 => p5220 u0 h71 u1 u2 h88 u3 h119)
    have v6611:= L4 F 46 166 170 175 (fun u0 u1 u2 u3 => p5221 u0 h71 u1 u2 u3 h88 h119)
    have v2759:= L4 F 166 170 175 190 (fun u0 u1 u2 u3 => p5224 h71 u0 u1 u2 h88 u3 h119)
    have v5101:= L4 F 179 181 183 243 p5274
    have v923:= L4 F 179 181 187 243 p5278
    have v588:= L5 F 50 179 182 186 242 (fun u0 u1 u2 u3 u4 => p5306 u0 h73 h81 u1 u2 u3 u4)
    have v520:= L4 F 165 179 181 189 p5324
    have v4029:= L4 F 179 181 189 245 p5326
    have v750:= L4 F 149 165 181 189 p5344
    have v6588:= L4 F 53 181 189 245 p5349
    have v2574:= L4 F 149 165 181 245 p5350
    have v482:= L4 F 53 149 165 181 p5351
    have v6497:= L4 F 53 165 181 245 p5352
    have v5466:= L6 F 52 148 164 181 188 244 (fun u0 u1 u2 u3 u4 u5 => p5354 u0 u1 u2 u3 h92 u4 u5)
    have v298:= L6 F 52 148 178 181 188 244 (fun u0 u1 u2 u3 u4 u5 => p5357 u0 u1 u2 u3 h92 u4 u5)
    have v941:= L6 F 52 164 178 181 188 244 (fun u0 u1 u2 u3 u4 u5 => p5358 u0 u1 u2 u3 h92 u4 u5)
    have v4373:= L6 F 52 148 164 178 181 188 (fun u0 u1 u2 u3 u4 u5 => p5359 u0 u1 u2 u3 u4 h92 u5)
    have v4342:= L4 F 181 189 245 253 p5363
    have v3204:= L4 F 151 179 183 191 p5380
    have v2455:= L4 F 179 183 191 247 p5381
    have v7912:= L4 F 151 167 183 191 p5389
    have v611:= L6 F 54 150 166 183 190 246 (fun u0 u1 u2 u3 u4 u5 => p5400 u0 u1 u2 u3 h92 u4 u5)
    have v824:= L6 F 54 150 166 178 183 246 (fun u0 u1 u2 u3 u4 u5 => p5401 u0 u1 u2 u3 u4 h92 u5)
    have v3517:= L6 F 54 150 178 183 190 246 (fun u0 u1 u2 u3 u4 u5 => p5402 u0 u1 u2 u3 h92 u4 u5)
    have v519:= L6 F 54 166 178 183 190 246 (fun u0 u1 u2 u3 u4 u5 => p5403 u0 u1 u2 u3 h92 u4 u5)
    have v1471:= L6 F 54 150 166 178 183 190 (fun u0 u1 u2 u3 u4 u5 => p5404 u0 u1 u2 u3 u4 h92 u5)
    have v1472:= L3 F 183 191 247 (fun u0 u1 u2 => p5408 u0 u1 u2 h127)
    have v1337:= L3 F 187 189 191 p5454
    have v1406:= L3 F 179 187 191 p5468
    have v959:= L3 F 187 191 251 p5474
    have v1674:= L3 F 179 187 251 p5480
    have v4874:= L3 F 171 187 251 p5483
    have v8609:= L7 F 58 170 178 187 188 190 250 p5491
    have v1031:= L3 F 181 187 189 (fun u0 u1 u2 => p5497 u0 u1 u2 h96)
    have v8352:= L3 F 173 187 189 (fun u0 u1 u2 => p5498 u0 u1 u2 h96)
    have v1762:= L3 F 187 189 253 (fun u0 u1 u2 => p5500 u0 u1 h96 u2)
    have v1153:= L4 F 181 187 189 253 p5504
    have v1845:= L4 F 173 187 189 253 p5507
    have v203:= L3 F 173 181 189 (fun u0 u1 u2 => p5512 u0 u1 u2 h96)
    have v4136:= L3 F 157 181 189 (fun u0 u1 u2 => p5513 u0 u1 u2 h96)
    have v24:= L3 F 181 189 253 (fun u0 u1 u2 => p5514 u0 u1 h96 u2)
    have v658:= L3 F 61 181 189 (fun u0 u1 u2 => p5515 u0 u1 u2 h96)
    have v998:= L3 F 157 173 189 (fun u0 u1 u2 => p5516 u0 u1 u2 h96)
    have v261:= L3 F 173 189 253 (fun u0 u1 u2 => p5517 u0 u1 h96 u2)
    have v746:= L3 F 61 173 189 (fun u0 u1 u2 => p5518 u0 u1 u2 h96)
    have v494:= L3 F 157 189 253 (fun u0 u1 u2 => p5519 u0 u1 h96 u2)
    have v1014:= L3 F 61 189 253 (fun u0 u1 u2 => p5521 u0 u1 h96 u2)
    have v2485:= L4 F 173 181 189 253 p5523
    have v6059:= L4 F 157 181 189 253 p5525
    have v4717:= L7 F 60 156 172 180 186 189 252 p5533
    have v8416:= L3 F 183 187 191 (fun u0 u1 u2 => p5540 u0 u1 u2 h96)
    have v5001:= L3 F 175 187 191 (fun u0 u1 u2 => p5541 u0 u1 u2 h96)
    have v733:= L2 F 187 191 (fun u0 u1 => p5543 u0 u1 h96 h127)
    have v3199:= L3 F 175 183 191 (fun u0 u1 u2 => p5545 u0 u1 u2 h96)
    have v255:= L2 F 183 191 (fun u0 u1 => p5547 u0 u1 h96 h127)
    have v318:= L2 F 175 191 (fun u0 u1 => p5550 u0 u1 h96 h127)
    have v293:= L2 F 63 191 (fun u0 u1 => p5554 u0 u1 h96 h127)
    have v2484:= L3 F 175 187 191 (fun u0 u1 u2 => p5560 u0 u1 u2 h127)
    have v5088:= L3 F 175 183 191 (fun u0 u1 u2 => p5566 u0 u1 u2 h127)
    have v7:= L2 F 64 188 (fun u0 u1 => p5618 u0 h80 h88 h92 u1 h96 h128)
    have v182:= L2 F 64 190 (fun u0 u1 => p5619 u0 h80 h88 h92 u1 h96 h128)
    have v1135:= L3 F 64 188 190 (fun u0 u1 u2 => p5620 u0 h80 h88 u1 u2 h96 h128)
    have v402:= L3 F 64 188 190 (fun u0 u1 u2 => p5622 u0 h88 h92 u1 u2 h96 h128)
    have v88:= L2 F 188 190 (fun u0 u1 => p5624 h80 h88 h92 u0 u1 h96 h128)
    have v1023:= L4 F 197 201 205 213 p5692
    have v809:= L4 F 69 197 201 205 p5695
    have v1396:= L4 F 69 197 201 213 p5698
    have v1394:= L4 F 69 197 201 229 p5700
    have v590:= L5 F 68 197 204 212 228 (fun u0 u1 u2 u3 u4 => p5713 u0 h66 h97 u1 u2 u3 u4)
    have v889:= L5 F 68 197 200 204 228 (fun u0 u1 u2 u3 u4 => p5715 u0 h66 h97 u1 u2 u3 u4)
    have v977:= L4 F 197 201 213 217 p5720
    have v587:= L5 F 72 196 201 216 232 (fun u0 u1 u2 u3 u4 => p5808 u0 h68 u1 u2 h104 u3 u4)
    have v213:= L4 F 72 201 216 232 (fun u0 u1 u2 u3 => p5809 u0 h68 h99 u1 h104 u2 u3)
    have v132:= L4 F 72 196 201 232 (fun u0 u1 u2 u3 => p5811 u0 h68 u1 h99 u2 h104 u3)
    have v2302:= L4 F 72 196 201 216 (fun u0 u1 u2 u3 => p5812 u0 h68 u1 h99 u2 h104 u3)
    have v336:= L4 F 196 201 216 232 (fun u0 u1 u2 u3 => p5814 h68 u0 h99 u1 h104 u2 u3)
    have v2301:= L4 F 201 217 233 249 p5817
    have v685:= L2 F 205 235 (fun u0 u1 => p5820 h101 u0 h103 u1)
    have v1735:= L3 F 197 205 237 (fun u0 u1 u2 => p5872 u0 h101 u1 u2)
    have v1085:= L2 F 197 205 (fun u0 u1 => p5873 h70 u0 h101 u1)
    have v8834:= L2 F 205 221 (fun u0 u1 => p5876 h70 h101 u0 u1)
    have v5905:= L2 F 205 237 (fun u0 u1 => p5878 h70 h101 u0 u1)
    have v4664:= L2 F 77 205 (fun u0 u1 => p5880 u0 h70 h101 u1)
    have v3404:= L3 F 197 205 237 (fun u0 u1 u2 => p5894 h70 u0 u1 u2)
    have v3406:= L3 F 205 221 237 (fun u0 u1 u2 => p5897 h70 u0 u1 u2)
    have v3292:= L4 F 205 221 237 253 p5910
    have v650:= L7 F 84 148 196 213 216 220 244 p6082
    have v3359:= L7 F 84 148 196 210 213 216 220 p6086
    have v4671:= L4 F 213 217 245 249 p6090
    have v4218:= L4 F 213 221 245 253 p6091
    have v138:= L4 F 201 213 217 249 p6156
    have v228:= L4 F 153 201 213 217 p6157
    have v158:= L4 F 153 213 217 249 p6159
    have v46:= L4 F 153 201 217 249 p6168
    have v996:= L4 F 152 200 217 248 (fun u0 u1 u2 u3 => p6173 h44 u0 u1 h107 u2 h112 u3)
    have v1126:= L4 F 152 212 217 248 (fun u0 u1 u2 u3 => p6175 h44 u0 u1 h107 u2 h112 u3)
    have v1061:= L4 F 152 200 212 217 (fun u0 u1 u2 u3 => p6176 h44 u0 u1 u2 h107 u3 h112)
    have v419:= L4 F 200 212 217 248 (fun u0 u1 u2 u3 => p6177 h44 u0 u1 h107 u2 h112 u3)
    have v567:= L4 F 205 213 221 253 p6250
    have v5874:= L4 F 157 205 213 221 p6251
    have v1059:= L4 F 93 205 213 221 p6252
    have v347:= L4 F 157 213 221 253 p6253
    have v853:= L4 F 93 213 221 253 p6254
    have v8242:= L4 F 93 205 221 253 p6257
    have v385:= L2 F 229 231 p6357
    have v554:= L2 F 229 235 p6361
    have v386:= L2 F 229 243 p6364
    have v384:= L2 F 231 235 p6371
    have v451:= L2 F 231 243 p6374
    have v374:= L2 F 235 243 p6380
    have v174:= L4 F 228 230 234 242 (fun u0 u1 u2 u3 => p6394 h81 h97 u0 u1 u2 u3)
    have v5974:= L3 F 165 229 233 p6404
    have v1368:= L3 F 197 229 237 p6407
    have v414:= L3 F 165 229 237 p6408
    have v657:= L3 F 165 229 245 p6411
    have v585:= L3 F 165 197 229 p6413
    have v4287:= L5 F 102 166 231 232 246 (fun u0 u1 u2 u3 u4 => p6482 u0 u1 h99 u2 u3 h119 u4)
    have v8893:= L3 F 231 233 249 (fun u0 u1 u2 => p6496 u0 u1 h120 u2)
    have v75:= L2 F 231 233 (fun u0 u1 => p6498 h84 u0 u1 h120)
    have v6467:= L3 F 231 233 249 (fun u0 u1 u2 => p6501 h84 u0 u1 u2)
    have v8894:= L3 F 229 233 249 (fun u0 u1 u2 => p6506 u0 u1 h120 u2)
    have v89:= L2 F 229 233 (fun u0 u1 => p6508 h84 u0 u1 h120)
    have v297:= L3 F 201 233 249 (fun u0 u1 u2 => p6516 u0 u1 h120 u2)
    have v4:= L2 F 233 249 (fun u0 u1 => p6517 h84 u0 h120 u1)
    have v5:= L2 F 201 233 (fun u0 u1 => p6519 h84 u0 u1 h120)
    have v0:= L2 F 105 233 (fun u0 u1 => p6521 u0 h84 u1 h120)
    have v60:= L3 F 201 233 249 (fun u0 u1 u2 => p6522 h84 u0 u1 u2)
    have v1080:= L2 F 235 237 (fun u0 u1 => p6540 h101 u0 u1)
    have v5086:= L2 F 235 251 (fun u0 u1 => p6559 h101 u0 u1)
    have v4668:= L3 F 235 237 253 (fun u0 u1 u2 => p6580 u0 u1 h120 u2)
    have v5003:= L3 F 205 235 237 (fun u0 u1 u2 => p6581 u0 u1 u2 h120)
    have v7520:= L3 F 173 235 237 (fun u0 u1 u2 => p6582 u0 u1 u2 h120)
    have v498:= L3 F 229 237 253 (fun u0 u1 u2 => p6594 u0 u1 h120 u2)
    have v126:= L3 F 205 237 253 (fun u0 u1 u2 => p6598 u0 u1 h120 u2)
    have v90:= L3 F 173 237 253 (fun u0 u1 u2 => p6599 u0 u1 h120 u2)
    have v360:= L3 F 109 237 253 (fun u0 u1 u2 => p6600 u0 u1 h120 u2)
    have v644:= L3 F 173 205 237 (fun u0 u1 u2 => p6601 u0 u1 u2 h120)
    have v867:= L3 F 109 205 237 (fun u0 u1 u2 => p6602 u0 u1 u2 h120)
    have v740:= L3 F 109 173 237 (fun u0 u1 u2 => p6603 u0 u1 u2 h120)
    have v434:= L3 F 113 233 237 (fun u0 u1 u2 => p6683 u0 u1 u2 h120)
    have v215:= L3 F 112 232 236 (fun u0 u1 u2 => p6700 u0 h88 h104 u1 u2 h120 h128)
    have v41:= L2 F 112 232 (fun u0 u1 => p6701 u0 h88 h104 u1 h119 h120 h128)
    have v48:= L2 F 112 236 (fun u0 u1 => p6702 u0 h88 h104 u1 h119 h120 h128)
    have v350:= L3 F 112 232 236 (fun u0 u1 u2 => p6703 u0 h88 h104 u1 u2 h119 h120)
    have v880:= L3 F 112 232 236 (fun u0 u1 u2 => p6705 u0 h104 u1 u2 h119 h120 h128)
    have v153:= L2 F 232 236 (fun u0 u1 => p6706 h88 h104 u0 u1 h119 h120 h128)
    have v3360:= L3 F 211 243 245 p6716
    have v2444:= L3 F 179 243 247 p6727
    have v1672:= L3 F 179 243 251 p6733
    have v3874:= L4 F 243 245 249 253 p6752
    have v687:= L4 F 181 243 245 249 p6755
    have v481:= L4 F 213 243 245 253 p6758
    have v4512:= L4 F 117 243 245 253 p6760
    have v537:= L4 F 181 213 243 245 p6764
    have v608:= L4 F 213 245 249 253 p6768
    have v232:= L4 F 181 245 249 253 p6769
    have v931:= L4 F 117 245 249 253 p6770
    have v1181:= L4 F 181 213 245 249 p6774
    have v645:= L4 F 117 213 245 249 p6775
    have v4060:= L4 F 117 181 245 249 p6776
    have v282:= L4 F 181 213 245 253 p6780
    have v814:= L4 F 117 213 245 253 p6781
    have v605:= L4 F 117 181 245 253 p6782
    have v1475:= L4 F 117 181 213 245 p6786
    have v433:= L3 F 243 247 249 (fun u0 u1 u2 => p6795 u0 u1 u2 h127)
    have v6353:= L4 F 183 243 247 249 p6798
    have v530:= L3 F 231 247 249 (fun u0 u1 u2 => p6800 u0 u1 u2 h127)
    have v412:= L3 F 183 247 249 (fun u0 u1 u2 => p6802 u0 u1 u2 h127)
    have v2453:= L4 F 183 231 247 249 p6805
    have v2891:= L3 F 183 243 247 (fun u0 u1 u2 => p6812 u0 u1 u2 h127)
    have v5997:= L3 F 119 243 247 (fun u0 u1 u2 => p6813 u0 u1 u2 h127)
    have v2893:= L3 F 183 231 247 (fun u0 u1 u2 => p6821 u0 u1 u2 h127)
    have v3216:= L3 F 119 231 247 (fun u0 u1 u2 => p6822 u0 u1 u2 h127)
    have v1278:= L3 F 119 183 247 (fun u0 u1 u2 => p6825 u0 u1 u2 h127)
    have v6494:= L6 F 118 182 230 242 247 248 (fun u0 u1 u2 u3 u4 u5 => p6832 u0 u1 h107 u2 u3 u4 u5)
    have v6689:= L4 F 121 233 247 249 p6849
    have v296:= L5 F 120 216 232 244 249 (fun u0 u1 u2 u3 u4 => p6873 u0 h92 u1 u2 u3 u4 h128)
    have v1063:= L5 F 120 216 232 246 249 (fun u0 u1 u2 u3 u4 => p6874 u0 h92 u1 u2 u3 u4 h128)
    have v8543:= L5 F 120 216 244 246 249 (fun u0 u1 u2 u3 u4 => p6876 u0 h92 u1 u2 u3 u4 h128)
    have v216:= L5 F 120 232 244 246 249 (fun u0 u1 u2 u3 u4 => p6877 u0 h92 u1 u2 u3 u4 h128)
    have v6902:= L5 F 216 232 244 246 249 (fun u0 u1 u2 u3 u4 => p6879 h92 u0 u1 u2 u3 u4 h128)
    have v1548:= L3 F 243 251 253 (fun u0 u1 u2 => p6880 u0 u1 u2 h127)
    have v841:= L3 F 235 251 253 (fun u0 u1 u2 => p6881 u0 u1 u2 h127)
    have v813:= L3 F 187 251 253 (fun u0 u1 u2 => p6883 u0 u1 u2 h127)
    have v5083:= L4 F 187 243 251 253 p6887
    have v3514:= L3 F 187 243 251 (fun u0 u1 u2 => p6897 u0 u1 u2 h127)
    have v3516:= L3 F 187 235 251 (fun u0 u1 u2 => p6900 u0 u1 u2 h127)
    have v240:= L6 F 124 188 220 236 244 253 (fun u0 u1 u2 u3 u4 u5 => p6958 u0 u1 u2 u3 u4 u5 h128)
    have v273:= L6 F 124 188 220 236 250 253 (fun u0 u1 u2 u3 u4 u5 => p6960 u0 u1 u2 u3 u4 u5 h128)
    have v185:= L6 F 124 188 220 244 250 253 (fun u0 u1 u2 u3 u4 u5 => p6961 u0 u1 u2 u3 u4 u5 h128)
    have v156:= L6 F 124 188 236 244 250 253 (fun u0 u1 u2 u3 u4 u5 => p6962 u0 u1 u2 u3 u4 u5 h128)
    have v555:= L6 F 124 220 236 244 250 253 (fun u0 u1 u2 u3 u4 u5 => p6963 u0 u1 u2 u3 u4 u5 h128)
    have v3600:= L3 F 191 247 251 (fun u0 u1 u2 => p6982 u0 u1 u2 h127)
    have v5095:= L2 F 191 251 (fun u0 u1 => p6987 u0 h111 u1 h127)
    have v967:= L2 F 191 247 (fun u0 u1 => p6993 u0 h111 u1 h127)
    have v1018:= L4 F 126 190 246 250 (fun u0 u1 u2 u3 => p7004 u0 u1 h119 u2 u3 h127 h128)
    have v6032:= L5 F 21 65 121 149 249 (fun u0 u1 u2 u3 u4 => p7629 u0 u1 u2 u3 h96 u4)
    have v6869:= L6 F 21 73 121 149 201 249 p7695
    have v5108:= L4 F 23 41 113 151 (fun u0 u1 u2 u3 => p8044 u0 u1 u2 u3 h84 h120)
    have v1188:= L4 F 25 41 65 153 (fun u0 u1 u2 u3 => p8693 u0 u1 u2 u3 h84 h96)
    have v244:= L4 F 25 41 113 153 (fun u0 u1 u2 u3 => p8710 u0 u1 u2 u3 h84 h120)
    have v7179:= L5 F 25 41 121 153 249 (fun u0 u1 u2 u3 u4 => p8713 u0 u1 u2 u3 h84 u4)
    have v6775:= L5 F 25 51 65 153 179 (fun u0 u1 u2 u3 u4 => p8819 u0 u1 u2 u3 u4 h96)
    have v6783:= L5 F 25 53 65 153 181 (fun u0 u1 u2 u3 u4 => p8848 u0 u1 u2 u3 u4 h96)
    have v8701:= L5 F 25 55 65 153 183 (fun u0 u1 u2 u3 u4 => p8876 u0 u1 u2 u3 u4 h96)
    have v459:= L5 F 25 61 113 153 189 (fun u0 u1 u2 u3 u4 => p8946 u0 u1 u2 u3 u4 h120)
    have v6270:= L5 F 25 65 73 153 201 (fun u0 u1 u2 u3 u4 => p8981 u0 u1 u2 u3 h96 u4)
    have v6827:= L5 F 25 65 85 153 213 (fun u0 u1 u2 u3 u4 => p8986 u0 u1 u2 u3 h96 u4)
    have v87:= L4 F 25 65 113 153 (fun u0 u1 u2 u3 => p8995 u0 u1 u2 u3 h96 h120)
    have v5817:= L5 F 25 65 121 153 249 (fun u0 u1 u2 u3 u4 => p8998 u0 u1 u2 u3 h96 u4)
    have v4484:= L5 F 25 65 125 153 253 (fun u0 u1 u2 u3 u4 => p9000 u0 u1 u2 u3 h96 u4)
    have v6065:= L6 F 25 69 121 153 197 249 p9021
    have v701:= L5 F 25 73 113 153 201 (fun u0 u1 u2 u3 u4 => p9061 u0 u1 u2 u3 u4 h120)
    have v1158:= L6 F 25 73 121 153 201 249 p9064
    have v778:= L5 F 25 113 121 153 249 (fun u0 u1 u2 u3 u4 => p9253 u0 u1 u2 u3 h120 u4)
    have v572:= L5 F 25 113 125 153 253 (fun u0 u1 u2 u3 u4 => p9255 u0 u1 u2 u3 h120 u4)
    have v1973:= L4 F 37 65 113 165 (fun u0 u1 u2 u3 => p9625 u0 u1 u2 u3 h96 h120)
    have v6897:= L6 F 37 73 121 165 201 249 p9694
    have v6894:= L6 F 39 73 121 167 201 249 p10289
    have v800:= L4 F 41 45 65 173 (fun u0 u1 u2 u3 => p10544 u0 u1 u2 h84 u3 h96)
    have v7768:= L4 F 41 51 65 179 (fun u0 u1 u2 u3 => p10605 u0 u1 u2 h84 u3 h96)
    have v635:= L4 F 41 53 65 181 (fun u0 u1 u2 u3 => p10634 u0 u1 u2 h84 u3 h96)
    have v3027:= L4 F 41 55 113 183 (fun u0 u1 u2 u3 => p10679 u0 u1 u2 h84 u3 h120)
    have v5222:= L5 F 41 61 77 189 205 (fun u0 u1 u2 u3 u4 => p10720 u0 u1 u2 h84 u3 u4)
    have v5342:= L4 F 41 61 113 189 (fun u0 u1 u2 u3 => p10732 u0 u1 u2 h84 u3 h120)
    have v604:= L4 F 41 65 73 201 (fun u0 u1 u2 u3 => p10767 u0 u1 u2 h84 h96 u3)
    have v42:= L3 F 41 65 113 (fun u0 u1 u2 => p10781 u0 u1 u2 h84 h96 h120)
    have v370:= L4 F 41 65 121 249 (fun u0 u1 u2 u3 => p10784 u0 u1 u2 h84 h96 u3)
    have v1296:= L4 F 41 65 125 253 (fun u0 u1 u2 u3 => p10786 u0 u1 u2 h84 h96 u3)
    have v443:= L4 F 41 73 113 201 (fun u0 u1 u2 u3 => p10847 u0 u1 u2 h84 u3 h120)
    have v1198:= L5 F 41 73 121 201 249 (fun u0 u1 u2 u3 u4 => p10850 u0 u1 u2 h84 u3 u4)
    have v6929:= L6 F 45 73 121 173 201 249 p11874
    have v4926:= L4 F 47 65 113 175 (fun u0 u1 u2 u3 => p12270 u0 u1 u2 u3 h96 h120)
    have v810:= L4 F 51 65 113 179 (fun u0 u1 u2 u3 => p12705 u0 u1 u2 u3 h96 h120)
    have v6864:= L6 F 51 73 121 179 201 249 p12774
    have v421:= L4 F 53 65 113 181 (fun u0 u1 u2 u3 => p13111 u0 u1 u2 u3 h96 h120)
    have v622:= L4 F 55 65 113 183 (fun u0 u1 u2 u3 => p13489 u0 u1 u2 u3 h96 h120)
    have v295:= L4 F 65 73 113 201 (fun u0 u1 u2 u3 => p14807 u0 u1 u2 h96 u3 h120)
    have v882:= L4 F 65 77 113 205 (fun u0 u1 u2 u3 => p14846 u0 u1 u2 h96 u3 h120)
    have v8317:= L4 F 65 93 113 221 (fun u0 u1 u2 u3 => p14939 u0 u1 u2 h96 u3 h120)
    have v2381:= L4 F 65 113 119 247 (fun u0 u1 u2 u3 => p14998 u0 u1 u2 h96 h120 u3)
    have v289:= L4 F 65 113 121 249 (fun u0 u1 u2 u3 => p14999 u0 u1 u2 h96 h120 u3)
    have v331:= L4 F 65 113 125 253 (fun u0 u1 u2 u3 => p15001 u0 u1 u2 h96 h120 u3)
    have v5027:= L5 F 73 113 121 201 249 (fun u0 u1 u2 u3 u4 => p15693 u0 u1 u2 u3 h120 u4)
    have v7467:= L2 F 11 19 p17051
    have v1090:= L3 F 11 24 152 p17055
    have v4635:= L2 F 11 35 p17057
    have v446:= L3 F 11 44 172 p17063
    have v44:= L3 F 11 46 174 p17065
    have v863:= L3 F 11 52 180 p17067
    have v663:= L3 F 11 54 182 p17069
    have v1386:= L3 F 11 72 200 p17077
    have v83:= L3 F 11 76 204 p17079
    have v5436:= L3 F 11 84 212 p17083
    have v851:= L2 F 11 86 (fun u0 u1 => p17085 u0 u1 h107)
    have v141:= L3 F 11 120 248 p17091
    have v8822:= L3 F 11 124 252 p17093
    have v1089:= L3 F 19 24 152 p17120
    have v4636:= L2 F 19 35 p17122
    have v445:= L3 F 19 44 172 p17128
    have v45:= L3 F 19 46 174 p17130
    have v862:= L3 F 19 52 180 p17132
    have v664:= L3 F 19 54 182 p17134
    have v1388:= L3 F 19 72 200 p17142
    have v93:= L3 F 19 76 204 p17144
    have v4876:= L3 F 19 84 212 p17148
    have v850:= L2 F 19 86 (fun u0 u1 => p17150 u0 u1 h107)
    have v142:= L3 F 19 120 248 p17156
    have v8826:= L3 F 19 124 252 p17158
    have v514:= L3 F 24 35 152 p17162
    have v251:= L4 F 24 44 152 172 p17165
    have v71:= L4 F 24 46 152 174 p17166
    have v253:= L4 F 24 52 152 180 p17167
    have v267:= L4 F 24 54 152 182 p17168
    have v515:= L3 F 24 67 152 p17170
    have v148:= L4 F 24 72 152 200 p17172
    have v65:= L4 F 24 76 152 204 p17173
    have v159:= L4 F 24 84 152 212 p17175
    have v17:= L3 F 24 86 152 (fun u0 u1 u2 => p17176 u0 u1 u2 h107)
    have v70:= L4 F 24 120 152 248 p17179
    have v110:= L4 F 24 124 152 252 p17180
    have v380:= L3 F 35 44 172 p17184
    have v615:= L3 F 35 46 174 p17186
    have v838:= L3 F 35 52 180 p17188
    have v526:= L3 F 35 54 182 p17190
    have v529:= L3 F 35 72 200 p17198
    have v483:= L3 F 35 76 204 p17200
    have v468:= L3 F 35 84 212 p17204
    have v848:= L2 F 35 86 (fun u0 u1 => p17206 u0 u1 h107)
    have v51:= L3 F 35 120 248 p17212
    have v8824:= L3 F 35 124 252 p17214
    have v128:= L4 F 44 46 172 174 p17235
    have v859:= L4 F 44 52 172 180 p17236
    have v160:= L4 F 44 54 172 182 p17237
    have v381:= L3 F 44 67 172 p17239
    have v171:= L4 F 44 72 172 200 p17241
    have v117:= L4 F 44 76 172 204 p17242
    have v307:= L4 F 44 84 172 212 p17244
    have v147:= L3 F 44 86 172 (fun u0 u1 u2 => p17245 u0 u1 u2 h107)
    have v72:= L4 F 44 120 172 248 p17248
    have v308:= L4 F 44 124 172 252 p17249
    have v58:= L4 F 46 52 174 180 p17251
    have v129:= L4 F 46 54 174 182 p17252
    have v614:= L3 F 46 67 174 p17254
    have v21:= L4 F 46 72 174 200 p17256
    have v68:= L4 F 46 76 174 204 p17257
    have v23:= L4 F 46 84 174 212 p17259
    have v163:= L3 F 46 86 174 (fun u0 u1 u2 => p17260 u0 u1 u2 h107)
    have v250:= L4 F 46 120 174 248 p17263
    have v67:= L4 F 46 124 174 252 p17264
    have v195:= L4 F 52 54 180 182 p17266
    have v839:= L3 F 52 67 180 p17268
    have v118:= L4 F 52 72 180 200 p17270
    have v164:= L4 F 52 76 180 204 p17271
    have v410:= L4 F 52 84 180 212 p17273
    have v99:= L3 F 52 86 180 (fun u0 u1 u2 => p17274 u0 u1 u2 h107)
    have v145:= L4 F 52 120 180 248 p17277
    have v665:= L4 F 52 124 180 252 p17278
    have v661:= L3 F 54 67 182 p17281
    have v62:= L4 F 54 72 182 200 p17283
    have v73:= L4 F 54 76 182 204 p17284
    have v264:= L4 F 54 84 182 212 p17286
    have v256:= L3 F 54 86 182 (fun u0 u1 u2 => p17287 u0 u1 u2 h107)
    have v106:= L4 F 54 120 182 248 p17290
    have v102:= L4 F 54 124 182 252 p17291
    have v528:= L3 F 67 72 200 p17305
    have v485:= L3 F 67 76 204 p17307
    have v469:= L3 F 67 84 212 p17311
    have v602:= L2 F 67 86 (fun u0 u1 => p17313 u0 u1 h107)
    have v57:= L3 F 67 120 248 p17319
    have v8820:= L3 F 67 124 252 p17321
    have v103:= L4 F 72 76 200 204 p17325
    have v291:= L4 F 72 84 200 212 p17327
    have v27:= L3 F 72 86 200 (fun u0 u1 u2 => p17328 u0 u1 u2 h107)
    have v26:= L4 F 72 120 200 248 p17331
    have v217:= L4 F 72 124 200 252 p17332
    have v179:= L4 F 76 84 204 212 p17335
    have v47:= L3 F 76 86 204 (fun u0 u1 u2 => p17336 u0 u1 u2 h107)
    have v22:= L4 F 76 120 204 248 p17339
    have v175:= L4 F 76 124 204 252 p17340
    have v39:= L3 F 84 86 212 (fun u0 u1 u2 => p17349 u0 u1 u2 h107)
    have v150:= L4 F 84 120 212 248 p17352
    have v249:= L4 F 84 124 212 252 p17353
    have v363:= L3 F 86 120 248 (fun u0 u1 u2 => p17357 u0 u1 h107 u2)
    have v49:= L3 F 86 124 252 (fun u0 u1 u2 => p17358 u0 u1 h107 u2)
    have v137:= L4 F 120 124 248 252 p17367
    have v7000:= L2 F 4 516 (fun u0 u1 => p18043 u0 h66 u1)
    have v7001:= L2 F 517 1322 p18045
    have v7007:= L2 F 1323 1342 p18065
    have v1245:= L2 F 10 522 (fun u0 u1 => p18085 u0 h69 u1)
    have v7008:= L2 F 1343 1362 p18086
    have v7009:= L2 F 523 1362 p18087
    have v7010:= L3 F 523 1343 1364 p18089
    have v7002:= L2 F 1363 1382 p18107
    have v7011:= L2 F 1365 1384 p18109
    have v576:= L2 F 18 530 (fun u0 u1 => p18127 u0 h73 u1)
    have v1057:= L2 F 1385 1404 p18130
    have v7003:= L3 F 531 1383 1404 p18131
    have v1200:= L3 F 531 1385 1406 p18133
    have v1241:= L3 F 24 152 536 p18148
    have v1201:= L2 F 1405 1424 p18151
    have v7062:= L2 F 1407 1426 p18153
    have v7187:= L3 F 537 1405 1426 p18154
    have v7063:= L3 F 537 1407 1428 p18156
    have v432:= L3 F 28 156 540 p18169
    have v7065:= L2 F 1425 1444 p18172
    have v96:= L2 F 1427 1446 p18174
    have v7066:= L3 F 541 1425 1446 p18175
    have v1202:= L2 F 1429 1448 p18176
    have v1205:= L3 F 541 1427 1448 p18177
    have v1206:= L3 F 541 1429 1450 p18179
    have v462:= L2 F 30 542 (fun u0 u1 => p18190 u0 h79 u1)
    have v7014:= L2 F 1445 1464 p18193
    have v1207:= L2 F 1447 1466 p18195
    have v7070:= L3 F 543 1445 1466 p18196
    have v1203:= L2 F 1449 1468 p18197
    have v7193:= L3 F 543 1447 1468 p18198
    have v7067:= L2 F 1451 1470 p18199
    have v1204:= L3 F 543 1449 1470 p18200
    have v7068:= L3 F 543 1451 1472 p18202
    have v392:= L2 F 34 546 (fun u0 u1 => p18211 u0 h81 u1)
    have v7069:= L2 F 1467 1486 p18216
    have v7015:= L3 F 547 1465 1486 p18217
    have v1208:= L3 F 547 1467 1488 p18219
    have v7071:= L3 F 547 1469 1490 p18221
    have v7073:= L3 F 547 1471 1492 p18223
    have v7075:= L3 F 547 1473 1494 p18225
    have v1209:= L2 F 1487 1506 p18237
    have v1210:= L2 F 1489 1508 p18239
    have v7072:= L2 F 1491 1510 p18241
    have v7074:= L2 F 1493 1512 p18243
    have v7076:= L2 F 1495 1514 p18245
    have v573:= L3 F 44 172 556 p18253
    have v7077:= L2 F 1507 1526 p18258
    have v7079:= L2 F 1509 1528 p18260
    have v7078:= L3 F 557 1507 1528 p18261
    have v76:= L2 F 1511 1530 p18262
    have v7080:= L3 F 557 1509 1530 p18263
    have v1211:= L2 F 1513 1532 p18264
    have v7082:= L3 F 557 1511 1532 p18265
    have v7083:= L2 F 1515 1534 p18266
    have v7084:= L3 F 557 1513 1534 p18267
    have v777:= L3 F 46 174 558 p18274
    have v7085:= L2 F 1527 1546 p18279
    have v1214:= L2 F 1529 1548 p18281
    have v1215:= L2 F 1531 1550 p18283
    have v7090:= L3 F 559 1529 1550 p18284
    have v1212:= L2 F 1533 1552 p18285
    have v7208:= L3 F 559 1531 1552 p18286
    have v1213:= L2 F 1535 1554 p18287
    have v7081:= L3 F 559 1533 1554 p18288
    have v776:= L3 F 52 180 564 p18295
    have v7086:= L2 F 1547 1566 p18300
    have v7087:= L2 F 1549 1568 p18302
    have v1216:= L2 F 1551 1570 p18304
    have v7088:= L3 F 565 1549 1570 p18305
    have v97:= L2 F 1553 1572 p18306
    have v7089:= L3 F 565 1551 1572 p18307
    have v7091:= L2 F 1555 1574 p18308
    have v7092:= L3 F 565 1553 1574 p18309
    have v575:= L3 F 54 182 566 p18316
    have v7093:= L2 F 1567 1586 p18321
    have v1050:= L2 F 1569 1588 p18323
    have v1218:= L2 F 1571 1590 p18325
    have v7097:= L3 F 567 1569 1590 p18326
    have v1220:= L2 F 1573 1592 p18327
    have v1223:= L3 F 567 1571 1592 p18328
    have v1217:= L2 F 1575 1594 p18329
    have v7212:= L3 F 567 1573 1594 p18330
    have v388:= L3 F 58 186 570 p18337
    have v7095:= L2 F 1589 1608 p18344
    have v7094:= L3 F 571 1587 1608 p18345
    have v7096:= L2 F 1591 1610 p18346
    have v4403:= L3 F 571 1589 1610 p18347
    have v1221:= L2 F 1593 1612 p18348
    have v1219:= L3 F 571 1591 1612 p18349
    have v531:= L2 F 1595 1614 p18350
    have v1222:= L3 F 571 1593 1614 p18351
    have v7098:= L2 F 1609 1628 p18365
    have v7100:= L2 F 1611 1630 p18367
    have v7102:= L2 F 1613 1632 p18369
    have v1224:= L2 F 1615 1634 p18371
    have v574:= L2 F 66 578 (fun u0 u1 => p18379 u0 h97 u1)
    have v7099:= L3 F 579 1629 1650 p18389
    have v7101:= L3 F 579 1631 1652 p18391
    have v7105:= L2 F 1635 1654 p18392
    have v7103:= L3 F 579 1633 1654 p18393
    have v4389:= L3 F 579 1635 1656 p18395
    have v1234:= L3 F 72 200 584 p18400
    have v7106:= L2 F 1651 1670 p18409
    have v593:= L2 F 1653 1672 p18411
    have v1225:= L2 F 1655 1674 p18413
    have v7110:= L3 F 585 1653 1674 p18414
    have v4370:= L2 F 1657 1676 p18415
    have v4396:= L3 F 585 1655 1676 p18416
    have v1235:= L3 F 76 204 588 p18421
    have v7107:= L2 F 1671 1690 p18430
    have v817:= L2 F 1673 1692 p18432
    have v1226:= L2 F 1675 1694 p18434
    have v7108:= L3 F 589 1673 1694 p18435
    have v4369:= L2 F 1677 1696 p18436
    have v4395:= L3 F 589 1675 1696 p18437
    have v7111:= L2 F 1691 1710 p18451
    have v592:= L2 F 1693 1712 p18453
    have v1227:= L2 F 1695 1714 p18455
    have v4367:= L2 F 1697 1716 p18457
    have v1237:= L3 F 84 212 596 p18463
    have v7112:= L2 F 1711 1730 p18472
    have v815:= L2 F 1713 1732 p18474
    have v7115:= L2 F 1715 1734 p18476
    have v7114:= L3 F 597 1713 1734 p18477
    have v4366:= L2 F 1717 1736 p18478
    have v4393:= L3 F 597 1715 1736 p18479
    have v1238:= L2 F 86 598 (fun u0 u1 => p18484 u0 h107 u1)
    have v7117:= L2 F 1731 1750 p18493
    have v591:= L2 F 1733 1752 p18495
    have v1228:= L2 F 1735 1754 p18497
    have v7122:= L3 F 599 1733 1754 p18498
    have v4365:= L2 F 1737 1756 p18499
    have v4392:= L3 F 599 1735 1756 p18500
    have v398:= L2 F 90 602 (fun u0 u1 => p18505 u0 h109 u1)
    have v7119:= L2 F 1753 1772 p18516
    have v7118:= L3 F 603 1751 1772 p18517
    have v7121:= L2 F 1755 1774 p18518
    have v816:= L3 F 603 1753 1774 p18519
    have v4364:= L2 F 1757 1776 p18520
    have v4388:= L3 F 603 1755 1776 p18521
    have v1230:= L2 F 1773 1792 p18537
    have v38:= L2 F 1775 1794 p18539
    have v4362:= L2 F 1777 1796 p18541
    have v387:= L3 F 100 228 612 p18547
    have v7124:= L2 F 1793 1812 p18558
    have v390:= L2 F 1795 1814 p18560
    have v7125:= L3 F 613 1793 1814 p18561
    have v1040:= L2 F 1797 1816 p18562
    have v1195:= L3 F 613 1795 1816 p18563
    have v4272:= L3 F 613 1797 1818 p18565
    have v246:= L3 F 102 230 614 p18568
    have v7129:= L2 F 1815 1834 p18581
    have v7128:= L3 F 615 1813 1834 p18582
    have v721:= L2 F 1817 1836 p18583
    have v731:= L3 F 615 1815 1836 p18584
    have v718:= L2 F 1819 1838 p18585
    have v553:= L3 F 615 1817 1838 p18586
    have v1034:= L2 F 615 1819 (fun u0 u1 => p18588 u0 u1 h920)
    have v270:= L3 F 106 234 618 p18589
    have v1232:= L2 F 1837 1856 p18604
    have v1231:= L3 F 619 1835 1856 p18605
    have v548:= L2 F 1839 1858 p18606
    have v452:= L3 F 619 1837 1858 p18607
    have v551:= L2 F 619 1839 (fun u0 u1 => p18609 u0 u1 h930)
    have v7131:= L2 F 1857 1876 p18625
    have v383:= L2 F 1859 1878 p18627
    have v337:= L3 F 114 242 626 p18631
    have v7134:= L2 F 1879 1898 p18648
    have v7132:= L3 F 627 1877 1898 p18649
    have v450:= L2 F 627 1879 (fun u0 u1 => p18651 u0 u1 h950)
    have v7016:= L3 F 120 248 632 p18652
    have v7137:= L2 F 1899 1918 p18669
    have v7017:= L2 F 633 1899 (fun u0 u1 => p18672 u0 u1 h960)
    have v7004:= L3 F 124 252 636 p18673
    have v7005:= L2 F 637 1919 (fun u0 u1 => p18693 u0 u1 h970)
    have v239:= R v85 v1 16
    have v1144:= R v100 v107 58
    have v909:= R v587 v1023 98
    have v367:= R v262 v254 74
    have v312:= R v7 v203 94
    have v982:= R v33 (R v168 (R v280 v271 106) 108) 74
    have v290:= R v14 v5 116
    have v826:= R v823 v254 74
    have v140:= R v14 v4 116
    have v144:= R v182 v255 95
    have v136:= R (R v174 v841 117) v1548 121
    have v887:= R v14 v75 116
    have v155:= R v14 v0 116
    have v890:= R v359 v318 95
    have v423:= R v79 v157 82
    have v323:= R (R v238 v498 114) v90 86
    have v109:= R v213 (R v132 v977 98) 108
    have v56:= R v13 v157 82
    have v278:= R v84 v733 93
    have v194:= R v14 v214 83
    have v449:= R v192 (R v287 v326 170) 176
    have v1016:= R v359 v214 83
    have v1108:= R (R v555 v126 118) v567 110
    have v802:= R v231 v1064 54
    have v680:= R (R v296 v138 108) v1181 122
    have v738:= R v170 v166 59
    have v317:= R v738 v135 28
    have v562:= R (R v287 v98 46) v116 58
    have v1122:= R v13 v89 116
    have v199:= R v1122 v648 82
    have v943:= R v86 (R v134 v988 154) 140
    have v225:= R v48 v126 118
    have v428:= R v432 (R v462 (R v1205 v1204 724) 271) 270
    have v589:= R v231 v169 46
    have v335:= R v182 (R v7 v1337 94) 95
    have v621:= R v84 v813 93
    have v565:= R v29 v600 34
    have v272:= R v192 v193 46
    have v322:= R (R (R (R v179 v732 38) v8242 102) v8244 42) v853 106
    have v1178:= R (R v100 v605 58) v232 124
    have v523:= R (R v408 v116 58) v98 46
    have v497:= R (R v84 v494 78) v1762 93
    have v675:= R v29 (R v231 v311 166) 164
    have v714:= R v29 v115 164
    have v1119:= R v100 v116 58
    have v980:= R v33 v271 74
    have v104:= R v168 v980 108
    have v694:= R v238 v4083 18
    have v547:= R v84 v4136 78
    have v348:= R v547 v1031 93
    have v406:= R v41 v4 116
    have v534:= R v48 v90 118
    have v1033:= R v246 (R v383 (R (R v337 v450 313) v451 121) 939) 115
    have v368:= R v14 v686 83
    have v1036:= R (R v718 (R v270 v551 309) 919) (R (R (R v718 (R (R v548 v1033 929) v1034 307) 919) v550 51) v720 57) 53
    have v1037:= R v337 (R v246 (R (R v553 (R v548 v383 929) 919) v450 939) 307) 313
    have v161:= R v7 v261 94
    have v911:= R v100 v338 58
    have v401:= R (R v276 v281 11) v1 16
    have v1187:= R v555 (R v273 v4342 94) 122
    have v1045:= R v4362 (R v1040 (R (R (R v1040 (R (R v387 (R (R (R (R (R v270 (R (R v1037 v384 115) v374 121) 117) (R v721 (R (R v452 (R v1033 v553 307) 929) v551 919) 918) 309) v722 51) v723 53) v724 57) 50) v4272 306) 908) (R v718 (R v548 (R v383 (R (R (R (R v1036 (R v246 v384 115) 117) v1034 307) (R (R v1036 (R v337 v374 121) 117) v552 57) 51) v450 313) 939) 929) 919) 909) (R (R (R (R v721 (R (R (R (R v270 (R (R v452 (R (R v383 (R v246 (R (R v337 v552 57) v450 313) 51) 939) v553 307) 929) v551 919) 309) v554 117) v385 115) v386 121) 918) (R (R v1037 v720 57) v550 51) 53) v385 115) v386 121) 114) 908) 898
    have v1046:= R v4364 v1045 888
    have v1047:= R v4365 v1046 878
    have v1048:= R v4367 (R v4366 v1047 868) 858
    have v1049:= R v4369 v1048 848
    have v1229:= R v4388 v1045 888
    have v313:= R v388 (R v1050 v4403 794) 285
    have v607:= R (R (R v256 v4424 43) v4426 91) v4428 27
    have v1058:= R v383 v450 939
    have v856:= R v278 v347 78
    have v681:= R v54 v237 18
    have v832:= R v408 (R v134 v2056 154) 190
    have v119:= R v7 v24 94
    have v918:= R (R v359 v973 83) v5088 95
    have v669:= R (R v5466 v203 94) v157 82
    have v269:= R (R v100 v178 28) v107 58
    have v818:= R v593 (R v398 (R v817 (R (R v592 (R v815 v591 866) 856) v816 876) 846) 301) 836
    have v1112:= R v54 v417 54
    have v637:= R v280 v6579 10
    have v597:= R v401 v504 28
    have v1194:= R v7002 v7003 691
    have v1199:= R (R v7000 v7001 258) v7007 661
    have v1233:= R v1195 v721 908
    have v1196:= R v1195 v553 908
    have v43:= R v7016 v7017 316
    have v319:= R v1201 v7065 712
    have v187:= R v1210 v7079 754
    have v172:= R v1211 v1212 766
    have v204:= R v1214 v7087 774
    have v69:= R v1215 v1216 775
    have v677:= R v7091 v1217 787
    have v620:= R v1050 v7095 794
    have v191:= R v1218 v7096 795
    have v173:= R v1220 v1221 796
    have v618:= R v7106 v7107 835
    have v257:= R v593 v817 836
    have v125:= R v1225 v1226 837
    have v617:= R v7111 v7112 855
    have v316:= R v592 v815 856
    have v113:= R v1227 v7115 857
    have v872:= R v591 v7119 876
    have v372:= R v1228 v7121 877
    have v245:= R v383 v7134 939
    have v1107:= R v7137 (R v7004 v7005 318) 959
    have v945:= R v1234 (R v4396 v1049 838) 292
    have v667:= R v1234 (R v7110 v1226 837) 292
    have v831:= R v1235 (R v1225 (R v4395 v1048 848) 837) 294
    have v830:= R v1235 (R v593 v7108 836) 294
    have v795:= R v1237 (R v1227 (R v4393 v1047 868) 857) 298
    have v1290:= R v1237 (R v592 v7114 856) 298
    have v210:= R v398 (R v1228 v1229 877) 301
    have v616:= R v398 (R v7117 v7118 875) 301
    have v702:= R v398 (R v591 v816 876) 301
    have v847:= R v398 (R v1238 (R v7122 v1229 877) 299) 301
    have v444:= R v573 (R v1210 v7080 754) 278
    have v559:= R v573 (R v7082 v1212 766) 278
    have v820:= R v776 (R v1215 v7089 775) 282
    have v299:= R v388 (R v1218 v1219 795) 285
    have v678:= R v388 (R v1220 v1222 796) 285
    have v334:= R v574 (R v1224 (R v4389 (R v4370 v1049 838) 828) 817) 289
    have v619:= R v574 (R v7098 v7099 814) 289
    have v111:= R v574 (R v7100 v7101 815) 289
    have v78:= R v574 (R v7102 v7103 816) 289
    have v92:= R v1241 v7187 268
    have v706:= R v432 (R v1201 v7066 712) 270
    have v403:= R v432 (R v1205 v1203 724) 270
    have v120:= R v462 v7193 271
    have v674:= R v462 (R v1202 v1204 724) 271
    have v188:= R v392 (R v1207 v1208 733) 273
    have v40:= R v392 (R v7071 v7072 745) 273
    have v133:= R v392 (R v7073 v7074 746) 273
    have v411:= R v392 (R v462 (R v7070 v1208 733) 271) 273
    have v613:= R v777 v7208 279
    have v1094:= R v575 v7212 283
    have v993:= R v575 (R v1223 v1221 796) 283
    have v1093:= R v575 (R v388 (R v1223 v1222 796) 285) 283
    have v376:= R v387 (R v1230 v7125 896) 306
    have v1066:= R v387 (R v1233 v1232 918) 306
    have v688:= R v246 (R v731 v1232 918) 307
    have v676:= R v246 (R v387 (R v1196 v548 919) 306) 307
    have v1067:= R v270 (R v7129 v1231 917) 309
    have v735:= R v270 (R v387 (R v1233 v452 918) 306) 309
    have v709:= R v270 (R v246 (R v731 v452 918) 307) 309
    have v953:= R v270 (R v246 (R v387 (R v1196 v551 919) 306) 307) 309
    have v952:= R v337 v1058 313
    have v389:= R v337 (R v7131 v7132 938) 313
    have v15:= R v1245 (R v1199 (R v7010 v7011 682) 671) 261
    have v6:= R v576 (R v1200 v7062 703) 265
    have v63:= R v576 (R v1245 (R v7009 v1194 681) 261) 265
    have v1087:= R v576 (R v1241 (R v1200 v7063 703) 268) 265
    have v394:= R v275 v7292 130
    have v917:= R v275 v7295 130
    have v123:= R v275 v7297 130
    have v501:= R v275 v7304 130
    have v1004:= R v7317 v7318 136
    have v518:= R v88 v255 95
    have v902:= R v296 v608 122
    have v505:= R v902 v158 108
    have v413:= R v911 v209 28
    have v478:= R v367 v228 108
    have v683:= R v76 v69 765
    have v950:= R v683 v299 785
    have v730:= R v168 v124 75
    have v978:= R v111 v818 826
    have v522:= R v191 v978 805
    have v869:= R v40 v683 755
    have v366:= R v96 (R v403 (R v120 v288 15) 14) 723
    have v929:= R v96 (R (R (R (R (R (R (R (R (R v428 (R v120 (R (R v40 (R v76 (R v69 v522 785) 765) 755) v229 45) 734) 14) v133 735) v172 756) v97 776) v173 786) v78 806) v125 827) v113 847) v372 867) 723
    have v739:= R v706 v120 723
    have v871:= R v113 v210 867
    have v1065:= R v389 v720 57
    have v1192:= R v709 v374 117
    have v1071:= R (R v390 (R v676 (R v688 (R (R (R v389 v1192 121) v724 57) v723 53) 928) 50) 907) v245 929
    have v25:= R v14 v30 83
    have v1138:= R (R v170 v77 28) v166 59
    have v1022:= R (R (R (R v170 (R v276 v241 140) 188) v281 11) v166 59) v77 28
    have v487:= R v15 v6 692
    have v596:= R v595 v281 11
    have v641:= R (R (R v596 v77 28) v227 4) v189 16
    have v1035:= R v125 v113 847
    have v955:= R v120 (R v40 v76 755) 734
    have v80:= R v96 (R (R v929 (R (R v929 (R (R (R v403 v869 734) v522 785) v288 14) 15) v112 45) 15) (R v188 (R (R (R v187 (R (R v204 (R (R (R v120 (R (R (R v313 v978 805) v205 29) v112 45) 15) v40 734) v76 755) 784) v69 765) 764) (R (R (R (R (R (R v191 (R v299 (R v111 (R v818 v226 45) 826) 29) 805) v78 806) v125 827) v113 847) v372 867) v130 93) 785) v130 93) 744) 78) 723
    have v944:= R v210 v112 45
    have v404:= R v428 v944 15
    have v405:= R v192 v98 46
    have v829:= R v76 (R (R v69 v191 785) v111 805) 765
    have v946:= R (R v120 (R (R v40 (R v829 v667 826) 755) v113 847) 734) v210 867
    have v628:= R (R v174 v530 115) v433 121
    have v82:= R v15 v2 2
    have v1055:= R (R v174 v2891 121) v2893 115
    have v220:= R v15 v34 2
    have v149:= R (R v29 v2952 4) v242 34
    have v868:= R v97 (R (R v173 (R v78 v125 827) 806) v113 847) 786
    have v1088:= R (R (R (R (R (R (R (R (R v1202 v1203 724) (R v674 (R v40 (R v950 v205 29) 755) 15) 734) v133 735) v172 756) v97 776) v173 786) (R v78 (R v125 (R v113 (R v210 (R (R (R v674 (R (R v133 (R v172 v97 776) 756) v678 786) 735) v226 29) v112 15) 45) 867) 847) 827) 806) v334 807) (R (R (R (R (R (R (R (R (R v432 (R v1206 v7067 725) 270) (R (R v462 (R v432 (R v1206 v7068 725) 270) 271) (R v133 (R (R v172 (R v868 v210 867) 776) v112 45) 756) 15) 735) v130 78) (R v392 (R v7075 v7076 747) 273) 736) (R v7083 v1213 767) 757) v677 777) v531 797) v334 807) (R (R (R (R (R (R (R (R (R (R v674 v133 735) v172 756) v97 776) v173 786) v78 806) v125 827) v113 847) v210 867) v288 15) v229 45) 14) 93
    have v502:= R v13 v5 116
    have v834:= R v96 (R (R (R v955 v69 765) v191 785) v288 15) 723
    have v947:= R (R v73 v144 91) v166 27
    have v912:= R v7 (R (R v84 v435 78) v335 93) 94
    have v584:= R v590 v598 34
    have v827:= R v830 v871 847
    have v858:= R v29 v35 34
    have v439:= R v15 v858 2
    have v489:= R v29 v501 164
    have v131:= R v294 v753 78
    have v828:= R v111 v827 826
    have v94:= R (R (R (R (R (R (R (R (R (R (R (R (R (R (R v96 (R (R (R v96 (R v120 (R v40 (R v683 (R (R (R (R v191 (R v299 (R v111 (R v827 v226 45) 826) 29) 805) v78 806) v831 827) v485 33) 785) 755) 734) 723) v483 17) (R v188 (R (R (R v187 (R v204 (R v313 v828 805) 784) 764) v205 29) v112 45) 744) 15) 723) v483 17) v485 33) (R (R (R v403 (R (R v40 (R v829 v830 826) 755) v113 847) 734) v404 867) v130 78) 93) v133 735) v172 756) v97 776) v173 786) v78 806) v831 827) v485 33) v483 17) (R (R v834 v828 805) v229 45) 14) v483 17) v485 33
    have v1024:= R v286 v607 75
    have v165:= R (R v182 v207 32) (R (R v68 v318 87) v223 23) 95
    have v907:= R v41 (R (R (R v68 v194 87) v324 23) v477 20) 56
    have v424:= R v907 v4 116
    have v914:= R v239 v10 176
    have v642:= R (R v68 (R v194 v353 20) 87) v127 23
    have v330:= R (R v73 (R (R v68 v918 87) v127 23) 91) (R v642 (R (R (R (R (R v22 (R (R (R (R (R (R v103 (R v47 (R v641 (R v15 v149 2) 10) 43) 36) v6 692) v94 713) v93 9) v83 5) v914 164) 60) v424 124) v5 100) v0 52) (R v239 v16 176) 140) 116) 27
    have v936:= R v164 v312 90
    have v979:= R (R v13 v521 20) v0 116
    have v283:= R v182 v318 95
    have v939:= R v155 v30 83
    have v517:= R v85 v37 176
    have v1169:= R v29 v202 34
    have v1043:= R (R (R (R v134 v1169 18) v115 164) v354 154) v227 4
    have v690:= R (R v68 (R (R v117 (R (R (R v175 (R (R v103 (R (R v22 (R (R (R (R (R v15 (R (R (R (R (R (R v15 (R (R (R (R (R v117 (R v13 (R v14 (R (R (R (R v164 (R (R v47 (R v22 (R (R v73 (R (R (R v641 (R (R v672 (R v182 v2832 95) 31) v2835 155) 140) v281 11) v947 59) 27) v178 28) 60) 43) v31 10) 26) v30 91) v415 19) v157 90) 83) 82) 86) v165 22) v424 124) v330 32) v333 20) 2) v6 692) v94 713) v93 9) v83 5) (R (R (R v7 v330 32) (R (R (R v164 (R (R (R (R v269 v1043 188) v107 58) v31 10) v178 28) 26) v746 30) v203 90) 94) v0 52) 116) 2) v83 5) v6 692) v94 713) v93 9) 60) v424 124) 36) (R (R (R (R (R (R v117 (R v936 (R (R (R v22 (R (R v117 (R (R (R (R (R (R (R (R v15 (R (R v86 (R (R v41 (R (R (R v175 v161 126) v269 62) v0 52) 116) v241 188) 140) v31 10) 2) v178 28) v83 5) v6 692) v94 713) v93 9) v227 4) v189 16) 86) v165 22) 60) v424 124) v330 32) 26) 86) v165 22) v330 32) (R (R v68 v283 87) v324 23) 56) v330 32) (R (R (R v22 (R (R v117 (R (R (R (R (R (R (R v47 (R v179 (R (R (R v68 (R (R v502 (R v290 (R (R (R v15 (R (R (R (R v132 (R v73 (R (R v641 v394 140) v35 34) 27) 36) v81 10) v30 91) v584 98) 2) v671 114) v409 18) 83) 82) v333 20) 23) (R v286 v214 83) 87) v5 116) 42) 43) v228 106) v83 5) v6 692) v94 713) v93 9) v227 4) 86) v165 22) 60) v424 124) v2829 75) 76) 100) 62) v161 126) v330 32) 86) v165 22) 23) (R v283 v330 32) 87
    have v603:= R (R v194 v521 20) v0 116
    have v976:= R (R v73 (R (R (R v283 (R v359 v127 23) 32) v973 83) v3199 95) 91) (R v47 (R (R v283 (R v22 (R (R v317 v517 188) v189 16) 60) 32) v603 52) 43) 27
    have v975:= R v79 (R v7 v436 94) 82
    have v693:= R v47 (R (R (R v117 (R (R v68 (R (R v975 v333 20) v127 32) 23) v976 87) 86) v165 22) (R (R v117 (R (R v68 (R (R (R v65 (R (R v175 (R v22 (R (R (R v33 (R (R v179 (R (R (R v405 v189 16) (R (R v397 (R v437 (R v979 (R (R (R v73 (R v164 v198 26) 27) v157 90) (R v939 v521 20) 91) 82) 28) 52) v37 188) 176) v116 58) 42) v271 106) 74) v3 75) v947 59) 60) 62) v161 126) 76) v690 12) v127 32) 23) v976 87) 86) v165 22) 83) 43
    have v983:= R v33 (R v7 v435 94) 74
    have v728:= R v693 (R (R (R (R (R (R v65 (R v693 (R (R v103 (R (R v179 (R (R (R (R (R v439 (R (R (R v117 (R (R (R v175 v405 62) v161 126) v189 16) 86) v165 22) v10 176) 164) (R (R v65 (R v693 (R (R v179 (R (R v117 (R (R (R (R (R (R (R v979 (R v155 (R v68 (R (R (R (R v15 (R v164 (R (R v982 v983 78) v61 10) 26) 2) v127 32) v3 75) v157 90) 23) 83) 82) v603 87) v521 20) v83 5) v6 692) v94 713) v93 9) 86) v165 22) 42) v158 106) 124) 76) v690 12) 52) v6 692) v94 713) v93 9) 42) v158 106) 36) v46 100) 124) 76) v690 12) v227 4) v83 5) v642 32) v4 116) 124
    have v729:= R (R v68 (R (R v73 v918 91) (R (R (R v65 (R v642 (R (R v22 (R (R (R v47 v1022 43) v227 4) v0 52) 60) v4 124) 116) 12) v189 16) (R (R v85 (R (R v68 (R (R v194 (R (R (R (R (R v286 (R v22 (R (R v47 (R v73 v317 27) 43) v124 91) 60) 75) v214 83) v37 188) v603 52) v4 124) 116) v353 20) 87) v127 23) 176) v189 16) 76) 27) 87) v127 23
    have v492:= R v273 (R v156 v4218 122) 110
    have v329:= R v423 v30 83
    have v1044:= R (R v1043 (R v7 v746 94) 30) v107 58
    have v741:= R (R v13 v59 20) v599 116
    have v1032:= R v280 v647 78
    have v933:= R v154 v8 16
    have v1113:= R v131 v436 86
    have v697:= R v1192 v451 115
    have v896:= R v92 v168 76
    have v927:= R v213 (R v132 (R v1126 v977 106) 98) 108
    have v320:= R v41 v5 116
    have v1193:= R v267 v25 91
    have v358:= R (R v41 v66 56) v0 116
    have v1291:= R v257 (R v1290 v210 867) 846
    have v1292:= R v111 v1291 826
    have v500:= R (R v100 v719 58) v209 28
    have v727:= R v336 (R v213 v1189 36) 98
    have v1062:= R (R (R (R (R (R (R (R (R (R (R v96 (R (R v428 (R (R (R (R v834 v1292 805) v468 17) v469 33) v229 45) 14) (R (R (R (R (R (R (R v120 (R v40 (R v76 (R v69 (R v191 (R v299 (R v111 (R v1291 v226 45) 826) 29) 805) 785) 765) 755) 734) v130 93) v468 17) v78 806) v125 827) v795 847) v469 33) 78) 723) v133 735) v172 756) v97 776) v173 786) v78 806) v125 827) v795 847) v469 33) v468 17) (R (R v96 (R v188 (R v187 (R v204 (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R v366 (R v40 (R v76 (R v69 (R v191 (R v111 (R (R v257 v1290 846) v404 867) 826) 805) 785) 765) 755) 734) v133 735) v172 756) v97 776) v173 786) v78 806) v125 827) v795 847) v469 33) v468 17) v288 14) (R (R v313 v1292 805) v130 93) 78) v205 29) v112 45) v469 33) 784) 764) 744) 723) v468 17) 15
    have v1076:= R (R (R v411 (R v187 v204 764) 744) v313 784) v130 93
    have v252:= R v215 v126 118
    have v586:= R v86 v394 140
    have v516:= R v29 v36 34
    have v1165:= R v269 v241 188
    have v804:= R v215 v644 118
    have v1155:= R v13 (R (R v128 (R v58 v157 90) 86) v194 87) 82
    have v362:= R v33 v3 75
    have v1166:= R v397 (R v437 v6484 28) 52
    have v898:= R v902 v138 108
    have v454:= R v213 v60 116
    have v1068:= R v1067 v389 928
    have v736:= R (R (R (R (R (R v709 (R v688 v1065 928) 53) v245 929) v386 121) v385 115) (R (R v1068 v552 57) v550 53) 51) v386 121
    have v556:= R (R (R (R v1071 (R (R (R v1066 v389 928) v552 57) v722 50) 51) v374 121) v384 115) v554 114
    have v737:= R v390 (R (R v1071 v736 114) v556 117) 907
    have v1073:= R (R (R (R (R v390 (R (R (R v676 (R v1066 (R v735 (R v1065 v451 121) 53) 928) 115) v245 929) (R (R v1068 v724 57) v723 53) 50) 907) v725 51) v451 121) v385 114) v384 117
    have v1072:= R v735 v550 53
    have v52:= R v390 (R (R (R v737 (R (R (R (R (R v737 v1072 51) v556 117) v245 929) v722 50) v736 114) 51) v1073 115) v556 117) 907
    have v1007:= R (R (R (R v392 (R v7014 v7015 732) 273) (R (R (R v15 v538 2) v4635 5) (R v6 v4636 9) 692) 17) v96 713) (R v1207 v7069 733) 723
    have v707:= R v319 (R (R (R (R (R (R (R (R (R v739 v1076 78) v111 805) v257 826) v316 846) v702 866) v40 734) v76 755) v69 765) v522 785) 722
    have v1078:= R v100 v198 28
    have v627:= R v192 v8 16
    have v285:= R (R (R (R v859 v746 86) v691 22) v658 90) v5550 26
    have v624:= R (R v7 v64 32) v285 94
    have v472:= R v86 v81 10
    have v805:= R v359 v2484 95
    have v474:= R (R v215 v139 56) v549 118
    have v1039:= R v78 v1035 827
    have v304:= R (R v129 v30 91) v214 87
    have v849:= R (R v1039 (R v1238 (R v4392 v1046 878) 299) 867) v602 33
    have v268:= R (R v174 v4668 117) v498 114
    have v633:= R v238 v525 18
    have v105:= R (R (R (R (R (R v15 v1087 692) v1088 714) v1089 9) v1090 5) v515 33) v514 17
    have v357:= R (R (R v413 (R v192 v37 176) 188) v169 46) v8 16
    have v342:= R (R v6 v94 713) v93 9
    have v488:= R v153 v126 118
    have v208:= R (R v15 (R (R v6 v4876 9) v1062 713) 692) v5436 5
    have v233:= R (R v15 v342 692) v83 5
    have v190:= R (R v730 v980 108) v124 75
    have v948:= R v294 (R (R v185 v347 110) v131 94) 78
    have v930:= R v192 v732 46
    have v843:= R v233 (R v179 v35 42) 2
    have v636:= R v273 (R v156 (R (R v500 (R v627 v37 176) 188) v322 46) 122) 110
    have v1011:= R v134 v202 18
    have v1021:= R v15 (R (R v6 (R v80 v38 887) 713) v52 897) 692
    have v503:= R (R v362 (R v168 v271 108) 74) v3 75
    have v1009:= R v231 v917 166
    have v279:= R v1016 v318 95
    have v806:= R v71 v279 87
    have v632:= R v29 (R (R v208 v36 2) v565 42) 34
    have v924:= R v7 v131 94
    have v211:= R v7 v497 94
    have v716:= R v262 v419 108
    have v630:= R (R v362 (R v982 v399 10) 74) v3 75
    have v594:= R (R v173 (R v678 (R v78 (R (R v125 v871 847) v226 45) 827) 29) 806) v334 807
    have v742:= R (R v299 v1039 806) v210 867
    have v361:= R (R v268 (R (R v185 v481 122) v136 125) 121) v498 114
    have v811:= R v131 v261 86
    have v892:= R (R v252 v66 56) v599 116
    have v606:= R v621 v184 78
    have v310:= R (R v136 v89 114) v75 115
    have v881:= R v153 v310 116
    have v629:= R (R v492 v881 125) (R v811 (R v48 v882 56) 102) 94
    have v885:= R v208 v629 106
    have v886:= R v48 v42 56
    have v888:= R (R v361 v887 115) v503 83
    have v638:= R v233 (R (R (R v233 (R v208 (R (R v636 v606 125) (R (R (R (R v33 (R v262 (R (R v419 v290 100) v3 83) 108) 75) v637 74) v24 90) v494 78) 94) 42) 102) (R (R v492 v606 125) (R (R (R v48 (R v104 (R (R v14 (R v79 (R (R v238 v1973 18) v89 114) 82) 116) v3 83) 75) 56) v261 86) v24 90) 94) 106) v892 52) 102
    have v893:= R (R v880 v66 56) v599 116
    have v895:= R (R (R (R (R v13 (R v14 (R (R v131 (R v168 (R v33 (R (R (R (R v280 v184 78) v399 10) v271 106) v482 90) 74) 108) 102) v3 75) 83) 82) (R (R (R v79 v630 83) v633 82) v89 114) 116) v261 86) v24 90) v494 78
    have v901:= R v211 (R (R (R (R (R v638 (R (R v638 (R (R (R v14 (R v350 (R v362 (R (R v630 v234 78) v421 90) 74) 56) 83) (R (R (R v636 v136 125) v89 114) v75 115) 116) v893 52) 2) v895 94) 2) v886 20) (R (R (R (R (R (R v117 v126 102) v90 86) (R (R v233 (R (R (R v54 (R (R v154 (R (R v88 v131 94) v328 95) 31) v356 160) 150) v237 18) v235 30) 2) (R v907 (R (R (R (R (R v15 (R (R (R v117 (R (R (R (R v22 (R (R v65 (R (R v168 (R v73 (R (R v47 (R (R (R v170 (R (R (R v164 v423 90) v198 26) v1054 20) 28) (R (R v117 (R (R v65 (R (R v175 (R v103 (R (R (R (R (R (R (R (R (R (R v179 (R (R v164 (R v1044 v198 28) 26) v367 90) 106) v439 42) v149 10) v115 164) v83 5) v6 692) v94 713) v93 9) v227 4) v728 108) 36) 62) v161 126) 76) v729 32) 86) v165 22) 188) v166 59) 43) v3 83) 27) 75) v730 91) 76) (R (R v103 (R (R v22 (R (R (R (R (R (R v15 (R (R (R (R v117 (R (R (R (R (R (R v22 (R (R (R (R (R (R v117 (R v100 (R v936 (R v22 (R (R (R v175 (R (R (R v156 v136 125) v261 94) v90 118) 126) v719 122) v269 62) 60) 26) 58) 86) v165 22) v729 32) v0 52) v89 114) v75 115) 60) v4 124) (R (R (R v29 (R (R (R v86 (R v595 (R v179 (R (R (R v747 (R v175 (R (R v164 v1044 26) v254 90) 62) 74) v161 126) v4854 75) 106) 11) 76) v35 42) v149 10) 34) v115 164) v241 140) 188) (R (R v117 (R (R (R (R v164 (R v73 v329 91) 90) v77 27) v178 26) v1054 20) 86) v165 22) 28) v227 4) v189 16) 86) v165 22) v728 108) v729 32) 2) v6 692) v94 713) v93 9) v83 5) v0 52) 60) v4 124) 36) v5 100) 12) 60) v0 52) v5 100) v4 124) 86) v165 22) v728 108) 2) v6 692) v94 713) v93 9) v83 5) 116) 24) 22) v126 102) v90 86) v360 54) 118) (R v211 (R (R (R v211 (R (R v211 (R (R (R v885 (R (R (R (R (R (R (R (R (R v88 (R (R (R v23 (R (R (R v307 (R (R (R v154 (R (R v48 (R v54 v355 54) 56) v356 150) 160) v237 18) v235 30) 22) v127 24) (R (R (R v13 (R v14 (R (R v630 v631 78) v157 90) 83) 82) (R (R (R (R v632 (R v156 (R v500 v115 188) 122) 164) v136 125) v5 100) v75 115) 116) (R v1122 v671 82) 114) 86) 23) v293 31) (R v88 v318 95) 87) 95) v8 16) v357 42) v358 52) (R (R (R v307 (R (R (R v350 (R v131 v882 102) 56) (R (R (R (R v632 (R v79 (R v501 (R (R v33 v399 74) v3 75) 10) 83) 164) v633 82) v5 100) v89 114) 116) v237 18) 22) v261 86) v24 90) 94) v357 42) v358 52) v36 34) v629 106) 2) v357 42) v358 52) 32) v886 20) 32) (R (R (R (R (R v208 (R v307 (R (R (R (R (R v54 (R (R (R (R v275 v7299 130) (R v100 (R v632 (R (R (R v502 v323 82) v604 20) v1916 90) 100) 58) 10) v418 164) v634 188) 150) v237 18) v235 30) v207 24) v36 34) 22) 2) v357 42) v360 54) v90 86) (R (R (R (R (R v294 (R v888 v347 110) 78) v131 94) v90 86) v126 102) (R (R (R (R (R (R v294 (R (R (R v361 (R v212 v75 116) 115) v503 83) v347 110) 78) v131 94) v90 86) v126 102) (R v323 v8076 18) 82) v635 90) 20) 106) 118) v358 52) 32) 38) v8 16) 32
    have v1109:= R v54 (R v473 v2636 21) 54
    have v960:= R v174 v685 117
    have v968:= R v286 (R v960 v686 115) 83
    have v744:= R (R v211 (R (R v105 (R (R v65 (R (R (R (R (R v159 (R (R (R v1108 (R v636 (R (R v500 (R (R (R (R (R v29 (R v1011 v149 10) 34) v115 164) v354 154) v6758 30) v719 58) 188) v1187 90) 94) 122) v567 110) v881 125) 106) (R v413 (R v714 v35 34) 188) 42) (R (R v350 v295 56) v5 116) 100) v892 52) v126 118) 102) (R v211 (R (R v806 (R (R v105 (R (R (R (R (R v159 v629 106) v357 42) v893 52) (R (R (R v251 (R (R (R v54 (R v85 v55 176) 150) v237 18) v235 30) 22) v90 86) v360 54) 118) v8 16) 2) v127 24) 23) v901 76) 32) 38) 2) v901 76) 32) (R (R (R (R (R v267 v144 91) (R (R (R (R (R (R (R v7 (R (R v15 (R (R (R v6 (R (R v366 (R (R v40 (R (R v76 (R (R v69 (R (R v1093 (R (R v428 v205 15) v999 14) 29) v133 735) 785) v172 756) 765) v97 776) 755) v1094 786) 734) v531 797) 713) v494 78) v334 807) 692) v335 93) 94) v663 5) v664 9) v526 17) v661 33) (R v7 v895 94) 2) v144 91) 76) v198 27) v453 20) v209 32) 28
    have v825:= R v240 v567 110
    have v375:= R (R v128 v324 23) v837 22
    have v743:= R (R (R v741 (R v155 (R v105 (R (R (R v33 (R v208 (R (R v637 v234 78) v482 90) 42) 74) v104 106) v3 75) 76) 83) 82) v34 2) v371 20
    have v1092:= R (R (R v154 (R (R (R (R (R (R (R (R v15 (R (R v6 (R (R v96 (R (R v188 (R (R v444 (R v120 (R v69 (R v742 v112 45) 785) 15) 765) v40 734) 744) v559 755) 723) v97 776) 713) v678 786) 692) v334 807) v445 9) v380 17) v446 5) v381 33) v235 22) v4779 29) 30) v733 93) v328 31
    have v558:= R v887 v686 83
    have v542:= R (R v286 v30 83) v124 75
    have v260:= R (R (R v744 (R (R v211 (R (R v105 (R (R (R v744 (R (R v211 (R (R v105 (R (R (R (R (R (R v744 (R (R v211 (R (R v105 (R (R (R (R (R v208 (R (R v104 (R (R (R (R v160 (R v147 v317 43) 27) v517 188) (R v14 (R v79 (R v694 v89 114) 82) 116) 22) v3 83) 75) v190 91) 106) (R (R v413 (R (R (R v88 v497 94) v1092 95) v1091 160) 188) v209 28) 42) v499 16) v227 24) v371 20) 76) v743 52) 32) v34 2) 4) (R (R v88 (R v1092 (R (R (R v192 (R (R (R (R v208 (R v240 v888 118) 106) v322 110) v413 42) v500 122) 46) v1091 188) v265 176) 160) 95) v24 94) 90) v499 16) v227 24) v209 28) v371 20) 76) v743 52) 32) v34 2) 4) (R (R v638 (R v885 v357 42) 38) v90 118) 86) v371 20) 76) v743 52) 32) v34 2) 4) (R (R v211 (R (R (R v100 v517 188) v8 16) v209 28) 32) v107 58) 62) v358 52
    have v284:= R (R (R v487 (R (R (R v96 (R (R v96 (R (R (R (R (R (R (R (R (R (R v403 (R v40 (R v76 (R v69 (R v191 (R v111 (R (R v667 v113 847) v404 867) 826) 805) 785) 765) 755) 734) v133 735) v172 756) v97 776) v173 786) v78 806) v945 827) v528 33) v529 17) (R (R (R (R (R (R v188 (R v187 (R v204 (R (R (R (R (R v313 (R (R v111 (R (R v667 (R (R v113 (R v120 v944 15) 867) v40 734) 847) v76 755) 826) v69 765) 805) v299 785) v78 806) v945 827) v528 33) 784) 764) 744) v529 17) (R (R v946 v205 15) v226 45) 29) v528 33) v529 17) v130 93) 78) 723) (R (R v946 v288 15) v229 45) 14) 723) v528 33) v529 17) 713) v1386 5) v1388 9
    have v857:= R v590 v1447 34
    have v1051:= R v41 v0 116
    have v377:= R v21 v279 87
    have v891:= R v163 (R v256 v369 27) 23
    have v1130:= R (R v287 v183 34) v169 46
    have v420:= R v566 v108 4
    have v659:= R (R v79 v525 82) v122 20
    have v512:= R v390 (R (R (R v676 (R v953 (R v952 v374 121) 117) 929) (R (R (R v735 v952 929) v384 117) v451 121) 115) (R (R (R (R v246 (R v270 (R v337 (R v731 (R v452 v1058 929) 918) 313) 309) 307) v554 117) v385 115) v386 121) 114) 907
    have v897:= R v14 v3 83
    have v940:= R (R v208 v637 42) (R v280 v399 10) 2
    have v808:= R (R (R v291 v649 36) (R (R v179 v809 102) v646 38) 100) v584 42
    have v395:= R v590 (R (R v208 (R v233 v857 38) 42) v808 2) 34
    have v1019:= R v153 v268 118
    have v969:= R v619 (R (R v618 v617 845) v616 865) 825
    have v970:= R (R (R (R (R v1007 (R (R v1209 v7077 753) (R (R v7085 v7086 773) (R (R v1076 (R (R v388 (R v7093 v7094 793) 285) (R v969 v112 45) 804) 15) v130 93) 783) 763) 743) v111 805) v257 826) v316 846) v872 866
    have v971:= R v319 (R (R v706 v970 78) (R v188 (R v187 (R v204 (R v620 (R v619 (R v618 (R v617 (R (R (R (R (R (R (R (R v616 (R (R v120 v112 15) v40 734) 45) v76 755) v69 765) v191 785) v111 805) v257 826) v316 846) v872 866) 865) 845) 825) 804) 784) 764) 744) 723) 722
    have v1053:= R v389 v697 121
    have v866:= R v287 v1643 170
    have v812:= R v48 v268 118
    have v994:= R v78 (R v125 (R v113 (R v210 (R v404 v229 14) 45) 867) 847) 827
    have v938:= R v173 v994 806
    have v655:= R v256 v124 91
    have v480:= R (R (R v808 v809 102) v1394 114) v1396 106
    have v1056:= R (R v15 v7467 5) v7471 2
    have v1167:= R (R v1224 v7105 817) (R v125 (R v113 (R v372 (R v38 (R v334 (R (R (R (R v512 v7475 57) v7477 51) v7479 50) v7481 53) 33) 897) 887) 867) 847) 827
    have v769:= R v531 v1167 807
    have v511:= R v33 v524 74
    have v1148:= R v738 v557 28
    have v533:= R v294 v1079 78
    have v763:= R (R v213 v59 36) v0 116
    have v425:= R (R v132 v598 98) v35 36
    have v95:= R (R (R v153 (R v7 (R (R v131 v90 86) v126 102) 94) 118) v5 116) (R v320 (R (R (R (R v502 (R v132 (R (R (R v395 v1085 102) v585 114) v109 106) 98) 82) v295 36) v42 20) v5 116) 56) 32
    have v1127:= R v395 v1368 114
    have v1124:= R v589 v183 34
    have v527:= R (R (R v15 (R v6 (R (R (R (R (R (R (R v366 (R v40 (R v76 (R v69 (R v993 v994 806) 785) 765) 755) 734) v661 33) v133 735) v172 756) v97 776) (R v1094 v769 797) 786) v526 17) 713) 692) v663 5) v664 9
    have v908:= R (R v408 v139 54) v64 30
    have v196:= R v13 v4 116
    have v846:= R (R v955 v205 15) v69 765
    have v873:= R v319 (R (R v411 (R v706 v288 14) 15) v188 723) 722
    have v1277:= R (R (R (R v410 v645 106) v715 26) v4060 90) v4062 42
    have v852:= R (R (R v175 v360 126) v549 62) v4066 38
    have v894:= R v488 v5 116
    have v905:= R (R v587 v35 36) v598 98
    have v1261:= R (R (R v67 (R (R v308 (R (R (R v1135 (R v48 (R v921 v8392 85) 118) 94) v318 95) v477 56) 86) v344 22) 87) v333 23) v353 32
    have v774:= R v7 (R (R v84 v998 78) v8352 93) 94
    have v186:= R v182 (R v7 (R v278 v753 78) 94) 95
    have v475:= R v85 v8 16
    have v1159:= R v472 v1 16
    have v546:= R (R (R (R (R v1021 v1107 949) v8820 33) v8822 5) v8824 17) v8826 9
    have v819:= R (R v120 (R (R v742 v205 29) v112 45) 15) v40 734
    have v610:= R (R (R v96 (R (R (R (R (R (R (R v366 (R v40 (R v76 (R v820 v938 786) 765) 755) 734) v839 33) v133 735) v172 756) (R (R v776 (R v7092 v1217 787) 282) v769 797) 776) v838 17) (R v188 (R (R v187 (R (R (R v776 (R v1214 v7088 774) 282) (R (R v819 v76 755) v820 765) 785) v594 786) 764) v130 93) 744) 78) 723) v838 17) v839 33
    have v935:= R (R v859 v409 86) v490 22
    have v325:= R (R (R (R (R (R (R (R v195 (R v15 (R v253 (R (R (R v33 (R v410 (R (R v280 v234 78) v609 10) 42) 74) v190 106) v124 75) 76) 2) 91) v135 27) v151 12) v6 692) v610 713) v862 9) v863 5) v209 26
    have v561:= R v852 v867 102
    have v1142:= R v54 v474 54
    have v339:= R (R (R (R (R (R v1193 v135 27) v177 20) (R v325 (R (R (R v290 (R (R (R (R v102 (R v160 (R (R (R v102 (R v264 (R (R (R (R v264 (R v102 v523 62) 42) (R v345 v346 176) 190) v474 54) v98 46) 42) 62) v64 30) (R v826 v228 108) 106) 22) 62) v3 75) v30 91) v135 27) 83) v56 86) v177 20) 90) 76) v5 116) v151 12) v95 126
    have v583:= R v523 (R v54 v1171 150) 190
    have v695:= R v48 v5003 118
    have v460:= R (R (R (R (R (R v63 (R v92 (R v80 (R v38 (R v105 (R (R (R v251 (R v325 (R (R v267 (R (R v79 (R (R (R (R v25 (R (R (R v148 (R (R (R (R (R v17 (R v85 (R (R (R v712 (R v29 (R (R (R (R (R v159 (R v65 (R v52 (R (R (R v174 (R v953 (R (R (R (R v1109 (R v519 (R (R (R v1107 v1108 126) v5095 125) v64 62) 95) 30) v537 122) v5101 89) v1055 123) 53) 121) v685 117) v207 24) 949) 102) 106) v711 50) v36 38) v710 51) v439 42) 34) 35) v10 164) v55 150) 176) 43) v199 114) v75 115) v34 4) v8 16) 36) v339 100) v0 52) 116) v1087 692) v1088 714) v197 18) 82) v30 83) 91) v135 27) 90) 22) (R (R (R (R v267 (R v253 v329 90) 91) v209 26) v135 27) v177 20) 86) v177 20) 2) 897) 887) 713) 702) v1089 9) v1090 5) v514 17) v515 33) v151 12
    have v745:= R (R v489 v35 34) v34 4
    have v1104:= R v29 v66 52
    have v305:= R v460 v542 76
    have v1154:= R (R (R v102 (R (R v460 (R (R v325 (R (R (R v511 (R (R v262 (R (R (R (R v14 (R v419 (R (R v185 v310 125) v282 122) 106) 116) v140 124) v1079 110) v3 83) 108) v6059 94) 75) v524 74) v151 12) 90) v339 100) 76) v177 20) 126) v305 91) v135 27
    have v396:= R (R v48 v549 118) v139 56
    have v1162:= R (R (R v54 v396 54) v64 30) v207 24
    have v767:= R (R (R (R (R (R v62 (R (R v527 (R (R (R v264 (R (R (R (R (R (R v62 (R v85 (R (R v29 v10 164) v358 52) 176) 36) v339 100) v8 16) v305 91) v135 27) v35 34) 42) (R (R (R (R v102 (R (R v460 (R v325 (R (R (R (R (R (R v84 (R (R v156 (R v268 (R (R v298 v923 89) v537 122) 121) 118) v1153 94) 93) (R (R v84 (R v174 v5083 121) 93) v5086 117) 125) v282 122) v254 74) v209 26) v199 114) 90) 76) v177 20) 126) v305 91) v135 27) v1154 78) 106) v34 4) 2) v1154 78) 36) v339 100) v305 91) v135 27) v558 115) v177 20
    have v479:= R v85 v10 176
    have v1013:= R v29 v479 164
    have v768:= R v73 v20 102
    have v91:= R (R v460 (R (R v325 (R (R (R (R v62 (R (R (R v160 (R (R v423 (R (R (R (R v527 (R (R v1013 (R v160 (R v768 v36 38) 86) 34) v34 4) 2) v511 78) v3 75) v741 52) 83) v157 82) 86) (R (R (R (R (R v460 (R v325 (R (R (R v767 (R (R (R v527 (R v511 (R (R (R (R v73 (R v79 (R v272 (R (R (R v54 v55 150) v197 18) v417 54) 176) 82) 38) v3 83) v631 86) v184 102) 75) 78) (R (R (R (R v62 (R (R v767 (R v475 (R (R (R (R v29 (R (R (R v1162 v768 86) v36 38) v202 18) 34) (R v767 (R (R (R (R (R v62 (R v325 (R (R v741 (R (R v1162 v197 18) v56 86) 82) v0 116) 90) 36) v339 100) v305 91) v177 20) v135 27) 62) 52) v10 164) v55 150) 176) 62) v34 4) 36) v305 91) v339 100) v135 27) 2) v64 30) 62) v207 24) v151 12) 90) 76) v177 20) v8 16) v305 91) v135 27) 22) v8 16) 36) v305 91) v151 12) v135 27) 90) v339 100) 76) v177 20
    have v783:= R (R v134 v61 10) v486 58
    have v539:= R v79 (R (R v935 v197 90) v659 26) 82
    have v258:= R (R (R v15 (R v527 (R v6 (R v96 (R (R (R (R (R (R v188 (R v187 (R v204 (R (R (R v575 (R v388 (R v7097 v1219 795) 285) 283) v846 29) v993 785) 784) 764) 744) v526 17) (R v78 (R v125 (R v113 (R v210 (R (R (R v120 (R v869 (R v1093 v1167 807) 785) 734) v226 29) v112 15) 45) 867) 847) 827) 806) v526 17) v661 33) v130 93) 723) 713) 78) 692) v663 5) v664 9
    have v1133:= R (R v215 v74 56) v0 116
    have v951:= R (R (R v63 (R v319 (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R v63 (R (R (R (R (R (R (R (R (R v63 (R v319 (R v1007 (R (R v573 (R v1209 v7078 753) 278) (R v204 (R (R (R v313 (R (R v111 (R (R v257 (R v411 (R v316 (R v702 v112 45) 866) 15) 846) v444 744) 826) v69 765) 805) v299 785) v380 17) 784) 764) 743) 722) 702) v445 9) v446 5) v78 806) v125 827) v113 847) v372 867) v381 33) (R (R v873 (R v444 (R v69 (R v522 (R (R v739 v112 15) v229 14) 45) 785) 765) 744) v130 78) 93) 702) v445 9) v446 5) v40 734) v559 755) v97 776) v173 786) v78 806) v125 827) v113 847) v372 867) v381 33) v380 17) (R (R (R (R (R (R (R (R (R v411 v444 744) v69 765) v191 785) v111 805) v257 826) v316 846) v702 866) v205 15) v226 45) 29) v381 33) v380 17) 722) 702) v445 9) v446 5
    have v981:= R (R v487 v863 5) v610 713
    have v218:= R v86 (R v507 v2217 11) 28
    have v771:= R v1078 v107 58
    have v1163:= R (R (R v397 v116 58) (R v100 v1081 28) 59) v116 58
    have v1020:= R (R (R v54 v1169 18) v972 164) v356 150
    have v1106:= R (R v586 v31 10) v178 28
    have v447:= R v802 v193 46
    have v904:= R v262 v46 108
    have v798:= R v54 v624 30
    have v878:= R (R v231 v417 54) v193 46
    have v640:= R (R (R v922 v123 176) v183 34) v169 46
    have v535:= R v1063 (R v216 v4671 122) 108
    have v243:= R v367 v158 108
    have v963:= R v296 v1061 108
    have v793:= R v405 v8 16
    have v623:= R (R v284 v400 36) v2 2
    have v28:= R (R (R v96 (R (R v96 (R (R (R (R (R (R v403 (R v40 (R v76 (R v613 (R v97 (R v173 (R v78 (R v1035 v404 867) 827) 806) 786) 776) 765) 755) 734) v614 33) v133 735) (R (R v777 (R v1211 v7081 766) 279) (R v677 v769 797) 777) 756) v615 17) (R (R (R (R (R (R (R (R (R v188 (R v120 (R v187 (R (R (R (R v777 (R v7090 v1216 775) 279) v742 785) v205 29) v112 45) 764) 15) 744) v40 734) v76 755) v613 765) v97 776) v594 786) v614 33) v130 93) v615 17) 78) 723) (R (R (R v120 (R v40 (R v76 (R (R v613 v868 776) v210 867) 765) 755) 734) v288 15) v229 45) 14) 723) v614 33) v615 17
    have v942:= R (R v156 v2485 94) v90 118
    have v1251:= R v981 v862 9
    have v1008:= R v79 (R v14 (R v238 v5974 114) 116) 82
    have v699:= R v22 v447 38
    have v496:= R v922 v169 46
    have v990:= R v84 (R (R v174 v3514 121) v3516 117) 93
    have v1183:= R (R v15 v472 2) v82 4
    have v32:= R (R (R (R (R v1021 v141 5) v51 17) v43 949) v142 9) v57 33
    have v430:= R v1008 v539 18
    have v1174:= R v218 v46 76
    have v1176:= R (R (R (R (R v63 (R v92 (R (R (R v276 (R v65 (R v47 v281 43) 12) 11) v1 16) v82 4) 12) 702) v93 9) v94 713) v342 692) v83 5
    have v749:= R v454 v46 108
    have v571:= R (R (R (R v14 (R (R v65 v168 76) v3 75) 83) v60 116) (R v749 (R v196 (R (R v7 v1113 94) v6270 32) 82) 36) 12) v46 108
    have v1177:= R (R v117 v490 22) v409 86
    have v458:= R v85 v16 176
    have v1242:= R (R v54 v64 30) v139 54
    have v1236:= R (R v171 v1242 22) v427 24
    have v364:= R v86 v1 16
    have v883:= R v29 (R v15 v36 2) 34
    have v842:= R (R v154 v643 28) v230 30
    have v544:= R v137 v119 126
    have v1042:= R (R v26 (R (R (R (R (R (R (R (R (R (R v15 (R (R (R v363 (R (R (R (R (R (R (R (R (R (R (R (R (R v26 (R (R v15 (R v1013 v36 34) 2) v220 4) 36) v228 100) v141 5) v6 692) v80 713) v38 887) v52 897) v43 949) v51 17) v57 33) v142 9) (R (R (R (R (R v13 v74 20) v0 116) (R v14 (R (R (R (R v106 (R v33 (R (R (R v145 (R (R (R v544 v272 62) (R (R v544 v699 62) v219 166) 176) v87 32) 90) (R (R (R v595 v394 140) v31 10) v378 28) 26) v281 11) 12) 27) v3 75) (R (R v145 v525 26) v197 90) 18) v25 91) 83) 82) v74 20) v3958 116) 52) v271 74) 43) v220 4) v36 34) 2) v141 5) v6 692) v80 713) v38 887) v52 897) v43 949) v51 17) v57 33) v142 9) 36) v228 100
    have v457:= R (R (R (R (R (R v26 (R (R (R (R (R (R (R (R (R (R v15 (R (R (R v29 (R (R v41 (R (R v137 (R (R (R v48 (R v268 (R v41 v75 116) 115) 118) (R (R v948 v481 122) v310 125) 121) v534 86) 126) v272 62) 116) v10 176) 164) v220 4) v36 34) 2) v141 5) v6 692) v80 713) v38 887) v52 897) v43 949) v51 17) v57 33) v142 9) 36) v228 100) v1042 56) v1051 52) v1042 56) v4664 102
    have v1111:= R (R (R (R (R (R (R (R (R (R (R v26 (R (R v15 (R v457 (R (R (R (R (R v33 (R (R v14 (R (R v29 (R (R v79 (R (R (R v79 (R (R v72 (R v430 (R v544 (R (R v1112 v691 30) v8370 86) 62) 90) 22) v539 18) 82) v436 86) v189 24) 82) v418 150) 164) v0 52) 116) v3 83) 75) v271 74) v1 12) v8 32) v36 34) 16) 2) v220 4) 36) v228 100) v141 5) v6 692) v80 713) v38 887) v52 897) v43 949) v51 17) v57 33) v142 9
    have v1118:= R v457 (R (R v7 v1111 94) v8 32) 16
    have v1145:= R v457 (R (R (R (R v106 (R (R (R (R (R (R (R (R (R (R (R v457 (R v1118 (R (R (R v26 (R v15 (R (R (R (R (R (R (R (R (R (R (R (R (R (R v457 (R (R (R v33 (R (R (R v1118 (R (R v15 (R (R (R (R (R v7 (R (R (R v345 (R v106 (R (R (R (R (R (R (R (R v63 (R (R (R v707 (R v137 (R (R (R v182 (R v145 (R v72 (R (R (R (R (R v5249 (R (R v420 (R (R v215 (R v212 v323 82) 118) v0 116) 52) v1115 148) 155) v5252 25) v301 28) v237 18) v293 31) 22) 26) 95) v161 86) v119 90) 126) 29) v193 62) v5265 45) 702) v141 5) v38 887) v52 897) v43 949) v51 17) v57 33) v142 9) 27) 46) (R (R (R (R (R (R (R (R (R (R (R v26 (R (R (R (R v883 v499 4) (R (R (R v212 (R v1113 (R (R (R (R v72 (R v137 v1112 62) 22) v5222 30) v252 126) v436 86) 102) 82) v1114 18) v0 116) 52) v10 164) v55 150) 36) v141 5) v6 692) v80 713) v38 887) v52 897) v43 949) v51 17) v57 33) v142 9) v189 24) 176) v189 24) 94) v751 14) v734 15) v8 32) v228 100) 2) v190 91) 20) v3 83) v540 11) 75) v271 74) v1 12) 16) v141 5) v6 692) v80 713) v38 887) v52 897) v43 949) v51 17) v57 33) v142 9) (R (R v29 (R (R (R (R v7 (R (R v72 (R (R (R v54 v5342 30) v181 18) v355 54) 22) (R (R (R v137 v699 62) v20 102) v161 126) 86) 94) v36 34) v418 150) v311 166) 164) v74 52) 56) v220 4) v189 24) v36 34) 2) 36) v228 100) v8 32) 20) 16) v141 5) v6 692) v80 713) v38 887) v52 897) v43 949) v51 17) v57 33) v142 9) (R v7 (R v1111 (R (R v250 v283 87) v369 23) 20) 94) 19) 27) v190 91) v8 32) v1 12) 16
    have v761:= R v48 v5905 118
    have v1168:= R v144 v87 32
    have v1143:= R v215 (R (R (R v117 v740 86) v474 22) (R (R v215 v986 118) v1064 56) 38) 118
    have v321:= R v49 v95 126
    have v865:= R (R (R (R v150 (R (R (R (R (R v15 (R v6 (R v80 (R v38 (R v390 (R (R (R v737 (R v1072 v736 114) 51) v1073 115) v556 117) 907) 897) 887) 713) 692) v4600 50) v35 2) v245 929) v141 5) 42) v51 17) v142 9) v43 949
    have v726:= R v258 (R v264 v35 42) 2
    have v957:= R v119 v87 32
    have v625:= R v472 v2 4
    have v121:= R (R (R (R v7 (R (R v1187 v8834 110) v331 62) 32) v24 94) v126 118) v606 125
    have v236:= R v858 v34 4
    have v660:= R (R (R v588 v1672 121) v1674 93) v810 25
    have v861:= R v26 v865 36
    have v673:= R (R v586 v183 34) v81 10
    have v879:= R v231 v242 34
    have v949:= R v7 v152 32
    have v954:= R (R (R (R (R (R (R (R (R (R v15 (R (R v70 (R (R (R (R v22 (R (R (R (R (R (R (R v13 (R v106 (R (R v119 (R (R (R (R v150 (R v948 v136 125) 106) v673 42) v504 28) v331 62) 32) v197 18) 27) 82) v25 91) v199 114) v56 86) v368 115) (R (R v7 v42 32) v24 94) 20) v0 116) 38) v121 102) v82 4) v949 16) 12) v24 94) 2) v141 5) v6 692) v80 713) v38 887) v52 897) v43 949) v51 17) v57 33) v142 9
    have v958:= R (R v7 (R (R (R v22 (R (R (R (R (R (R (R (R (R (R v15 (R (R v70 (R (R (R (R (R (R (R (R (R v13 (R v72 (R v106 (R (R (R (R (R (R v586 (R v150 (R (R (R v26 v109 100) (R v298 (R (R v675 (R (R v185 v853 110) v660 125) 46) v295 100) 89) 36) v670 74) 106) 10) v673 42) v504 28) v355 54) (R (R (R v26 v132 100) v36 36) v646 98) 34) v197 18) 27) 22) 82) v25 91) v56 86) (R (R (R (R (R v22 (R (R (R (R (R (R (R (R (R (R v15 (R v70 (R (R (R (R (R v240 (R v26 (R (R (R v675 (R (R v951 (R (R (R (R (R v942 (R (R v941 v157 82) v660 89) 125) v24 94) v331 62) v421 26) v329 91) 86) v355 22) 54) v36 34) v8317 46) 36) 110) v5 100) v434 118) v24 94) v82 4) 12) 2) v141 5) v6 692) v80 713) v38 887) v52 897) v43 949) v51 17) v57 33) v142 9) 38) v121 102) v954 52) v331 62) v42 20) 116) v42 20) v421 26) v331 62) v82 4) v949 16) 12) v24 94) 2) v141 5) v6 692) v80 713) v38 887) v52 897) v43 949) v51 17) v57 33) v142 9) 38) v121 102) v954 52) 32) v24 94
    have v1005:= R (R v958 (R v119 (R (R v88 (R (R (R (R v958 (R v119 (R (R (R (R v14 (R v362 (R v294 v524 78) 74) 83) v56 86) v42 20) v957 12) 32) 76) v121 102) (R (R v156 (R (R (R (R v298 (R v660 (R v298 (R v33 v3204 75) 89) 91) 89) v421 26) (R v84 v524 78) 74) v959 93) 125) v434 118) 116) v331 62) 95) v957 12) 32) 76) v24 94
    have v928:= R v1005 (R (R v216 (R (R v119 (R (R (R (R v88 (R (R (R v298 (R (R (R v185 (R v294 v647 78) 110) v942 86) v3600 125) 74) (R (R (R v588 v810 25) v1406 93) v2444 121) 89) (R (R v216 (R (R (R (R v298 (R (R v240 (R (R v84 v8416 93) v647 78) 110) v268 118) 74) v2453 115) v2455 89) (R (R v216 v6353 123) v687 122) 121) 123) v24 94) 91) 95) v121 102) v331 62) v421 26) 32) v24 94) 123) (R v1005 v4 124) 116) 124
    have v915:= R v294 v157 86
    have v992:= R v148 v364 12
    have v429:= R (R v33 v609 74) v81 12
    have v1252:= R (R v410 (R v1251 v609 2) 42) v940 26
    have v349:= R v33 (R (R (R (R (R (R v280 v750 90) v435 78) v1252 10) v750 90) v435 78) v104 106) 74
    have v441:= R v280 v1252 10
    have v373:= R (R v100 v4 124) v0 52
    have v874:= R (R (R v672 v166 59) v281 11) v77 28
    have v966:= R (R v1138 (R v596 v241 140) 188) v77 28
    have v1136:= R (R (R (R v238 (R v1251 v490 2) 18) v694 26) v7425 86) v414 114
    have v176:= R (R (R v22 (R (R (R (R v22 v761 102) v1145 38) (R (R (R (R (R (R (R (R (R (R (R (R v15 (R v186 (R v84 (R (R (R v88 (R v33 (R (R (R v430 v3 83) v42 20) v1031 90) 75) 94) v87 12) v278 95) 93) 32) 2) v141 5) v6 692) v80 713) v38 887) v52 897) v43 949) v51 17) v57 33) v142 9) v184 78) v20 86) 56) v271 74) 102) v1145 38) v158 124
    have v962:= R v153 v1080 118
    have v12:= R (R (R v487 v44 5) v45 9) v28 713
    have v19:= R (R (R (R (R (R (R v15 (R v6 (R v96 (R (R v188 (R v187 (R v204 (R (R v313 v846 29) v191 785) 784) 764) 744) (R v111 (R v257 (R v316 (R v847 (R (R (R v120 (R v40 v950 755) 734) v226 29) v112 15) 45) 866) 846) 826) 805) 723) 713) 692) v848 17) v849 806) v851 5) v602 33) v850 9) (R (R (R (R v487 (R (R (R (R (R (R (R (R v366 (R v40 (R v76 (R v69 (R v191 (R v111 (R v257 (R v316 (R v847 (R (R v428 v112 15) v229 14) 45) 866) 846) 826) 805) 785) 765) 755) 734) v602 33) v133 735) v172 756) v97 776) v173 786) v849 806) v848 17) 713) v851 5) v850 9) v130 78) 93
    have v1060:= R (R (R v449 v98 46) v486 58) v61 10
    have v775:= R v489 v36 34
    have v50:= R (R v935 v525 26) v197 90
    have v708:= R (R (R v896 v897 75) v60 116) v46 108
    have v327:= R v168 (R v419 v104 106) 108
    have v666:= R (R v336 v1023 98) v138 108
    have v700:= R v951 (R v822 (R v473 v4078 30) 54) 22
    have v1248:= R v273 (R v185 (R v268 v481 121) 122) 118
    have v1257:= R (R v238 v261 86) v24 90
    have v1041:= R v898 v60 116
    have v1099:= R (R (R v236 v866 164) v35 34) v61 10
    have v876:= R (R v170 v1278 59) v412 124
    have v1103:= R (R v296 v232 122) v46 108
    have v1038:= R (R v195 v717 26) v484 27
    have v807:= R v148 v29 36
    have v1128:= R v21 v149 36
    have v762:= R (R (R v63 (R (R v92 v708 76) v28 713) 702) v44 5) v45 9
    have v764:= R (R (R v63 (R (R v92 (R (R v762 v763 20) v46 108) 76) v28 713) 702) v44 5) v45 9
    have v1152:= R (R (R v63 (R (R v92 (R v196 (R (R (R (R v123 (R (R v23 v104 106) v35 42) 34) v220 4) v6 692) v50 18) 82) 76) v28 713) 702) v44 5) v45 9
    have v1151:= R v7 v349 94
    have v1161:= R (R (R v63 (R (R v92 v1151 76) v28 713) 702) v44 5) v45 9
    have v1157:= R v68 (R (R v12 (R v71 (R (R (R v155 (R v304 (R (R v218 v1 16) (R v12 (R v155 (R v304 (R v71 (R (R (R (R (R v1155 (R (R v58 (R v7 (R (R (R v67 (R (R v408 v417 54) v193 46) 62) v658 30) v24 126) 94) 90) (R v12 (R v71 (R (R (R v163 v597 43) v16 140) v2 4) 12) 2) 32) 22) v31 26) v346 190) v0 116) v1156 58) 12) 27) 83) 2) 10) 27) 83) v16 140) v2 4) 12) 2) (R v12 (R v68 (R v196 (R v140 (R (R (R (R v140 (R (R v12 (R (R v21 (R v1152 (R (R (R v23 v214 87) v429 42) v104 106) 10) 36) v764 100) 2) v3 75) 83) (R (R (R v123 (R (R (R v23 (R v747 v158 108) 106) v81 42) v6070 74) 10) (R (R (R v21 (R (R v336 v297 116) v46 108) 100) v36 36) v6065 98) 34) v2 4) 12) v3 75) v50 18) 83) 82) 38) 2) 76) 38
    have v1160:= R v1157 (R (R v21 (R (R v1157 (R (R v21 (R v764 (R v12 (R (R (R (R v21 v763 100) v59 36) (R (R (R v23 (R v1159 v563 28) 42) v138 106) v108 4) 108) v16 140) 2) 12) 100) v59 36) 20) (R v763 v46 108) 76) 100) v59 36) 20
    have v766:= R (R v1160 (R (R v12 (R v764 (R (R (R (R (R v1160 (R (R (R v67 (R (R v23 v1159 42) (R (R (R (R (R (R v23 (R v562 v81 10) 42) v909 106) (R (R v587 v480 98) v1398 36) 34) v1158 36) v46 108) v0 116) 76) 62) v252 126) v0 116) 102) v326 170) v765 28) v16 140) v2 4) 12) 2) v666 106) 102) v0 116
    have v221:= R (R v12 (R (R v21 (R (R v196 (R v140 (R (R (R v1161 (R v1152 (R (R (R (R v63 (R v92 (R v33 v6032 74) 76) 702) v44 5) v45 9) v28 713) 10) 32) (R (R v21 (R (R (R (R v21 (R (R v12 (R (R (R (R v155 (R v304 (R v71 (R v163 v401 43) 12) 27) 83) v16 140) v765 28) v34 4) 2) v59 20) 36) v766 100) (R v140 (R (R (R (R v129 (R (R (R v182 v5817 32) (R (R v163 v874 43) v293 31) 95) v493 155) 27) v25 91) v0 116) v415 19) 83) 76) v59 20) 36) v766 100) 12) v3 75) 83) 82) v59 20) 36) v766 100) 2) (R (R (R (R (R (R v14 (R v304 (R v21 (R (R (R (R (R v454 (R (R v163 (R v71 (R v401 v82 4) 12) 43) v46 76) 108) v44 5) v6 692) v45 9) v28 713) 100) 27) 83) v0 116) v201 20) v765 28) v16 140) v66 36) 56
    have v1180:= R v129 v25 91
    have v1184:= R (R (R (R v163 (R (R (R (R (R v71 (R (R v1180 v597 27) v82 4) 12) v44 5) v6 692) v28 713) v45 9) 43) v4 116) v370 20) v16 140
    have v391:= R v71 (R (R (R (R v71 (R (R v23 (R v71 (R (R (R (R v1183 v44 5) v6 692) v28 713) v45 9) 12) 42) (R v1180 v77 27) 28) 12) v4 116) v16 140) v1 16) 12
    have v341:= R (R (R (R (R v71 (R (R v21 (R (R (R v29 (R (R (R (R v7 (R v15 (R v71 (R (R (R (R (R (R (R (R v507 (R v86 (R v129 (R (R (R (R v25 (R v79 (R v58 (R (R v824 v520 89) v6689 123) 90) 82) 116) v178 26) v607 75) v304 83) 91) 28) 11) v218 27) v242 10) v82 4) v44 5) v6 692) v28 713) v45 9) 12) 2) 94) v16 140) v1 16) v1184 32) 34) v10 164) v221 52) 36) v82 4) 12) v44 5) v6 692) v28 713) v45 9
    have v925:= R v68 v878 38
    have v1197:= R v391 (R v341 (R (R (R v213 v5 116) (R v341 (R (R (R (R (R (R (R (R v71 (R (R v63 (R v1155 (R (R v12 (R v92 (R v364 v31 10) 12) 2) v178 28) 26) 702) v82 4) 12) v44 5) v6 692) v28 713) v45 9) (R v341 (R (R v391 (R (R (R v71 (R (R (R (R (R (R (R v1190 (R v727 v138 108) 34) (R (R v341 (R (R v391 (R (R v67 (R (R v341 (R (R v391 (R (R (R (R v71 (R (R (R (R (R (R v1190 (R v336 v1189 98) 34) v82 4) v44 5) v6 692) v28 713) v45 9) 12) v221 52) v10 164) v138 108) 106) v60 116) 100) (R (R v925 v666 102) v1191 34) 35) 62) v219 166) 106) v60 116) 100) (R v341 (R (R (R v391 (R (R v336 (R v391 (R v341 (R (R (R (R (R (R v6902 (R (R (R v13 v60 116) (R (R v14 (R (R v71 (R (R (R (R (R (R (R (R (R v238 v585 114) (R v12 (R (R (R (R v304 (R v123 (R v402 (R (R (R (R v6865 (R v298 v6864 89) 25) v293 31) v6869 74) v77 28) 95) 10) 27) v24 94) v25 91) v1106 26) 2) 90) v493 155) v82 4) v44 5) v6 692) v28 713) v45 9) v1 16) 12) v6894 19) 83) v6897 18) 82) v6901 59) 123) v608 122) v138 108) v1184 32) v1191 34) v60 116) 100) 106) 98) v138 108) 106) v60 116) v6929 86) 100) 126) 35) v82 4) v44 5) v6 692) v28 713) v45 9) 12) v221 52) v10 164) 106) v60 116) 100) 22) v16 140) v60 116) 100) 36) v138 108) 100) 106
    have v222:= R (R (R (R (R v21 (R (R (R v71 (R v1197 (R (R v21 (R (R v21 v213 100) (R v71 (R (R (R (R (R (R v23 (R v1183 v1 16) 42) v138 106) v44 5) v6 692) v28 713) v45 9) 12) 108) 100) v563 28) 20) 12) v16 140) v60 116) 100) (R v71 (R v1197 (R (R (R (R (R (R v364 (R (R (R (R (R (R (R v15 v1128 2) v10 164) v44 5) v6 692) v28 713) v45 9) v1198 100) 10) v16 140) v221 52) v82 4) v6 692) v563 28) 20) 12) 36) v28 713) v44 5) v45 9
    have v306:= R v222 (R (R (R (R (R (R (R v222 (R (R (R v21 (R (R v12 (R v29 (R (R (R v68 (R v23 (R v140 (R (R (R v196 (R (R (R (R v747 (R v128 (R (R v215 v1136 118) v254 90) 22) 74) v20 86) v158 108) v4 116) 82) v3 75) v778 56) 83) 106) 102) v35 42) v516 38) 34) 2) (R v222 v7179 76) 20) 36) v10 164) v221 52) 76) v82 4) v44 5) v6 692) v28 713) v45 9) (R (R v454 v1158 36) v46 108) 100) 76
    have v787:= R (R (R (R (R v21 (R (R (R v23 v439 42) v243 106) v220 4) 36) v6 692) v28 713) v45 9) v44 5
    have v1269:= R v730 v46 108
    have v1283:= R (R v762 v306 12) (R (R v222 v749 76) v1198 36) 20
    have v1282:= R v67 v211 126
    have v332:= R (R (R (R (R v15 (R v222 (R (R (R v21 (R (R (R (R (R (R (R v29 (R (R v23 (R (R (R v63 (R (R v140 (R (R (R (R (R (R v15 (R (R (R (R (R (R (R v58 (R (R v21 (R (R (R (R (R v68 (R (R (R v128 (R v1282 (R (R (R (R v134 v107 58) v453 28) v601 18) v352 30) 62) 22) v20 86) v1128 10) 102) v883 38) v465 154) v10 164) v220 4) 36) v1283 100) 26) (R (R v222 (R (R v129 (R (R v222 (R (R (R v787 v10 164) v221 52) v306 12) 76) v1269 100) 91) (R v222 (R (R (R (R v787 (R v222 (R (R (R (R (R (R (R v23 (R v762 (R v163 (R (R (R (R v67 (R v7947 v116 58) 62) v119 126) v370 32) v166 59) 43) 20) 42) v367 106) v37 188) v221 52) v306 12) (R (R v222 (R (R (R v63 (R (R (R v222 (R (R (R (R (R v182 (R (R v58 (R (R (R v129 (R v140 (R v196 (R v1161 v7912 75) 82) 83) 91) v198 27) v453 20) 26) v787 90) 95) v91 32) v10 164) v221 52) v306 12) 76) (R (R v129 (R v708 v557 20) 27) v1269 91) 100) v28 713) 702) v44 5) v45 9) 76) v306 12) 28) v46 108) 76) 100) v10 164) v221 52) v306 12) 76) 27) 76) v306 12) 90) v221 52) v6 692) v28 713) v45 9) v44 5) 2) v6 692) v28 713) v45 9) v44 5) v370 32) 20) (R v896 v3 75) 83) 702) v306 12) v158 108) 106) v35 42) 34) v10 164) v220 4) v6 692) v28 713) v45 9) v44 5) 36) v1283 100) v221 52) 76) 2) v6 692) v28 713) v45 9) v44 5
    have v987:= R v1011 v31 10
    have v794:= R (R v154 v207 24) v91 28
    have v906:= R v123 v183 34
    have v903:= R (R v441 (R v240 v435 94) 78) v1032 110
    have v545:= R (R v208 (R (R v410 v31 26) v81 42) 2) (R (R (R v981 v4024 26) v4026 9) v81 2) 42
    have v1276:= R v123 v429 10
    have v455:= R v793 (R v236 v10 164) 176
    have v984:= R v291 (R v625 (R v496 v16 176) 140) 42
    have v920:= R v364 v149 10
    have v416:= R (R v920 v10 164) v16 140
    have v224:= R v516 (R v272 v10 176) 164
    have v1105:= R (R (R v675 v193 46) v417 54) v36 34
    have v302:= R (R (R v63 v1056 9) v1057 692) (R (R (R (R v576 (R v1199 (R v7008 v1194 681) 671) 265) v1056 9) v1057 692) v4464 2) 5
    have v438:= R (R (R v86 v178 28) v31 10) v2 4
    have v679:= R (R (R (R v276 (R v39 (R v264 v281 27) 43) 11) v625 42) v2 4) v1 16
    have v1265:= R v438 v1165 140
    have v536:= R (R (R (R v26 (R v239 v416 176) 36) v2 4) v406 124) v1051 52
    have v1260:= R v27 v1022 43
    have v985:= R v103 (R (R v272 (R (R (R v992 (R v879 (R v48 (R (R v171 v740 86) v549 22) 118) 54) 10) v219 166) v16 140) 176) v193 46) 38
    have v626:= R v85 v416 176
    have v440:= R v41 (R (R (R v626 v0 52) v2 4) v1 16) 116
    have v995:= R (R v536 (R (R v118 (R (R v438 (R (R v48 (R (R (R v217 (R v103 v272 38) 62) v644 102) v90 126) 118) v16 176) 140) v1 16) 26) (R (R (R (R (R (R v103 (R (R v984 (R v217 (R (R (R (R v240 (R v84 v347 78) 110) (R (R v156 v1845 94) v813 125) 93) v90 118) v282 122) 126) 106) v985 62) 38) v20 102) v203 94) v2 4) v1 16) v440 36) 90) 60) v440 36
    have v997:= R (R (R (R (R (R (R v171 (R (R v536 (R (R (R v118 (R v438 (R (R (R v1106 v237 18) v2 4) (R (R (R v987 v988 154) v352 30) v107 58) 34) 140) 26) (R v985 (R (R (R v291 (R v174 (R (R (R v992 (R (R v48 (R (R (R v650 v996 108) v3404 98) v3406 110) 118) v670 74) 10) (R v171 (R (R (R (R v377 (R (R (R (R v174 (R v171 (R (R (R v84 (R (R (R v821 (R (R (R (R v8609 v8610 29) v923 89) (R (R (R (R v21 (R v171 (R v6205 v6206 21) 22) 23) v1556 117) v1558 86) v1560 87) 85) v278 95) 21) v990 125) v348 94) 93) v396 54) v184 78) 22) 121) v695 117) v991 150) v223 24) 23) v75 115) v89 114) v624 30) 22) 140) v537 122) 121) 106) v695 117) (R (R v472 (R v1119 v241 188) 140) v2 4) 42) 102) 90) v2 4) 60) v1 16) 22) v995 86) v440 36) v0 52) v4 124) v75 115) v89 114
    have v1083:= R (R (R v842 v206 31) v8 16) v127 24
    have v577:= R (R (R v920 v115 164) v241 140) v2 4
    have v456:= R (R v41 (R (R (R v536 (R (R v217 (R (R (R (R v148 (R v291 v625 42) 12) (R (R v118 (R (R (R (R (R v185 v282 122) v24 94) (R v88 (R (R (R v185 v621 125) v856 110) v347 78) 95) 110) v282 122) v24 94) 90) v438 26) 106) (R (R (R v217 (R (R (R (R (R (R v536 (R (R (R v171 (R v118 (R (R (R (R v48 (R (R v812 (R (R v103 (R (R (R (R (R (R (R (R v291 v673 42) v1 16) (R v650 (R v3359 v3360 105) 122) 106) (R v103 (R (R (R v103 (R v1009 v183 34) 38) v169 46) v81 10) 38) 42) (R v4326 v234 78) 74) v533 110) v996 108) (R (R v284 (R v103 (R v889 v646 34) 38) 2) (R v889 (R (R v233 v649 2) v4980 38) 34) 36) 98) 38) v360 54) 121) v225 102) 118) v2 4) v31 10) v237 18) 26) 22) (R (R v119 (R v27 (R v62 v317 27) 43) 32) (R v518 v24 94) 91) 90) v241 188) 60) v995 86) v0 52) v4 124) v75 115) v89 114) 126) v997 62) v440 36) 140) v310 125) 126) v997 62) 60) v1 16) v440 36) 116) v320 100
    have v315:= R (R v13 v181 20) v50 82
    have v752:= R v539 v30 83
    have v426:= R v302 v92 702
    have v382:= R v302 (R (R v92 (R (R v262 v399 74) v31 12) 76) v31 12) 702
    have v379:= R v302 (R (R v319 (R v971 (R (R (R (R (R (R v873 v187 744) v204 764) v620 784) v969 804) v229 45) v970 78) 14) 722) (R (R (R (R (R v319 v411 722) (R v187 (R v204 (R (R v620 (R v619 v618 825) 804) v617 845) 784) 764) 744) (R v971 (R v616 v226 45) 29) 865) v205 15) v999 14) 29) 702
    have v461:= R v7 v348 94
    have v860:= R v123 v81 10
    have v703:= R (R (R (R v218 v149 10) v10 164) v16 140) v2 4
    have v1117:= R v26 (R (R v22 v1105 38) v2 4) 36
    have v564:= R v85 v703 176
    have v1110:= R (R v26 v564 36) v1 16
    have v543:= R v250 v279 87
    have v1116:= R v144 v870 32
    have v754:= R v456 (R (R (R (R v41 (R (R (R v106 v1110 27) v4 124) v0 52) 116) v320 100) (R (R (R v25 (R (R (R (R v79 (R (R v543 (R (R (R (R v145 v1116 26) v140 124) v30 83) (R (R (R v72 (R (R v48 (R (R (R (R (R (R v402 (R v519 v520 89) 94) (R v544 (R v1117 (R v1055 v695 117) 102) 62) 123) v30 83) v255 95) (R (R v54 (R v475 v55 176) 150) v5298 30) 32) v561 54) 118) v223 24) 22) v1110 27) v329 86) 90) 23) v89 114) 82) v155 52) v290 100) v140 124) 116) v752 18) v30 83) 91) (R v456 (R (R (R (R v106 v406 124) v484 27) v144 91) v900 32) 28) 20) 28
    have v1121:= R (R (R v402 v348 94) v278 95) v184 78
    have v309:= R v456 (R v754 (R (R v41 (R v456 (R v754 (R (R (R (R (R v195 (R (R v160 (R (R v62 (R (R (R (R v102 v119 126) (R v73 v1105 38) 62) (R v456 (R v754 (R (R (R (R v195 v1121 90) v178 26) v151 32) v77 27) 60) 28) 102) v0 52) 36) v5 100) 22) v312 86) 90) v178 26) v151 32) v2 4) v77 27) 60) 28) 116) (R v144 v151 32) 91) 60) 28
    have v1170:= R (R v106 (R v145 v378 26) 27) (R (R v195 v178 26) v77 27) 60
    have v532:= R (R (R (R (R v507 v1024 11) v149 10) v2 4) v10 164) v16 140
    have v1098:= R v253 v312 90
    have v1100:= R (R v41 (R (R (R (R (R v148 (R (R (R v110 (R (R v807 (R (R (R (R v65 (R (R v251 (R v48 (R v812 (R (R v231 v852 54) (R (R (R v185 v811 94) (R (R (R (R v175 v1059 102) v322 126) v732 38) v4483 62) 110) v481 122) 46) 121) 118) 22) (R (R v492 v90 118) v261 94) 86) 38) v310 125) v225 102) v311 166) 164) (R (R v110 (R (R v65 v225 102) (R v148 (R v105 v36 2) 36) 38) 126) v309 12) 34) 126) (R (R (R v148 (R (R (R v807 v479 164) (R (R v806 (R v148 (R (R (R (R v65 (R (R (R v251 (R (R (R (R v85 (R (R v54 (R (R (R v402 v64 32) v691 94) v278 95) 30) v55 150) 176) v396 54) v184 78) v223 24) 22) (R (R v65 v20 102) v309 12) 86) v202 18) 102) v224 38) v0 52) v34 4) 36) 23) v309 12) 34) v34 4) 36) v0 52) v309 12) 62) v34 4) 36) v0 52) v75 115) v309 12) (R v186 v8 32) 16) 116) v320 100
    have v248:= R v41 (R (R (R v148 (R (R (R v159 (R v236 (R (R (R (R v251 (R (R v110 (R v48 (R (R (R v65 v589 38) v561 54) v225 102) 118) 126) (R (R v148 (R (R v236 (R (R (R v70 (R (R (R v373 (R v397 (R (R v267 v1081 27) v144 91) 59) 28) v455 32) v116 58) 60) v4 124) v115 188) 164) v0 52) 36) v5 100) 62) 22) (R (R (R v148 (R (R (R v159 (R v236 (R (R (R v70 (R (R (R (R v110 (R (R (R (R v273 (R v156 (R (R (R (R v1098 v1099 26) v627 32) v1006 58) v322 46) 122) 110) v261 94) v90 118) v136 125) 126) (R v148 (R v159 (R (R v1098 (R v148 (R v159 (R (R v1099 v486 58) v98 46) 42) 36) 26) v455 32) 42) 36) 62) v75 115) v89 114) 60) v4 124) v10 176) 164) 42) v1100 106) v0 52) 36) v5 100) v309 12) 86) v35 34) v311 166) 164) 42) v1100 106) v0 52) 36) v5 100) v309 12) 116
    have v1244:= R v62 (R v118 (R (R (R v771 (R (R v134 v354 154) v198 28) 188) v107 58) v31 10) 26) 27
    have v1185:= R (R (R v269 v714 188) (R v987 v354 154) 34) v107 58
    have v1249:= R (R (R (R (R v73 (R v164 (R v771 v1185 188) 26) 27) v224 38) v2 4) v1170 28) v1 16
    have v773:= R v26 (R (R v22 v20 102) v224 38) 36
    have v471:= R (R (R (R (R v217 (R (R v175 (R v516 v914 164) 38) v20 102) 36) v2 4) v0 52) (R v248 (R (R (R (R (R v774 (R (R v773 (R (R (R (R (R (R (R (R v773 (R (R v248 (R (R v291 (R (R v103 (R v272 (R (R (R v373 (R v118 (R (R v669 v254 74) v668 122) 90) 58) v269 26) v37 188) 176) 38) v20 102) 106) (R (R (R (R (R (R v773 (R v248 (R (R (R (R v179 (R (R (R (R v164 (R (R v269 v1185 188) v230 30) 26) v2 4) v151 28) (R (R (R (R v88 v203 94) (R (R (R (R (R (R v941 (R v4373 v4374 74) 122) (R v669 (R (R v588 v537 121) v6775 25) 122) 89) v733 93) v254 74) v329 91) v6783 26) 95) v203 94) v157 82) 90) 106) v20 102) v224 38) v1188 20) 76) 60) v152 16) v4 124) v5 100) v0 52) v2 4) 36) 76) v151 28) 60) v152 16) v4 124) v5 100) v0 52) v2 4) (R (R (R (R v1119 (R (R (R v103 (R (R (R v287 v803 46) v116 58) v183 34) 38) v757 170) v20 102) 188) v455 36) v6827 106) v81 10) 42) v151 28) 60) v152 16) 32) v4 124) v5 100) v2 4) v0 52) 76) 62) v5 100
    have v779:= R v7 (R (R (R v7 (R v4717 v335 93) 94) v753 78) v285 30) 94
    have v1285:= R (R v738 (R v966 (R v149 v115 164) 10) 188) v77 28
    have v785:= R (R (R v160 (R v147 v1285 43) 27) v2 4) v1 16
    have v1263:= R v779 v348 90
    have v470:= R (R (R (R (R v518 (R (R v430 v30 83) (R v79 (R (R v824 (R v1471 v1472 95) 123) v520 89) 82) 90) 94) v8701 27) v124 75) v30 83) v1188 20
    have v796:= R v85 v265 176
    have v786:= R v1285 v2 4
    have v797:= R (R v217 (R (R (R v137 (R (R v102 (R v49 v786 43) 27) v0 52) 60) v1 16) v4 124) 36) (R (R (R (R (R (R v7 v1263 94) v471 86) (R (R (R (R (R (R v72 v1117 22) v761 102) v0 52) v4 124) v471 86) (R v248 (R (R (R (R v62 (R v377 (R v171 (R (R (R v794 v796 160) v64 30) v206 31) 22) 23) 27) (R v248 (R (R (R (R v785 (R (R v785 (R (R v1249 v761 102) v64 30) 22) (R (R (R (R (R v794 (R (R v88 v348 94) v293 95) 31) v1020 160) v396 54) v64 30) v207 24) 90) 22) v152 16) v2 4) v470 91) 76) 36) v152 16) v470 91) 76) 60) 32) v0 52) v4 124) v471 86) 62
    have v300:= R v41 (R (R (R v248 (R (R v797 v144 91) (R v797 v470 91) 32) 76) v471 86) v5 100) 116
    have v1074:= R v248 (R v300 v4484 126) 76
    have v692:= R v300 v225 126
    have v689:= R (R (R (R v924 v692 102) v1074 32) (R v300 v161 126) 86) v1074 32
    have v961:= R (R v454 (R (R v41 v701 56) v297 116) 36) v46 108
    have v303:= R v861 v1175 33
    have v1026:= R v865 v1175 33
    have v1030:= R (R (R (R (R v154 v235 30) v206 31) v8 16) v643 28) v207 24
    have v781:= R (R (R (R v86 v149 10) v418 164) v991 140) v400 4
    have v1266:= R (R (R (R v29 (R v86 v4917 140) 164) v612 10) v202 34) v6684 4
    have v292:= R (R (R v441 v7466 78) v7473 90) v6765 106
    have v989:= R (R (R v308 v360 126) v561 22) v740 86
    have v926:= R (R (R v249 v931 126) v4650 42) v715 62
    have v1025:= R (R v501 v181 18) v108 4
    have v266:= R v516 v34 4
    have v18:= R (R v300 (R v41 (R (R (R (R v26 (R (R (R (R v22 (R v266 (R (R (R v48 (R (R (R (R (R v150 (R v589 v35 34) 42) v361 106) v989 54) v533 110) v131 94) 118) v534 86) v311 166) 164) 38) v225 102) v0 52) v75 115) 36) v5 100) v4 124) (R v300 (R (R v7 (R (R v131 v692 102) v161 86) 94) (R v41 (R (R (R v300 (R (R (R v300 (R (R (R v924 v161 86) (R v41 (R (R (R v300 (R (R (R (R (R (R v248 (R (R (R v48 (R (R (R (R v27 (R v62 (R (R v966 (R v291 v81 42) 10) v361 106) 27) 43) v131 94) v470 91) v533 110) 118) v534 86) v2 4) 76) v1 16) v75 115) v225 102) v4 124) v0 52) 126) v689 62) v5 100) 116) 32) v225 102) 126) (R (R (R (R (R (R (R (R (R v48 (R (R (R (R (R (R v100 v714 188) (R v843 v36 38) 34) (R v185 (R v273 (R v268 v4512 121) 118) 122) 58) v361 106) v131 94) v533 110) 118) v534 86) v692 102) v91 28) v2 4) v689 62) v0 52) v4 124) v5 100) 36) v136 125) 126) v89 114) v75 115) 116) 32) 126) 60) 116) 126) v689 62
    have v180:= R v18 (R (R v85 (R (R (R (R (R (R (R (R (R v86 (R v276 (R (R (R v420 (R v286 v884 83) 19) v5108 75) v612 18) 11) 10) v476 148) v16 140) v2 4) v1 16) v477 24) v244 76) v201 52) v563 28) 176) v1 16) 56
    have v956:= R v123 v425 34
    have v53:= R (R (R v18 (R (R v85 (R (R (R (R (R (R (R (R v679 v16 140) (R v109 (R v186 v295 32) 36) 106) v25 91) v5 116) (R (R (R (R (R (R (R v13 (R v7 (R (R (R (R (R (R v249 (R v307 v1142 22) 62) v375 24) v459 30) v50 18) v109 106) v194 87) 94) 82) v87 32) (R v13 (R (R v132 (R (R v395 v671 114) v20 102) 98) v109 106) 82) 86) v95 126) v701 36) v5 116) v55 150) 76) (R (R v13 (R v956 v50 18) 82) v81 10) 42) v2 4) v5 116) 176) v1 16) 56) v180 20) (R v186 v91 32) 28
    have v1240:= R (R v62 (R (R v377 (R (R (R v7 (R (R (R (R (R v118 (R (R (R v832 (R (R v118 (R v171 (R (R (R v681 (R v134 v974 154) 150) v352 30) v139 54) 22) 26) (R (R v103 v20 102) v193 38) 86) 46) v107 58) v31 10) 26) v547 90) v335 93) v459 30) v572 126) 94) v87 32) v324 24) 23) v77 28) 27) v760 54
    have v1239:= R (R (R (R v171 (R v1236 (R (R (R (R v154 v206 31) v64 30) v152 16) v356 160) 150) 22) v324 24) (R (R v118 (R (R (R (R (R v943 v230 30) v152 16) v107 58) v31 10) v2 4) 26) v56 90) 86) v77 28
    have v1243:= R v118 (R v438 v458 140) 26
    have v1246:= R v1239 v87 76
    have v1247:= R v13 (R (R v171 v409 86) v490 22) 82
    have v463:= R (R (R v62 (R (R (R (R v217 (R (R v18 (R (R (R (R v1243 (R v217 (R (R v18 (R (R (R (R (R (R v88 (R v103 (R v984 (R v1248 v856 110) 106) 38) 95) v136 125) v121 102) v24 94) v199 114) v368 115) 56) v1 16) 126) 90) (R (R v13 (R (R v153 v323 118) v119 90) 82) v87 32) 76) v1 16) v180 20) 56) v77 28) 126) v53 100) v1247 18) (R (R (R (R (R v62 (R (R v377 (R (R v18 (R (R (R (R (R (R v118 (R (R (R (R v943 v31 10) v2 4) (R v7 v285 94) 30) v107 58) 26) v461 90) (R v377 (R v62 (R (R (R v7 (R (R (R v1244 v547 90) v335 93) v459 30) 94) v778 124) v1246 32) 27) 23) 76) v1246 32) (R (R v18 (R (R (R v1243 (R v18 (R (R (R v377 (R v62 (R (R v461 v1239 32) v1240 76) 27) 23) v53 100) v180 20) 56) 90) v1240 76) v1 16) 56) v53 100) 52) v1 16) 56) v180 20) 23) v77 28) 27) v53 100) v1247 18) v180 20) v53 100) 62) 27) v180 20) v53 100
    have v964:= R v18 (R v461 v87 32) 56
    have v1253:= R v18 (R v463 (R (R (R (R (R v7 (R (R (R (R v779 (R v1249 v20 102) 86) v964 90) v459 30) v572 126) 94) v87 32) v778 124) v53 100) v66 52) 36) 56
    have v662:= R v73 v1121 102
    have v782:= R (R v18 (R (R (R (R (R v195 (R v626 v178 28) 26) v2 4) v1 16) v53 100) v66 52) 56) v564 27
    have v1256:= R (R (R (R (R v18 (R v463 (R (R (R v782 (R (R (R (R v18 (R v463 (R (R (R (R (R (R (R (R v662 v564 27) (R (R (R (R (R (R (R (R (R (R (R v100 (R v192 (R (R (R (R v154 (R v128 (R v160 v206 27) 23) 31) v54 22) v780 30) v1250 54) 46) 58) v416 176) v781 150) v577 188) (R (R (R (R (R (R v86 v151 28) v152 16) v149 10) v972 164) v3192 140) v2 4) 160) v289 124) v91 28) v2 4) v1 16) v66 52) v375 24) 32) v56 86) v194 87) v180 20) v224 38) v53 100) v66 52) 36) 56) v2 4) v1 16) v1253 76) 90) v53 100) v66 52) 36) 56) v1 16) v1253 76) (R v13 v50 82) 18) v180 20
    have v1255:= R (R (R v7 (R v13 (R (R (R (R (R v153 (R (R v238 v50 18) v414 114) 118) (R (R (R (R v665 (R v175 (R v775 v31 10) 38) 26) v161 126) v20 102) v2 4) 86) v547 90) v50 18) v335 93) 82) 94) v87 32) v66 52
    have v247:= R (R (R v18 (R (R v463 (R (R (R (R v782 (R v18 (R (R (R v463 (R (R (R (R (R (R (R (R v13 (R (R (R (R v102 (R v160 (R (R (R (R (R v73 (R v264 (R v266 (R v775 (R (R v1248 (R (R v879 v322 46) v311 166) 110) v355 54) 10) 164) 106) 38) (R v745 v81 10) 42) v136 125) v121 102) v24 94) 22) 126) v2 4) v564 27) v50 18) 82) v56 86) v199 114) v368 115) v1 16) v66 52) v1255 76) v1256 62) 36) v53 100) v180 20) 56) 90) v1255 76) v1256 62) v66 52) 36) v1 16) 56) v180 20) v53 100
    have v579:= R v247 (R (R (R (R (R (R v62 (R v1260 (R (R v247 (R (R (R v18 (R (R v7 (R (R (R (R v118 (R v1244 (R v779 (R v269 (R (R (R (R v103 v447 38) v20 102) v758 166) v202 34) 188) 86) 18) 26) v461 90) v459 30) v572 126) 94) v87 32) 56) v0 52) v4 124) 116) v53 100) 76) 27) v2 4) v1 16) v53 100) v0 52) v4 124) 116
    have v466:= R v18 (R (R v7 (R (R v1263 (R v18 (R v774 v87 32) 56) 86) v572 126) 94) v87 32) 56
    have v1268:= R v247 (R (R (R (R (R (R (R (R v579 (R (R (R v164 v20 102) (R v247 (R (R (R (R (R (R v579 (R (R v768 (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R v364 (R (R v170 (R (R v47 (R v73 v166 27) 43) v20 102) 59) v241 188) 140) v2 4) v0 52) v4 124) (R (R v149 (R v669 (R (R v373 v668 58) v115 188) 122) 164) v670 74) 10) v329 91) (R (R (R v269 (R v364 v241 140) 188) v31 10) v2 4) 26) v4 124) v0 52) v77 28) v180 20) v224 38) v53 100) v0 52) v2 4) v1 16) 27) v224 38) 36) v53 100) v2 4) v466 76) v1 16) v0 52) 116) 90) v224 38) 36) v53 100) v2 4) v1265 26) v466 76) v1 16) v4 124) v0 52) 116
    have v1267:= R (R (R (R (R (R (R (R v373 (R v54 (R v192 v780 46) 30) 58) v1266 18) v416 176) v781 150) v577 188) v2 4) v1 16) v0 52
    have v340:= R v18 (R v186 v87 32) 56
    have v1270:= R (R v247 (R (R (R (R (R (R v62 v1260 27) v2 4) v1 16) v53 100) v0 52) v4 124) 116) v340 76
    have v1272:= R (R (R v247 (R (R (R v1270 (R v782 (R v1270 (R (R (R v247 (R (R (R (R (R v18 (R (R (R (R (R (R (R (R (R (R v102 (R (R (R (R (R v156 (R v73 (R v264 (R (R (R v565 (R (R v866 v169 46) v600 34) 164) v81 10) v605 58) 42) 38) 122) (R v492 v136 125) 106) v121 102) v24 94) v310 125) 126) v2 4) v434 118) v0 52) v75 115) v89 114) (R (R (R (R v373 (R (R v49 (R (R v156 (R (R v555 (R v156 (R v84 v5681 78) 94) 110) v1153 93) 94) v136 125) 126) (R (R (R (R v249 v1006 42) v605 126) v1475 106) v668 62) 122) 58) v577 188) v786 43) v77 28) 27) v1 16) v53 100) v434 118) 56) v0 52) v75 115) v4 124) v89 114) 116) (R v247 (R (R (R (R (R (R (R v195 (R (R (R (R (R v18 (R v247 (R (R (R v579 (R (R (R v129 v279 87) (R v160 (R (R (R v1267 (R v662 v91 32) 28) v139 54) v324 24) 22) 23) v224 38) 36) v53 100) v0 52) 116) 56) v2 4) v1 16) v466 76) v1268 86) 90) (R (R (R v579 (R v247 (R (R (R (R v18 (R (R (R (R (R (R (R (R v192 (R v373 (R (R (R (R (R v785 v1267 22) v375 24) (R (R (R v279 (R v2759 (R (R v147 v2756 22) v2758 21) 85) 23) v318 95) v214 83) 87) v780 30) v1250 54) 58) 46) v1266 18) v781 150) v577 188) v703 176) v786 43) v77 28) v1 16) 56) v53 100) v0 52) v4 124) 116) 36) v466 76) v1268 86) 27) v1265 26) v466 76) v1 16) v0 52) v4 124) 116) 62) v340 76) 36) 90) 36) v340 76) v0 52) 116) v1 16) v53 100
    have v1271:= R (R (R (R v626 v2 4) v1 16) v1168 76) (R v144 v91 32) 28
    have v143:= R v1272 (R v18 (R (R (R v25 (R (R (R (R (R v79 (R (R (R v217 (R v518 v1257 94) 126) v1271 36) (R v1272 (R (R v18 (R (R (R (R v79 (R v25 (R (R (R (R (R v518 (R v144 (R (R (R (R (R v118 (R (R (R v1236 (R v519 (R v876 v634 188) 123) 150) v520 89) v329 86) 90) v622 27) (R (R (R (R (R v86 v152 16) v870 28) v31 10) v1165 140) v2 4) 26) v91 28) v87 76) 32) 94) v752 18) v255 95) v0 52) v4 124) 116) 82) v30 83) (R v25 (R v1271 v0 52) 116) 36) v53 100) 56) v180 20) 91) 62) 82) v30 83) v89 114) v752 18) v0 52) 116) v180 20) v53 100) 56) 91
    have v1086:= R (R v174 (R v216 v687 122) 121) v628 123
    have v684:= R v928 v232 122
    have v1294:= R v147 v20 86
    have v682:= R v239 (R (R (R v18 (R (R (R (R (R (R (R (R (R (R (R (R v679 (R v264 (R (R v956 v81 10) v3010 18) 42) 28) v2 4) v244 76) v680 106) v4 116) v16 140) (R (R (R (R v216 v412 123) (R (R v519 (R v3517 v3 75) 83) (R v402 v4029 94) 89) 122) v412 123) v255 95) 91) v42 32) v4 116) (R (R (R v679 v484 28) v3027 91) v244 76) 27) v16 140) v680 106) 56) v4 116) v143 60) 176
    have v965:= R v239 (R (R v18 (R (R (R (R (R (R (R (R (R v18 (R (R (R (R (R v217 (R v102 (R (R v532 v30 83) v74 52) 91) 36) (R (R v18 (R (R (R (R (R v62 (R (R v662 v224 38) v74 52) 36) (R (R (R (R (R (R (R (R v7 (R (R (R v171 (R (R v54 v181 18) v139 54) 22) v658 30) v312 86) 94) v477 24) (R v532 v74 52) 36) v30 83) v1 16) v244 76) v42 32) v55 150) 91) v2 4) v1 16) v42 32) 56) v682 100) 62) v1 16) v684 126) v244 76) 56) v682 100) v143 60) (R v218 (R (R (R v27 (R v29 v74 52) 36) v242 34) (R v401 v484 28) 43) 10) 27) v10 164) v16 140) v2 4) v1 16) v244 76) 56) v682 100) 176
    have v442:= R v239 (R (R (R (R v14 (R (R v18 (R (R (R (R (R (R (R (R v963 (R (R v174 v962 117) v687 121) 122) v964 76) v199 114) (R v368 v6467 116) 115) v4 116) (R (R (R (R (R (R (R v13 (R (R (R (R v102 (R v160 (R v798 v139 54) 22) 62) v55 150) (R (R (R (R (R (R (R v218 (R (R v249 (R v307 (R (R v307 (R v249 v798 62) 22) v139 54) 22) 62) v81 42) 10) v961 76) v680 106) v2 4) v1 16) v16 140) v55 150) 27) v50 18) 82) v375 24) v194 87) v56 86) v25 91) v4 116) v684 126) 100) v965 20) v143 60) 56) (R v535 (R (R (R (R (R (R v88 (R v131 v203 86) 94) v967 95) v968 102) v433 121) v199 114) v3 75) 123) 106) 83) v143 60) v965 20) v4 116) 176
    have v1003:= R v928 v282 122
    have v1015:= R v239 (R (R (R (R (R (R (R v18 (R (R (R (R v379 (R (R (R (R (R (R v26 (R (R (R (R v13 (R v14 (R (R v72 (R (R (R (R v250 (R (R (R (R v150 (R v860 v861 34) 42) v491 33) v2 4) (R v1004 (R (R v137 (R (R v22 (R v72 (R v878 v36 34) 22) 38) (R v700 (R (R (R (R v513 (R (R (R v376 (R v968 v697 121) 907) v1000 51) v1001 50) 52) v698 53) v1002 55) v139 54) 21) 102) 62) v1003 126) 7) 106) 23) v3 75) v50 18) v375 24) 22) v194 87) 83) 82) v56 86) v199 114) (R v26 (R (R (R (R v532 (R (R v106 v30 91) v703 27) 83) v74 52) v244 76) v1 16) 36) 20) 36) (R (R (R (R (R (R (R (R (R (R (R v18 (R (R (R (R v379 (R (R (R (R (R (R (R v13 (R (R (R (R v150 v860 42) v50 18) (R v132 v480 98) 34) v109 106) 82) (R (R v18 (R v927 v244 76) 56) v442 124) 20) v2 4) v143 60) v442 124) (R (R (R (R (R (R v13 (R (R (R v106 (R v72 (R (R (R v250 (R v218 (R (R (R v150 (R v1004 (R (R v137 (R v699 (R v700 (R (R (R (R v513 (R (R (R v376 (R v960 v697 121) 907) v1000 51) v1001 50) 52) v698 53) v1002 55) v139 54) 21) 102) 62) v1003 126) 7) 106) v242 34) (R (R v218 v81 10) v400 4) 42) 10) 23) v50 18) v375 24) 22) 27) v194 87) v368 115) 82) v56 86) v25 91) v199 114) v701 76) v443 20) 36) v2 4) 886) v538 17) v491 33) v1 16) 56) v245 929) v38 887) v52 897) v43 949) v442 124) v143 60) v16 140) v219 166) v55 150) v510 184) 100) v510 184) v55 150) v219 166) v2 4) 886) v538 17) v491 33) v1 16) 56) v245 929) v38 887) v52 897) v43 949) v442 124) v143 60) 176
    have v274:= R v239 (R (R (R (R v26 (R v1015 (R (R v18 (R (R (R v379 (R (R (R (R v29 (R v712 (R (R (R (R (R v303 (R v22 (R v376 (R (R v137 (R v22 (R (R (R v825 v282 122) v24 94) v126 118) 102) 126) (R (R v363 (R v26 (R (R (R (R (R v709 (R (R (R v250 (R v1016 (R v84 v5001 93) 95) 87) (R (R v513 v1017 55) v324 24) 23) v3881 54) 53) v685 117) v710 51) v245 929) v43 949) 36) 43) v184 78) 62) 907) 102) 106) v711 50) v89 114) v75 115) v266 38) 35) 34) v510 184) v10 164) v2 4) 886) v538 17) v491 33) 56) v0 52) 116) 36) (R v1015 v5 116) 100) v442 124) v143 60) 176
    have v1120:= R v239 (R (R (R (R (R (R (R v18 (R (R (R (R v196 (R (R (R (R (R (R v195 (R v218 (R (R v545 (R (R (R v665 (R (R (R v73 (R (R v14 v60 116) v30 83) 91) (R v233 (R (R (R (R (R v63 (R (R v92 (R (R (R v13 (R (R (R (R v164 (R (R (R v13 (R (R v336 (R v395 (R (R (R (R v63 (R v92 (R (R (R (R (R (R (R (R v63 (R v92 (R v296 (R v1176 v77 28) 60) 12) 702) v83 5) v93 9) v94 713) v60 116) v1181 122) v458 140) v1 16) 12) 702) v83 5) v93 9) v94 713) 106) 98) v648 114) 82) v60 116) v571 76) 90) (R (R (R (R (R v63 (R v92 (R v233 (R (R (R (R (R (R (R (R (R (R (R v63 (R (R v92 (R v1176 v378 28) 12) v571 76) 702) v83 5) v93 9) v94 713) (R v13 (R v394 v1177 18) 82) 140) v727 34) v60 116) v82 4) v342 692) (R (R (R (R v63 (R v92 (R (R (R (R v1174 v458 140) v1 16) v82 4) v342 692) 12) 702) v83 5) v93 9) v94 713) 108) v31 10) 2) 12) 702) v83 5) v93 9) v94 713) v571 76) 26) (R (R (R (R (R (R (R (R v1174 (R v179 v81 42) 10) v138 106) v1 16) v82 4) v342 692) v83 5) (R v179 (R (R v394 v425 34) v81 10) 42) 140) v138 106) 108) v1177 18) 82) v60 116) v82 4) 12) v571 76) 702) v93 9) v94 713) v342 692) v83 5) 2) 27) v447 38) 62) (R v666 v60 116) 102) v1041 126) 106) v242 34) 10) 27) v2 4) v1 16) (R (R (R (R (R (R v196 (R (R (R v132 (R v123 v480 34) 98) v2 4) v50 18) 82) v31 10) v297 116) (R (R (R (R v123 v726 34) v2 4) v31 10) (R (R v123 v727 34) v138 108) 106) 36) v218 27) v31 10) 26) v961 76) v50 18) 82) v25 91) (R (R (R v18 (R (R (R (R (R v18 (R (R (R (R (R (R (R (R (R (R (R (R (R v86 (R (R v545 (R (R (R v164 (R v665 v447 62) 38) v898 126) (R v909 v138 108) 102) 106) v242 34) 10) v2 4) v1 16) (R (R v1038 (R v507 (R v1024 v30 83) 11) 91) v545 10) 28) (R v118 (R v145 (R (R v145 v454 124) v138 108) 124) 100) 106) v2 4) v143 60) v1 16) v274 90) v16 140) v219 166) v244 76) v443 36) 56) v297 116) (R (R v86 v717 28) v31 10) 26) v244 76) v2 4) 56) v1 16) v16 140) 20) v2 4) 56) v143 60) v1 16) v274 90) v297 116) v16 140) v219 166) 176
    have v755:= R v18 (R (R (R (R (R v85 (R (R (R (R (R (R v86 (R (R v118 (R v416 v74 52) 36) v31 26) 10) v2 4) v1 16) v16 140) (R v1038 (R (R (R v118 (R (R v286 (R v532 v124 76) 75) v30 83) 36) v937 52) v717 26) 91) 28) v1 16) 176) v340 76) v1120 100) v274 90) v1 16) 56
    have v770:= R (R (R (R (R (R (R (R v196 (R (R (R (R (R (R (R (R (R (R (R (R (R v86 (R (R v99 (R v195 v401 27) 43) v31 26) 10) v2 4) v1 16) v458 140) v1 16) v274 90) v340 76) v25 91) v4 116) v755 20) (R (R (R v196 (R (R (R (R (R (R (R v195 (R v85 (R (R (R v218 (R v545 (R v535 (R v153 (R (R v628 v414 114) v1080 117) 118) 123) 106) 10) v16 140) v2 4) 176) 27) v143 60) v1 16) v274 90) v340 76) v25 91) v4 116) 82) v755 20) (R (R (R (R (R v62 (R v118 v378 26) 27) (R (R (R v264 (R v410 v378 26) 27) (R v963 (R (R (R (R v449 (R (R v102 (R (R (R (R v273 v322 110) v136 125) v323 118) v1257 94) 126) v657 114) 46) (R v1060 v35 34) 62) v726 34) v926 58) 122) 42) v1 16) 36) v31 10) v378 27) (R v535 (R (R v633 (R (R (R v174 (R v153 v7520 118) 117) v433 121) v530 115) 86) (R v153 v414 118) 114) 123) 106) 26) 28) v50 18) v558 115) 82) v25 91) v755 20) v4 116) v340 76) v143 60) v274 90) v1120 100
    have v11:= R (R (R (R v145 (R (R (R (R (R v145 (R (R (R (R (R v86 v458 140) (R v18 (R (R (R (R (R (R v106 (R v239 (R v145 (R (R (R (R v363 v596 43) v16 140) v2 4) v31 10) 26) 176) 27) v1168 91) v770 124) v274 90) v1 16) v143 60) 56) 76) v1 16) v2 4) v31 10) 26) v770 124) v274 90) v143 60) (R v1170 v1116 91) 28) 26) v770 124) v274 90) v143 60
    have v1179:= R v565 (R v496 v10 176) 164
    have v1052:= R (R (R v1230 v7124 896) (R (R (R v270 (R v246 (R v7128 v1231 917) 307) 309) (R v376 v385 114) 115) (R (R v1067 v1053 928) v245 929) 907) 906) (R (R (R v376 v688 907) v554 114) v384 115) 117
    have v1029:= R (R v175 (R v179 v98 42) 62) (R (R v249 v169 42) v193 62) 38
    have v1164:= R (R v408 v624 30) v139 54
    have v704:= R v775 v34 4
    have v1258:= R v426 (R v302 v708 702) 76
    have v1077:= R (R (R v231 v193 46) v1143 54) v447 56
    have v431:= R (R v33 v441 74) v104 106
    have v833:= R (R v1143 v867 102) v7205 56
    have v314:= R v1242 v207 24
    have v756:= R (R (R v420 v369 19) v122 18) v333 24
    have v1137:= R v252 v121 56
    have v705:= R (R v1052 (R v389 (R v376 v386 114) 121) 928) (R (R v1052 v1053 928) v245 929) 907
    have v788:= R v1144 v209 28
    have v1273:= R (R v437 v198 28) v107 58
    have v1082:= R v251 (R v110 (R v153 v90 118) 126) 86
    have v1123:= R v17 v166 43
    have v1125:= R v253 (R v109 (R v119 v295 32) 36) 90
    have v1131:= R v110 (R (R (R v159 (R (R v253 (R (R v153 (R (R v336 v1126 108) v1127 98) 118) v121 102) 90) (R (R v1193 (R v911 v453 28) 20) (R v1078 v338 58) 27) 26) 42) (R v110 (R (R v1125 (R (R (R v397 (R v170 v1439 28) 58) (R (R v267 (R v25 (R v109 v443 36) 20) 91) v1123 27) 59) v5 116) 26) v5 116) 126) 106) v5 116) 126
    have v568:= R v110 (R (R v1125 (R v110 (R (R (R v153 (R (R (R v132 v1127 98) v109 106) v260 36) 118) v488 102) v5 116) 126) 26) v5 116) 126
    have v570:= R v110 (R v105 (R (R v1082 v5 116) (R v1131 (R (R (R v159 (R (R v253 (R (R v65 (R (R (R v231 v355 54) v169 46) v183 34) 38) v121 102) 90) (R v105 (R (R v1131 (R (R v159 (R (R v110 (R (R (R (R v65 v488 102) v1130 38) v757 170) v338 58) 126) v61 10) 42) v568 106) 188) v5 116) 2) 26) 42) v568 106) v758 166) 188) 22) 2) 126
    have v1139:= R v109 v66 36
    have v1140:= R v570 (R (R v110 (R (R (R v253 (R (R (R (R (R v132 v3068 116) v66 36) v395 98) v199 114) v121 102) 90) (R (R v159 (R (R v570 (R (R (R v267 (R (R (R v437 v1123 59) v338 58) v198 28) 27) v25 91) v201 20) 52) v5 116) 42) v568 106) 26) v568 106) 126) v201 20) 52
    have v1141:= R (R v546 v95 126) v11 2
    have v365:= R v105 v248 2
    have v1147:= R v320 (R (R (R v105 (R v110 (R v570 (R (R v1140 (R (R (R v159 (R (R v253 (R (R v65 v1124 38) v121 102) 90) (R (R v570 (R v1140 (R (R v159 (R (R (R (R (R (R v267 (R (R (R (R (R v426 (R v80 (R v38 (R v110 (R v105 (R (R (R (R (R v65 (R (R (R (R (R v251 (R v681 (R (R (R (R v822 (R v821 v1469 30) 18) (R v1075 (R v240 (R (R (R (R (R v512 v2345 50) v2347 51) (R (R (R v5024 v201 20) v0 116) (R (R v71 v214 87) v698 23) 83) 53) (R (R v694 v657 114) v6497 90) 82) v541 57) 122) 25) 21) v1014 94) v315 18) 30) 22) v20 86) (R (R v159 (R v105 (R v287 v425 34) 2) 42) v322 46) 110) v126 118) v1137 90) 102) v1130 38) v61 10) v338 58) v198 28) 2) 126) 897) 887) 713) v515 33) v514 17) v7315 24) v760 54) 27) v25 91) v201 20) v757 170) v634 150) v354 154) 42) v1139 106) 188) 52) v5 116) 26) 42) v1139 106) v758 166) 188) v760 54) 52) 126) 2) v5 116) v1141 12) 56
    have v1150:= R v1147 (R (R v13 (R v14 (R (R v33 (R (R (R v431 (R v915 (R (R v132 (R v7 v295 32) 36) v1085 98) 102) 90) v234 78) v349 94) 74) v3 75) 83) 82) v5 116) 76
    have v1149:= R v345 v37 176
    have v1097:= R v320 (R (R v1147 (R (R (R v546 (R (R (R v1150 (R (R (R v249 (R v321 (R v132 (R (R (R v102 (R v1148 v1149 188) 27) (R v212 v30 83) 91) (R v584 v585 114) 82) 98) 43) 42) v201 52) v443 36) 20) v1029 46) (R v104 (R v109 (R v897 v443 20) 36) 75) 106) 2) v95 126) v5 116) 76) (R v1150 (R (R (R v546 (R v321 (R (R v102 v144 91) (R (R (R (R (R (R (R v1148 (R (R (R v308 (R (R v420 (R (R v67 v283 87) v369 23) 19) v315 18) 22) v20 86) v5999 148) 188) v557 28) (R (R (R v79 (R (R (R (R v308 (R (R v67 v279 87) v223 23) 22) v975 86) v1261 20) (R (R (R v308 (R v48 v7700 118) 86) v427 56) v207 22) 32) 82) v1261 20) (R (R v67 (R (R v308 (R v774 v127 32) 86) v223 22) 23) v214 87) 83) 24) v95 126) v201 52) v42 32) v5 116) 27) 43) 2) v95 126) v42 32) 20) 102) 56
    have v653:= R v1097 v1141 12
    have v1096:= R v653 (R (R (R (R (R (R (R v14 (R (R v33 (R (R v431 (R (R (R (R v14 (R v13 (R (R (R v7 (R (R (R (R (R v405 (R (R v437 v37 188) v116 58) 176) (R v160 (R v147 v166 43) 27) 59) (R (R (R v405 (R v908 v346 190) 176) v8 16) v98 46) 22) v91 28) v8 16) 32) v349 94) v3 75) 82) 83) v25 91) v116 58) v56 86) 90) v234 78) 74) v3 75) 83) v95 126) (R (R v1166 v1149 188) (R (R (R (R v345 (R (R (R (R (R (R (R (R (R v160 (R (R v195 (R v99 v166 43) 27) v312 90) 86) v1163 27) (R v1144 v453 28) 26) v1164 22) v37 188) v346 190) v116 58) v98 46) v201 52) 176) v98 46) v144 91) v42 32) 59) 20) v95 126) v116 58) v98 46) v5 116) 62
    have v448:= R v367 v176 108
    have v422:= R v33 (R v431 v234 78) 74
    have v916:= R v70 (R v33 v292 74) 76
    have v146:= R (R (R (R (R (R (R v32 (R (R v70 (R (R v32 (R (R v70 (R v168 (R v32 (R (R (R v70 (R (R (R (R (R (R (R v150 (R (R v32 (R (R v70 v422 76) v11 12) 2) (R (R v363 (R v327 (R (R (R v502 (R (R (R v106 (R (R (R v915 (R v250 (R (R v72 (R v7 (R (R (R v32 (R (R v70 (R (R v150 (R (R v22 (R (R v137 (R v345 v98 46) 62) v894 126) 102) v496 38) 42) v176 106) 76) v11 12) 2) v8 16) (R (R v137 v488 126) (R (R (R (R v123 (R (R v2247 (R (R (R (R (R v302 v707 702) (R (R (R (R v7326 v7327 143) v8269 7) v4617 11) v4619 31) 15) v2243 45) v499 16) (R (R (R v473 v582 21) v4077 30) v223 24) 29) 41) (R (R (R (R (R v7323 v7324 142) v4064 46) v4068 30) v4070 78) v751 16) 14) 4) v55 150) v326 170) v98 46) 62) 176) 32) 22) v425 34) 23) 102) v349 94) v50 18) 27) v56 86) v194 87) 82) (R v25 v5 116) 91) v5 116) 100) 43) v511 78) 90) 42) v176 106) v57 33) v51 17) v38 887) v52 897) v43 949) 76) v916 10) v11 12) 2) 108) 76) v11 12) 2) (R (R (R (R (R v26 (R (R v145 (R v1008 (R (R (R v150 (R v22 (R (R v704 v382 10) v176 108) 38) 106) v20 102) (R (R (R v489 v61 10) v35 34) v34 4) 42) 86) 26) (R v32 (R (R v70 (R (R v26 (R v70 (R v32 (R v150 (R v716 (R v745 v292 10) 74) 42) 2) 76) 36) v448 106) 76) v11 12) 2) 90) 36) v155 52) v539 18) v290 100) v3 83) 75) 76) v11 12) 2) v80 713) v38 887) v52 897) v43 949) v57 33) v51 17
    have v1010:= R (R (R (R (R (R (R v32 (R v382 (R (R v150 v176 106) v61 42) 108) 2) v80 713) v38 887) v52 897) v43 949) v57 33) v51 17
    have v713:= R v70 v11 12
    have v1069:= R v32 v713 2
    have v1028:= R v32 (R v713 (R v32 (R v145 (R (R (R (R (R v327 (R (R v106 (R (R v262 (R (R v441 v234 78) (R (R (R v302 (R (R v739 v751 14) v734 15) 702) (R v40 (R v76 (R v69 (R v72 (R v32 (R v146 (R (R (R (R (R (R (R (R (R (R (R v543 (R (R v182 (R (R (R (R (R v299 (R (R (R v840 (R v473 v1545 150) 151) v223 24) v582 21) 29) v293 31) v369 19) v335 93) (R (R v7 v235 32) v6076 94) 30) 95) v283 87) 23) v78 806) v125 827) v113 847) v372 867) v38 887) v52 897) v43 949) v57 33) v1012 7) v122 18) 20) 2) 22) 785) 765) 755) 734) v3915 78) 106) 74) (R v419 v176 106) 108) 27) v124 91) 75) v8 32) v11 12) (R (R v286 (R v32 (R v146 (R v145 (R (R (R v26 (R v22 (R (R (R (R (R (R v379 (R (R (R v106 (R v363 (R (R v704 (R (R (R (R (R v137 (R (R (R v1009 (R (R v705 v3743 53) (R (R v8959 v541 25) v3826 59) 57) 54) (R v275 v7296 130) 155) v193 46) 62) (R v161 v8 32) 126) v3763 19) v3765 51) v3767 50) 52) v301 28) 43) 27) v540 11) v124 91) 886) v51 17) v57 33) v43 949) v1010 10) v36 34) 38) 36) v108 4) v122 18) 26) 20) 2) 75) v20 102) 86) v51 17) 26) 2) 76) 2
    have v1027:= R v448 v11 12
    have v1070:= R v32 (R v713 (R (R v1028 (R (R v32 (R v1028 (R (R v150 (R v26 (R v146 (R (R (R (R (R (R (R (R (R (R v72 (R (R (R v439 v220 4) (R (R v41 v5075 116) v74 56) 52) (R v26 (R v32 (R (R (R v146 (R v1025 (R (R v716 v4071 12) v292 74) 10) 20) v1026 34) v1027 106) 2) 36) 164) 22) v141 5) v6 692) v80 713) v38 887) v52 897) v43 949) v57 33) v51 17) v142 9) 20) 36) 42) v1027 106) 90) 2) v312 86) 90) v8 32) 76) 2
    have v799:= R v32 (R v1070 (R (R v1069 (R v1070 (R (R v106 (R (R v250 (R (R v146 (R (R (R v26 (R v32 (R (R (R (R (R (R (R v72 (R (R (R (R (R (R v150 (R (R (R (R (R v345 (R v302 (R (R v707 v3818 45) v2537 14) 702) 46) (R (R (R v840 v582 21) v5445 31) v223 24) 29) (R v275 v7298 130) 151) (R (R v123 v181 18) v108 4) 176) v1026 34) 42) v916 10) v104 106) v734 15) v11 12) v181 18) 22) v51 17) v57 33) v38 887) v52 897) v43 949) v108 4) 2) 36) v1012 7) v3 75) 20) v415 19) 23) v214 87) 27) v30 91) 83) 76) (R v1069 (R (R (R (R (R v33 (R v7 (R (R v441 v203 90) v998 78) 94) 74) v104 106) v8 32) v11 12) v3 75) 76) 86) 83) 2
    have v569:= R v32 v11 2
    have v1146:= R v70 v448 76
    have v759:= R v32 (R (R v303 (R (R (R (R (R (R (R v302 (R v92 v190 76) 702) v80 713) v38 887) v52 897) v43 949) v57 33) v51 17) 106) v11 12) 2
    have v1134:= R v32 (R v26 (R (R v22 (R (R v72 (R (R v303 (R (R v70 (R (R v146 (R (R (R v106 (R (R (R (R (R (R (R (R (R (R v379 (R (R v146 (R v22 (R (R v72 (R (R (R v32 (R (R v566 (R (R (R (R (R v22 (R (R v72 (R v146 (R (R (R (R v54 v601 18) v352 30) v344 24) v396 54) 20) 22) v20 86) 102) (R (R v250 (R v70 (R v22 (R (R v72 (R v146 (R (R (R (R v379 (R (R (R (R v4632 (R v1075 v4631 58) 30) (R (R v705 (R (R v6611 (R (R v1551 v1552 21) v1550 117) 85) v805 93) 53) v541 57) 25) v448 90) v43 949) 886) v51 17) v57 33) v301 28) 20) 22) v20 86) 102) 76) 87) v974 154) 150) v1129 51) v884 83) v756 23) 19) v108 4) 2) v301 28) v344 24) 22) v20 86) 102) 20) (R (R (R (R v700 (R (R (R (R v705 (R (R v168 (R v84 (R (R (R v363 (R (R (R (R (R v7344 v7345 179) v725 115) (R v672 (R (R v250 v805 87) v5629 23) 31) 55) v5634 59) v710 35) 43) v540 11) v3 83) 93) 75) v1129 19) 51) (R (R v3788 v541 25) v3790 58) 57) v184 78) v1109 53) 21) v1132 154) v5650 150) v1115 155) 148) 886) v51 17) v57 33) v38 887) v52 897) v43 949) v242 10) v202 18) v711 50) v301 28) 27) v759 91) v344 24) 20) v176 108) 76) v569 12) 106) v352 30) 22) v20 86) 102) v36 38) 36) 2
    have v581:= R v32 (R v303 (R (R v145 (R v1146 v11 12) 90) (R v543 (R (R (R v106 (R (R v543 (R v303 (R v32 (R (R v26 (R (R v22 (R (R v137 (R (R v70 (R (R (R (R (R (R v146 (R (R v72 (R (R v106 (R (R (R (R (R v756 (R (R (R v273 (R v555 (R (R (R v134 v24 90) v1014 30) v814 58) 122) 94) (R (R v240 (R (R (R v1135 (R v84 v959 93) 95) (R (R (R v134 v601 18) v351 28) v235 30) 32) v814 58) 122) v497 94) 125) v1132 154) 148) v1133 52) v242 10) v202 18) v301 28) 27) v759 91) 22) v20 86) 20) v184 78) (R (R v650 v254 74) v282 122) 90) v176 108) v35 42) v126 118) 76) v569 12) 126) (R v303 (R (R v70 (R (R (R v32 (R v26 (R (R v22 (R (R v72 (R v1134 (R (R v303 (R (R (R v26 (R v1134 (R v146 v1133 20) 52) 36) (R (R v70 (R (R v168 (R v212 v3 83) 75) v176 108) 76) v1136 82) 118) v569 12) 106) v0 116) 52) 22) v20 86) 102) v36 38) 36) 2) v367 90) v176 108) 76) v569 12) 106) 62) 102) v36 38) 36) (R (R v26 v649 36) v480 100) 98) 2) 106) 23) (R v303 (R v32 (R v26 (R (R v22 (R (R (R v137 (R (R (R v182 v278 95) v5874 78) (R v1083 (R v192 v265 176) 160) 32) 62) v567 126) v1059 46) 102) v36 38) 36) 2) 106) 110) 27) v759 91) v799 16) 23) 26) 106) 2
    have v836:= R v41 v74 56
    have v932:= R v41 v42 56
    have v9:= R (R v32 (R v26 (R (R (R v146 (R (R v85 (R (R v29 (R (R v26 (R v32 (R (R (R v146 (R (R v41 (R v48 (R (R v29 (R (R (R v72 (R (R v22 (R (R (R v137 (R (R v231 v986 54) v193 46) 62) v90 126) v581 34) 38) v644 102) 86) (R v70 (R v32 (R v1025 (R (R (R v145 (R v716 v1146 106) 90) v292 74) (R v32 (R (R (R v501 v1010 10) v122 18) v108 4) 2) 26) 10) 2) 76) 22) v311 166) 164) v0 52) 118) 116) v108 4) 20) v581 34) v11 12) 2) 36) v74 56) 52) v10 164) 176) v108 4) 20) v799 16) v581 34) 36) 2) (R v146 (R v186 (R v932 v5 116) 32) 20) 100
    have v696:= R (R v148 (R v365 (R (R v927 v5 116) v289 124) 56) 100) (R (R (R v365 (R (R (R v105 (R (R (R v65 (R v266 v479 164) 38) (R (R v365 (R v426 (R v110 (R (R (R v610 v260 26) v121 90) v289 124) 126) 713) 56) (R (R (R v365 (R (R (R (R v100 (R (R v170 (R (R (R (R (R (R (R (R (R v426 (R v80 (R v38 (R v105 (R v251 (R (R (R v513 (R (R (R (R v154 (R v28 (R (R v921 (R v1018 (R v84 v4874 93) 125) 85) v328 95) 87) 31) (R (R v512 v4659 51) v4661 53) 63) (R (R v512 v1017 53) v8885 51) 23) (R v1020 v34 4) 160) 55) v64 30) v139 54) 22) 2) 897) 887) 713) v514 17) v515 33) v427 24) v8 16) v295 100) (R (R v85 v510 176) v8 16) 184) v2381 123) v2383 57) 59) v2386 50) 58) v91 28) v289 124) v66 52) 56) v20 86) v184 78) 62) 102) v8 16) 2) v66 52) v295 100) 56) v517 188) v8 16) 36
    have v934:= R v27 v266 36
    have v1287:= R v431 v983 78
    have v1182:= R v49 (R (R v47 v121 102) (R v49 (R v17 (R v9 (R v119 (R (R (R v27 (R v19 (R (R v266 (R (R (R (R (R (R (R v1104 (R v170 v115 188) 164) v66 52) (R v39 (R (R (R (R (R (R v240 v361 118) (R v240 (R (R (R v4287 v725 51) v434 116) v503 83) 118) 115) v930 110) v1173 123) v1178 122) v24 94) 106) 59) v10 176) v115 188) v1179 42) v36 34) 164) v34 4) 2) 36) v91 28) v8 16) 32) 60) 76) 126) 38) 126
    have v1186:= R v17 (R (R v327 v655 75) (R v9 (R v27 (R v19 (R v49 (R v119 (R (R (R (R (R v47 (R v266 (R (R (R (R (R (R v185 (R v41 v310 116) 125) v930 110) v1178 122) v24 94) v10 176) v115 188) 164) 38) (R (R v49 v225 126) v1182 56) 102) v1182 56) v8 16) v91 28) 32) 126) 2) 36) 60) 27) 76
    have v651:= R v49 v119 126
    have v652:= R (R v27 (R v19 (R v17 (R v1186 (R v651 (R (R (R (R v39 (R v236 (R (R (R (R v47 v496 38) (R v49 (R v252 v4 116) 126) 102) (R v49 v684 126) 56) v10 176) 164) 42) v243 106) (R v17 (R v1186 (R v27 (R v19 (R (R v49 (R (R (R v39 (R (R v47 (R v225 v289 56) 102) v1179 38) 42) v243 106) v8 16) 126) v34 4) 2) 36) 124) 76) 60) v8 16) 32) 124) 76) 2) 36) v321 100
    have v1275:= R (R v163 (R (R (R v147 (R v423 v214 83) 86) v207 22) v353 20) 87) v127 23
    have v200:= R v49 (R (R v652 (R (R v17 (R v27 (R (R v9 (R (R v14 (R v327 v3 75) 83) v59 20) 60) (R v49 (R v17 (R v27 (R v651 (R (R v652 (R (R v19 (R (R v39 (R (R v27 (R v17 (R (R v39 (R v49 (R (R v652 (R (R (R v651 (R (R v216 (R (R (R (R v156 v268 118) (R (R (R v628 (R v880 v498 118) 114) (R (R v136 v8894 114) v8893 115) 116) v841 117) 125) v530 115) (R (R v216 v3874 122) v433 123) 121) 123) (R v49 (R (R v19 (R (R (R (R v14 (R v13 (R (R (R (R (R (R (R (R v47 v640 38) (R (R (R (R (R v185 v232 122) v24 94) (R v156 v3292 118) 110) v232 122) v24 94) 102) v429 10) v136 125) v3 75) v197 18) v648 114) v368 115) 82) 83) v74 20) v8 16) v34 4) 2) v0 116) 126) 56) 32) v24 94) v0 116) 52) v232 122) 126) 42) v243 106) 76) 36) (R (R (R (R (R v14 (R v47 (R (R (R (R v449 v600 34) v169 46) v429 10) v3 75) 38) 83) v252 102) v59 20) v1156 58) v66 56) 60) 42) v243 106) 2) v0 116) 52) v8 16) 32) 36) 76) 126) 124) 36) 76) v0 116) 52) v95 100) 126
    have v343:= R (R (R v163 v283 87) (R (R (R v147 v312 86) v223 22) v1275 32) 23) v1275 32
    have v910:= R v19 (R v27 v236 36) 2
    have v1281:= R (R v17 (R v200 (R (R (R v39 (R v7 (R (R (R (R v41 (R v19 (R v147 (R (R (R (R v54 (R (R (R (R v1164 (R (R v296 (R (R v27 (R v236 v74 52) 36) v46 100) 108) v1277 122) 58) v418 164) v1171 190) v583 60) 150) v139 54) v98 46) v181 18) 22) 2) 56) v285 30) v119 126) v203 86) 94) 42) v243 106) v343 24) 62) 76) v4 116
    have v792:= R v27 v455 36
    have v1280:= R v19 (R (R v792 v297 100) v0 52) 2
    have v790:= R v350 v561 118
    have v1279:= R v54 v790 54
    have v1254:= R v1279 v64 30
    have v772:= R v200 (R v17 (R (R v39 (R (R v19 (R v1281 (R (R (R (R v200 (R v17 (R (R v39 (R v1281 (R (R v19 (R (R v27 (R v793 (R (R v455 (R (R (R (R v19 (R v147 (R v1254 v181 18) 22) 2) v55 150) (R (R (R v47 v1077 38) v804 102) v219 166) 86) v74 56) 52) v35 34) 176) 36) v343 24) 2) v1280 116) 32) 42) v243 106) 76) 62) (R (R v262 (R (R (R v449 (R (R v296 v1277 122) (R (R v562 (R v192 v326 176) 170) v98 46) 60) 58) v292 10) v905 34) 74) v46 108) 100) v1280 116) v8 16) 32) 2) v98 46) 42) v243 106) 76) 62
    have v845:= R v19 v792 2
    have v1289:= R v19 (R (R (R v39 v792 42) v46 100) v158 106) 2
    have v1293:= R v14 (R v13 (R v1151 v3 75) 82) 83
    have v277:= R v200 (R v17 (R v19 (R (R (R (R v17 (R v140 (R v168 v3 75) 83) 76) v772 20) (R (R (R v39 (R v27 (R (R (R (R (R v17 (R v1293 v4 116) 76) v772 20) (R v1289 (R v793 (R (R (R v147 (R v14 (R (R v1276 v3 75) v315 18) 83) 22) v56 86) v0 116) 176) 52) 32) v35 34) v34 4) 36) 42) v46 100) v158 106) 108) v772 20) 2) 76) 62
    have v393:= R v17 (R (R v147 (R v423 (R (R v56 (R (R v327 v5 100) v277 124) 116) v3 75) 83) 86) (R v17 (R v200 (R (R v9 (R (R v17 (R v1293 (R v200 (R (R v9 (R (R v163 (R (R v256 (R (R (R (R (R (R v154 (R (R (R v19 (R (R v1279 v314 56) v315 18) 2) v56 86) v356 150) 160) v135 28) v8 16) v64 30) v343 24) v206 31) 27) v25 91) 23) v194 87) 60) v277 124) 62) 32) 76) (R (R v461 (R (R (R (R (R v39 (R (R v794 (R (R (R v104 (R v256 (R (R (R v163 v359 87) v206 23) v3 83) 27) 75) v190 91) v293 95) 31) v796 160) 106) v845 42) v5 100) v64 30) v8 16) 32) v0 52) 116) 60) v277 124) 62) 76) 22) 76
    have v1295:= R (R v9 (R v393 (R (R v200 (R v17 (R v19 (R v47 (R (R v47 (R v49 (R v272 v8 16) 62) 38) (R (R (R v100 (R v934 (R (R v39 v478 106) v116 42) 100) 58) v10 164) v37 188) 176) 38) 2) 76) 62) v177 28) 20) 60) v277 124
    have v801:= R (R v9 (R v393 (R v200 (R v17 (R (R v19 (R (R (R v1295 (R v1294 (R (R (R (R (R v200 (R v393 (R (R v1295 (R v1294 (R (R v17 (R (R v9 (R (R (R (R v327 (R (R v655 (R (R v154 (R (R v163 v890 87) v206 23) 31) v796 160) 27) v3 83) 75) v343 24) v8 16) v177 28) 60) v277 124) 76) v64 30) 22) 102) v1296 126) 20) 62) (R (R (R v39 (R v583 v790 54) 42) v5 116) v478 106) 100) v64 30) v800 86) v181 18) 22) 102) v42 56) v1296 126) 2) v343 24) 76) 62) 20) 60) v277 124
    have v114:= R v186 (R v393 (R v200 (R (R v9 (R v17 (R (R v801 (R (R (R (R v27 (R (R v147 (R (R (R v39 (R v19 (R v47 (R (R v272 (R v1077 v219 166) 176) v183 34) 38) 2) 42) v804 102) v478 106) 86) (R v393 (R (R v801 (R (R v200 (R (R v19 (R (R v9 (R (R v27 (R (R (R (R (R v39 (R v583 v474 54) 42) v800 86) v109 106) v0 116) v95 126) 100) v59 36) 60) v181 18) 2) v64 30) 62) v343 24) 52) v277 124) 20) 22) 100) v201 56) v59 36) v0 116) 52) v8 16) 76) 60) v277 124) 62) 20) 32
    have v835:= R (R (R v99 (R (R (R v99 (R (R v39 (R (R (R (R v350 (R v832 v833 54) 118) v95 126) v486 58) v98 46) 42) v109 106) 26) v114 90) v230 30) 26) v114 90) (R (R v39 v109 106) v61 42) 10
    have v844:= R v406 v42 56
    have v263:= R (R (R v99 (R v17 (R (R v186 (R v19 (R (R (R v27 (R (R v39 (R (R v256 (R (R v9 (R (R (R v771 (R (R (R v134 v149 10) v115 164) v354 154) 188) v198 28) v107 58) 60) v844 124) 27) v190 91) 106) v845 42) 36) v230 30) v122 18) 2) 32) (R (R (R v27 v836 36) (R (R (R (R (R v99 (R v186 (R (R v19 (R (R v835 (R (R v186 (R v17 (R (R v9 (R v213 (R (R v1289 (R v27 v74 36) 52) v46 100) 108) 124) v201 60) 76) 32) v0 116) 56) v122 18) 2) v351 28) 32) 26) v114 90) v0 116) v836 36) v0 116) 100) v0 116) 52) 76) 26) v114 90) (R (R v99 (R v186 (R (R v19 (R (R (R (R v835 v604 36) v5 116) v42 56) v122 18) 2) v351 28) 32) 26) v114 90) 100
    have v899:= R v17 (R (R v99 (R (R (R v19 (R (R (R v420 (R (R (R v256 (R v891 (R v890 (R v756 v301 28) 23) 87) 27) v190 91) v415 83) 19) (R v475 v476 176) 148) v122 18) 2) v353 24) v351 28) 26) v114 90) 76
    have v639:= R v9 (R (R v27 v59 36) v321 100) 60
    have v506:= R v17 (R (R v899 (R v639 (R (R v49 (R v505 (R v17 (R (R v899 (R v639 (R (R (R (R v27 v213 100) v59 36) v0 116) v158 108) 124) 52) v263 62) 76) 60) 126) v0 116) 124) 52) v263 62) 76
    have v509:= R (R (R v99 (R v19 (R (R v39 (R (R (R (R v27 (R v9 (R v236 (R v413 v115 188) 164) 60) 36) v639 52) v321 100) (R (R v99 (R v19 (R (R v39 (R (R (R (R v49 (R (R (R (R (R v39 (R v27 (R v47 (R (R (R v252 (R (R v910 v479 164) v74 52) 56) (R v19 (R v27 (R (R v99 (R (R (R (R v489 v34 4) v0 52) v122 18) v61 10) 26) v35 34) 36) 2) 116) v8 16) 102) 36) 42) v640 38) (R (R v19 (R (R v99 (R (R v39 (R (R (R (R v17 (R (R (R v99 (R v19 (R (R v39 (R (R (R (R v49 (R (R (R v47 (R (R (R v147 (R v47 v20 102) 86) (R (R (R (R v904 (R v903 v126 118) 74) (R (R v134 v931 58) v232 90) 122) (R v275 v7300 130) 154) v235 30) 22) v905 34) 102) v108 4) v122 18) 126) v263 62) v351 28) v61 10) 42) v506 106) 2) 26) v114 90) v46 108) 76) (R (R (R v627 v169 46) v906 176) v122 18) 38) v108 4) v61 10) 42) v506 106) 26) v114 90) 2) v297 116) 100) v108 4) v122 18) 126) v263 62) v8 16) v61 10) 42) v506 106) 2) 26) v114 90) 124) 42) v506 106) 2) 26) v114 90) v263 62
    have v508:= R (R (R v27 (R v49 (R v9 (R (R v99 v260 26) v114 90) 60) 126) 36) v321 100) v263 62
    have v913:= R v262 v912 74
    have v919:= R (R v17 (R v508 (R (R v27 (R v19 (R (R (R v49 (R (R v147 (R (R v99 (R (R v39 (R v17 (R (R v508 (R v913 v158 108) 124) v509 32) 76) 106) (R (R v745 v237 18) v61 10) 42) 26) v114 90) 22) v161 86) 126) v263 62) v509 32) 2) 36) (R v904 v912 74) 100) 124) 76) v509 32
    have v654:= R v17 (R (R v49 (R v508 (R v919 (R (R (R v919 (R (R v19 (R v17 (R (R v49 (R v508 (R (R v99 (R (R (R v39 (R (R (R (R v17 v913 76) v509 32) (R (R v27 (R (R (R (R (R v47 (R v1124 (R v215 v989 118) 54) 38) v252 102) v917 166) v74 56) v35 34) 36) v46 100) 108) v61 10) 42) v108 4) v122 18) 26) v114 90) 124) 126) v263 62) 76) 2) v0 116) 52) (R v505 (R (R v27 (R v109 v297 116) 100) v59 36) 60) 106) v0 116) 52) 124) 126) v263 62) 76
    have v656:= R (R (R v17 (R v422 (R v140 v3 83) 75) 76) v654 20) v114 90
    have v407:= R (R v9 (R (R v49 (R (R v99 (R (R v27 v260 36) v321 100) 26) v114 90) 126) (R (R v17 (R (R v9 (R (R v99 (R v19 (R (R (R v39 (R (R (R v17 (R (R v17 (R v422 v114 90) 76) (R (R v655 (R (R (R v9 (R v1163 (R v910 v115 164) 188) 60) v155 52) v290 100) 27) v3 83) 75) 76) v654 20) v656 124) 42) (R (R v104 (R v256 (R (R (R (R (R v430 (R v100 (R (R (R v47 v934 38) v115 164) v20 102) 188) 86) v155 52) v290 100) v198 28) v3 83) 27) 75) v190 91) 106) v107 58) 2) 26) v114 90) 60) v656 124) 76) v654 20) 62) 60) v656 124
    have v464:= R v21 v236 36
    have v578:= R v406 (R (R v12 (R (R (R (R (R v58 (R (R v23 (R (R v12 (R v68 (R (R v802 v803 46) v183 34) 38) 2) (R (R v12 (R v128 (R v314 v315 18) 22) 2) v20 86) 102) 42) v243 106) 90) (R (R v12 (R (R (R (R v129 (R (R v14 v304 83) (R v212 (R (R (R (R v58 (R v23 (R (R v783 v351 28) v230 30) 42) 26) v50 18) v190 106) (R (R (R (R v140 (R (R v212 (R (R (R (R v128 v1254 22) v50 18) (R (R v128 v333 23) v344 22) 24) (R (R v212 v157 82) v4 116) 86) 82) v4 116) 20) (R (R (R (R v23 (R (R (R (R v21 (R v464 (R v939 v74 20) 52) 36) (R (R (R (R v25 (R v128 (R v314 v181 18) 22) 20) (R (R v212 v60 116) v157 82) 86) v60 116) v30 83) 100) v55 150) v10 164) 42) (R (R (R v823 v124 75) v254 74) v176 108) 106) v11 12) v332 60) 56) v30 83) v55 150) 90) 82) 20) 91) v304 83) v465 154) v11 12) 2) (R (R (R v12 (R (R (R (R (R (R (R v842 v427 24) (R (R v88 (R (R (R (R v12 (R (R v23 (R (R (R v134 v382 10) (R (R v296 v107 60) v645 122) 58) v176 108) 106) v783 42) 2) v28 713) (R (R v128 (R (R (R v681 v139 54) v352 30) v837 24) 22) v203 86) 90) (R (R v13 v122 20) v50 82) 18) 94) v293 95) 31) v643 28) v230 30) v265 160) v55 150) v465 154) 2) v332 60) v8 16) 27) 26) v219 166) v55 150) v11 12) 2) v4 116) 56
    have v1259:= R v12 (R v21 (R (R v123 v35 34) v34 4) 36) 2
    have v1262:= R (R (R (R (R v12 (R (R (R v21 v1258 100) v220 36) v108 20) 2) v44 5) v6 692) v28 713) v45 9
    have v1264:= R (R v12 (R (R v382 (R v23 v158 106) 108) v61 42) 2) v28 713
    have v1095:= R v422 v3 75
    have v784:= R v12 (R (R v464 v60 100) v0 52) 2
    have v167:= R (R v67 (R v12 (R (R (R (R (R v407 (R (R (R v12 (R (R v58 (R (R v58 (R (R (R v67 (R (R v58 (R v12 (R (R (R (R (R v67 (R (R (R v68 (R (R v68 (R v12 (R v21 (R v266 (R (R (R v23 v505 106) v0 116) (R (R v58 (R v68 (R v640 v61 10) 38) 26) v8 16) 42) 52) 36) 2) 38) (R (R (R (R v23 v906 42) v382 10) v1041 106) v46 108) 100) 38) v10 164) v332 60) 126) v578 62) v28 713) v1262 4) v11 12) 2) 26) (R (R (R v23 (R (R (R v825 v608 122) v497 94) v126 118) 106) v1259 42) (R v58 (R (R v12 (R (R (R (R v12 (R (R (R (R (R v67 (R (R v23 (R v1259 (R v1258 (R (R v213 v46 108) v604 36) 20) 100) 42) v505 106) 126) v578 62) v332 60) v28 713) v11 12) 2) v382 10) v46 108) v60 116) 2) v28 713) 26) 100) 102) 126) v578 62) v1264 10) 26) (R v659 v1095 83) 18) 26) v11 12) 2) (R (R (R (R (R v23 (R (R (R v216 v232 122) (R (R v21 (R v464 (R (R (R (R v129 (R (R v123 (R (R (R v429 (R (R v298 (R v14 (R (R (R (R v4755 v540 11) v124 91) v937 28) v7768 25) 20) 89) v362 83) 75) v61 26) v292 74) 10) v7781 59) 27) v542 91) v35 34) (R v21 (R (R v23 (R (R v12 (R (R (R (R (R v13 (R v128 (R (R (R (R v123 (R (R (R v233 (R (R v29 v34 4) v843 34) 2) v565 38) v1114 52) 18) v10 164) v34 4) v20 102) 86) 20) v315 22) v202 34) v612 10) v50 82) 2) v784 116) 42) v10 164) 36) 18) 52) 36) v1103 100) 123) v784 116) 42) (R (R v88 v328 95) v24 94) 31) v232 122) v24 94) v243 106) 90) v1262 4) 43) v493 155) v10 164) v332 60) v11 12) 2) 126) v578 62
    have v1274:= R (R v129 (R (R v9 (R v58 (R (R v1273 (R v163 v166 43) 59) v37 188) 26) 60) v167 124) 27) v25 91
    have v789:= R (R v9 (R v12 (R (R v58 (R (R v23 (R (R v67 (R (R v21 v260 36) v95 100) 126) (R (R (R (R v562 (R (R (R (R (R v134 v230 30) v209 28) v202 18) v242 10) v107 58) 34) v326 170) v465 154) v61 10) 62) 42) (R v58 (R (R v9 (R (R (R (R v9 (R v58 (R v21 (R (R v21 (R (R v9 (R v12 (R (R (R (R v67 (R v9 v260 60) 126) v788 62) v37 188) v11 12) 2) 60) v167 124) 36) (R (R (R (R v58 (R (R v9 (R v21 (R v12 (R (R v67 v260 126) v11 12) 2) 36) 60) v167 124) 26) v1274 62) v59 20) v0 116) 52) 36) 26) 60) v167 124) (R (R (R v67 (R v788 (R (R v213 (R (R v9 (R (R v58 (R v788 (R (R v1274 v59 20) v0 116) 52) 26) v37 188) 60) v167 124) 36) v0 116) 52) 62) v228 108) v95 126) 100) v37 188) 60) v167 124) 26) 106) 26) v11 12) 2) 60) v167 124
    have v580:= R v23 (R (R v9 (R v12 (R (R v67 (R (R v21 (R v464 (R (R (R (R (R v155 (R v13 (R (R v1276 v50 18) v3 75) 82) 83) v0 116) v35 34) v59 20) v34 4) 52) 36) v95 100) 126) v10 164) 2) 60) v167 124) 42
    have v791:= R (R v9 (R v12 (R (R (R v23 (R v580 (R (R (R (R (R v9 (R v23 (R v580 (R (R (R v100 v91 28) v37 188) v116 58) 62) 42) 60) v167 124) (R (R (R v23 (R (R v9 (R v580 (R (R (R v789 (R (R (R (R v128 (R v523 (R v790 v908 56) 54) 22) (R v67 (R (R (R v58 (R v128 v56 86) 90) v64 22) v230 26) 62) 30) v56 86) v346 190) 90) v98 46) v116 58) 62) 60) v167 124) 42) (R v580 (R v23 (R v789 (R (R v9 (R v12 (R (R (R (R v21 (R v464 (R (R (R (R (R (R v128 v925 22) v1137 102) v56 86) v0 116) v35 34) v59 20) 52) 36) v95 100) v219 166) v10 164) 2) 60) v167 124) 90) 42) 62) 126) v0 116) 52) (R v1166 (R v407 (R (R (R v129 (R (R (R v611 v30 83) v124 75) v255 95) 91) v1172 123) v166 27) 43) 59) 20) v116 58) 62) 42) v37 188) v11 12) 2) 60) v167 124
    have v467:= R (R v12 (R (R (R v791 (R (R v104 (R v9 (R (R (R v129 (R v407 (R v317 v155 52) 43) 27) v3 83) v124 91) 60) 75) (R v791 (R v789 (R v12 (R (R (R (R (R v9 (R (R v12 (R (R v791 (R (R (R (R (R v21 (R (R v29 (R (R (R v129 (R v566 (R v891 v317 43) 19) 27) v202 18) v190 91) 34) v59 52) 36) v37 188) v476 148) v10 164) v11 12) 106) v108 4) 2) v177 28) 60) v167 124) v353 24) v478 100) v11 12) 2) 90) 106) 20) 106) v11 12) v37 188) 2) v167 124
    have v1284:= R (R (R v21 (R v58 v260 26) 36) v24 90) v95 100
    have v1288:= R (R v7 (R v12 (R (R (R (R (R v67 (R (R (R v21 (R (R (R v23 (R v523 (R (R v350 v833 118) v1096 56) 54) 42) v109 106) v5 116) 100) (R (R v12 (R (R (R (R v67 (R (R (R v129 (R v163 (R (R (R v58 v348 90) v1273 26) v166 59) 43) 27) (R v12 (R (R (R v33 (R v23 (R (R v562 v35 34) v292 10) 42) 74) v190 106) v124 75) 2) 91) v326 170) 62) v1284 126) v332 124) v11 12) 2) v37 188) 36) v285 30) 62) v1284 126) v346 190) v332 124) v11 12) 2) 94) v467 32
    have v1286:= R v1282 v467 32
    have v259:= R (R (R v71 (R v12 v11 2) 12) (R (R v1286 (R (R v9 (R v12 (R (R (R (R (R v7 (R (R (R (R v12 (R (R v1287 (R (R v58 (R (R v129 (R v7 (R (R (R v58 (R v12 (R (R v9 (R (R v1287 (R (R (R (R v1286 (R v7 (R (R v182 (R (R (R (R v23 (R (R v8543 v967 123) v176 108) 106) (R (R (R v134 v715 58) v285 30) v6588 90) 122) v783 42) v465 154) 95) v285 30) 94) 62) v1264 10) v659 18) v3 83) 75) v11 12) 124) v1288 60) 2) 26) v467 32) (R (R v430 (R v79 v436 82) 86) v301 20) 28) 94) 27) v144 91) 26) v3 83) 75) v11 12) 2) v467 32) (R (R (R v128 (R v23 (R (R (R (R v128 v1142 22) (R (R v14 (R v13 (R v362 v750 74) 82) 83) v344 20) 24) v315 18) v784 116) 42) 22) v448 106) v203 86) 90) v285 30) 94) v55 150) v10 164) v467 32) v11 12) 2) 124) v1288 60) 62) v279 87) 76) v279 87
    have v864:= R (R v611 (R v276 v607 11) 75) (R (R v611 v255 95) v124 75) 76
    have v495:= R (R (R v9 (R (R (R (R v258 (R (R v9 (R (R (R (R v258 (R (R (R v864 v30 83) v412 123) v255 95) 91) v16 140) v152 16) v11 2) 124) (R v25 v1729 20) 4) 91) v11 2) (R v406 (R (R (R v196 (R v153 (R v19 (R (R (R (R v233 (R v284 (R (R v132 (R v208 v857 42) 98) v109 106) 100) 38) (R v284 (R (R v2302 (R v132 v2301 116) 108) v1735 98) 100) 102) (R v597 v400 4) 36) v414 114) 43) 118) 82) v87 76) v42 20) 56) 27) v4 116) 124) v16 140) v11 2
    have v875:= R (R v19 v874 43) v493 155
    have v877:= R v495 (R (R (R (R (R (R (R (R (R (R v258 (R (R (R (R v19 (R (R v284 (R (R (R v712 v66 52) v400 4) (R v276 (R v170 v8873 59) 11) 35) 36) v623 4) 43) v290 100) v155 52) v30 83) 91) (R v495 (R (R (R v259 (R (R (R (R (R (R (R v875 (R (R (R v259 (R (R (R v875 (R (R v14 v42 20) v415 83) 19) v622 91) v206 31) 23) v11 2) (R (R (R (R v276 (R v170 v2177 59) 11) v623 4) v5 100) v0 52) 116) 19) v622 91) v206 31) v16 140) v37 188) v152 16) v11 2) 23) v87 76) v289 124) 60) 27) v289 124) v87 76) v42 20) v16 140) v37 188) v10 164) v152 16) v11 2) 60
    have v101:= R (R (R v495 (R (R (R (R (R v495 (R (R (R (R v258 (R (R (R (R (R (R v284 (R (R v864 v876 123) (R v155 v59 20) 52) 36) v623 4) v16 140) v37 188) v255 95) v30 83) 91) v320 100) v152 16) v11 2) 60) v877 56) (R (R v41 (R (R (R v19 v1138 43) v4 124) v0 52) 116) v37 188) 27) v877 56) v11 2) 60) (R (R (R (R v258 (R v9 (R v25 v4 116) 124) 91) v151 60) v900 20) v504 27) 28) v11 2
    have v855:= R (R (R (R v9 v4 124) v696 60) v101 12) v542 76
    have v854:= R v407 v317 43
    have v162:= R (R (R (R (R (R v258 (R (R v9 v854 60) v4 124) 27) v37 188) v101 12) v0 52) v855 91) (R (R (R (R (R (R (R (R (R (R v9 (R (R (R v62 (R (R v73 (R (R (R (R v9 (R (R v170 (R (R (R (R (R (R v259 (R (R (R v154 (R (R v88 v8640 94) v278 95) 30) v265 160) v127 24) 23) v91 28) v8 16) (R v1018 v328 95) 31) v990 125) (R (R (R (R v6494 (R (R v256 v1172 43) v1173 27) 59) v5997 121) v1278 91) v3216 115) 123) 59) v91 28) 60) v37 188) v184 78) (R v407 (R v170 v4467 59) 43) 63) 102) v266 38) 36) (R (R v9 (R (R (R v854 v37 188) v101 12) v0 52) 60) v4 124) 27) v91 28) 60) v75 115) v89 114) v5 100) v4 124) v37 188) v10 164) v101 12) v0 52) v855 91) 2
    have v1084:= R (R (R (R v212 (R v13 (R (R (R v431 v635 90) (R (R v33 v234 74) v3 75) 78) v3 75) 20) 83) (R (R v9 (R (R (R (R v14 (R (R (R (R v33 (R (R v940 v234 78) v104 106) 74) v3 75) (R v33 v482 74) 90) v3 75) 83) v162 116) v101 12) v844 20) 124) (R (R (R (R v259 (R (R (R (R (R (R (R (R (R (R (R (R v259 (R (R (R v546 (R v102 (R (R v308 (R (R v14 (R (R (R (R v249 (R (R (R (R v287 v61 10) v338 58) (R v249 (R v175 v183 38) 42) 34) v1029 46) 42) v20 102) v104 106) v3 75) 83) (R v259 (R (R (R (R (R v217 (R (R (R (R (R v566 v59 52) v557 28) v333 24) v369 19) v371 4) 36) v653 100) v122 18) v370 124) v476 148) 23) 20) 86) v1030 22) 27) 2) v265 160) v326 170) 23) v162 116) v101 12) v542 91) (R (R (R (R v259 (R (R (R v13 (R v14 (R (R (R v33 (R (R v88 (R (R (R (R v154 (R (R (R (R (R v903 (R v273 (R (R (R v238 v657 114) v2574 90) (R v621 v631 78) 86) 125) 122) v323 118) v1032 110) (R (R (R (R (R v15 (R v6 (R v96 (R (R (R v188 (R v444 (R v69 (R (R (R (R v819 v559 755) v97 776) v594 786) v381 33) 785) 765) 744) v380 17) (R (R (R (R (R (R (R (R (R v366 (R v40 (R v559 (R v97 v938 786) 776) 755) 734) v133 735) (R v573 (R v7084 v1213 767) 278) 756) v677 777) v531 797) v334 807) v381 33) v380 17) v130 78) 93) 723) 713) 692) v446 5) v445 9) v50 2) v409 86) 18) v235 22) 30) v328 31) v482 90) v292 10) 95) v104 106) 74) v349 94) v3 75) 83) 82) v265 160) v127 24) 23) v162 116) v101 12) (R (R (R (R (R (R (R (R (R (R (R v284 (R v291 (R v103 (R (R (R (R (R (R v287 (R v275 v7294 130) 170) v183 34) v61 10) v169 46) v338 58) (R (R v171 (R v215 v90 118) 86) v181 22) 18) 38) 42) 2) v260 36) v370 124) v252 102) v42 56) (R (R v284 v371 36) v108 2) 4) (R v104 (R (R v212 (R (R v215 v323 118) v2502 18) 82) v3 83) 75) 106) v653 100) v370 124) v635 90) v42 56) 20) 126) v162 116) v101 12) v91 28) v8 16) (R (R v933 (R (R v88 (R (R v13 (R v14 (R v349 v3 75) 83) 82) v932 20) 94) v328 95) 31) v230 30) 62) v265 160) v127 24) 23) v101 12) v162 116) v91 28) 60) 82) v162 116) v101 12
    have v748:= R (R (R (R v9 (R (R v267 (R v144 (R (R v426 (R (R v105 (R (R v1063 (R (R v216 (R v1062 (R (R (R v1061 (R (R (R (R v65 (R v110 v894 126) 102) v1060 62) (R v449 v169 46) 38) v425 34) 100) v61 10) (R v926 v645 106) 58) 42) 122) v535 106) 108) v4 116) 2) v412 123) 713) v8 16) 32) 91) (R v259 (R (R (R (R (R (R v1082 v1030 22) v1083 62) v265 160) v162 116) v1084 76) v101 12) 23) 27) 124) v696 60) v1084 76) v101 12
    have v560:= R (R v365 (R (R (R (R v9 (R (R v253 (R v105 (R v365 (R (R (R (R (R v13 (R (R v251 (R v1086 (R (R (R v110 (R v1019 v374 121) 126) v314 62) v50 18) 117) 22) v558 115) 82) v199 114) v56 86) v55 150) v162 116) 56) 2) 90) v748 26) 124) v696 60) v101 12) v42 20) 56) v101 12
    have v1102:= R (R (R v560 (R v259 (R (R (R (R v560 (R (R (R v14 v1095 83) v162 116) v101 12) 76) (R (R v14 (R v13 (R (R (R (R (R v327 (R v9 (R (R (R v1097 (R (R v23 (R v307 (R (R (R v314 (R v933 v356 160) 150) v64 30) v206 31) 22) 23) v427 24) 62) v1096 42) v91 28) 60) 100) v503 106) v3 75) v4926 87) v197 18) 82) 83) v56 86) 90) v162 116) v101 12) 23) 76) (R (R v560 (R (R v140 (R (R v422 (R (R (R (R (R v1086 v962 117) v199 114) v558 115) v289 60) v162 116) 90) v3 75) 83) v101 12) 76) v42 20) 124) v42 20
    have v1101:= R v195 v25 91
    exact finish (R v186 (R v475 (R (R v41 (R (R (R (R (R v560 (R (R (R (R (R (R v13 (R v1101 (R (R (R v9 (R (R (R (R v258 (R v160 (R (R (R v102 (R v62 (R (R (R (R v73 v121 102) v704 38) v149 10) v66 52) 36) 126) (R v102 v95 126) 100) v314 62) 22) 2) v25 91) v55 150) v10 164) 60) v56 86) v197 18) 90) 82) v748 26) v162 116) v42 20) v1102 27) (R (R (R (R v196 (R v140 (R v1101 (R (R (R (R (R v258 (R v160 (R (R (R v102 (R (R (R v62 (R (R (R (R v216 (R (R v1019 v433 121) v530 115) 123) v1104 60) v726 34) v34 4) 36) (R v1103 (R v749 v5027 36) 60) 100) v232 122) 126) v314 62) (R v826 v158 108) 106) 22) 2) v3 75) v25 91) v197 18) v56 86) 90) 83) 82) v55 150) v101 12) v1102 27) 124) 76) v748 26) v162 116) v10 164) v42 20) 56) v162 116) 176) 32)
  have p5555919 : (¬f 12 → ¬f 66 → f 70 → ¬f 75 → f 76 → ¬f 90 → ¬f 92 → False):= by
    intro h12 h66 h70 h75 h76 h90 h92
    have h69 : ¬f 69:= fun tmp => p4335 tmp h70
    have h68 : ¬f 68:= fun tmp => p4496 tmp h70
    have h80 : ¬f 80:= fun tmp => p4499 h70 tmp
    have h108 : f 108:= Classical.byContradiction (fun tmp => p4707 h12 h68 h75 h76 h80 h92 tmp)
    have h74 : f 74:= Classical.byContradiction (fun tmp => p4711 h12 h68 tmp h75 h76 h80 h92)
    have h78 : ¬f 78:= fun tmp => p4769 h70 h74 tmp
    have h980 : ¬c 32 10:= fun tmp => p18715 tmp
    have h73 : ¬f 73:= fun tmp => p4528 tmp h74
    have h106 : ¬f 106:= fun tmp => p4619 h74 h76 tmp h108
    have h970 : ¬c 31 10:= fun tmp => p18713 tmp h980
    have h10 : f 10:= Classical.byContradiction (fun tmp => p4611 tmp h66 h73 h74 h78 h90 h106)
    have h960 : ¬c 30 10:= fun tmp => p18692 tmp h970
    have h9 : ¬f 9:= fun tmp => p464 tmp h10
    have h265 : (8 ∉ w):= Classical.byContradiction (fun tmp => p18127 h9 h73 tmp)
    have h950 : ¬c 29 10:= fun tmp => p18671 tmp h960
    have h940 : ¬c 28 10:= fun tmp => p18650 tmp h950
    have h930 : ¬c 27 10:= fun tmp => p18629 tmp h940
    have h920 : ¬c 26 10:= fun tmp => p18608 tmp h930
    let F:= fun n : Nat => if n < 257 then f n else if n < 321 then n-257 ∉ w else if n < 651 then ce ((n-321)/10) ((n-321)%10+1) else c ((n-651)/10) ((n-651)%10+1)
    have v215:= L2 F 5 53 (fun u0 u1 => p552 u0 h10 u1 h74)
    have v236:= L2 F 5 85 (fun u0 u1 => p553 u0 h10 u1 h74)
    have v94:= L2 F 53 85 (fun u0 u1 => p554 h10 u0 u1 h74)
    have v51:= L2 F 29 31 p690
    have v17:= L2 F 29 59 p699
    have v28:= L2 F 29 91 p700
    have v83:= L2 F 31 59 p709
    have v384:= L2 F 31 91 p710
    have v88:= L2 F 59 91 p720
    have v292:= L2 F 31 159 p734
    have v470:= L2 F 101 103 p2957
    have v472:= L2 F 101 107 p2961
    have v474:= L2 F 101 115 p2964
    have v300:= L2 F 67 101 p2966
    have v57:= L2 F 103 107 p2971
    have v96:= L2 F 103 115 p2974
    have v298:= L2 F 67 103 p2976
    have v56:= L2 F 107 115 p2980
    have v302:= L2 F 67 107 p2982
    have v296:= L2 F 67 115 p2985
    have v29:= L2 F 159 187 p4739
    have v46:= L2 F 159 219 p4740
    have v47:= L2 F 187 219 p4750
    have v248:= L3 F 158 186 218 (fun u0 u1 u2 => p4757 h69 h73 h78 u0 u1 u2)
    have v32:= L2 F 229 231 p6357
    have v91:= L2 F 229 235 p6361
    have v33:= L2 F 229 243 p6364
    have v52:= L2 F 231 235 p6371
    have v90:= L2 F 231 243 p6374
    have v44:= L2 F 235 243 p6380
    have v354:= L2 F 11 52 (fun u0 u1 => p17067 u0 u1 h90)
    have v403:= L2 F 11 84 (fun u0 u1 => p17083 u0 u1 h106)
    have v40:= L2 F 35 52 (fun u0 u1 => p17188 u0 u1 h90)
    have v358:= L2 F 52 163 (fun u0 u1 => p17189 u0 u1 h90)
    have v25:= L2 F 35 84 (fun u0 u1 => p17204 u0 u1 h106)
    have v24:= L2 F 84 163 (fun u0 u1 => p17205 u0 u1 h106)
    have v73:= L2 F 52 67 (fun u0 u1 => p17268 u0 u1 h90)
    have v421:= L2 F 52 195 (fun u0 u1 => p17269 u0 h90 u1)
    have v237:= L2 F 52 84 (fun u0 u1 => p17273 u0 u1 h90 h106)
    have v27:= L2 F 67 84 (fun u0 u1 => p17311 u0 u1 h106)
    have v14:= L2 F 84 195 (fun u0 u1 => p17312 u0 u1 h106)
    have v437:= L2 F 4 516 (fun u0 u1 => p18043 u0 h66 u1)
    have v438:= L2 F 517 1322 p18045
    have v461:= L2 F 1323 1342 p18065
    have v206:= L2 F 10 522 (fun u0 u1 => p18085 u0 h69 u1)
    have v476:= L3 F 523 1343 1364 p18089
    have v477:= L2 F 1365 1384 p18109
    have v125:= L2 F 1385 1406 (fun u0 u1 => p18133 h265 u0 u1)
    have v126:= L2 F 1407 1426 p18153
    have v71:= L2 F 28 540 (fun u0 u1 => p18169 u0 h78 u1)
    have v12:= L2 F 1427 1446 p18174
    have v61:= L3 F 541 1427 1448 p18177
    have v72:= L3 F 30 158 542 p18190
    have v131:= L2 F 1447 1466 p18195
    have v130:= L2 F 1449 1468 p18197
    have v187:= L3 F 543 1447 1468 p18198
    have v209:= L3 F 543 1449 1470 p18200
    have v38:= L3 F 34 162 546 p18211
    have v132:= L3 F 547 1467 1488 p18219
    have v133:= L3 F 547 1469 1490 p18221
    have v135:= L3 F 547 1471 1492 p18223
    have v137:= L2 F 1489 1508 p18239
    have v134:= L2 F 1491 1510 p18241
    have v136:= L2 F 1493 1512 p18243
    have v138:= L2 F 1509 1528 p18260
    have v3:= L2 F 1511 1530 p18262
    have v139:= L2 F 1513 1532 p18264
    have v62:= L2 F 1529 1548 p18281
    have v63:= L2 F 1531 1550 p18283
    have v140:= L2 F 1533 1552 p18285
    have v35:= L2 F 52 564 (fun u0 u1 => p18295 u0 h90 u1)
    have v141:= L2 F 1549 1568 p18302
    have v143:= L2 F 1551 1570 p18304
    have v142:= L3 F 565 1549 1570 p18305
    have v42:= L2 F 1553 1572 p18306
    have v144:= L3 F 565 1551 1572 p18307
    have v145:= L3 F 565 1553 1574 p18309
    have v127:= L2 F 1569 1588 p18323
    have v64:= L2 F 1571 1590 p18325
    have v65:= L2 F 1573 1592 p18327
    have v146:= L2 F 1575 1594 p18329
    have v34:= L3 F 58 186 570 p18337
    have v147:= L2 F 1591 1610 p18346
    have v128:= L3 F 571 1589 1610 p18347
    have v149:= L2 F 1593 1612 p18348
    have v148:= L3 F 571 1591 1612 p18349
    have v312:= L2 F 1595 1614 p18350
    have v150:= L3 F 571 1593 1614 p18351
    have v151:= L2 F 1611 1630 p18367
    have v153:= L2 F 1613 1632 p18369
    have v66:= L2 F 1615 1634 p18371
    have v36:= L3 F 66 194 578 p18379
    have v152:= L3 F 579 1631 1652 p18391
    have v156:= L2 F 1635 1654 p18392
    have v154:= L3 F 579 1633 1654 p18393
    have v120:= L3 F 579 1635 1656 p18395
    have v157:= L2 F 1653 1672 p18411
    have v159:= L2 F 1655 1674 p18413
    have v117:= L2 F 1657 1676 p18415
    have v158:= L2 F 1673 1692 p18432
    have v160:= L2 F 1675 1694 p18434
    have v115:= L2 F 1677 1696 p18436
    have v161:= L2 F 1693 1712 p18453
    have v67:= L2 F 1695 1714 p18455
    have v113:= L2 F 1697 1716 p18457
    have v70:= L2 F 84 596 (fun u0 u1 => p18463 u0 h106 u1)
    have v163:= L2 F 1715 1734 p18476
    have v162:= L3 F 597 1713 1734 p18477
    have v112:= L2 F 1717 1736 p18478
    have v122:= L3 F 597 1715 1736 p18479
    have v68:= L2 F 1735 1754 p18497
    have v110:= L2 F 1737 1756 p18499
    have v175:= L3 F 90 218 602 p18505
    have v166:= L2 F 1755 1774 p18518
    have v109:= L2 F 1757 1776 p18520
    have v119:= L3 F 603 1755 1776 p18521
    have v304:= L2 F 1775 1794 p18539
    have v107:= L2 F 1777 1796 p18541
    have v16:= L3 F 100 228 612 p18547
    have v380:= L2 F 1795 1814 p18560
    have v58:= L2 F 1797 1816 p18562
    have v97:= L3 F 613 1795 1816 p18563
    have v480:= L3 F 613 1797 1818 p18565
    have v2:= L3 F 102 230 614 p18568
    have v54:= L2 F 1817 1836 p18583
    have v168:= L3 F 615 1815 1836 p18584
    have v53:= L2 F 1819 1838 p18585
    have v31:= L3 F 615 1817 1838 p18586
    have v93:= L2 F 615 1819 (fun u0 u1 => p18588 u0 u1 h920)
    have v5:= L3 F 106 234 618 p18589
    have v23:= L2 F 1839 1858 p18606
    have v15:= L3 F 619 1837 1858 p18607
    have v30:= L2 F 619 1839 (fun u0 u1 => p18609 u0 u1 h930)
    have v7:= L2 F 1859 1878 p18627
    have v4:= L3 F 114 242 626 p18631
    have v8:= L2 F 627 1879 (fun u0 u1 => p18651 u0 u1 h950)
    have v20:= R v71 (R v72 (R v61 v209 724) 271) 270
    have v92:= R v2 (R v7 (R (R v4 v8 313) v90 121) 939) 115
    have v95:= R (R v53 (R v5 v30 309) 919) (R (R (R v53 (R (R v23 v92 929) v93 307) 919) v57 51) v56 57) 53
    have v55:= R v4 (R v2 (R (R v31 (R v23 v7 929) 919) v8 939) 307) 313
    have v59:= R v107 (R v58 (R (R (R v58 (R (R v16 (R (R (R (R (R v5 (R (R v55 v52 115) v44 121) 117) (R v54 (R (R v15 (R v92 v31 307) 929) v30 919) 918) 309) v470 51) v472 53) v474 57) 50) v480 306) 908) (R v53 (R v23 (R v7 (R (R (R (R v95 (R v2 v52 115) 117) v93 307) (R (R v95 (R v4 v44 121) 117) v96 57) 51) v8 313) 939) 929) 919) 909) (R (R (R (R v54 (R (R (R (R v5 (R (R v15 (R (R v7 (R v2 (R (R v4 v96 57) v8 313) 51) 939) v31 307) 929) v30 919) 309) v91 117) v32 115) v33 121) 918) (R (R v55 v56 57) v57 51) 53) v32 115) v33 121) 114) 908) 898
    have v60:= R v110 (R v109 v59 888) 878
    have v69:= R v7 v8 939
    have v98:= R v97 v31 908
    have v79:= R v125 v126 703
    have v80:= R v137 v138 754
    have v9:= R v139 v140 766
    have v19:= R v63 v143 775
    have v41:= R v64 v147 795
    have v13:= R v65 v149 796
    have v49:= R v157 v158 836
    have v1:= R v159 v160 837
    have v21:= R v67 v163 857
    have v26:= R v70 (R v67 (R v122 v60 868) 857) 298
    have v48:= R v70 (R v161 v162 856) 298
    have v6:= R v175 (R v68 (R v119 v59 888) 877) 301
    have v45:= R v35 (R v63 v144 775) 282
    have v22:= R v34 (R v64 v148 795) 285
    have v81:= R v34 (R v65 v150 796) 285
    have v50:= R v36 (R v151 v152 815) 289
    have v11:= R v36 (R v153 v154 816) 289
    have v18:= R v71 (R v61 v130 724) 270
    have v37:= R v72 v187 271
    have v77:= R v38 (R v131 v132 733) 273
    have v0:= R v38 (R v133 v134 745) 273
    have v10:= R v38 (R v135 v136 746) 273
    have v89:= R v4 v69 313
    have v78:= R v206 (R (R (R v437 v438 258) v461 661) (R v476 v477 682) 671) 261
    have v75:= R v14 (R v421 v94 26) 42
    have v76:= R v3 v19 765
    have v39:= R v12 (R v18 (R v37 v51 15) 14) 723
    have v87:= R (R (R (R (R v12 (R v18 (R v77 (R (R v80 (R (R v62 v141 774) (R v34 (R v127 v128 794) 285) 784) 764) v17 29) 744) 14) 723) v0 734) v3 755) v19 765) v41 785
    have v84:= R (R (R (R (R v12 (R v20 (R v37 (R (R v0 (R v76 v22 785) 755) v17 29) 734) 14) 723) v10 735) v9 756) v42 776) v13 786
    have v85:= R (R (R v20 (R v6 v384 45) 15) v47 109) v29 79
    have v82:= R (R v36 (R v66 (R v120 (R v117 (R v115 (R v113 (R v112 v60 868) 858) 848) 838) 828) 817) 289) v75 97
    have v43:= R v11 v75 97
    have v86:= R (R v66 v156 817) (R v1 (R v21 (R (R v68 v166 877) (R v304 (R v82 (R (R (R (R (R v380 (R (R (R (R v2 (R v16 (R v98 v23 919) 306) 307) (R (R v5 (R v2 (R v16 (R v98 v30 919) 306) 307) 309) (R v89 v44 121) 117) 929) (R (R (R (R v5 (R v16 (R (R v97 v54 908) v15 918) 306) 309) v89 929) v52 117) v90 121) 115) (R (R (R (R v2 (R v5 (R v4 (R v168 (R v15 v69 929) 918) 313) 309) 307) v91 117) v32 115) v33 121) 114) 907) v296 57) v298 51) v300 50) v302 53) 33) 897) 887) 867) 847) 827
    have v74:= R (R v35 (R v145 v146 787) 282) (R v312 v86 807) 797
    exact finish (R (R v237 (R (R (R (R (R v78 v79 692) v354 5) (R (R (R v248 (R (R (R (R (R (R v39 (R v0 (R v3 (R v45 (R v13 (R v43 (R v1 (R v21 (R v6 (R v85 v28 14) 45) 867) 847) 827) 806) 786) 765) 755) 734) v73 33) v10 735) v9 756) v74 776) v40 17) 93) (R (R (R (R (R (R (R (R v12 (R v18 (R v77 (R (R (R v80 (R (R (R v35 (R v62 v142 774) 282) (R v22 (R (R v43 v1 827) v21 847) 806) 785) v6 867) 764) v17 29) v28 45) 744) 14) 723) v0 734) v3 755) v45 765) (R (R v13 (R v81 (R v43 (R (R v1 (R v21 v6 867) 847) v88 45) 827) 29) 806) v82 807) 786) v73 33) v40 17) v29 93) 79) (R (R (R (R (R (R (R v39 (R v0 (R v3 (R v45 (R (R v81 v86 807) (R (R v20 v83 15) v17 14) 29) 786) 765) 755) 734) v10 735) v9 756) v74 776) v40 17) v47 93) v46 79) 109) 713) v358 81) v236 2) 42) (R (R (R (R v78 (R v79 (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R v87 (R v84 (R v50 (R (R v49 (R v48 (R v6 (R (R (R (R v18 (R v0 v76 755) 734) v22 785) v88 29) v28 14) 45) 867) 846) v46 109) 826) 79) 805) v24 81) v25 17) v11 806) v1 827) v26 847) v14 97) v27 33) (R (R v20 (R (R (R (R (R (R (R (R (R (R v12 (R (R (R v87 (R (R (R v37 (R v0 v3 755) 734) v29 79) v19 765) 93) v41 785) v51 15) 723) (R v50 (R v49 (R v48 (R v6 (R (R v84 v46 79) v47 93) 109) 867) 846) 826) 805) v24 81) v25 17) v11 806) v1 827) v26 847) v14 97) v27 33) v28 45) 14) v29 79) 93) v10 735) v9 756) v42 776) v13 786) v11 806) v1 827) v26 847) v14 97) v27 33) v24 81) v25 17) (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R v39 (R v0 (R v3 (R v19 (R v41 (R v22 (R v50 (R (R v49 v48 846) v85 867) 826) 93) 805) 785) 765) 755) 734) v10 735) v9 756) v42 776) v13 786) v11 806) v1 827) v26 847) v14 97) v27 33) v24 81) v25 17) v292 79) v83 29) v51 14) 15) 713) 692) v403 5) v94 42) v215 2) 26)
  have p5400265 : (f 24 → ¬f 36 → f 56 → ¬f 100 → f 126 → f 127 → False):= by
    intro h24 h36 h56 h100 h126 h127
    have h4 : ¬f 4:= fun tmp => p437 tmp h24
    have h16 : ¬f 16:= fun tmp => p440 tmp h24
    have h40 : ¬f 40:= fun tmp => p442 h24 tmp
    have h88 : ¬f 88:= fun tmp => p454 h24 tmp
    have h23 : ¬f 23:= fun tmp => p1339 tmp h24 h56
    have h22 : ¬f 22:= fun tmp => p1349 tmp h24 h56
    have h20 : ¬f 20:= fun tmp => p1355 tmp h24 h56
    have h32 : ¬f 32:= fun tmp => p1358 h24 tmp h56
    have h5 : ¬f 5:= fun tmp => p17077 tmp h36 h100
    have h69 : ¬f 69:= fun tmp => p17078 h36 tmp h100
    have h9 : ¬f 9:= fun tmp => p17142 tmp h36 h100
    have h73 : ¬f 73:= fun tmp => p17143 h36 tmp h100
    have h17 : ¬f 17:= fun tmp => p17198 tmp h36 h100
    have h81 : ¬f 81:= fun tmp => p17199 h36 tmp h100
    have h84 : f 84:= Classical.byContradiction (fun tmp => p17225 h20 h36 tmp h100)
    have h86 : f 86:= Classical.byContradiction (fun tmp => p17241 h22 h36 tmp h100)
    have h87 : f 87:= Classical.byContradiction (fun tmp => p17256 h23 h36 tmp h100)
    have h96 : f 96:= Classical.byContradiction (fun tmp => p17295 h32 h36 tmp h100)
    have h33 : ¬f 33:= fun tmp => p17305 tmp h36 h100
    have h97 : ¬f 97:= fun tmp => p17306 h36 tmp h100
    have h261 : (4 ∉ w):= Classical.byContradiction (fun tmp => p18085 h5 h69 tmp)
    have h681 : c 3 1:= Classical.byContradiction (fun tmp => p18087 h261 tmp)
    have h691 : c 4 1:= Classical.byContradiction (fun tmp => p18107 h681 tmp)
    have h265 : (8 ∉ w):= Classical.byContradiction (fun tmp => p18127 h9 h73 tmp)
    have h702 : c 5 2:= Classical.byContradiction (fun tmp => p18131 h265 h691 tmp)
    have h712 : c 6 2:= Classical.byContradiction (fun tmp => p18151 h702 tmp)
    have h273 : (16 ∉ w):= Classical.byContradiction (fun tmp => p18211 h17 h81 tmp)
    have h289 : (32 ∉ w):= Classical.byContradiction (fun tmp => p18379 h33 h97 tmp)
    have h292 : (35 ∉ w):= Classical.byContradiction (fun tmp => p18400 h36 h100 tmp)
    have h980 : ¬c 32 10:= fun tmp => p18715 tmp
    have h94 : ¬f 94:= fun tmp => p5517 h86 tmp h96 h126
    have h95 : ¬f 95:= fun tmp => p5550 h87 tmp h96 h127
    have h128 : ¬f 128:= fun tmp => p7010 h96 h126 h127 tmp
    have h970 : ¬c 31 10:= fun tmp => p18713 tmp h980
    have h80 : f 80:= Classical.byContradiction (fun tmp => p5620 h32 tmp h88 h94 h95 h96 h128)
    have h92 : f 92:= Classical.byContradiction (fun tmp => p5622 h32 h88 tmp h94 h95 h96 h128)
    have h960 : ¬c 30 10:= fun tmp => p18692 tmp h970
    have h71 : ¬f 71:= fun tmp => p4489 tmp h80
    have h70 : ¬f 70:= fun tmp => p4499 tmp h80
    have h104 : ¬f 104:= fun tmp => p4511 h80 tmp
    have h79 : ¬f 79:= fun tmp => p4863 tmp h80 h96
    have h78 : ¬f 78:= fun tmp => p4873 tmp h80 h96
    have h76 : ¬f 76:= fun tmp => p4879 tmp h80 h96
    have h112 : ¬f 112:= fun tmp => p4885 h80 h96 tmp
    have h91 : ¬f 91:= fun tmp => p5414 h84 tmp h92 h96
    have h90 : ¬f 90:= fun tmp => p5424 h84 tmp h92 h96
    have h124 : ¬f 124:= fun tmp => p5435 h84 h92 h96 tmp
    have h28 : ¬f 28:= fun tmp => p5436 tmp h84 h92 h96
    have h12 : f 12:= Classical.byContradiction (fun tmp => p17172 tmp h36 h76 h100)
    have h26 : f 26:= Classical.byContradiction (fun tmp => p17270 tmp h36 h90 h100)
    have h27 : f 27:= Classical.byContradiction (fun tmp => p17283 tmp h36 h91 h100)
    have h48 : f 48:= Classical.byContradiction (fun tmp => p17329 h36 tmp h100 h112)
    have h60 : f 60:= Classical.byContradiction (fun tmp => p17331 h36 tmp h100 h124)
    have h950 : ¬c 29 10:= fun tmp => p18671 tmp h960
    have h44 : ¬f 44:= fun tmp => p2644 h12 tmp h48 h60
    have h64 : ¬f 64:= fun tmp => p4073 h48 h56 h60 tmp
    have h940 : ¬c 28 10:= fun tmp => p18650 tmp h950
    have h930 : ¬c 27 10:= fun tmp => p18629 tmp h940
    have h920 : ¬c 26 10:= fun tmp => p18608 tmp h930
    let F:= fun n : Nat => if n < 257 then f n else if n < 321 then n-257 ∉ w else if n < 651 then ce ((n-321)/10) ((n-321)%10+1) else c ((n-651)/10) ((n-651)%10+1)
    have v443:= L2 F 7 135 p61
    have v473:= L2 F 5 21 (fun u0 u1 => p539 u0 u1 h12 h26)
    have v309:= L2 F 7 23 (fun u0 u1 => p585 u0 u1 h12 h27)
    have v81:= L2 F 23 87 (fun u0 u1 => p588 u0 h12 h27 u1)
    have v487:= L2 F 20 280 (fun u0 u1 => p668 h4 u0 h12 h16 h28 h44 h76 u1)
    have v33:= L2 F 22 280 (fun u0 u1 => p669 h4 u0 h12 h16 h28 h44 h76 u1)
    have v76:= L2 F 29 31 p690
    have v254:= L2 F 29 59 p699
    have v328:= L2 F 29 91 p700
    have v302:= L2 F 31 59 p709
    have v282:= L2 F 31 91 p710
    have v22:= L2 F 59 187 p736
    have v441:= L4 F 7 71 87 199 p2039
    have v158:= L3 F 85 91 93 (fun u0 u1 u2 => p2752 u0 u1 u2 h48)
    have v285:= L3 F 85 93 125 (fun u0 u1 u2 => p2768 u0 u1 h48 u2)
    have v156:= L3 F 29 85 93 (fun u0 u1 u2 => p2769 u0 u1 u2 h48)
    have v273:= L3 F 85 93 221 (fun u0 u1 u2 => p2770 u0 u1 h48 u2)
    have v256:= L3 F 77 93 125 (fun u0 u1 u2 => p2771 u0 u1 h48 u2)
    have v187:= L3 F 29 77 93 (fun u0 u1 u2 => p2772 u0 u1 u2 h48)
    have v269:= L3 F 77 93 221 (fun u0 u1 u2 => p2773 u0 u1 h48 u2)
    have v340:= L3 F 29 93 125 (fun u0 u1 u2 => p2774 u0 u1 h48 u2)
    have v277:= L3 F 91 95 127 (fun u0 u1 u2 => p2821 u0 u1 h48 u2)
    have v353:= L3 F 79 87 95 (fun u0 u1 u2 => p2824 u0 u1 u2 h48)
    have v112:= L3 F 87 95 127 (fun u0 u1 u2 => p2825 u0 u1 h48 u2)
    have v336:= L3 F 87 95 223 (fun u0 u1 u2 => p2827 u0 u1 h48 u2)
    have v78:= L3 F 79 95 127 (fun u0 u1 u2 => p2828 u0 u1 h48 u2)
    have v334:= L3 F 79 95 223 (fun u0 u1 u2 => p2830 u0 u1 h48 u2)
    have v60:= L3 F 31 95 127 (fun u0 u1 u2 => p2831 u0 u1 h48 u2)
    have v338:= L3 F 95 127 223 (fun u0 u1 u2 => p2832 u0 h48 u1 u2)
    have v4:= L2 F 92 352 (fun u0 u1 => p2922 h16 h40 h44 u0 h48 h64 h112 u1)
    have v0:= L2 F 94 352 (fun u0 u1 => p2923 h16 h40 h44 u0 h48 h64 h112 u1)
    have v2:= L2 F 281 353 p2935
    have v447:= L2 F 101 103 p2957
    have v449:= L2 F 101 107 p2961
    have v451:= L2 F 101 115 p2964
    have v42:= L2 F 103 107 p2971
    have v87:= L2 F 103 115 p2974
    have v41:= L2 F 107 115 p2980
    have v343:= L2 F 117 125 (fun u0 u1 => p3624 h26 u0 h60 u1)
    have v392:= L2 F 117 245 (fun u0 u1 => p3631 h26 u0 h60 u1)
    have v281:= L2 F 119 127 (fun u0 u1 => p3687 h27 u0 h60 u1)
    have v64:= L3 F 116 118 376 (fun u0 u1 u2 => p3792 h28 h44 u0 u1 h60 h64 h124 u2)
    have v55:= L2 F 281 377 p3802
    have v379:= L2 F 133 135 p4125
    have v355:= L2 F 132 134 (fun u0 u1 => p4162 u0 u1 h69 h73 h81 h97)
    have v224:= L3 F 135 167 199 p4252
    have v28:= L2 F 187 219 p4750
    have v7:= L2 F 186 218 (fun u0 u1 => p4757 h69 h73 h78 h79 u0 u1)
    have v217:= L2 F 166 238 (fun u0 u1 => p5219 h23 h71 u0 h87 h88 h95 u1)
    have v377:= L4 F 133 197 205 213 p5703
    have v61:= L4 F 199 207 215 231 p5750
    have v321:= L4 F 135 199 207 215 p5751
    have v440:= L5 F 70 134 199 214 230 (fun u0 u1 u2 u3 u4 => p5762 u0 u1 h97 u2 h100 u3 u4)
    have v34:= L4 F 203 205 207 219 p5819
    have v385:= L4 F 203 207 219 235 p5837
    have v458:= L5 F 76 196 205 220 236 (fun u0 u1 u2 u3 u4 => p5901 u0 h70 u1 u2 h104 u3 u4)
    have v363:= L5 F 76 202 205 220 236 (fun u0 u1 u2 u3 u4 => p5903 u0 h70 u1 u2 h104 u3 u4)
    have v368:= L5 F 76 196 202 205 220 (fun u0 u1 u2 u3 u4 => p5905 u0 h70 u1 u2 u3 h104 u4)
    have v11:= L5 F 78 198 207 222 238 (fun u0 u1 u2 u3 u4 => p5947 u0 h71 u1 u2 h104 u3 u4)
    have v384:= L5 F 78 202 207 222 238 (fun u0 u1 u2 u3 u4 => p5948 u0 h71 u1 u2 h104 u3 u4)
    have v391:= L5 F 78 198 202 207 222 (fun u0 u1 u2 u3 u4 => p5950 u0 h71 u1 u2 u3 h104 u4)
    have v369:= L4 F 205 213 219 221 p6230
    have v365:= L3 F 205 219 221 (fun u0 u1 u2 => p6234 u0 u1 u2 h126)
    have v259:= L3 F 93 213 221 (fun u0 u1 u2 => p6254 u0 u1 u2 h126)
    have v271:= L3 F 93 205 221 (fun u0 u1 u2 => p6257 u0 u1 u2 h126)
    have v319:= L4 F 207 215 219 223 p6283
    have v331:= L3 F 207 215 223 (fun u0 u1 u2 => p6293 u0 u1 u2 h127)
    have v211:= L3 F 95 215 223 (fun u0 u1 u2 => p6297 u0 u1 u2 h127)
    have v371:= L3 F 95 207 223 (fun u0 u1 u2 => p6300 u0 u1 u2 h127)
    have v43:= L2 F 229 231 p6357
    have v423:= L2 F 229 235 p6361
    have v44:= L2 F 229 243 p6364
    have v72:= L2 F 231 235 p6371
    have v383:= L2 F 231 243 p6374
    have v86:= L2 F 235 243 p6380
    have v6:= L4 F 228 230 234 242 (fun u0 u1 u2 u3 => p6394 h81 h97 u0 u1 u2 u3)
    have v152:= L3 F 229 237 245 p6406
    have v453:= L3 F 197 229 245 p6410
    have v252:= L3 F 167 231 239 p6463
    have v266:= L3 F 167 199 231 p6468
    have v245:= L3 F 205 235 237 (fun u0 u1 u2 => p6588 u0 u1 u2 h126)
    have v79:= L3 F 207 235 239 (fun u0 u1 u2 => p6641 u0 u1 u2 h127)
    have v280:= L3 F 207 231 239 (fun u0 u1 u2 => p6647 u0 u1 u2 h127)
    have v202:= L3 F 207 231 239 (fun u0 u1 u2 => p6650 h87 u0 u1 u2)
    have v62:= L2 F 207 239 (fun u0 u1 => p6653 h87 u0 u1 h127)
    have v412:= L3 F 213 243 245 (fun u0 u1 u2 => p6758 u0 u1 u2 h126)
    have v148:= L3 F 117 243 245 (fun u0 u1 u2 => p6760 u0 u1 u2 h126)
    have v414:= L3 F 213 229 245 (fun u0 u1 u2 => p6777 u0 u1 u2 h126)
    have v492:= L3 F 119 215 247 (fun u0 u1 u2 => p6824 u0 u1 u2 h127)
    have v490:= L2 F 219 251 (fun u0 u1 => p6882 u0 u1 h126 h127)
    have v348:= L2 F 187 251 (fun u0 u1 => p6883 u0 u1 h126 h127)
    have v138:= L3 F 187 243 251 (fun u0 u1 u2 => p6887 u0 u1 u2 h126)
    have v140:= L3 F 187 235 251 (fun u0 u1 u2 => p6890 u0 u1 u2 h126)
    have v455:= L4 F 124 220 236 244 (fun u0 u1 u2 u3 => p6958 u0 h94 u1 u2 u3 h126 h128)
    have v52:= L4 F 124 220 236 250 (fun u0 u1 u2 u3 => p6960 u0 h94 u1 u2 u3 h126 h128)
    have v82:= L4 F 124 220 244 250 (fun u0 u1 u2 u3 => p6961 u0 h94 u1 u2 u3 h126 h128)
    have v494:= L4 F 126 222 246 250 (fun u0 u1 u2 u3 => p7003 u0 h95 u1 u2 u3 h127 h128)
    have v10:= L2 F 76 204 (fun u0 u1 => p17325 h36 u0 h100 u1)
    have v1:= L2 F 78 206 (fun u0 u1 => p17326 h36 u0 h100 u1)
    have v57:= L2 F 84 212 (fun u0 u1 => p17327 h36 u0 h100 u1)
    have v3:= L2 F 86 214 (fun u0 u1 => p17328 h36 u0 h100 u1)
    have v268:= L4 F 76 84 204 212 p17335
    have v408:= L3 F 4 132 516 p18043
    have v409:= L2 F 517 1322 p18045
    have v410:= L3 F 6 134 518 p18064
    have v434:= L2 F 1323 1342 p18065
    have v411:= L2 F 519 1342 p18066
    have v444:= L2 F 1343 1364 (fun u0 u1 => p18089 h261 u0 u1)
    have v445:= L2 F 1365 1384 p18109
    have v115:= L2 F 1385 1406 (fun u0 u1 => p18133 h265 u0 u1)
    have v116:= L2 F 1407 1426 p18153
    have v24:= L2 F 28 540 (fun u0 u1 => p18169 u0 h78 u1)
    have v66:= L2 F 1427 1446 p18174
    have v178:= L2 F 541 1446 (fun u0 u1 => p18175 u0 h712 u1)
    have v48:= L3 F 541 1427 1448 p18177
    have v58:= L2 F 30 542 (fun u0 u1 => p18190 u0 h79 u1)
    have v117:= L2 F 1449 1468 p18197
    have v182:= L3 F 543 1447 1468 p18198
    have v247:= L3 F 543 1449 1470 p18200
    have v118:= L2 F 1469 1490 (fun u0 u1 => p18221 h273 u0 u1)
    have v120:= L2 F 1471 1492 (fun u0 u1 => p18223 h273 u0 u1)
    have v119:= L2 F 1491 1510 p18241
    have v121:= L2 F 1493 1512 p18243
    have v15:= L2 F 1511 1530 p18262
    have v122:= L2 F 1513 1532 p18264
    have v124:= L2 F 1531 1550 p18283
    have v123:= L2 F 1533 1552 p18285
    have v125:= L2 F 1551 1570 p18304
    have v69:= L2 F 1553 1572 p18306
    have v51:= L2 F 1571 1590 p18325
    have v128:= L2 F 1573 1592 p18327
    have v174:= L3 F 58 186 570 p18337
    have v126:= L2 F 1591 1610 p18346
    have v129:= L2 F 1593 1612 p18348
    have v127:= L3 F 571 1591 1612 p18349
    have v130:= L2 F 1611 1630 p18367
    have v132:= L2 F 1613 1632 p18369
    have v131:= L2 F 1631 1652 (fun u0 u1 => p18391 h289 u0 u1)
    have v133:= L2 F 1633 1654 (fun u0 u1 => p18393 h289 u0 u1)
    have v134:= L2 F 1653 1674 (fun u0 u1 => p18414 h292 u0 u1)
    have v110:= L2 F 1655 1676 (fun u0 u1 => p18416 h292 u0 u1)
    have v135:= L2 F 1675 1694 p18434
    have v107:= L2 F 1677 1696 p18436
    have v136:= L2 F 1695 1714 p18455
    have v105:= L2 F 1697 1716 p18457
    have v137:= L2 F 1715 1734 p18476
    have v103:= L2 F 1717 1736 p18478
    have v143:= L2 F 1735 1754 p18497
    have v101:= L2 F 1737 1756 p18499
    have v161:= L3 F 90 218 602 p18505
    have v100:= L2 F 1757 1776 p18520
    have v109:= L3 F 603 1755 1776 p18521
    have v98:= L2 F 1777 1796 p18541
    have v479:= L3 F 100 228 612 p18547
    have v45:= L2 F 1797 1816 p18562
    have v486:= L3 F 613 1797 1818 p18565
    have v20:= L3 F 102 230 614 p18568
    have v89:= L2 F 1817 1836 p18583
    have v36:= L2 F 1819 1838 p18585
    have v39:= L3 F 615 1817 1838 p18586
    have v84:= L2 F 615 1819 (fun u0 u1 => p18588 u0 u1 h920)
    have v37:= L3 F 106 234 618 p18589
    have v35:= L2 F 1839 1858 p18606
    have v88:= L3 F 619 1837 1858 p18607
    have v38:= L2 F 619 1839 (fun u0 u1 => p18609 u0 u1 h930)
    have v19:= L2 F 1859 1878 p18627
    have v17:= L3 F 114 242 626 p18631
    have v18:= L2 F 627 1879 (fun u0 u1 => p18651 u0 u1 h950)
    have v65:= R v24 (R v58 (R v48 v247 724) 271) 270
    have v80:= R v4 v256 46
    have v8:= R (R (R (R v268 v269 38) v271 102) v273 42) v259 106
    have v63:= R v0 v371 47
    have v83:= R v20 (R v19 (R (R v17 v18 313) v383 121) 939) 115
    have v85:= R (R v36 (R v37 v38 309) 919) (R (R (R v36 (R (R v35 v83 929) v84 307) 919) v42 51) v41 57) 53
    have v40:= R v17 (R v20 (R (R v39 (R v35 v19 929) 919) v18 939) 307) 313
    have v46:= R v98 (R v45 (R (R (R v45 (R (R v479 (R (R (R (R (R v37 (R (R v40 v72 115) v86 121) 117) (R v89 (R (R v88 (R v83 v39 307) 929) v38 919) 918) 309) v447 51) v449 53) v451 57) 50) v486 306) 908) (R v36 (R v35 (R v19 (R (R (R (R v85 (R v20 v72 115) 117) v84 307) (R (R v85 (R v17 v86 121) 117) v87 57) 51) v18 313) 939) 929) 919) 909) (R (R (R (R v89 (R (R (R (R v37 (R (R v88 (R (R v19 (R v20 (R (R v17 v87 57) v18 313) 51) 939) v39 307) 929) v38 919) 309) v423 117) v43 115) v44 121) 918) (R (R v40 v41 57) v42 51) 53) v43 115) v44 121) 114) 908) 898
    have v12:= R v110 (R v107 (R v105 (R v103 (R v101 (R v100 v46 888) 878) 868) 858) 848) 838
    have v23:= R v0 v112 47
    have v47:= R v444 v445 682
    have v71:= R (R v410 v411 259) v47 671
    have v49:= R v115 v116 703
    have v14:= R v118 v119 745
    have v67:= R v120 v121 746
    have v68:= R v122 v123 766
    have v16:= R v124 v125 775
    have v32:= R v51 v126 795
    have v70:= R v128 v129 796
    have v30:= R v130 v131 815
    have v13:= R v132 v133 816
    have v29:= R v134 v135 837
    have v26:= R v136 v137 857
    have v27:= R v161 (R v143 (R v109 v46 888) 877) 301
    have v31:= R v174 (R v51 v127 795) 285
    have v25:= R v58 v182 271
    have v73:= R (R (R (R (R v66 (R v65 (R v25 (R (R v14 (R (R v15 v16 765) v31 785) 755) v254 29) 734) 14) 723) v67 735) v68 756) v69 776) v70 786
    have v74:= R (R (R (R (R (R (R (R v24 (R v48 v117 724) 270) (R v14 (R v15 (R v16 (R v32 (R v31 (R v30 (R (R v29 v26 847) (R (R v65 (R v27 v282 45) 15) v28 109) 867) 826) 93) 805) 785) 765) 755) 734) v67 735) v68 756) v69 776) v70 786) v13 806) v12 827
    have v77:= R v74 (R (R (R (R v74 (R v73 v302 15) 29) v13 806) v12 827) v22 93) 29
    have v50:= R (R v66 (R v77 (R (R (R (R v25 (R (R v14 (R (R v15 (R (R v16 v32 785) v30 805) 765) v29 826) 755) v26 847) 734) v27 867) v76 15) v328 45) 14) 723) (R (R (R (R v77 (R v73 v76 15) 14) v13 806) v12 827) v28 93) 109
    have v21:= R (R v7 v348 93) v490 109
    have v5:= R v0 v78 47
    have v53:= R v82 v21 125
    have v54:= R (R (R (R (R (R v24 v178 270) v25 723) v14 734) v15 755) v16 765) (R (R (R v32 (R v31 (R v30 (R (R v29 (R v26 v27 867) 847) v28 109) 826) 93) 805) v13 806) v12 827) 785
    have v59:= R (R v54 v60 15) v277 45
    have v75:= R v487 (R (R (R (R (R v71 (R (R (R (R v408 v409 258) v434 661) v47 671) v379 66) 67) v49 692) v50 713) v473 2) (R v33 v309 11) 3) 10
    have v9:= R (R v3 (R (R (R v33 v81 11) (R (R v1 (R (R v1 (R v3 (R (R (R v217 (R (R v11 v62 119) (R (R (R v71 (R (R v440 v441 35) v443 67) 3) v224 67) (R (R v11 v266 99) v252 119) 115) 99) 83) v62 119) (R v49 v50 713) 692) 43) 103) v63 111) 103) v2 176) 140) (R (R (R v33 (R v0 v2 176) 140) v353 47) v81 11) 39) 43) (R (R v75 (R (R (R (R v4 (R v494 (R (R (R v64 (R (R v82 v392 122) v343 62) 58) v492 59) v8 110) 123) 46) (R v0 v211 47) 111) v55 188) v2 176) 140) v21 125) 107
    have v56:= R (R v9 (R (R v3 (R v4 (R (R (R (R (R v0 v59 47) v340 14) v2 176) (R v57 (R (R v7 (R (R v10 (R (R v1 (R (R v355 (R (R (R v391 v34 101) v319 111) v321 99) 67) (R (R (R v1 (R v10 (R (R (R v368 v369 110) v34 101) v377 98) 102) 103) v80 38) v5 39) 66) 103) v5 39) 102) v80 38) 109) v22 93) 106) 29) (R v4 v285 46) 42) 46) 107) v23 43) 63) v2 176
    exact finish (R v75 (R (R v9 (R v0 (R (R v3 (R (R v1 (R (R (R (R v9 (R (R v1 (R v0 (R v4 (R (R (R (R v59 (R (R (R v57 (R v10 (R (R v10 (R (R (R v458 (R v7 (R v455 (R v52 (R (R (R v6 v138 121) v140 117) v453 114) 125) 122) 93) 98) (R (R v363 v34 101) v365 110) 109) v8 110) 102) (R v53 (R (R (R v6 v412 121) v414 114) v245 117) 122) 118) 102) 106) v187 38) (R (R v54 v156 14) v158 45) 42) 14) v60 15) v8 110) (R v9 (R (R v4 (R (R (R v0 (R (R (R v3 (R (R v1 (R (R (R v7 (R (R v53 (R v52 (R (R (R (R (R v11 v63 111) (R (R v6 v61 115) (R (R v384 v385 101) v79 119) 117) 99) (R (R v6 v79 117) v280 115) 119) (R (R v64 v281 59) v148 58) 121) v152 114) 118) 122) v21 125) 109) v22 93) v55 188) 103) v5 39) 107) v23 43) (R (R (R v3 (R v1 v331 103) 107) v334 39) v336 43) 111) 47) v8 110) v56 62) 46) v2 176) 63) 29) 46) 47) 103) v5 39) 63) v2 176) v56 62) (R (R (R (R v11 v78 39) v338 111) v202 119) v61 99) 115) 103) v5 39) 107) v23 43) 47) 63) v2 176) 140)
  exact ⟨p5421057,p5555919,p5400265⟩
