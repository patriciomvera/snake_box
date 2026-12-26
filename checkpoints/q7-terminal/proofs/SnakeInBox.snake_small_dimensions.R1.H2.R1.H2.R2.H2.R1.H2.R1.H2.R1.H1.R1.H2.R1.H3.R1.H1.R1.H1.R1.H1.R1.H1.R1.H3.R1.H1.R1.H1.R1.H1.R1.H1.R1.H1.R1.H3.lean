import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3:= by
  intro z w d h
  dsimp only
  intro h12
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
  have Zca:= fun t2 t4 t34 => upper 2 1 4 34 (by decide) t2 (basePin 0 (by simp) (by decide)) t4 t34
  have Zda:= fun n2 n4 n6 n10 n18 n34 n66 n130 => lowFive 1 3 5 9 17 33 0 (by decide +kernel) n2 n66 n130 n4 n6 n10 n18 n34
  have Zea:= fun n3 n4 n7 n11 n19 n35 n67 n131 => lowFive 2 3 6 10 18 34 0 (by decide +kernel) n3 n67 n131 n4 n7 n11 n19 n35
  have Zfa:= fun t3 t4 t36 => upper 4 3 8 36 (by decide) t4 t3 (basePin 7 (by simp) (by decide)) t36
  have Zga:= fun t2 t4 t20 => upper 4 2 8 20 (by decide) t4 t2 (basePin 7 (by simp) (by decide)) t20
  have Zha:= fun t2 t4 t36 => upper 4 2 8 36 (by decide) t4 t2 (basePin 7 (by simp) (by decide)) t36
  have Zia:= fun t4 t20 t36 => upper 4 8 20 36 (by decide) t4 (basePin 7 (by simp) (by decide)) t20 t36
  have Zja:= fun n4 n68 => square 4 8 68 72 (by unfold near; decide) n4 (basePin 7 (by simp) (by decide)) n68 (alt 7 (by simp) (by decide))
  have Zka:= fun t6 t22 t38 => upper 6 8 22 38 (by decide) t6 (basePin 7 (by simp) (by decide)) t22 t38
  have Zla:= fun n6 n70 => square 6 8 70 72 (by unfold near; decide) n6 (basePin 7 (by simp) (by decide)) n70 (alt 7 (by simp) (by decide))
  have Zma:= fun t3 t7 t39 => upper 7 3 8 39 (by decide) t7 t3 (basePin 7 (by simp) (by decide)) t39
  have Zna:= fun t7 t15 t39 => upper 7 8 15 39 (by decide) t7 (basePin 7 (by simp) (by decide)) t15 t39
  have Zoa:= fun t7 t23 t39 => upper 7 8 23 39 (by decide) t7 (basePin 7 (by simp) (by decide)) t23 t39
  have Zpa:= fun t6 t7 => upper 8 6 7 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t7 (alt 7 (by simp) (by decide))
  have Zqa:= fun t4 t7 => upper 8 4 7 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t7 (alt 7 (by simp) (by decide))
  have Zra:= fun t7 t16 => upper 8 7 16 72 (by decide) (basePin 7 (by simp) (by decide)) t7 t16 (alt 7 (by simp) (by decide))
  have Zsa:= fun t7 t24 => upper 8 7 24 72 (by decide) (basePin 7 (by simp) (by decide)) t7 t24 (alt 7 (by simp) (by decide))
  have Zta:= fun t4 t6 => upper 8 4 6 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t6 (alt 7 (by simp) (by decide))
  have Zua:= fun t6 t16 => upper 8 6 16 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t16 (alt 7 (by simp) (by decide))
  have Zva:= fun t6 t24 => upper 8 6 24 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t24 (alt 7 (by simp) (by decide))
  have Zwa:= fun t4 t16 => upper 8 4 16 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t16 (alt 7 (by simp) (by decide))
  have Zxa:= fun t4 t24 => upper 8 4 24 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t24 (alt 7 (by simp) (by decide))
  have Zya:= fun t4 t40 => upper 8 4 40 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t40 (alt 7 (by simp) (by decide))
  have Zza:= fun t16 t24 => upper 8 16 24 72 (by decide) (basePin 7 (by simp) (by decide)) t16 t24 (alt 7 (by simp) (by decide))
  have ZAa:= fun t16 t40 => upper 8 16 40 72 (by decide) (basePin 7 (by simp) (by decide)) t16 t40 (alt 7 (by simp) (by decide))
  have ZBa : (¬f 4 → ¬f 6 → ¬f 7 → ¬f 16 → ¬f 24 → ¬f 40 → ¬f 136 → False):= by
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
  have ZCa:= fun n24 n88 => square 8 24 72 88 (by unfold near; decide) (basePin 7 (by simp) (by decide)) n24 (alt 7 (by simp) (by decide)) n88
  have ZDa:= fun n40 n104 => square 8 40 72 104 (by unfold near; decide) (basePin 7 (by simp) (by decide)) n40 (alt 7 (by simp) (by decide)) n104
  have ZEa:= fun t3 t11 t27 t43 => upper 11 3 27 43 (by decide) t11 t3 t27 t43
  have ZFa:= fun t11 t27 t43 t75 => upper 11 27 43 75 (by decide) t11 t27 t43 t75
  have ZGa:= fun t14 t29 => upper 13 14 29 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t29 (alt 12 (by simp) (by decide))
  have ZHa : (¬f 5 → ¬f 9 → ¬f 14 → ¬f 15 → ¬f 29 → ¬f 45 → ¬f 141 → False):= by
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
  have ZIa:= fun n14 n78 => square 13 14 77 78 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n14 (alt 12 (by simp) (by decide)) n78
  have ZJa:= fun n15 n79 => square 13 15 77 79 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n15 (alt 12 (by simp) (by decide)) n79
  have ZKa:= fun n29 n93 => square 13 29 77 93 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n29 (alt 12 (by simp) (by decide)) n93
  have ZLa:= fun n45 n109 => square 13 45 77 109 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n45 (alt 12 (by simp) (by decide)) n109
  have ZMa:= exclude 0 12 (by decide +kernel)
  have ZNa:= fun n6 n10 n14 n16 n30 n46 n78 n142 => lowFive 13 5 9 15 29 45 12 (by decide +kernel) n14 n78 n142 n6 n10 n16 n30 n46
  have ZOa:= fun n7 n11 n15 n16 n31 n47 n79 n143 => lowFive 14 6 10 15 30 46 12 (by decide +kernel) n15 n79 n143 n7 n11 n16 n31 n47
  have ZPa:= fun t15 t16 t32 => upper 16 8 15 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t15 t32
  have ZQa:= fun t15 t16 t48 => upper 16 8 15 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t15 t48
  have ZRa:= fun t14 t16 t32 => upper 16 8 14 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t14 t32
  have ZSa:= fun t14 t16 t48 => upper 16 8 14 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t14 t48
  have ZTa:= fun t16 t32 t48 => upper 16 8 32 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t32 t48
  have ZUa:= fun t18 t20 t22 t26 => upper 18 20 22 26 (by decide) t18 t20 t22 t26
  have ZVa:= fun t2 t18 t20 t26 => upper 18 2 20 26 (by decide) t18 t2 t20 t26
  have ZWa:= fun t18 t20 t26 t50 => upper 18 20 26 50 (by decide) t18 t20 t26 t50
  have ZXa:= fun t18 t20 t26 t82 => upper 18 20 26 82 (by decide) t18 t20 t26 t82
  have ZYa:= fun t2 t18 t22 t26 => upper 18 2 22 26 (by decide) t18 t2 t22 t26
  have ZZa:= fun t18 t22 t26 t50 => upper 18 22 26 50 (by decide) t18 t22 t26 t50
  have Zab:= fun t18 t22 t26 t82 => upper 18 22 26 82 (by decide) t18 t22 t26 t82
  have Zbb:= fun t19 t20 t23 t27 => upper 19 20 23 27 (by decide) t19 t20 t23 t27
  have Zcb:= fun t3 t19 t20 t27 => upper 19 3 20 27 (by decide) t19 t3 t20 t27
  have Zdb:= fun t19 t20 t27 t51 => upper 19 20 27 51 (by decide) t19 t20 t27 t51
  have Zeb:= fun t19 t20 t27 t83 => upper 19 20 27 83 (by decide) t19 t20 t27 t83
  have Zfb:= fun t19 t23 t27 t83 => upper 19 23 27 83 (by decide) t19 t23 t27 t83
  have Zgb:= fun t3 t19 t27 t51 => upper 19 3 27 51 (by decide) t19 t3 t27 t51
  have Zhb:= fun t19 t27 t51 t83 => upper 19 27 51 83 (by decide) t19 t27 t51 t83
  have Zib:= fun t18 t19 t20 t24 => upper 20 18 19 24 (by decide) t20 t18 t19 t24
  have Zjb:= fun n4 n18 n20 n24 n28 n52 n84 n148 => lowFive 19 3 17 23 27 51 18 (by decide +kernel) n20 n84 n148 n4 n18 n24 n28 n52
  have Zkb:= fun n4 n19 n20 n24 n28 n52 n84 n148 => lowFive 19 3 18 23 27 51 17 (by decide +kernel) n20 n84 n148 n4 n19 n24 n28 n52
  have Zlb:= fun n4 n18 n19 n20 n24 n52 n84 n148 => lowFive 19 3 17 18 23 51 27 (by decide +kernel) n20 n84 n148 n4 n18 n19 n24 n52
  have Zmb:= fun n4 n18 n19 n20 n24 n28 n84 n148 => lowFive 19 3 17 18 23 27 51 (by decide +kernel) n20 n84 n148 n4 n18 n19 n24 n28
  have Znb:= fun n4 n18 n19 n20 n24 n28 n52 n148 => lowSix 19 3 17 18 23 27 51 (by decide +kernel) n20 n148 n4 n18 n19 n24 n28 n52
  have Zob:= exclude 2 19 (by decide +kernel)
  have Zpb:= fun n5 n17 n21 n22 n29 n53 n85 n149 => lowFive 20 4 16 21 28 52 22 (by decide +kernel) n21 n85 n149 n5 n17 n22 n29 n53
  have Zqb:= exclude 12 20 (by decide +kernel)
  have Zrb:= fun n6 n18 n22 n24 n30 n54 n86 n150 => lowFive 21 5 17 23 29 53 20 (by decide +kernel) n22 n86 n150 n6 n18 n24 n30 n54
  have Zsb:= fun n6 n21 n22 n24 n30 n54 n86 n150 => lowFive 21 5 20 23 29 53 17 (by decide +kernel) n22 n86 n150 n6 n21 n24 n30 n54
  have Ztb:= exclude 19 21 (by decide +kernel)
  have Zub:= fun n7 n19 n23 n24 n31 n55 n87 n151 => lowFive 22 6 18 23 30 54 20 (by decide +kernel) n23 n87 n151 n7 n19 n24 n31 n55
  have Zvb:= fun n7 n21 n23 n24 n31 n55 n87 n151 => lowFive 22 6 20 23 30 54 18 (by decide +kernel) n23 n87 n151 n7 n21 n24 n31 n55
  have Zwb:= fun n7 n19 n21 n23 n24 n31 n87 n151 => lowFive 22 6 18 20 23 30 54 (by decide +kernel) n23 n87 n151 n7 n19 n21 n24 n31
  have Zxb:= exclude 19 22 (by decide +kernel)
  have Zyb:= fun t22 t23 t24 => upper 24 8 22 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t23
  have Zzb:= fun t20 t23 t24 => upper 24 8 20 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t23
  have ZAb:= fun t23 t24 t32 => upper 24 8 23 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t32
  have ZBb:= fun t23 t24 t56 => upper 24 8 23 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t56
  have ZCb:= fun t20 t22 t24 => upper 24 8 20 22 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t22
  have ZDb:= fun t22 t24 t32 => upper 24 8 22 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t32
  have ZEb:= fun t22 t24 t56 => upper 24 8 22 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t56
  have ZFb:= fun t20 t24 t32 => upper 24 8 20 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t32
  have ZGb:= fun t20 t24 t56 => upper 24 8 20 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t56
  have ZHb:= fun t24 t32 t56 => upper 24 8 32 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t32 t56
  have ZIb:= fun t25 t26 t27 t29 => upper 25 26 27 29 (by decide) t25 t26 t27 t29
  have ZJb:= fun t25 t26 t27 t57 => upper 25 26 27 57 (by decide) t25 t26 t27 t57
  have ZKb:= fun t25 t26 t27 t89 => upper 25 26 27 89 (by decide) t25 t26 t27 t89
  have ZLb:= square 25 26 27 28 (by unfold near; decide)
  have ZMb:= fun t18 t25 t26 t30 => upper 26 18 25 30 (by decide) t26 t18 t25 t30
  have ZNb:= fun t25 t26 t30 t58 => upper 26 25 30 58 (by decide) t26 t25 t30 t58
  have ZOb:= fun t18 t25 t26 t58 => upper 26 18 25 58 (by decide) t26 t18 t25 t58
  have ZPb:= fun t18 t26 t28 t30 => upper 26 18 28 30 (by decide) t26 t18 t28 t30
  have ZQb:= fun t26 t28 t30 t58 => upper 26 28 30 58 (by decide) t26 t28 t30 t58
  have ZRb:= fun t18 t26 t28 t58 => upper 26 18 28 58 (by decide) t26 t18 t28 t58
  have ZSb:= fun t18 t26 t30 t58 => upper 26 18 30 58 (by decide) t26 t18 t30 t58
  have ZTb:= fun n10 n18 n26 n28 n30 n58 n90 n154 => lowFive 25 9 17 27 29 57 24 (by decide +kernel) n26 n90 n154 n10 n18 n28 n30 n58
  have ZUb:= fun n10 n18 n25 n26 n30 n58 n90 n154 => lowFive 25 9 17 24 29 57 27 (by decide +kernel) n26 n90 n154 n10 n18 n25 n30 n58
  have ZVb:= fun n10 n18 n25 n26 n28 n58 n90 n154 => lowFive 25 9 17 24 27 57 29 (by decide +kernel) n26 n90 n154 n10 n18 n25 n28 n58
  have ZWb:= fun n10 n25 n26 n28 n30 n58 n90 n154 => lowFive 25 9 24 27 29 57 17 (by decide +kernel) n26 n90 n154 n10 n25 n28 n30 n58
  have ZXb:= square 26 30 58 62 (by unfold near; decide)
  have ZYb:= exclude 19 25 (by decide +kernel)
  have ZZb:= exclude 21 25 (by decide +kernel)
  have Zac:= fun t19 t27 t28 t59 => upper 27 19 28 59 (by decide) t27 t19 t28 t59
  have Zbc:= fun t19 t25 t27 t31 => upper 27 19 25 31 (by decide) t27 t19 t25 t31
  have Zcc:= fun t11 t25 t27 t31 => upper 27 11 25 31 (by decide) t27 t11 t25 t31
  have Zdc:= fun t25 t27 t31 t59 => upper 27 25 31 59 (by decide) t27 t25 t31 t59
  have Zec:= fun t25 t27 t31 t91 => upper 27 25 31 91 (by decide) t27 t25 t31 t91
  have Zfc:= fun t19 t25 t27 t59 => upper 27 19 25 59 (by decide) t27 t19 t25 t59
  have Zgc:= fun t19 t27 t31 t59 => upper 27 19 31 59 (by decide) t27 t19 t31 t59
  have Zhc:= fun t27 t31 t59 t91 => upper 27 31 59 91 (by decide) t27 t31 t59 t91
  have Zic:= fun n11 n19 n25 n27 n31 n59 n91 n155 => lowFive 26 10 18 24 30 58 27 (by decide +kernel) n27 n91 n155 n11 n19 n25 n31 n59
  have Zjc:= fun n11 n19 n27 n28 n31 n59 n91 n155 => lowFive 26 10 18 27 30 58 24 (by decide +kernel) n27 n91 n155 n11 n19 n28 n31 n59
  have Zkc:= fun n11 n25 n27 n28 n31 n59 n91 n155 => lowFive 26 10 24 27 30 58 18 (by decide +kernel) n27 n91 n155 n11 n25 n28 n31 n59
  have Zlc:= exclude 19 26 (by decide +kernel)
  have Zmc:= fun t26 t27 t28 t32 => upper 28 26 27 32 (by decide) t28 t26 t27 t32
  have Znc:= fun t20 t26 t27 t28 => upper 28 20 26 27 (by decide) t28 t20 t26 t27
  have Zoc:= fun t26 t27 t28 t60 => upper 28 26 27 60 (by decide) t28 t26 t27 t60
  have Zpc:= fun t26 t27 t28 t92 => upper 28 26 27 92 (by decide) t28 t26 t27 t92
  have Zqc:= fun t27 t28 t32 t60 => upper 28 27 32 60 (by decide) t28 t27 t32 t60
  have Zrc:= fun t20 t27 t28 t60 => upper 28 20 27 60 (by decide) t28 t20 t27 t60
  have Zsc:= fun t27 t28 t60 t92 => upper 28 27 60 92 (by decide) t28 t27 t60 t92
  have Ztc:= fun t20 t26 t28 t60 => upper 28 20 26 60 (by decide) t28 t20 t26 t60
  have Zuc:= fun t20 t28 t32 t60 => upper 28 20 32 60 (by decide) t28 t20 t32 t60
  have Zvc:= fun t29 t31 t61 => upper 29 13 31 61 (by decide) t29 (basePin 12 (by simp) (by decide)) t31 t61
  have Zwc:= fun t26 t29 t30 t32 => upper 30 26 29 32 (by decide) t30 t26 t29 t32
  have Zxc:= fun t29 t30 t32 t62 => upper 30 29 32 62 (by decide) t30 t29 t32 t62
  have Zyc:= fun t26 t29 t30 t62 => upper 30 26 29 62 (by decide) t30 t26 t29 t62
  have Zzc:= fun t22 t26 t30 t32 => upper 30 22 26 32 (by decide) t30 t22 t26 t32
  have ZAc:= fun t14 t26 t30 t32 => upper 30 14 26 32 (by decide) t30 t14 t26 t32
  have ZBc:= fun t26 t30 t32 t62 => upper 30 26 32 62 (by decide) t30 t26 t32 t62
  have ZCc:= fun t26 t30 t32 t94 => upper 30 26 32 94 (by decide) t30 t26 t32 t94
  have ZDc:= fun t22 t30 t32 t62 => upper 30 22 32 62 (by decide) t30 t22 t32 t62
  have ZEc:= fun t14 t30 t32 t62 => upper 30 14 32 62 (by decide) t30 t14 t32 t62
  have ZFc:= fun t30 t32 t62 t94 => upper 30 32 62 94 (by decide) t30 t32 t62 t94
  have ZGc:= fun t22 t26 t30 t62 => upper 30 22 26 62 (by decide) t30 t22 t26 t62
  have ZHc:= fun t14 t26 t30 t62 => upper 30 14 26 62 (by decide) t30 t14 t26 t62
  have ZIc:= fun t26 t30 t62 t94 => upper 30 26 62 94 (by decide) t30 t26 t62 t94
  have ZJc:= square 30 32 94 96 (by unfold near; decide)
  have ZKc:= fun t27 t29 t31 t32 => upper 31 27 29 32 (by decide) t31 t27 t29 t32
  have ZLc:= fun t23 t27 t31 t32 => upper 31 23 27 32 (by decide) t31 t23 t27 t32
  have ZMc:= fun t15 t27 t31 t32 => upper 31 15 27 32 (by decide) t31 t15 t27 t32
  have ZNc:= fun t27 t31 t32 t63 => upper 31 27 32 63 (by decide) t31 t27 t32 t63
  have ZOc:= fun t27 t31 t32 t95 => upper 31 27 32 95 (by decide) t31 t27 t32 t95
  have ZPc:= fun t23 t31 t32 t63 => upper 31 23 32 63 (by decide) t31 t23 t32 t63
  have ZQc:= fun t23 t27 t31 t63 => upper 31 23 27 63 (by decide) t31 t23 t27 t63
  have ZRc:= fun t15 t27 t31 t63 => upper 31 15 27 63 (by decide) t31 t15 t27 t63
  have ZSc:= fun t27 t31 t63 t95 => upper 31 27 63 95 (by decide) t31 t27 t63 t95
  have ZTc:= square 31 32 95 96 (by unfold near; decide)
  have ZUc:= fun t30 t31 t32 t96 => upper 32 30 31 96 (by decide) t32 t30 t31 t96
  have ZVc:= fun t16 t31 t32 t96 => upper 32 16 31 96 (by decide) t32 t16 t31 t96
  have ZWc:= fun t16 t30 t32 t96 => upper 32 16 30 96 (by decide) t32 t16 t30 t96
  have ZXc:= fun t24 t32 t64 t96 => upper 32 24 64 96 (by decide) t32 t24 t64 t96
  have ZYc:= fun n16 n24 n28 n30 n32 n64 n96 n160 => lowFive 31 15 23 27 29 63 30 (by decide +kernel) n32 n96 n160 n16 n24 n28 n30 n64
  have ZZc:= fun n16 n24 n28 n31 n32 n64 n96 n160 => lowFive 31 15 23 27 30 63 29 (by decide +kernel) n32 n96 n160 n16 n24 n28 n31 n64
  have Zad:= fun n16 n28 n30 n31 n32 n64 n96 n160 => lowFive 31 15 27 29 30 63 23 (by decide +kernel) n32 n96 n160 n16 n28 n30 n31 n64
  have Zbd:= fun n24 n28 n30 n31 n32 n64 n96 n160 => lowFive 31 23 27 29 30 63 15 (by decide +kernel) n32 n96 n160 n24 n28 n30 n31 n64
  have Zcd:= fun n16 n24 n28 n30 n31 n32 n96 n160 => lowFive 31 15 23 27 29 30 63 (by decide +kernel) n32 n96 n160 n16 n24 n28 n30 n31
  have Zdd:= fun n16 n24 n28 n30 n31 n32 n64 n160 => lowSix 31 15 23 27 29 30 63 (by decide +kernel) n32 n160 n16 n24 n28 n30 n31 n64
  have Zed:= exclude 19 31 (by decide +kernel)
  have Zfd:= exclude 21 31 (by decide +kernel)
  have Zgd:= exclude 25 31 (by decide +kernel)
  have Zhd:= exclude 26 31 (by decide +kernel)
  have Zid:= fun t34 t36 t38 t50 => upper 34 36 38 50 (by decide) t34 t36 t38 t50
  have Zjd:= fun t2 t34 t36 t38 => upper 34 2 36 38 (by decide) t34 t2 t36 t38
  have Zkd:= fun t2 t34 t36 t50 => upper 34 2 36 50 (by decide) t34 t2 t36 t50
  have Zld:= fun n2 n33 n34 n36 n42 n50 n98 n162 => lowFive 33 1 32 35 41 49 37 (by decide +kernel) n34 n98 n162 n2 n33 n36 n42 n50
  have Zmd:= exclude 12 33 (by decide +kernel)
  have Znd:= fun t35 t36 t39 t43 => upper 35 36 39 43 (by decide) t35 t36 t39 t43
  have Zod:= fun t35 t36 t39 t51 => upper 35 36 39 51 (by decide) t35 t36 t39 t51
  have Zpd:= fun t3 t35 t36 t39 => upper 35 3 36 39 (by decide) t35 t3 t36 t39
  have Zqd:= fun t35 t36 t43 t51 => upper 35 36 43 51 (by decide) t35 t36 t43 t51
  have Zrd:= fun t3 t35 t36 t43 => upper 35 3 36 43 (by decide) t35 t3 t36 t43
  have Zsd:= fun t3 t35 t36 t51 => upper 35 3 36 51 (by decide) t35 t3 t36 t51
  have Ztd:= square 35 36 43 44 (by unfold near; decide)
  have Zud:= fun t34 t35 t36 t44 => upper 36 34 35 44 (by decide) t36 t34 t35 t44
  have Zvd:= fun t35 t36 t44 t52 => upper 36 35 44 52 (by decide) t36 t35 t44 t52
  have Zwd:= fun t34 t36 t44 t52 => upper 36 34 44 52 (by decide) t36 t34 t44 t52
  have Zxd:= fun t36 t44 t52 t100 => upper 36 44 52 100 (by decide) t36 t44 t52 t100
  have Zyd:= fun n4 n34 n36 n40 n44 n52 n100 n164 => lowFive 35 3 33 39 43 51 34 (by decide +kernel) n36 n100 n164 n4 n34 n40 n44 n52
  have Zzd:= fun n4 n35 n36 n40 n44 n52 n100 n164 => lowFive 35 3 34 39 43 51 33 (by decide +kernel) n36 n100 n164 n4 n35 n40 n44 n52
  have ZAd:= fun n4 n34 n35 n36 n40 n52 n100 n164 => lowFive 35 3 33 34 39 51 43 (by decide +kernel) n36 n100 n164 n4 n34 n35 n40 n52
  have ZBd:= fun n4 n34 n35 n36 n40 n44 n100 n164 => lowFive 35 3 33 34 39 43 51 (by decide +kernel) n36 n100 n164 n4 n34 n35 n40 n44
  have ZCd:= fun n4 n34 n35 n36 n40 n44 n52 n164 => lowSix 35 3 33 34 39 43 51 (by decide +kernel) n36 n164 n4 n34 n35 n40 n44 n52
  have ZDd:= square 36 44 52 60 (by unfold near; decide)
  have ZEd:= exclude 19 35 (by decide +kernel)
  have ZFd:= exclude 22 35 (by decide +kernel)
  have ZGd:= exclude 31 35 (by decide +kernel)
  have ZHd:= fun t37 t38 t39 t45 => upper 37 38 39 45 (by decide) t37 t38 t39 t45
  have ZId:= fun t37 t38 t39 t53 => upper 37 38 39 53 (by decide) t37 t38 t39 t53
  have ZJd:= fun n5 n33 n37 n39 n45 n53 n101 n165 => lowFive 36 4 32 38 44 52 37 (by decide +kernel) n37 n101 n165 n5 n33 n39 n45 n53
  have ZKd:= fun n5 n33 n37 n38 n45 n53 n101 n165 => lowFive 36 4 32 37 44 52 38 (by decide +kernel) n37 n101 n165 n5 n33 n38 n45 n53
  have ZLd:= exclude 12 36 (by decide +kernel)
  have ZMd:= fun t6 t34 t37 t38 => upper 38 6 34 37 (by decide) t38 t6 t34 t37
  have ZNd:= fun t34 t38 t46 t54 => upper 38 34 46 54 (by decide) t38 t34 t46 t54
  have ZOd:= fun t6 t38 t46 t54 => upper 38 6 46 54 (by decide) t38 t6 t46 t54
  have ZPd:= fun n6 n34 n38 n40 n46 n54 n102 n166 => lowFive 37 5 33 39 45 53 36 (by decide +kernel) n38 n102 n166 n6 n34 n40 n46 n54
  have ZQd:= fun n6 n37 n38 n40 n46 n54 n102 n166 => lowFive 37 5 36 39 45 53 33 (by decide +kernel) n38 n102 n166 n6 n37 n40 n46 n54
  have ZRd:= fun t35 t37 t39 t47 => upper 39 35 37 47 (by decide) t39 t35 t37 t47
  have ZSd:= fun t7 t37 t39 t47 => upper 39 7 37 47 (by decide) t39 t7 t37 t47
  have ZTd:= fun t35 t39 t47 t55 => upper 39 35 47 55 (by decide) t39 t35 t47 t55
  have ZUd:= fun t7 t39 t47 t55 => upper 39 7 47 55 (by decide) t39 t7 t47 t55
  have ZVd:= fun n7 n35 n39 n40 n47 n55 n103 n167 => lowFive 38 6 34 39 46 54 36 (by decide +kernel) n39 n103 n167 n7 n35 n40 n47 n55
  have ZWd:= fun n7 n37 n39 n40 n47 n55 n103 n167 => lowFive 38 6 36 39 46 54 34 (by decide +kernel) n39 n103 n167 n7 n37 n40 n47 n55
  have ZXd:= fun n7 n35 n37 n39 n40 n55 n103 n167 => lowFive 38 6 34 36 39 54 46 (by decide +kernel) n39 n103 n167 n7 n35 n37 n40 n55
  have ZYd:= fun n7 n35 n37 n39 n40 n47 n103 n167 => lowFive 38 6 34 36 39 46 54 (by decide +kernel) n39 n103 n167 n7 n35 n37 n40 n47
  have ZZd:= exclude 19 38 (by decide +kernel)
  have Zae:= exclude 22 38 (by decide +kernel)
  have Zbe:= exclude 31 38 (by decide +kernel)
  have Zce:= fun t39 t40 t56 => upper 40 8 39 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t39 t56
  have Zde:= fun t36 t38 t40 => upper 40 8 36 38 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t38
  have Zee:= fun t38 t40 t48 => upper 40 8 38 48 (by decide) t40 (basePin 7 (by simp) (by decide)) t38 t48
  have Zfe:= fun t36 t40 t48 => upper 40 8 36 48 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t48
  have Zge:= fun t36 t40 t56 => upper 40 8 36 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t56
  have Zhe:= fun t40 t48 t56 => upper 40 8 48 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t48 t56
  have Zie:= fun n9 n33 n41 n42 n45 n57 n105 n169 => lowFive 40 8 32 41 44 56 42 (by decide +kernel) n41 n105 n169 n9 n33 n42 n45 n57
  have Zje:= exclude 0 40 (by decide +kernel)
  have Zke:= exclude 12 40 (by decide +kernel)
  have Zle:= fun t11 t43 t44 t59 => upper 43 11 44 59 (by decide) t43 t11 t44 t59
  have Zme:= fun n11 n35 n41 n43 n47 n59 n107 n171 => lowFive 42 10 34 40 46 58 43 (by decide +kernel) n43 n107 n171 n11 n35 n41 n47 n59
  have Zne:= fun n11 n35 n43 n44 n47 n59 n107 n171 => lowFive 42 10 34 43 46 58 40 (by decide +kernel) n43 n107 n171 n11 n35 n44 n47 n59
  have Zoe:= fun n11 n41 n43 n44 n47 n59 n107 n171 => lowFive 42 10 40 43 46 58 34 (by decide +kernel) n43 n107 n171 n11 n41 n44 n47 n59
  have Zpe:= square 43 44 47 48 (by unfold near; decide)
  have Zqe:= exclude 25 42 (by decide +kernel)
  have Zre:= fun t36 t43 t44 t48 => upper 44 36 43 48 (by decide) t44 t36 t43 t48
  have Zse:= fun t43 t44 t48 t60 => upper 44 43 48 60 (by decide) t44 t43 t48 t60
  have Zte:= fun t36 t43 t44 t60 => upper 44 36 43 60 (by decide) t44 t36 t43 t60
  have Zue:= fun t36 t44 t48 t60 => upper 44 36 48 60 (by decide) t44 t36 t48 t60
  have Zve:= fun t44 t48 t60 t108 => upper 44 48 60 108 (by decide) t44 t48 t60 t108
  have Zwe:= fun n12 n36 n42 n44 n48 n60 n108 n172 => lowFive 43 11 35 41 47 59 42 (by decide +kernel) n44 n108 n172 n12 n36 n42 n48 n60
  have Zxe:= fun n12 n42 n43 n44 n48 n60 n108 n172 => lowFive 43 11 41 42 47 59 35 (by decide +kernel) n44 n108 n172 n12 n42 n43 n48 n60
  have Zye:= square 44 48 60 64 (by unfold near; decide)
  have Zze:= exclude 12 43 (by decide +kernel)
  have ZAe:= fun t45 t46 t47 => upper 45 13 46 47 (by decide) t45 (basePin 12 (by simp) (by decide)) t46 t47
  have ZBe:= fun t41 t45 t61 => upper 45 13 41 61 (by decide) t45 (basePin 12 (by simp) (by decide)) t41 t61
  have ZCe:= fun t37 t45 t61 => upper 45 13 37 61 (by decide) t45 (basePin 12 (by simp) (by decide)) t37 t61
  have ZDe:= fun t38 t45 t46 t62 => upper 46 38 45 62 (by decide) t46 t38 t45 t62
  have ZEe:= fun t38 t46 t48 t62 => upper 46 38 48 62 (by decide) t46 t38 t48 t62
  have ZFe:= fun t14 t38 t46 t48 => upper 46 14 38 48 (by decide) t46 t14 t38 t48
  have ZGe:= fun t38 t46 t48 t110 => upper 46 38 48 110 (by decide) t46 t38 t48 t110
  have ZHe:= fun t14 t46 t48 t62 => upper 46 14 48 62 (by decide) t46 t14 t48 t62
  have ZIe:= fun t46 t48 t62 t110 => upper 46 48 62 110 (by decide) t46 t48 t62 t110
  have ZJe:= fun t14 t38 t46 t62 => upper 46 14 38 62 (by decide) t46 t14 t38 t62
  have ZKe:= fun t38 t46 t62 t110 => upper 46 38 62 110 (by decide) t46 t38 t62 t110
  have ZLe:= fun t39 t43 t47 t48 => upper 47 39 43 48 (by decide) t47 t39 t43 t48
  have ZMe:= fun t43 t47 t48 t63 => upper 47 43 48 63 (by decide) t47 t43 t48 t63
  have ZNe:= fun t43 t47 t48 t111 => upper 47 43 48 111 (by decide) t47 t43 t48 t111
  have ZOe:= fun t39 t47 t48 t63 => upper 47 39 48 63 (by decide) t47 t39 t48 t63
  have ZPe:= fun t39 t47 t48 t111 => upper 47 39 48 111 (by decide) t47 t39 t48 t111
  have ZQe:= fun t15 t47 t48 t63 => upper 47 15 48 63 (by decide) t47 t15 t48 t63
  have ZRe:= fun t47 t48 t63 t111 => upper 47 48 63 111 (by decide) t47 t48 t63 t111
  have ZSe:= fun t39 t43 t47 t63 => upper 47 39 43 63 (by decide) t47 t39 t43 t63
  have ZTe:= fun t39 t43 t47 t111 => upper 47 39 43 111 (by decide) t47 t39 t43 t111
  have ZUe:= fun t39 t47 t63 t111 => upper 47 39 63 111 (by decide) t47 t39 t63 t111
  have ZVe:= square 47 48 111 112 (by unfold near; decide)
  have ZWe:= fun t46 t47 t48 t112 => upper 48 46 47 112 (by decide) t48 t46 t47 t112
  have ZXe:= fun t16 t44 t47 t48 => upper 48 16 44 47 (by decide) t48 t16 t44 t47
  have ZYe:= fun t44 t47 t48 t112 => upper 48 44 47 112 (by decide) t48 t44 t47 t112
  have ZZe:= fun t44 t46 t48 t112 => upper 48 44 46 112 (by decide) t48 t44 t46 t112
  have Zaf:= fun t16 t46 t48 t112 => upper 48 16 46 112 (by decide) t48 t16 t46 t112
  have Zbf:= fun t16 t44 t48 t112 => upper 48 16 44 112 (by decide) t48 t16 t44 t112
  have Zcf:= fun n16 n40 n44 n46 n48 n64 n112 n176 => lowFive 47 15 39 43 45 63 46 (by decide +kernel) n48 n112 n176 n16 n40 n44 n46 n64
  have Zdf:= fun n16 n40 n44 n47 n48 n64 n112 n176 => lowFive 47 15 39 43 46 63 45 (by decide +kernel) n48 n112 n176 n16 n40 n44 n47 n64
  have Zef:= fun n16 n40 n46 n47 n48 n64 n112 n176 => lowFive 47 15 39 45 46 63 43 (by decide +kernel) n48 n112 n176 n16 n40 n46 n47 n64
  have Zff:= fun n16 n44 n46 n47 n48 n64 n112 n176 => lowFive 47 15 43 45 46 63 39 (by decide +kernel) n48 n112 n176 n16 n44 n46 n47 n64
  have Zgf:= fun n16 n40 n44 n46 n47 n48 n112 n176 => lowFive 47 15 39 43 45 46 63 (by decide +kernel) n48 n112 n176 n16 n40 n44 n46 n47
  have Zhf:= fun n40 n44 n46 n47 n48 n64 n112 n176 => lowFive 47 39 43 45 46 63 15 (by decide +kernel) n48 n112 n176 n40 n44 n46 n47 n64
  have Zif:= fun n16 n40 n44 n46 n47 n48 n64 n176 => lowSix 47 15 39 43 45 46 63 (by decide +kernel) n48 n176 n16 n40 n44 n46 n47 n64
  have Zjf:= exclude 7 47 (by decide +kernel)
  have Zkf:= exclude 13 47 (by decide +kernel)
  have Zlf:= exclude 14 47 (by decide +kernel)
  have Zmf:= exclude 19 47 (by decide +kernel)
  have Znf:= exclude 25 47 (by decide +kernel)
  have Zof:= exclude 26 47 (by decide +kernel)
  have Zpf:= exclude 31 47 (by decide +kernel)
  have Zqf:= exclude 35 47 (by decide +kernel)
  have Zrf:= exclude 37 47 (by decide +kernel)
  have Zsf:= exclude 38 47 (by decide +kernel)
  have Ztf:= exclude 42 47 (by decide +kernel)
  have Zuf : (¬f 17 → ¬f 33 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → ¬f 177 → False):= by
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
  have Zvf:= exclude 0 48 (by decide +kernel)
  have Zwf:= exclude 12 48 (by decide +kernel)
  have Zxf:= exclude 40 48 (by decide +kernel)
  have Zyf:= fun t18 t50 t54 => upper 50 18 49 54 (by decide) t50 t18 (basePin 48 (by simp) (by decide)) t54
  have Zzf:= fun t18 t50 t58 => upper 50 18 49 58 (by decide) t50 t18 (basePin 48 (by simp) (by decide)) t58
  have ZAf:= fun n18 n34 n50 n52 n54 n58 n114 n178 => lowFive 49 17 33 51 53 57 48 (by decide +kernel) n50 n114 n178 n18 n34 n52 n54 n58
  have ZBf:= fun t19 t51 t55 => upper 51 19 49 55 (by decide) t51 t19 (basePin 48 (by simp) (by decide)) t55
  have ZCf:= fun t19 t35 t51 => upper 51 19 35 49 (by decide) t51 t19 t35 (basePin 48 (by simp) (by decide))
  have ZDf:= fun n19 n35 n51 n52 n55 n59 n115 n179 => lowFive 50 18 34 51 54 58 48 (by decide +kernel) n51 n115 n179 n19 n35 n52 n55 n59
  have ZEf:= fun t36 t51 t52 t56 => upper 52 36 51 56 (by decide) t52 t36 t51 t56
  have ZFf:= fun t36 t51 t52 t60 => upper 52 36 51 60 (by decide) t52 t36 t51 t60
  have ZGf:= fun t36 t50 t52 t56 => upper 52 36 50 56 (by decide) t52 t36 t50 t56
  have ZHf:= fun t36 t52 t56 t60 => upper 52 36 56 60 (by decide) t52 t36 t56 t60
  have ZIf:= fun t20 t52 t56 t60 => upper 52 20 56 60 (by decide) t52 t20 t56 t60
  have ZJf:= fun t52 t56 t60 t116 => upper 52 56 60 116 (by decide) t52 t56 t60 t116
  have ZKf:= fun t20 t36 t52 t56 => upper 52 20 36 56 (by decide) t52 t20 t36 t56
  have ZLf:= fun t36 t52 t56 t116 => upper 52 36 56 116 (by decide) t52 t36 t56 t116
  have ZMf:= fun t20 t52 t56 t116 => upper 52 20 56 116 (by decide) t52 t20 t56 t116
  have ZNf:= fun t20 t36 t52 t60 => upper 52 20 36 60 (by decide) t52 t20 t36 t60
  have ZOf:= fun t36 t52 t60 t116 => upper 52 36 60 116 (by decide) t52 t36 t60 t116
  have ZPf:= fun t20 t52 t60 t116 => upper 52 20 60 116 (by decide) t52 t20 t60 t116
  have ZQf:= fun t20 t36 t52 t116 => upper 52 20 36 116 (by decide) t52 t20 t36 t116
  have ZRf:= fun t53 t55 t61 => upper 53 49 55 61 (by decide) t53 (basePin 48 (by simp) (by decide)) t55 t61
  have ZSf:= fun t37 t53 t61 => upper 53 37 49 61 (by decide) t53 t37 (basePin 48 (by simp) (by decide)) t61
  have ZTf:= fun t38 t53 t54 t62 => upper 54 38 53 62 (by decide) t54 t38 t53 t62
  have ZUf:= fun t38 t54 t56 t62 => upper 54 38 56 62 (by decide) t54 t38 t56 t62
  have ZVf:= fun t22 t54 t56 t62 => upper 54 22 56 62 (by decide) t54 t22 t56 t62
  have ZWf:= fun t54 t56 t62 t118 => upper 54 56 62 118 (by decide) t54 t56 t62 t118
  have ZXf:= fun t22 t38 t54 t56 => upper 54 22 38 56 (by decide) t54 t22 t38 t56
  have ZYf:= fun t38 t54 t56 t118 => upper 54 38 56 118 (by decide) t54 t38 t56 t118
  have ZZf:= fun t22 t54 t56 t118 => upper 54 22 56 118 (by decide) t54 t22 t56 t118
  have Zag:= fun t38 t50 t54 t62 => upper 54 38 50 62 (by decide) t54 t38 t50 t62
  have Zbg:= fun t22 t38 t54 t62 => upper 54 22 38 62 (by decide) t54 t22 t38 t62
  have Zcg:= fun t38 t54 t62 t118 => upper 54 38 62 118 (by decide) t54 t38 t62 t118
  have Zdg:= fun t22 t38 t54 t118 => upper 54 22 38 118 (by decide) t54 t22 t38 t118
  have Zeg:= fun n22 n50 n53 n54 n56 n62 n118 n182 => lowFive 53 21 49 52 55 61 37 (by decide +kernel) n54 n118 n182 n22 n50 n53 n56 n62
  have Zfg:= exclude 48 53 (by decide +kernel)
  have Zgg:= fun t39 t53 t55 t56 => upper 55 39 53 56 (by decide) t55 t39 t53 t56
  have Zhg:= fun t51 t55 t56 t63 => upper 55 51 56 63 (by decide) t55 t51 t56 t63
  have Zig:= fun t39 t51 t55 t56 => upper 55 39 51 56 (by decide) t55 t39 t51 t56
  have Zjg:= fun t39 t55 t56 t63 => upper 55 39 56 63 (by decide) t55 t39 t56 t63
  have Zkg:= fun t23 t55 t56 t63 => upper 55 23 56 63 (by decide) t55 t23 t56 t63
  have Zlg:= fun t55 t56 t63 t119 => upper 55 56 63 119 (by decide) t55 t56 t63 t119
  have Zmg:= fun t23 t39 t55 t56 => upper 55 23 39 56 (by decide) t55 t23 t39 t56
  have Zng:= fun t39 t55 t56 t119 => upper 55 39 56 119 (by decide) t55 t39 t56 t119
  have Zog:= fun t39 t53 t55 t63 => upper 55 39 53 63 (by decide) t55 t39 t53 t63
  have Zpg:= fun t23 t39 t53 t55 => upper 55 23 39 53 (by decide) t55 t23 t39 t53
  have Zqg:= fun t39 t51 t55 t63 => upper 55 39 51 63 (by decide) t55 t39 t51 t63
  have Zrg:= fun t23 t51 t55 t63 => upper 55 23 51 63 (by decide) t55 t23 t51 t63
  have Zsg:= fun t23 t39 t51 t55 => upper 55 23 39 51 (by decide) t55 t23 t39 t51
  have Ztg:= fun t23 t39 t55 t63 => upper 55 23 39 63 (by decide) t55 t23 t39 t63
  have Zug:= fun t39 t55 t63 t119 => upper 55 39 63 119 (by decide) t55 t39 t63 t119
  have Zvg:= fun t23 t55 t63 t119 => upper 55 23 63 119 (by decide) t55 t23 t63 t119
  have Zwg:= square 55 56 63 64 (by unfold near; decide)
  have Zxg:= square 55 56 119 120 (by unfold near; decide)
  have Zyg:= fun t24 t54 t55 t56 => upper 56 24 54 55 (by decide) t56 t24 t54 t55
  have Zzg:= fun t52 t54 t56 t120 => upper 56 52 54 120 (by decide) t56 t52 t54 t120
  have ZAg:= fun t24 t52 t56 t120 => upper 56 24 52 120 (by decide) t56 t24 t52 t120
  have ZBg:= fun n24 n40 n52 n54 n56 n64 n120 n184 => lowFive 55 23 39 51 53 63 54 (by decide +kernel) n56 n120 n184 n24 n40 n52 n54 n64
  have ZCg:= fun n24 n40 n52 n55 n56 n64 n120 n184 => lowFive 55 23 39 51 54 63 53 (by decide +kernel) n56 n120 n184 n24 n40 n52 n55 n64
  have ZDg:= fun n24 n40 n54 n55 n56 n64 n120 n184 => lowFive 55 23 39 53 54 63 51 (by decide +kernel) n56 n120 n184 n24 n40 n54 n55 n64
  have ZEg:= fun n24 n40 n52 n54 n55 n56 n120 n184 => lowFive 55 23 39 51 53 54 63 (by decide +kernel) n56 n120 n184 n24 n40 n52 n54 n55
  have ZFg:= fun n40 n52 n54 n55 n56 n64 n120 n184 => lowFive 55 39 51 53 54 63 23 (by decide +kernel) n56 n120 n184 n40 n52 n54 n55 n64
  have ZGg:= fun n24 n40 n52 n54 n55 n56 n64 n184 => lowSix 55 23 39 51 53 54 63 (by decide +kernel) n56 n184 n24 n40 n52 n54 n55 n64
  have ZHg:= exclude 1 55 (by decide +kernel)
  have ZIg:= exclude 2 55 (by decide +kernel)
  have ZJg:= exclude 7 55 (by decide +kernel)
  have ZKg:= exclude 13 55 (by decide +kernel)
  have ZLg:= exclude 14 55 (by decide +kernel)
  have ZMg:= exclude 19 55 (by decide +kernel)
  have ZNg:= exclude 21 55 (by decide +kernel)
  have ZOg:= exclude 22 55 (by decide +kernel)
  have ZPg:= exclude 25 55 (by decide +kernel)
  have ZQg:= exclude 26 55 (by decide +kernel)
  have ZRg:= exclude 31 55 (by decide +kernel)
  have ZSg:= exclude 35 55 (by decide +kernel)
  have ZTg:= exclude 37 55 (by decide +kernel)
  have ZUg:= exclude 38 55 (by decide +kernel)
  have ZVg:= exclude 42 55 (by decide +kernel)
  have ZWg:= exclude 47 55 (by decide +kernel)
  have ZXg:= exclude 49 55 (by decide +kernel)
  have ZYg:= exclude 50 55 (by decide +kernel)
  have ZZg:= fun t26 t57 t58 t60 => upper 58 26 57 60 (by decide) t58 t26 t57 t60
  have Zah:= fun t26 t57 t58 t62 => upper 58 26 57 62 (by decide) t58 t26 t57 t62
  have Zbh:= fun t26 t58 t60 t62 => upper 58 26 60 62 (by decide) t58 t26 t60 t62
  have Zch:= fun t58 t60 t62 t122 => upper 58 60 62 122 (by decide) t58 t60 t62 t122
  have Zdh:= fun t26 t50 t58 t60 => upper 58 26 50 60 (by decide) t58 t26 t50 t60
  have Zeh:= fun t26 t58 t60 t122 => upper 58 26 60 122 (by decide) t58 t26 t60 t122
  have Zfh:= fun t26 t50 t58 t62 => upper 58 26 50 62 (by decide) t58 t26 t50 t62
  have Zgh:= fun t26 t58 t62 t122 => upper 58 26 62 122 (by decide) t58 t26 t62 t122
  have Zhh:= square 58 60 62 64 (by unfold near; decide)
  have Zih:= fun t27 t59 t60 t63 => upper 59 27 60 63 (by decide) t59 t27 t60 t63
  have Zjh:= fun t27 t43 t59 t60 => upper 59 27 43 60 (by decide) t59 t27 t43 t60
  have Zkh:= fun t27 t59 t60 t123 => upper 59 27 60 123 (by decide) t59 t27 t60 t123
  have Zlh:= fun t27 t51 t59 t63 => upper 59 27 51 63 (by decide) t59 t27 t51 t63
  have Zmh:= fun t27 t43 t59 t63 => upper 59 27 43 63 (by decide) t59 t27 t43 t63
  have Znh:= fun t27 t59 t63 t123 => upper 59 27 63 123 (by decide) t59 t27 t63 t123
  have Zoh:= fun t27 t43 t51 t59 => upper 59 27 43 51 (by decide) t59 t27 t43 t51
  have Zph:= fun t27 t43 t59 t123 => upper 59 27 43 123 (by decide) t59 t27 t43 t123
  have Zqh:= fun t44 t58 t60 t124 => upper 60 44 58 124 (by decide) t60 t44 t58 t124
  have Zrh:= fun t44 t52 t60 t124 => upper 60 44 52 124 (by decide) t60 t44 t52 t124
  have Zsh:= fun t28 t44 t60 t124 => upper 60 28 44 124 (by decide) t60 t28 t44 t124
  have Zth:= fun n28 n44 n52 n58 n60 n64 n124 n188 => lowFive 59 27 43 51 57 63 58 (by decide +kernel) n60 n124 n188 n28 n44 n52 n58 n64
  have Zuh:= fun n28 n44 n52 n59 n60 n64 n124 n188 => lowFive 59 27 43 51 58 63 57 (by decide +kernel) n60 n124 n188 n28 n44 n52 n59 n64
  have Zvh:= fun n28 n44 n52 n58 n59 n60 n124 n188 => lowFive 59 27 43 51 57 58 63 (by decide +kernel) n60 n124 n188 n28 n44 n52 n58 n59
  have Zwh:= fun n28 n44 n58 n59 n60 n64 n124 n188 => lowFive 59 27 43 57 58 63 51 (by decide +kernel) n60 n124 n188 n28 n44 n58 n59 n64
  have Zxh:= fun n28 n52 n58 n59 n60 n64 n124 n188 => lowFive 59 27 51 57 58 63 43 (by decide +kernel) n60 n124 n188 n28 n52 n58 n59 n64
  have Zyh:= fun n44 n52 n58 n59 n60 n64 n124 n188 => lowFive 59 43 51 57 58 63 27 (by decide +kernel) n60 n124 n188 n44 n52 n58 n59 n64
  have Zzh:= fun n28 n44 n52 n58 n59 n60 n64 n188 => lowSix 59 27 43 51 57 58 63 (by decide +kernel) n60 n188 n28 n44 n52 n58 n59 n64
  have ZAh:= exclude 7 59 (by decide +kernel)
  have ZBh:= exclude 19 59 (by decide +kernel)
  have ZCh:= exclude 25 59 (by decide +kernel)
  have ZDh:= exclude 26 59 (by decide +kernel)
  have ZEh:= exclude 31 59 (by decide +kernel)
  have ZFh:= exclude 35 59 (by decide +kernel)
  have ZGh:= exclude 37 59 (by decide +kernel)
  have ZHh:= exclude 42 59 (by decide +kernel)
  have ZIh:= exclude 47 59 (by decide +kernel)
  have ZJh:= exclude 55 59 (by decide +kernel)
  have ZKh:= fun t57 t61 t62 t63 => upper 61 57 62 63 (by decide) t61 t57 t62 t63
  have ZLh:= fun t53 t61 t62 t63 => upper 61 53 62 63 (by decide) t61 t53 t62 t63
  have ZMh:= fun t45 t61 t62 t63 => upper 61 45 62 63 (by decide) t61 t45 t62 t63
  have ZNh:= fun t29 t61 t62 t63 => upper 61 29 62 63 (by decide) t61 t29 t62 t63
  have ZOh:= fun t61 t62 t63 t125 => upper 61 62 63 125 (by decide) t61 t62 t63 t125
  have ZPh:= fun t45 t61 t62 t125 => upper 61 45 62 125 (by decide) t61 t45 t62 t125
  have ZQh:= fun n29 n45 n53 n57 n61 n63 n125 n189 => lowFive 60 28 44 52 56 62 61 (by decide +kernel) n61 n125 n189 n29 n45 n53 n57 n63
  have ZRh:= fun n29 n45 n53 n57 n61 n62 n125 n189 => lowFive 60 28 44 52 56 61 62 (by decide +kernel) n61 n125 n189 n29 n45 n53 n57 n62
  have ZSh:= exclude 12 60 (by decide +kernel)
  have ZTh:= exclude 48 60 (by decide +kernel)
  have ZUh:= fun t54 t58 t61 t62 => upper 62 54 58 61 (by decide) t62 t54 t58 t61
  have ZVh:= fun t30 t46 t61 t62 => upper 62 30 46 61 (by decide) t62 t30 t46 t61
  have ZWh:= fun t30 t54 t62 t126 => upper 62 30 54 126 (by decide) t62 t30 t54 t126
  have ZXh:= fun n30 n46 n54 n58 n62 n64 n126 n190 => lowFive 61 29 45 53 57 63 60 (by decide +kernel) n62 n126 n190 n30 n46 n54 n58 n64
  have ZYh:= fun n30 n46 n54 n58 n61 n62 n126 n190 => lowFive 61 29 45 53 57 60 63 (by decide +kernel) n62 n126 n190 n30 n46 n54 n58 n61
  have ZZh:= fun n30 n46 n54 n61 n62 n64 n126 n190 => lowFive 61 29 45 53 60 63 57 (by decide +kernel) n62 n126 n190 n30 n46 n54 n61 n64
  have Zai:= fun n30 n46 n58 n61 n62 n64 n126 n190 => lowFive 61 29 45 57 60 63 53 (by decide +kernel) n62 n126 n190 n30 n46 n58 n61 n64
  have Zbi:= fun n30 n54 n58 n61 n62 n64 n126 n190 => lowFive 61 29 53 57 60 63 45 (by decide +kernel) n62 n126 n190 n30 n54 n58 n61 n64
  have Zci:= fun n46 n54 n58 n61 n62 n64 n126 n190 => lowFive 61 45 53 57 60 63 29 (by decide +kernel) n62 n126 n190 n46 n54 n58 n61 n64
  have Zdi:= exclude 19 61 (by decide +kernel)
  have Zei:= exclude 25 61 (by decide +kernel)
  have Zfi:= exclude 26 61 (by decide +kernel)
  have Zgi:= exclude 31 61 (by decide +kernel)
  have Zhi:= exclude 35 61 (by decide +kernel)
  have Zii:= exclude 37 61 (by decide +kernel)
  have Zji:= exclude 47 61 (by decide +kernel)
  have Zki:= exclude 55 61 (by decide +kernel)
  have Zli:= exclude 59 61 (by decide +kernel)
  have Zmi:= fun t55 t59 t61 t63 => upper 63 55 59 61 (by decide) t63 t55 t59 t61
  have Zni:= fun t47 t59 t61 t63 => upper 63 47 59 61 (by decide) t63 t47 t59 t61
  have Zoi:= fun t47 t55 t61 t63 => upper 63 47 55 61 (by decide) t63 t47 t55 t61
  have Zpi:= fun t55 t61 t63 t127 => upper 63 55 61 127 (by decide) t63 t55 t61 t127
  have Zqi:= fun t31 t47 t61 t63 => upper 63 31 47 61 (by decide) t63 t31 t47 t61
  have Zri:= fun t47 t61 t63 t127 => upper 63 47 61 127 (by decide) t63 t47 t61 t127
  have Zsi:= fun n31 n47 n55 n59 n63 n64 n127 n191 => lowFive 62 30 46 54 58 63 60 (by decide +kernel) n63 n127 n191 n31 n47 n55 n59 n64
  have Zti:= fun n31 n47 n55 n61 n63 n64 n127 n191 => lowFive 62 30 46 54 60 63 58 (by decide +kernel) n63 n127 n191 n31 n47 n55 n61 n64
  have Zui:= fun n31 n47 n59 n61 n63 n64 n127 n191 => lowFive 62 30 46 58 60 63 54 (by decide +kernel) n63 n127 n191 n31 n47 n59 n61 n64
  have Zvi:= fun n31 n55 n59 n61 n63 n64 n127 n191 => lowFive 62 30 54 58 60 63 46 (by decide +kernel) n63 n127 n191 n31 n55 n59 n61 n64
  have Zwi:= fun n47 n55 n59 n61 n63 n64 n127 n191 => lowFive 62 46 54 58 60 63 30 (by decide +kernel) n63 n127 n191 n47 n55 n59 n61 n64
  have Zxi:= exclude 19 62 (by decide +kernel)
  have Zyi:= exclude 25 62 (by decide +kernel)
  have Zzi:= exclude 26 62 (by decide +kernel)
  have ZAi:= exclude 31 62 (by decide +kernel)
  have ZBi:= exclude 35 62 (by decide +kernel)
  have ZCi:= exclude 38 62 (by decide +kernel)
  have ZDi:= exclude 47 62 (by decide +kernel)
  have ZEi:= exclude 55 62 (by decide +kernel)
  have ZFi:= exclude 59 62 (by decide +kernel)
  have ZGi:= exclude 61 62 (by decide +kernel)
  have ZHi:= fun t60 t62 t63 t64 => upper 64 60 62 63 (by decide) t64 t60 t62 t63
  have ZIi:= fun t56 t62 t63 t64 => upper 64 56 62 63 (by decide) t64 t56 t62 t63
  have ZJi:= fun t48 t62 t63 t64 => upper 64 48 62 63 (by decide) t64 t48 t62 t63
  have ZKi:= fun t32 t62 t63 t64 => upper 64 32 62 63 (by decide) t64 t32 t62 t63
  have ZLi:= fun t56 t60 t63 t64 => upper 64 56 60 63 (by decide) t64 t56 t60 t63
  have ZMi:= fun t48 t60 t63 t64 => upper 64 48 60 63 (by decide) t64 t48 t60 t63
  have ZNi:= fun t48 t56 t63 t64 => upper 64 48 56 63 (by decide) t64 t48 t56 t63
  have ZOi:= fun t32 t56 t63 t64 => upper 64 32 56 63 (by decide) t64 t32 t56 t63
  have ZPi:= fun t32 t48 t63 t64 => upper 64 32 48 63 (by decide) t64 t32 t48 t63
  have ZQi:= fun t56 t60 t62 t64 => upper 64 56 60 62 (by decide) t64 t56 t60 t62
  have ZRi:= fun t48 t60 t62 t64 => upper 64 48 60 62 (by decide) t64 t48 t60 t62
  have ZSi:= fun t32 t60 t62 t64 => upper 64 32 60 62 (by decide) t64 t32 t60 t62
  have ZTi:= fun t48 t56 t62 t64 => upper 64 48 56 62 (by decide) t64 t48 t56 t62
  have ZUi:= fun t32 t56 t62 t64 => upper 64 32 56 62 (by decide) t64 t32 t56 t62
  have ZVi:= fun t32 t48 t62 t64 => upper 64 32 48 62 (by decide) t64 t32 t48 t62
  have ZWi:= fun t48 t56 t60 t64 => upper 64 48 56 60 (by decide) t64 t48 t56 t60
  have ZXi:= fun t32 t56 t60 t64 => upper 64 32 56 60 (by decide) t64 t32 t56 t60
  have ZYi:= fun t56 t60 t64 t128 => upper 64 56 60 128 (by decide) t64 t56 t60 t128
  have ZZi:= fun t32 t48 t60 t64 => upper 64 32 48 60 (by decide) t64 t32 t48 t60
  have Zaj:= fun t48 t60 t64 t128 => upper 64 48 60 128 (by decide) t64 t48 t60 t128
  have Zbj:= fun t32 t48 t56 t64 => upper 64 32 48 56 (by decide) t64 t32 t48 t56
  have Zcj:= fun t48 t56 t64 t128 => upper 64 48 56 128 (by decide) t64 t48 t56 t128
  have Zdj:= fun t66 t97 => upper 65 1 66 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t66 t97
  have Zej:= fun t68 t76 t84 => upper 68 72 76 84 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t84
  have Zfj:= fun t68 t76 t100 => upper 68 72 76 100 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t100
  have Zgj:= fun t68 t84 t100 => upper 68 72 84 100 (by decide) t68 (alt 7 (by simp) (by decide)) t84 t100
  have Zhj:= fun t70 t78 t86 => upper 70 72 78 86 (by decide) t70 (alt 7 (by simp) (by decide)) t78 t86
  have Zij:= fun t70 t86 t102 => upper 70 72 86 102 (by decide) t70 (alt 7 (by simp) (by decide)) t86 t102
  have Zjj:= fun n6 n66 n69 n70 n78 n86 n102 => sideFive 5 1 4 13 21 37 7 (by decide +kernel) n70 n6 n66 n69 n78 n86 n102
  have Zkj:= fun t71 t79 t87 => upper 71 72 79 87 (by decide) t71 (alt 7 (by simp) (by decide)) t79 t87
  have Zlj:= fun t71 t87 t103 => upper 71 72 87 103 (by decide) t71 (alt 7 (by simp) (by decide)) t87 t103
  have Zmj:= fun n7 n67 n69 n71 n79 n87 n103 => sideFive 6 2 4 14 22 38 7 (by decide +kernel) n71 n7 n67 n69 n79 n87 n103
  have Znj:= fun t70 t71 => upper 72 8 70 71 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t71
  have Zoj:= fun t68 t71 => upper 72 8 68 71 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t71
  have Zpj:= fun t71 t80 => upper 72 8 71 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t80
  have Zqj:= fun t71 t88 => upper 72 8 71 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t88
  have Zrj:= fun t71 t104 => upper 72 8 71 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t104
  have Zsj:= fun t68 t70 => upper 72 8 68 70 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t70
  have Ztj:= fun t70 t80 => upper 72 8 70 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t80
  have Zuj:= fun t70 t88 => upper 72 8 70 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t88
  have Zvj:= fun t70 t104 => upper 72 8 70 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t104
  have Zwj:= fun t68 t80 => upper 72 8 68 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t80
  have Zxj:= fun t68 t88 => upper 72 8 68 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t88
  have Zyj:= fun t68 t104 => upper 72 8 68 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t104
  have Zzj:= fun t80 t88 => upper 72 8 80 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t80 t88
  have ZAj:= fun t80 t104 => upper 72 8 80 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t80 t104
  have ZBj:= fun t88 t104 => upper 72 8 88 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t88 t104
  have ZCj : (¬f 68 → ¬f 70 → ¬f 71 → ¬f 80 → ¬f 88 → ¬f 104 → False):= by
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
  have ZDj:= fun t74 t76 t78 t106 => upper 74 76 78 106 (by decide) t74 t76 t78 t106
  have ZEj:= fun t74 t76 t90 t106 => upper 74 76 90 106 (by decide) t74 t76 t90 t106
  have ZFj:= fun t10 t74 t76 t106 => upper 74 10 76 106 (by decide) t74 t10 t76 t106
  have ZGj:= square 74 76 106 108 (by unfold near; decide)
  have ZHj:= square 74 90 106 122 (by unfold near; decide)
  have ZIj:= fun t75 t76 t79 t91 => upper 75 76 79 91 (by decide) t75 t76 t79 t91
  have ZJj:= fun t75 t76 t79 t107 => upper 75 76 79 107 (by decide) t75 t76 t79 t107
  have ZKj:= fun t75 t76 t91 t107 => upper 75 76 91 107 (by decide) t75 t76 t91 t107
  have ZLj:= fun t11 t75 t76 t107 => upper 75 11 76 107 (by decide) t75 t11 t76 t107
  have ZMj:= fun n11 n67 n73 n75 n79 n91 n107 => sideFive 10 2 8 14 26 42 11 (by decide +kernel) n75 n11 n67 n73 n79 n91 n107
  have ZNj:= fun t74 t75 t76 t80 => upper 76 74 75 80 (by decide) t76 t74 t75 t80
  have ZOj:= fun t68 t74 t75 t76 => upper 76 68 74 75 (by decide) t76 t68 t74 t75
  have ZPj:= fun t74 t75 t76 t92 => upper 76 74 75 92 (by decide) t76 t74 t75 t92
  have ZQj:= fun t68 t75 t76 t92 => upper 76 68 75 92 (by decide) t76 t68 t75 t92
  have ZRj:= fun t68 t74 t76 t92 => upper 76 68 74 92 (by decide) t76 t68 t74 t92
  have ZSj:= fun n12 n68 n74 n76 n80 n92 n108 => sideFive 11 3 9 15 27 43 10 (by decide +kernel) n76 n12 n68 n74 n80 n92 n108
  have ZTj:= fun n12 n68 n75 n76 n80 n92 n108 => sideFive 11 3 10 15 27 43 9 (by decide +kernel) n76 n12 n68 n75 n80 n92 n108
  have ZUj:= fun n12 n68 n74 n75 n76 n92 n108 => sideFive 11 3 9 10 27 43 15 (by decide +kernel) n76 n12 n68 n74 n75 n92 n108
  have ZVj:= fun n12 n74 n75 n76 n80 n92 n108 => sideFive 11 9 10 15 27 43 3 (by decide +kernel) n76 n12 n74 n75 n80 n92 n108
  have ZWj:= fun n12 n68 n74 n75 n76 n80 n108 => sideFive 11 3 9 10 15 43 27 (by decide +kernel) n76 n12 n68 n74 n75 n80 n108
  have ZXj:= fun n12 n68 n74 n75 n76 n80 n92 => sideFive 11 3 9 10 15 27 43 (by decide +kernel) n76 n12 n68 n74 n75 n80 n92
  have ZYj:= fun t78 t79 => upper 77 13 78 79 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t79
  have ZZj:= fun t79 t93 => upper 77 13 79 93 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t79 t93
  have Zak:= fun t79 t109 => upper 77 13 79 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t79 t109
  have Zbk:= fun t93 t109 => upper 77 13 93 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t93 t109
  have Zck : (¬f 69 → ¬f 73 → ¬f 78 → ¬f 79 → ¬f 93 → ¬f 109 → False):= by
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
  have Zdk:= fun t78 t80 t110 => upper 78 77 80 110 (by decide) t78 (alt 12 (by simp) (by decide)) t80 t110
  have Zek:= fun t74 t78 t94 => upper 78 74 77 94 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t94
  have Zfk:= fun t78 t94 t110 => upper 78 77 94 110 (by decide) t78 (alt 12 (by simp) (by decide)) t94 t110
  have Zgk:= fun n14 n70 n74 n78 n80 n94 n110 => sideFive 13 5 9 15 29 45 12 (by decide +kernel) n78 n14 n70 n74 n80 n94 n110
  have Zhk:= fun t75 t79 t95 => upper 79 75 77 95 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t95
  have Zik:= fun t75 t79 t111 => upper 79 75 77 111 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t111
  have Zjk:= fun t71 t79 t95 => upper 79 71 77 95 (by decide) t79 t71 (alt 12 (by simp) (by decide)) t95
  have Zkk:= fun t71 t79 t111 => upper 79 71 77 111 (by decide) t79 t71 (alt 12 (by simp) (by decide)) t111
  have Zlk:= fun t79 t95 t111 => upper 79 77 95 111 (by decide) t79 (alt 12 (by simp) (by decide)) t95 t111
  have Zmk:= fun n15 n71 n75 n79 n80 n95 n111 => sideFive 14 6 10 15 30 46 12 (by decide +kernel) n79 n15 n71 n75 n80 n95 n111
  have Znk:= fun t76 t79 t80 => upper 80 72 76 79 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t79
  have Zok:= fun t79 t80 t96 => upper 80 72 79 96 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t96
  have Zpk:= fun t78 t80 t96 => upper 80 72 78 96 (by decide) t80 (alt 7 (by simp) (by decide)) t78 t96
  have Zqk:= fun t76 t80 t96 => upper 80 72 76 96 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t96
  have Zrk:= fun t76 t80 t112 => upper 80 72 76 112 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t112
  have Zsk:= fun t80 t96 t112 => upper 80 72 96 112 (by decide) t80 (alt 7 (by simp) (by decide)) t96 t112
  have Ztk:= fun t82 t84 t86 t90 => upper 82 84 86 90 (by decide) t82 t84 t86 t90
  have Zuk:= fun t18 t82 t84 t86 => upper 82 18 84 86 (by decide) t82 t18 t84 t86
  have Zvk:= fun t18 t82 t86 t90 => upper 82 18 86 90 (by decide) t82 t18 t86 t90
  have Zwk:= fun n18 n66 n81 n82 n86 n90 n114 => sideFive 17 1 16 21 25 49 19 (by decide +kernel) n82 n18 n66 n81 n86 n90 n114
  have Zxk:= fun n18 n66 n81 n82 n84 n90 n114 => sideFive 17 1 16 19 25 49 21 (by decide +kernel) n82 n18 n66 n81 n84 n90 n114
  have Zyk:= fun t19 t83 t84 t87 => upper 83 19 84 87 (by decide) t83 t19 t84 t87
  have Zzk:= fun n19 n67 n81 n83 n87 n91 n115 => sideFive 18 2 16 22 26 50 19 (by decide +kernel) n83 n19 n67 n81 n87 n91 n115
  have ZAk:= fun n19 n67 n81 n83 n84 n91 n115 => sideFive 18 2 16 19 26 50 22 (by decide +kernel) n83 n19 n67 n81 n84 n91 n115
  have ZBk:= fun t82 t83 t84 t92 => upper 84 82 83 92 (by decide) t84 t82 t83 t92
  have ZCk:= fun t82 t83 t84 t116 => upper 84 82 83 116 (by decide) t84 t82 t83 t116
  have ZDk:= fun n20 n68 n82 n84 n88 n92 n116 => sideFive 19 3 17 23 27 51 18 (by decide +kernel) n84 n20 n68 n82 n88 n92 n116
  have ZEk:= fun n20 n68 n83 n84 n88 n92 n116 => sideFive 19 3 18 23 27 51 17 (by decide +kernel) n84 n20 n68 n83 n88 n92 n116
  have ZFk:= fun n20 n68 n82 n83 n84 n92 n116 => sideFive 19 3 17 18 27 51 23 (by decide +kernel) n84 n20 n68 n82 n83 n92 n116
  have ZGk:= fun n20 n68 n82 n83 n84 n88 n92 => sideFive 19 3 17 18 23 27 51 (by decide +kernel) n84 n20 n68 n82 n83 n88 n92
  have ZHk:= fun n68 n82 n83 n84 n88 n92 n116 => sideSix 19 3 17 18 23 27 51 (by decide +kernel) n84 n68 n82 n83 n88 n92 n116
  have ZIk:= fun t85 t86 t87 t93 => upper 85 86 87 93 (by decide) t85 t86 t87 t93
  have ZJk:= fun t21 t85 t86 t87 => upper 85 21 86 87 (by decide) t85 t21 t86 t87
  have ZKk:= fun t21 t85 t86 t93 => upper 85 21 86 93 (by decide) t85 t21 t86 t93
  have ZLk:= fun t21 t85 t87 t93 => upper 85 21 87 93 (by decide) t85 t21 t87 t93
  have ZMk:= fun t82 t85 t86 t94 => upper 86 82 85 94 (by decide) t86 t82 t85 t94
  have ZNk:= fun t82 t85 t86 t118 => upper 86 82 85 118 (by decide) t86 t82 t85 t118
  have ZOk:= fun t70 t85 t86 t94 => upper 86 70 85 94 (by decide) t86 t70 t85 t94
  have ZPk:= fun t85 t86 t94 t118 => upper 86 85 94 118 (by decide) t86 t85 t94 t118
  have ZQk:= fun t82 t86 t94 t118 => upper 86 82 94 118 (by decide) t86 t82 t94 t118
  have ZRk:= fun t70 t82 t86 t118 => upper 86 70 82 118 (by decide) t86 t70 t82 t118
  have ZSk:= fun t70 t86 t94 t118 => upper 86 70 94 118 (by decide) t86 t70 t94 t118
  have ZTk:= fun t22 t70 t86 t118 => upper 86 22 70 118 (by decide) t86 t22 t70 t118
  have ZUk:= fun n22 n70 n82 n86 n88 n94 n118 => sideFive 21 5 17 23 29 53 20 (by decide +kernel) n86 n22 n70 n82 n88 n94 n118
  have ZVk:= fun n22 n70 n85 n86 n88 n94 n118 => sideFive 21 5 20 23 29 53 17 (by decide +kernel) n86 n22 n70 n85 n88 n94 n118
  have ZWk:= fun n22 n70 n82 n85 n86 n88 n118 => sideFive 21 5 17 20 23 53 29 (by decide +kernel) n86 n22 n70 n82 n85 n88 n118
  have ZXk:= fun n22 n70 n82 n85 n86 n88 n94 => sideFive 21 5 17 20 23 29 53 (by decide +kernel) n86 n22 n70 n82 n85 n88 n94
  have ZYk:= fun t83 t85 t87 t95 => upper 87 83 85 95 (by decide) t87 t83 t85 t95
  have ZZk:= fun t85 t87 t95 t119 => upper 87 85 95 119 (by decide) t87 t85 t95 t119
  have Zal:= fun t23 t85 t87 t95 => upper 87 23 85 95 (by decide) t87 t23 t85 t95
  have Zbl:= fun t71 t83 t87 t95 => upper 87 71 83 95 (by decide) t87 t71 t83 t95
  have Zcl:= fun t83 t87 t95 t119 => upper 87 83 95 119 (by decide) t87 t83 t95 t119
  have Zdl:= fun t23 t83 t87 t95 => upper 87 23 83 95 (by decide) t87 t23 t83 t95
  have Zel:= fun t71 t83 t87 t119 => upper 87 71 83 119 (by decide) t87 t71 t83 t119
  have Zfl:= fun t71 t87 t95 t119 => upper 87 71 95 119 (by decide) t87 t71 t95 t119
  have Zgl:= fun t23 t87 t95 t119 => upper 87 23 95 119 (by decide) t87 t23 t95 t119
  have Zhl:= fun n23 n71 n83 n87 n88 n95 n119 => sideFive 22 6 18 23 30 54 20 (by decide +kernel) n87 n23 n71 n83 n88 n95 n119
  have Zil:= fun n23 n71 n85 n87 n88 n95 n119 => sideFive 22 6 20 23 30 54 18 (by decide +kernel) n87 n23 n71 n85 n88 n95 n119
  have Zjl:= fun n23 n71 n83 n85 n87 n88 n119 => sideFive 22 6 18 20 23 54 30 (by decide +kernel) n87 n23 n71 n83 n85 n88 n119
  have Zkl:= fun n23 n83 n85 n87 n88 n95 n119 => sideFive 22 18 20 23 30 54 6 (by decide +kernel) n87 n23 n83 n85 n88 n95 n119
  have Zll:= fun n23 n71 n83 n85 n87 n88 n95 => sideFive 22 6 18 20 23 30 54 (by decide +kernel) n87 n23 n71 n83 n85 n88 n95
  have Zml:= square 87 88 95 96 (by unfold near; decide)
  have Znl:= fun t86 t87 t88 => upper 88 72 86 87 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t87
  have Zol:= fun t84 t87 t88 => upper 88 72 84 87 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t87
  have Zpl:= fun t87 t88 t96 => upper 88 72 87 96 (by decide) t88 (alt 7 (by simp) (by decide)) t87 t96
  have Zql:= fun t87 t88 t120 => upper 88 72 87 120 (by decide) t88 (alt 7 (by simp) (by decide)) t87 t120
  have Zrl:= fun t84 t86 t88 => upper 88 72 84 86 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t86
  have Zsl:= fun t86 t88 t96 => upper 88 72 86 96 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t96
  have Ztl:= fun t86 t88 t120 => upper 88 72 86 120 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t120
  have Zul:= fun t84 t88 t96 => upper 88 72 84 96 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t96
  have Zvl:= fun t84 t88 t120 => upper 88 72 84 120 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t120
  have Zwl:= fun t88 t96 t120 => upper 88 72 96 120 (by decide) t88 (alt 7 (by simp) (by decide)) t96 t120
  have Zxl:= fun n25 n73 n81 n89 n91 n93 n121 => sideFive 24 8 16 26 28 56 25 (by decide +kernel) n89 n25 n73 n81 n91 n93 n121
  have Zyl:= fun n25 n73 n81 n89 n90 n91 n121 => sideFive 24 8 16 25 26 56 28 (by decide +kernel) n89 n25 n73 n81 n90 n91 n121
  have Zzl:= fun n73 n81 n89 n90 n91 n93 n121 => sideSix 24 8 16 25 26 28 56 (by decide +kernel) n89 n73 n81 n90 n91 n93 n121
  have ZAl:= fun t82 t90 t92 t122 => upper 90 82 92 122 (by decide) t90 t82 t92 t122
  have ZBl:= fun t82 t90 t94 t122 => upper 90 82 94 122 (by decide) t90 t82 t94 t122
  have ZCl:= fun n26 n74 n82 n89 n90 n92 n94 => sideFive 25 9 17 24 27 29 57 (by decide +kernel) n90 n26 n74 n82 n89 n92 n94
  have ZDl:= square 90 92 94 96 (by unfold near; decide)
  have ZEl:= fun t27 t91 t92 t123 => upper 91 27 92 123 (by decide) t91 t27 t92 t123
  have ZFl:= fun t27 t75 t89 t91 => upper 91 27 75 89 (by decide) t91 t27 t75 t89
  have ZGl:= fun t27 t75 t91 t95 => upper 91 27 75 95 (by decide) t91 t27 t75 t95
  have ZHl:= fun t27 t91 t95 t123 => upper 91 27 95 123 (by decide) t91 t27 t95 t123
  have ZIl:= fun t27 t75 t83 t91 => upper 91 27 75 83 (by decide) t91 t27 t75 t83
  have ZJl:= fun t27 t83 t91 t123 => upper 91 27 83 123 (by decide) t91 t27 t83 t123
  have ZKl:= fun t27 t75 t91 t123 => upper 91 27 75 123 (by decide) t91 t27 t75 t123
  have ZLl:= fun t76 t90 t91 t92 => upper 92 76 90 91 (by decide) t92 t76 t90 t91
  have ZMl:= fun t76 t91 t92 t96 => upper 92 76 91 96 (by decide) t92 t76 t91 t96
  have ZNl:= fun t76 t84 t91 t92 => upper 92 76 84 91 (by decide) t92 t76 t84 t91
  have ZOl:= fun t76 t91 t92 t124 => upper 92 76 91 124 (by decide) t92 t76 t91 t124
  have ZPl:= fun t76 t90 t92 t96 => upper 92 76 90 96 (by decide) t92 t76 t90 t96
  have ZQl:= fun t76 t84 t90 t92 => upper 92 76 84 90 (by decide) t92 t76 t84 t90
  have ZRl:= fun t76 t84 t92 t96 => upper 92 76 84 96 (by decide) t92 t76 t84 t96
  have ZSl:= fun t84 t92 t96 t124 => upper 92 84 96 124 (by decide) t92 t84 t96 t124
  have ZTl:= fun t76 t92 t96 t124 => upper 92 76 96 124 (by decide) t92 t76 t96 t124
  have ZUl:= fun t28 t76 t92 t96 => upper 92 28 76 96 (by decide) t92 t28 t76 t96
  have ZVl:= fun t76 t84 t92 t124 => upper 92 76 84 124 (by decide) t92 t76 t84 t124
  have ZWl:= fun t28 t76 t92 t124 => upper 92 28 76 124 (by decide) t92 t28 t76 t124
  have ZXl:= fun t93 t94 t95 => upper 93 77 94 95 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t95
  have ZYl:= fun t85 t93 t94 => upper 93 77 85 94 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t94
  have ZZl:= fun t93 t94 t125 => upper 93 77 94 125 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t125
  have Zam:= fun t85 t93 t95 => upper 93 77 85 95 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t95
  have Zbm:= fun t93 t95 t125 => upper 93 77 95 125 (by decide) t93 (alt 12 (by simp) (by decide)) t95 t125
  have Zcm:= fun t85 t93 t125 => upper 93 77 85 125 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t125
  have Zdm:= fun n29 n85 n89 n93 n94 n95 n125 => sideFive 28 20 24 29 30 60 12 (by decide +kernel) n93 n29 n85 n89 n94 n95 n125
  have Zem:= fun t90 t93 t94 t96 => upper 94 90 93 96 (by decide) t94 t90 t93 t96
  have Zfm:= fun t86 t93 t94 t96 => upper 94 86 93 96 (by decide) t94 t86 t93 t96
  have Zgm:= fun t93 t94 t96 t126 => upper 94 93 96 126 (by decide) t94 t93 t96 t126
  have Zhm:= fun t30 t93 t94 t96 => upper 94 30 93 96 (by decide) t94 t30 t93 t96
  have Zim:= fun t86 t93 t94 t126 => upper 94 86 93 126 (by decide) t94 t86 t93 t126
  have Zjm:= fun t86 t90 t94 t96 => upper 94 86 90 96 (by decide) t94 t86 t90 t96
  have Zkm:= fun t78 t90 t94 t96 => upper 94 78 90 96 (by decide) t94 t78 t90 t96
  have Zlm:= fun t90 t94 t96 t126 => upper 94 90 96 126 (by decide) t94 t90 t96 t126
  have Zmm:= fun t30 t90 t94 t96 => upper 94 30 90 96 (by decide) t94 t30 t90 t96
  have Znm:= fun t78 t86 t94 t96 => upper 94 78 86 96 (by decide) t94 t78 t86 t96
  have Zom:= fun t86 t94 t96 t126 => upper 94 86 96 126 (by decide) t94 t86 t96 t126
  have Zpm:= fun t30 t86 t94 t96 => upper 94 30 86 96 (by decide) t94 t30 t86 t96
  have Zqm:= fun t78 t94 t96 t126 => upper 94 78 96 126 (by decide) t94 t78 t96 t126
  have Zrm:= fun t30 t94 t96 t126 => upper 94 30 96 126 (by decide) t94 t30 t96 t126
  have Zsm:= fun n30 n78 n86 n90 n93 n94 n126 => sideFive 29 13 21 25 28 61 31 (by decide +kernel) n94 n30 n78 n86 n90 n93 n126
  have Ztm:= fun n30 n78 n90 n93 n94 n96 n126 => sideFive 29 13 25 28 31 61 21 (by decide +kernel) n94 n30 n78 n90 n93 n96 n126
  have Zum:= fun t87 t93 t95 t96 => upper 95 87 93 96 (by decide) t95 t87 t93 t96
  have Zvm:= fun t93 t95 t96 t127 => upper 95 93 96 127 (by decide) t95 t93 t96 t127
  have Zwm:= fun t87 t91 t95 t96 => upper 95 87 91 96 (by decide) t95 t87 t91 t96
  have Zxm:= fun t79 t91 t95 t96 => upper 95 79 91 96 (by decide) t95 t79 t91 t96
  have Zym:= fun t91 t95 t96 t127 => upper 95 91 96 127 (by decide) t95 t91 t96 t127
  have Zzm:= fun t79 t87 t95 t96 => upper 95 79 87 96 (by decide) t95 t79 t87 t96
  have ZAm:= fun t87 t95 t96 t127 => upper 95 87 96 127 (by decide) t95 t87 t96 t127
  have ZBm:= fun t31 t87 t95 t96 => upper 95 31 87 96 (by decide) t95 t31 t87 t96
  have ZCm:= fun t79 t95 t96 t127 => upper 95 79 96 127 (by decide) t95 t79 t96 t127
  have ZDm:= fun t31 t79 t95 t96 => upper 95 31 79 96 (by decide) t95 t31 t79 t96
  have ZEm:= fun t31 t95 t96 t127 => upper 95 31 96 127 (by decide) t95 t31 t96 t127
  have ZFm:= fun t87 t93 t95 t127 => upper 95 87 93 127 (by decide) t95 t87 t93 t127
  have ZGm:= fun t79 t87 t95 t127 => upper 95 79 87 127 (by decide) t95 t79 t87 t127
  have ZHm:= fun n31 n79 n87 n91 n93 n95 n127 => sideFive 30 14 22 26 28 62 31 (by decide +kernel) n95 n31 n79 n87 n91 n93 n127
  have ZIm:= square 95 96 127 128 (by unfold near; decide)
  have ZJm:= fun t94 t95 t96 t128 => upper 96 94 95 128 (by decide) t96 t94 t95 t128
  have ZKm:= fun t32 t95 t96 t128 => upper 96 32 95 128 (by decide) t96 t32 t95 t128
  have ZLm:= fun n32 n80 n88 n92 n94 n96 n128 => sideFive 31 15 23 27 29 63 30 (by decide +kernel) n96 n32 n80 n88 n92 n94 n128
  have ZMm:= fun n32 n80 n88 n92 n95 n96 n128 => sideFive 31 15 23 27 30 63 29 (by decide +kernel) n96 n32 n80 n88 n92 n95 n128
  have ZNm:= fun n32 n80 n88 n94 n95 n96 n128 => sideFive 31 15 23 29 30 63 27 (by decide +kernel) n96 n32 n80 n88 n94 n95 n128
  have ZOm:= fun n32 n80 n92 n94 n95 n96 n128 => sideFive 31 15 27 29 30 63 23 (by decide +kernel) n96 n32 n80 n92 n94 n95 n128
  have ZPm:= fun n32 n88 n92 n94 n95 n96 n128 => sideFive 31 23 27 29 30 63 15 (by decide +kernel) n96 n32 n88 n92 n94 n95 n128
  have ZQm:= fun n32 n80 n88 n92 n94 n95 n96 => sideFive 31 15 23 27 29 30 63 (by decide +kernel) n96 n32 n80 n88 n92 n94 n95
  have ZRm:= fun n80 n88 n92 n94 n95 n96 n128 => sideSix 31 15 23 27 29 30 63 (by decide +kernel) n96 n80 n88 n92 n94 n95 n128
  have ZSm:= fun t97 t98 => upper 97 65 98 113 (by decide) t97 (alt 0 (by simp) (by decide)) t98 (alt 48 (by simp) (by decide))
  have ZTm:= fun t97 t99 => upper 97 65 99 113 (by decide) t97 (alt 0 (by simp) (by decide)) t99 (alt 48 (by simp) (by decide))
  have ZUm:= fun t97 t101 => upper 97 65 101 113 (by decide) t97 (alt 0 (by simp) (by decide)) t101 (alt 48 (by simp) (by decide))
  have ZVm:= fun t97 t105 => upper 97 65 105 113 (by decide) t97 (alt 0 (by simp) (by decide)) t105 (alt 48 (by simp) (by decide))
  have ZWm:= fun t33 t97 => upper 97 33 65 113 (by decide) t97 t33 (alt 0 (by simp) (by decide)) (alt 48 (by simp) (by decide))
  have ZXm:= fun n36 n68 n98 n99 n100 n108 n116 => sideFive 35 3 33 34 43 51 39 (by decide +kernel) n100 n36 n68 n98 n99 n108 n116
  have ZYm:= fun n36 n68 n98 n99 n100 n104 n116 => sideFive 35 3 33 34 39 51 43 (by decide +kernel) n100 n36 n68 n98 n99 n104 n116
  have ZZm:= fun n36 n68 n98 n99 n100 n104 n108 => sideFive 35 3 33 34 39 43 51 (by decide +kernel) n100 n36 n68 n98 n99 n104 n108
  have Zan:= fun n36 n98 n99 n100 n104 n108 n116 => sideFive 35 33 34 39 43 51 3 (by decide +kernel) n100 n36 n98 n99 n104 n108 n116
  have Zbn:= fun n68 n98 n99 n100 n104 n108 n116 => sideSix 35 3 33 34 39 43 51 (by decide +kernel) n100 n68 n98 n99 n104 n108 n116
  have Zcn:= fun n38 n70 n98 n101 n102 n110 n118 => sideFive 37 5 33 36 45 53 39 (by decide +kernel) n102 n38 n70 n98 n101 n110 n118
  have Zdn:= fun n38 n70 n98 n101 n102 n104 n118 => sideFive 37 5 33 36 39 53 45 (by decide +kernel) n102 n38 n70 n98 n101 n104 n118
  have Zen:= fun n38 n70 n98 n101 n102 n104 n110 => sideFive 37 5 33 36 39 45 53 (by decide +kernel) n102 n38 n70 n98 n101 n104 n110
  have Zfn:= fun n38 n98 n101 n102 n104 n110 n118 => sideFive 37 33 36 39 45 53 5 (by decide +kernel) n102 n38 n98 n101 n104 n110 n118
  have Zgn:= fun n39 n71 n99 n101 n103 n111 n119 => sideFive 38 6 34 36 46 54 39 (by decide +kernel) n103 n39 n71 n99 n101 n111 n119
  have Zhn:= fun n39 n71 n99 n101 n103 n104 n119 => sideFive 38 6 34 36 39 54 46 (by decide +kernel) n103 n39 n71 n99 n101 n104 n119
  have Zin:= fun n39 n71 n99 n101 n103 n104 n111 => sideFive 38 6 34 36 39 46 54 (by decide +kernel) n103 n39 n71 n99 n101 n104 n111
  have Zjn:= fun n39 n99 n101 n103 n104 n111 n119 => sideFive 38 34 36 39 46 54 6 (by decide +kernel) n103 n39 n99 n101 n104 n111 n119
  have Zkn:= fun n71 n99 n101 n103 n104 n111 n119 => sideSix 38 6 34 36 39 46 54 (by decide +kernel) n103 n71 n99 n101 n104 n111 n119
  have Zln:= square 103 104 119 120 (by unfold near; decide)
  have Zmn:= fun t102 t103 t104 => upper 104 72 102 103 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t103
  have Znn:= fun t100 t103 t104 => upper 104 72 100 103 (by decide) t104 (alt 7 (by simp) (by decide)) t100 t103
  have Zon:= fun t103 t104 t112 => upper 104 72 103 112 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t112
  have Zpn:= fun t103 t104 t120 => upper 104 72 103 120 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t120
  have Zqn:= fun t100 t102 t104 => upper 104 72 100 102 (by decide) t104 (alt 7 (by simp) (by decide)) t100 t102
  have Zrn:= fun t102 t104 t112 => upper 104 72 102 112 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t112
  have Zsn:= fun t102 t104 t120 => upper 104 72 102 120 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t120
  have Ztn:= fun t100 t104 t112 => upper 104 72 100 112 (by decide) t104 (alt 7 (by simp) (by decide)) t100 t112
  have Zun:= fun t100 t104 t120 => upper 104 72 100 120 (by decide) t104 (alt 7 (by simp) (by decide)) t100 t120
  have Zvn:= fun t104 t112 t120 => upper 104 72 112 120 (by decide) t104 (alt 7 (by simp) (by decide)) t112 t120
  have Zwn:= fun t106 t108 t110 t122 => upper 106 108 110 122 (by decide) t106 t108 t110 t122
  have Zxn:= fun t74 t106 t108 t122 => upper 106 74 108 122 (by decide) t106 t74 t108 t122
  have Zyn:= fun t74 t106 t110 t122 => upper 106 74 110 122 (by decide) t106 t74 t110 t122
  have Zzn:= fun n42 n74 n98 n105 n106 n110 n122 => sideFive 41 9 33 40 45 57 43 (by decide +kernel) n106 n42 n74 n98 n105 n110 n122
  have ZAn:= fun n42 n74 n98 n105 n106 n108 n122 => sideFive 41 9 33 40 43 57 45 (by decide +kernel) n106 n42 n74 n98 n105 n108 n122
  have ZBn:= fun n42 n74 n98 n105 n106 n108 n110 => sideFive 41 9 33 40 43 45 57 (by decide +kernel) n106 n42 n74 n98 n105 n108 n110
  have ZCn:= fun n42 n98 n105 n106 n108 n110 n122 => sideFive 41 33 40 43 45 57 9 (by decide +kernel) n106 n42 n98 n105 n108 n110 n122
  have ZDn:= square 106 110 122 126 (by unfold near; decide)
  have ZEn:= fun t75 t107 t111 t123 => upper 107 75 111 123 (by decide) t107 t75 t111 t123
  have ZFn:= fun t43 t75 t107 t111 => upper 107 43 75 111 (by decide) t107 t43 t75 t111
  have ZGn:= fun t43 t75 t107 t123 => upper 107 43 75 123 (by decide) t107 t43 t75 t123
  have ZHn:= fun n43 n75 n99 n105 n107 n108 n123 => sideFive 42 10 34 40 43 58 46 (by decide +kernel) n107 n43 n75 n99 n105 n108 n123
  have ZIn:= fun n43 n75 n99 n105 n107 n108 n111 => sideFive 42 10 34 40 43 46 58 (by decide +kernel) n107 n43 n75 n99 n105 n108 n111
  have ZJn:= fun n43 n99 n105 n107 n108 n111 n123 => sideFive 42 34 40 43 46 58 10 (by decide +kernel) n107 n43 n99 n105 n108 n111 n123
  have ZKn:= fun n75 n99 n105 n107 n108 n111 n123 => sideSix 42 10 34 40 43 46 58 (by decide +kernel) n107 n75 n99 n105 n108 n111 n123
  have ZLn:= square 107 111 123 127 (by unfold near; decide)
  have ZMn:= fun t106 t107 t108 t112 => upper 108 106 107 112 (by decide) t108 t106 t107 t112
  have ZNn:= fun t76 t106 t107 t108 => upper 108 76 106 107 (by decide) t108 t76 t106 t107
  have ZOn:= fun t44 t106 t107 t108 => upper 108 44 106 107 (by decide) t108 t44 t106 t107
  have ZPn:= fun t76 t107 t108 t124 => upper 108 76 107 124 (by decide) t108 t76 t107 t124
  have ZQn:= fun t100 t106 t108 t112 => upper 108 100 106 112 (by decide) t108 t100 t106 t112
  have ZRn:= fun t76 t106 t108 t112 => upper 108 76 106 112 (by decide) t108 t76 t106 t112
  have ZSn:= fun t100 t106 t108 t124 => upper 108 100 106 124 (by decide) t108 t100 t106 t124
  have ZTn:= fun t76 t100 t106 t108 => upper 108 76 100 106 (by decide) t108 t76 t100 t106
  have ZUn:= fun t76 t106 t108 t124 => upper 108 76 106 124 (by decide) t108 t76 t106 t124
  have ZVn:= fun t44 t76 t106 t108 => upper 108 44 76 106 (by decide) t108 t44 t76 t106
  have ZWn:= fun t76 t100 t108 t112 => upper 108 76 100 112 (by decide) t108 t76 t100 t112
  have ZXn:= fun t109 t110 t111 => upper 109 77 110 111 (by decide) t109 (alt 12 (by simp) (by decide)) t110 t111
  have ZYn:= fun t109 t110 t125 => upper 109 77 110 125 (by decide) t109 (alt 12 (by simp) (by decide)) t110 t125
  have ZZn:= fun t109 t111 t125 => upper 109 77 111 125 (by decide) t109 (alt 12 (by simp) (by decide)) t111 t125
  have Zao:= fun n45 n101 n105 n109 n110 n111 n125 => sideFive 44 36 40 45 46 60 12 (by decide +kernel) n109 n45 n101 n105 n110 n111 n125
  have Zbo:= fun t106 t109 t110 t112 => upper 110 106 109 112 (by decide) t110 t106 t109 t112
  have Zco:= fun t102 t106 t109 t110 => upper 110 102 106 109 (by decide) t110 t102 t106 t109
  have Zdo:= fun t106 t109 t110 t126 => upper 110 106 109 126 (by decide) t110 t106 t109 t126
  have Zeo:= fun t102 t106 t110 t112 => upper 110 102 106 112 (by decide) t110 t102 t106 t112
  have Zfo:= fun t106 t110 t112 t126 => upper 110 106 112 126 (by decide) t110 t106 t112 t126
  have Zgo:= fun t78 t106 t110 t112 => upper 110 78 106 112 (by decide) t110 t78 t106 t112
  have Zho:= fun t46 t106 t110 t112 => upper 110 46 106 112 (by decide) t110 t46 t106 t112
  have Zio:= fun t102 t106 t110 t126 => upper 110 102 106 126 (by decide) t110 t102 t106 t126
  have Zjo:= fun t78 t102 t106 t110 => upper 110 78 102 106 (by decide) t110 t78 t102 t106
  have Zko:= fun t46 t102 t106 t110 => upper 110 46 102 106 (by decide) t110 t46 t102 t106
  have Zlo:= fun t78 t106 t110 t126 => upper 110 78 106 126 (by decide) t110 t78 t106 t126
  have Zmo:= fun t46 t106 t110 t126 => upper 110 46 106 126 (by decide) t110 t46 t106 t126
  have Zno:= fun n46 n78 n102 n109 n110 n112 n126 => sideFive 45 13 37 44 47 61 41 (by decide +kernel) n110 n46 n78 n102 n109 n112 n126
  have Zoo:= fun t107 t109 t111 t112 => upper 111 107 109 112 (by decide) t111 t107 t109 t112
  have Zpo:= fun t103 t109 t111 t112 => upper 111 103 109 112 (by decide) t111 t103 t109 t112
  have Zqo:= fun t109 t111 t112 t127 => upper 111 109 112 127 (by decide) t111 t109 t112 t127
  have Zro:= fun t103 t107 t111 t112 => upper 111 103 107 112 (by decide) t111 t103 t107 t112
  have Zso:= fun t107 t111 t112 t127 => upper 111 107 112 127 (by decide) t111 t107 t112 t127
  have Zto:= fun t79 t107 t111 t112 => upper 111 79 107 112 (by decide) t111 t79 t107 t112
  have Zuo:= fun t47 t107 t111 t112 => upper 111 47 107 112 (by decide) t111 t47 t107 t112
  have Zvo:= fun t103 t111 t112 t127 => upper 111 103 112 127 (by decide) t111 t103 t112 t127
  have Zwo:= fun t79 t103 t111 t112 => upper 111 79 103 112 (by decide) t111 t79 t103 t112
  have Zxo:= fun t47 t103 t111 t112 => upper 111 47 103 112 (by decide) t111 t47 t103 t112
  have Zyo:= fun t79 t111 t112 t127 => upper 111 79 112 127 (by decide) t111 t79 t112 t127
  have Zzo:= fun t47 t111 t112 t127 => upper 111 47 112 127 (by decide) t111 t47 t112 t127
  have ZAo:= fun t103 t107 t109 t111 => upper 111 103 107 109 (by decide) t111 t103 t107 t109
  have ZBo:= fun t107 t109 t111 t127 => upper 111 107 109 127 (by decide) t111 t107 t109 t127
  have ZCo:= fun t47 t107 t109 t111 => upper 111 47 107 109 (by decide) t111 t47 t107 t109
  have ZDo:= fun t103 t109 t111 t127 => upper 111 103 109 127 (by decide) t111 t103 t109 t127
  have ZEo:= fun t103 t107 t111 t127 => upper 111 103 107 127 (by decide) t111 t103 t107 t127
  have ZFo:= fun t47 t107 t111 t127 => upper 111 47 107 127 (by decide) t111 t47 t107 t127
  have ZGo:= fun t79 t103 t111 t127 => upper 111 79 103 127 (by decide) t111 t79 t103 t127
  have ZHo:= fun t47 t103 t111 t127 => upper 111 47 103 127 (by decide) t111 t47 t103 t127
  have ZIo:= fun n47 n79 n103 n109 n111 n112 n127 => sideFive 46 14 38 44 47 62 42 (by decide +kernel) n111 n47 n79 n103 n109 n112 n127
  have ZJo:= fun n47 n79 n107 n109 n111 n112 n127 => sideFive 46 14 42 44 47 62 38 (by decide +kernel) n111 n47 n79 n107 n109 n112 n127
  have ZKo:= fun t110 t111 t112 t128 => upper 112 110 111 128 (by decide) t112 t110 t111 t128
  have ZLo:= fun t48 t110 t111 t112 => upper 112 48 110 111 (by decide) t112 t48 t110 t111
  have ZMo:= fun t48 t104 t110 t112 => upper 112 48 104 110 (by decide) t112 t48 t104 t110
  have ZNo:= fun t48 t110 t112 t128 => upper 112 48 110 128 (by decide) t112 t48 t110 t128
  have ZOo:= fun n48 n80 n104 n108 n110 n112 n128 => sideFive 47 15 39 43 45 63 46 (by decide +kernel) n112 n48 n80 n104 n108 n110 n128
  have ZPo:= fun n48 n80 n104 n108 n111 n112 n128 => sideFive 47 15 39 43 46 63 45 (by decide +kernel) n112 n48 n80 n104 n108 n111 n128
  have ZQo:= fun n48 n80 n108 n110 n111 n112 n128 => sideFive 47 15 43 45 46 63 39 (by decide +kernel) n112 n48 n80 n108 n110 n111 n128
  have ZRo:= fun n48 n80 n104 n108 n110 n111 n112 => sideFive 47 15 39 43 45 46 63 (by decide +kernel) n112 n48 n80 n104 n108 n110 n111
  have ZSo:= fun n48 n104 n108 n110 n111 n112 n128 => sideFive 47 39 43 45 46 63 15 (by decide +kernel) n112 n48 n104 n108 n110 n111 n128
  have ZTo:= fun n80 n104 n108 n110 n111 n112 n128 => sideSix 47 15 39 43 45 46 63 (by decide +kernel) n112 n80 n104 n108 n110 n111 n128
  have ZUo:= fun t97 t114 => upper 113 49 97 114 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t114
  have ZVo:= fun t97 t115 => upper 113 49 97 115 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t115
  have ZWo:= fun t97 t117 => upper 113 49 97 117 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t117
  have ZXo:= fun t97 t121 => upper 113 49 97 121 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t121
  have ZYo:= fun t100 t116 t120 t124 => upper 116 100 120 124 (by decide) t116 t100 t120 t124
  have ZZo:= fun t84 t116 t120 t124 => upper 116 84 120 124 (by decide) t116 t84 t120 t124
  have Zap:= fun t52 t116 t120 t124 => upper 116 52 120 124 (by decide) t116 t52 t120 t124
  have Zbp:= fun t52 t100 t116 t120 => upper 116 52 100 120 (by decide) t116 t52 t100 t120
  have Zcp:= fun t52 t84 t116 t120 => upper 116 52 84 120 (by decide) t116 t52 t84 t120
  have Zdp:= fun t84 t100 t116 t124 => upper 116 84 100 124 (by decide) t116 t84 t100 t124
  have Zep:= fun t52 t100 t116 t124 => upper 116 52 100 124 (by decide) t116 t52 t100 t124
  have Zfp:= fun t52 t84 t116 t124 => upper 116 52 84 124 (by decide) t116 t52 t84 t124
  have Zgp:= fun n52 n84 n100 n114 n115 n116 n124 => sideFive 51 19 35 49 50 59 55 (by decide +kernel) n116 n52 n84 n100 n114 n115 n124
  have Zhp:= fun n52 n84 n114 n115 n116 n120 n124 => sideFive 51 19 49 50 55 59 35 (by decide +kernel) n116 n52 n84 n114 n115 n120 n124
  have Zip:= fun n52 n100 n114 n115 n116 n120 n124 => sideFive 51 35 49 50 55 59 19 (by decide +kernel) n116 n52 n100 n114 n115 n120 n124
  have Zjp:= fun t102 t118 t120 t126 => upper 118 102 120 126 (by decide) t118 t102 t120 t126
  have Zkp:= fun t86 t118 t120 t126 => upper 118 86 120 126 (by decide) t118 t86 t120 t126
  have Zlp:= fun t86 t102 t118 t120 => upper 118 86 102 120 (by decide) t118 t86 t102 t120
  have Zmp:= fun t54 t102 t118 t120 => upper 118 54 102 120 (by decide) t118 t54 t102 t120
  have Znp:= fun t54 t102 t118 t126 => upper 118 54 102 126 (by decide) t118 t54 t102 t126
  have Zop:= fun t54 t86 t118 t126 => upper 118 54 86 126 (by decide) t118 t54 t86 t126
  have Zpp:= fun n54 n86 n102 n114 n117 n118 n126 => sideFive 53 21 37 49 52 61 55 (by decide +kernel) n118 n54 n86 n102 n114 n117 n126
  have Zqp:= fun n54 n86 n114 n117 n118 n120 n126 => sideFive 53 21 49 52 55 61 37 (by decide +kernel) n118 n54 n86 n114 n117 n120 n126
  have Zrp:= fun n54 n102 n114 n117 n118 n120 n126 => sideFive 53 37 49 52 55 61 21 (by decide +kernel) n118 n54 n102 n114 n117 n120 n126
  have Zsp:= square 118 120 126 128 (by unfold near; decide)
  have Ztp:= fun t103 t119 t120 t127 => upper 119 103 120 127 (by decide) t119 t103 t120 t127
  have Zup:= fun t87 t119 t120 t127 => upper 119 87 120 127 (by decide) t119 t87 t120 t127
  have Zvp:= fun t55 t119 t120 t127 => upper 119 55 120 127 (by decide) t119 t55 t120 t127
  have Zwp:= fun t87 t103 t119 t120 => upper 119 87 103 120 (by decide) t119 t87 t103 t120
  have Zxp:= fun t55 t103 t119 t120 => upper 119 55 103 120 (by decide) t119 t55 t103 t120
  have Zyp:= fun t55 t87 t119 t120 => upper 119 55 87 120 (by decide) t119 t55 t87 t120
  have Zzp:= fun t87 t103 t119 t127 => upper 119 87 103 127 (by decide) t119 t87 t103 t127
  have ZAp:= fun t55 t103 t119 t127 => upper 119 55 103 127 (by decide) t119 t55 t103 t127
  have ZBp:= fun t55 t87 t119 t127 => upper 119 55 87 127 (by decide) t119 t55 t87 t127
  have ZCp:= fun t55 t87 t103 t119 => upper 119 55 87 103 (by decide) t119 t55 t87 t103
  have ZDp:= fun n55 n87 n103 n115 n117 n119 n127 => sideFive 54 22 38 50 52 62 55 (by decide +kernel) n119 n55 n87 n103 n115 n117 n127
  have ZEp:= fun n55 n87 n115 n117 n119 n120 n127 => sideFive 54 22 50 52 55 62 38 (by decide +kernel) n119 n55 n87 n115 n117 n120 n127
  have ZFp:= square 119 120 127 128 (by unfold near; decide)
  have ZGp:= fun t104 t116 t119 t120 => upper 120 104 116 119 (by decide) t120 t104 t116 t119
  have ZHp:= fun t56 t116 t119 t120 => upper 120 56 116 119 (by decide) t120 t56 t116 t119
  have ZIp:= fun t56 t116 t118 t120 => upper 120 56 116 118 (by decide) t120 t56 t116 t118
  have ZJp:= fun n56 n88 n104 n116 n118 n120 n128 => sideFive 55 23 39 51 53 63 54 (by decide +kernel) n120 n56 n88 n104 n116 n118 n128
  have ZKp:= fun n56 n88 n104 n116 n119 n120 n128 => sideFive 55 23 39 51 54 63 53 (by decide +kernel) n120 n56 n88 n104 n116 n119 n128
  have ZLp:= fun n56 n88 n104 n118 n119 n120 n128 => sideFive 55 23 39 53 54 63 51 (by decide +kernel) n120 n56 n88 n104 n118 n119 n128
  have ZMp:= fun n56 n88 n104 n116 n118 n119 n120 => sideFive 55 23 39 51 53 54 63 (by decide +kernel) n120 n56 n88 n104 n116 n118 n119
  have ZNp:= fun n56 n88 n116 n118 n119 n120 n128 => sideFive 55 23 51 53 54 63 39 (by decide +kernel) n120 n56 n88 n116 n118 n119 n128
  have ZOp:= fun n56 n104 n116 n118 n119 n120 n128 => sideFive 55 39 51 53 54 63 23 (by decide +kernel) n120 n56 n104 n116 n118 n119 n128
  have ZPp:= fun n88 n104 n116 n118 n119 n120 n128 => sideSix 55 23 39 51 53 54 63 (by decide +kernel) n120 n88 n104 n116 n118 n119 n128
  have ZQp:= fun t106 t122 t124 t126 => upper 122 106 124 126 (by decide) t122 t106 t124 t126
  have ZRp:= fun t90 t106 t122 t124 => upper 122 90 106 124 (by decide) t122 t90 t106 t124
  have ZSp:= fun t58 t106 t122 t124 => upper 122 58 106 124 (by decide) t122 t58 t106 t124
  have ZTp:= fun t90 t106 t122 t126 => upper 122 90 106 126 (by decide) t122 t90 t106 t126
  have ZUp:= fun t58 t106 t122 t126 => upper 122 58 106 126 (by decide) t122 t58 t106 t126
  have ZVp:= fun t58 t90 t106 t122 => upper 122 58 90 106 (by decide) t122 t58 t90 t106
  have ZWp:= fun n58 n90 n114 n121 n122 n124 n126 => sideFive 57 25 49 56 59 61 41 (by decide +kernel) n122 n58 n90 n114 n121 n124 n126
  have ZXp:= fun t107 t123 t124 t127 => upper 123 107 124 127 (by decide) t123 t107 t124 t127
  have ZYp:= fun t91 t123 t124 t127 => upper 123 91 124 127 (by decide) t123 t91 t124 t127
  have ZZp:= fun t59 t123 t124 t127 => upper 123 59 124 127 (by decide) t123 t59 t124 t127
  have Zaq:= fun t91 t107 t123 t124 => upper 123 91 107 124 (by decide) t123 t91 t107 t124
  have Zbq:= fun t59 t107 t123 t124 => upper 123 59 107 124 (by decide) t123 t59 t107 t124
  have Zcq:= fun t91 t107 t123 t127 => upper 123 91 107 127 (by decide) t123 t91 t107 t127
  have Zdq:= fun t59 t107 t123 t127 => upper 123 59 107 127 (by decide) t123 t59 t107 t127
  have Zeq:= fun n59 n91 n107 n115 n121 n123 n127 => sideFive 58 26 42 50 56 62 59 (by decide +kernel) n123 n59 n91 n107 n115 n121 n127
  have Zfq:= fun n59 n91 n107 n115 n121 n123 n124 => sideFive 58 26 42 50 56 59 62 (by decide +kernel) n123 n59 n91 n107 n115 n121 n124
  have Zgq:= fun n59 n91 n115 n121 n123 n124 n127 => sideFive 58 26 50 56 59 62 42 (by decide +kernel) n123 n59 n91 n115 n121 n124 n127
  have Zhq:= fun t122 t123 t124 t128 => upper 124 122 123 128 (by decide) t124 t122 t123 t128
  have Ziq:= fun t116 t122 t123 t124 => upper 124 116 122 123 (by decide) t124 t116 t122 t123
  have Zjq:= fun t116 t123 t124 t128 => upper 124 116 123 128 (by decide) t124 t116 t123 t128
  have Zkq:= fun t60 t116 t123 t124 => upper 124 60 116 123 (by decide) t124 t60 t116 t123
  have Zlq:= fun t116 t122 t124 t128 => upper 124 116 122 128 (by decide) t124 t116 t122 t128
  have Zmq:= fun t60 t122 t124 t128 => upper 124 60 122 128 (by decide) t124 t60 t122 t128
  have Znq:= fun t92 t116 t122 t124 => upper 124 92 116 122 (by decide) t124 t92 t116 t122
  have Zoq:= fun t60 t116 t122 t124 => upper 124 60 116 122 (by decide) t124 t60 t116 t122
  have Zpq:= fun n60 n92 n108 n116 n122 n124 n128 => sideFive 59 27 43 51 57 63 58 (by decide +kernel) n124 n60 n92 n108 n116 n122 n128
  have Zqq:= fun n60 n92 n108 n116 n123 n124 n128 => sideFive 59 27 43 51 58 63 57 (by decide +kernel) n124 n60 n92 n108 n116 n123 n128
  have Zrq:= fun n60 n92 n108 n116 n122 n123 n124 => sideFive 59 27 43 51 57 58 63 (by decide +kernel) n124 n60 n92 n108 n116 n122 n123
  have Zsq:= fun n60 n92 n108 n122 n123 n124 n128 => sideFive 59 27 43 57 58 63 51 (by decide +kernel) n124 n60 n92 n108 n122 n123 n128
  have Ztq:= fun n60 n92 n116 n122 n123 n124 n128 => sideFive 59 27 51 57 58 63 43 (by decide +kernel) n124 n60 n92 n116 n122 n123 n128
  have Zuq:= fun n60 n108 n116 n122 n123 n124 n128 => sideFive 59 43 51 57 58 63 27 (by decide +kernel) n124 n60 n108 n116 n122 n123 n128
  have Zvq:= fun n92 n108 n116 n122 n123 n124 n128 => sideSix 59 27 43 51 57 58 63 (by decide +kernel) n124 n92 n108 n116 n122 n123 n128
  have Zwq:= fun t109 t125 t126 t127 => upper 125 109 126 127 (by decide) t125 t109 t126 t127
  have Zxq:= fun t93 t125 t126 t127 => upper 125 93 126 127 (by decide) t125 t93 t126 t127
  have Zyq:= fun t61 t109 t125 t126 => upper 125 61 109 126 (by decide) t125 t61 t109 t126
  have Zzq:= fun t61 t109 t125 t127 => upper 125 61 109 127 (by decide) t125 t61 t109 t127
  have ZAq:= fun t61 t93 t125 t127 => upper 125 61 93 127 (by decide) t125 t61 t93 t127
  have ZBq:= fun n61 n93 n117 n121 n125 n126 n127 => sideFive 60 28 52 56 61 62 44 (by decide +kernel) n125 n61 n93 n117 n121 n126 n127
  have ZCq:= fun t122 t125 t126 t128 => upper 126 122 125 128 (by decide) t126 t122 t125 t128
  have ZDq:= fun t110 t125 t126 t128 => upper 126 110 125 128 (by decide) t126 t110 t125 t128
  have ZEq:= fun t94 t122 t125 t126 => upper 126 94 122 125 (by decide) t126 t94 t122 t125
  have ZFq:= fun t94 t110 t125 t126 => upper 126 94 110 125 (by decide) t126 t94 t110 t125
  have ZGq:= fun t110 t118 t126 t128 => upper 126 110 118 128 (by decide) t126 t110 t118 t128
  have ZHq:= fun t62 t110 t126 t128 => upper 126 62 110 128 (by decide) t126 t62 t110 t128
  have ZIq:= fun t94 t118 t122 t126 => upper 126 94 118 122 (by decide) t126 t94 t118 t122
  have ZJq:= fun t62 t110 t122 t126 => upper 126 62 110 122 (by decide) t126 t62 t110 t122
  have ZKq:= fun t62 t94 t122 t126 => upper 126 62 94 122 (by decide) t126 t62 t94 t122
  have ZLq:= fun t94 t110 t118 t126 => upper 126 94 110 118 (by decide) t126 t94 t110 t118
  have ZMq:= fun n62 n94 n110 n118 n125 n126 n128 => sideFive 61 29 45 53 60 63 57 (by decide +kernel) n126 n62 n94 n110 n118 n125 n128
  have ZNq:= fun n62 n94 n118 n122 n125 n126 n128 => sideFive 61 29 53 57 60 63 45 (by decide +kernel) n126 n62 n94 n118 n122 n125 n128
  have ZOq:= fun t111 t123 t125 t127 => upper 127 111 123 125 (by decide) t127 t111 t123 t125
  have ZPq:= fun t95 t123 t125 t127 => upper 127 95 123 125 (by decide) t127 t95 t123 t125
  have ZQq:= fun t63 t123 t125 t127 => upper 127 63 123 125 (by decide) t127 t63 t123 t125
  have ZRq:= fun t111 t119 t123 t127 => upper 127 111 119 123 (by decide) t127 t111 t119 t123
  have ZSq:= fun t95 t119 t123 t127 => upper 127 95 119 123 (by decide) t127 t95 t119 t123
  have ZTq:= fun t95 t111 t123 t127 => upper 127 95 111 123 (by decide) t127 t95 t111 t123
  have ZUq:= fun t63 t111 t123 t127 => upper 127 63 111 123 (by decide) t127 t63 t111 t123
  have ZVq:= fun t95 t111 t119 t127 => upper 127 95 111 119 (by decide) t127 t95 t111 t119
  have ZWq:= fun t63 t111 t119 t127 => upper 127 63 111 119 (by decide) t127 t63 t111 t119
  have ZXq:= fun n63 n95 n111 n119 n123 n127 n128 => sideFive 62 30 46 54 58 63 60 (by decide +kernel) n127 n63 n95 n111 n119 n123 n128
  have ZYq:= fun n63 n95 n111 n119 n125 n127 n128 => sideFive 62 30 46 54 60 63 58 (by decide +kernel) n127 n63 n95 n111 n119 n125 n128
  have ZZq:= fun n63 n95 n111 n123 n125 n127 n128 => sideFive 62 30 46 58 60 63 54 (by decide +kernel) n127 n63 n95 n111 n123 n125 n128
  have Zar:= fun n63 n95 n119 n123 n125 n127 n128 => sideFive 62 30 54 58 60 63 46 (by decide +kernel) n127 n63 n95 n119 n123 n125 n128
  have Zbr:= fun t124 t126 t127 t128 => upper 128 124 126 127 (by decide) t128 t124 t126 t127
  have Zcr:= fun t120 t126 t127 t128 => upper 128 120 126 127 (by decide) t128 t120 t126 t127
  have Zdr:= fun t112 t126 t127 t128 => upper 128 112 126 127 (by decide) t128 t112 t126 t127
  have Zer:= fun t96 t126 t127 t128 => upper 128 96 126 127 (by decide) t128 t96 t126 t127
  have Zfr:= fun t120 t124 t127 t128 => upper 128 120 124 127 (by decide) t128 t120 t124 t127
  have Zgr:= fun t112 t124 t127 t128 => upper 128 112 124 127 (by decide) t128 t112 t124 t127
  have Zhr:= fun t96 t124 t127 t128 => upper 128 96 124 127 (by decide) t128 t96 t124 t127
  have Zir:= fun t112 t120 t127 t128 => upper 128 112 120 127 (by decide) t128 t112 t120 t127
  have Zjr:= fun t96 t120 t127 t128 => upper 128 96 120 127 (by decide) t128 t96 t120 t127
  have Zkr:= fun t96 t112 t127 t128 => upper 128 96 112 127 (by decide) t128 t96 t112 t127
  have Zlr:= fun t120 t124 t126 t128 => upper 128 120 124 126 (by decide) t128 t120 t124 t126
  have Zmr:= fun t96 t124 t126 t128 => upper 128 96 124 126 (by decide) t128 t96 t124 t126
  have Znr:= fun t112 t120 t126 t128 => upper 128 112 120 126 (by decide) t128 t112 t120 t126
  have Zor:= fun t96 t120 t126 t128 => upper 128 96 120 126 (by decide) t128 t96 t120 t126
  have Zpr:= fun t64 t120 t126 t128 => upper 128 64 120 126 (by decide) t128 t64 t120 t126
  have Zqr:= fun t96 t112 t126 t128 => upper 128 96 112 126 (by decide) t128 t96 t112 t126
  have Zrr:= fun t112 t120 t124 t128 => upper 128 112 120 124 (by decide) t128 t112 t120 t124
  have Zsr:= fun t96 t120 t124 t128 => upper 128 96 120 124 (by decide) t128 t96 t120 t124
  have Ztr:= fun t64 t120 t124 t128 => upper 128 64 120 124 (by decide) t128 t64 t120 t124
  have Zur:= fun t96 t112 t124 t128 => upper 128 96 112 124 (by decide) t128 t96 t112 t124
  have Zvr:= fun t64 t112 t124 t128 => upper 128 64 112 124 (by decide) t128 t64 t112 t124
  have Zwr:= fun t96 t112 t120 t128 => upper 128 96 112 120 (by decide) t128 t96 t112 t120
  have Zxr:= fun t64 t96 t120 t128 => upper 128 64 96 120 (by decide) t128 t64 t96 t120
  have Zyr:= fun n64 n112 n120 n124 n126 n127 n128 => sideFive 63 47 55 59 61 62 31 (by decide +kernel) n128 n64 n112 n120 n124 n126 n127
  have Zzr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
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
  have ZAr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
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
  have ZBr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
    intro n9 n10 n11 n17 n18 n20 n21 n22 n24 n25 n26 n27 n29 n30 n31 n33 n34 n35 n36 n37 n38 n40 n41 n42 n43 n45 n46 n47 n51 n53 n54 n55 n57 n58 n59 n60 n61 n62 n63
    apply extras 19 (by decide)
    intro x hx ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact n9
    · exact n10
    · exact n11
    · exact n17
    · exact n18
    · exact (ne rfl).elim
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
  have ZCr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
    intro n9 n10 n11 n17 n18 n19 n20 n22 n24 n25 n26 n27 n29 n30 n31 n33 n34 n35 n36 n37 n38 n40 n41 n42 n43 n45 n46 n47 n51 n53 n54 n55 n57 n58 n59 n60 n61 n62 n63
    apply extras 21 (by decide)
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
    · exact (ne rfl).elim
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
  have ZDr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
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
  have ZEr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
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
  have ZFr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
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
  have ZGr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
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
  have ZHr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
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
  have ZIr : (¬f 10 → f 202 → False):= by
    intro n q
    exact n (cross0 9 (by decide) q)
  have ZJr : (¬f 74 → f 202 → False):= by
    intro n q
    exact n (cross1 9 (by decide) q)
  have ZKr : (¬f 11 → f 203 → False):= by
    intro n q
    exact n (cross0 10 (by decide) q)
  have ZLr : (¬f 75 → f 203 → False):= by
    intro n q
    exact n (cross1 10 (by decide) q)
  have ZMr : (¬f 12 → f 204 → False):= by
    intro n q
    exact n (cross0 11 (by decide) q)
  have ZNr : (¬f 18 → f 210 → False):= by
    intro n q
    exact n (cross0 17 (by decide) q)
  have ZOr : (¬f 82 → f 210 → False):= by
    intro n q
    exact n (cross1 17 (by decide) q)
  have ZPr : (¬f 19 → f 211 → False):= by
    intro n q
    exact n (cross0 18 (by decide) q)
  have ZQr : (¬f 83 → f 211 → False):= by
    intro n q
    exact n (cross1 18 (by decide) q)
  have ZRr : (¬f 20 → f 212 → False):= by
    intro n q
    exact n (cross0 19 (by decide) q)
  have ZSr : (¬f 84 → f 212 → False):= by
    intro n q
    exact n (cross1 19 (by decide) q)
  have ZTr : (¬f 21 → f 213 → False):= by
    intro n q
    exact n (cross0 20 (by decide) q)
  have ZUr : (¬f 85 → f 213 → False):= by
    intro n q
    exact n (cross1 20 (by decide) q)
  have ZVr : (¬f 22 → f 214 → False):= by
    intro n q
    exact n (cross0 21 (by decide) q)
  have ZWr : (¬f 23 → f 215 → False):= by
    intro n q
    exact n (cross0 22 (by decide) q)
  have ZXr : (¬f 25 → f 217 → False):= by
    intro n q
    exact n (cross0 24 (by decide) q)
  have ZYr : (¬f 89 → f 217 → False):= by
    intro n q
    exact n (cross1 24 (by decide) q)
  have ZZr : (¬f 90 → f 218 → False):= by
    intro n q
    exact n (cross1 25 (by decide) q)
  have Zas : (¬f 91 → f 219 → False):= by
    intro n q
    exact n (cross1 26 (by decide) q)
  have Zbs : (¬f 28 → f 220 → False):= by
    intro n q
    exact n (cross0 27 (by decide) q)
  have Zcs : (¬f 92 → f 220 → False):= by
    intro n q
    exact n (cross1 27 (by decide) q)
  have Zds : (¬f 30 → f 222 → False):= by
    intro n q
    exact n (cross0 29 (by decide) q)
  have Zes : (¬f 94 → f 222 → False):= by
    intro n q
    exact n (cross1 29 (by decide) q)
  have Zfs : (¬f 31 → f 223 → False):= by
    intro n q
    exact n (cross0 30 (by decide) q)
  have Zgs : (¬f 95 → f 223 → False):= by
    intro n q
    exact n (cross1 30 (by decide) q)
  have Zhs : (¬f 32 → f 224 → False):= by
    intro n q
    exact n (cross0 31 (by decide) q)
  have Zis : (¬f 96 → f 224 → False):= by
    intro n q
    exact n (cross1 31 (by decide) q)
  have Zjs : (¬f 98 → f 226 → False):= by
    intro n q
    exact n (cross1 33 (by decide) q)
  have Zks : (¬f 99 → f 227 → False):= by
    intro n q
    exact n (cross1 34 (by decide) q)
  have Zls : (¬f 100 → f 228 → False):= by
    intro n q
    exact n (cross1 35 (by decide) q)
  have Zms : (¬f 101 → f 229 → False):= by
    intro n q
    exact n (cross1 36 (by decide) q)
  have Zns : (¬f 38 → f 230 → False):= by
    intro n q
    exact n (cross0 37 (by decide) q)
  have Zos : (¬f 102 → f 230 → False):= by
    intro n q
    exact n (cross1 37 (by decide) q)
  have Zps : (¬f 39 → f 231 → False):= by
    intro n q
    exact n (cross0 38 (by decide) q)
  have Zqs : (¬f 103 → f 231 → False):= by
    intro n q
    exact n (cross1 38 (by decide) q)
  have Zrs : (¬f 105 → f 233 → False):= by
    intro n q
    exact n (cross1 40 (by decide) q)
  have Zss : (¬f 42 → f 234 → False):= by
    intro n q
    exact n (cross0 41 (by decide) q)
  have Zts : (¬f 43 → f 235 → False):= by
    intro n q
    exact n (cross0 42 (by decide) q)
  have Zus : (¬f 107 → f 235 → False):= by
    intro n q
    exact n (cross1 42 (by decide) q)
  have Zvs : (¬f 44 → f 236 → False):= by
    intro n q
    exact n (cross0 43 (by decide) q)
  have Zws : (¬f 108 → f 236 → False):= by
    intro n q
    exact n (cross1 43 (by decide) q)
  have Zxs : (¬f 46 → f 238 → False):= by
    intro n q
    exact n (cross0 45 (by decide) q)
  have Zys : (¬f 110 → f 238 → False):= by
    intro n q
    exact n (cross1 45 (by decide) q)
  have Zzs : (¬f 47 → f 239 → False):= by
    intro n q
    exact n (cross0 46 (by decide) q)
  have ZAs : (¬f 111 → f 239 → False):= by
    intro n q
    exact n (cross1 46 (by decide) q)
  have ZBs : (¬f 112 → f 240 → False):= by
    intro n q
    exact n (cross1 47 (by decide) q)
  have ZCs : (¬f 52 → f 244 → False):= by
    intro n q
    exact n (cross0 51 (by decide) q)
  have ZDs : (¬f 116 → f 244 → False):= by
    intro n q
    exact n (cross1 51 (by decide) q)
  have ZEs : (¬f 54 → f 246 → False):= by
    intro n q
    exact n (cross0 53 (by decide) q)
  have ZFs : (¬f 118 → f 246 → False):= by
    intro n q
    exact n (cross1 53 (by decide) q)
  have ZGs : (¬f 55 → f 247 → False):= by
    intro n q
    exact n (cross0 54 (by decide) q)
  have ZHs : (¬f 119 → f 247 → False):= by
    intro n q
    exact n (cross1 54 (by decide) q)
  have ZIs : (¬f 56 → f 248 → False):= by
    intro n q
    exact n (cross0 55 (by decide) q)
  have ZJs : (¬f 120 → f 248 → False):= by
    intro n q
    exact n (cross1 55 (by decide) q)
  have ZKs : (¬f 58 → f 250 → False):= by
    intro n q
    exact n (cross0 57 (by decide) q)
  have ZLs : (¬f 122 → f 250 → False):= by
    intro n q
    exact n (cross1 57 (by decide) q)
  have ZMs : (¬f 59 → f 251 → False):= by
    intro n q
    exact n (cross0 58 (by decide) q)
  have ZNs : (¬f 123 → f 251 → False):= by
    intro n q
    exact n (cross1 58 (by decide) q)
  have ZOs : (¬f 60 → f 252 → False):= by
    intro n q
    exact n (cross0 59 (by decide) q)
  have ZPs : (¬f 124 → f 252 → False):= by
    intro n q
    exact n (cross1 59 (by decide) q)
  have ZQs : (¬f 61 → f 253 → False):= by
    intro n q
    exact n (cross0 60 (by decide) q)
  have ZRs : (¬f 125 → f 253 → False):= by
    intro n q
    exact n (cross1 60 (by decide) q)
  have ZSs : (¬f 62 → f 254 → False):= by
    intro n q
    exact n (cross0 61 (by decide) q)
  have ZTs : (¬f 126 → f 254 → False):= by
    intro n q
    exact n (cross1 61 (by decide) q)
  have ZUs : (¬f 127 → f 255 → False):= by
    intro n q
    exact n (cross1 62 (by decide) q)
  have ZVs : (¬f 64 → f 256 → False):= by
    intro n q
    exact n (cross0 63 (by decide) q)
  have ZWs:= triple 17 31 47 (by decide +kernel)
  have ZXs:= triple 17 47 55 (by decide +kernel)
  have ZYs:= triple 18 31 55 (by decide +kernel)
  have ZZs:= triple 19 31 47 (by decide +kernel)
  have Zat:= triple 22 31 47 (by decide +kernel)
  have Zbt:= triple 26 31 47 (by decide +kernel)
  have Zct:= triple 26 31 55 (by decide +kernel)
  have Zdt:= triple 26 31 59 (by decide +kernel)
  have Zet:= triple 30 47 55 (by decide +kernel)
  have Zft:= triple 31 35 47 (by decide +kernel)
  have Zgt:= triple 31 37 47 (by decide +kernel)
  have Zht:= triple 31 42 47 (by decide +kernel)
  have Zit:= triple 31 47 54 (by decide +kernel)
  have Zjt:= triple 31 47 55 (by decide +kernel)
  have Zkt:= triple 31 47 58 (by decide +kernel)
  have Zlt:= triple 31 47 59 (by decide +kernel)
  have Zmt:= triple 31 47 60 (by decide +kernel)
  have Znt:= triple 31 47 62 (by decide +kernel)
  have Zot:= triple 31 54 55 (by decide +kernel)
  have Zpt:= triple 31 55 59 (by decide +kernel)
  have Zqt:= triple 31 58 59 (by decide +kernel)
  have Zrt:= triple 35 37 47 (by decide +kernel)
  have Zst:= triple 35 47 61 (by decide +kernel)
  have Ztt:= triple 35 47 62 (by decide +kernel)
  have Zut:= triple 37 47 55 (by decide +kernel)
  have Zvt:= triple 38 47 59 (by decide +kernel)
  have Zwt:= triple 47 55 58 (by decide +kernel)
  have Zxt:= triple 47 55 59 (by decide +kernel)
  have Zyt : (f 5 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 4 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have Zzt : (f 69 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 4 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have ZAt : (f 9 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 8 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have ZBt : (f 73 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 8 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have ZCt : (¬f 12 → ¬f 76 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 11 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 11 (by decide) lo hi)
  have ZDt : (f 17 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 16 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have ZEt : (f 81 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 16 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have ZFt : (¬f 20 → ¬f 84 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 19 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 19 (by decide) lo hi)
  have ZGt:= pair 19 35 (by decide +kernel)
  have ZHt:= pair 19 59 (by decide +kernel)
  have ZIt : (¬f 22 → ¬f 86 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 21 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 21 (by decide) lo hi)
  have ZJt:= pair 21 37 (by decide +kernel)
  have ZKt:= pair 21 55 (by decide +kernel)
  have ZLt : (¬f 23 → ¬f 87 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 22 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 22 (by decide) lo hi)
  have ZMt : (¬f 26 → ¬f 90 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have ZNt : (¬f 32 → ¬f 96 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 31 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 31 (by decide) lo hi)
  have ZOt : (¬f 36 → f 97 → ¬f 100 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 35 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 35 (by decide) lo hi)
  have ZPt : (¬f 38 → f 97 → ¬f 102 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 37 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 37 (by decide) lo hi)
  have ZQt : (¬f 39 → f 97 → ¬f 103 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 38 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 38 (by decide) lo hi)
  have ZRt : (¬f 43 → f 97 → ¬f 107 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 42 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 42 (by decide) lo hi)
  have ZSt : (¬f 48 → f 97 → ¬f 112 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 47 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 47 (by decide) lo hi)
  have ZTt : (¬f 56 → f 97 → ¬f 120 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 55 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 55 (by decide) lo hi)
  have ZUt : (¬f 60 → f 97 → ¬f 124 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 59 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 59 (by decide) lo hi)
  have ZVt : (¬f 62 → f 97 → ¬f 126 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 61 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 61 (by decide) lo hi)
  have ZWt : (¬f 63 → f 97 → ¬f 127 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 62 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 62 (by decide) lo hi)
  have ZXt:= pair 35 59 (by decide +kernel)
  have ZYt:= pair 37 55 (by decide +kernel)
  have ZZt:= pair 37 61 (by decide +kernel)
  have Zau:= pair 38 62 (by decide +kernel)
  have Zbu : (¬f 2 → ¬f 66 → ¬(1 ∉ w) → False):= fun a b n => n (absent 1 (by decide) a b)
  have Zcu : (1 ∉ w) → ¬c 1 1 → False:= fun u h => h (advance 0 0 (by decide) u (Nat.zero_le _))
  have Zdu : (¬f 3 → ¬f 67 → ¬(2 ∉ w) → False):= fun a b n => n (absent 2 (by decide) a b)
  have Zeu : (c 1 1 → ¬c 2 1 → False):= fun u h => h (stay 1 1 (by decide) u)
  have Zfu : (2 ∉ w) → ¬c 2 1 → False:= fun u h => h (advance 1 0 (by decide) u (Nat.zero_le _))
  have Zgu : (¬f 5 → ¬f 69 → ¬(4 ∉ w) → False):= fun a b n => n (absent 4 (by decide) a b)
  have Zhu : ((4 ∉ w) → c 2 1 → ¬c 3 2 → False):= fun m u h => h (advance 2 1 (by decide) m u)
  have Ziu : (c 3 2 → ¬c 4 2 → False):= fun u h => h (stay 3 2 (by decide) u)
  have Zju : (¬f 9 → ¬f 73 → ¬(8 ∉ w) → False):= fun a b n => n (absent 8 (by decide) a b)
  have Zku : ((8 ∉ w) → c 4 2 → ¬c 5 3 → False):= fun m u h => h (advance 4 2 (by decide) m u)
  have Zlu : (c 5 3 → ¬c 6 3 → False):= fun u h => h (stay 5 3 (by decide) u)
  have Zmu : (¬f 14 → ¬f 78 → ¬(13 ∉ w) → False):= fun a b n => n (absent 13 (by decide) a b)
  have Znu : (c 6 3 → ¬c 7 3 → False):= fun u h => h (stay 6 3 (by decide) u)
  have Zou : ((13 ∉ w) → c 6 3 → ¬c 7 4 → False):= fun m u h => h (advance 6 3 (by decide) m u)
  have Zpu : (¬f 15 → ¬f 79 → ¬(14 ∉ w) → False):= fun a b n => n (absent 14 (by decide) a b)
  have Zqu : (c 7 3 → ¬c 8 3 → False):= fun u h => h (stay 7 3 (by decide) u)
  have Zru : (c 7 4 → ¬c 8 4 → False):= fun u h => h (stay 7 4 (by decide) u)
  have Zsu : ((14 ∉ w) → c 7 3 → ¬c 8 4 → False):= fun m u h => h (advance 7 3 (by decide) m u)
  have Ztu : ((14 ∉ w) → c 7 4 → ¬c 8 5 → False):= fun m u h => h (advance 7 4 (by decide) m u)
  have Zuu : (¬f 17 → ¬f 81 → ¬(16 ∉ w) → False):= fun a b n => n (absent 16 (by decide) a b)
  have Zvu : ((16 ∉ w) → c 8 3 → ¬c 9 4 → False):= fun m u h => h (advance 8 3 (by decide) m u)
  have Zwu : ((16 ∉ w) → c 8 4 → ¬c 9 5 → False):= fun m u h => h (advance 8 4 (by decide) m u)
  have Zxu : ((16 ∉ w) → c 8 5 → ¬c 9 6 → False):= fun m u h => h (advance 8 5 (by decide) m u)
  have Zyu : (c 9 4 → ¬c 10 4 → False):= fun u h => h (stay 9 4 (by decide) u)
  have Zzu : (c 9 5 → ¬c 10 5 → False):= fun u h => h (stay 9 5 (by decide) u)
  have ZAu : (c 9 6 → ¬c 10 6 → False):= fun u h => h (stay 9 6 (by decide) u)
  have ZBu : (c 10 4 → ¬c 11 4 → False):= fun u h => h (stay 10 4 (by decide) u)
  have ZCu : (c 10 5 → ¬c 11 5 → False):= fun u h => h (stay 10 5 (by decide) u)
  have ZDu : (c 10 6 → ¬c 11 6 → False):= fun u h => h (stay 10 6 (by decide) u)
  have ZEu : (c 11 4 → ¬c 12 4 → False):= fun u h => h (stay 11 4 (by decide) u)
  have ZFu : (c 11 5 → ¬c 12 5 → False):= fun u h => h (stay 11 5 (by decide) u)
  have ZGu : (c 11 6 → ¬c 12 6 → False):= fun u h => h (stay 11 6 (by decide) u)
  have ZHu : (c 12 4 → ¬c 13 4 → False):= fun u h => h (stay 12 4 (by decide) u)
  have ZIu : (c 12 5 → ¬c 13 5 → False):= fun u h => h (stay 12 5 (by decide) u)
  have ZJu : (c 12 6 → ¬c 13 6 → False):= fun u h => h (stay 12 6 (by decide) u)
  have ZKu : (c 13 4 → ¬c 14 4 → False):= fun u h => h (stay 13 4 (by decide) u)
  have ZLu : (c 13 5 → ¬c 14 5 → False):= fun u h => h (stay 13 5 (by decide) u)
  have ZMu : (c 13 6 → ¬c 14 6 → False):= fun u h => h (stay 13 6 (by decide) u)
  have ZNu : (¬f 29 → ¬f 93 → ¬(28 ∉ w) → False):= fun a b n => n (absent 28 (by decide) a b)
  have ZOu : (c 14 5 → ¬c 15 5 → False):= fun u h => h (stay 14 5 (by decide) u)
  have ZPu : ((28 ∉ w) → c 14 4 → ¬c 15 5 → False):= fun m u h => h (advance 14 4 (by decide) m u)
  have ZQu : ((28 ∉ w) → c 14 6 → ¬c 15 7 → False):= fun m u h => h (advance 14 6 (by decide) m u)
  have ZRu : (c 15 5 → ¬c 16 5 → False):= fun u h => h (stay 15 5 (by decide) u)
  have ZSu : (c 15 7 → ¬c 16 7 → False):= fun u h => h (stay 15 7 (by decide) u)
  have ZTu : (c 16 5 → ¬c 17 5 → False):= fun u h => h (stay 16 5 (by decide) u)
  have ZUu : (c 16 7 → ¬c 17 7 → False):= fun u h => h (stay 16 7 (by decide) u)
  have ZVu : (c 17 5 → ¬c 18 5 → False):= fun u h => h (stay 17 5 (by decide) u)
  have ZWu : (c 17 7 → ¬c 18 7 → False):= fun u h => h (stay 17 7 (by decide) u)
  have ZXu : (c 18 5 → ¬c 19 5 → False):= fun u h => h (stay 18 5 (by decide) u)
  have ZYu : (c 18 7 → ¬c 19 7 → False):= fun u h => h (stay 18 7 (by decide) u)
  have ZZu : (c 19 5 → ¬c 20 5 → False):= fun u h => h (stay 19 5 (by decide) u)
  have Zav : (c 19 7 → ¬c 20 7 → False):= fun u h => h (stay 19 7 (by decide) u)
  have Zbv : (c 20 5 → ¬c 21 5 → False):= fun u h => h (stay 20 5 (by decide) u)
  have Zcv : (c 20 7 → ¬c 21 7 → False):= fun u h => h (stay 20 7 (by decide) u)
  have Zdv : (c 21 5 → ¬c 22 5 → False):= fun u h => h (stay 21 5 (by decide) u)
  have Zev : (c 21 7 → ¬c 22 7 → False):= fun u h => h (stay 21 7 (by decide) u)
  have Zfv : (¬f 45 → ¬f 109 → ¬(44 ∉ w) → False):= fun a b n => n (absent 44 (by decide) a b)
  have Zgv : ((44 ∉ w) → c 22 5 → ¬c 23 6 → False):= fun m u h => h (advance 22 5 (by decide) m u)
  have Zhv : (c 22 7 → ¬c 23 7 → False):= fun u h => h (stay 22 7 (by decide) u)
  have Ziv : (c 23 6 → ¬c 24 6 → False):= fun u h => h (stay 23 6 (by decide) u)
  have Zjv : (c 23 7 → ¬c 24 7 → False):= fun u h => h (stay 23 7 (by decide) u)
  have Zkv : (¬f 50 → ¬f 114 → ¬(49 ∉ w) → False):= fun a b n => n (absent 49 (by decide) a b)
  have Zlv : ((49 ∉ w) → c 24 6 → ¬c 25 7 → False):= fun m u h => h (advance 24 6 (by decide) m u)
  have Zmv : ((49 ∉ w) → c 24 7 → ¬c 25 8 → False):= fun m u h => h (advance 24 7 (by decide) m u)
  have Znv : (¬f 51 → ¬f 115 → ¬(50 ∉ w) → False):= fun a b n => n (absent 50 (by decide) a b)
  have Zov : (c 25 8 → ¬c 26 8 → False):= fun u h => h (stay 25 8 (by decide) u)
  have Zpv : ((50 ∉ w) → c 25 7 → ¬c 26 8 → False):= fun m u h => h (advance 25 7 (by decide) m u)
  have Zqv : (¬f 53 → ¬f 117 → ¬(52 ∉ w) → False):= fun a b n => n (absent 52 (by decide) a b)
  have Zrv : ((52 ∉ w) → c 26 8 → ¬c 27 9 → False):= fun m u h => h (advance 26 8 (by decide) m u)
  have Zsv : (c 27 9 → ¬c 28 9 → False):= fun u h => h (stay 27 9 (by decide) u)
  have Ztv : (¬f 57 → ¬f 121 → ¬(56 ∉ w) → False):= fun a b n => n (absent 56 (by decide) a b)
  have Zuv : ((56 ∉ w) → c 28 9 → ¬c 29 10 → False):= fun m u h => h (advance 28 9 (by decide) m u)
  have Zvv : (c 29 10 → ¬c 30 10 → False):= fun u h => h (stay 29 10 (by decide) u)
  have Zwv : (c 30 10 → ¬c 31 10 → False):= fun u h => h (stay 30 10 (by decide) u)
  have Zxv : (c 31 10 → ¬c 32 10 → False):= fun u h => h (stay 31 10 (by decide) u)
  have Zyv : c 32 10 → False:= tooMany
  have Zzv : (f 27 → ¬f 42 → ¬f 67 → f 97 → f 106 → False):= by
    intro h27 h42 h67 h97 h106
    have h66 : ¬f 66:= fun tmp => Zdj tmp h97
    have h98 : ¬f 98:= fun tmp => ZSm h97 tmp
    have h99 : ¬f 99:= fun tmp => ZTm h97 tmp
    have h101 : ¬f 101:= fun tmp => ZUm h97 tmp
    have h105 : ¬f 105:= fun tmp => ZVm h97 tmp
    have h33 : ¬f 33:= fun tmp => ZWm tmp h97
    have h114 : ¬f 114:= fun tmp => ZUo h97 tmp
    have h115 : ¬f 115:= fun tmp => ZVo h97 tmp
    have h117 : ¬f 117:= fun tmp => ZWo h97 tmp
    have h121 : ¬f 121:= fun tmp => ZXo h97 tmp
    have h204 : ¬f 204:= fun tmp => ZMr h12 tmp
    have h226 : ¬f 226:= fun tmp => Zjs h98 tmp
    have h227 : ¬f 227:= fun tmp => Zks h99 tmp
    have h229 : ¬f 229:= fun tmp => Zms h101 tmp
    have h233 : ¬f 233:= fun tmp => Zrs h105 tmp
    have h234 : ¬f 234:= fun tmp => Zss h42 tmp
    have h5 : ¬f 5:= fun tmp => Zyt tmp h97
    have h69 : ¬f 69:= fun tmp => Zzt tmp h97
    have h9 : ¬f 9:= fun tmp => ZAt tmp h97
    have h73 : ¬f 73:= fun tmp => ZBt tmp h97
    have h76 : f 76:= Classical.byContradiction (fun tmp => ZCt h12 tmp h97)
    have h17 : ¬f 17:= fun tmp => ZDt tmp h97
    have h81 : ¬f 81:= fun tmp => ZEt tmp h97
    have h261 : (4 ∉ w):= Classical.byContradiction (fun tmp => Zgu h5 h69 tmp)
    have h265 : (8 ∉ w):= Classical.byContradiction (fun tmp => Zju h9 h73 tmp)
    have h273 : (16 ∉ w):= Classical.byContradiction (fun tmp => Zuu h17 h81 tmp)
    have h980 : ¬c 32 10:= fun tmp => Zyv tmp
    have h970 : ¬c 31 10:= fun tmp => Zxv tmp h980
    have h960 : ¬c 30 10:= fun tmp => Zwv tmp h970
    have h950 : ¬c 29 10:= fun tmp => Zvv tmp h960
    let F:= fun n : Nat => if n < 257 then f n else if n < 321 then n-257 ∉ w else if n < 651 then ce ((n-321)/10) ((n-321)%10+1) else c ((n-651)/10) ((n-651)%10+1)
    have ZAv:= L3 F 4 6 258 (fun u0 u1 u2 => Zba u0 u1 h5 h9 h17 h33 u2)
    have ZBv:= L3 F 5 9 69 Zca
    have ZCv:= L7 F 5 8 12 20 36 68 260 (fun u0 u1 u2 u3 u4 u5 u6 => Zda u0 u1 u2 u3 u4 u5 h66 u6)
    have ZDv:= L7 F 7 8 14 22 38 70 262 (fun u0 u1 u2 u3 u4 u5 u6 => Zea u0 u1 u2 u3 u4 u5 h67 u6)
    have ZEv:= L3 F 7 9 73 Zfa
    have ZFv:= L3 F 5 9 41 Zga
    have ZGv:= L3 F 5 9 73 Zha
    have ZHv:= L3 F 9 41 73 Zia
    have ZIv:= L2 F 9 137 Zja
    have ZJv:= L3 F 13 45 77 Zka
    have ZKv:= L2 F 13 141 Zla
    have ZLv:= L3 F 7 15 79 Zma
    have ZMv:= L3 F 15 31 79 Zna
    have ZNv:= L3 F 15 47 79 Zoa
    have ZOv:= L2 F 13 15 Zpa
    have ZPv:= L2 F 9 15 Zqa
    have ZQv:= L2 F 15 33 Zra
    have ZRv:= L2 F 15 49 Zsa
    have ZSv:= L2 F 9 13 Zta
    have ZTv:= L2 F 13 33 Zua
    have ZUv:= L2 F 13 49 Zva
    have ZVv:= L2 F 9 33 Zwa
    have ZWv:= L2 F 9 49 Zxa
    have ZXv:= L2 F 9 81 Zya
    have ZYv:= L2 F 33 49 Zza
    have ZZv:= L2 F 33 81 ZAa
    have Zaw:= L7 F 8 12 14 32 48 80 272 ZBa
    have Zbw:= L2 F 49 177 ZCa
    have Zcw:= L2 F 81 209 ZDa
    have Zdw:= L3 F 7 23 87 (fun u0 u1 u2 => ZEa u0 u1 h27 u2)
    have Zew:= L3 F 23 87 151 (fun u0 u1 u2 => ZFa u0 h27 u1 u2)
    have Zfw:= L2 F 29 59 ZGa
    have Zgw:= L5 F 28 30 58 90 282 (fun u0 u1 u2 u3 u4 => ZHa h5 h9 u0 u1 u2 u3 u4)
    have Zhw:= L2 F 29 157 ZIa
    have Ziw:= L2 F 31 159 ZJa
    have Zjw:= L2 F 59 187 ZKa
    have Zkw:= L2 F 91 219 ZLa
    have Zlw:= L2 F 259 283 ZMa
    have Zmw:= L8 F 12 20 29 32 60 92 156 284 ZNa
    have Znw:= L8 F 14 22 31 32 62 94 158 286 ZOa
    have Zow:= L3 F 31 33 65 ZPa
    have Zpw:= L3 F 31 33 97 ZQa
    have Zqw:= L3 F 29 33 65 ZRa
    have Zrw:= L3 F 29 33 97 ZSa
    have Zsw:= L3 F 33 65 97 ZTa
    have Ztw:= L4 F 37 41 45 53 ZUa
    have Zuw:= L4 F 5 37 41 53 ZVa
    have Zvw:= L4 F 37 41 53 101 ZWa
    have Zww:= L4 F 37 41 53 165 ZXa
    have Zxw:= L4 F 5 37 45 53 ZYa
    have Zyw:= L4 F 37 45 53 101 ZZa
    have Zzw:= L4 F 37 45 53 165 Zab
    have ZAw:= L3 F 39 41 47 (fun u0 u1 u2 => Zbb u0 u1 u2 h27)
    have ZBw:= L3 F 7 39 41 (fun u0 u1 u2 => Zcb u0 u1 u2 h27)
    have ZCw:= L3 F 39 41 103 (fun u0 u1 u2 => Zdb u0 u1 h27 u2)
    have ZDw:= L3 F 39 41 167 (fun u0 u1 u2 => Zeb u0 u1 h27 u2)
    have ZEw:= L3 F 39 47 167 (fun u0 u1 u2 => Zfb u0 u1 h27 u2)
    have ZFw:= L3 F 7 39 103 (fun u0 u1 u2 => Zgb u0 u1 h27 u2)
    have ZGw:= L3 F 39 103 167 (fun u0 u1 u2 => Zhb u0 h27 u1 u2)
    have ZHw:= L4 F 37 39 41 49 Zib
    have ZIw:= L8 F 8 36 41 48 56 104 168 296 Zjb
    have ZJw:= L8 F 8 38 41 48 56 104 168 296 Zkb
    have ZKw:= L8 F 8 36 38 41 48 104 168 296 Zlb
    have ZLw:= L8 F 8 36 38 41 48 56 168 296 Zmb
    have ZMw:= L8 F 8 36 38 41 48 56 104 296 Znb
    have ZNw:= L2 F 263 297 Zob
    have ZOw:= L6 F 43 44 58 106 170 298 (fun u0 u1 u2 u3 u4 u5 => Zpb h5 h17 u0 u1 u2 u3 u4 u5)
    have ZPw:= L2 F 283 299 Zqb
    have ZQw:= L8 F 12 36 45 48 60 108 172 300 Zrb
    have ZRw:= L8 F 12 42 45 48 60 108 172 300 Zsb
    have ZSw:= L2 F 297 301 Ztb
    have ZTw:= L8 F 14 38 47 48 62 110 174 302 Zub
    have ZUw:= L8 F 14 42 47 48 62 110 174 302 Zvb
    have ZVw:= L8 F 14 38 42 47 48 62 174 302 Zwb
    have ZWw:= L2 F 297 303 Zxb
    have ZXw:= L3 F 45 47 49 Zyb
    have ZYw:= L3 F 41 47 49 Zzb
    have ZZw:= L3 F 47 49 65 ZAb
    have Zax:= L3 F 47 49 113 ZBb
    have Zbx:= L3 F 41 45 49 ZCb
    have Zcx:= L3 F 45 49 65 ZDb
    have Zdx:= L3 F 45 49 113 ZEb
    have Zex:= L3 F 41 49 65 ZFb
    have Zfx:= L3 F 41 49 113 ZGb
    have Zgx:= L3 F 49 65 113 ZHb
    have Zhx:= L3 F 51 53 59 (fun u0 u1 u2 => ZIb u0 u1 h27 u2)
    have Zix:= L3 F 51 53 115 (fun u0 u1 u2 => ZJb u0 u1 h27 u2)
    have Zjx:= L3 F 51 53 179 (fun u0 u1 u2 => ZKb u0 u1 h27 u2)
    have Zkx:= L3 F 51 53 57 (fun u0 u1 u2 => ZLb u0 u1 h27 u2)
    have Zlx:= L4 F 37 51 53 61 ZMb
    have Zmx:= L4 F 51 53 61 117 ZNb
    have Znx:= L4 F 37 51 53 117 ZOb
    have Zox:= L4 F 37 53 57 61 ZPb
    have Zpx:= L4 F 53 57 61 117 ZQb
    have Zqx:= L4 F 37 53 57 117 ZRb
    have Zrx:= L4 F 37 53 61 117 ZSb
    have Zsx:= L8 F 20 36 53 56 60 116 180 308 ZTb
    have Ztx:= L8 F 20 36 50 53 60 116 180 308 ZUb
    have Zux:= L8 F 20 36 50 53 56 116 180 308 ZVb
    have Zvx:= L8 F 20 50 53 56 60 116 180 308 ZWb
    have Zwx:= L4 F 53 61 117 125 ZXb
    have Zxx:= L2 F 297 309 ZYb
    have Zyx:= L2 F 301 309 ZZb
    have Zzx:= L3 F 39 57 119 (fun u0 u1 u2 => Zac u0 h27 u1 u2)
    have ZAx:= L3 F 39 51 63 (fun u0 u1 u2 => Zbc u0 u1 h27 u2)
    have ZBx:= L3 F 23 51 63 (fun u0 u1 u2 => Zcc u0 u1 h27 u2)
    have ZCx:= L3 F 51 63 119 (fun u0 u1 u2 => Zdc u0 h27 u1 u2)
    have ZDx:= L3 F 51 63 183 (fun u0 u1 u2 => Zec u0 h27 u1 u2)
    have ZEx:= L3 F 39 51 119 (fun u0 u1 u2 => Zfc u0 u1 h27 u2)
    have ZFx:= L3 F 39 63 119 (fun u0 u1 u2 => Zgc u0 h27 u1 u2)
    have ZGx:= L3 F 63 119 183 (fun u0 u1 u2 => Zhc h27 u0 u1 u2)
    have ZHx:= L7 F 22 38 50 62 118 182 310 (fun u0 u1 u2 u3 u4 u5 u6 => Zic u0 u1 u2 h27 u3 u4 u5 u6)
    have ZIx:= L7 F 22 38 56 62 118 182 310 (fun u0 u1 u2 u3 u4 u5 u6 => Zjc u0 u1 h27 u2 u3 u4 u5 u6)
    have ZJx:= L7 F 22 50 56 62 118 182 310 (fun u0 u1 u2 u3 u4 u5 u6 => Zkc u0 u1 h27 u2 u3 u4 u5 u6)
    have ZKx:= L2 F 297 311 Zlc
    have ZLx:= L3 F 53 57 65 (fun u0 u1 u2 => Zmc u0 h27 u1 u2)
    have ZMx:= L3 F 41 53 57 (fun u0 u1 u2 => Znc u0 u1 h27 u2)
    have ZNx:= L3 F 53 57 121 (fun u0 u1 u2 => Zoc u0 h27 u1 u2)
    have ZOx:= L3 F 53 57 185 (fun u0 u1 u2 => Zpc u0 h27 u1 u2)
    have ZPx:= L3 F 57 65 121 (fun u0 u1 u2 => Zqc h27 u0 u1 u2)
    have ZQx:= L3 F 41 57 121 (fun u0 u1 u2 => Zrc u0 h27 u1 u2)
    have ZRx:= L3 F 57 121 185 (fun u0 u1 u2 => Zsc h27 u0 u1 u2)
    have ZSx:= L4 F 41 53 57 121 Ztc
    have ZTx:= L4 F 41 57 65 121 Zuc
    have ZUx:= L3 F 59 63 123 Zvc
    have ZVx:= L4 F 53 59 61 65 Zwc
    have ZWx:= L4 F 59 61 65 125 Zxc
    have ZXx:= L4 F 53 59 61 125 Zyc
    have ZYx:= L4 F 45 53 61 65 Zzc
    have ZZx:= L4 F 29 53 61 65 ZAc
    have Zay:= L4 F 53 61 65 125 ZBc
    have Zby:= L4 F 53 61 65 189 ZCc
    have Zcy:= L4 F 45 61 65 125 ZDc
    have Zdy:= L4 F 29 61 65 125 ZEc
    have Zey:= L4 F 61 65 125 189 ZFc
    have Zfy:= L4 F 45 53 61 125 ZGc
    have Zgy:= L4 F 29 53 61 125 ZHc
    have Zhy:= L4 F 53 61 125 189 ZIc
    have Ziy:= L4 F 61 65 189 193 ZJc
    have Zjy:= L3 F 59 63 65 (fun u0 u1 u2 => ZKc h27 u0 u1 u2)
    have Zky:= L3 F 47 63 65 (fun u0 u1 u2 => ZLc u0 h27 u1 u2)
    have Zly:= L3 F 31 63 65 (fun u0 u1 u2 => ZMc u0 h27 u1 u2)
    have Zmy:= L3 F 63 65 127 (fun u0 u1 u2 => ZNc h27 u0 u1 u2)
    have Zny:= L3 F 63 65 191 (fun u0 u1 u2 => ZOc h27 u0 u1 u2)
    have Zoy:= L4 F 47 63 65 127 ZPc
    have Zpy:= L3 F 47 63 127 (fun u0 u1 u2 => ZQc u0 h27 u1 u2)
    have Zqy:= L3 F 31 63 127 (fun u0 u1 u2 => ZRc u0 h27 u1 u2)
    have Zry:= L3 F 63 127 191 (fun u0 u1 u2 => ZSc h27 u0 u1 u2)
    have Zsy:= L4 F 63 65 191 193 ZTc
    have Zty:= L4 F 61 63 65 193 ZUc
    have Zuy:= L4 F 33 63 65 193 ZVc
    have Zvy:= L4 F 33 61 65 193 ZWc
    have Zwy:= L4 F 49 65 129 193 ZXc
    have Zxy:= L8 F 32 48 56 60 65 128 192 320 ZYc
    have Zyy:= L8 F 32 48 56 62 65 128 192 320 ZZc
    have Zzy:= L8 F 32 56 60 62 65 128 192 320 Zad
    have ZAy:= L8 F 48 56 60 62 65 128 192 320 Zbd
    have ZBy:= L8 F 32 48 56 60 62 65 192 320 Zcd
    have ZCy:= L8 F 32 48 56 60 62 65 128 320 Zdd
    have ZDy:= L2 F 297 321 Zed
    have ZEy:= L2 F 301 321 Zfd
    have ZFy:= L2 F 309 321 Zgd
    have ZGy:= L2 F 311 321 Zhd
    have ZHy:= L4 F 69 73 77 101 Zid
    have ZIy:= L4 F 5 69 73 77 Zjd
    have ZJy:= L4 F 5 69 73 101 Zkd
    have ZKy:= L5 F 4 69 72 100 324 (fun u0 u1 u2 u3 u4 => Zld u0 h33 u1 u2 h42 u3 h98 u4)
    have ZLy:= L2 F 283 325 Zmd
    have ZMy:= L4 F 71 73 79 87 Znd
    have ZNy:= L4 F 71 73 79 103 Zod
    have ZOy:= L4 F 7 71 73 79 Zpd
    have ZPy:= L4 F 71 73 87 103 Zqd
    have ZQy:= L4 F 7 71 73 87 Zrd
    have ZRy:= L4 F 7 71 73 103 Zsd
    have ZSy:= L4 F 71 73 87 89 Ztd
    have ZTy:= L4 F 69 71 73 89 Zud
    have ZUy:= L4 F 71 73 89 105 Zvd
    have ZVy:= L4 F 69 73 89 105 Zwd
    have ZWy:= L4 F 73 89 105 201 Zxd
    have ZXy:= L8 F 8 68 73 80 88 104 200 328 Zyd
    have ZYy:= L8 F 8 70 73 80 88 104 200 328 Zzd
    have ZZy:= L8 F 8 68 70 73 80 104 200 328 ZAd
    have Zaz:= L8 F 8 68 70 73 80 88 200 328 ZBd
    have Zbz:= L8 F 8 68 70 73 80 88 104 328 ZCd
    have Zcz:= L4 F 73 89 105 121 ZDd
    have Zdz:= L2 F 297 329 ZEd
    have Zez:= L2 F 303 329 ZFd
    have Zfz:= L2 F 321 329 ZGd
    have Zgz:= L4 F 75 77 79 91 ZHd
    have Zhz:= L4 F 75 77 79 107 ZId
    have Ziz:= L5 F 75 78 90 106 330 (fun u0 u1 u2 u3 u4 => ZJd h5 h33 u0 u1 u2 u3 h101 u4)
    have Zjz:= L5 F 75 76 90 106 330 (fun u0 u1 u2 u3 u4 => ZKd h5 h33 u0 u1 u2 u3 h101 u4)
    have Zkz:= L2 F 283 331 ZLd
    have Zlz:= L4 F 13 69 75 77 ZMd
    have Zmz:= L4 F 69 77 93 109 ZNd
    have Znz:= L4 F 13 77 93 109 ZOd
    have Zoz:= L8 F 12 68 77 80 92 108 204 332 ZPd
    have Zpz:= L8 F 12 74 77 80 92 108 204 332 ZQd
    have Zqz:= L4 F 71 75 79 95 ZRd
    have Zrz:= L4 F 15 75 79 95 ZSd
    have Zsz:= L4 F 71 79 95 111 ZTd
    have Ztz:= L4 F 15 79 95 111 ZUd
    have Zuz:= L8 F 14 70 79 80 94 110 206 334 ZVd
    have Zvz:= L8 F 14 74 79 80 94 110 206 334 ZWd
    have Zwz:= L8 F 14 70 74 79 80 110 206 334 ZXd
    have Zxz:= L8 F 14 70 74 79 80 94 206 334 ZYd
    have Zyz:= L2 F 297 335 ZZd
    have Zzz:= L2 F 303 335 Zae
    have ZAz:= L2 F 321 335 Zbe
    have ZBz:= L3 F 79 81 113 Zce
    have ZCz:= L3 F 73 77 81 Zde
    have ZDz:= L3 F 77 81 97 Zee
    have ZEz:= L3 F 73 81 97 Zfe
    have ZFz:= L3 F 73 81 113 Zge
    have ZGz:= L3 F 81 97 113 Zhe
    have ZHz:= L4 F 83 90 114 338 (fun u0 u1 u2 u3 => Zie h9 h33 u0 h42 u1 u2 h105 u3)
    have ZIz:= L2 F 259 339 Zje
    have ZJz:= L2 F 283 339 Zke
    have ZKz:= L4 F 23 87 89 119 Zle
    have ZLz:= L8 F 22 70 82 87 94 118 214 342 Zme
    have ZMz:= L8 F 22 70 87 88 94 118 214 342 Zne
    have ZNz:= L8 F 22 82 87 88 94 118 214 342 Zoe
    have ZOz:= L4 F 87 89 95 97 Zpe
    have ZPz:= L2 F 309 343 Zqe
    have ZQz:= L4 F 73 87 89 97 Zre
    have ZRz:= L4 F 87 89 97 121 Zse
    have ZSz:= L4 F 73 87 89 121 Zte
    have ZTz:= L4 F 73 89 97 121 Zue
    have ZUz:= L4 F 89 97 121 217 Zve
    have ZVz:= L6 F 72 89 96 120 216 344 (fun u0 u1 u2 u3 u4 u5 => Zwe h12 u0 h42 u1 u2 u3 u4 u5)
    have ZWz:= L6 F 86 89 96 120 216 344 (fun u0 u1 u2 u3 u4 u5 => Zxe h12 h42 u0 u1 u2 u3 u4 u5)
    have ZXz:= L4 F 89 97 121 129 Zye
    have ZYz:= L2 F 283 345 Zze
    have ZZz:= L3 F 91 93 95 ZAe
    have ZaA:= L3 F 83 91 123 ZBe
    have ZbA:= L3 F 75 91 123 ZCe
    have ZcA:= L4 F 77 91 93 125 ZDe
    have ZdA:= L4 F 77 93 97 125 ZEe
    have ZeA:= L4 F 29 77 93 97 ZFe
    have ZfA:= L4 F 77 93 97 221 ZGe
    have ZgA:= L4 F 29 93 97 125 ZHe
    have ZhA:= L4 F 93 97 125 221 ZIe
    have ZiA:= L4 F 29 77 93 125 ZJe
    have ZjA:= L4 F 77 93 125 221 ZKe
    have ZkA:= L4 F 79 87 95 97 ZLe
    have ZlA:= L4 F 87 95 97 127 ZMe
    have ZmA:= L4 F 87 95 97 223 ZNe
    have ZnA:= L4 F 79 95 97 127 ZOe
    have ZoA:= L4 F 79 95 97 223 ZPe
    have ZpA:= L4 F 31 95 97 127 ZQe
    have ZqA:= L4 F 95 97 127 223 ZRe
    have ZrA:= L4 F 79 87 95 127 ZSe
    have ZsA:= L4 F 79 87 95 223 ZTe
    have ZtA:= L4 F 79 95 127 223 ZUe
    have ZuA:= L4 F 95 97 223 225 ZVe
    have ZvA:= L4 F 93 95 97 225 ZWe
    have ZwA:= L4 F 33 89 95 97 ZXe
    have ZxA:= L4 F 89 95 97 225 ZYe
    have ZyA:= L4 F 89 93 97 225 ZZe
    have ZzA:= L4 F 33 93 97 225 Zaf
    have ZAA:= L4 F 33 89 97 225 Zbf
    have ZBA:= L8 F 32 80 88 92 97 128 224 352 Zcf
    have ZCA:= L8 F 32 80 88 94 97 128 224 352 Zdf
    have ZDA:= L8 F 32 80 92 94 97 128 224 352 Zef
    have ZEA:= L8 F 32 88 92 94 97 128 224 352 Zff
    have ZFA:= L8 F 32 80 88 92 94 97 224 352 Zgf
    have ZGA:= L8 F 80 88 92 94 97 128 224 352 Zhf
    have ZHA:= L8 F 32 80 88 92 94 97 128 352 Zif
    have ZIA:= L2 F 273 353 Zjf
    have ZJA:= L2 F 285 353 Zkf
    have ZKA:= L2 F 287 353 Zlf
    have ZLA:= L2 F 297 353 Zmf
    have ZMA:= L2 F 309 353 Znf
    have ZNA:= L2 F 311 353 Zof
    have ZOA:= L2 F 321 353 Zpf
    have ZPA:= L2 F 329 353 Zqf
    have ZQA:= L2 F 333 353 Zrf
    have ZRA:= L2 F 335 353 Zsf
    have ZSA:= L2 F 343 353 Ztf
    have ZTA:= L5 F 100 102 106 114 354 (fun u0 u1 u2 u3 u4 => Zuf h17 h33 u0 u1 u2 u3 u4)
    have ZUA:= L2 F 259 355 Zvf
    have ZVA:= L2 F 283 355 Zwf
    have ZWA:= L2 F 339 355 Zxf
    have ZXA:= L3 F 37 101 109 Zyf
    have ZYA:= L3 F 37 101 117 Zzf
    have ZZA:= L7 F 36 68 101 104 108 116 356 (fun u0 u1 u2 u3 u4 u5 u6 => ZAf u0 u1 u2 u3 u4 u5 h114 u6)
    have ZaB:= L3 F 39 103 111 ZBf
    have ZbB:= L3 F 39 71 103 ZCf
    have ZcB:= L7 F 38 70 103 104 110 118 358 (fun u0 u1 u2 u3 u4 u5 u6 => ZDf u0 u1 u2 u3 u4 u5 h115 u6)
    have ZdB:= L4 F 73 103 105 113 ZEf
    have ZeB:= L4 F 73 103 105 121 ZFf
    have ZfB:= L4 F 73 101 105 113 ZGf
    have ZgB:= L4 F 73 105 113 121 ZHf
    have ZhB:= L4 F 41 105 113 121 ZIf
    have ZiB:= L4 F 105 113 121 233 ZJf
    have ZjB:= L4 F 41 73 105 113 ZKf
    have ZkB:= L4 F 73 105 113 233 ZLf
    have ZlB:= L4 F 41 105 113 233 ZMf
    have ZmB:= L4 F 41 73 105 121 ZNf
    have ZnB:= L4 F 73 105 121 233 ZOf
    have ZoB:= L4 F 41 105 121 233 ZPf
    have ZpB:= L4 F 41 73 105 233 ZQf
    have ZqB:= L3 F 107 111 123 ZRf
    have ZrB:= L3 F 75 107 123 ZSf
    have ZsB:= L4 F 77 107 109 125 ZTf
    have ZtB:= L4 F 77 109 113 125 ZUf
    have ZuB:= L4 F 45 109 113 125 ZVf
    have ZvB:= L4 F 109 113 125 237 ZWf
    have ZwB:= L4 F 45 77 109 113 ZXf
    have ZxB:= L4 F 77 109 113 237 ZYf
    have ZyB:= L4 F 45 109 113 237 ZZf
    have ZzB:= L4 F 77 101 109 125 Zag
    have ZAB:= L4 F 45 77 109 125 Zbg
    have ZBB:= L4 F 77 109 125 237 Zcg
    have ZCB:= L4 F 45 77 109 237 Zdg
    have ZDB:= L8 F 44 100 106 109 112 124 236 364 Zeg
    have ZEB:= L2 F 355 365 Zfg
    have ZFB:= L4 F 79 107 111 113 Zgg
    have ZGB:= L4 F 103 111 113 127 Zhg
    have ZHB:= L4 F 79 103 111 113 Zig
    have ZIB:= L4 F 79 111 113 127 Zjg
    have ZJB:= L4 F 47 111 113 127 Zkg
    have ZKB:= L4 F 111 113 127 239 Zlg
    have ZLB:= L4 F 47 79 111 113 Zmg
    have ZMB:= L4 F 79 111 113 239 Zng
    have ZNB:= L4 F 79 107 111 127 Zog
    have ZOB:= L4 F 47 79 107 111 Zpg
    have ZPB:= L4 F 79 103 111 127 Zqg
    have ZQB:= L4 F 47 103 111 127 Zrg
    have ZRB:= L4 F 47 79 103 111 Zsg
    have ZSB:= L4 F 47 79 111 127 Ztg
    have ZTB:= L4 F 79 111 127 239 Zug
    have ZUB:= L4 F 47 111 127 239 Zvg
    have ZVB:= L4 F 111 113 127 129 Zwg
    have ZWB:= L4 F 111 113 239 241 Zxg
    have ZXB:= L4 F 49 109 111 113 Zyg
    have ZYB:= L4 F 105 109 113 241 Zzg
    have ZZB:= L4 F 49 105 113 241 ZAg
    have ZaC:= L8 F 48 80 104 108 113 128 240 368 ZBg
    have ZbC:= L8 F 48 80 104 110 113 128 240 368 ZCg
    have ZcC:= L8 F 48 80 108 110 113 128 240 368 ZDg
    have ZdC:= L8 F 48 80 104 108 110 113 240 368 ZEg
    have ZeC:= L8 F 80 104 108 110 113 128 240 368 ZFg
    have ZfC:= L8 F 48 80 104 108 110 113 128 368 ZGg
    have ZgC:= L2 F 261 369 ZHg
    have ZhC:= L2 F 263 369 ZIg
    have ZiC:= L2 F 273 369 ZJg
    have ZjC:= L2 F 285 369 ZKg
    have ZkC:= L2 F 287 369 ZLg
    have ZlC:= L2 F 297 369 ZMg
    have ZmC:= L2 F 301 369 ZNg
    have ZnC:= L2 F 303 369 ZOg
    have ZoC:= L2 F 309 369 ZPg
    have ZpC:= L2 F 311 369 ZQg
    have ZqC:= L2 F 321 369 ZRg
    have ZrC:= L2 F 329 369 ZSg
    have ZsC:= L2 F 333 369 ZTg
    have ZtC:= L2 F 335 369 ZUg
    have ZuC:= L2 F 343 369 ZVg
    have ZvC:= L2 F 353 369 ZWg
    have ZwC:= L2 F 357 369 ZXg
    have ZxC:= L2 F 359 369 ZYg
    have ZyC:= L4 F 53 115 117 121 ZZg
    have ZzC:= L4 F 53 115 117 125 Zah
    have ZAC:= L4 F 53 117 121 125 Zbh
    have ZBC:= L4 F 117 121 125 245 Zch
    have ZCC:= L4 F 53 101 117 121 Zdh
    have ZDC:= L4 F 53 117 121 245 Zeh
    have ZEC:= L4 F 53 101 117 125 Zfh
    have ZFC:= L4 F 53 117 125 245 Zgh
    have ZGC:= L4 F 117 121 125 129 Zhh
    have ZHC:= L3 F 119 121 127 (fun u0 u1 u2 => Zih h27 u0 u1 u2)
    have ZIC:= L3 F 87 119 121 (fun u0 u1 u2 => Zjh h27 u0 u1 u2)
    have ZJC:= L3 F 119 121 247 (fun u0 u1 u2 => Zkh h27 u0 u1 u2)
    have ZKC:= L3 F 103 119 127 (fun u0 u1 u2 => Zlh h27 u0 u1 u2)
    have ZLC:= L3 F 87 119 127 (fun u0 u1 u2 => Zmh h27 u0 u1 u2)
    have ZMC:= L3 F 119 127 247 (fun u0 u1 u2 => Znh h27 u0 u1 u2)
    have ZNC:= L3 F 87 103 119 (fun u0 u1 u2 => Zoh h27 u0 u1 u2)
    have ZOC:= L3 F 87 119 247 (fun u0 u1 u2 => Zph h27 u0 u1 u2)
    have ZPC:= L4 F 89 117 121 249 Zqh
    have ZQC:= L4 F 89 105 121 249 Zrh
    have ZRC:= L4 F 57 89 121 249 Zsh
    have ZSC:= L8 F 56 88 104 116 121 128 248 376 Zth
    have ZTC:= L8 F 56 88 104 118 121 128 248 376 Zuh
    have ZUC:= L8 F 56 88 104 116 118 121 248 376 Zvh
    have ZVC:= L8 F 56 88 116 118 121 128 248 376 Zwh
    have ZWC:= L8 F 56 104 116 118 121 128 248 376 Zxh
    have ZXC:= L8 F 88 104 116 118 121 128 248 376 Zyh
    have ZYC:= L8 F 56 88 104 116 118 121 128 376 Zzh
    have ZZC:= L2 F 273 377 ZAh
    have ZaD:= L2 F 297 377 ZBh
    have ZbD:= L2 F 309 377 ZCh
    have ZcD:= L2 F 311 377 ZDh
    have ZdD:= L2 F 321 377 ZEh
    have ZeD:= L2 F 329 377 ZFh
    have ZfD:= L2 F 333 377 ZGh
    have ZgD:= L2 F 343 377 ZHh
    have ZhD:= L2 F 353 377 ZIh
    have ZiD:= L2 F 369 377 ZJh
    have ZjD:= L4 F 115 123 125 127 ZKh
    have ZkD:= L4 F 107 123 125 127 ZLh
    have ZlD:= L4 F 91 123 125 127 ZMh
    have ZmD:= L4 F 59 123 125 127 ZNh
    have ZnD:= L4 F 123 125 127 251 ZOh
    have ZoD:= L4 F 91 123 125 251 ZPh
    have ZpD:= L8 F 58 90 106 114 123 126 250 378 ZQh
    have ZqD:= L8 F 58 90 106 114 123 124 250 378 ZRh
    have ZrD:= L2 F 283 379 ZSh
    have ZsD:= L2 F 355 379 ZTh
    have ZtD:= L4 F 109 117 123 125 ZUh
    have ZuD:= L4 F 61 93 123 125 ZVh
    have ZvD:= L4 F 61 109 125 253 ZWh
    have ZwD:= L8 F 60 92 108 116 125 128 252 380 ZXh
    have ZxD:= L8 F 60 92 108 116 122 125 252 380 ZYh
    have ZyD:= L8 F 60 92 108 122 125 128 252 380 ZZh
    have ZzD:= L8 F 60 92 116 122 125 128 252 380 Zai
    have ZAD:= L8 F 60 108 116 122 125 128 252 380 Zbi
    have ZBD:= L8 F 92 108 116 122 125 128 252 380 Zci
    have ZCD:= L2 F 297 381 Zdi
    have ZDD:= L2 F 309 381 Zei
    have ZED:= L2 F 311 381 Zfi
    have ZFD:= L2 F 321 381 Zgi
    have ZGD:= L2 F 329 381 Zhi
    have ZHD:= L2 F 333 381 Zii
    have ZID:= L2 F 353 381 Zji
    have ZJD:= L2 F 369 381 Zki
    have ZKD:= L2 F 377 381 Zli
    have ZLD:= L4 F 111 119 123 127 Zmi
    have ZMD:= L4 F 95 119 123 127 Zni
    have ZND:= L4 F 95 111 123 127 Zoi
    have ZOD:= L4 F 111 123 127 255 Zpi
    have ZPD:= L4 F 63 95 123 127 Zqi
    have ZQD:= L4 F 95 123 127 255 Zri
    have ZRD:= L8 F 62 94 110 118 127 128 254 382 Zsi
    have ZSD:= L8 F 62 94 110 122 127 128 254 382 Zti
    have ZTD:= L8 F 62 94 118 122 127 128 254 382 Zui
    have ZUD:= L8 F 62 110 118 122 127 128 254 382 Zvi
    have ZVD:= L8 F 94 110 118 122 127 128 254 382 Zwi
    have ZWD:= L2 F 297 383 Zxi
    have ZXD:= L2 F 309 383 Zyi
    have ZYD:= L2 F 311 383 Zzi
    have ZZD:= L2 F 321 383 ZAi
    have ZaE:= L2 F 329 383 ZBi
    have ZbE:= L2 F 335 383 ZCi
    have ZcE:= L2 F 353 383 ZDi
    have ZdE:= L2 F 369 383 ZEi
    have ZeE:= L2 F 377 383 ZFi
    have ZfE:= L2 F 381 383 ZGi
    have ZgE:= L4 F 121 125 127 129 ZHi
    have ZhE:= L4 F 113 125 127 129 ZIi
    have ZiE:= L4 F 97 125 127 129 ZJi
    have ZjE:= L4 F 65 125 127 129 ZKi
    have ZkE:= L4 F 113 121 127 129 ZLi
    have ZlE:= L4 F 97 121 127 129 ZMi
    have ZmE:= L4 F 97 113 127 129 ZNi
    have ZnE:= L4 F 65 113 127 129 ZOi
    have ZoE:= L4 F 65 97 127 129 ZPi
    have ZpE:= L4 F 113 121 125 129 ZQi
    have ZqE:= L4 F 97 121 125 129 ZRi
    have ZrE:= L4 F 65 121 125 129 ZSi
    have ZsE:= L4 F 97 113 125 129 ZTi
    have ZtE:= L4 F 65 113 125 129 ZUi
    have ZuE:= L4 F 65 97 125 129 ZVi
    have ZvE:= L4 F 97 113 121 129 ZWi
    have ZwE:= L4 F 65 113 121 129 ZXi
    have ZxE:= L4 F 113 121 129 257 ZYi
    have ZyE:= L4 F 65 97 121 129 ZZi
    have ZzE:= L4 F 97 121 129 257 Zaj
    have ZAE:= L4 F 65 97 113 129 Zbj
    have ZBE:= L4 F 97 113 129 257 Zcj
    have ZCE:= L2 F 137 169 (fun u0 u1 => Zej u0 h76 u1)
    have ZDE:= L2 F 137 201 (fun u0 u1 => Zfj u0 h76 u1)
    have ZEE:= L3 F 137 169 201 Zgj
    have ZFE:= L3 F 141 157 173 Zhj
    have ZGE:= L3 F 141 173 205 Zij
    have ZHE:= L5 F 12 141 156 172 204 (fun u0 u1 u2 u3 u4 => Zjj u0 h66 h69 u1 u2 u3 u4)
    have ZIE:= L3 F 143 159 175 Zkj
    have ZJE:= L3 F 143 175 207 Zlj
    have ZKE:= L5 F 14 143 158 174 206 (fun u0 u1 u2 u3 u4 => Zmj u0 h67 h69 u1 u2 u3 u4)
    have ZLE:= L2 F 141 143 Znj
    have ZME:= L2 F 137 143 Zoj
    have ZNE:= L2 F 143 161 Zpj
    have ZOE:= L2 F 143 177 Zqj
    have ZPE:= L2 F 143 209 Zrj
    have ZQE:= L2 F 137 141 Zsj
    have ZRE:= L2 F 141 161 Ztj
    have ZSE:= L2 F 141 177 Zuj
    have ZTE:= L2 F 141 209 Zvj
    have ZUE:= L2 F 137 161 Zwj
    have ZVE:= L2 F 137 177 Zxj
    have ZWE:= L2 F 137 209 Zyj
    have ZXE:= L2 F 161 177 Zzj
    have ZYE:= L2 F 161 209 ZAj
    have ZZE:= L2 F 177 209 ZBj
    have ZaF:= L6 F 136 140 142 160 176 208 ZCj
    have ZbF:= L2 F 149 157 (fun u0 u1 => ZDj u0 h76 u1 h106)
    have ZcF:= L2 F 149 181 (fun u0 u1 => ZEj u0 h76 u1 h106)
    have ZdF:= L2 F 21 149 (fun u0 u1 => ZFj u0 u1 h76 h106)
    have ZeF:= L2 F 149 217 (fun u0 u1 => ZGj u0 h76 h106 u1)
    have ZfF:= L3 F 149 181 245 (fun u0 u1 u2 => ZHj u0 u1 h106 u2)
    have ZgF:= L3 F 151 159 183 (fun u0 u1 u2 => ZIj u0 h76 u1 u2)
    have ZhF:= L3 F 151 159 215 (fun u0 u1 u2 => ZJj u0 h76 u1 u2)
    have ZiF:= L3 F 151 183 215 (fun u0 u1 u2 => ZKj u0 h76 u1 u2)
    have ZjF:= L3 F 23 151 215 (fun u0 u1 u2 => ZLj u0 u1 h76 u2)
    have ZkF:= L5 F 22 151 158 182 214 (fun u0 u1 u2 u3 u4 => ZMj u0 h67 h73 u1 u2 u3 u4)
    have ZlF:= L3 F 149 151 161 (fun u0 u1 u2 => ZNj u0 u1 h76 u2)
    have ZmF:= L3 F 137 149 151 (fun u0 u1 u2 => ZOj u0 u1 u2 h76)
    have ZnF:= L3 F 149 151 185 (fun u0 u1 u2 => ZPj u0 u1 h76 u2)
    have ZoF:= L3 F 137 151 185 (fun u0 u1 u2 => ZQj u0 u1 h76 u2)
    have ZpF:= L3 F 137 149 185 (fun u0 u1 u2 => ZRj u0 u1 h76 u2)
    have ZqF:= L5 F 136 148 160 184 216 (fun u0 u1 u2 u3 u4 => ZSj h12 u0 u1 h76 u2 u3 u4)
    have ZrF:= L5 F 136 150 160 184 216 (fun u0 u1 u2 u3 u4 => ZTj h12 u0 u1 h76 u2 u3 u4)
    have ZsF:= L5 F 136 148 150 184 216 (fun u0 u1 u2 u3 u4 => ZUj h12 u0 u1 u2 h76 u3 u4)
    have ZtF:= L5 F 148 150 160 184 216 (fun u0 u1 u2 u3 u4 => ZVj h12 u0 u1 h76 u2 u3 u4)
    have ZuF:= L5 F 136 148 150 160 216 (fun u0 u1 u2 u3 u4 => ZWj h12 u0 u1 u2 h76 u3 u4)
    have ZvF:= L5 F 136 148 150 160 184 (fun u0 u1 u2 u3 u4 => ZXj h12 u0 u1 u2 h76 u3 u4)
    have ZwF:= L2 F 157 159 ZYj
    have ZxF:= L2 F 159 187 ZZj
    have ZyF:= L2 F 159 219 Zak
    have ZzF:= L2 F 187 219 Zbk
    have ZAF:= L4 F 156 158 186 218 (fun u0 u1 u2 u3 => Zck h69 h73 u0 u1 u2 u3)
    have ZBF:= L3 F 157 161 221 Zdk
    have ZCF:= L3 F 149 157 189 Zek
    have ZDF:= L3 F 157 189 221 Zfk
    have ZEF:= L7 F 28 140 148 157 160 188 220 Zgk
    have ZFF:= L3 F 151 159 191 Zhk
    have ZGF:= L3 F 151 159 223 Zik
    have ZHF:= L3 F 143 159 191 Zjk
    have ZIF:= L3 F 143 159 223 Zkk
    have ZJF:= L3 F 159 191 223 Zlk
    have ZKF:= L7 F 30 142 150 159 160 190 222 Zmk
    have ZLF:= L2 F 159 161 (fun u0 u1 => Znk h76 u0 u1)
    have ZMF:= L3 F 159 161 193 Zok
    have ZNF:= L3 F 157 161 193 Zpk
    have ZOF:= L2 F 161 193 (fun u0 u1 => Zqk h76 u0 u1)
    have ZPF:= L2 F 161 225 (fun u0 u1 => Zrk h76 u0 u1)
    have ZQF:= L3 F 161 193 225 Zsk
    have ZRF:= L4 F 165 169 173 181 Ztk
    have ZSF:= L4 F 37 165 169 173 Zuk
    have ZTF:= L4 F 37 165 173 181 Zvk
    have ZUF:= L4 F 36 165 172 180 (fun u0 u1 u2 u3 => Zwk u0 h66 h81 u1 u2 u3 h114)
    have ZVF:= L4 F 36 165 168 180 (fun u0 u1 u2 u3 => Zxk u0 h66 h81 u1 u2 u3 h114)
    have ZWF:= L4 F 39 167 169 175 Zyk
    have ZXF:= L4 F 38 167 174 182 (fun u0 u1 u2 u3 => Zzk u0 h67 h81 u1 u2 u3 h115)
    have ZYF:= L4 F 38 167 168 182 (fun u0 u1 u2 u3 => ZAk u0 h67 h81 u1 u2 u3 h115)
    have ZZF:= L4 F 165 167 169 185 ZBk
    have ZaG:= L4 F 165 167 169 233 ZCk
    have ZbG:= L7 F 40 136 164 169 176 184 232 ZDk
    have ZcG:= L7 F 40 136 166 169 176 184 232 ZEk
    have ZdG:= L7 F 40 136 164 166 169 184 232 ZFk
    have ZeG:= L7 F 40 136 164 166 169 176 184 ZGk
    have ZfG:= L7 F 136 164 166 169 176 184 232 ZHk
    have ZgG:= L4 F 171 173 175 187 ZIk
    have ZhG:= L4 F 43 171 173 175 ZJk
    have ZiG:= L4 F 43 171 173 187 ZKk
    have ZjG:= L4 F 43 171 175 187 ZLk
    have ZkG:= L4 F 165 171 173 189 ZMk
    have ZlG:= L4 F 165 171 173 237 ZNk
    have ZmG:= L4 F 141 171 173 189 ZOk
    have ZnG:= L4 F 171 173 189 237 ZPk
    have ZoG:= L4 F 165 173 189 237 ZQk
    have ZpG:= L4 F 141 165 173 237 ZRk
    have ZqG:= L4 F 141 173 189 237 ZSk
    have ZrG:= L4 F 45 141 173 237 ZTk
    have ZsG:= L7 F 44 140 164 173 176 188 236 ZUk
    have ZtG:= L7 F 44 140 170 173 176 188 236 ZVk
    have ZuG:= L7 F 44 140 164 170 173 176 236 ZWk
    have ZvG:= L7 F 44 140 164 170 173 176 188 ZXk
    have ZwG:= L4 F 167 171 175 191 ZYk
    have ZxG:= L4 F 171 175 191 239 ZZk
    have ZyG:= L4 F 47 171 175 191 Zal
    have ZzG:= L4 F 143 167 175 191 Zbl
    have ZAG:= L4 F 167 175 191 239 Zcl
    have ZBG:= L4 F 47 167 175 191 Zdl
    have ZCG:= L4 F 143 167 175 239 Zel
    have ZDG:= L4 F 143 175 191 239 Zfl
    have ZEG:= L4 F 47 175 191 239 Zgl
    have ZFG:= L7 F 46 142 166 175 176 190 238 Zhl
    have ZGG:= L7 F 46 142 170 175 176 190 238 Zil
    have ZHG:= L7 F 46 142 166 170 175 176 238 Zjl
    have ZIG:= L7 F 46 166 170 175 176 190 238 Zkl
    have ZJG:= L7 F 46 142 166 170 175 176 190 Zll
    have ZKG:= L4 F 175 177 191 193 Zml
    have ZLG:= L3 F 173 175 177 Znl
    have ZMG:= L3 F 169 175 177 Zol
    have ZNG:= L3 F 175 177 193 Zpl
    have ZOG:= L3 F 175 177 241 Zql
    have ZPG:= L3 F 169 173 177 Zrl
    have ZQG:= L3 F 173 177 193 Zsl
    have ZRG:= L3 F 173 177 241 Ztl
    have ZSG:= L3 F 169 177 193 Zul
    have ZTG:= L3 F 169 177 241 Zvl
    have ZUG:= L3 F 177 193 241 Zwl
    have ZVG:= L4 F 50 179 182 186 (fun u0 u1 u2 u3 => Zxl u0 h73 h81 u1 u2 u3 h121)
    have ZWG:= L4 F 50 179 180 182 (fun u0 u1 u2 u3 => Zyl u0 h73 h81 u1 u2 u3 h121)
    have ZXG:= L4 F 179 180 182 186 (fun u0 u1 u2 u3 => Zzl h73 h81 u0 u1 u2 u3 h121)
    have ZYG:= L4 F 165 181 185 245 ZAl
    have ZZG:= L4 F 165 181 189 245 ZBl
    have ZaH:= L7 F 52 148 164 178 181 184 188 ZCl
    have ZbH:= L4 F 181 185 189 193 ZDl
    have ZcH:= L3 F 183 185 247 (fun u0 u1 u2 => ZEl h27 u0 u1 u2)
    have ZdH:= L3 F 151 179 183 (fun u0 u1 u2 => ZFl h27 u0 u1 u2)
    have ZeH:= L3 F 151 183 191 (fun u0 u1 u2 => ZGl h27 u0 u1 u2)
    have ZfH:= L3 F 183 191 247 (fun u0 u1 u2 => ZHl h27 u0 u1 u2)
    have ZgH:= L3 F 151 167 183 (fun u0 u1 u2 => ZIl h27 u0 u1 u2)
    have ZhH:= L3 F 167 183 247 (fun u0 u1 u2 => ZJl h27 u0 u1 u2)
    have ZiH:= L3 F 151 183 247 (fun u0 u1 u2 => ZKl h27 u0 u1 u2)
    have ZjH:= L3 F 181 183 185 (fun u0 u1 u2 => ZLl h76 u0 u1 u2)
    have ZkH:= L3 F 183 185 193 (fun u0 u1 u2 => ZMl h76 u0 u1 u2)
    have ZlH:= L3 F 169 183 185 (fun u0 u1 u2 => ZNl h76 u0 u1 u2)
    have ZmH:= L3 F 183 185 249 (fun u0 u1 u2 => ZOl h76 u0 u1 u2)
    have ZnH:= L3 F 181 185 193 (fun u0 u1 u2 => ZPl h76 u0 u1 u2)
    have ZoH:= L3 F 169 181 185 (fun u0 u1 u2 => ZQl h76 u0 u1 u2)
    have ZpH:= L3 F 169 185 193 (fun u0 u1 u2 => ZRl h76 u0 u1 u2)
    have ZqH:= L4 F 169 185 193 249 ZSl
    have ZrH:= L3 F 185 193 249 (fun u0 u1 u2 => ZTl h76 u0 u1 u2)
    have ZsH:= L3 F 57 185 193 (fun u0 u1 u2 => ZUl u0 h76 u1 u2)
    have ZtH:= L3 F 169 185 249 (fun u0 u1 u2 => ZVl h76 u0 u1 u2)
    have ZuH:= L3 F 57 185 249 (fun u0 u1 u2 => ZWl u0 h76 u1 u2)
    have ZvH:= L3 F 187 189 191 ZXl
    have ZwH:= L3 F 171 187 189 ZYl
    have ZxH:= L3 F 187 189 251 ZZl
    have ZyH:= L3 F 171 187 191 Zam
    have ZzH:= L3 F 187 191 251 Zbm
    have ZAH:= L3 F 171 187 251 Zcm
    have ZBH:= L7 F 58 170 178 187 188 190 250 Zdm
    have ZCH:= L4 F 181 187 189 193 Zem
    have ZDH:= L4 F 173 187 189 193 Zfm
    have ZEH:= L4 F 187 189 193 253 Zgm
    have ZFH:= L4 F 61 187 189 193 Zhm
    have ZGH:= L4 F 173 187 189 253 Zim
    have ZHH:= L4 F 173 181 189 193 Zjm
    have ZIH:= L4 F 157 181 189 193 Zkm
    have ZJH:= L4 F 181 189 193 253 Zlm
    have ZKH:= L4 F 61 181 189 193 Zmm
    have ZLH:= L4 F 157 173 189 193 Znm
    have ZMH:= L4 F 173 189 193 253 Zom
    have ZNH:= L4 F 61 173 189 193 Zpm
    have ZOH:= L4 F 157 189 193 253 Zqm
    have ZPH:= L4 F 61 189 193 253 Zrm
    have ZQH:= L7 F 60 156 172 180 186 189 252 Zsm
    have ZRH:= L7 F 60 156 180 186 189 192 252 Ztm
    have ZSH:= L4 F 175 187 191 193 Zum
    have ZTH:= L4 F 187 191 193 255 Zvm
    have ZUH:= L4 F 175 183 191 193 Zwm
    have ZVH:= L4 F 159 183 191 193 Zxm
    have ZWH:= L4 F 183 191 193 255 Zym
    have ZXH:= L4 F 159 175 191 193 Zzm
    have ZYH:= L4 F 175 191 193 255 ZAm
    have ZZH:= L4 F 63 175 191 193 ZBm
    have ZaI:= L4 F 159 191 193 255 ZCm
    have ZbI:= L4 F 63 159 191 193 ZDm
    have ZcI:= L4 F 63 191 193 255 ZEm
    have ZdI:= L4 F 175 187 191 255 ZFm
    have ZeI:= L4 F 159 175 191 255 ZGm
    have ZfI:= L7 F 62 158 174 182 186 191 254 ZHm
    have ZgI:= L4 F 191 193 255 257 ZIm
    have ZhI:= L4 F 189 191 193 257 ZJm
    have ZiI:= L4 F 65 191 193 257 ZKm
    have ZjI:= L7 F 64 160 176 184 188 193 256 ZLm
    have ZkI:= L7 F 64 160 176 184 190 193 256 ZMm
    have ZlI:= L7 F 64 160 176 188 190 193 256 ZNm
    have ZmI:= L7 F 64 160 184 188 190 193 256 ZOm
    have ZnI:= L7 F 64 176 184 188 190 193 256 ZPm
    have ZoI:= L7 F 64 160 176 184 188 190 193 ZQm
    have ZpI:= L7 F 160 176 184 188 190 193 256 ZRm
    have ZqI:= L5 F 72 136 201 216 232 (fun u0 u1 u2 u3 u4 => ZXm u0 u1 h98 h99 u2 u3 u4)
    have ZrI:= L5 F 72 136 201 208 232 (fun u0 u1 u2 u3 u4 => ZYm u0 u1 h98 h99 u2 u3 u4)
    have ZsI:= L5 F 72 136 201 208 216 (fun u0 u1 u2 u3 u4 => ZZm u0 u1 h98 h99 u2 u3 u4)
    have ZtI:= L5 F 72 201 208 216 232 (fun u0 u1 u2 u3 u4 => Zan u0 h98 h99 u1 u2 u3 u4)
    have ZuI:= L5 F 136 201 208 216 232 (fun u0 u1 u2 u3 u4 => Zbn u0 h98 h99 u1 u2 u3 u4)
    have ZvI:= L5 F 76 140 205 220 236 (fun u0 u1 u2 u3 u4 => Zcn u0 u1 h98 h101 u2 u3 u4)
    have ZwI:= L5 F 76 140 205 208 236 (fun u0 u1 u2 u3 u4 => Zdn u0 u1 h98 h101 u2 u3 u4)
    have ZxI:= L5 F 76 140 205 208 220 (fun u0 u1 u2 u3 u4 => Zen u0 u1 h98 h101 u2 u3 u4)
    have ZyI:= L5 F 76 205 208 220 236 (fun u0 u1 u2 u3 u4 => Zfn u0 h98 h101 u1 u2 u3 u4)
    have ZzI:= L5 F 78 142 207 222 238 (fun u0 u1 u2 u3 u4 => Zgn u0 u1 h99 h101 u2 u3 u4)
    have ZAI:= L5 F 78 142 207 208 238 (fun u0 u1 u2 u3 u4 => Zhn u0 u1 h99 h101 u2 u3 u4)
    have ZBI:= L5 F 78 142 207 208 222 (fun u0 u1 u2 u3 u4 => Zin u0 u1 h99 h101 u2 u3 u4)
    have ZCI:= L5 F 78 207 208 222 238 (fun u0 u1 u2 u3 u4 => Zjn u0 h99 h101 u1 u2 u3 u4)
    have ZDI:= L5 F 142 207 208 222 238 (fun u0 u1 u2 u3 u4 => Zkn u0 h99 h101 u1 u2 u3 u4)
    have ZEI:= L4 F 207 209 239 241 Zln
    have ZFI:= L3 F 205 207 209 Zmn
    have ZGI:= L3 F 201 207 209 Znn
    have ZHI:= L3 F 207 209 225 Zon
    have ZII:= L3 F 207 209 241 Zpn
    have ZJI:= L3 F 201 205 209 Zqn
    have ZKI:= L3 F 205 209 225 Zrn
    have ZLI:= L3 F 205 209 241 Zsn
    have ZMI:= L3 F 201 209 225 Ztn
    have ZNI:= L3 F 201 209 241 Zun
    have ZOI:= L3 F 209 225 241 Zvn
    have ZPI:= L3 F 217 221 245 (fun u0 u1 u2 => Zwn h106 u0 u1 u2)
    have ZQI:= L3 F 149 217 245 (fun u0 u1 u2 => Zxn u0 h106 u1 u2)
    have ZRI:= L3 F 149 221 245 (fun u0 u1 u2 => Zyn u0 h106 u1 u2)
    have ZSI:= L3 F 148 220 244 (fun u0 u1 u2 => Zzn h42 u0 h98 h105 h106 u1 u2)
    have ZTI:= L3 F 148 216 244 (fun u0 u1 u2 => ZAn h42 u0 h98 h105 h106 u1 u2)
    have ZUI:= L3 F 148 216 220 (fun u0 u1 u2 => ZBn h42 u0 h98 h105 h106 u1 u2)
    have ZVI:= L3 F 216 220 244 (fun u0 u1 u2 => ZCn h42 h98 h105 h106 u0 u1 u2)
    have ZWI:= L3 F 221 245 253 (fun u0 u1 u2 => ZDn h106 u0 u1 u2)
    have ZXI:= L4 F 151 215 223 247 ZEn
    have ZYI:= L4 F 87 151 215 223 ZFn
    have ZZI:= L4 F 87 151 215 247 ZGn
    have ZaJ:= L5 F 86 150 215 216 246 (fun u0 u1 u2 u3 u4 => ZHn u0 u1 h99 h105 u2 u3 u4)
    have ZbJ:= L5 F 86 150 215 216 222 (fun u0 u1 u2 u3 u4 => ZIn u0 u1 h99 h105 u2 u3 u4)
    have ZcJ:= L5 F 86 215 216 222 246 (fun u0 u1 u2 u3 u4 => ZJn u0 h99 h105 u1 u2 u3 u4)
    have ZdJ:= L5 F 150 215 216 222 246 (fun u0 u1 u2 u3 u4 => ZKn u0 h99 h105 u1 u2 u3 u4)
    have ZeJ:= L4 F 215 223 247 255 ZLn
    have ZfJ:= L3 F 215 217 225 (fun u0 u1 u2 => ZMn h106 u0 u1 u2)
    have ZgJ:= L2 F 215 217 (fun u0 u1 => ZNn h76 h106 u0 u1)
    have ZhJ:= L3 F 89 215 217 (fun u0 u1 u2 => ZOn u0 h106 u1 u2)
    have ZiJ:= L3 F 215 217 249 (fun u0 u1 u2 => ZPn h76 u0 u1 u2)
    have ZjJ:= L3 F 201 217 225 (fun u0 u1 u2 => ZQn u0 h106 u1 u2)
    have ZkJ:= L2 F 217 225 (fun u0 u1 => ZRn h76 h106 u0 u1)
    have ZlJ:= L3 F 201 217 249 (fun u0 u1 u2 => ZSn u0 h106 u1 u2)
    have ZmJ:= L2 F 201 217 (fun u0 u1 => ZTn h76 u0 h106 u1)
    have ZnJ:= L2 F 217 249 (fun u0 u1 => ZUn h76 h106 u0 u1)
    have ZoJ:= L2 F 89 217 (fun u0 u1 => ZVn u0 h76 h106 u1)
    have ZpJ:= L3 F 201 217 225 (fun u0 u1 u2 => ZWn h76 u0 u1 u2)
    have ZqJ:= L3 F 219 221 223 ZXn
    have ZrJ:= L3 F 219 221 251 ZYn
    have ZsJ:= L3 F 219 223 251 ZZn
    have ZtJ:= L5 F 90 219 220 222 250 (fun u0 u1 u2 u3 u4 => Zao u0 h101 h105 u1 u2 u3 u4)
    have ZuJ:= L3 F 219 221 225 (fun u0 u1 u2 => Zbo h106 u0 u1 u2)
    have ZvJ:= L3 F 205 219 221 (fun u0 u1 u2 => Zco u0 h106 u1 u2)
    have ZwJ:= L3 F 219 221 253 (fun u0 u1 u2 => Zdo h106 u0 u1 u2)
    have ZxJ:= L3 F 205 221 225 (fun u0 u1 u2 => Zeo u0 h106 u1 u2)
    have ZyJ:= L3 F 221 225 253 (fun u0 u1 u2 => Zfo h106 u0 u1 u2)
    have ZzJ:= L3 F 157 221 225 (fun u0 u1 u2 => Zgo u0 h106 u1 u2)
    have ZAJ:= L3 F 93 221 225 (fun u0 u1 u2 => Zho u0 h106 u1 u2)
    have ZBJ:= L3 F 205 221 253 (fun u0 u1 u2 => Zio u0 h106 u1 u2)
    have ZCJ:= L3 F 157 205 221 (fun u0 u1 u2 => Zjo u0 u1 h106 u2)
    have ZDJ:= L3 F 93 205 221 (fun u0 u1 u2 => Zko u0 u1 h106 u2)
    have ZEJ:= L3 F 157 221 253 (fun u0 u1 u2 => Zlo u0 h106 u1 u2)
    have ZFJ:= L3 F 93 221 253 (fun u0 u1 u2 => Zmo u0 h106 u1 u2)
    have ZGJ:= L7 F 92 156 204 218 221 224 252 Zno
    have ZHJ:= L4 F 215 219 223 225 Zoo
    have ZIJ:= L4 F 207 219 223 225 Zpo
    have ZJJ:= L4 F 219 223 225 255 Zqo
    have ZKJ:= L4 F 207 215 223 225 Zro
    have ZLJ:= L4 F 215 223 225 255 Zso
    have ZMJ:= L4 F 159 215 223 225 Zto
    have ZNJ:= L4 F 95 215 223 225 Zuo
    have ZOJ:= L4 F 207 223 225 255 Zvo
    have ZPJ:= L4 F 159 207 223 225 Zwo
    have ZQJ:= L4 F 95 207 223 225 Zxo
    have ZRJ:= L4 F 159 223 225 255 Zyo
    have ZSJ:= L4 F 95 223 225 255 Zzo
    have ZTJ:= L4 F 207 215 219 223 ZAo
    have ZUJ:= L4 F 215 219 223 255 ZBo
    have ZVJ:= L4 F 95 215 219 223 ZCo
    have ZWJ:= L4 F 207 219 223 255 ZDo
    have ZXJ:= L4 F 207 215 223 255 ZEo
    have ZYJ:= L4 F 95 215 223 255 ZFo
    have ZZJ:= L4 F 159 207 223 255 ZGo
    have ZaK:= L4 F 95 207 223 255 ZHo
    have ZbK:= L7 F 94 158 206 218 223 224 254 ZIo
    have ZcK:= L7 F 94 158 214 218 223 224 254 ZJo
    have ZdK:= L4 F 221 223 225 257 ZKo
    have ZeK:= L4 F 97 221 223 225 ZLo
    have ZfK:= L4 F 97 209 221 225 ZMo
    have ZgK:= L4 F 97 221 225 257 ZNo
    have ZhK:= L7 F 96 160 208 216 220 225 256 ZOo
    have ZiK:= L7 F 96 160 208 216 222 225 256 ZPo
    have ZjK:= L7 F 96 160 216 220 222 225 256 ZQo
    have ZkK:= L7 F 96 160 208 216 220 222 225 ZRo
    have ZlK:= L7 F 96 208 216 220 222 225 256 ZSo
    have ZmK:= L7 F 160 208 216 220 222 225 256 ZTo
    have ZnK:= L4 F 201 233 241 249 ZYo
    have ZoK:= L4 F 169 233 241 249 ZZo
    have ZpK:= L4 F 105 233 241 249 Zap
    have ZqK:= L4 F 105 201 233 241 Zbp
    have ZrK:= L4 F 105 169 233 241 Zcp
    have ZsK:= L4 F 169 201 233 249 Zdp
    have ZtK:= L4 F 105 201 233 249 Zep
    have ZuK:= L4 F 105 169 233 249 Zfp
    have ZvK:= L5 F 104 168 200 233 248 (fun u0 u1 u2 u3 u4 => Zgp u0 u1 u2 h114 h115 u3 u4)
    have ZwK:= L5 F 104 168 233 240 248 (fun u0 u1 u2 u3 u4 => Zhp u0 u1 h114 h115 u2 u3 u4)
    have ZxK:= L5 F 104 200 233 240 248 (fun u0 u1 u2 u3 u4 => Zip u0 u1 h114 h115 u2 u3 u4)
    have ZyK:= L4 F 205 237 241 253 Zjp
    have ZzK:= L4 F 173 237 241 253 Zkp
    have ZAK:= L4 F 173 205 237 241 Zlp
    have ZBK:= L4 F 109 205 237 241 Zmp
    have ZCK:= L4 F 109 205 237 253 Znp
    have ZDK:= L4 F 109 173 237 253 Zop
    have ZEK:= L5 F 108 172 204 237 252 (fun u0 u1 u2 u3 u4 => Zpp u0 u1 u2 h114 h117 u3 u4)
    have ZFK:= L5 F 108 172 237 240 252 (fun u0 u1 u2 u3 u4 => Zqp u0 u1 h114 h117 u2 u3 u4)
    have ZGK:= L5 F 108 204 237 240 252 (fun u0 u1 u2 u3 u4 => Zrp u0 u1 h114 h117 u2 u3 u4)
    have ZHK:= L4 F 237 241 253 257 Zsp
    have ZIK:= L4 F 207 239 241 255 Ztp
    have ZJK:= L4 F 175 239 241 255 Zup
    have ZKK:= L4 F 111 239 241 255 Zvp
    have ZLK:= L4 F 175 207 239 241 Zwp
    have ZMK:= L4 F 111 207 239 241 Zxp
    have ZNK:= L4 F 111 175 239 241 Zyp
    have ZOK:= L4 F 175 207 239 255 Zzp
    have ZPK:= L4 F 111 207 239 255 ZAp
    have ZQK:= L4 F 111 175 239 255 ZBp
    have ZRK:= L4 F 111 175 207 239 ZCp
    have ZSK:= L5 F 110 174 206 239 254 (fun u0 u1 u2 u3 u4 => ZDp u0 u1 u2 h115 h117 u3 u4)
    have ZTK:= L5 F 110 174 239 240 254 (fun u0 u1 u2 u3 u4 => ZEp u0 u1 h115 h117 u2 u3 u4)
    have ZUK:= L4 F 239 241 255 257 ZFp
    have ZVK:= L4 F 209 233 239 241 ZGp
    have ZWK:= L4 F 113 233 239 241 ZHp
    have ZXK:= L4 F 113 233 237 241 ZIp
    have ZYK:= L7 F 112 176 208 232 236 241 256 ZJp
    have ZZK:= L7 F 112 176 208 232 238 241 256 ZKp
    have ZaL:= L7 F 112 176 208 236 238 241 256 ZLp
    have ZbL:= L7 F 112 176 208 232 236 238 241 ZMp
    have ZcL:= L7 F 112 176 232 236 238 241 256 ZNp
    have ZdL:= L7 F 112 208 232 236 238 241 256 ZOp
    have ZeL:= L7 F 176 208 232 236 238 241 256 ZPp
    have ZfL:= L3 F 245 249 253 (fun u0 u1 u2 => ZQp h106 u0 u1 u2)
    have ZgL:= L3 F 181 245 249 (fun u0 u1 u2 => ZRp u0 h106 u1 u2)
    have ZhL:= L3 F 117 245 249 (fun u0 u1 u2 => ZSp u0 h106 u1 u2)
    have ZiL:= L3 F 181 245 253 (fun u0 u1 u2 => ZTp u0 h106 u1 u2)
    have ZjL:= L3 F 117 245 253 (fun u0 u1 u2 => ZUp u0 h106 u1 u2)
    have ZkL:= L3 F 117 181 245 (fun u0 u1 u2 => ZVp u0 u1 h106 u2)
    have ZlL:= L5 F 116 180 245 248 252 (fun u0 u1 u2 u3 u4 => ZWp u0 u1 h114 h121 u2 u3 u4)
    have ZmL:= L4 F 215 247 249 255 ZXp
    have ZnL:= L4 F 183 247 249 255 ZYp
    have ZoL:= L4 F 119 247 249 255 ZZp
    have ZpL:= L4 F 183 215 247 249 Zaq
    have ZqL:= L4 F 119 215 247 249 Zbq
    have ZrL:= L4 F 183 215 247 255 Zcq
    have ZsL:= L4 F 119 215 247 255 Zdq
    have ZtL:= L5 F 118 182 214 247 254 (fun u0 u1 u2 u3 u4 => Zeq u0 u1 u2 h115 h121 u3 u4)
    have ZuL:= L5 F 118 182 214 247 248 (fun u0 u1 u2 u3 u4 => Zfq u0 u1 u2 h115 h121 u3 u4)
    have ZvL:= L5 F 118 182 247 248 254 (fun u0 u1 u2 u3 u4 => Zgq u0 u1 h115 h121 u2 u3 u4)
    have ZwL:= L4 F 245 247 249 257 Zhq
    have ZxL:= L4 F 233 245 247 249 Ziq
    have ZyL:= L4 F 233 247 249 257 Zjq
    have ZzL:= L4 F 121 233 247 249 Zkq
    have ZAL:= L4 F 233 245 249 257 Zlq
    have ZBL:= L4 F 121 245 249 257 Zmq
    have ZCL:= L4 F 185 233 245 249 Znq
    have ZDL:= L4 F 121 233 245 249 Zoq
    have ZEL:= L7 F 120 184 216 232 244 249 256 Zpq
    have ZFL:= L7 F 120 184 216 232 246 249 256 Zqq
    have ZGL:= L7 F 120 184 216 232 244 246 249 Zrq
    have ZHL:= L7 F 120 184 216 244 246 249 256 Zsq
    have ZIL:= L7 F 120 184 232 244 246 249 256 Ztq
    have ZJL:= L7 F 120 216 232 244 246 249 256 Zuq
    have ZKL:= L7 F 184 216 232 244 246 249 256 Zvq
    have ZLL:= L4 F 219 251 253 255 Zwq
    have ZML:= L4 F 187 251 253 255 Zxq
    have ZNL:= L4 F 123 219 251 253 Zyq
    have ZOL:= L4 F 123 219 251 255 Zzq
    have ZPL:= L4 F 123 187 251 255 ZAq
    have ZQL:= L5 F 122 186 251 252 254 (fun u0 u1 u2 u3 u4 => ZBq u0 u1 h117 h121 u2 u3 u4)
    have ZRL:= L4 F 245 251 253 257 ZCq
    have ZSL:= L4 F 221 251 253 257 ZDq
    have ZTL:= L4 F 189 245 251 253 ZEq
    have ZUL:= L4 F 189 221 251 253 ZFq
    have ZVL:= L4 F 221 237 253 257 ZGq
    have ZWL:= L4 F 125 221 253 257 ZHq
    have ZXL:= L4 F 189 237 245 253 ZIq
    have ZYL:= L4 F 125 221 245 253 ZJq
    have ZZL:= L4 F 125 189 245 253 ZKq
    have ZaM:= L4 F 189 221 237 253 ZLq
    have ZbM:= L7 F 124 188 220 236 250 253 256 ZMq
    have ZcM:= L7 F 124 188 236 244 250 253 256 ZNq
    have ZdM:= L4 F 223 247 251 255 ZOq
    have ZeM:= L4 F 191 247 251 255 ZPq
    have ZfM:= L4 F 127 247 251 255 ZQq
    have ZgM:= L4 F 223 239 247 255 ZRq
    have ZhM:= L4 F 191 239 247 255 ZSq
    have ZiM:= L4 F 191 223 247 255 ZTq
    have ZjM:= L4 F 127 223 247 255 ZUq
    have ZkM:= L4 F 191 223 239 255 ZVq
    have ZlM:= L4 F 127 223 239 255 ZWq
    have ZmM:= L7 F 126 190 222 238 246 255 256 ZXq
    have ZnM:= L7 F 126 190 222 238 250 255 256 ZYq
    have ZoM:= L7 F 126 190 222 246 250 255 256 ZZq
    have ZpM:= L7 F 126 190 238 246 250 255 256 Zar
    have ZqM:= L4 F 249 253 255 257 Zbr
    have ZrM:= L4 F 241 253 255 257 Zcr
    have ZsM:= L4 F 225 253 255 257 Zdr
    have ZtM:= L4 F 193 253 255 257 Zer
    have ZuM:= L4 F 241 249 255 257 Zfr
    have ZvM:= L4 F 225 249 255 257 Zgr
    have ZwM:= L4 F 193 249 255 257 Zhr
    have ZxM:= L4 F 225 241 255 257 Zir
    have ZyM:= L4 F 193 241 255 257 Zjr
    have ZzM:= L4 F 193 225 255 257 Zkr
    have ZAM:= L4 F 241 249 253 257 Zlr
    have ZBM:= L4 F 193 249 253 257 Zmr
    have ZCM:= L4 F 225 241 253 257 Znr
    have ZDM:= L4 F 193 241 253 257 Zor
    have ZEM:= L4 F 129 241 253 257 Zpr
    have ZFM:= L4 F 193 225 253 257 Zqr
    have ZGM:= L4 F 225 241 249 257 Zrr
    have ZHM:= L4 F 193 241 249 257 Zsr
    have ZIM:= L4 F 129 241 249 257 Ztr
    have ZJM:= L4 F 193 225 249 257 Zur
    have ZKM:= L4 F 129 225 249 257 Zvr
    have ZLM:= L4 F 193 225 241 257 Zwr
    have ZMM:= L4 F 129 193 241 257 Zxr
    have ZNM:= L7 F 128 224 240 248 252 254 257 Zyr
    have ZOM:= (show Holds F (2^404 ||| (2^406 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^456 ||| (2^460 ||| (2^462 ||| (2^470 ||| (2^472 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^488 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 422 (fun u2 => grow (f:=F) 424 (fun u3 => grow (f:=F) 426 (fun u4 => grow (f:=F) 428 (fun u5 => grow (f:=F) 430 (fun u6 => grow (f:=F) 434 (fun u7 => grow (f:=F) 436 (fun u8 => grow (f:=F) 438 (fun u9 => grow (f:=F) 440 (fun u10 => grow (f:=F) 444 (fun u11 => grow (f:=F) 446 (fun u12 => grow (f:=F) 448 (fun u13 => grow (f:=F) 456 (fun u14 => grow (f:=F) 460 (fun u15 => grow (f:=F) 462 (fun u16 => grow (f:=F) 470 (fun u17 => grow (f:=F) 472 (fun u18 => grow (f:=F) 476 (fun u19 => grow (f:=F) 478 (fun u20 => grow (f:=F) 480 (fun u21 => grow (f:=F) 488 (fun u22 => grow (f:=F) 492 (fun u23 => grow (f:=F) 494 (fun u24 => grow (f:=F) 496 (fun u25 => grow (f:=F) 500 (fun u26 => grow (f:=F) 502 (fun u27 => grow (f:=F) 504 (fun u28 => grow (f:=F) 506 (fun u29 => grow (f:=F) 508 (fun u30 => grow (f:=F) 510 (fun u31 => grow (f:=F) 512 (fun u32 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 => Zzr u0 u1 h204 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 h226 h227 u14 h229 u15 u16 h233 h234 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32)))))))))))))))))))))))))))))))))))
    have ZPM:= (show Holds F (2^404 ||| (2^406 ||| (2^420 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^456 ||| (2^460 ||| (2^462 ||| (2^470 ||| (2^472 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^488 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 420 (fun u2 => grow (f:=F) 424 (fun u3 => grow (f:=F) 426 (fun u4 => grow (f:=F) 428 (fun u5 => grow (f:=F) 430 (fun u6 => grow (f:=F) 434 (fun u7 => grow (f:=F) 436 (fun u8 => grow (f:=F) 438 (fun u9 => grow (f:=F) 440 (fun u10 => grow (f:=F) 444 (fun u11 => grow (f:=F) 446 (fun u12 => grow (f:=F) 448 (fun u13 => grow (f:=F) 456 (fun u14 => grow (f:=F) 460 (fun u15 => grow (f:=F) 462 (fun u16 => grow (f:=F) 470 (fun u17 => grow (f:=F) 472 (fun u18 => grow (f:=F) 476 (fun u19 => grow (f:=F) 478 (fun u20 => grow (f:=F) 480 (fun u21 => grow (f:=F) 488 (fun u22 => grow (f:=F) 492 (fun u23 => grow (f:=F) 494 (fun u24 => grow (f:=F) 496 (fun u25 => grow (f:=F) 500 (fun u26 => grow (f:=F) 502 (fun u27 => grow (f:=F) 504 (fun u28 => grow (f:=F) 506 (fun u29 => grow (f:=F) 508 (fun u30 => grow (f:=F) 510 (fun u31 => grow (f:=F) 512 (fun u32 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 => ZAr u0 u1 h204 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 h226 h227 u14 h229 u15 u16 h233 h234 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32)))))))))))))))))))))))))))))))))))
    have ZQM:= (show Holds F (2^404 ||| (2^406 ||| (2^420 ||| (2^422 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^456 ||| (2^460 ||| (2^462 ||| (2^470 ||| (2^472 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^488 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 420 (fun u2 => grow (f:=F) 422 (fun u3 => grow (f:=F) 426 (fun u4 => grow (f:=F) 428 (fun u5 => grow (f:=F) 430 (fun u6 => grow (f:=F) 434 (fun u7 => grow (f:=F) 436 (fun u8 => grow (f:=F) 438 (fun u9 => grow (f:=F) 440 (fun u10 => grow (f:=F) 444 (fun u11 => grow (f:=F) 446 (fun u12 => grow (f:=F) 448 (fun u13 => grow (f:=F) 456 (fun u14 => grow (f:=F) 460 (fun u15 => grow (f:=F) 462 (fun u16 => grow (f:=F) 470 (fun u17 => grow (f:=F) 472 (fun u18 => grow (f:=F) 476 (fun u19 => grow (f:=F) 478 (fun u20 => grow (f:=F) 480 (fun u21 => grow (f:=F) 488 (fun u22 => grow (f:=F) 492 (fun u23 => grow (f:=F) 494 (fun u24 => grow (f:=F) 496 (fun u25 => grow (f:=F) 500 (fun u26 => grow (f:=F) 502 (fun u27 => grow (f:=F) 504 (fun u28 => grow (f:=F) 506 (fun u29 => grow (f:=F) 508 (fun u30 => grow (f:=F) 510 (fun u31 => grow (f:=F) 512 (fun u32 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 => ZBr u0 u1 h204 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 h226 h227 u14 h229 u15 u16 h233 h234 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32)))))))))))))))))))))))))))))))))))
    have ZRM:= (show Holds F (2^404 ||| (2^406 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^456 ||| (2^460 ||| (2^462 ||| (2^470 ||| (2^472 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^488 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 420 (fun u2 => grow (f:=F) 422 (fun u3 => grow (f:=F) 424 (fun u4 => grow (f:=F) 426 (fun u5 => grow (f:=F) 430 (fun u6 => grow (f:=F) 434 (fun u7 => grow (f:=F) 436 (fun u8 => grow (f:=F) 438 (fun u9 => grow (f:=F) 440 (fun u10 => grow (f:=F) 444 (fun u11 => grow (f:=F) 446 (fun u12 => grow (f:=F) 448 (fun u13 => grow (f:=F) 456 (fun u14 => grow (f:=F) 460 (fun u15 => grow (f:=F) 462 (fun u16 => grow (f:=F) 470 (fun u17 => grow (f:=F) 472 (fun u18 => grow (f:=F) 476 (fun u19 => grow (f:=F) 478 (fun u20 => grow (f:=F) 480 (fun u21 => grow (f:=F) 488 (fun u22 => grow (f:=F) 492 (fun u23 => grow (f:=F) 494 (fun u24 => grow (f:=F) 496 (fun u25 => grow (f:=F) 500 (fun u26 => grow (f:=F) 502 (fun u27 => grow (f:=F) 504 (fun u28 => grow (f:=F) 506 (fun u29 => grow (f:=F) 508 (fun u30 => grow (f:=F) 510 (fun u31 => grow (f:=F) 512 (fun u32 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 => ZCr u0 u1 h204 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 h226 h227 u14 h229 u15 u16 h233 h234 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32)))))))))))))))))))))))))))))))))))
    have ZSM:= (show Holds F (2^404 ||| (2^406 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^460 ||| (2^462 ||| (2^470 ||| (2^472 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^488 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 420 (fun u2 => grow (f:=F) 422 (fun u3 => grow (f:=F) 424 (fun u4 => grow (f:=F) 426 (fun u5 => grow (f:=F) 428 (fun u6 => grow (f:=F) 430 (fun u7 => grow (f:=F) 434 (fun u8 => grow (f:=F) 436 (fun u9 => grow (f:=F) 438 (fun u10 => grow (f:=F) 440 (fun u11 => grow (f:=F) 444 (fun u12 => grow (f:=F) 446 (fun u13 => grow (f:=F) 448 (fun u14 => grow (f:=F) 460 (fun u15 => grow (f:=F) 462 (fun u16 => grow (f:=F) 470 (fun u17 => grow (f:=F) 472 (fun u18 => grow (f:=F) 476 (fun u19 => grow (f:=F) 478 (fun u20 => grow (f:=F) 480 (fun u21 => grow (f:=F) 488 (fun u22 => grow (f:=F) 492 (fun u23 => grow (f:=F) 494 (fun u24 => grow (f:=F) 496 (fun u25 => grow (f:=F) 500 (fun u26 => grow (f:=F) 502 (fun u27 => grow (f:=F) 504 (fun u28 => grow (f:=F) 506 (fun u29 => grow (f:=F) 508 (fun u30 => grow (f:=F) 510 (fun u31 => grow (f:=F) 512 (fun u32 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 => ZDr u0 u1 h204 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 h226 h227 h229 u15 u16 h233 h234 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32)))))))))))))))))))))))))))))))))))
    have ZTM:= (show Holds F (2^404 ||| (2^406 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^456 ||| (2^462 ||| (2^470 ||| (2^472 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^488 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 420 (fun u2 => grow (f:=F) 422 (fun u3 => grow (f:=F) 424 (fun u4 => grow (f:=F) 426 (fun u5 => grow (f:=F) 428 (fun u6 => grow (f:=F) 430 (fun u7 => grow (f:=F) 434 (fun u8 => grow (f:=F) 436 (fun u9 => grow (f:=F) 438 (fun u10 => grow (f:=F) 440 (fun u11 => grow (f:=F) 444 (fun u12 => grow (f:=F) 446 (fun u13 => grow (f:=F) 448 (fun u14 => grow (f:=F) 456 (fun u15 => grow (f:=F) 462 (fun u16 => grow (f:=F) 470 (fun u17 => grow (f:=F) 472 (fun u18 => grow (f:=F) 476 (fun u19 => grow (f:=F) 478 (fun u20 => grow (f:=F) 480 (fun u21 => grow (f:=F) 488 (fun u22 => grow (f:=F) 492 (fun u23 => grow (f:=F) 494 (fun u24 => grow (f:=F) 496 (fun u25 => grow (f:=F) 500 (fun u26 => grow (f:=F) 502 (fun u27 => grow (f:=F) 504 (fun u28 => grow (f:=F) 506 (fun u29 => grow (f:=F) 508 (fun u30 => grow (f:=F) 510 (fun u31 => grow (f:=F) 512 (fun u32 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 => ZEr u0 u1 h204 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 h226 h227 u15 h229 u16 h233 h234 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32)))))))))))))))))))))))))))))))))))
    have ZUM:= (show Holds F (2^404 ||| (2^406 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^456 ||| (2^460 ||| (2^470 ||| (2^472 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^488 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 420 (fun u2 => grow (f:=F) 422 (fun u3 => grow (f:=F) 424 (fun u4 => grow (f:=F) 426 (fun u5 => grow (f:=F) 428 (fun u6 => grow (f:=F) 430 (fun u7 => grow (f:=F) 434 (fun u8 => grow (f:=F) 436 (fun u9 => grow (f:=F) 438 (fun u10 => grow (f:=F) 440 (fun u11 => grow (f:=F) 444 (fun u12 => grow (f:=F) 446 (fun u13 => grow (f:=F) 448 (fun u14 => grow (f:=F) 456 (fun u15 => grow (f:=F) 460 (fun u16 => grow (f:=F) 470 (fun u17 => grow (f:=F) 472 (fun u18 => grow (f:=F) 476 (fun u19 => grow (f:=F) 478 (fun u20 => grow (f:=F) 480 (fun u21 => grow (f:=F) 488 (fun u22 => grow (f:=F) 492 (fun u23 => grow (f:=F) 494 (fun u24 => grow (f:=F) 496 (fun u25 => grow (f:=F) 500 (fun u26 => grow (f:=F) 502 (fun u27 => grow (f:=F) 504 (fun u28 => grow (f:=F) 506 (fun u29 => grow (f:=F) 508 (fun u30 => grow (f:=F) 510 (fun u31 => grow (f:=F) 512 (fun u32 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 => ZFr u0 u1 h204 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 h226 h227 u15 h229 u16 h233 h234 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32)))))))))))))))))))))))))))))))))))
    have ZVM:= (show Holds F (2^404 ||| (2^406 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^456 ||| (2^460 ||| (2^462 ||| (2^472 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^488 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 420 (fun u2 => grow (f:=F) 422 (fun u3 => grow (f:=F) 424 (fun u4 => grow (f:=F) 426 (fun u5 => grow (f:=F) 428 (fun u6 => grow (f:=F) 430 (fun u7 => grow (f:=F) 434 (fun u8 => grow (f:=F) 436 (fun u9 => grow (f:=F) 438 (fun u10 => grow (f:=F) 440 (fun u11 => grow (f:=F) 444 (fun u12 => grow (f:=F) 446 (fun u13 => grow (f:=F) 448 (fun u14 => grow (f:=F) 456 (fun u15 => grow (f:=F) 460 (fun u16 => grow (f:=F) 462 (fun u17 => grow (f:=F) 472 (fun u18 => grow (f:=F) 476 (fun u19 => grow (f:=F) 478 (fun u20 => grow (f:=F) 480 (fun u21 => grow (f:=F) 488 (fun u22 => grow (f:=F) 492 (fun u23 => grow (f:=F) 494 (fun u24 => grow (f:=F) 496 (fun u25 => grow (f:=F) 500 (fun u26 => grow (f:=F) 502 (fun u27 => grow (f:=F) 504 (fun u28 => grow (f:=F) 506 (fun u29 => grow (f:=F) 508 (fun u30 => grow (f:=F) 510 (fun u31 => grow (f:=F) 512 (fun u32 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 => ZGr u0 u1 h204 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 h226 h227 u15 h229 u16 u17 h233 h234 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32)))))))))))))))))))))))))))))))))))
    have ZWM:= (show Holds F (2^404 ||| (2^406 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^456 ||| (2^460 ||| (2^462 ||| (2^470 ||| (2^472 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^488 ||| (2^492 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 420 (fun u2 => grow (f:=F) 422 (fun u3 => grow (f:=F) 424 (fun u4 => grow (f:=F) 426 (fun u5 => grow (f:=F) 428 (fun u6 => grow (f:=F) 430 (fun u7 => grow (f:=F) 434 (fun u8 => grow (f:=F) 436 (fun u9 => grow (f:=F) 438 (fun u10 => grow (f:=F) 440 (fun u11 => grow (f:=F) 444 (fun u12 => grow (f:=F) 446 (fun u13 => grow (f:=F) 448 (fun u14 => grow (f:=F) 456 (fun u15 => grow (f:=F) 460 (fun u16 => grow (f:=F) 462 (fun u17 => grow (f:=F) 470 (fun u18 => grow (f:=F) 472 (fun u19 => grow (f:=F) 476 (fun u20 => grow (f:=F) 478 (fun u21 => grow (f:=F) 480 (fun u22 => grow (f:=F) 488 (fun u23 => grow (f:=F) 492 (fun u24 => grow (f:=F) 496 (fun u25 => grow (f:=F) 500 (fun u26 => grow (f:=F) 502 (fun u27 => grow (f:=F) 504 (fun u28 => grow (f:=F) 506 (fun u29 => grow (f:=F) 508 (fun u30 => grow (f:=F) 510 (fun u31 => grow (f:=F) 512 (fun u32 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 => ZHr u0 u1 h204 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 h226 h227 u15 h229 u16 u17 h233 h234 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32)))))))))))))))))))))))))))))))))))
    have ZXM:= L2 F 20 405 ZIr
    have ZYM:= L2 F 148 405 ZJr
    have ZZM:= L2 F 22 407 ZKr
    have ZaN:= L2 F 150 407 ZLr
    have ZbN:= L2 F 36 421 ZNr
    have ZcN:= L2 F 164 421 ZOr
    have ZdN:= L2 F 38 423 ZPr
    have ZeN:= L2 F 166 423 ZQr
    have ZfN:= L2 F 40 425 ZRr
    have ZgN:= L2 F 168 425 ZSr
    have ZhN:= L2 F 42 427 ZTr
    have ZiN:= L2 F 170 427 ZUr
    have ZjN:= L2 F 44 429 ZVr
    have ZkN:= L2 F 46 431 ZWr
    have ZlN:= L2 F 50 435 ZXr
    have ZmN:= L2 F 178 435 ZYr
    have ZnN:= L2 F 180 437 ZZr
    have ZoN:= L2 F 182 439 Zas
    have ZpN:= L2 F 56 441 Zbs
    have ZqN:= L2 F 184 441 Zcs
    have ZrN:= L2 F 60 445 Zds
    have ZsN:= L2 F 188 445 Zes
    have ZtN:= L2 F 62 447 Zfs
    have ZuN:= L2 F 190 447 Zgs
    have ZvN:= L2 F 64 449 Zhs
    have ZwN:= L2 F 192 449 Zis
    have ZxN:= L2 F 200 457 Zls
    have ZyN:= L2 F 76 461 Zns
    have ZzN:= L2 F 204 461 Zos
    have ZAN:= L2 F 78 463 Zps
    have ZBN:= L2 F 206 463 Zqs
    have ZCN:= L2 F 86 471 Zts
    have ZDN:= L2 F 214 471 Zus
    have ZEN:= L2 F 88 473 Zvs
    have ZFN:= L2 F 216 473 Zws
    have ZGN:= L2 F 92 477 Zxs
    have ZHN:= L2 F 220 477 Zys
    have ZIN:= L2 F 94 479 Zzs
    have ZJN:= L2 F 222 479 ZAs
    have ZKN:= L2 F 224 481 ZBs
    have ZLN:= L2 F 104 489 ZCs
    have ZMN:= L2 F 232 489 ZDs
    have ZNN:= L2 F 108 493 ZEs
    have ZON:= L2 F 236 493 ZFs
    have ZPN:= L2 F 110 495 ZGs
    have ZQN:= L2 F 238 495 ZHs
    have ZRN:= L2 F 112 497 ZIs
    have ZSN:= L2 F 240 497 ZJs
    have ZTN:= L2 F 116 501 ZKs
    have ZUN:= L2 F 244 501 ZLs
    have ZVN:= L2 F 118 503 ZMs
    have ZWN:= L2 F 246 503 ZNs
    have ZXN:= L2 F 120 505 ZOs
    have ZYN:= L2 F 248 505 ZPs
    have ZZN:= L2 F 122 507 ZQs
    have ZaO:= L2 F 250 507 ZRs
    have ZbO:= L2 F 124 509 ZSs
    have ZcO:= L2 F 252 509 ZTs
    have ZdO:= L2 F 254 511 ZUs
    have ZeO:= L2 F 128 513 ZVs
    have ZfO:= L6 F 37 65 97 165 193 225 ZWs
    have ZgO:= L6 F 37 97 113 165 225 241 ZXs
    have ZhO:= L6 F 39 65 113 167 193 241 ZYs
    have ZiO:= L6 F 41 65 97 169 193 225 ZZs
    have ZjO:= L6 F 47 65 97 175 193 225 Zat
    have ZkO:= L5 F 65 97 183 193 225 (fun u0 u1 u2 u3 u4 => Zbt h27 u0 u1 u2 u3 u4)
    have ZlO:= L5 F 65 113 183 193 241 (fun u0 u1 u2 u3 u4 => Zct h27 u0 u1 u2 u3 u4)
    have ZmO:= L5 F 65 121 183 193 249 (fun u0 u1 u2 u3 u4 => Zdt h27 u0 u1 u2 u3 u4)
    have ZnO:= L6 F 63 97 113 191 225 241 Zet
    have ZoO:= L6 F 65 73 97 193 201 225 Zft
    have ZpO:= L6 F 65 77 97 193 205 225 Zgt
    have ZqO:= L6 F 65 87 97 193 215 225 Zht
    have ZrO:= L6 F 65 97 111 193 225 239 Zit
    have ZsO:= L6 F 65 97 113 193 225 241 Zjt
    have ZtO:= L6 F 65 97 119 193 225 247 Zkt
    have ZuO:= L6 F 65 97 121 193 225 249 Zlt
    have ZvO:= L6 F 65 97 123 193 225 251 Zmt
    have ZwO:= L6 F 65 97 127 193 225 255 Znt
    have ZxO:= L6 F 65 111 113 193 239 241 Zot
    have ZyO:= L6 F 65 113 121 193 241 249 Zpt
    have ZzO:= L6 F 65 119 121 193 247 249 Zqt
    have ZAO:= L6 F 73 77 97 201 205 225 Zrt
    have ZBO:= L6 F 73 97 125 201 225 253 Zst
    have ZCO:= L6 F 73 97 127 201 225 255 Ztt
    have ZDO:= L6 F 77 97 113 205 225 241 Zut
    have ZEO:= L6 F 79 97 121 207 225 249 Zvt
    have ZFO:= L6 F 97 113 119 225 241 247 Zwt
    have ZGO:= L6 F 97 113 121 225 241 249 Zxt
    have Zaa:= L2 F 40 168 (fun u0 u1 => ZFt u0 u1 h97)
    have ZHO:= L4 F 40 72 168 200 ZGt
    have ZIO:= L4 F 40 120 168 248 ZHt
    have ZJO:= L2 F 44 172 (fun u0 u1 => ZIt u0 u1 h97)
    have ZKO:= L4 F 44 76 172 204 ZJt
    have ZLO:= L4 F 44 112 172 240 ZKt
    have ZMO:= L2 F 46 174 (fun u0 u1 => ZLt u0 u1 h97)
    have ZNO:= L2 F 52 180 (fun u0 u1 => ZMt u0 u1 h97)
    have ZOO:= L2 F 64 192 (fun u0 u1 => ZNt u0 u1 h97)
    have ZPO:= L2 F 72 200 (fun u0 u1 => ZOt u0 h97 u1)
    have ZQO:= L2 F 76 204 (fun u0 u1 => ZPt u0 h97 u1)
    have ZRO:= L2 F 78 206 (fun u0 u1 => ZQt u0 h97 u1)
    have ZSO:= L2 F 86 214 (fun u0 u1 => ZRt u0 h97 u1)
    have ZTO:= L2 F 96 224 (fun u0 u1 => ZSt u0 h97 u1)
    have ZUO:= L2 F 112 240 (fun u0 u1 => ZTt u0 h97 u1)
    have ZVO:= L2 F 120 248 (fun u0 u1 => ZUt u0 h97 u1)
    have ZWO:= L2 F 124 252 (fun u0 u1 => ZVt u0 h97 u1)
    have ZXO:= L2 F 126 254 (fun u0 u1 => ZWt u0 h97 u1)
    have ZYO:= L4 F 72 120 200 248 ZXt
    have ZZO:= L4 F 76 112 204 240 ZYt
    have ZaP:= L4 F 76 124 204 252 ZZt
    have ZbP:= L4 F 78 126 206 254 Zau
    have ZcP:= L2 F 4 516 (fun u0 u1 => Zbu u0 h66 u1)
    have ZdP:= L2 F 517 1322 Zcu
    have ZeP:= L2 F 6 518 (fun u0 u1 => Zdu u0 h67 u1)
    have ZfP:= L2 F 1323 1342 Zeu
    have ZgP:= L2 F 519 1342 Zfu
    have ZhP:= L2 F 1343 1364 (fun u0 u1 => Zhu h261 u0 u1)
    have ZiP:= L2 F 1365 1384 Ziu
    have ZjP:= L2 F 1385 1406 (fun u0 u1 => Zku h265 u0 u1)
    have ZkP:= L2 F 1407 1426 Zlu
    have ZlP:= L3 F 28 156 540 Zmu
    have ZmP:= L2 F 1427 1446 Znu
    have ZnP:= L3 F 541 1427 1448 Zou
    have ZoP:= L3 F 30 158 542 Zpu
    have ZpP:= L2 F 1447 1466 Zqu
    have ZqP:= L2 F 1449 1468 Zru
    have ZrP:= L3 F 543 1447 1468 Zsu
    have ZsP:= L3 F 543 1449 1470 Ztu
    have ZtP:= L2 F 1467 1488 (fun u0 u1 => Zvu h273 u0 u1)
    have ZuP:= L2 F 1469 1490 (fun u0 u1 => Zwu h273 u0 u1)
    have ZvP:= L2 F 1471 1492 (fun u0 u1 => Zxu h273 u0 u1)
    have ZwP:= L2 F 1489 1508 Zyu
    have ZxP:= L2 F 1491 1510 Zzu
    have ZyP:= L2 F 1493 1512 ZAu
    have ZzP:= L2 F 1509 1528 ZBu
    have ZAP:= L2 F 1511 1530 ZCu
    have ZBP:= L2 F 1513 1532 ZDu
    have ZCP:= L2 F 1529 1548 ZEu
    have ZDP:= L2 F 1531 1550 ZFu
    have ZEP:= L2 F 1533 1552 ZGu
    have ZFP:= L2 F 1549 1568 ZHu
    have ZGP:= L2 F 1551 1570 ZIu
    have ZHP:= L2 F 1553 1572 ZJu
    have ZIP:= L2 F 1569 1588 ZKu
    have ZJP:= L2 F 1571 1590 ZLu
    have ZKP:= L2 F 1573 1592 ZMu
    have ZLP:= L3 F 58 186 570 ZNu
    have ZMP:= L2 F 1591 1610 ZOu
    have ZNP:= L3 F 571 1589 1610 ZPu
    have ZOP:= L3 F 571 1593 1614 ZQu
    have ZPP:= L2 F 1611 1630 ZRu
    have ZQP:= L2 F 1615 1634 ZSu
    have ZRP:= L2 F 1631 1650 ZTu
    have ZSP:= L2 F 1635 1654 ZUu
    have ZTP:= L2 F 1651 1670 ZVu
    have ZUP:= L2 F 1655 1674 ZWu
    have ZVP:= L2 F 1671 1690 ZXu
    have ZWP:= L2 F 1675 1694 ZYu
    have ZXP:= L2 F 1691 1710 ZZu
    have ZYP:= L2 F 1695 1714 Zav
    have ZZP:= L2 F 1711 1730 Zbv
    have ZaQ:= L2 F 1715 1734 Zcv
    have ZbQ:= L2 F 1731 1750 Zdv
    have ZcQ:= L2 F 1735 1754 Zev
    have ZdQ:= L3 F 90 218 602 Zfv
    have ZeQ:= L3 F 603 1751 1772 Zgv
    have ZfQ:= L2 F 1755 1774 Zhv
    have ZgQ:= L2 F 1773 1792 Ziv
    have ZhQ:= L2 F 1775 1794 Zjv
    have ZiQ:= L2 F 100 612 (fun u0 u1 => Zkv u0 h114 u1)
    have ZjQ:= L3 F 613 1793 1814 Zlv
    have ZkQ:= L3 F 613 1795 1816 Zmv
    have ZlQ:= L2 F 102 614 (fun u0 u1 => Znv u0 h115 u1)
    have ZmQ:= L2 F 1817 1836 Zov
    have ZnQ:= L3 F 615 1815 1836 Zpv
    have ZoQ:= L2 F 106 618 (fun u0 u1 => Zqv u0 h117 u1)
    have ZpQ:= L3 F 619 1837 1858 Zrv
    have ZqQ:= L2 F 1859 1878 Zsv
    have ZrQ:= L2 F 114 626 (fun u0 u1 => Ztv u0 h121 u1)
    have ZsQ:= L2 F 627 1879 (fun u0 u1 => Zuv u0 u1 h950)
    have ZtQ:= R ZwI ZGE 70
    have ZuQ:= R ZsI ZDE 68
    have ZvQ:= R ZPO (R ZuQ ZJI 104) 100
    have ZwQ:= R (R ZvQ ZUz 108) ZTz 36
    have ZxQ:= R (R ZSC ZAC 58) ZSx 28
    have ZyQ:= R (R ZJw ZpK 52) ZoK 84
    have ZzQ:= R ZcC ZqC 184
    have ZAQ:= R (R ZMw Ztw 18) ZAw 19
    have ZBQ:= R ZRD ZcE 191
    have ZCQ:= R ZEA ZBQ 176
    have ZDQ:= R (R ZbC ZBz 40) ZIB 55
    have ZEQ:= R ZAF ZMJ 79
    have ZFQ:= R (R ZqF ZoH 92) ZcF 74
    have ZGQ:= R (R ZZK ZoK 116) ZGM 128
    have ZHQ:= R (R (R ZrF ZlH 92) ZCE 68) ZiF 75
    have ZIQ:= R ZhK ZyJ 110
    have ZJQ:= R ZUI (R ZVI ZfF 122) 74
    have ZKQ:= R (R ZrF ZiF 75) ZkH 92
    have ZLQ:= R ZwD ZdA 46
    have ZMQ:= R ZTA ZUA 177
    have ZNQ:= R (R ZIw ZFv 4) Zuw 18
    have ZOQ:= R ZZK (R ZbL ZHK 118) 128
    have ZPQ:= R ZbL (R ZYK ZUK 128) 119
    have ZQQ:= R ZBH Zjw 29
    have ZRQ:= R (R ZqF ZnH 92) ZcF 74
    have ZSQ:= R ZvF (R ZrF ZeF 108) 74
    have ZTQ:= R (R ZrF ZpJ 108) ZPF 80
    have ZUQ:= R (R ZcG ZoK 116) ZTG 88
    have ZVQ:= R (R ZSO Zew 43) ZjF 107
    have ZWQ:= R (R ZjI ZDM 128) ZUG 88
    have ZXQ:= R (R ZMO ZWF 87) ZEw 23
    have ZYQ:= R ZTC ZhD 188
    have ZZQ:= R ZIQ ZFM 128
    have ZaR:= R (R ZSQ ZOF 80) ZpH 92
    have ZbR:= R ZjI (R ZoI ZgI 95) 128
    have ZcR:= R (R ZEL ZAM 128) ZnK 116
    have ZdR:= R ZAF ZaI 79
    have ZeR:= R ZdR ZTH 93
    have ZfR:= R ZpI ZeR 95
    have ZgR:= R (R ZIQ ZCM 128) ZOI 104
    have ZhR:= R ZjI (R ZkI (R ZdR ZEH 93) 95) 94
    have ZiR:= R (R ZTC ZIC 59) ZPx 28
    have ZjR:= R (R (R (R ZLO (R ZZO ZCB 38) 22) (R (R ZKO ZxB 38) ZyB 22) 56) ZDK 86) ZCK 102
    have ZkR:= R ZaJ (R ZbJ ZeJ 111) 123
    have ZlR:= R Zsx (R ZIw Zxx 148) 154
    have ZmR:= R (R (R ZlP (R ZoP (R ZnP ZsP 724) 271) 270) Zpw 15) Zrw 14
    have ZnR:= R ZQw ZSw 150
    have ZoR:= R ZkF ZVQ 11
    have ZpR:= R ZtJ Zkw 45
    have ZqR:= R ZkI (R ZjI ZvH 94) 95
    have ZrR:= R (R ZkI ZrH 92) ZOF 80
    have ZsR:= R (R ZHA ZnA 47) ZlE 64
    have ZtR:= R (R ZwD Zcy 30) ZAB 54
    have ZuR:= R (R (R (R (R ZwD ZFC 58) ZYL 126) ZjA 46) ZtB 54) Zay 30
    have ZvR:= R (R ZkI ZyM 128) ZUG 88
    have ZwR:= R (R ZTC ZRz 44) ZIC 59
    have ZxR:= R (R ZAF ZOH 78) ZEH 93
    have ZyR:= R (R ZIw ZjB 52) Zfx 24
    have ZzR:= R ZJO (R ZNO (R ZUF Zzw 18) 26) 22
    have ZAR:= R (R ZJO Zzw 22) ZSF 86
    have ZBR:= R (R (R ZiK ZLJ 111) ZxM 128) ZOI 104
    have ZCR:= R (R ZRD ZNK 55) ZlM 127
    have ZDR:= R ZpI ZMH 94
    have ZER:= R (R ZDR ZFM 128) ZQG 88
    have ZFR:= R (R ZAF ZIH 78) ZCH 93
    have ZGR:= R (R ZhK ZxJ 110) ZkJ 108
    have ZHR:= R Zzy (R ZAy ZYv 24) 16
    have ZIR:= R (R (R ZwD (R ZBA ZID 176) 190) Zsw 16) Zay 30
    have ZJR:= R (R ZZK ZxM 128) ZOI 104
    have ZKR:= R (R ZZK ZLM 128) ZOI 104
    have ZLR:= R ZTA (R Zgw ZVA 141) 177
    have ZMR:= R (R (R (R ZLR ZmD 29) ZlD 45) ZkD 53) ZjD 57
    have ZNR:= R Zgw (R ZAv Zlw 129) 141
    have ZOR:= R (R (R Zpz (R Zoz (R (R ZNR ZIy 2) ZbA 45) 34) 37) ZTv 6) ZZv 40
    have ZPR:= R (R ZrF ZiJ 108) ZjF 75
    have ZQR:= R ZaC (R ZdC ZVB 55) 64
    have ZRR:= R (R ZDv ZQy 35) ZEv 4
    have ZSR:= R (R ZCy ZnE 64) Zgx 24
    have ZTR:= R (R ZlK ZOJ 111) ZHI 104
    have ZUR:= R (R ZcC ZhE 64) ZJB 55
    have ZVR:= R (R ZYK ZGM 128) ZoK 116
    have ZWR:= R (R (R ZaF ZIE 71) ZMF 80) ZNG 88
    have ZXR:= R (R ZbJ ZJF 111) ZFF 75
    have ZYR:= R (R (R (R ZaP ZDJ 102) ZFJ 126) ZfA 38) ZhA 62
    have ZZR:= R ZcJ ZLJ 111
    have ZaS:= R (R (R ZiK ZOI 104) ZLM 128) ZQF 80
    have ZbS:= R (R (R ZkI ZzM 128) ZeR 95) ZQF 80
    have ZcS:= R (R (R (R ZXO ZZR 127) ZJC 123) ZIC 43) ZHC 63
    have ZdS:= R ZUO ZDQ 56
    have ZeS:= R ZUO (R (R (R (R ZQO (R (R ZuR (R ZaC ZJD 184) 190) ZtB 54) 38) ZxJ 102) Zgx 24) ZtE 64) 56
    have ZfS:= R ZlK (R ZjK ZYE 80) 104
    have ZgS:= R (R ZSR (R ZRD ZZD 191) 160) ZIB 55
    have ZhS:= R ZTO (R (R ZUI (R ZfS (R (R ZEQ ZHJ 109) ZCF 78) 111) 74) ZfJ 108) 112
    have ZiS:= R ZPO (R ZuQ ZMI 104) 100
    have ZjS:= R ZOO (R ZkI ZLM 128) 96
    have ZkS:= R ZWO (R ZVO (R ZVI (R (R ZlL ZBC 58) ZJQ 90) 122) 60) 62
    have ZlS:= R ZOO (R (R (R ZJO (R ZMO (R (R ZlI ZSH 95) ZDH 94) 87) 86) ZYw 23) Zbx 22) 96
    have ZmS:= R ZJw (R ZTw ZWw 151) 148
    have ZnS:= R (R ZAF ZXH 79) ZSH 93
    have ZoS:= R ZQO ZtB 38
    have ZpS:= R (R (R ZWO ZoS 62) ZxJ 102) ZyJ 126
    have ZqS:= R ZWO (R ZOO (R (R (R ZNO (R (R Zxy (R ZwD ZFD 190) 160) Zay 30) 26) ZhL 58) ZgL 90) 32) 62
    have ZrS:= R (R ZJw ZAw 19) ZYw 24
    have ZsS:= R Zaa ZrS 20
    have ZtS:= R (R (R (R ZBA (R ZQO ZDz 38) 40) ZBJ 102) ZyJ 112) ZYR 46
    have ZuS:= R ZaJ (R ZcJ (R (R ZAF ZqJ 109) ZhF 79) 111) 75
    have ZvS:= R ZQO (R ZxI ZKI 104) 102
    have ZwS:= R ZCA (R ZHA (R ZvS ZdA 38) 46) 112
    have ZxS:= R ZPO (R (R ZsI ZVE 68) ZZE 104) 100
    have ZyS:= R Zaa ZcG 84
    have ZzS:= R (R (R (R (R (R ZxS (R Zaa (R ZUO (R ZJO (R ZMO (R (R (R (R (R (R ZaC (R (R (R ZKw (R ZQw ZSv 6) 4) ZlC 148) ZmC 150) 184) ZAw 19) Ztw 18) ZuB 54) Zfy 30) ZpB 52) 23) 22) 56) 20) 36) ZNG 87) ZQG 86) ZUG 120) ZSG 84) Zbw 24
    have ZAS:= R ZRO ZBI 103
    have ZBS:= R (R (R Zaa (R ZJO (R ZyR Ztw 18) 22) 20) ZQG 86) ZSG 84
    have ZCS:= R (R ZSR Zay 30) Zmy 31
    have ZDS:= R (R (R (R ZQO (R ZJO (R ZtQ ZFI 104) 86) 102) ZvB 118) ZuB 22) ZtB 38
    have ZES:= R (R ZQO ZBB 38) ZBK 102
    have ZFS:= R ZIw Ztw 18
    have ZGS:= R Zaa (R ZqR (R (R (R ZJO ZFS 22) Zex 24) ZDH 86) 32) 20
    have ZHS:= R ZAI ZJE 71
    have ZIS:= R (R ZDA (R (R ZXO ZYJ 127) ZqA 63) 47) ZeK 112
    have ZJS:= R ZPO (R ZqI (R ZtI ZWE 104) 68) 100
    have ZKS:= R (R Zxy Zcx 24) Zcy 30
    have ZLS:= R ZVI (R ZkS ZjL 126) 122
    have ZMS:= R ZOO (R (R Zyy Zky 31) ZZw 24) 32
    have ZNS:= R (R (R (R ZtJ ZLL 125) ZwJ 110) ZUJ 111) Zkw 45
    have ZOS:= R (R (R ZPO ZsI 100) ZEz 36) Zcw 104
    have ZPS:= R ZNO (R ZVO (R ZUI (R ZTI (R (R ZlL ZDC 58) ZWI 126) 122) 110) 60) 26
    have ZQS:= R ZVO (R (R ZUO (R (R (R (R ZHO (R ZIO ZnB 60) 36) (R (R ZYO ZpB 36) ZoB 60) 20) ZrK 84) ZqK 100) 120) ZiB 56) 60
    have ZRS:= R (R ZNO ZDC 26) ZkL 90
    have ZSS:= R (R ZCI ZII 104) ZIK 119
    have ZTS:= R ZCI (R ZzI ZPE 71) 104
    have ZUS:= R (R ZcL ZzK 118) ZrM 128
    have ZVS:= R ZMO (R ZXF ZEw 19) 23
    have ZWS:= R ZPO (R (R ZJS ZlJ 108) ZsK 116) 100
    have ZXS:= R ZTO (R ZPO (R (R (R ZsI (R (R ZJS (R ZVI (R ZhK ZAL 128) 122) 116) ZUE 80) 68) ZjJ 108) ZMI 104) 100) 112
    have ZYS:= R ZjI (R ZkI (R (R ZAF ZJF 79) ZvH 93) 95) 94
    have ZZS:= R Zaa (R (R ZOO (R ZqR (R Zaa (R ZIw (R ZJw (R (R ZMO (R (R ZlI (R (R (R ZJO (R ZNO Ztw 26) 22) ZbH 90) ZDH 86) 94) ZSH 95) 87) ZAw 23) 19) 18) 20) 92) 96) ZlS 24) 20
    have ZaT:= R ZRO (R (R (R ZWO (R ZUO (R (R (R ZaC (R ZeC (R (R ZMO (R ZHS ZRK 119) 87) Zax 23) 55) 24) ZpE 64) ZpS 54) 56) 62) ZyJ 126) ZHI 104) 103
    have ZbT:= R (R ZTO (R ZOO (R (R ZaS (R ZYS ZpH 92) 111) ZLM 128) 96) 112) ZTG 88
    have ZcT:= R (R ZTI (R ZPS ZkL 90) 122) (R (R ZNO ZcF 90) ZAC 26) 74
    have ZdT:= R Zaa (R (R ZWO (R (R (R (R ZUO (R ZMO (R (R (R ZJw (R (R (R ZdC (R ZXO (R (R ZRO ZOJ 103) ZLB 39) 127) 55) ZUR 63) ZlC 184) 148) ZAw 19) ZpS 54) 23) 56) ZNG 87) ZUG 120) Zbw 24) 62) ZyJ 126) 20
    have ZeT:= R ZMz ZMy 35
    have ZfT:= R (R (R ZXO (R ZMO ZJK 87) 127) Zky 23) Zmy 63
    have ZgT:= R ZRO (R ZTS (R (R (R (R ZUO (R ZMO (R (R (R ZcC Zax 24) ZsE 64) ZDS 54) 23) 56) ZOK 87) ZIK 120) ZPK 55) 119) 103
    have ZhT:= R ZSO (R (R (R ZtL ZhM 127) ZfH 91) ZOC 59) 43
    have ZiT:= R (R (R (R (R (R ZPO ZtI 100) (R (R (R ZUO (R ZPO ZnK 100) 120) ZEz 36) ZGz 56) 116) ZEz 36) Zcw 104) (R ZPO ZlJ 100) 108) ZEz 36
    have ZjT:= R (R ZUO (R (R Zaa (R (R (R ZPO (R (R ZrI ZVE 68) ZZE 104) 100) ZlB 116) (R (R (R Zaa (R ZUO ZjB 56) 20) ZUG 120) ZSG 84) 36) 20) ZSG 84) 56) ZUG 120
    have ZkT:= R (R (R ZTI ZcF 74) ZnJ 108) ZgL 122
    have ZlT:= R ZRO (R (R ZRO (R ZHS ZII 104) 103) ZLK 119) 103
    have ZmT:= R ZJS (R ZEL ZmB 60) 36
    have ZnT:= R ZXO (R ZRO ZSS 103) 127
    have ZoT:= R ZBA (R ZFA (R (R (R ZnT ZmA 111) ZkA 39) ZoE 63) 47) 64
    have ZpT:= R ZMO ZlT 87
    have ZqT:= R ZRO (R (R (R ZzI (R (R ZCA ZOJ 112) ZaK 47) 111) ZOK 119) ZJE 71) 103
    have ZrT:= R ZCA (R (R (R ZXO ZqT 127) ZkA 39) (R (R ZCA ZmE 64) ZlA 47) 63) 47
    have ZsT:= R ZRO ZDS 103
    have ZtT:= R ZBA (R ZCA (R (R (R (R (R ZQO (R ZRO (R (R ZxI (R ZBI ZLE 71) 70) ZFI 104) 103) 102) ZmA 111) ZkA 39) ZYR 110) (R (R ZBA ZDz 40) ZdA 46) 38) 47) 46
    have ZuT:= R ZPO (R ZYy ZMy 35) 36
    have ZvT:= R ZuI ZnK 116
    have ZwT:= R (R (R Zaa (R (R (R (R Zaa (R ZUO (R (R (R ZPO (R ZUO (R (R (R ZYy (R ZaC (R ZsT ZMy 39) 54) 35) ZvC 184) ZPA 164) 56) 36) (R ZIw (R ZaC (R (R (R (R ZQO (R ZJO (R ZtQ ZJI 104) 86) 102) ZvB 118) ZtB 38) Ztw 22) 54) 18) 100) Zfx 24) 56) 20) ZLA 148) ZvC 184) (R (R ZMO (R ZlT (R ZuT (R (R ZvT ZDE 68) ZNI 104) 100) 39) 87) ZrS 23) 120) 20) ZLA 148) ZPA 164
    have ZxT:= R (R ZJS ZlB 116) ZjB 36
    have ZyT:= R ZeT ZkA 47
    have ZzT:= R (R ZVI ZyJ 110) ZfL 122
    have ZAT:= R (R ZgT ZmA 111) ZkA 39
    have ZBT:= R (R ZeR ZEJ 78) ZwJ 109
    have ZCT:= R ZSO (R ZXO (R (R (R (R ZRO (R (R (R ZMO (R ZRD Zpy 31) 23) ZMK 55) ZlT 87) 103) ZyT 39) ZlA 47) ZLC 59) 63) 43
    have ZDT:= R ZMO ZMS 23
    have ZET:= R (R ZDT ZOG 87) ZUG 96
    have ZFT:= R ZJS ZgB 36
    have ZGT:= R ZVO (R ZFT ZQS 116) 60
    have ZHT:= R ZVO (R (R (R (R (R ZPO (R ZtT (R (R (R ZYQ ZRz 44) ZIC 59) ZgB 52) 176) 36) ZkJ 112) ZmJ 100) ZGz 40) ZvE 64) 60
    have ZIT:= R ZVO (R ZUO (R (R (R (R (R ZPO (R (R ZwR (R (R (R (R (R ZCA (R (R (R ZRO (R (R ZXO (R ZMO (R ZTS (R (R ZbC Zax 24) ZPK 55) 119) 23) 127) ZmA 111) 103) ZrT 87) (R (R ZCA ZlA 47) ZlE 64) 63) 47) ZuT 39) ZiD 184) ZhD 176) ZeD 164) 188) ZgB 52) 36) ZkJ 112) ZmJ 100) ZGz 40) ZvE 64) 56) 60
    have ZJT:= R (R ZnT ZkA 39) ZlA 63
    have ZKT:= R (R (R ZHA ZJT 47) ZeK 111) ZYR 46
    have ZLT:= R ZJT ZmA 111
    have ZMT:= R ZOO (R (R Zyy Zmy 31) Zgx 24) 32
    have ZNT:= R ZUO (R (R ZVO (R ZTO (R ZRO (R (R (R ZkS ZZQ 126) ZHI 104) ZaT 110) 103) 112) 60) ZGT 52) 56
    have ZOT:= R ZPO ZuQ 100
    have ZPT:= R (R ZOT ZFz 36) Zcw 104
    have ZQT:= R ZOO (R (R ZaC (R (R ZkS (R (R (R ZhK (R ZRO (R ZuT ZMI 100) 39) 104) ZTR 103) ZsM 128) 126) ZpS 110) 54) Zgx 24) 32
    have ZRT:= R ZTO (R (R ZUO (R (R ZVO (R ZSO (R (R ZTC (R (R (R (R (R (R (R ZXO (R ZQT (R ZSO (R ZTO (R (R ZUO (R (R (R (R ZNT (R (R ZuT (R (R (R ZsI (R ZiK (R ZeT ZSJ 47) 111) 36) ZMI 104) ZDE 68) 100) ZzM 128) 39) ZPF 80) ZPT 40) ZGT 52) 56) ZkJ 108) 112) 43) 96) 127) (R ZTO (R (R ZUO (R (R ZVO (R ZSO (R (R ZTC (R (R (R (R (R (R ZMT (R ZSO (R ZTO (R (R ZUO (R (R (R ZNT (R ZuT (R (R (R (R ZMz (R ZsI ZMy 36) 35) ZMI 104) ZDE 68) ZrA 47) 100) 39) ZPF 80) ZGT 52) 56) ZkJ 108) 112) 43) 96) ZPT 40) ZdD 160) ZeD 164) ZgD 171) ZiD 184) 188) ZIC 59) 43) 60) ZGT 52) 56) ZkJ 108) 112) 63) ZPF 80) ZPT 40) ZeD 164) ZgD 171) ZiD 184) 188) ZIC 59) 43) 60) ZGT 52) 56) ZkJ 108) 112
    have ZST:= R ZTO (R (R ZUO (R (R (R (R ZNT (R ZuT (R (R (R ZTQ (R ZuI (R ZwK ZpH 84) 116) 92) ZMI 104) ZDE 68) 100) 39) ZPF 80) ZPT 40) ZGT 52) 56) ZkJ 108) 112
    have ZTT:= R ZRO ZuT 39
    have ZUT:= R (R ZUO (R (R (R ZDQ (R (R (R (R (R (R ZeC (R Zaa (R ZJO (R (R (R ZkS (R (R (R ZjI ZFM 128) ZQF 80) ZMH 94) 126) ZpH 92) ZpS 110) 86) 84) 54) Zdx 22) Zgx 32) Zfx 20) Zbw 88) ZIB 55) 24) ZPT 40) ZGT 52) 56) ZkJ 108
    have ZVT:= R (R ZSO ZIC 43) ZcS 107
    have ZWT:= R ZUO (R (R (R (R ZRO (R ZMO (R ZHS ZHI 104) 87) 103) ZKB 119) ZJB 23) ZDQ 39) 56
    have ZXT:= R (R (R (R ZlI ZxR 94) ZeR 95) ZRJ 79) ZJJ 109
    have ZYT:= R ZTO (R (R (R (R (R (R (R ZOO (R ZWO (R ZXO (R ZZQ (R (R (R ZUI (R ZfS (R ZXT ZbF 78) 111) 74) ZZE 88) ZyJ 110) 104) 127) 126) 96) ZxE 128) ZkE 63) ZpE 62) ZwE 32) ZkJ 108) ZPF 80) 112
    have ZZT:= R (R (R (R ZNO (R ZOO (R Zaa (R ZRQ ZCE 68) 84) 96) 90) ZQx 20) ZPx 32) ZNx 26
    have ZaU:= R ZTO (R (R (R ZUO (R ZVO (R (R (R ZTO (R (R ZVO (R (R ZUO (R (R (R (R ZTC (R (R (R (R ZTO (R (R ZUO (R (R ZVO (R (R ZTC (R (R ZTO (R (R ZUO (R (R ZVO (R (R (R (R ZTO (R (R ZUO (R (R ZVO (R (R (R ZSO (R (R ZTC (R (R (R ZRT (R (R (R ZXO (R ZQT ZST 96) 127) (R ZRT (R (R ZTO (R (R ZUO (R (R ZVO (R ZSO (R (R ZTC (R (R (R (R (R (R ZMT (R ZNT (R ZDQ (R ZuT (R (R (R ZTQ (R Zaa ZpH 84) 92) ZDE 68) Zfx 20) 100) 24) 39) 96) ZPF 80) ZPT 40) ZdD 160) ZeD 164) ZiD 184) 188) ZIC 59) 43) 60) ZGT 52) 56) ZkJ 108) 112) ZVQ 75) 11) 63) ZVQ 75) 11) ZiD 184) ZeD 164) 188) ZIC 59) 43) ZPF 80) ZPT 40) 60) ZGT 52) 56) ZkJ 108) 112) (R (R ZTC (R (R (R (R ZTO (R (R ZUO (R (R (R ZOO (R (R (R ZXO (R ZaC (R (R (R ZkS (R ZfS ZsM 128) 126) ZpS 110) ZLJ 111) 54) 127) Zgx 24) ZMT 63) 32) ZPT 40) ZGT 52) 56) ZkJ 108) 112) (R ZNT (R (R (R ZXO (R ZkR (R (R (R ZfS (R ZiK (R (R (R (R (R (R ZaC (R (R (R (R ZkI (R ZPS ZnF 74) 92) Zgx 32) ZRQ 90) ZeR 95) 24) ZZE 88) ZWE 68) ZuJ 109) ZzJ 78) ZpS 54) 104) 110) ZzM 128) ZLJ 111) 75) 127) ZUT 63) (R ZTO (R (R ZUO (R (R ZVO (R ZTC (R (R (R (R (R ZNT (R ZST (R ZuT (R (R (R (R (R ZsI (R (R ZiK (R ZkK (R ZNO (R ZWO (R (R (R (R ZQO (R ZXO (R (R ZUO (R (R (R (R ZYC (R ZeC ZiD 184) 188) ZIB 55) ZtB 54) ZgB 52) 56) ZCz 40) 63) 38) ZAC 58) ZxJ 102) ZzM 127) 62) 26) 110) 128) ZZQ 126) 36) ZRQ 90) ZMI 104) ZDE 68) ZYI 111) 100) 75) 39) ZPF 80) ZPT 40) ZeD 164) ZiD 184) 188) 60) ZGT 52) 56) ZkJ 108) 112) 43) 39) 96) ZiD 184) ZdD 160) 188) ZcS 59) 107) ZPF 80) ZPT 40) 60) ZGT 52) 56) ZkJ 108) 112) (R (R ZTO (R (R ZUO (R (R (R (R (R ZaC (R ZbC (R (R ZkS (R (R ZUI (R (R ZNO (R (R (R ZOO (R (R Zxy (R ZXO (R (R (R (R ZbM (R ZfS (R (R (R ZAF ZRJ 79) ZML 93) ZLL 109) 111) 125) ZsM 128) Zby 94) ZvD 62) 127) 30) ZMT 63) 32) (R ZTO (R (R ZUO (R (R ZUI (R (R ZkS (R (R (R (R ZNT (R (R ZZQ (R (R (R (R ZfS (R (R (R (R ZXO (R ZMO (R (R (R ZvS (R (R ZGG (R ZAF (R (R (R ZbM ZAH 125) ZtB 62) ZxR 94) 93) 85) ZYH 95) 38) ZRJ 79) ZJJ 109) 87) 127) ZZE 88) ZTE 70) ZPE 71) 111) ZMB 119) ZLB 23) ZUT 63) 104) ZFM 128) 39) ZPF 80) ZPT 40) ZjR 118) 126) ZbF 78) 74) ZpS 110) 56) ZkJ 108) 112) 96) ZbF 78) 26) ZjR 118) 74) ZJQ 90) 126) ZpS 110) 55) 54) ZiD 184) ZdD 160) ZPT 40) ZGT 52) 56) ZkJ 108) 112) ZWv 24) 4) 188) ZVT 59) 60) ZGT 52) 56) ZkJ 108) 112) (R (R (R ZaC (R ZbC (R (R ZkS (R (R ZXO (R (R (R ZfS (R ZhK (R ZRO (R (R (R ZSO ZLJ 107) ZuT 43) ZMI 100) 39) 104) 111) ZTR 103) ZsM 128) 127) ZWT 63) 126) ZpS 110) 55) 54) ZYv 24) ZVv 4) 16) ZiD 184) ZeD 164) 188) ZPF 80) ZPT 40) ZGT 52) 56) ZVT 59) 60) ZkJ 108) 112) ZZT 28) ZYT 64) 60) 56) ZkJ 108) ZPF 80) 112
    have ZbU:= R ZUO (R (R ZaT (R ZeC ZIB 55) 39) ZpS 54) 56
    have ZcU:= R ZFT ZiB 116
    have ZdU:= R ZSO (R ZZR ZmL 123) 107
    have ZeU:= R (R ZTT ZHI 103) ZMI 100
    have ZfU:= R (R ZYS Zgx 32) Zbw 88
    have ZgU:= R ZbC ZWT 55
    have ZhU:= R (R ZrR (R ZMO ZYH 87) 95) Zax 23
    have ZiU:= R (R ZTO (R (R ZUO (R (R (R (R (R ZTO (R ZUO (R ZiK (R ZhK (R (R (R (R ZaC ZfU 24) ZzJ 78) ZpS 54) ZJJ 109) 110) 111) 56) 112) (R (R (R ZQO (R (R ZaC (R ZhU Zgx 32) 24) ZtB 54) 38) ZKI 102) ZZE 88) 104) ZPF 80) ZPT 40) ZkJ 108) 56) ZvM 128) 112) ZrH 92
    have ZjU:= R ZTO (R (R ZdU (R (R ZUO (R (R (R (R ZiU (R (R (R (R ZiK (R ZhK (R (R (R (R (R (R ZRO (R ZAF (R ZuT (R (R (R ZpI ZGS 94) ZdT 88) (R (R (R ZuI ZMI 104) ZsK 116) ZEE 68) 84) 100) 93) 39) ZeR 95) ZzJ 78) ZRJ 79) ZOJ 103) ZJJ 109) 110) 111) ZeU 104) ZrC 164) ZlC 148) 184) ZrH 92) ZPF 80) ZPT 40) 56) ZvM 128) 43) ZkJ 108) 112
    have ZkU:= R ZXO (R Zaa (R (R ZTO (R (R (R ZFL (R ZEL (R ZcG (R (R (R (R ZtL (R ZfS ZXI 111) 107) ZRI 110) ZMC 59) ZhH 91) 83) 122) 123) ZjT 88) ZJM 128) 112) ZuK 116) 84) 63
    have ZlU:= R ZRO ZTS 103
    have ZmU:= R (R ZlU ZKB 119) ZIB 39
    have ZnU:= R Zaa (R ZdG (R ZbG (R (R ZVS ZMG 87) ZgH 91) 88) 83) 84
    have ZoU:= R (R ZkF (R ZfS ZGF 111) 79) ZRI 110
    have ZpU:= R (R ZdU (R ZFL (R ZEL (R ZoU ZZI 107) 122) 123) 43) ZvM 128
    have ZqU:= R (R ZTO (R (R (R ZUO (R (R Zaa (R (R (R (R ZqF (R ZrF (R (R ZnU (R ZzR (R (R ZcG (R (R (R ZUO (R ZTO (R (R (R Zaa (R (R ZNO (R (R (R (R (R ZrF (R ZnU (R (R ZqF (R (R (R ZWO (R (R ZXO (R (R ZOO (R ZMT (R (R (R (R (R (R ZXO (R ZFL (R ZEL (R (R (R (R ZtL (R ZTO (R (R (R ZXO (R ZfS (R ZhK (R (R (R (R (R (R ZRO (R ZUO ZgS 56) 39) ZOI 120) ZNJ 47) ZKJ 103) ZjE 64) Zmy 31) 104) 111) 63) ZwL 128) ZmL 127) 112) 107) ZRI 110) ZiH 91) ZMC 59) 122) 123) 63) (R Zsx (R (R ZVI ZhL 122) (R ZUO (R (R (R ZcC ZmU 55) ZdK 111) ZpS 54) 56) 110) 58) 128) ZqC 184) ZFy 154) Zay 30) Zgx 24) 160) 32) ZkU 96) 63) ZPT 40) 62) ZzT 126) ZdF 10) 74) ZAR 18) 82) 75) ZPF 80) ZuK 116) ZtH 92) ZCE 68) 26) ZkT 90) 84) ZxT 20) ZkJ 108) 112) 56) ZpU 127) ZgH 91) 83) ZPG 88) 86) 82) ZVQ 11) 75) 74) ZuK 116) ZtH 92) ZCE 68) 84) ZxT 20) 56) ZkJ 108) ZPF 80) 112) ZkT 90
    have ZrU:= R (R (R (R ZXO (R ZUO (R (R (R (R (R (R (R ZaC (R ZEL (R ZHL (R (R (R (R (R ZtL (R (R (R ZAF ZhF 79) ZqR 93) ZCS 32) 107) ZiH 91) ZMC 59) ZzS 88) ZqC 160) 123) 116) 184) ZRI 122) ZuJ 109) ZpS 54) ZPF 80) ZPT 40) ZkJ 108) 56) 63) ZJM 128) ZrH 92) ZbF 78
    have ZsU:= R (R (R (R (R ZTO (R (R (R ZWO (R (R ZNO (R ZUO (R ZXO (R (R ZOO (R ZMT (R (R (R (R (R (R (R (R ZCy (R ZbC ZqC 184) 160) ZVv 16) ZWv 24) ZXv 40) ZWT 55) ZqC 184) Zmy 31) Zay 30) 160) 32) (R ZXO (R (R ZTO (R (R (R ZWO (R (R ZNO (R ZUO (R (R (R (R (R ZqF (R ZrF (R (R ZXS (R ZfS (R ZhK (R (R (R ZRO (R (R ZDQ (R (R (R (R (R Zuz (R (R ZjI (R (R ZSO ZhS 107) ZMy 43) 94) ZqR 93) 35) ZCS 32) ZtC 167) ZqC 160) ZtA 47) 184) ZIB 55) 39) ZHI 103) ZZE 88) 104) 111) 36) ZrU 110) 75) 74) ZrH 92) ZJM 128) ZPF 80) ZPT 40) 56) 26) ZkT 90) 62) ZzT 126) ZkJ 108) 112) ZqU 52) 63) 96) 63) 56) 26) ZkT 90) 62) ZzT 126) ZkJ 108) 112) ZqU 52) ZIv 68) ZPv 7) ZWv 24
    have ZtU:= R (R ZYS ZZE 88) ZJJ 109
    have ZuU:= R ZTO (R (R (R ZfS (R ZhK ZtU 104) 111) (R (R (R (R ZbS (R ZEL ZzS 116) 88) ZRI 122) ZuJ 109) ZvM 128) 110) ZvM 128) 112
    have ZvU:= R ZTO (R ZsU (R (R (R (R (R (R (R ZWO (R (R ZNO (R ZUO (R (R (R (R ZiU (R ZqF (R ZrF (R (R (R (R (R (R (R (R (R ZuU (R (R ZCy (R (R (R (R ZVI (R ZfS (R (R (R (R Zvx (R ZkF ZDx 91) 25) ZRJ 79) ZLJ 107) ZhL 58) 111) 122) (R ZWO (R (R (R (R (R (R (R ZyD (R ZwD (R ZQO (R (R Zpz (R Zoz (R (R (R Zgw (R (R (R ZAv (R ZKy ZEv 36) 3) ZLy 162) Zlw 129) 141) ZBv 2) ZbA 45) 34) 37) ZEC 50) 38) 58) 61) (R (R Zmw Zqw 16) Zhw 78) 14) ZxJ 102) ZpS 54) ZAJ 46) ZSv 6) Zay 30) 62) 110) Zjy 29) Zly 15) 31) Zay 30) 32) ZVQ 11) ZbF 78) ZdF 10) ZoC 154) ZjC 142) ZsC 166) ZJD 190) ZqC 160) 75) 74) 184) ZrH 92) ZPF 80) ZPT 40) 56) 26) ZkT 90) 62) ZzT 126) ZkJ 108) ZqU 52) ZIv 68) ZWv 24) ZvM 128) 127) 112
    have ZwU:= R (R (R ZhK (R ZvS ZTE 70) 104) ZtB 38) ZpS 110
    have ZxU:= R ZTO (R (R ZaU (R (R ZWO (R (R ZNO (R ZUO (R (R (R (R (R (R ZTO (R (R ZaU (R (R ZWO (R (R ZNO (R ZUO (R (R (R (R ZXO (R (R ZdU (R (R ZOO (R (R (R (R ZUO (R (R (R Zxy (R (R (R (R ZaC ZsT 54) ZuT 39) ZqC 184) Zfz 164) 160) Zay 30) Zgx 24) 56) (R Zxy (R (R (R ZhK (R ZaC ZpS 54) 110) ZqC 184) ZMI 104) 160) 100) Zay 30) Zgx 24) 32) ZjU 96) 43) ZvM 128) 127) (R ZUO (R ZTO (R (R (R (R ZOO (R ZMT (R (R ZgU ZqC 184) Zgx 24) 160) 32) (R ZTO (R (R ZaU (R (R ZWO (R (R ZNO (R ZUO (R (R (R (R (R (R ZTO (R ZUO (R ZiK (R ZhK (R (R (R (R (R ZaC (R (R (R ZYS (R ZdT ZSG 84) 88) ZCS 32) ZqC 160) 184) ZfU 24) ZzJ 78) ZpS 54) ZqJ 109) 110) 111) 56) 112) (R (R (R (R (R ZqF (R ZrF (R ZQO (R ZRO (R (R (R (R ZeC (R (R (R (R (R ZrR (R (R ZjI (R ZSO (R (R ZhS (R ZAF ZuJ 109) 110) ZFF 79) 107) 94) ZqR 93) 95) ZeU 43) ZCS 32) ZrC 164) ZqC 160) 184) ZIB 55) ZtB 54) ZbF 78) 39) 38) 75) 74) ZHI 103) ZKI 102) ZZE 88) ZWE 68) 104) ZrH 92) ZJM 128) ZPF 80) ZPT 40) 56) 26) ZkT 90) 62) ZzT 126) 124) ZkJ 108) 112) 96) ZPT 40) ZkJ 108) 112) 56) 63) ZPF 80) ZPT 40) 56) 26) ZkT 90) 62) ZzT 126) 124) ZkJ 108) 112) (R (R ZsU (R (R (R ZOO (R (R Zxy (R (R ZaC ZwU 54) ZqC 184) 160) Zay 30) 32) ZvU 96) ZvM 128) 127) ZWv 24) 4) ZqU 52) (R ZTO (R (R ZaU (R (R ZWO (R (R ZNO (R ZUO (R (R (R (R (R (R ZYC (R (R (R ZTO (R (R (R ZaU (R (R ZNO (R (R ZWO (R (R ZUO (R (R ZYC (R (R (R (R (R (R (R ZXO (R (R ZdU (R (R ZhK (R (R (R ZOO (R ZaC Zgx 24) 32) ZpS 54) (R ZWO (R ZTO (R ZUO (R ZiK (R ZhK (R (R (R (R (R (R (R ZAF (R ZaC (R ZwD (R (R (R ZlI Zgx 32) Zbw 88) ZFH 94) 30) 24) 93) ZeR 95) ZzJ 78) ZpS 54) ZAJ 46) ZRJ 79) ZJJ 109) 110) 111) 56) 112) 62) 96) 110) ZeU 104) 43) ZvM 128) 127) (R ZTO (R (R (R ZaU (R (R ZNO (R (R ZWO (R (R ZUO (R (R ZYC (R (R ZMT (R ZaU (R (R ZTO (R (R (R ZNO (R (R (R ZWO (R (R (R ZUO (R (R (R ZYC (R (R (R (R (R (R ZXS (R ZUI (R ZfS (R ZhK (R (R (R (R ZkI (R ZYS (R ZSQ (R (R (R ZoR ZHJ 107) ZJF 79) ZeH 91) 75) 109) 95) ZWE 68) ZbF 78) ZBS 88) 104) 111) 74) 36) ZbU 110) ZCS 32) ZiD 184) ZaD 148) ZdD 160) 188) ZPF 80) ZPT 40) 56) ZVT 59) ZAC 58) 62) ZzT 126) ZkJ 108) 26) ZkT 90) ZJM 128) 112) ZrH 92) 124) 96) ZdD 160) 188) ZcU 52) 56) ZAC 58) 62) ZzT 126) 26) ZkT 90) 124) ZVT 59) ZkJ 108) 112) 63) ZPF 80) ZPT 40) ZKD 190) ZeD 164) ZiD 184) 188) ZcU 52) 56) ZAC 58) 62) ZzT 126) 26) ZkT 90) 124) ZVT 59) ZkJ 108) 112) (R (R ZaC (R (R (R ZVI (R ZQO (R (R ZGR ZKI 104) ZBL 128) 102) 122) ZtB 38) ZpS 110) 54) ZWv 24) 4) ZiD 184) 188) ZcU 52) ZAC 58) ZVT 59) ZPF 80) ZPT 40) 56) 26) ZkT 90) 62) ZzT 126) 124) ZkJ 108) 112) 60) ZPF 80) ZPT 40) 56) 26) ZkT 90) 62) ZzT 126) 124) ZkJ 108) 112
    have ZyU:= R ZUO ZgU 56
    have ZzU:= R ZTO (R (R (R (R (R ZXO (R (R (R (R ZqF (R ZrF (R (R ZEL (R ZHL (R (R (R (R ZtL (R ZrR (R (R (R (R ZfI ZnS 87) Zry 31) ZhF 79) ZqR 93) 95) 107) ZiH 91) ZMC 59) ZzS 88) 123) 116) ZRI 122) 75) 74) (R ZTO (R (R (R ZiK ZYS 111) ZVE 88) ZWE 104) 112) 68) ZkJ 108) ZPF 80) 63) ZJM 128) ZrH 92) ZzJ 78) ZuJ 109) 112
    have ZAU:= R (R (R ZIx (R Zsx (R (R ZGL ZhL 122) ZMC 123) 58) 59) ZGy 155) ZFy 154
    have ZBU:= R ZTO ZwU 112
    have ZCU:= R ZOO (R ZTO (R (R (R ZbS (R (R (R ZxS (R ZiK (R Zaa (R ZdT ZHv 4) 20) 111) 36) ZSG 84) ZZE 104) 88) ZuJ 109) ZzJ 78) 112) 96
    have ZDU:= R ZOO (R ZTO (R (R (R ZUI (R ZfS (R ZhK (R ZtU ZbF 78) 104) 111) 74) ZkJ 108) ZPF 80) 112) 96
    have ZEU:= R (R (R (R ZXO (R ZOO (R (R ZDU (R (R (R ZCU (R ZbS ZjT 88) 52) ZuJ 109) ZzJ 78) 110) ZrH 92) 96) 127) ZtE 32) ZKM 128) ZhE 63
    have ZFU:= R ZTO (R (R (R ZaU (R (R ZNO (R (R ZTO (R (R ZaU (R (R ZWO (R ZUO (R (R (R (R ZaU (R (R ZNO (R ZTO (R (R (R (R ZUO (R ZxU (R (R ZTO (R (R ZaU (R (R ZWO (R (R ZNO (R (R ZUO (R ZXO (R (R ZXO (R ZxU (R (R ZTO (R (R ZaU (R (R ZWO (R (R ZNO (R ZUO (R (R ZyU (R (R (R ZOO (R (R ZAy Zmy 31) Zay 30) 32) (R ZTO (R (R ZaU (R (R ZNO (R (R ZWO (R ZUO (R (R ZxU (R (R ZXO (R ZyU (R (R (R (R (R (R (R (R (R (R (R (R ZXS (R ZUI (R ZfS (R ZhK (R (R (R (R (R (R (R (R ZvS (R ZrF (R ZYy (R ZXy (R ZRO (R ZSO (R (R (R (R (R (R (R ZAF (R ZAv (R Zvz (R ZYS (R (R (R (R (R Zgw Zqw 14) Zow 15) Zgz 45) Zlw 141) Zjw 29) 32) 37) 129) 93) ZHJ 109) ZtA 47) ZIB 55) ZIy 2) ZOy 3) ZhF 79) 107) 39) 34) 35) 75) 38) ZeU 43) ZHI 103) ZMI 100) ZWE 68) ZTE 70) ZbF 78) ZBS 88) 104) 111) 74) 36) (R (R ZTO (R (R ZUO (R (R (R (R ZXO (R ZyU (R (R (R (R (R (R (R ZWO (R (R (R (R (R ZQO (R Zpz (R ZzU (R (R (R (R (R (R ZyD (R ZwD (R ZHL (R (R (R (R (R (R Zgw (R ZMR (R (R (R Ziz (R ZRD (R (R (R ZiK (R (R ZPO ZYy 36) ZMI 100) 104) Zqz 35) ZtA 111) 47) 39) ZGB 55) Zkz 165) 51) 141) ZMC 59) ZEC 50) ZkD 53) ZmD 29) ZlD 45) 123) 58) 61) ZeS 122) Zqw 14) Zvy 30) Zuy 31) Zow 15) 32) 37) 38) ZxJ 102) ZpS 54) ZAJ 46) ZPF 80) 62) ZTv 6) ZVv 4) ZJD 190) ZdE 191) ZsC 166) ZrC 164) 184) 63) ZYv 24) ZPT 40) ZkJ 108) 56) ZJM 128) 112) ZrH 92) 110) ZrH 92) ZJM 128) ZPF 80) ZVv 4) ZQv 7) ZtC 167) ZlC 148) ZrC 164) (R (R ZYC ZAC 58) ZVT 59) 60) ZiD 188) 184) 63) ZYv 24) 16) ZPT 40) 56) 62) ZzT 126) 26) ZkT 90) 124) ZkJ 108) 112) 96) ZqC 160) 184) ZPT 40) 56) 26) ZkT 90) 62) ZzT 126) 124) ZkJ 108) 112) ZYv 24) 16) 63) (R (R (R Zaa (R (R (R (R ZqF (R ZrF (R ZnU (R (R (R (R ZzR (R (R ZOO (R (R (R (R ZcG (R ZHR (R (R ZAU ZXQ 19) ZgH 91) 160) 83) Zmy 31) Zay 30) ZPG 88) 32) ZAR 18) 86) ZkU 96) ZVQ 11) ZdF 10) 82) 75) 74) ZuK 116) ZtH 92) ZCE 68) 84) ZcU 60) ZxT 20) 52) 63) 56) ZPF 80) 26) ZkT 90) 62) ZzT 126) 124) ZkJ 108) 112) (R (R (R ZUO (R ZTO (R (R (R ZWO (R (R (R ZdU (R (R (R (R (R (R ZOO (R (R (R (R ZaC (R (R (R (R (R ZAy (R (R (R (R ZiK (R ZhK (R (R (R (R (R (R (R ZQO (R ZRO (R ZAF (R Zpz (R ZwD (R ZyD (R (R (R (R (R Zgw (R ZpD ZrD 189) 141) ZPL 125) ZzC 57) Zgz 45) Zhz 53) 61) 58) 37) 93) 39) 38) ZzJ 78) ZAJ 46) ZRJ 79) ZOJ 103) ZJJ 109) ZGR 102) 110) 111) Zjy 29) Zmy 63) ZeU 104) 31) ZrC 164) ZsC 166) ZJD 190) ZqC 160) 184) Zay 30) Zqw 14) Zow 15) 32) ZjU 96) ZPT 40) ZTv 6) ZVv 4) ZYv 24) 43) ZBU 54) ZvM 128) 62) ZPF 80) ZkJ 108) 112) 56) (R (R (R Zaa (R (R (R (R ZqF (R ZrF (R ZFL (R ZEL (R (R (R ZoU ZnL 91) ZmL 107) ZVQ 11) 122) 123) 75) 74) ZuK 116) ZtH 92) ZCE 68) 84) ZcU 60) ZxT 20) 52) ZvM 128) 127) 16) 56) ZPF 80) ZzT 126) ZkJ 108) 112) 26) ZkT 90) 124) ZEU 64) ZPF 80) ZPT 40) 56) 62) ZzT 126) 124) ZkJ 108) 112) (R (R (R (R Zaa (R ZOO (R (R (R (R ZqF (R ZrF (R ZrR (R (R ZjI (R (R (R (R (R ZAF (R ZkF (R ZhS ZuJ 110) 107) 109) ZFF 79) ZeH 91) ZVQ 11) ZbF 78) 94) ZqR 93) 95) 75) 74) ZJM 128) ZSG 88) ZCE 68) 96) 84) ZOx 92) ZLx 32) ZMx 20) 28) 26) ZkT 90) 124) ZkJ 108) ZPF 80) 112
    have ZGU:= R (R ZUO (R (R ZVO (R (R (R ZbU (R ZWO (R (R ZWC ZcT 58) ZiD 188) 62) 184) ZyJ 126) ZPT 40) 60) ZGT 52) 56) ZkJ 108
    have ZHU:= R ZVO ZcT 60
    have ZIU:= R (R ZUO (R (R ZVO (R (R (R (R (R (R ZWO (R (R ZWC (R (R ZaC (R (R (R (R Zaa (R ZOO (R ZbS ZpH 92) 96) 84) Zgx 32) Zfx 20) Zbw 88) 24) ZiD 184) 188) ZHU 58) 62) ZuJ 109) ZzJ 78) ZyJ 126) ZpS 54) ZPT 40) 60) ZGT 52) 56) ZkJ 108
    have ZJU:= R ZFU (R ZTO (R (R (R ZUO (R ZVO (R (R (R (R ZXO (R (R ZkS (R (R ZfS (R ZhK (R (R (R ZSO (R ZPO ZSz 36) 43) ZMI 100) ZLJ 107) 104) 111) ZsM 128) 126) ZIU 110) 127) (R ZUO (R ZVO (R (R ZTO (R (R (R (R (R (R (R (R ZWC (R (R (R ZyU (R (R ZMT (R ZNT ZUT 39) 96) ZYv 16) 24) ZiD 184) ZdD 160) 188) ZLS 58) ZGU 110) ZPF 80) ZPT 40) ZGT 52) ZVT 59) ZkJ 108) 112) ZYT 64) 60) 56) 63) ZYT 64) ZVT 59) 60) 56) ZkJ 108) ZPF 80) 112) 44
    have ZKU:= R (R (R (R ZjI (R ZJO ZQG 86) 88) Zfy 22) Zhy 94) Zay 32
    have ZLU:= R ZHR ZqC 160
    have ZMU:= R (R (R (R (R (R ZYS (R ZrR (R (R ZkF ZeH 91) ZHJ 107) 95) 109) ZPF 80) ZJM 128) ZrH 92) ZVQ 11) ZGF 79
    have ZNU:= R ZTO (R (R ZJU (R (R ZWO (R (R ZNO (R ZUO (R (R ZXO (R (R ZOO (R (R (R (R ZyU ZLU 184) Zay 30) Zmy 31) Zgx 24) 32) (R ZTO (R (R (R ZUI (R (R ZJU (R ZVI (R (R ZXS (R ZXO (R (R ZWO (R (R ZNO (R ZFU (R ZUO (R (R (R (R (R ZfS (R ZhK (R (R (R (R (R (R (R ZvS (R ZrF (R ZRO (R (R (R ZeC (R (R (R (R ZwD (R ZAD (R (R (R (R (R ZMU (R (R ZCS (R ZRD (R (R (R Zgw (R ZWz ZYz 172) 141) ZLC 43) Zow 15) 59) 16) Zmy 31) 32) (R ZXO (R (R (R ZRD (R ZSO (R (R (R ZEQ ZqR 93) ZHJ 109) Zmy 32) 107) 31) ZSz 43) ZVT 59) 63) 60) ZmD 29) ZiA 14) ZcA 45) 61) 46) ZdE 191) ZJD 190) ZqC 160) 184) ZtA 47) ZIB 55) 39) 75) 38) ZHI 103) ZZE 88) ZWE 68) ZTE 70) ZKU 30) ZBU 54) 104) 111) ZrH 92) ZJM 128) ZPF 80) ZPT 40) 56) 44) 26) ZkT 90) 62) ZzT 126) 63) 36) ZhL 58) 122) 124) ZbF 78) 74) (R ZXO (R ZTO (R (R ZJU (R (R ZWO (R (R ZNO (R ZUO (R (R (R (R ZOO (R (R (R (R ZaC ZLU 184) Zay 30) Zmy 31) Zgx 24) 32) (R ZTO (R (R ZQO (R ZUO (R (R (R ZXO (R (R ZJU (R (R ZWO (R (R ZNO (R ZFU (R (R (R (R (R (R (R ZzU (R (R (R (R ZaC (R ZHL (R (R (R (R (R (R ZCy (R ZwD (R ZyD (R (R (R (R (R (R (R (R Zpz (R Zgw (R ZMR (R (R (R (R Ziz (R ZWz (R ZRD ZrA 47) 43) 39) ZGB 55) ZYz 172) Zkz 165) 51) 141) 37) ZkD 53) ZmD 29) ZlD 45) ZEC 50) Zqw 14) Zow 15) ZTv 6) 61) 58) 16) ZMC 59) ZsC 166) ZdE 191) ZJD 190) ZqC 160) 123) 184) ZeS 122) Zmy 31) Zgx 24) 32) (R ZUO (R (R (R ZWO (R (R ZbU (R ZwD ZJD 190) 184) ZPC 58) 62) ZAJ 46) ZpS 54) 56) 60) ZKU 30) ZrH 92) ZJM 128) ZPF 80) ZPT 40) 44) 26) ZkT 90) 62) ZzT 126) 124) ZkJ 108) 63) ZAJ 46) ZpS 54) 56) 38) ZxJ 102) 112) 96) ZpS 54) ZPT 40) 56) 26) ZkT 90) 62) ZzT 126) 124) ZkJ 108) 112) 63) 110) ZkJ 108) 112) 96) 63) ZPT 40) 56) 26) ZkT 90) 62) ZzT 126) 124) ZkJ 108) 112
    have ZOU:= R (R ZaR ZoR 75) ZCE 68
    have ZPU:= R ZNO (R ZAF (R ZGS ZOU 84) 93) 26
    have ZQU:= R ZUO (R ZTO (R (R (R (R ZFU (R (R ZUO (R ZTO (R (R (R (R ZJU (R (R ZWO (R (R ZTO (R (R ZJU (R (R ZWO (R (R ZNO (R ZFU (R (R ZUO (R (R ZTO (R (R ZJU (R (R ZWO (R (R ZNO (R ZFU (R ZUO (R (R (R ZNU (R (R ZdU (R (R (R ZXS (R ZVI (R ZUI (R ZfS (R ZhK (R (R (R (R (R (R (R (R (R (R (R (R ZAF (R ZvS (R (R (R ZOO (R (R (R ZaC (R (R (R (R (R ZAy (R Zxy (R ZwD (R Zvx (R (R (R (R (R (R (R Zgw (R ZLz (R ZHz ZJz 169) 41) 141) Zix 57) ZBx 11) ZcA 45) Zqw 14) ZCx 59) Zly 15) 25) 46) 16) 31) ZuC 171) ZoC 154) ZJD 190) ZqC 160) 184) Zay 30) Zgx 24) 32) (R ZAF (R ZTO (R (R ZNO (R (R (R (R (R ZiU (R (R ZrF (R ZpI (R (R (R (R Zsx (R ZkF (R ZJO (R (R (R (R Zaa ZeG 84) Ztw 20) ZgH 83) ZzR 82) 22) 91) 18) ZDH 86) ZVQ 11) ZoC 154) 94) 75) ZKU 30) 184) ZeR 95) ZrH 92) ZkJ 108) ZPF 80) 26) ZvM 128) 112) 93) 96) Zjw 29) 38) 93) ZZE 88) ZWE 68) ZTE 70) ZRJ 79) ZSJ 47) ZJJ 109) ZLJ 107) ZbF 78) ZdF 10) ZhL 58) ZSy 35) 104) 111) 74) 122) 36) (R ZUO (R ZTO (R (R (R ZJU (R (R ZWO (R ZNU (R (R (R ZdU (R (R ZNO (R ZFU (R (R (R (R ZQO (R (R ZOO (R (R (R ZaC (R (R (R (R (R ZAy (R Zxy (R ZwD (R ZyD (R (R (R (R (R (R (R (R Zpz (R (R (R Zgw (R (R (R (R ZTA (R Ziz (R ZVz (R (R (R (R ZcB (R ZOR ZFw 3) 19) ZNy 35) ZHB 55) ZNC 59) 36) 39) 51) ZYz 172) Zkz 165) ZVA 177) 141) ZbA 45) ZrB 53) 37) ZzC 57) ZEC 50) ZPC 60) Zqw 14) ZTv 6) Zjy 29) Zly 15) 61) 58) 16) 31) ZxC 179) ZsC 166) ZJD 190) ZqC 160) 184) Zay 30) Zgx 24) 32) (R ZTO (R (R ZQO (R (R (R (R ZUO (R (R (R ZJU (R (R ZWO (R ZNU (R (R (R (R ZNO (R ZFU (R (R (R (R ZiU (R ZCU (R (R (R (R (R (R (R ZwD (R ZyD (R (R (R (R ZEL (R ZHL (R (R (R (R (R ZpI (R (R ZUO (R ZTO (R (R (R (R ZFU (R ZJU (R (R ZNO (R (R ZWO (R ZNU (R (R ZdU (R (R ZCU (R ZiU (R (R (R (R (R (R (R ZyD (R (R ZwD (R (R ZHL (R (R (R ZrQ (R (R (R (R (R (R ZEL (R (R ZpI (R (R (R (R (R ZiQ (R (R (R (R (R (R (R (R ZQO (R (R ZCy (R (R (R ZMO (R ZPU (R (R (R (R ZiK (R ZKF (R (R (R (R ZPO (R ZRO (R (R ZZy (R (R ZcP (R ZdP (R ZfP (R ZhP (R ZiP (R ZjP (R ZkP (R (R (R (R (R (R (R (R (R (R ZmP (R (R ZpP (R (R ZtP (R ZoP (R ZwP (R (R ZzP (R ZlP (R ZCP (R (R ZFP (R ZLP (R ZIP ZNP 794) 285) 784) Zfw 29) 774) 14) 764) ZwF 78) 754) 79) 744) ZrP 271) 733) ZnP 270) 723) ZqP 724) ZuP 734) ZxP 745) ZAP 755) ZDP 765) ZGP 775) ZJP 785) ZMP 795) (R ZPP (R ZRP (R ZTP (R ZVP (R ZXP (R ZZP (R ZbQ (R (R (R ZRO (R ZLz (R Zuz (R (R ZHz (R (R ZAv ZIz 129) ZLv 3) 169) ZaA 45) 7) 41) 39) (R (R Zaw (R Zwz Zlz 37) 6) (R (R Zpz Zrz 37) ZOv 6) 7) 47) (R (R (R (R ZoQ (R ZnM (R ZlQ (R (R (R (R ZdQ (R (R ZeQ ZgQ 886) ZjQ 896) 301) ZnQ 907) ZoD 45) ZpQ 918) 307) 125) 309) ZHB 51) ZMB 119) ZFB 53) 55) 875) 865) 855) 845) 835) 825) 815) 805) 713) 703) 692) 682) 671) 661) 258) ZIy 2) 34) ZSy 35) 39) 36) ZVQ 11) ZHI 103) ZMI 100) 75) 104) ZIE 71) ZRJ 111) ZxF 93) 79) 87) Zly 15) Zky 23) 31) ZvU 4) 38) ZxJ 102) ZsC 166) ZlC 148) ZiC 136) ZrC 164) ZuC 171) Zgx 24) 306) ZEC 50) ZmL 107) ZoL 59) ZnL 91) 94) ZzS 88) 116) ZeR 95) ZuJ 109) ZzJ 78) ZqQ 929) ZsQ 939) 313) ZzC 57) (R ZTO (R ZCS (R (R (R (R (R ZiK (R (R (R ZPO (R ZRO (R Zuz ZSy 35) 39) 36) ZHI 103) ZMI 100) 104) ZQv 7) ZjM 111) ZQD 47) ZOD 55) 16) 112) 63) 123) ZPC 60) 58) ZeS 122) 61) ZJD 190) ZKU 30) ZBU 54) ZAJ 46) ZtC 167) ZqC 160) 184) 32) ZrH 92) 43) ZvM 128) 127) 62) ZzT 126) 26) ZkT 90) 124) 44) ZPT 40) ZPF 80) ZkJ 108) 112) 56) (R (R (R (R (R (R Zpz (R ZPU (R (R (R (R ZiK (R (R (R ZKF (R ZPO (R (R ZIx (R ZJx (R (R Zgw (R ZOR (R (R ZTA ZFw 51) ZVA 177) 3) 141) Zhx 29) 25) 19) ZVQ 11) 36) 75) ZMI 100) ZPE 71) 104) ZRJ 111) ZbA 45) ZrB 53) 79) 37) Zqw 14) Zuy 31) Zow 15) ZVv 4) ZTv 6) 16) 94) ZnL 91) ZoL 59) ZmL 107) ZzS 88) 123) 116) ZzC 57) ZEC 50) ZPC 60) 61) 58) ZeS 122) ZlC 148) ZpC 155) ZsC 166) ZJD 190) ZKU 30) 32) 184) ZeR 95) ZrH 92) ZPT 40) 44) 26) ZkT 90) ZBU 54) ZvM 128) 127) 62) ZzT 126) 124) ZPF 80) ZkJ 108) 56) ZAJ 46) ZzJ 78) ZuJ 109) 38) ZxJ 102) 112) 96) 38) ZxJ 102) ZAJ 46) ZPT 40) 44) 26) ZkT 90) 43) ZBU 54) ZvM 128) 127) 62) ZzT 126) 124) ZPF 80) ZkJ 108) 112) 56) 110) ZBU 54) 43) ZvM 128) 127) ZPF 80) ZPT 40) 56) 44) 26) ZkT 90) 62) ZzT 126) 124) ZkJ 108) 112) (R (R (R Zaa (R (R (R (R ZqF (R ZrF (R ZnU (R (R (R ZzR (R (R (R ZcG (R (R (R (R ZXO (R (R ZOO (R (R (R ZHR ZAU 160) Zmy 31) Zay 30) 32) ZkU 96) 63) (R ZTO ZpU 112) 127) ZXQ 19) ZgH 91) 83) ZPG 88) ZAR 18) 86) ZVQ 11) ZdF 10) 82) 75) 74) ZuK 116) ZtH 92) ZCE 68) 84) ZxT 20) ZQC 60) 52) 56) ZPF 80) 44) 26) ZkT 90) 62) ZzT 126) 124) ZkJ 108) 112) ZEU 64) 62) ZzT 126) 124) ZPF 80) ZPT 40) ZkJ 108) 112) 56) (R (R ZVO (R (R (R (R (R ZTO (R (R (R (R (R (R (R ZNO (R ZWO (R (R (R Zaa (R ZOO (R (R (R (R (R ZrF ZOF 80) (R ZqF (R (R (R (R ZfS ZzU 110) ZMU 111) ZuU 127) ZbF 78) 74) 75) ZJM 128) ZSG 88) ZCE 68) 96) 84) ZLx 32) ZMx 20) 62) 26) ZRC 60) ZuH 92) ZzT 126) ZkT 90) ZkJ 108) ZPF 80) 112) (R ZNO (R ZWO (R (R (R (R (R ZXO (R ZOO (R Zaa (R ZDU (R (R (R ZbS ZuJ 109) ZzJ 78) ZSG 88) 110) 84) 96) 127) ZMx 20) ZtE 32) ZKM 128) ZhE 63) 62) 26) 64) ZuH 92) ZzT 126) ZkT 90) 124) ZZT 60) 28) 44) ZPT 40) ZPF 80) ZkJ 108) 112) 56
    have ZRU:= R ZUO (R (R (R (R ZaC (R (R (R ZCy (R ZHA (R (R (R ZMO ZqT 87) ZkA 39) Zky 23) 47) 31) ZvC 176) ZqC 160) 184) Zgx 24) Zsw 16) ZGz 40) 56
    have ZSU:= R Zaa (R ZEL (R (R ZqF ZRI 74) ZCE 68) 122) 84
    have ZTU:= R (R (R ZJO (R ZQO (R ZvS ZGE 70) 102) 86) ZtB 38) ZuB 22
    have ZUU:= R (R (R ZwS (R ZQO (R (R (R ZyI ZFK 118) ZGE 86) ZTE 104) 102) 70) ZdA 38) ZvA 47
    have ZVU:= R ZUO (R ZWO (R (R (R (R (R ZwD (R ZUU ZzA 16) 46) ZvC 176) ZJD 190) ZGz 40) ZTU 54) 62) 56
    have ZWU:= R ZhU Zbw 88
    have ZXU:= R (R (R (R ZCS (R (R (R (R ZHA (R ZcC (R ZyD ZND 61) 55) 47) ZFD 190) ZqC 184) ZOA 176) 160) Zgx 24) Zsw 16) ZGz 40
    have ZYU:= R (R ZQO (R ZWO (R (R (R (R (R ZwD (R ZyD (R ZHA (R (R (R (R (R (R ZOR (R ZMR (R (R ZRR ZFw 19) Zdw 11) 51) 3) Zrw 14) Zpw 15) ZQv 7) ZmD 29) ZEC 50) 16) 61) 58) ZhC 131) ZvC 176) ZsC 166) ZJD 190) 62) 38) ZlA 47
    have ZZU:= R ZMO ZnS 87
    have ZaV:= R ZXO (R ZWO (R ZUO (R (R (R (R (R (R ZOO (R (R (R ZCS ZzQ 160) Zgx 24) Zsw 16) 32) (R ZUO (R ZXO (R (R (R (R (R (R (R (R (R ZWO (R (R ZiS (R (R (R (R (R (R (R (R ZUO (R ZeC (R ZcC (R (R (R ZrR ZZU 95) Zax 23) ZjT 88) 24) 52) 56) (R (R (R ZwD (R ZSO (R (R (R ZbJ (R (R ZEL (R ZAF (R ZqR ZzS 88) 93) 116) ZhF 79) 75) ZAC 60) ZhL 122) 107) 58) ZYU 43) ZJD 190) 184) ZXU 32) (R (R (R (R (R (R (R (R ZUO (R (R ZXO (R (R ZiS (R (R (R (R (R ZSO (R ZcJ (R ZbJ (R (R (R ZAF (R (R ZqR (R (R (R (R ZqF ZrU 74) ZjT 52) Zbw 24) ZVE 68) 88) (R ZXO (R ZUO (R (R (R (R ZCS (R (R (R ZRO (R ZcC (R ZTS ZrO 119) 55) 103) ZqC 184) ZgS 39) 160) Zmy 31) Zgx 24) ZGz 40) 56) 63) 32) 93) ZMC 59) ZhF 79) 75) 123) 107) ZTz 60) ZxA 47) ZQz 43) ZAA 16) 36) ZkJ 108) 63) ZpS 54) 56) ZzJ 78) ZeK 111) ZuJ 109) ZKU 30) ZrH 92) ZgK 128) ZPF 80) 44) ZKU 30) ZrH 92) ZGz 40) ZPF 80) 36) ZkJ 108) 62) ZYR 46) ZpS 54) ZgK 128) ZzJ 78) ZxJ 102) ZuJ 109) ZmU 55) ZeK 111) 63) 56) 96) ZmU 55) ZeK 111) ZpS 54) ZGz 40) 56) 62) 63
    have ZbV:= R ZUO (R ZaC (R ZeC (R ZmU (R ZfU ZHJ 109) 111) 55) 24) 56
    have ZcV:= R ZbG ZAR 82
    have ZdV:= R Zaa (R ZcV ZCE 68) 84
    have ZeV:= R ZUO (R ZaC (R ZeC (R (R (R ZmU (R Zaa (R (R ZaR ZCE 68) ZMU 75) 84) 111) Zfx 20) Zbw 88) 55) 24) 56
    have ZfV:= R (R ZUO (R ZQU (R (R (R (R ZNO (R ZWO (R (R ZXO (R (R ZVI (R ZUI (R (R (R (R ZOO (R (R (R ZCS (R ZqS (R (R (R (R (R ZcC (R ZwS (R (R (R (R (R ZRO ZAI 103) ZLE 71) ZTE 104) ZKB 119) ZIB 39) 70) 55) ZvA 47) ZyA 44) ZqC 184) ZOA 176) 46) 160) Zgx 24) Zsw 16) 32) (R (R (R ZUO (R ZWO (R ZNO (R (R (R ZXO (R (R ZiS (R (R (R (R (R (R (R (R (R ZSO (R ZbV (R (R (R (R (R Zaa (R ZFL (R (R ZaR (R (R ZbG (R ZmK (R (R (R Zsx (R ZvS (R ZLQ ZDD 190) 38) 154) ZTE 70) ZAR 18) 104) 82) ZXI 111) 75) ZCE 68) 123) 84) ZkB 116) ZjT 88) ZcU 60) ZxT 20) 52) 107) (R (R (R (R ZXO (R (R ZiS (R ZUO (R (R (R (R ZeV (R (R (R (R (R Zaa (R ZrR (R ZFL (R (R ZaR (R (R ZtL ZZI 107) ZfH 91) 75) ZCE 68) 123) 95) 84) ZkB 116) ZjT 88) ZcU 60) ZxT 20) 52) (R ZXO (R (R (R ZUO (R (R (R (R (R (R ZaC (R (R (R ZIL (R ZFL ZQI 108) 122) ZkB 116) ZtL 123) 52) ZqO 107) Zgx 24) ZuO 60) ZkO 91) ZGz 40) 56) ZJM 128) ZLC 59) 63) 32) ZLC 59) ZGz 40) 56) 36) ZkJ 108) 63) ZbF 78) ZJM 128) ZrH 92) 43) ZVU 184) (R (R ZNO (R ZWO (R (R ZiS (R ZUO (R (R (R (R ZSO (R ZwD (R (R (R Zsx (R ZbV (R (R (R ZdV ZkB 116) ZjT 88) ZxT 20) 52) 18) ZJD 184) ZDD 154) 190) 107) ZyA 46) ZQz 43) ZGz 40) 56) 36) ZKU 30) 62) 26) ZPF 80) 44) ZKU 30) ZrH 92) ZJM 128) ZGz 40) ZPF 80) 36) ZkJ 108) 63) ZTU 54) ZaV 110) 26) 62) 56) ZdF 10) ZbF 78) 96) ZhL 58) ZTU 54) 74) 122) ZaV 110) 63) (R (R (R ZWO (R (R ZNO (R ZiS (R ZUO (R ZQU (R (R ZdU (R (R (R ZVI (R ZUI (R (R (R (R (R ZOO (R (R (R (R Zxy (R ZqS (R ZUU ZOA 176) 46) 160) Zay 30) Zgx 24) Zsw 16) 32) (R ZUO (R ZWO (R (R ZiS (R ZdU (R (R (R ZNO (R (R (R (R (R (R (R (R ZaC (R (R (R (R (R Zaa (R ZrR (R ZFL (R (R ZaR (R (R (R ZoR ZmL 107) ZaI 79) ZWH 91) 75) ZCE 68) 123) 95) 84) ZkB 116) ZjT 88) ZcU 60) ZxT 20) 52) ZWU 24) ZVU 184) (R ZiS (R (R ZUO (R (R (R (R (R (R ZaC (R ZcC (R (R (R (R (R Zaa (R (R ZaR (R ZbG (R ZcG (R (R ZkF (R ZzR (R ZVS (R (R (R (R ZGG (R ZpI ZkG 94) 85) ZjO 23) ZIE 71) ZFF 95) 87) 86) 79) ZVQ 11) 83) 82) 75) ZCE 68) 84) ZrO 119) ZkB 116) ZjT 88) ZxT 20) 55) 52) (R (R (R ZNO (R (R (R (R (R ZCy (R Zvx (R (R (R (R ZMO (R ZqT ZyT 39) 87) ZBx 11) ZCx 59) Zky 23) 25) 31) ZuC 171) ZoC 154) ZvC 176) ZqC 160) 26) ZQz 44) Zsw 16) 184) Zgx 24) ZkO 91) ZqO 107) ZGz 40) 56) ZPF 80) 36) 32) ZKU 30) ZrH 92) ZGz 40) ZPF 80) 26) ZvM 128) ZQz 44) 43) 36) ZTU 54) 62) 56) 96) ZTU 54) ZdF 10) ZhL 58) 74) 122) (R (R ZiS (R ZdU (R (R ZUO (R (R (R (R ZOO (R (R (R (R Zxy (R (R (R ZHA ZAT 47) ZqC 184) ZOA 176) 160) Zay 30) Zgx 24) Zsw 16) 32) (R (R (R (R (R (R ZdU (R ZUO (R (R (R (R (R (R (R ZOT (R (R (R ZUO (R (R (R ZbS (R (R (R (R (R (R ZaC (R ZAS (R Zaa (R (R (R ZuT ZHv 4) ZrC 164) ZuI 100) 20) 39) 184) ZzS 116) ZSG 84) ZOE 71) Zbw 24) ZVE 68) 88) ZRU 32) ZGz 40) 56) ZQz 44) (R (R (R ZSU ZkB 116) ZcU 60) ZxT 20) 52) 36) ZfK 104) ZuJ 109) ZeK 111) ZzJ 78) ZpS 54) ZYR 46) 56) 43) ZkJ 108) ZKU 30) ZrH 92) ZvM 128) ZPF 80) 96) ZYR 46) ZGz 40) 56) ZQz 44) 43) 36) ZkJ 108) 110) ZQz 44) 43) ZGz 40) 48) 56) 36) 26) ZkT 90) 62) ZzT 126) ZkJ 108) 127) 62) 26) ZzT 126) ZkT 90) ZGz 40) 48) 56) ZkJ 108
    have ZgV:= R ZQO (R ZyI ZKI 104) 102
    have ZhV:= R ZUO (R ZQU (R (R (R (R ZiS (R (R (R ZiS (R (R ZUO (R ZQU (R (R (R ZVO (R (R (R (R ZTC (R (R (R (R (R ZXO (R (R ZyU (R ZkS (R (R (R (R (R (R (R ZNO (R ZMT (R Zaa (R ZJO (R (R (R (R ZmI (R ZjI (R (R (R (R (R ZMO (R Zaa (R ZJO (R ZAQ ZmB 52) 22) 20) 23) ZQG 86) ZSG 84) Zbw 24) ZKG 87) 88) 95) ZMH 94) ZpH 92) ZFM 128) 86) 84) 96) 26) Zdx 22) Zgx 32) Zfx 20) ZYv 16) ZWv 4) ZJQ 90) 126) 24) ZGU 110) 63) (R (R ZiS (R ZQU (R (R ZVO (R (R (R ZUO (R (R ZTC (R (R (R (R (R (R ZkS (R ZVI (R (R ZUI (R (R ZNO (R (R (R (R ZOO (R (R (R Zyy (R (R Zxy (R (R ZaC (R ZbC (R (R (R (R (R ZMO (R (R ZJO (R ZbM (R (R (R (R (R ZAF (R (R (R ZmM (R ZFG (R ZKF (R (R ZuL ZhF 107) ZgH 91) 75) 83) 123) ZIE 71) ZRJ 111) 79) ZML 93) ZLL 109) ZLG 88) ZQK 119) 125) 86) ZjR 118) 87) Zby 94) ZYx 22) Zly 15) Zny 95) 55) 54) ZMS 23) 30) ZMT 63) 31) Zgx 24) Zsw 16) 32) (R (R (R ZUO (R (R ZaC (R (R ZgV (R (R ZJO (R (R ZbM (R (R (R (R ZAF (R ZER (R (R (R (R ZmK (R ZKF ZPE 71) 104) ZnF 75) ZRJ 111) Ziw 15) 92) 79) ZeR 95) ZML 93) ZLL 109) 125) ZMH 94) 86) ZwB 22) 38) ZjR 118) 54) (R (R (R (R (R Zaa (R ZJO (R ZMO (R (R ZER ZYH 95) ZpH 92) 87) 86) 84) Zax 23) Zdx 22) Zfx 20) ZPF 80) 24) 56) ZPF 80) ZsM 128) 96) (R (R ZUO (R (R (R ZaC (R (R (R (R Zaa (R ZOO (R ZjI ZpH 92) 96) 84) Zgx 32) Zfx 20) Zbw 88) 24) ZTU 54) ZZL 94) 56) ZPF 80) 62) ZbF 78) 26) ZsM 128) 74) ZJQ 90) 122) 126) ZIU 110) ZGz 40) ZPF 80) ZdD 160) ZiD 184) 188) ZGT 52) 56) ZVT 59) ZTz 44) 60) ZfV 124) 48) 36) ZkJ 108) 127) ZiD 184) ZaD 148) ZdD 160) 188) ZTz 44) ZVT 59) ZGT 52) 60) ZfV 124) ZGz 40) 48) 56) ZPF 80) 36) ZkJ 108) (R (R ZVO (R (R (R (R ZNO (R ZWO (R (R (R (R Zaa (R ZOO (R (R (R (R (R ZqF (R ZrF (R ZrR (R ZjI (R (R (R (R (R (R (R ZQH (R ZAF (R (R ZVI (R (R ZmK (R (R (R ZvS (R (R ZwD (R (R (R Ztx (R (R ZnU (R ZeG (R (R ZVS (R (R ZXO ZYH 127) ZeV 63) 87) ZkB 52) 83) 116) ZSF 82) 18) ZJD 184) ZDD 154) 190) ZdA 46) 38) ZTE 70) ZhL 58) 104) ZTU 54) 122) ZuJ 110) 109) 86) ZFF 79) ZeH 91) ZMU 111) ZbF 78) ZdF 10) ZqR 93) 94) 95) 75) 74) ZKU 30) ZJM 128) ZSG 88) ZCE 68) 96) 84) Zkx 25) ZLx 32) ZMx 20) 62) 26) ZuH 92) ZzT 126) ZkT 90) 124) ZZT 60) 28) 36) ZPF 80) ZkJ 108) ZGz 40) 48) 56
    have ZiV:= R (R ZWU Zgx 32) ZwM 128
    have ZjV:= R (R (R (R Zaa (R (R (R ZqF (R ZEL ZRI 122) 74) ZuK 116) ZCE 68) 84) ZcU 60) ZxT 20) ZnJ 108
    have ZkV:= R ZDA (R (R ZSO (R (R ZcJ ZIS 111) ZmL 123) 107) ZOz 43) 47
    have ZlV:= R (R ZtS ZkV 44) ZYR 46
    have ZmV:= R ZYF ZDw 19
    have ZnV:= R ZSO (R ZkR ZhF 75) 107
    have ZoV:= R (R (R ZKF (R (R ZlU ZyT 39) ZVQ 11) 75) ZdM 111) ZoL 59
    have ZpV:= R (R ZYy ZDE 100) ZIv 4
    have ZqV:= R ZnV (R (R (R ZRO (R ZrF (R ZpV ZMy 35) 68) 39) ZGF 75) ZZJ 103) 43
    have ZrV:= R ZnV (R (R ZmM (R ZoV ZmL 107) 123) ZqV 111) 43
    have ZsV:= R ZvI (R ZyI ZTE 104) 70
    have ZtV:= R ZSO (R (R (R ZAF (R ZcJ ZUJ 111) 109) ZmL 123) ZnV 79) 107
    have ZuV:= R ZQO ZsV 102
    have ZvV:= R (R ZuV ZvB 118) ZtB 38
    have ZwV:= R (R ZNO (R (R ZUO (R ZQU (R (R (R (R ZNO (R (R (R ZUO (R ZQU (R (R (R ZVI (R ZUI (R (R (R (R (R ZWO (R (R (R ZOO (R (R (R (R ZqS (R Zxy (R (R (R (R ZQO (R Zsx (R ZaC (R ZvQ (R ZsV (R (R (R ZFK (R Zaa (R (R (R ZcV ZPG 88) ZtH 92) ZCE 68) 84) 86) ZkB 116) ZxT 20) 118) 36) 52) 18) 102) ZqC 184) ZFy 154) ZdA 38) 160) 46) Zay 30) Zgx 24) Zsw 16) 32) (R ZUO (R ZWO (R (R ZNO (R (R (R (R (R (R (R (R (R ZaC (R ZcC (R (R (R (R Zaa (R ZWS (R (R ZaR (R (R (R ZFL (R ZbG (R ZcG (R (R (R ZzR (R (R ZVS (R ZSO (R ZkF (R Zsx (R (R (R (R (R (R (R (R (R ZnM ZmU 63) ZoV 125) ZPz 171) ZGF 111) ZIE 71) Ziw 15) ZQz 44) ZQK 119) ZYH 95) 154) 79) 43) 87) ZSF 18) 86) ZnL 91) ZmL 107) 83) 82) 123) ZVQ 11) ZuK 116) 75) ZCE 68) 36) 84) ZjT 88) ZcU 60) ZxT 20) 55) 52) (R (R (R (R ZUO (R ZWO (R (R (R (R ZAD (R ZwD (R (R ZQO (R ZsV (R ZFK (R (R (R ZxI (R (R ZrF (R (R (R ZkI (R (R (R ZeR (R ZkF (R (R ZpR ZUJ 111) ZOL 125) 107) 109) ZFF 79) ZWH 91) 95) (R ZUO (R ZWO (R (R (R ZwD (R (R ZQO (R ZsV (R ZFK (R (R (R (R (R (R (R (R ZCy (R (R ZpI Zsy 95) (R (R (R ZWO (R (R ZUO (R (R ZwD (R (R ZQO (R ZvQ (R ZsV (R ZFK (R (R ZtV (R ZtT ZQz 44) 43) ZDH 93) 86) 118) 36) 102) ZdA 38) 46) ZGz 40) 56) ZnJ 108) 62) ZJD 190) ZvC 176) 94) 31) Zsw 16) ZOF 80) ZrH 92) ZwM 128) ZiV 24) ZqC 160) ZQG 88) 86) 118) 102) ZdA 38) 46) ZJD 190) ZvV 54) 62) 56) 32) ZVQ 11) 75) ZWE 68) 104) ZGE 70) ZQG 88) 86) 118) 102) ZdA 38) 46) 61) ZJD 190) ZnJ 108) ZvV 54) 62) 56) ZOF 80) ZrH 92) ZwM 128) 184) ZKU 30) ZiV 24) ZwM 128) ZrH 92) ZOF 80) ZGz 40) ZnJ 108) 26) ZvV 54) 62) 56) 96) ZvV 54) 62) ZbF 78) ZdF 10) ZhL 58) ZfL 126) 74) 122) (R (R ZNO (R (R (R ZUO (R ZQU (R (R (R ZQU (R (R (R ZNO (R (R (R ZUO (R (R ZWO (R (R ZOO (R (R (R (R Zxy (R (R ZBA ZkV 44) ZOA 176) 160) Zay 30) Zgx 24) Zsw 16) 32) (R ZWO (R ZQU (R (R (R (R ZUO (R (R (R (R (R (R (R (R ZbC (R ZaC (R (R (R (R (R ZRO (R ZJO (R ZQO (R (R (R (R (R (R (R (R ZwI (R ZrR (R ZpI (R (R (R (R (R ZrF (R ZPO (R ZAF (R (R (R (R ZmM (R ZSO (R (R (R (R ZyT (R ZDA ZSA 176) 171) ZQz 44) ZAT 47) ZoL 59) 43) 123) ZhF 107) ZGF 111) ZVQ 11) 79) 36) 75) ZDH 93) Zsw 16) ZJI 100) ZWE 68) 94) 32) 104) ZeR 95) ZGE 70) ZvJ 109) ZCJ 78) ZQG 88) ZMB 119) ZIB 63) 102) 86) 39) ZvB 118) ZtB 38) ZuB 22) ZDS 103) 54) 55) ZjV 52) ZiV 24) (R (R (R (R ZWO (R ZQU (R (R (R (R ZUO (R (R (R (R (R (R (R (R ZNO (R ZWO (R (R (R (R ZQU (R (R (R (R ZUO (R (R ZwD (R (R (R ZTI (R ZEL (R ZHL (R (R (R (R (R ZSO (R (R ZPO (R ZOT (R (R (R ZrF (R ZGJ (R (R ZkF ZyF 79) ZVQ 11) 109) 75) ZJI 102) ZDE 68) 104) 100) (R (R ZGA (R (R (R (R ZrR ZRU 32) ZkB 52) (R ZRO (R (R ZTS ZiM 111) ZhT 119) 103) 95) ZkA 39) 47) ZQz 44) 36) 43) ZnL 91) ZmL 107) ZzS 88) ZbF 78) 123) 116) 74) ZAC 60) ZhL 122) 58) ZGz 40) 56) ZhV 112) ZnJ 108) ZYR 46) 48) ZKU 30) ZwM 128) ZrH 92) 62) 26) ZkT 90) ZOF 80) ZJD 190) ZvC 176) (R (R (R (R ZJO (R ZQO (R (R (R (R (R (R ZwI (R ZrR (R ZpI (R (R (R (R (R ZrF (R ZPO (R ZBA (R ZAF (R (R ZSO ZhF 107) ZQz 43) 79) 44) 36) 75) ZDH 93) Zsw 16) ZJI 100) ZWE 68) 94) 32) 104) ZeR 95) ZGE 70) ZvJ 109) ZCJ 78) ZQG 88) 102) 86) ZvB 118) ZtB 38) ZuB 22) 54) ZvC 176) ZGz 40) 56) ZhV 112) ZnJ 108) ZYR 46) 48) 62) ZOF 80) ZrH 92) ZwM 128) 184) ZwM 128) ZrH 92) ZOF 80) ZGz 40) 56) ZhV 112) ZnJ 108) ZYR 46) 48) 62) 96) 62) ZGz 40) 56) ZhV 112) ZnJ 108) 26) ZkT 90) ZYR 46) 48) (R (R (R (R (R (R ZOO (R (R (R ZlV (R (R (R (R (R Zyy (R (R Zxy (R (R (R (R (R (R (R ZMO (R ZJO (R (R (R (R ZMO (R (R (R (R (R (R ZUO (R (R (R ZaC (R ZbC (R (R (R ZcM (R (R ZAF (R (R ZFG (R ZnV (R (R (R ZPO (R (R (R Zaa (R ZrF (R (R ZYF ZgF 91) ZDw 19) 75) 20) ZDE 68) ZWS 84) 100) ZrV 36) (R (R (R (R (R (R ZHL (R Zaa (R ZmV ZnL 91) 20) 123) ZWS 84) ZRz 60) ZQz 36) ZfL 122) ZqM 128) 44) 43) 83) ZIE 71) 79) ZML 93) 125) ZQK 119) ZjR 118) 55) 54) ZjV 52) ZGz 40) 56) ZnJ 108) ZfL 122) ZqM 128) ZwJ 109) ZEJ 78) 87) (R (R (R ZAF (R (R (R ZcM (R ZGG (R (R ZcC ZQK 55) ZjR 54) 119) 118) ZgG 85) ZML 125) 93) ZLF 79) ZNE 71) 80) (R ZMO (R (R ZUO (R (R (R Zaa (R (R ZaC (R ZbC (R (R (R ZcM (R (R ZAF (R (R ZFG ZmV 83) ZIE 71) 79) ZML 93) 125) ZQK 119) ZjR 118) 55) 54) ZxT 52) 20) ZtH 84) ZmH 91) 56) ZqM 128) 87) 92) ZLG 88) 86) 87) Zby 94) ZYx 22) Zay 62) Zly 15) Zny 95) ZMS 23) 30) ZMT 63) 31) ZvC 184) ZSA 171) ZPA 164) ZOA 160) 176) Zgx 24) Zsw 16) 32) (R (R ZQO (R (R (R ZUO (R (R (R (R (R (R (R (R ZaC (R (R ZJO (R (R ZpI ZQG 88) ZMH 94) 86) ZwB 22) 54) (R (R (R (R (R (R (R ZlV (R (R (R ZhR (R ZxS ZBS 36) 88) Zsw 32) ZVv 4) 16) ZlC 148) ZvC 176) ZGz 40) ZqM 128) ZwJ 109) ZEJ 78) 184) ZjV 52) ZBT 95) ZiV 24) ZrH 92) ZOF 80) ZGz 40) 56) ZnJ 108) ZqM 128) 38) ZBJ 102) 96) ZEJ 78) ZwJ 109) ZqM 128) ZfL 122) 126) ZGz 40) 48) 56) ZhV 112) ZnJ 108) 26) ZkT 90) 110) ZGz 40) 48) 56) ZhV 112) ZnJ 108) 26) ZkT 90) (R (R (R (R (R (R Zaa (R ZOO (R ZWS (R (R (R (R (R (R ZqF (R ZkI (R ZrF (R (R (R (R (R (R ZeR (R (R ZkF (R (R (R (R ZeG (R ZcG (R ZWO (R ZHL (R ZzR (R (R (R (R (R (R Ztx (R (R ZaC ZoC 184) ZvV 54) 154) ZRI 110) ZhL 58) ZKU 30) ZkB 52) ZSF 18) 86) 122) 62) 116) 82) ZmL 123) ZNS 126) ZVS 83) 107) ZVQ 11) 109) ZYH 87) ZFF 79) ZWH 91) ZbF 78) ZdF 10) 75) 95) 74) ZiV 24) ZwM 128) ZOF 80) ZSG 88) ZCE 68) 36) 96) 84) Zkx 25) ZLx 32) ZMx 20) ZNx 60) ZuH 92) 28) ZGz 40) 48) 56) ZnJ 108) 26) ZkT 90
    have ZxV:= R (R ZSR Zmy 31) Zsw 16
    have ZyV:= R ZQO ZOR 38
    have ZzV:= R (R ZXO (R (R (R (R ZTI (R (R ZWO (R (R (R ZNO (R (R (R ZQU (R (R ZUO (R (R (R (R (R (R ZXO (R (R (R (R (R (R (R ZTI (R (R (R (R ZWO (R (R (R ZNO (R (R (R (R (R (R (R (R ZQU (R (R (R (R (R (R (R (R (R ZUO (R (R (R ZBA (R ZDA (R (R (R (R (R (R (R (R ZbJ (R (R (R (R ZRO (R (R ZAF (R ZfI (R ZTS (R (R (R ZJx (R ZIx (R (R (R (R (R ZAS (R (R (R ZQO (R (R (R (R (R (R (R ZQM (R ZRM (R ZjN (R ZfN (R (R (R ZMR Zmw 14) ZCw 51) ZJv 6) 20) 22) 212) 214) ZxN 228) ZbN 210) ZGI 100) ZiN 213) ZeN 211) ZkN 215) 38) ZzN 230) Znx 18) 104) ZxG 85) ZAG 83) ZEG 23) ZvJ 102) 19) 25) ZZM 203) ZJE 71) 119) 87) 109) ZVQ 11) 103) ZAN 231) ZPN 247) ZXR 79) 75) ZCN 235) ZJN 239) ZpA 15) ZnA 39) ZND 55) ZQz 43) ZIS 111) 47) 44) ZSN 248) ZGz 40) 56) ZeO 256) ZKN 240) ZhV 112) ZFN 236) ZnN 218) ZdO 255) ZGN 238) ZYR 46) 48) ZcO 254) ZpN 220) ZrN 222) ZEC 50) ZUN 250) ZXN 252) ZAC 60) 26) ZaO 253) ZnD 125) 62) ZbF 78) ZXM 202) ZdF 10) 74) ZhL 122) ZnJ 108) ZVN 251) ZoN 219) ZtN 223) Zry 31) 63) ZwV 127) ZmN 217) ZXG 89) ZkT 90) (R (R (R ZMR (R (R ZRD (R (R (R ZbJ (R (R (R ZAF (R ZIx (R (R ZyV ZFw 3) ZvJ 102) 19) 109) ZVQ 11) ZXR 79) 75) ZqA 111) ZlA 43) 47) ZGB 55) 51) Zrw 14) Zpw 15) 16) 56) ZYR 46) 48) ZNN 246) ZEC 50) 26) ZkT 90) ZmD 29) 62) ZbF 78) 74) ZhL 122) ZnJ 108) Zry 31) 63) ZwV 127
    have ZAV:= R (R (R (R ZXO (R ZUO (R ZQU (R (R (R (R ZaC (R ZeC (R (R (R (R ZmU (R ZkI (R ZjI (R ZMO (R (R ZnS ZDF 78) ZqJ 109) 87) 94) 95) 111) Zax 23) Zgx 32) Zbw 88) 55) 24) (R ZUO (R (R (R (R (R (R ZNO (R ZWO (R (R ZQU (R (R (R ZXO (R (R (R (R (R (R (R (R (R (R ZwD (R ZyD (R (R (R ZEL (R ZHL (R (R (R (R (R ZkI (R (R (R (R ZtL (R (R ZPO (R ZOT (R (R ZRO (R (R ZRD ZnA 47) ZIB 55) 39) ZGI 103) 104) 100) ZzV 36) 107) Zry 31) ZfH 91) ZqR 93) 95) ZvN 224) ZxV 32) ZMC 59) ZzS 88) 123) 116) ZAC 60) ZhL 122) 61) 58) ZjC 142) ZvC 176) ZpC 155) ZsC 166) ZdE 191) ZJD 190) ZqC 160) ZGz 40) ZnJ 108) 63) ZwV 127) ZYR 46) 48) ZKU 30) 62) 26) ZkT 90) ZLN 244) ZjV 52) ZOF 80) ZrH 92) 56) 184) ZjV 52) ZGz 40) 48) 56) 63) ZwV 127) ZOF 80) ZrH 92
    have ZBV:= R ZCS Zsw 16
    have ZCV:= R Zaa (R ZcG ZXQ 83) 84
    have ZDV:= R (R ZGA ZlA 47) ZQz 44
    have ZEV:= R (R Zaa (R (R (R ZJw ZCE 84) ZIv 4) ZCw 19) 20) ZCE 84
    have ZFV:= R (R ZDv ZFw 19) ZRy 35
    have ZGV:= R (R (R (R (R ZPO (R (R ZJS (R ZOT (R Zaa (R (R (R (R ZRO (R (R ZDA (R (R (R (R ZJw (R ZMR ZCw 51) 19) Zrw 14) Zpw 15) ZVv 4) 16) ZnA 47) 39) Zfx 24) ZGI 103) ZtK 52) 20) 104) 116) ZWS 84) 100) ZGz 40) ZnJ 108) ZvC 176) ZlC 148
    have ZHV:= R (R (R (R (R (R ZAV (R (R (R ZWO (R ZQU (R (R (R ZXO (R (R ZNO (R (R (R ZUO (R (R ZwD (R ZyD (R (R (R ZTI (R (R ZGV (R (R (R (R (R ZUO (R ZNO (R ZXO (R ZWO (R (R (R ZoI (R (R ZwD (R (R ZiQ (R ZyD (R (R ZoQ (R (R ZrQ (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZXO (R ZNO (R ZUO (R (R ZBA (R ZDA (R (R (R (R (R (R (R ZSO (R ZbJ (R ZRO (R ZcJ (R (R (R (R ZTS (R (R ZJx (R ZIx (R ZTK (R (R (R ZAS (R (R ZGJ (R (R ZQH (R ZCV (R (R (R (R (R ZJG (R (R (R ZIw ZfG 84) ZxT 52) ZkG 82) 85) ZAw 23) ZDw 83) ZHv 4) Zfx 24) 20) 86) ZzF 93) 109) ZFI 102) 104) ZJE 71) Znx 18) 87) 19) 25) ZyL 116) 119) ZmF 68) ZVQ 11) ZiF 91) 123) 103) 75) 107) ZPD 31) ZqA 111) ZnA 39) ZMD 59) ZND 55) ZQz 43) 47) 44) ZGz 40) 56) 26) 63) ZpC 155) ZvC 176) ZlC 148) (R (R (R (R (R (R (R ZMR (R Zgw (R (R (R (R ZSO (R (R ZrF (R (R (R (R ZeP (R ZAv (R ZgP (R ZhP (R ZiP (R ZjP (R ZkP (R ZmR (R ZvP (R ZyP (R ZBP (R ZEP (R ZHP (R ZKP (R (R ZLP (R (R ZJO (R ZQw Zxw 18) 22) ZDH 86) 93) ZOP 285) 796) 786) 776) 766) 756) 746) 735) 713) 703) 692) 682) 671) 2) 259) ZFV 3) ZhF 79) ZPR 11) 75) ZEV 68) 107) ZDV 43) Zlw 129) ZdB 52) 141) 51) Zrw 14) Zpw 15) ZYv 24) ZQv 7) ZVv 4) ZTv 6) 16) ZGz 40) ZvC 176) ZlC 148) ZmC 150) ZhC 131) ZlD 45) ZmD 29) ZQP 807) ZSP 817) ZUP 827) ZWP 837) ZYP 847) ZaQ 857) ZcQ 867) ZfQ 877) ZhQ 887) ZkQ 897) ZmQ 908) ZpQ 918) ZqQ 929) ZsQ 939) 313) ZzC 57) 309) ZkD 53) 61) 306) ZEC 50) 58) ZJD 190) 94) ZBV 32) ZqC 160) 62) 63) 26) 56) ZrH 92) ZOF 80) (R ZSO (R (R (R ZQU (R ZUO (R (R (R (R ZXO (R (R (R ZWO (R (R ZyD (R (R ZNO (R ZwD (R (R ZGV (R (R ZSO (R (R (R (R (R (R (R (R ZAV (R (R ZDA (R (R (R (R (R ZbJ (R ZcJ (R ZRO (R (R (R ZTS (R (R ZTK (R ZzV ZSH 93) 87) ZMN 244) 119) ZyL 116) ZiH 91) 103) 123) 75) ZnA 39) ZMD 59) ZND 55) ZIS 111) 47) ZnJ 108) 128) ZdE 191) ZsC 166) ZpC 155) ZjC 142) ZvN 224) ZBV 32) ZqC 160) 107) ZDV 43) 36) ZEC 50) 58) 26) ZkT 90) 61) ZJD 190) 62) ZvC 176) ZYR 46) 63) ZwV 127) ZhV 112) ZGz 40) 56) 48) (R (R (R (R ZMR (R (R (R (R (R ZRD (R (R (R (R ZIx (R ZcJ (R (R (R ZyS ZyL 116) ZGw 83) ZCw 20) 123) 19) ZqA 111) ZKQ 91) ZPR 11) 47) ZEV 68) ZKC 59) ZdB 52) ZGB 55) 51) Zrw 14) Zpw 15) ZYv 24) 16) Zry 31) 107) 95) ZDV 43) 36) ZbF 78) 74) ZEC 50) ZhL 122) 61) 58) ZGz 40) 56) ZhV 112) ZnJ 108) 26) ZkT 90) 63) ZwV 127) ZYR 46) 48) 62) ZOF 80) ZrH 92) 128) ZJD 190) ZdE 191) ZpC 155) ZvC 176) ZlC 148
    have ZIV:= R ZSO (R ZJO (R (R ZXO (R (R ZUO (R (R ZDA (R (R (R (R ZcJ (R ZRO (R (R ZTS (R ZTI (R ZTK (R (R (R (R ZnS (R ZAS (R (R (R ZtG ZGK 118) ZTE 70) ZvJ 102) 104) 109) ZbF 78) ZDG 71) ZxG 85) 87) 74) 119) ZwL 122) 103) 123) ZnA 39) ZND 55) ZIS 111) 47) ZGz 40) 56) ZnJ 108) 63) ZYR 46) 86) 107
    have ZJV:= R ZSO (R ZXO (R (R (R (R ZRD (R (R ZuS (R (R (R ZMO (R ZUw ZOw 21) 23) ZyH 85) ZSH 87) 93) ZMC 123) 59) ZdE 191) ZnC 151) Zry 31) 63) 107
    have ZKV:= R (R ZmU (R ZMO (R ZnS ZqJ 109) 87) 111) ZJB 23
    have ZLV:= R (R ZNO (R (R ZUO (R (R (R (R ZWO (R ZQU (R (R (R ZXO (R (R ZNO (R (R (R ZUO (R ZHV (R (R (R (R ZJO (R ZBD (R (R (R ZOT (R (R ZGV (R Zaa (R (R (R (R ZsG ZGK 118) ZVF 82) Zvw 18) ZTE 70) 20) 50) ZvQ 102) 104) ZWS 84) (R (R ZXO (R ZWO (R (R ZQU (R (R (R ZNO (R ZHV (R (R ZBD (R (R (R (R (R ZUO (R (R (R (R ZoI (R (R (R (R (R (R (R ZAV (R (R (R (R (R ZIV (R (R (R (R (R Zgw (R (R (R (R (R ZQU (R ZUO (R (R (R (R ZXO (R (R (R (R ZSO (R (R (R ZJV (R (R (R ZcJ (R ZTI ZwL 122) 123) (R (R ZSO (R ZXO (R (R (R (R (R (R (R (R (R (R (R ZRO (R ZbJ (R ZcJ (R ZTS (R (R (R (R (R ZTK (R ZIx (R ZCV (R ZnS (R (R ZyV ZvJ 102) ZBw 3) 109) 20) 19) 87) ZyL 116) ZmF 68) ZiH 91) ZVQ 11) 119) 123) 75) 103) ZqA 111) ZnA 39) ZMD 59) ZND 55) ZnJ 108) ZYR 46) ZrH 92) ZsC 166) ZpC 155) Zry 31) 63) 107) Zpw 15) 74) ZqA 111) 47) ZKV 55) ZnJ 108) 107) ZDV 43) ZvC 176) ZYR 46) 63) ZwV 127) ZhV 112) ZGz 40) 56) 48) ZQv 7) ZYv 24) (R (R (R ZQO (R Zoz (R ZtF (R ZOR (R (R (R ZMR ZFV 51) ZVQ 11) ZHy 50) 3) 75) 34) 38) ZbF 74) ZCJ 102) 78) ZPw 149) 141) Zpw 15) ZQv 7) ZVv 4) ZTv 6) 16) ZDV 43) ZGz 40) ZhV 112) ZnJ 108) 128) ZsC 166) ZvC 176) ZhC 131) ZXx 29) Zfy 22) Zgy 14) 95) Zhy 94) ZBV 32) ZqC 160) 56) ZrH 92) ZOF 80) ZlD 45) ZkD 53) 61) Zwx 58) 30) 26) ZkT 90) ZYR 46) 48) ZJD 190) 62) 63) ZwV 127) 36) 61) 86) Zwx 58) Zfy 22) Zhy 94) 30) 56) ZhV 112) ZnJ 108) 26) ZkT 90) 63) ZwV 127) ZYR 46) 48) 62) ZJD 190) (R (R ZxS (R ZBS (R Zaa ZHv 20) 4) 36) ZSG 84) 88) ZlC 148) 56) ZnJ 108) 26) ZkT 90
    have ZMV:= R ZUO (R ZQR (R ZcC (R (R (R (R (R (R ZMO (R Zaa (R ZRO (R (R (R ZbG (R ZGG (R ZzR ZkG 86) 85) 82) ZCE 68) ZJE 71) 103) 84) 87) ZKB 119) ZIB 39) ZkB 116) ZxT 20) ZUR 23) 55) 52) 56
    have ZNV:= R ZMz (R ZNz (R (R ZHz (R ZTA ZWA 177) 169) ZPy 51) 41) 35
    have ZOV:= R (R (R ZWO (R (R ZXO (R (R ZNO (R (R (R ZUO (R ZQU (R (R (R (R (R ZDV (R (R (R (R ZoI (R ZwD (R ZyD (R (R (R (R (R (R (R ZMV (R (R Zaa (R (R ZrF (R (R ZNV (R (R (R (R ZGL (R ZeC ZkB 52) 116) ZmU 55) ZZI 123) ZYI 111) 107) ZVQ 11) 75) ZCE 68) 84) Zfx 20) 24) ZkD 53) ZlD 45) ZzC 57) ZEC 50) ZAC 60) ZhL 122) 61) 58) 94) ZSA 171) ZID 190) ZXU 32) 176) ZLC 59) ZlA 47) ZQz 44) ZGz 40) 48) 56) ZhV 112) ZnJ 108) 26) ZkT 90) 63) ZwV 127) 62) ZOF 80) ZrH 92
    have ZPV:= R ZDA ZND 47
    have ZQV:= R Zsx ZDD 154
    have ZRV:= R ZUO (R (R ZQR ZxT 52) Zfx 24) 56
    have ZSV:= R (R ZUO (R (R (R (R ZcC (R (R ZoI ZMV 94) ZKV 95) 55) Zsw 32) ZYv 24) ZGz 40) 56) ZOF 80
    have ZTV:= R ZSO (R (R ZyT ZLC 59) ZQz 44) 43
    have ZUV:= R (R ZoI (R ZtG ZyH 85) 95) ZDH 94
    have ZVV:= R ZWO (R ZQU (R (R (R ZXO (R (R ZNO (R (R ZUO (R (R (R ZOO (R (R (R ZCS (R (R (R ZDA (R (R (R ZRO (R (R ZcC ZDS 54) ZmU 55) 103) ZqA 111) ZnA 39) 47) ZqC 184) ZOA 176) 160) Zgx 24) Zsw 16) 32) (R ZWO (R ZQU (R (R (R ZXO (R (R ZNO (R (R (R ZUO (R (R (R (R (R (R ZXO (R (R ZUO (R ZQU (R (R (R (R Zaa (R ZWS (R (R (R (R (R ZUO (R ZQU (R (R (R ZXO (R (R (R Zaa (R (R ZrF (R (R ZqF (R (R (R ZAV (R ZWO (R (R (R ZNO (R (R (R (R (R (R ZAV (R (R (R (R (R (R ZQU (R (R (R (R ZXO (R (R (R ZNO (R (R (R (R (R (R (R ZUO (R (R (R (R (R (R ZAV (R (R (R (R (R ZWO (R (R ZQU (R (R (R (R ZXO (R (R (R ZNO (R (R (R (R (R (R (R ZUO (R (R (R (R (R (R ZSO (R (R (R ZyD (R (R (R (R ZBA (R ZDA (R (R (R ZoI (R (R (R (R (R ZbJ (R ZcJ (R ZMV (R (R (R (R ZeC (R (R (R (R (R (R (R (R (R (R (R (R (R ZTI (R (R (R (R Zaa (R (R ZJO (R (R (R (R (R ZbG (R (R (R (R (R (R (R (R (R (R ZTM ZmN 217) ZbN 210) ZiN 213) ZdN 211) ZXG 89) ZAR 18) ZkG 85) ZCV 19) ZXM 202) ZDH 93) 82) ZmF 68) ZdF 10) ZxN 228) ZkN 215) 86) ZjN 214) 84) ZfN 212) ZVN 251) ZMN 244) 74) ZUN 250) ZoN 219) ZZM 203) ZWy 100) Zax 23) Zdx 22) Zfx 20) ZMC 59) ZyL 116) ZwL 122) ZiF 91) ZVQ 11) 52) ZPN 247) ZAN 231) ZXN 252) 24) 123) 75) ZmU 55) ZJN 239) ZnA 39) ZTz 60) 94) ZvN 224) ZIS 111) 47) 44) ZBV 32) ZID 176) ZFD 160) 190) ZZN 253) (R ZQU (R (R (R (R ZSO (R (R (R (R ZAV (R (R (R (R (R ZWO (R (R (R ZXO (R (R (R ZNO (R (R (R (R (R ZUO (R (R (R (R (R (R (R ZoI (R ZMV (R (R (R (R (R Zaa (R (R ZJO (R (R (R (R (R ZrF (R (R (R (R ZuS (R (R (R (R (R (R (R ZAF (R ZbG (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZqF (R ZwD (R ZQV ZdF 10) 190) 74) (R (R ZWO (R (R (R ZNO (R (R (R (R (R (R (R ZTI (R (R (R (R ZSM (R ZUM (R ZBN (R ZxN (R ZuI ZGI 104) 100) 103) 228) 231) ZXM 202) ZdF 10) ZXN 252) 74) ZUN 250) ZAC 60) ZhL 122) ZFN 236) ZnJ 108) ZnN 218) 26) ZkT 90) ZcO 254) 62) ZMN 244) 58) ZbN 210) ZiN 213) ZzN 230) ZPN 247) ZdN 211) ZAR 18) ZkG 85) ZvJ 102) ZmU 55) ZJN 239) ZVN 251) ZCV 19) 82) 109) ZXI 111) ZMC 59) ZyL 116) ZmN 217) ZZM 203) ZhF 79) 123) ZXG 89) ZoN 219) ZPR 11) 75) ZDH 93) ZHQ 91) ZCE 68) ZkN 215) 86) ZjN 214) 84) ZfN 212) Zax 23) Zdx 22) Zfx 20) 24) 94) ZvN 224) (R (R (R ZCS (R ZcC (R ZPV ZOA 176) 55) 160) Zgx 24) ZGz 40) 32) ZaO 253) ZnD 125) ZSN 248) ZGz 40) 56) ZeO 256) ZKN 240) ZhV 112) ZnJ 108) 26) ZkT 90) ZdO 255) 63) ZwV 127) ZGN 238) 62) ZpN 220) ZOF 80) ZrH 92) ZNN 246) 128) ZrN 222) ZuN 223) ZCN 235) 107) ZOV 43) ZLV 184) ZYR 46) 48) 61) 107) ZCN 235) ZOV 43) ZuN 223) ZSN 248) ZGz 40) 56) ZeO 256) ZKN 240) ZhV 112) ZFN 236) ZnJ 108) ZnN 218) 26) ZkT 90) ZdO 255) 63) ZwV 127) ZGN 238) ZYR 46) 48) ZcO 254) 62) ZpN 220) ZOF 80) ZrH 92) ZNN 246) 128) ZLV 184) ZrN 222) (R (R (R (R (R (R (R (R ZeC (R ZcC (R (R (R (R (R (R (R Zaa (R (R (R (R ZJO (R (R ZMO (R (R ZbG (R ZcG (R ZnS (R (R (R (R ZqF (R ZrF (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZGL (R (R ZkF (R ZtG (R (R (R (R (R (R (R ZUM ZxN 228) ZuI 100) ZCN 235) ZVN 251) ZTE 104) ZZI 43) ZMC 59) 70) 107) ZZM 203) 123) ZUN 250) ZXM 202) ZmN 217) ZJN 239) ZGK 118) ZzN 230) ZaO 253) ZiN 213) ZbN 210) ZdN 211) ZVQ 11) ZRI 122) ZdF 10) ZoN 219) ZXG 89) ZqJ 111) ZvJ 102) ZrJ 125) ZwG 85) ZAR 18) ZCV 19) 75) 74) ZUH 91) ZSH 93) ZXH 79) 109) 83) 82) ZCE 68) 87) ZkN 215) 86) ZjN 214) ZMN 244) ZXN 252) 84) ZfN 212) Zax 23) Zdx 22) ZkB 116) ZcU 60) ZxT 20) 24) 52) ZPN 247) ZtN 223) ZvN 224) ZKV 55) Zry 31) ZhI 94) ZiI 32) 95) ZSN 248) ZGz 40) 56) ZeO 256) ZKN 240) ZhV 112) ZFN 236) ZnJ 108) ZnN 218) 26) ZkT 90) ZdO 255) 63) ZwV 127) ZGN 238) ZYR 46) 48) ZcO 254) ZpN 220) ZOF 80) ZrH 92) ZNN 246) 128) ZLV 184) ZrN 222) (R (R (R (R (R ZoI (R (R (R (R (R ZeC (R ZkF (R (R (R (R ZGL (R (R (R ZIx (R (R (R ZBD ZIV 61) ZNA 176) ZED 190) 155) ZZI 43) ZMC 59) 123) ZCV 19) ZkB 116) ZcU 60) 107) 52) ZFF 79) ZeH 91) ZKV 55) Zry 31) 95) Zwx 58) Zfy 22) Zhy 94) Zay 32) 30) ZSV 16) ZhV 112) 26) ZkT 90) ZYR 46) 62) 128) ZbF 78) ZRI 122) 74) ZVQ 11) 75) ZCE 68) 84) ZRV 20) ZLV 184) 63) ZwV 127) ZGz 40) 48) 56) ZOF 80) ZnJ 108) ZrH 92) ZSG 88) 36) 84) ZRV 20) ZLV 184) ZGz 40) 48) 56) ZnJ 108) 63) ZwV 127) (R (R (R (R (R ZRO (R ZJO (R ZQO (R (R (R (R (R (R ZvQ (R (R ZwI (R (R ZrF (R (R (R (R ZDA (R ZSO (R (R (R (R (R ZdS (R ZAF (R (R (R (R Zaa (R ZcG (R ZoI (R ZtG (R ZVS ZwG 87) 85) 95) 83) 84) ZDH 94) ZkB 116) ZxT 20) 93) 52) ZhF 79) ZiF 91) Zsw 32) ZYv 24) 107) 16) ZDV 43) (R (R ZJO (R (R (R (R (R (R ZTV (R (R ZAF ZUV 93) ZhF 79) 107) ZBV 32) ZSA 171) ZOA 160) ZOF 80) ZQG 88) 86) ZVQ 11) 176) (R ZQO (R ZvQ (R ZXO (R ZRO (R (R (R (R (R (R ZDA (R ZSO (R (R (R (R (R Zvz (R (R (R ZRD (R ZVD (R (R (R (R Zgw (R Zjz Zkz 165) 141) ZlD 45) ZkD 53) ZUx 29) 61) 31) (R ZcJ ZMC 123) 59) ZbK 111) 37) ZhF 79) Zrw 14) Zpw 15) ZQv 7) 107) 16) ZDV 43) ZvC 176) ZtC 167) ZdE 191) ZnA 47) 39) 63) 36) 102) 184) 75) ZWE 68) 104) ZGE 70) 36) ZvJ 109) ZCJ 78) ZQG 88) ZnA 47) ZIB 55) 102) 86) 39) ZvB 118) ZtB 38) ZuB 22) ZDS 103) 54) ZrH 92) ZOF 80) ZGz 40) 56) ZhV 112) ZnJ 108) 26) ZkT 90) 63) ZwV 127) ZYR 46) 48) 62) 96) ZGz 40) 56) ZhV 112) 26) ZkT 90) 63) ZwV 127) ZYR 46) 48) 62
    have ZWV:= R (R ZOO (R (R Zaa (R (R (R ZWO (R ZrR (R ZoI (R (R (R (R ZyD (R ZHx ZPD 31) 61) ZCV 19) Zhy 30) ZyL 116) 94) 128) 62) ZCE 68) ZSG 88) 84) ZOF 80) 96) ZMC 59
    have ZXV:= R ZMR ZEC 50
    have ZYV:= R ZWO (R ZwD (R ZyD ZXV 61) 58) 62
    have ZZV:= R (R ZNO (R ZVV (R (R ZOO (R (R (R (R (R Zaa (R (R ZqF (R (R (R (R (R ZrF (R (R (R (R ZWS (R (R (R (R ZWO (R ZQU (R (R (R ZXO (R (R (R ZUO (R (R (R (R (R (R (R (R (R (R (R ZSO (R (R (R (R (R ZUO (R (R ZXO (R (R ZSO (R (R (R (R ZOO (R (R Zaa (R (R (R (R (R (R (R ZWO (R (R (R (R (R (R (R (R ZDA (R (R (R (R (R ZcJ (R (R ZRO (R (R (R ZTS (R (R ZTK (R (R ZAS (R (R (R (R ZGJ (R (R (R (R ZWV (R (R (R (R (R (R (R ZcG (R ZeG (R (R (R (R (R (R (R (R (R ZRM ZrN 222) ZbN 210) ZKU 30) ZLN 244) ZAR 18) ZyL 128) ZkB 52) ZkN 215) ZiN 213) 82) 116) ZeN 211) ZtN 223) ZEG 23) ZxG 85) ZAG 83) Zry 31) 95) ZaO 253) ZrJ 125) ZxN 228) 109) ZzN 230) ZGI 100) ZFI 102) 104) ZJE 71) 87) ZVN 251) 119) ZMC 59) ZPN 247) 103) ZAN 231) 123) ZmU 55) ZJN 239) ZnA 39) ZIS 111) 47) ZSN 248) ZeO 256) ZKN 240) ZFN 236) ZdO 255) ZGN 238) ZcO 254) 62) ZqN 220) ZfN 212) ZvN 224) ZlN 217) ZCE 68) ZSG 88) 84) ZOF 80) 96) ZZM 203) ZNN 246) ZCN 235) 107) ZDV 43) 63) ZGz 40) 56) ZoN 219) (R (R (R (R (R (R (R (R ZoI (R (R (R (R ZYV (R (R (R (R (R ZBD (R (R (R ZMR (R Zgw (R (R (R (R ZJV (R ZQO (R (R (R (R ZRO (R ZTS (R ZTK ZnS 87) 119) 103) ZvJ 109) ZqA 111) ZnA 39) 102) 47) (R (R ZZA ZHy 34) ZEC 58) 38) ZPw 149) ZfB 52) 141) 50) ZkD 53) ZlD 45) 61) Zfy 22) ZXx 29) Zpx 58) Zox 18) 30) (R (R (R Zaa (R ZXO (R ZUO (R (R (R ZHx (R ZRD (R ZCV (R (R (R (R (R ZdC (R ZYy ZrC 164) 184) ZuK 52) ZsK 100) ZwA 44) ZbB 35) 116) 47) 19) ZKC 59) ZGz 40) 56) 63) 84) ZVv 4) ZYv 24) 51) ZKV 55) Zry 31) 95) (R (R ZOO (R ZWO (R (R ZwD (R ZyD (R (R (R (R (R ZMR (R Zgw (R (R (R ZAv (R ZCv (R (R ZQO (R (R ZAF (R (R ZJO ZQw 22) ZDH 86) 93) ZvJ 109) 102) ZIy 38) 34) 2) Zlw 129) ZFV 3) 141) 51) ZmD 29) ZlD 45) Zqx 18) ZEC 50) 61) 58) Zhy 30) 62) 96) ZLx 32) 94) Zrw 14) Zpw 15) ZYv 24) ZQv 7) ZVv 4) ZTv 6) 16) ZhF 79) ZiF 91) 107) ZDV 43) ZhC 131) ZgC 130) ZwC 178) ZmC 150) ZvC 176) ZpC 155) ZdE 191) ZJD 190) ZGz 40) 56) ZhV 112) ZnN 218) 63) ZwV 127) ZYR 46) 48) 62) Zkx 25) ZXN 252) ZNx 60) 36) ZSG 88) ZbF 78) ZVQ 11) 75) ZXM 202) ZdF 10) ZUN 250) ZRI 122) 74) ZCE 68) 84) ZMx 20) ZuH 92) ZnJ 108) ZOF 80) 96) ZLx 32) 28) 26) ZkT 90
    have ZaW:= R ZBV ZLx 28
    have ZbW:= R (R (R ZrR (R ZpI (R ZxV Ziy 30) 94) 32) ZOF 80) ZrH 92
    have ZcW:= R ZUO (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZXO (R (R ZUO (R (R ZbW (R ZPO (R (R ZOT (R (R (R Zaa (R (R ZMO (R ZrS (R (R (R (R ZTw (R (R ZbP ZLB 39) ZJB 63) 55) ZPv 7) ZWv 24) ZAw 19) 4) 23) ZGI 103) 20) ZnS 87) Zry 31) 104) ZWS 84) 100) 95) (R (R (R (R ZXO (R ZUO (R (R (R (R (R ZSO (R ZbW (R (R (R (R (R (R ZjI (R (R ZDA (R (R ZlU ZnA 39) ZIS 111) 47) Zsw 16) 32) ZxR 94) ZTK 119) ZXR 79) ZnS 87) ZKV 55) 95) 107) ZDV 43) ZvC 176) ZqC 160) ZGz 40) 56) 63) ZOF 80) ZrH 92) ZBM 128) 36) 56) ZnJ 108) 63) ZYR 46) ZwJ 109) ZEJ 78) ZBM 128) ZqC 160) ZlC 148) ZnC 151) (R (R (R Zaa (R ZkI (R ZjI (R (R ZxR (R ZrF ZFF 75) 79) ZCE 68) 94) 95) 84) ZLx 32) ZMx 20) 28) ZnJ 108) ZwJ 109) ZjV 52) ZBM 128) ZOF 80) ZrH 92) 56
    have ZdW:= R (R ZXO (R ZUO (R (R (R ZOO (R (R (R (R (R Zyy (R (R (R ZDA (R ZcC (R ZmU ZqA 111) 55) 47) ZqC 184) ZOA 176) 160) Zmy 31) Zgx 24) Zsw 16) ZLx 28) 32) (R (R (R ZXO (R (R ZUO (R (R (R (R (R (R (R ZUO (R ZeC (R ZaC (R ZmU ZfU 111) 24) 55) 56) (R (R ZcW (R (R (R ZxS (R Zaa (R ZMO (R (R ZrS ZHv 4) ZMx 28) 23) 20) 36) ZNG 87) ZSG 84) 88) ZlC 148) 184) ZjV 52) ZBM 128) ZrH 92) ZOF 80) ZGz 40) 56) ZnJ 108) 63) ZwJ 109) ZEJ 78) 96) ZGz 40) 56) 63) ZYR 46
    have ZeW:= R (R ZXO (R (R ZNO (R (R (R ZUO (R ZQU (R (R (R (R ZQU (R (R (R ZXO (R (R ZNO (R (R (R ZUO (R (R ZWO (R ZVV (R (R (R (R Zaa (R ZOO (R ZWS (R (R (R (R ZqF (R ZrF (R (R (R (R ZVV (R (R (R (R ZNO (R (R ZOO (R (R (R Zaa (R (R ZrF (R (R ZqF (R (R (R (R ZWS (R (R (R ZWO (R (R ZXO (R (R ZUO (R ZQU (R (R (R (R (R ZQU (R (R (R (R ZXO (R ZWO (R ZNO (R ZVV (R (R ZOO (R (R (R Zaa (R ZWS (R (R (R ZqF (R (R (R (R (R ZrF (R (R (R (R (R (R (R ZUO (R (R ZoI (R (R ZMV (R (R (R (R ZJO (R (R (R (R ZNO (R ZVV (R (R ZOO (R (R (R Zaa (R (R (R ZoI (R ZUO (R ZQU (R (R (R (R ZXO (R ZWO (R (R ZWS (R ZMV (R (R ZJO (R (R (R (R (R (R (R ZrR (R (R (R ZqF (R (R (R (R ZrF (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZDA (R (R ZSO (R ZuS (R (R (R (R (R (R (R (R (R (R (R ZAF (R (R (R ZbG (R (R (R (R (R (R (R (R (R (R (R ZSM ZbN 210) ZiN 213) ZzN 230) ZaO 253) ZdN 211) ZAR 18) ZkG 85) ZvJ 102) ZrJ 125) ZPN 247) ZCV 19) 82) ZMN 244) ZVN 251) 109) ZoN 219) ZmU 55) ZJN 239) ZAN 231) ZyL 116) ZMC 59) ZhF 79) ZiF 91) ZqA 111) ZnA 39) 123) 107) ZCN 235) 47) ZDV 43) ZSN 248) ZeO 256) ZKN 240) ZhV 112) ZFN 236) ZnN 218) ZdO 255) ZGN 238) ZYR 46) ZcO 254) ZqN 220) ZXN 252) ZNx 60) ZfN 212) ZvN 224) ZlN 217) Zkx 25) ZXM 202) ZdF 10) ZUN 250) ZRI 122) ZZM 203) ZVQ 11) 75) ZNN 246) ZSV 16) ZbF 78) 74) ZCE 68) ZuN 223) 128) ZrN 222) Zhy 30) ZjN 214) ZkN 215) Zax 23) ZDH 93) 86) Zdx 22) 24) 36) ZZV 184) 62) 63) ZwV 127) ZnJ 108) ZGz 40) 48) 56) 94) ZuH 92) ZSG 88) 84) ZMx 20) ZOF 80) 96) ZLx 32) 28) 26) ZkT 90) (R (R (R (R (R (R ZwD (R ZyD (R (R (R (R (R (R (R ZSO (R (R (R ZNV ZLC 59) ZlA 47) ZQz 44) 43) (R (R (R ZAF (R (R (R ZeC (R (R (R ZGL (R ZYV (R (R Znw Zqy 31) ZWV 47) 15) 123) ZdB 51) ZkB 116) 52) ZmU 55) ZqJ 111) 109) ZhF 79) ZiF 91) 107) ZkD 53) ZlD 45) ZzC 57) ZEC 50) Zmw 14) 61) 58) ZSA 171) ZKA 143) ZJA 142) ZNA 155) ZID 190) 176) ZDH 93) 86) Zdx 22) ZRv 7) ZUv 6) 24) Zhy 30) 94) ZGz 40) 56) ZYR 46) ZNx 60) Zkx 25) ZdF 10) ZRI 122) ZVQ 11) 75) ZSV 16) ZZV 184) ZSG 88) ZbF 78) 74) ZCE 68) ZOF 80) 36) 84) ZMx 20) ZuH 92) 96) ZLx 32) 28) 26) 62) 63) ZwV 127) ZkT 90) ZnJ 108) 48) (R (R (R (R (R ZcC (R ZeC (R ZkF (R (R ZjV (R (R (R (R ZGL (R (R (R ZHx (R (R (R ZUD ZIV 61) ZNA 176) ZYD 191) 155) ZZI 43) ZMC 59) 123) ZCV 19) ZhI 94) ZkB 116) 128) Zdx 22) 107) 52) 24) ZFF 79) ZeH 91) ZKV 55) Zry 31) 95) ZSV 16) ZZV 184) ZGz 40) 48) 56) ZhV 112) 63) ZwV 127) 62) ZNx 60) Zkx 25) 36) ZSG 88) ZbF 78) ZRI 122) 74) ZVQ 11) 75) ZCE 68) 84) ZMx 20) ZOF 80) 96) ZLx 32) 26) ZkT 90) ZnJ 108) ZuH 92) 28) (R (R (R (R (R ZRO (R ZJO (R ZQO (R (R (R (R ZAF (R (R ZSO (R ZTV (R ZDV ZSA 176) 171) 43) ZhF 107) 79) ZUV 93) ZGE 70) ZvJ 109) 102) 86) 39) ZvB 118) ZtB 38) ZuB 22) ZDS 103) 54) ZVQ 11) ZbF 78) 75) 74) ZOF 80) ZSG 88) ZCE 68) 36) 96) 84) ZLx 32) ZMx 20) ZuH 92) 28) 62) ZGz 40) 56) ZhV 112) ZnJ 108) 26) ZkT 90) 63) ZwV 127) ZYR 46) 48) (R (R (R ZTI (R ZQO (R ZdW (R (R ZJO (R (R ZOO (R (R (R (R (R Zyy (R (R (R (R ZtS (R ZDA (R (R (R (R ZSO (R ZbJ (R ZRO (R (R ZcJ (R (R (R (R (R (R ZTS (R ZbC (R (R ZTK (R (R ZjV (R ZIx (R (R ZCV ZyL 116) ZLG 88) 19) 128) ZxT 20) 87) ZMC 59) 52) 119) ZmF 68) ZnF 92) ZlF 80) ZVQ 11) ZpL 91) 123) ZmU 55) 103) 75) 107) ZqA 111) ZnA 39) ZOz 43) 47) 44) ZqC 184) ZOA 176) ZGy 155) 160) Zmy 31) Zgx 24) Zsw 16) ZLx 28) 32) (R (R ZQO (R ZUO (R ZdW (R (R ZJO (R (R ZXO (R (R (R (R (R (R (R (R ZpI (R ZjI (R (R (R ZbC Zgx 24) ZKV 55) ZcW 184) 32) 95) ZjV 52) ZQG 88) ZMH 94) ZBM 128) ZrH 92) ZOF 80) ZGz 40) 63) ZEJ 78) 86) ZwB 22) 54) 56) 38) ZBJ 102) 96) 86) ZwB 22) 54) 38) 74) ZBJ 102) ZfL 122) 126) ZYR 46) ZGz 40) 48) 56) ZhV 112) ZnJ 108) 26) ZkT 90) 63) ZwV 127
    have ZfW:= R Znw ZMv 7
    have ZgW:= R (R (R ZNO (R (R ZMR (R (R Zux (R ZMw ZEx 19) 25) Zvw 18) 50) ZKC 51) 26) ZlC 148) ZoC 154
    have ZhW:= R (R (R (R ZUO (R (R (R Zaa (R (R (R ZnU (R ZeG (R (R (R (R (R (R ZRM ZkN 215) ZiN 213) ZLN 244) ZBG 23) ZwG 85) ZkB 52) 83) 116) ZcN 210) ZAR 82) 84) ZfN 212) ZSN 248) 56) ZqN 220) ZoN 219) ZeH 91
    have ZiW:= R (R (R ZWO (R ZJS (R (R (R ZQO (R ZLQ ZKU 30) 38) ZAL 128) ZvQ 102) 116) 62) ZOF 80) ZrH 92
    have ZjW:= R Zaa (R (R (R (R ZrR (R ZoI (R (R ZnU ZoG 82) ZAL 116) 94) 128) ZOF 80) ZrH 92) ZCE 68) 84
    have ZkW:= R ZwD ZQV 190
    have ZlW:= R (R (R (R Znw (R ZDA ZKA 176) 143) ZpA 47) ZYv 16) ZRv 7
    have ZmW:= R ZDA ZqA 47
    have ZnW:= R (R (R ZBD (R ZpR (R ZmW ZID 176) 111) 190) ZQL 125) ZMR 61
    have ZoW:= R (R ZmU (R (R ZMO (R ZRO (R ZnS ZTJ 109) 103) 87) ZIB 39) 111) ZJB 23
    have ZpW:= R ZaO (R ZZN ZnD 61) 125
    have ZqW:= R Ztx ZDD 154
    have ZrW:= R ZwD ZqW 190
    have ZsW:= R ZUO (R ZQU (R (R (R (R ZNO (R (R ZXO (R (R ZVI (R ZUI (R (R (R (R ZWO (R (R (R ZOO (R (R (R (R (R Zyy (R (R (R (R (R ZMO (R Zsx (R (R ZQR (R Zaa (R (R (R (R ZcV ZMG 88) ZtH 92) ZCE 68) ZuK 116) 84) 52) ZRV 20) 18) 87) ZqC 184) ZFy 154) (R (R (R (R Zyy ZzQ 160) ZJB 55) Zoy 31) ZnE 64) 23) Zay 30) 160) Zmy 31) Zgx 24) Zsw 16) ZLx 28) 32) (R (R ZXO (R (R (R ZVI (R (R ZWO (R (R ZUO (R (R (R ZUI (R (R (R (R (R (R (R (R (R (R ZNO (R (R (R (R (R (R ZQU (R (R (R (R (R (R (R (R (R Zaa (R ZWS (R (R (R ZrF (R (R (R (R (R ZUO (R (R ZXO (R ZWO (R (R (R Zaa (R (R (R (R (R (R (R (R (R (R (R ZNO (R (R (R (R (R (R (R Zaa (R (R ZUO (R ZWO (R (R (R (R ZeC (R ZcC (R (R Zaa (R (R ZWO (R ZNO (R ZUO (R ZeC (R ZcC (R (R (R ZnU (R ZoI (R (R ZkW Zhy 30) ZAR 18) 94) 82) Zgx 32) ZkB 116) 24) 52) 56) 26) 62) ZSG 88) 84) (R (R (R (R (R ZnU (R ZoI (R ZJO (R ZQO (R ZsV ZoG 118) 102) 86) 94) 82) ZdA 38) Zdx 22) Zgx 32) ZkB 116) 46) 24) 52) (R Zaa (R (R (R ZmU (R (R (R ZMO (R (R ZRO (R (R ZGG (R ZFG (R (R ZkF (R (R ZAF (R (R (R ZpI (R (R ZnU ZAL 116) ZzR 82) 128) ZgG 86) ZwH 94) 93) ZTJ 109) 107) ZgH 91) 83) 85) ZJE 71) 103) ZGF 79) 87) ZKB 119) ZIB 39) 111) ZJB 23) ZSG 88) 84) 55) ZGz 40) ZvV 54) 62) 56) ZSG 88) 84) (R (R (R (R (R (R ZkF (R (R (R ZeC (R ZcC (R (R (R ZXO (R (R Zaa (R ZUO (R ZWO (R (R ZNO (R (R ZeC (R ZcC (R (R (R (R (R (R ZnU (R ZMO (R (R ZnS (R (R ZkW (R (R ZnW ZlW 15) Zgy 14) 30) ZSH 93) 109) ZAR 18) 87) 82) Zax 23) ZYv 16) ZdB 51) ZfB 50) ZkB 116) 24) 52) ZGz 40) 26) ZvV 54) 62) 56) 84) Zry 31) 63) ZFF 79) (R (R (R (R (R (R (R (R (R ZnU (R ZcG (R (R (R (R ZJO (R (R ZMO (R (R ZQO (R (R (R (R (R (R (R ZsV (R (R (R ZaF ZGE 70) ZPG 88) (R (R (R (R (R (R (R (R (R ZjI (R (R ZRO (R (R (R (R ZVM ZIN 239) ZWN 251) ZnA 47) ZwL 123) 39) ZBN 231) 128) ZsN 222) ZmN 217) ZFI 103) ZoG 94) ZXG 89) ZiN 213) ZbN 210) ZxN 228) 104) 118) ZSH 93) ZdN 211) ZzG 71) ZwG 85) ZAR 18) (R ZQO (R (R ZuI (R ZxI ZQE 70) 68) ZJI 104) 102) 100) 102) ZyN 230) 87) ZkN 215) 86) ZjN 214) ZvN 224) ZCV 19) 83) 82) ZMN 244) ZXN 252) ZdA 38) Zax 23) Zdx 22) Zgx 32) ZkB 116) ZcU 60) 46) 24) 52) ZPN 247) ZoW 55) 107) ZoN 219) ZtN 223) ZFF 79) ZeH 91) Zry 31) 95) ZSN 248) ZeO 256) ZKN 240) ZFN 236) ZnN 218) 26) ZdO 255) ZHN 238) ZcO 254) ZTN 250) ZXM 202) ZNN 246) ZpW 253) ZqN 220) ZfN 212) ZSG 88) 84) ZRV 20) ZvV 54) 62) 63) ZGz 40) 56) ZZM 203) (R (R (R (R (R (R (R (R (R Zaa (R (R (R ZUO (R ZWO (R (R ZXO (R ZNO (R (R (R Zaa (R (R (R (R (R ZWO (R ZNO (R ZrR (R ZoI (R (R (R ZnU (R ZwD (R ZqW ZAR 18) 190) 82) Zhy 30) ZAL 116) 94) 128) 26) 62) ZOF 80) ZrH 92) ZCE 68) ZSG 88) 84) (R (R (R (R ZkF (R (R ZeC (R ZcC (R (R (R (R (R (R (R ZnU (R ZMO (R (R ZnS (R (R ZrW (R ZnW Zgy 14) 30) ZSH 93) 109) ZAR 18) 87) 82) ZlW 15) Zax 23) ZYv 16) ZdB 51) ZfB 50) ZkB 116) 24) 52) ZoW 55) 107) ZFF 79) ZeH 91) Zry 31) 95) ZGz 40) 26) 63) ZvV 54) 62) 56) ZrH 92) ZCE 68) 84) ZVQ 11) (R (R (R ZQO (R ZsV (R ZFK (R ZjW (R (R (R (R (R ZxI (R (R (R ZkF (R (R (R (R (R ZRO (R (R (R ZeC (R ZcC (R (R (R (R (R (R (R ZnU (R (R (R (R (R (R (R (R (R (R ZjI (R (R ZVM (R ZWN ZwL 123) 251) ZiN 213) 128) ZsN 222) ZbN 210) ZdN 211) ZlG 85) ZoG 94) ZAR 18) ZkN 215) ZjN 214) ZCV 19) 82) ZMN 244) ZIN 239) Zax 23) Zdx 22) ZkB 116) ZnA 47) 24) 52) ZPN 247) ZxN 228) 39) ZBN 231) ZoW 55) ZJI 100) ZFI 103) 107) ZoN 219) ZtN 223) 104) ZFF 79) ZeH 91) Zry 31) ZGE 70) 95) 86) 118) 102) ZyN 230) ZdA 38) 46) ZlN 217) ZvN 224) ZXN 252) Zkx 25) ZLx 32) ZNx 60) 28) ZZM 203) ZVQ 11) 75) ZSG 88) ZCE 68) 36) 84) ZfN 212) ZRV 20) (R ZUO (R ZWO (R (R ZNO (R (R (R ZiW (R (R ZNO (R ZUO (R ZWO (R (R (R ZiW (R ZXO (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZUO (R ZNO (R ZXO (R ZWO (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZUO (R ZNO (R ZWO (R (R (R (R (R (R (R (R (R (R ZrR (R ZoI (R (R (R Zvx (R ZwD (R ZAD (R Zsx (R (R (R (R (R (R ZrQ (R ZQO (R ZlP (R ZoQ (R (R ZsV (R (R ZFK (R (R (R (R (R ZxI (R (R ZLP (R (R (R ZrF (R ZRO (R (R ZnU (R (R ZTV (R (R (R (R ZcP (R ZiQ (R ZdP (R (R ZfP (R (R ZhP (R (R ZiP (R (R ZjP (R (R ZkP (R (R ZnP (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZoP (R ZfW Zqy 31) 15) ZmR 16) ZsP 271) ZvP 735) ZyP 746) ZBP 756) ZEP 766) ZHP 776) ZKP 786) ZOP 796) ZQP 807) ZSP 817) ZUP 827) ZWP 837) 724) ZYP 847) 713) ZaQ 857) 703) ZcQ 867) 692) ZfQ 877) 682) ZhQ 887) 671) ZkQ 897) 661) 306) 258) ZhF 79) Zvw 50) Zuw 2) 107) ZnA 47) 20) ZVQ 11) 39) 75) ZFI 103) ZWE 68) 285) ZmQ 908) 104) ZDH 93) ZpQ 918) ZqG 70) ZoG 82) 86) ZqQ 929) 118) ZsQ 939) 309) 270) 102) 313) ZkD 53) ZgA 14) ZdA 38) Zix 57) Zhx 29) 18) 61) 46) 25) Zhy 30) ZAL 116) 94) 128) ZvV 54) ZOF 80) ZrH 92) ZJD 190) ZoC 154) ZkC 143) ZuC 171) ZaW 32) ZqC 160) 62) 26) 56) (R (R (R (R ZXO (R (R (R (R (R (R (R (R (R ZWO (R ZNO (R (R ZwD (R ZBD (R (R (R (R ZKU (R (R ZSO (R (R (R ZaJ (R ZcJ (R (R (R (R (R ZDA (R ZGA (R (R (R (R (R Zgw (R (R (R (R (R (R (R (R Zaa (R (R ZnU (R ZcG (R ZIx (R (R ZVS (R (R (R ZnS (R ZMR (R (R (R ZZA (R ZRO (R Zuz ZTy 35) 39) 34) ZfB 52) ZTJ 103) 50) 109) ZLD 55) ZKC 51) 87) ZAR 18) 59) 83) 82) ZCV 19) 84) ZpC 155) ZtC 167) ZwC 178) Zry 31) ZeH 91) (R (R (R ZIx (R ZJx (R ZRD (R (R (R (R ZMR (R ZAv (R ZZA ZJy 34) 2) 50) Zlx 18) ZBw 3) ZaB 51) 55) 25) 19) ZgW 59) ZxT 52) 20) Zlw 129) 141) Zpw 15) ZYv 24) ZQv 7) ZVv 4) 44) 16) ZqA 47) ZeH 91) ZmF 68) ZVQ 11) 111) 75) ZwL 123) ZAL 116) 107) ZlD 45) 128) Zgy 14) ZXx 29) ZDV 43) 61) 30) ZGz 40) 26) 62) ZOF 80) ZrH 92) ZJD 190) ZdE 191) ZpC 155) ZvC 176) ZwC 178) Zry 31) 63) (R (R (R (R ZQO (R ZsV (R ZFK (R (R ZxI (R (R (R (R ZrF (R (R ZRO (R (R (R (R (R (R (R ZTV (R (R (R ZRD (R (R ZSD (R (R (R (R (R (R (R (R (R ZcJ (R (R Zvx (R Zsx (R (R ZbK (R (R (R (R (R (R ZfI (R ZhW (R (R (R (R ZgW (R ZfW Zpw 16) 15) ZHv 4) ZxT 52) Zfx 24) 20) 87) ZdN 211) ZmN 217) ZzF 93) ZEx 19) Zjx 89) 109) ZaO 253) 18) 25) ZrN 222) 111) ZWN 251) ZCN 235) ZXN 252) ZnD 125) ZuD 30) ZMC 123) ZLC 43) ZHC 60) 61) ZIN 239) 59) ZPN 247) ZZM 203) 107) ZnA 47) ZIB 55) ZFF 79) ZeH 91) ZVQ 11) ZxN 228) 39) ZBN 231) 75) ZJI 100) ZFI 103) ZWE 68) 104) ZGE 70) 86) 118) 102) ZyN 230) ZgA 14) ZdA 38) 46) ZtN 223) Zry 31) 95) ZeO 256) ZKN 240) ZFN 236) ZnN 218) ZdO 255) ZHN 238) ZcO 254) ZTN 250) ZXM 202) ZNN 246) ZvV 54) ZOF 80) ZrH 92) ZdE 191) ZoC 154) ZkC 143) ZuC 171) ZvN 224) ZaW 32) ZqC 160) 62) 63) 26) 56) (R (R (R (R (R Zaa (R (R (R ZrF (R (R (R (R (R (R (R Zaa (R (R ZrF (R (R (R ZiW (R ZWO (R ZwD (R ZBD (R (R (R (R (R ZKU (R ZSO (R ZoI (R (R (R (R (R ZcG (R (R ZcJ (R ZVS (R ZHx (R (R ZnS (R (R (R ZDA (R ZGA (R (R (R (R ZRO (R Zuz (R ZMR (R (R ZZA ZTy 34) ZUy 52) 50) 35) 39) Zpw 15) ZQv 7) ZTJ 103) 44) 16) ZLD 55) ZKC 51) 109) ZqA 47) 59) 87) 111) ZCV 19) 83) Zry 31) ZKQ 91) ZwL 123) ZAL 116) 95) 107) 128) Zgy 14) Zhy 94) Zox 18) ZDV 43) 61) 30) 62) 36) Zkx 25) ZVQ 11) 75) ZCE 68) 84) ZMx 20) ZOF 80) ZrH 92) (R (R (R ZQO (R ZsV (R ZFK (R (R ZxI (R (R (R (R ZRO (R (R (R (R (R (R ZjW (R (R (R ZRD (R ZSD (R (R (R (R (R (R (R (R (R (R Ztx (R (R (R ZMO (R (R (R ZTw ZLB 55) ZNv 7) Zax 24) 23) ZhW 87) ZaO 253) 18) ZrN 222) ZWN 251) ZCN 235) ZdN 211) ZnD 125) ZuD 30) ZMC 123) ZLC 43) Zzx 19) 61) 59) ZtN 223) Zry 31) 95) ZIN 239) ZPN 247) ZnA 47) ZIB 55) ZxN 228) 39) ZBN 231) ZJI 100) ZFI 103) 104) ZGE 70) 86) 118) 102) ZyN 230) ZdA 38) 46) ZZM 203) ZVQ 11) 75) ZCE 68) ZlN 217) 84) ZXN 252) Zkx 25) ZMx 20) ZNx 60) 28) ZGz 40) ZeO 256) ZKN 240) ZFN 236) ZnN 218) ZdO 255) ZHN 238) ZcO 254) ZTN 250) ZXM 202) ZNN 246) ZOF 80) ZrH 92) ZdE 191) ZpC 155) ZtC 167) ZvC 176) ZnC 151) ZoC 154) ZwC 178) ZvN 224) ZaW 32) ZqC 160) 63) 36) ZJD 190) ZvV 54) 62) 56) 26) (R (R (R (R (R (R Zaa (R ZJO (R ZMO (R (R ZAQ ZHv 4) ZMx 28) 23) 22) 20) ZjT 52) ZNG 87) ZQG 86) ZSG 84) Zbw 24) 88) 36) ZlC 148) ZJD 190) 26) ZvV 54) 62) 56) 184) ZqN 220) ZrH 92) ZOF 80) ZSN 248) ZGz 40) 48) ZeO 256) ZKN 240) ZhV 112) ZFN 236) ZnN 218) 26) ZkT 90) ZdO 255) ZHN 238) ZbF 78) ZcO 254) ZTN 250) ZhL 58) ZXM 202) ZdF 10) 74) ZNN 246) ZvV 54) 56) ZpW 253) 62) ZfL 126) 122) ZeW 110) ZnJ 108) 63) ZwV 127) 96) ZvV 54) 62) ZdF 10) ZhL 58) ZfL 126) 74) 122) ZeW 110) 63) ZwV 127) 26) ZkT 90) ZnJ 108) ZGz 40) 48) 56
    have ZtW:= R (R ZVO (R (R (R ZwR (R ZGA (R (R (R (R Zaa (R ZRO (R (R (R ZcG (R ZTS (R ZvF (R (R ZVS ZOK 87) ZgH 91) 75) 119) 83) ZSG 88) ZCE 68) 103) 84) ZkA 39) ZmA 111) ZQx 20) 47) 28) ZvC 176) ZiD 188) 60) ZOF 80
    have ZuW:= R ZVO (R (R ZSC ZZT 28) ZHU 58) 60
    have ZvW:= R (R ZVO (R (R ZUO (R ZQU (R (R ZWO (R (R ZkS (R (R (R (R (R (R ZSO (R ZPO (R ZSI (R (R (R (R ZXC (R (R (R ZtT (R ZaC ZYv 24) 16) ZiD 184) ZhD 176) 188) ZRS 58) ZgB 52) ZIC 59) 122) 36) 43) ZeF 74) ZmJ 100) ZgJ 107) ZUz 44) ZvV 54) 108) (R ZWO (R (R ZVO (R (R ZQU (R ZUO (R (R (R ZQU (R (R ZWO (R (R ZVO (R ZUO (R (R ZOO (R (R (R (R (R ZVO (R ZOO (R (R ZUO (R (R ZQU (R (R (R (R (R (R ZaC (R (R (R (R (R (R ZWC (R ZDA (R ZXO (R ZSO (R (R ZcJ ZYJ 111) ZJC 123) 107) 127) 47) 59) ZwR 43) ZMT 63) ZvC 176) ZiD 188) ZqC 160) 184) ZHU 58) ZGT 52) ZGz 40) ZhV 112) Zsw 16) 48) Zgx 24) 56) ZPx 28) 32) 60) ZsW 124) (R (R (R ZSO ZHT 43) ZgJ 107) ZUz 44) 108) ZPx 28) Zsw 16) 32) (R ZWO (R (R ZVO (R ZUO (R ZQU (R (R (R (R ZQU (R (R ZWO (R (R ZVO (R (R ZUO (R (R (R (R ZQU (R (R ZWO (R (R ZVO (R (R ZUO (R (R (R (R (R (R ZXO (R (R ZWC (R (R (R (R ZBD (R ZaC (R ZeC (R ZPV ZYv 16) 55) 24) 61) ZiD 184) ZhD 176) ZKD 190) 188) ZHC 59) 63) (R ZUO (R (R (R (R ZWO (R (R (R ZVO (R (R (R (R ZWC (R ZSC (R ZSO (R (R (R (R ZcJ (R ZPO (R (R (R ZGJ (R ZqF ZbF 74) 78) ZDE 68) ZqJ 109) 100) 111) ZwQ 102) ZTz 36) ZsL 123) 107) 44) 59) ZwR 43) ZYR 46) ZZT 28) 60) (R (R (R ZwD (R ZaC (R (R (R (R ZbR (R ZJO ZNH 86) 94) Zdx 22) Zgx 32) Zbw 88) 24) 30) ZiD 184) ZKD 190) 188) ZGz 40) 62) ZYR 46) ZOF 80) ZGT 52) 56) 127) ZZT 28) ZHU 58) ZGT 52) ZGz 40) 56) ZhV 112) 60) ZsW 124) 62) ZYR 46) 48) ZOF 80) (R (R (R (R ZSO (R ZPO (R (R (R ZXO (R (R (R ZDV (R (R (R (R ZaC (R ZeC (R (R ZmU (R ZkI (R (R ZcK ZJF 79) ZqJ 109) 95) 111) Zbw 88) 55) 24) ZiR 32) ZvC 184) ZhD 188) 176) ZlA 47) ZNM 128) 63) (R (R ZUO (R ZVO (R ZPO (R (R (R (R ZSO (R (R (R (R (R (R ZaC (R (R (R (R (R ZHT (R ZbR (R ZJO (R (R ZNO ZHH 90) ZNx 26) 86) 94) 28) Zdx 22) Zgx 32) Zbw 88) ZYv 16) 24) ZtW 184) ZGz 40) ZOF 80) ZUz 44) ZeF 74) 43) ZgJ 107) ZxK 116) ZgB 52) 36) 60) 56) ZmJ 100) 127) ZgB 52) 36) 43) ZmJ 100) ZgJ 107) ZUz 44) 108) ZGz 40) 56) ZhV 112) 60) ZsW 124) 62) ZYR 46) 48) ZOF 80) (R (R (R (R ZNO (R Zaa (R (R (R (R ZaC (R (R ZVO (R ZUO (R (R (R ZNO (R Zaa (R (R (R ZWC (R ZaC ZiD 184) 188) Zfx 24) ZAC 58) 20) 26) ZpH 84) ZnH 90) 56) 60) (R (R (R (R ZSC (R ZSO (R (R ZJS ZTz 36) ZhJ 108) 107) 44) ZIC 43) ZiD 188) ZwK 116) 59) 184) ZhB 52) Zfx 24) ZAC 58) 20) 26) ZpH 84) ZnH 90) ZsH 28) 92) ZGz 40) 48) 56) 60) ZsW 124) 62) 96) 56) 60) ZsW 124) 62) ZYR 46) 48) (R (R (R (R (R ZQO (R ZRO (R ZJO (R (R (R ZwI (R (R (R (R (R ZPO (R (R (R (R ZuW (R (R ZSO (R ZwR (R (R (R (R ZNO (R Zaa (R ZbG ZRF 82) 84) 90) ZRx 92) ZQx 20) ZNx 26) 28) 43) ZgJ 107) 108) (R (R (R (R (R ZBA (R ZGA (R (R (R ZYy (R ZbC Zsz 55) 35) ZYv 24) ZVv 4) 47) 16) ZiD 184) ZhD 176) ZeD 164) ZGz 40) 188) ZxK 116) ZgB 52) 36) ZJI 100) ZZE 88) ZWE 68) ZYE 80) 104) ZGE 70) ZwQ 44) 86) 39) 102) ZuB 22) ZDS 103) ZvB 118) ZtB 38) 54) ZYR 46) 56) 48) ZhV 112) 60) ZsW 124) 62) 110) 62) ZGz 40) 48) 56) ZhV 112) 60) ZsW 124
    have ZwW:= R ZhR ZtM 128
    have ZxW:= R (R ZpI ZtM 128) ZBT 95
    have ZyW:= R (R (R (R (R (R Zaa (R ZOO (R ZJO (R ZMO (R (R (R (R ZoI ZnS 95) ZMH 94) ZOF 80) ZpH 92) 87) 86) 96) 84) Zax 23) Zdx 22) Zgx 32) Zfx 20) Zbw 88
    have ZzW:= R (R (R ZAF (R ZRO (R (R (R ZtG (R ZMO ZgG 87) 85) ZLB 23) ZGH 94) 39) 93) ZGI 103) ZTE 70
    have ZAW:= R ZIT (R (R (R ZBA ZYQ 176) ZVv 16) ZXv 40) 4
    have ZBW:= R ZvW (R (R ZVO (R (R ZQU (R ZUO (R (R (R ZUO (R ZvW (R (R (R (R (R ZQO (R (R ZQU (R (R (R ZVO (R (R (R (R ZTI (R (R ZNO (R (R (R ZaC (R ZbC (R (R (R (R ZJO (R (R ZOO (R (R (R ZXO (R ZMT (R ZmU (R ZmW ZOA 176) 111) 160) 63) (R ZJO (R (R (R (R (R ZVO (R (R ZOO (R (R ZVO (R ZNO (R (R (R (R ZtS (R (R (R Zyy (R (R Zxy (R (R ZTC (R (R ZMO (R (R (R (R (R ZAF (R (R (R ZQQ ZgG 85) ZML 125) ZWG 89) 93) ZGx 91) ZCx 25) ZnV 79) Zby 94) 87) Zny 95) 59) ZwR 43) 30) ZMS 23) 31) ZhD 188) ZOA 160) 176) ZwJ 109) ZEJ 78) ZNx 28) 26) 60) Zsw 16) 32) (R (R (R ZPO (R (R ZOT (R ZzW ZnV 79) 104) ZxS 88) 100) ZRz 43) ZTz 36) 44) 60) ZyW 24) ZEJ 78) ZwJ 109) ZGT 52) 86) 127) Zsw 16) 32) (R ZUO (R (R (R ZVO (R (R (R (R (R (R (R (R (R (R (R ZXO (R (R (R ZmU (R (R (R ZRO (R ZMO (R (R ZAI (R ZGG (R (R (R ZrF (R ZAF ZGF 79) 75) ZgG 93) ZWE 68) 85) 104) ZJE 71) 87) 103) ZJB 23) ZKV 95) 111) ZKB 119) ZIB 39) 63) ZxW 127) ZwJ 109) ZEJ 78) ZOF 80) ZMH 94) ZQG 88) (R (R (R ZJS (R (R (R ZXO (R (R ZmU (R ZTC (R (R ZGA ZhD 176) ZqA 47) 188) 111) ZHC 59) 63) (R (R (R (R (R ZVO (R (R (R ZlI (R ZcM (R (R (R ZtS (R ZAF (R (R ZnV ZwR 43) ZhD 188) 79) 176) ZML 93) Zsw 16) 125) 32) ZtM 128) ZBT 95) 60) ZWI 122) ZwJ 109) ZEJ 78) ZOF 80) 127) ZTz 44) 36) ZwK 116) ZpH 84) 92) ZQG 88) ZMH 94) ZGz 40) 60) ZYR 46) ZGT 52) 56) 96) 86) ZwB 22) ZtB 62) ZjR 118) 55) 54) (R ZVO (R (R ZNO (R (R (R (R (R (R (R (R (R (R (R ZSO (R (R ZOO (R (R (R Zyy (R (R (R (R Zxy (R (R ZMO (R ZXO (R ZcJ (R (R (R (R (R (R ZJO (R ZAF (R ZWC (R (R (R (R ZQQ ZWG 89) Zmx 25) ZML 125) ZgG 85) 58) 93) 86) ZrL 91) ZsL 59) ZnV 79) Zby 94) ZYx 22) 123) 127) 87) Zny 95) 30) ZIS 111) ZMT 63) ZMS 23) 31) Zgx 24) Zsw 16) 32) (R (R ZVO (R (R ZNO (R (R (R (R ZSO (R (R (R (R ZVO (R (R (R (R ZSO (R (R (R ZPO (R (R ZOT (R (R (R (R ZrF (R ZRO (R (R (R (R ZXO (R (R (R (R ZcJ ZbK 111) ZvL 123) ZnA 47) ZHC 59) 63) ZxW 127) ZxR 94) ZhF 79) 39) 75) ZKQ 91) ZGI 103) ZDE 68) 104) ZxS 88) 100) (R (R (R (R ZVO (R (R (R (R (R ZtS (R ZTC (R (R (R (R (R ZXO ZwW 127) ZBS 88) ZHC 63) Zsw 32) ZVv 4) 59) 16) ZTz 44) ZwJ 109) ZEJ 78) ZNx 28) 60) ZiD 188) ZvC 176) ZlC 148) 36) ZwJ 109) 107) ZwR 43) ZiD 188) ZNx 28) 60) ZGT 52) ZOF 80) (R (R (R ZbJ (R ZaJ (R (R ZvL ZeJ 127) ZJC 59) 123) 111) ZnF 75) ZkH 91) 92) 107) ZwR 43) ZiD 188) ZNx 28) 26) ZcF 90) 60) ZGT 52) 96) 107) ZwR 43) ZvC 176) ZiD 188) ZqC 160) ZGz 40) ZYR 46) ZwJ 109) ZEJ 78) ZGT 52) ZNx 28) 26) ZcF 90) 60) 184) ZNx 28) 26) ZcF 90) 74) ZGT 52) ZGz 40) ZhV 112) 60) ZsW 124) ZYR 46) 48) ZWI 122) 38) ZBJ 102) ZyW 24) ZEJ 78) ZwJ 109) 126) 56) (R (R (R (R ZSO (R ZPO (R (R (R (R ZOO (R (R ZAW ZPx 28) Zsw 16) 32) (R (R ZUO (R ZVO (R ZPO (R (R (R (R ZSO (R (R (R (R (R (R (R ZQO (R (R (R (R (R ZaC (R ZbC (R (R ZJO (R (R (R (R ZXO (R (R ZDV (R (R ZwR (R (R ZoI ZRx 92) ZiR 32) 28) ZhD 188) 176) ZKV 95) 63) (R (R ZUO (R ZVO (R (R ZPO (R (R (R ZSO (R (R (R (R (R (R ZxW (R ZlI (R (R ZAW Zsw 16) ZsH 28) 32) 92) ZtM 128) ZBT 95) ZYR 46) ZUz 44) ZIC 59) 43) ZgJ 107) ZgB 52) 36) ZmJ 100) 60) 56) ZOF 80) 127) ZQG 88) ZMH 94) 86) ZwB 22) 55) 54) (R ZVO (R (R (R ZwR (R (R (R ZXO ZtW 127) ZRx 92) ZDV 63) 28) ZvC 176) ZiD 188) 60) 184) ZOF 80) ZGz 40) ZYR 46) 38) ZBJ 102) ZyW 24) ZEJ 78) ZwJ 109) ZUz 44) ZeF 74) 43) ZgJ 107) ZxK 116) ZgB 52) 36) 60) 56) ZmJ 100) 96) ZgB 52) ZIC 59) 36) 43) ZmJ 100) ZgJ 107) ZUz 44) 108) ZYR 46) 56) 48) ZhV 112) 60) ZsW 124) 126
    have ZCW:= R ZfR ZxR 94
    have ZDW:= R (R (R ZVO (R (R ZSC (R ZWC (R ZSO (R (R (R (R (R ZXO (R ZaJ (R (R (R (R ZCW ZnF 92) ZNS 109) ZnV 79) ZtM 128) 75) 127) ZxS 88) ZJC 123) ZHC 63) ZTz 36) 107) 59) 44) ZwR 43) 60) ZbF 78) ZOF 80
    have ZEW:= R ZUO (R (R ZaC (R (R (R (R ZbR (R ZJO ZMH 86) 94) Zdx 22) Zgx 32) Zbw 88) 24) (R (R ZUO (R (R (R ZuV (R (R ZJO (R (R ZbM (R (R ZfR ZQG 88) ZLL 109) 125) ZMH 94) 86) ZwB 22) 38) ZvV 62) ZjR 118) 56) ZtM 128) 54) 56
    have ZFW:= R ZUO (R (R ZbC (R (R (R ZmU (R (R ZRO (R (R ZMO (R (R ZAI (R (R ZPO (R (R ZCA (R ZGA (R (R ZXy Zmz 34) ZVv 4) 46) 16) ZTz 44) 36) ZGI 100) 104) ZJE 71) 87) ZqA 47) 103) ZJB 23) 111) ZKB 119) ZdS 39) 55) ZGz 40) 56
    have ZGW:= R (R ZXO (R ZjI (R ZoI (R (R (R ZpR (R ZRD ZqA 47) 111) Zry 31) ZRL 125) 95) 128) 63) ZpH 92
    have ZHW:= R (R ZSO (R ZVO (R (R (R ZIT ZYv 16) ZWv 4) ZUz 44) 60) 43) ZgJ 107
    have ZIW:= R ZUO (R ZQU (R (R ZUO (R ZQU (R (R (R (R ZVO (R ZvW (R (R (R (R ZvW (R (R ZVO (R (R ZUO (R ZQU (R (R (R ZVI (R (R (R ZUI (R ZNO (R (R (R (R (R ZOO (R (R (R (R ZaC (R ZbC (R (R ZuV (R (R ZXO (R (R ZMT (R ZWC ZdD 188) 160) ZHC 59) 63) (R ZUO (R (R ZJO (R (R ZOO (R (R (R ZVO (R (R (R (R (R ZJO (R (R ZVO (R (R ZSC (R ZSO (R (R (R (R ZPO (R (R ZOT ZzW 104) ZxS 88) 100) ZNS 109) ZTz 36) ZnV 79) 107) 44) ZwR 43) 60) ZGT 52) 86) (R (R (R (R Zyy (R (R Zxy (R (R (R ZMO (R (R (R (R (R ZJS (R ZOT (R ZwK (R (R (R ZFG (R ZsG ZaG 82) 83) ZTE 70) ZPE 71) 84) 104) 116) (R (R (R ZCA (R ZqT (R ZBA (R (R (R (R (R (R Zgw ZZx 14) ZVx 29) (R Zaw (R (R (R ZAv ZGv 2) ZEv 3) Zlw 129) 4) 141) Znz 6) Ztz 7) ZZz 45) 46) 39) 47) ZTz 44) Zsw 16) 36) ZLG 88) ZQK 119) Zby 94) 87) Zly 15) Zny 95) 30) ZMS 23) 31) ZhD 176) ZZC 136) ZdD 160) 188) ZGz 40) ZGT 52) ZNx 28) 60) Zsw 16) Zgx 24) 32) ZjR 118) 86) ZwB 22) 56) 127) 38) ZjR 118) 55) 54) (R ZUO (R ZOO (R (R (R ZVO (R ZNO (R (R (R (R (R (R Zyy (R (R (R Zxy (R (R ZSC (R ZWC (R ZMO (R ZXO (R (R (R ZSO (R (R (R (R ZJO (R (R (R ZJS (R ZOT (R Zux (R ZAF (R ZwK (R (R (R ZvG ZgG 85) ZAR 82) ZTE 70) 84) 93) 18) 104) 116) ZxS 88) ZNS 109) 86) ZCx 25) ZTz 36) ZnV 79) 107) Zby 94) ZYx 22) 127) 87) 59) 44) ZwR 43) 30) ZMT 63) ZMS 23) 31) ZoC 154) ZiD 188) ZqC 160) ZGT 52) ZNx 28) 26) 60) Zsw 16) Zgx 24) 32) 56) 184) Zgx 24) Zsw 16) 32) (R ZVO (R (R (R ZUO (R (R (R ZDW (R (R (R (R (R (R (R ZXO (R (R (R ZUO (R (R ZaC (R ZeC (R (R ZyW (R (R ZmU (R ZRO (R (R (R ZCA (R ZSO ZRz 43) 44) ZTJ 107) ZqA 47) 103) 111) ZIB 39) 109) ZYv 16) 55) 24) ZGz 40) 56) (R (R ZuV (R (R ZJO (R (R (R ZFW (R (R (R (R ZyW (R Zaa ZGW 84) 109) ZXB 55) Zgx 32) Zfx 20) 24) ZQG 88) ZMH 94) 86) ZwB 22) 38) ZjR 118) 54) ZHC 59) 63) (R (R ZVO (R (R ZUO (R (R (R ZEW (R (R Zaa (R (R (R ZJS (R ZaC (R ZbC (R (R (R (R (R ZIw (R (R (R ZJw (R ZSC ZaD 188) 148) (R (R (R ZMO (R (R ZJO (R (R (R ZFG (R (R ZsG ZLE 70) ZMH 94) 71) ZYH 95) ZQK 119) 86) ZDw 83) 87) Ztw 22) Zww 82) 19) ZrS 23) 18) ZBS 88) ZjR 118) ZHv 4) ZTz 44) 55) 54) 36) Zfx 24) ZwK 116) 20) ZpH 84) 92) ZGz 40) ZGT 52) 56) ZNx 28) 60) ZOF 80) 127) ZiD 184) ZhD 176) ZeD 164) ZaD 148) ZeE 191) 188) ZOF 80) ZGT 52) 56) ZbF 78) ZNx 28) 60) 96) ZNx 28) ZbF 78) ZdF 10) 26) 74) ZLS 58) ZJQ 90) 122) ZGT 52) ZGz 40) 48) 56) ZhV 112) 60) ZsW 124) 126) ZBW 110) (R (R (R (R (R ZSO (R ZPO (R ZSI (R (R (R (R (R ZXC (R ZNO (R (R (R (R (R (R (R ZaC (R (R ZuV (R (R ZXO (R (R ZOO (R (R ZDT ZrT 87) Zsw 16) 32) (R ZUO (R (R ZVO (R (R ZPO (R (R (R ZaC (R (R ZuV (R (R ZJO (R (R (R (R ZUO (R (R ZVO (R (R ZPO (R (R (R ZaC (R (R (R (R ZuV (R (R ZJO (R (R ZbM (R (R (R (R (R ZSO (R (R ZEW (R (R (R ZlI (R Zaa (R (R ZIT ZHv 4) Zsw 16) 20) 32) ZpH 84) ZeR 95) 92) ZUz 44) 43) ZgJ 107) ZOF 80) ZQG 88) ZLL 109) 125) ZMH 94) 86) ZwB 22) 38) ZtM 128) ZvV 62) ZjR 118) 54) ZHW 24) ZgB 52) 36) ZmJ 100) 60) ZGz 40) 56) (R (R (R ZEF ZLH 94) ZFE 70) Zhw 14) 78) ZOF 80) ZeF 74) 86) ZwB 22) 38) ZjR 118) 54) ZHW 24) ZgB 52) 36) ZmJ 100) 60) ZGz 40) 56) 96) 127) ZFW 63) 38) ZjR 118) 54) ZHW 24) ZNx 28) ZiD 184) ZhD 176) ZeD 164) ZdD 160) 26) 188) ZiL 90) ZRS 58) ZgB 52) ZIC 59) 122) 36) 43) ZeF 74) ZmJ 100) ZgJ 107) ZUz 44) 108) ZBW 110) 126) 60) ZsW 124) ZhV 112) ZGz 40) 48) 56) (R (R (R (R (R (R ZVO (R ZOO (R ZWO (R ZXO (R (R (R (R (R (R (R ZNO (R (R ZVI (R Zaa (R (R (R (R (R (R (R ZQO (R ZwW (R ZmI (R (R (R ZxS (R (R ZJO (R ZMO (R (R (R (R (R ZAQ ZnR 148) ZJv 6) Ztw 18) ZwB 54) ZHv 4) 23) 22) ZPH 30) 36) ZNG 87) ZQG 86) 94) 88) 38) ZMx 28) ZjV 52) ZBT 95) ZEJ 78) ZwJ 109) ZBJ 102) 20) 110) (R (R (R (R (R (R ZOO (R ZWO (R ZXO (R (R (R (R (R (R ZkI ZwM 128) ZqH 92) (R ZjI (R ZVI (R (R ZxR ZwJ 109) ZaI 79) 110) 94) 95) ZfL 122) ZSG 88) ZOF 80) 127) 126) 96) ZBE 128) ZmE 63) ZsE 62) ZAE 32) ZnJ 108) 84) 26) ZiV 24) ZfL 122) ZrH 92) ZOF 80) ZkT 90) ZnJ 108) 127) 126) 96) 124) ZBE 128) ZmE 63) ZsE 62) ZAE 32) ZvE 60) 64) 48) 56
    have ZJW:= R ZQO (R ZWO (R (R ZJO (R (R (R ZQw (R (R (R Zaa ZVR 84) Ztw 20) ZEK 118) 18) ZJv 6) ZAB 54) 22) ZOI 104) 62) 38
    have ZKW:= R (R (R (R ZMO (R ZJO (R Zaa (R (R (R (R ZVR (R ZpI (R ZbG ZoG 82) 94) 118) ZoK 116) ZCE 68) ZnS 95) 84) 86) 87) Zex 20) Zcx 22) ZZw 23
    have ZLW:= R ZXO (R (R ZpT ZJB 23) ZIB 39) 63
    have ZMW:= R ZMO (R ZGG (R ZIG (R (R ZrF (R (R ZkF ZgH 91) ZVQ 11) 75) ZME 68) 83) 71) 87
    have ZNW:= R (R ZQO (R (R (R ZJO (R (R (R ZeL (R ZRw (R (R (R Zaa (R ZFS ZHv 4) 20) ZSw 148) ZoK 84) 150) 116) ZJv 6) ZEK 118) 22) ZjG 21) ZgG 86) 38) ZOG 88
    have ZOW:= R Zaa ZmV 20
    have ZPW:= R (R (R ZTO (R ZiS (R (R (R (R (R ZQO (R (R ZhK (R (R ZiK (R (R ZWO (R (R (R ZOO (R (R (R (R ZfC (R ZLW (R (R ZTO (R (R (R (R ZhK (R ZiK (R (R ZiS (R (R (R (R ZRO (R ZAF (R (R ZMO (R (R (R (R ZIG (R ZMW (R (R ZOW ZtH 84) ZmH 91) 92) 83) ZNW 85) ZdI 95) ZOG 88) 87) ZLB 23) 93) 39) ZRJ 79) ZOJ 103) ZBR 107) 36) ZqJ 109) 111) 110) ZOI 104) ZPF 80) ZGM 128) 112) ZWB 119) 127) 55) Zay 30) ZLx 28) Zgx 24) 32) (R (R (R (R (R ZYS (R (R (R ZfC (R ZLW (R (R (R ZYS (R (R (R (R (R (R ZRO (R ZAF (R ZpI (R (R (R (R ZMO (R (R ZIG (R ZeL (R (R ZYF ZoK 84) ZhO 19) 116) 83) ZEK 118) 87) ZwH 85) ZDH 86) ZLB 23) 94) 93) 39) ZeR 95) ZRJ 79) ZOJ 103) ZOI 104) ZxO 119) 32) ZUG 88) ZGM 128) 127) 55) ZlO 91) ZfU 24) 32) ZrH 92) ZUG 88) ZPF 80) ZGM 128) 96) ZBU 54) 62) ZqJ 109) 111) ZzJ 78) 110) ZCz 40) 38) ZGR 102) ZOI 104) ZGM 128) ZPF 80) 36) 112) ZnJ 108) (R ZTO (R (R (R (R (R ZhK (R (R (R ZiK (R (R ZWO (R (R ZiS (R (R (R (R (R ZOO (R (R (R ZHR (R (R (R (R (R ZXO (R ZMO (R (R (R ZAF (R ZZK (R (R ZaL (R Zaa (R (R (R (R ZEK (R (R ZyQ (R ZIG ZDw 83) 19) ZgG 85) 86) ZHv 4) Zex 24) ZES 54) 20) 118) ZGQ 84) 116) 93) ZOG 88) ZRJ 79) 87) 127) ZfT 119) Zky 23) Zny 95) Zmy 63) 31) Zay 30) ZLx 28) 32) (R (R ZiS (R (R (R (R (R (R ZYS (R (R (R (R ZYS (R (R ZWO (R (R (R (R (R (R ZQO (R (R ZJW (R (R (R (R ZYS (R (R ZWO (R (R (R (R ZwD (R ZyD (R (R (R (R (R ZEL (R (R Zaa (R (R (R (R ZyQ (R ZMO (R (R (R (R ZAv (R ZpI (R (R (R ZTA (R ZAF (R (R ZXO ZRJ 127) ZkD 63) 79) 53) ZDH 93) ZUA 177) 94) 129) ZnS 95) ZCw 51) ZBw 3) 87) 19) ZrS 23) ZNQ 2) ZHv 4) 20) ZoK 84) 116) ZEC 50) ZzC 57) ZAC 60) ZhL 122) 61) 58) ZJD 190) ZlC 148) ZKU 30) 62) ZLx 28) 32) ZUG 88) ZGM 128) (R (R (R (R ZYK (R ZaL (R Zaa (R (R (R ZCy (R (R ZyQ (R (R (R ZMO (R (R ZlT (R (R (R ZXO (R (R ZSD ZMR 61) ZtA 47) 63) ZNK 55) ZJK 127) 39) ZCw 51) 87) Zqw 14) Zow 15) 19) ZrS 23) 16) ZHv 4) ZfT 31) 20) 119) 116) ZVR 84) ZzB 50) ZES 118) 54) 86) ZOI 104) 38) ZqC 160) ZdE 191) ZlC 148) ZmC 150) ZKU 30) 62) ZLx 28) 32) ZUG 88) ZGM 128) ZKW 24) 32) ZrH 92) ZUG 88) ZOI 104) ZPF 80) ZGM 128) 36) ZnJ 108) 96) (R (R (R (R (R (R ZTO (R ZiS (R (R (R (R (R ZQO (R (R ZhK (R (R (R ZWO (R ZiK (R (R (R ZOO (R (R (R (R Zxy (R ZHR (R ZwD (R ZyD (R (R (R (R (R (R (R (R (R (R Zpz (R ZXO (R ZOR (R (R (R ZdU (R (R ZLR ZFV 51) Zdw 11) 43) ZrB 53) ZbA 45) 3) 127) 37) ZEC 50) ZzC 57) Zjy 29) Zmy 63) Zqw 14) Zow 15) ZQv 7) ZVv 4) ZTv 6) 61) 58) 31) 16) Zay 30) ZLx 28) Zgx 24) 32) (R (R (R (R (R (R ZYS (R (R (R (R (R ZEL (R (R (R Zaa (R (R (R ZJw (R ZMO (R (R (R ZIG (R ZFG (R ZpI (R (R ZAF ZIE 79) ZwH 93) 94) 71) 85) ZnS 95) ZhO 83) 87) 19) ZrS 23) ZHv 4) 20) ZWK 119) ZoK 84) 116) ZLx 28) ZuR 122) ZyO 60) ZfU 24) 32) ZrH 92) ZUG 88) ZqJ 109) ZJD 190) ZlC 148) 96) ZBU 54) 111) 62) ZAJ 46) ZzJ 78) 110) ZCz 40) 38) ZGR 102) ZOI 104) ZGM 128) ZPF 80) 36) 112) ZnJ 108) ZqC 160) ZJD 190) ZsC 166) ZhC 131) 56) ZlC 148) ZqC 160) 36) ZGR 102) 62) ZqJ 109) 111) ZAJ 46) ZzJ 78) 110) ZOI 104) ZnJ 108) ZPF 80) ZGM 128) 112) 184
    have ZQW:= R ZWO (R (R (R (R (R (R (R ZAF (R ZpI (R (R ZJW (R (R (R (R Zaa (R ZGS ZHv 4) 20) ZVR 84) ZSw 148) ZEK 118) 150) ZDH 86) 94) 93) ZeR 95) ZRJ 79) ZOI 104) ZUG 88) ZKU 30) ZGM 128) 62
    have ZRW:= R (R (R (R ZpI (R ZXO (R ZlT (R (R ZYS (R (R (R ZiS (R (R (R ZAF (R (R (R (R (R ZSO (R ZrF (R (R (R (R (R (R ZXO (R (R (R Zaa (R (R (R ZCy (R (R (R ZIw (R ZJw (R (R ZRD (R ZTD (R (R (R (R ZAv (R (R ZMQ ZjD 57) ZNB 53) 129) ZBw 3) ZCw 51) Zvw 50) 61) 55) ZNQ 2) 19) 18) ZZD 191) ZDy 148) 160) Zay 30) Zex 24) 20) Zmy 31) ZjE 64) 63) (R (R (R Zuz (R ZRD ZbE 191) 167) (R (R ZaL (R (R ZGG ZSB 23) ZnG 85) 118) ZTB 119) 55) ZQv 7) 16) ZCE 84) ZIv 4) ZMy 35) ZLC 59) 68) 43) ZIF 71) ZPJ 103) ZGF 75) ZMJ 107) 79) ZDH 93) ZOI 104) 36) ZLx 28) Zmy 31) 32) ZtA 47) 39) 63) 94) ZnS 95) ZPF 80) ZUG 88
    have ZSW:= R ZTO (R (R (R (R (R ZhK (R (R (R ZiK (R (R (R ZYS (R (R (R ZGQ (R ZrF (R ZqF (R ZSK (R (R (R (R (R ZkF (R ZEL ZmO 60) 91) ZKJ 107) ZRI 122) ZGF 79) ZVQ 11) 103) 74) 75) 119) ZoK 116) ZCE 68) 32) ZUG 88) ZqJ 109) 111) ZrH 92) ZzJ 78) 110) ZOI 104) ZnJ 108) ZPF 80) ZGM 128) 112
    have ZTW:= R ZMO (R ZTO (R (R (R (R (R ZhK (R (R (R ZiK (R (R (R ZYS (R ZXO (R (R ZiS (R (R Zaa (R (R (R ZrS (R (R (R ZCy (R ZTw ZQv 7) 16) ZWw 151) ZDy 160) 148) ZAw 19) ZHv 4) 20) ZSW 84) 36) Zmy 31) 63) 32) ZUG 88) ZqJ 109) 111) ZrH 92) ZzJ 78) 110) ZOI 104) ZnJ 108) ZPF 80) ZGM 128) 112) 23
    have ZUW:= R (R ZRO (R ZWO (R ZOO (R (R (R (R (R ZAy (R (R (R Zuz (R Zxz (R ZwD (R ZyD (R (R (R (R (R (R (R (R ZpD (R ZTA ZsD 177) 189) ZPL 125) ZEC 50) ZzC 57) ZbA 45) ZOB 53) ZRB 51) ZSB 63) 61) 58) 37) 55) ZFD 190) ZAz 167) 160) ZNv 7) Zky 31) ZLx 28) Zay 30) 32) 62) 39) Zjw 29
    have ZVW:= R (R Zaa (R (R ZyQ (R (R (R (R ZTA (R ZAv ZUA 129) 177) ZCw 51) ZBw 3) ZNQ 2) 19) ZHv 4) 20) ZoK 84
    have ZWW:= R (R ZtL (R (R (R ZRD (R ZRO (R (R (R ZMO (R ZZK ZOG 88) 87) ZTB 119) ZSB 23) 39) 55) ZKJ 103) ZNJ 47) 107) ZMC 59
    have ZXW:= R ZAF (R ZpI ZDH 94) 93
    have ZYW:= R (R ZXW ZeR 95) ZRJ 79
    have ZZW:= R (R ZMO (R ZzD (R (R ZXO ZjD 63) ZJK 127) 61) 87) ZzC 58
    have ZaX:= R (R (R (R (R ZYS (R (R (R ZMO (R ZJO (R ZRW ZYW 127) 86) 87) Zcx 22) ZZw 23) 32) ZrH 92) ZPF 80) ZGM 128) Zbw 88
    have ZbX:= R ZVR (R ZGQ (R ZUQ (R ZbG (R (R ZaF ZpG 70) ZCG 71) 82) 83) 119) 118
    have ZcX:= R (R ZTO (R (R (R (R (R ZhK (R (R ZiK (R (R ZWO (R (R ZiS (R (R (R (R ZKR (R ZYK (R (R ZEK (R (R ZXO (R (R ZMO (R (R (R ZSK (R Zaa (R (R (R (R ZAF (R ZFL (R (R ZpI ZhT 95) ZDH 94) 123) 93) ZmB 60) ZPJ 79) ZKJ 107) 20) 103) ZSW 84) ZUB 55) 23) (R (R (R (R (R ZpI (R (R (R ZAF (R (R ZWR (R ZtF (R (R (R Zaa ZmT 20) ZRI 122) ZCE 84) 74) 68) ZGF 75) 79) ZqG 70) ZDH 93) 94) ZnS 95) ZnJ 108) ZqJ 109) ZrH 92) 87) 63) ZYW 127) 86) ZES 54) 118) 119) ZjV 56) ZrH 92) ZUG 88) 36) ZGR 102) 62) ZqJ 109) 111) ZzJ 78) 110) ZOI 104) ZnJ 108) ZPF 80) ZGM 128) 112) ZpK 116
    have ZdX:= R Zaa ZtH 84
    have ZeX:= R (R ZjV (R ZdX ZxT 20) 92) ZnJ 108
    have ZfX:= R (R ZEL ZAC 60) ZhL 122
    have ZgX:= R (R (R (R ZXO (R ZMO (R ZJR ZOG 88) 87) 127) ZfT 119) Zky 23) Zmy 63
    have ZhX:= R ZWO (R ZwD (R (R (R ZJO (R ZYK ZRG 88) 86) ZES 118) ZtR 22) 54) 62
    have ZiX:= R (R ZNO (R (R ZIW (R ZTO (R (R (R (R (R ZiS (R ZiK (R ZhK (R (R ZWO (R (R (R (R ZQO (R (R (R (R ZTO (R ZiS (R (R (R (R (R ZQO (R (R ZhK (R (R ZiK (R (R ZWO (R ZNO (R (R (R ZNO (R (R ZTO (R (R (R (R (R ZQO (R (R ZhK (R (R ZWO (R ZiS (R (R ZNO (R (R ZTO (R (R (R (R (R ZhK (R (R (R ZWO (R (R ZiK (R ZiS (R (R ZOO (R (R (R (R ZXO (R (R ZAy (R (R (R (R ZwD (R ZyD (R (R (R (R (R (R (R ZEL (R ZJL (R ZWW ZmH 91) 123) 92) ZVW 116) ZkD 53) ZEC 50) ZzC 57) ZAC 60) ZhL 122) 61) 58) ZZD 191) ZFD 190) ZDy 148) 160) Zmy 31) 63) (R ZWO (R ZOO (R (R (R ZTO (R ZiS (R ZQO (R (R (R (R (R ZhK (R ZiK (R (R (R ZdU (R (R (R (R ZRO (R ZAF (R (R (R ZMO (R (R (R (R (R (R ZWO (R ZOO (R (R (R ZiS (R (R (R (R (R (R (R (R (R ZMW (R Zaa (R (R (R ZAy (R ZrS ZDy 148) 160) ZHv 4) Zky 31) 20) 23) ZGQ 84) ZNW 85) ZJK 119) ZdI 95) ZOG 88) ZOI 104) ZPF 80) ZGM 128) 36) ZLx 28) Zay 30) 32) 62) (R (R ZIG (R ZOW ZmH 91) 83) ZGQ 84) 92) ZNW 85) ZJK 119) ZdI 95) ZOG 88) 87) ZUW 23) ZMy 35) 93) 39) ZRJ 79) ZOJ 103) ZSJ 47) 43) ZBR 107) ZqJ 109) 111) 110) ZOI 104) ZPF 80) ZGM 128) ZCz 40) 38) 36) 112) ZLx 28) Zay 30) 32) 62) 127) Zay 30) ZLx 28) 32) (R ZNO (R (R ZTO (R (R (R (R (R ZhK (R (R (R ZiK (R (R ZWO (R (R ZiS (R (R (R ZYS (R (R (R (R ZXO (R (R (R ZMO (R ZTW (R (R (R Zaa (R (R ZrS (R (R (R ZCy (R ZwD (R ZyD (R (R ZXV Zqw 14) Zow 15) 61) 58) 16) ZCD 190) ZDy 160) 148) ZHv 4) 20) ZQB 51) (R (R (R ZUO ZGQ 120) ZJB 56) ZUB 119) 84) 55) 23) (R (R (R (R (R ZYS (R ZNO (R ZiS (R (R (R ZXO (R (R ZWO (R (R ZQO (R (R (R (R ZpI (R (R ZQH (R ZJW (R (R (R (R (R (R Zyy (R ZCy (R ZpI ZFH 94) 30) 96) (R ZGS ZVv 4) 16) ZVR 84) ZSw 148) ZEy 160) ZEK 118) 150) 93) ZRW 86) 94) ZnS 95) ZOI 104) ZCz 40) 38) ZKU 30) 62) Zmy 31) 63) ZQW 127) ZLx 28) 36) 26) 32) ZUG 88) ZPF 80) ZrH 92) ZGM 128) 87) Zmy 31) 63) ZQW 127) ZLx 28) ZKU 30) 32) ZrH 92) ZUG 88) 36) ZGR 102) 62) ZqJ 109) 111) ZAJ 46) ZzJ 78) 110) ZOI 104) ZnJ 108) ZPF 80) ZGM 128) 112) ZPW 56) 26) 96) 36) 111) ZGR 102) 62) ZAJ 46) ZzJ 78) 110) ZOI 104) ZnJ 108) ZPF 80) ZGM 128) 112) ZPW 56) 26) (R (R (R (R (R ZJO (R (R ZaL (R ZYK (R (R Zaa (R (R (R (R ZOO (R (R (R ZAy (R (R (R ZVW (R ZZW ZrS 23) 57) ZFD 190) ZDy 148) 160) ZfT 31) Zay 30) 32) (R (R (R ZTO (R ZiS (R (R (R (R (R ZQO (R (R ZhK (R (R ZiK (R (R (R (R (R ZXO (R (R ZMO (R ZTW ZUB 55) 23) ZRW 87) 63) ZYW 127) ZKU 30) ZrH 92) ZqJ 109) 111) ZzJ 78) 110) ZCz 40) 38) ZGR 102) ZOI 104) ZGM 128) ZPF 80) 36) 112) ZnJ 108) ZRG 88) 96) ZHv 4) ZMx 28) 20) ZVR 84) 116) 119) ZRG 88) 86) ZAB 22) ZzB 50) ZsB 53) ZES 118) 54) 36) 62) ZAJ 46) 110) ZnJ 108) 38) ZGR 102) ZOI 104) ZGM 128) ZPF 80) 112) ZPW 56) 26) (R (R (R ZOO (R (R (R (R ZMO (R ZJO (R Zaa (R (R (R ZbX ZtH 92) ZoK 116) ZCE 68) 84) 86) 87) Zex 20) Zcx 22) ZZw 23) 32) ZaX 96) Zbw 88) 24) ZPW 56) 26) 62) ZqJ 109) 111) ZzJ 78) 110) ZCz 40) 38) ZGR 102) ZOI 104) ZGM 128) ZPF 80) 36) 112) ZnJ 108) (R (R (R ZOO (R (R (R (R (R ZHR (R (R (R ZhX (R (R (R ZfX (R ZJL (R (R (R Zaa (R (R (R (R ZXO ZWW 63) ZOI 104) (R (R (R (R ZdU (R (R (R (R ZRO (R ZAF (R (R (R ZMO (R (R ZZK ZJK 119) ZOG 88) 87) ZUW 23) ZMy 35) 93) 39) ZRJ 79) ZOJ 103) ZSJ 47) 43) ZOI 104) ZGM 128) (R (R ZdL ZES 118) ZgM 119) 54) 127) Zex 24) 20) ZtH 84) ZmH 91) 123) 92) ZAC 60) ZhL 122) 58) ZZD 191) ZFD 190) 160) ZgX 31) ZeX 56) Zay 30) ZLx 28) 32) ZcX 96) ZpK 116) 52) ZCz 40) 38) ZzJ 78) ZAJ 46) ZqJ 109) 62) ZGR 102) 110) 111) 36) ZGM 128) ZzT 126) ZPF 80) ZOI 104) 112) 120) ZnJ 108) 26) ZkT 90
    have ZjX:= R ZTU ZpS 110
    have ZkX:= R ZKT ZQz 44
    have ZlX:= R ZXO (R ZdU ZkX 43) 127
    have ZmX:= R (R (R ZWO (R ZiS (R ZIW (R (R (R (R ZiX (R (R (R ZNO (R (R (R ZOO (R (R (R (R (R Zxy (R (R (R (R ZfC (R (R ZmK (R ZVI (R ZUI (R (R (R ZqS (R (R Zsx (R (R (R (R ZwS (R ZQO (R ZgV (R (R (R (R (R ZJO (R (R Zaa (R ZbG ZtH 92) 84) Ztw 20) 22) ZXK 116) ZGE 86) ZSE 88) ZQE 68) 118) 102) 70) ZgO 82) ZdA 38) ZyA 44) 18) ZdF 10) 46) ZhL 58) ZuA 47) 74) 122) 111) (R (R (R ZlX ZmU 63) ZeK 111) ZiT 40) 110) 55) ZqC 184) ZOA 176) ZFy 154) 160) Zgx 24) Zay 30) ZLx 28) Zsw 16) 32) (R (R (R ZNO (R (R (R ZWO (R ZIW (R (R (R (R (R ZiX (R (R (R ZjS (R ZiS (R (R (R (R ZmK (R ZUI (R (R (R (R ZAF (R ZrF (R (R (R (R (R (R ZXO (R ZSO (R ZRO (R ZvS (R Zaa (R (R (R (R (R (R ZfC ZYU 184) Zfx 24) ZdA 46) ZDO 102) ZIB 55) ZQz 44) 20) 38) 39) 43) 63) ZCE 84) ZQE 70) ZIJ 103) ZHJ 107) ZJJ 127) 68) 109) ZMU 75) ZbF 78) ZJF 79) 74) 111) (R (R (R (R (R ZjS (R (R (R (R (R (R (R (R (R (R (R ZAF (R (R (R (R (R ZXO (R ZMO (R ZtF (R ZAS (R (R (R (R (R ZfC (R ZHL (R (R ZRD ZFO 59) ZdE 191) 123) 184) ZRI 122) Zax 24) ZnA 47) ZmU 55) 39) 74) 23) 63) ZHF 71) ZFF 75) ZnS 87) ZbS 127) 79) ZuJ 109) ZeK 111) ZzJ 78) ZnJ 108) ZiT 40) ZOI 104) ZGO 60) ZqR 93) ZGM 128) ZnO 31) 95) ZsO 32) ZrH 92) ZUG 88) ZPF 80) 110) ZiT 40) ZOI 104) 36) 95) ZqR 93) ZsO 32) 48) ZUG 88) ZKU 30) ZrH 92) ZGM 128) 120) 62) ZzT 126) ZnJ 108) 26) ZkT 90) ZPF 80) 96) ZjX 54) 26) ZkT 90) ZiT 40) 48) ZOI 104) ZPF 80) ZGM 128) 120) 36) 62) ZzT 126) ZnJ 108
    have ZnX:= R (R ZWO (R (R ZdU (R (R ZbS (R (R (R (R (R (R ZHA (R (R (R ZCy (R ZyD (R (R ZnM ZvO 125) ZfT 119) 61) 31) ZID 190) ZOA 160) 176) ZLx 28) ZwO 63) Zsw 16) ZLT 47) ZQz 44) 32) ZeR 95) 43) ZGM 128) 62) ZUG 88
    have ZoX:= R ZWO (R (R (R (R ZCy (R (R (R ZwD (R ZyD (R (R (R ZfX (R ZVW ZkD 53) 116) ZEC 50) ZzC 57) 61) 58) ZFD 190) ZDy 148) 160) Zmy 31) ZLx 28) Zsw 16) 62
    have ZpX:= R (R (R (R (R ZKW ZOI 104) ZPF 80) ZGM 128) ZUG 88) ZrH 92
    have ZqX:= R (R (R (R (R (R (R (R (R (R (R (R (R (R ZWO (R (R (R (R (R (R ZiS (R (R (R (R ZXO (R (R ZjS (R (R (R (R ZAF (R ZMO (R (R (R ZrF (R ZAS (R (R (R (R (R Zaa (R (R ZmS ZAw 19) ZMx 28) 20) ZNv 7) ZSB 55) ZCE 84) ZIv 4) 39) 68) ZHF 71) ZFF 75) 23) 79) ZnS 87) Zry 31) ZqR 93) 95) ZoX 32) 63) ZnX 127) ZiT 40) ZOI 104) 36) ZnJ 108) ZUG 88) ZKU 30) ZrH 92) ZGM 128) 62) ZPF 80) ZYR 46) ZzJ 78) ZeK 111) ZuJ 109) (R (R ZjS (R (R (R ZAF (R ZMO (R (R (R ZrF (R Zaa ZCE 84) 68) ZYw 20) ZFF 75) 23) 79) ZnS 87) ZqR 93) 95) ZpX 32) 24) ZuJ 109) ZzJ 78) ZnJ 108) ZPF 80) ZGM 128) ZUG 88) ZrH 92
    have ZrX:= R Zaa (R (R (R ZqF (R (R ZbG (R (R ZkW ZAR 18) ZdF 10) 82) ZfX 58) 74) ZoK 116) ZCE 68) 84
    have ZsX:= R (R (R (R (R (R ZmK (R (R ZNO (R ZWO (R ZOO (R (R (R (R (R Zxy (R ZqS (R (R (R (R (R Zsx (R ZwS (R ZQO (R (R (R ZrF (R ZJO (R (R (R ZnU (R Zaa ZoK 84) 116) Ztw 20) ZzR 82) 22) 75) ZGE 86) ZQE 68) 102) 70) 18) ZdA 38) ZyA 44) ZOA 176) ZFy 154) 46) 160) ZiT 40) Zsw 16) ZLx 28) Zay 30) 32) 62) 26) ZuA 47) 111) ZPF 80) ZnJ 108) ZOI 104) ZGM 128) ZhL 58
    have ZtX:= R ZOO (R (R (R ZsX (R (R (R (R (R ZMO (R ZJO (R Zaa (R (R ZbX ZoK 116) ZCE 68) 84) 86) 87) Zex 20) Zcx 22) ZZw 23) Zbw 88) 24) ZOI 104) ZPF 80) 32
    have ZuX:= R (R (R (R ZWO (R ZiS (R ZIW (R (R (R (R ZiX (R (R (R ZNO (R (R ZOO (R (R (R (R (R ZmK (R ZVI (R ZUI (R (R (R ZtX (R (R (R Zaa (R (R (R (R ZHR (R ZqS (R (R (R (R (R ZIw (R ZwS (R ZQO (R (R ZJO ZGE 86) Ztw 22) 102) 70) 18) ZdA 38) ZyA 44) ZOA 176) ZDy 148) 46) 160) ZHv 4) Zex 24) ZgX 31) 20) ZCL 116) ZtH 84) 92) ZdF 10) ZuA 47) 74) 122) 111) (R ZNO (R ZWO (R ZOO (R (R (R (R (R ZiS (R (R (R (R (R ZNO (R ZWO (R ZOO (R (R (R (R ZiS (R (R (R (R (R ZWO (R ZOO (R (R (R (R (R (R Zxy (R (R ZlX ZOA 176) ZoX 63) 160) ZiT 40) ZGM 128) Zsw 16) ZLx 28) Zay 30) 32) 62) ZYR 46) (R (R ZrX Zex 20) Zbw 88) 24) ZPF 80) ZGM 128) 36) ZnJ 108) ZLx 28) Zay 30) 32) 62) 26) ZYR 46) (R (R Zaa (R (R (R Zxy (R (R (R (R (R ZIw (R ZJw (R ZwD (R ZyD (R (R (R (R (R ZAv (R (R ZTA (R ZlX ZkD 63) 53) ZUA 177) 129) ZzC 57) ZCw 51) ZBw 3) ZYA 50) 61) 58) 19) 18) ZNQ 2) ZFD 190) ZOA 176) ZDy 148) 160) ZHv 4) Zex 24) 20) ZtH 84) 92) ZYR 46) ZiT 40) 36) ZnJ 108) Zsw 16) ZLx 28) Zay 30) 32) 62) 26) 110) Zay 30) ZLx 28) Zsw 16) 32) (R (R (R (R ZWO (R ZIW (R (R (R (R ZiX (R (R (R ZNO (R (R (R (R (R ZmK (R ZVI (R ZUI (R (R (R (R (R (R ZWO (R ZiS (R (R (R ZYS (R ZrF (R (R (R (R (R (R ZSO (R ZRO (R ZvS (R (R ZuT (R (R ZwD ZGD 190) ZdA 46) 164) ZQz 44) 38) 39) 43) ZDE 100) ZQE 70) ZIv 4) ZIJ 103) ZHJ 107) 68) 109) ZMU 75) ZPF 80) 36) 62) ZrH 92) (R (R (R (R (R (R (R ZNO (R (R ZmK (R ZWO (R (R (R (R ZXO (R (R (R (R (R (R (R ZmK (R (R ZiS (R (R (R ZQW (R (R ZxI (R (R ZrF ZoR 75) ZQE 68) 70) ZpO 38) 102) ZRJ 79) ZLJ 107) 36) ZrH 92) 111) ZPF 80) ZOI 104) ZGM 128) ZkO 91) ZLx 28) ZJJ 109) 127) (R ZNO (R (R (R ZWO (R (R ZiS (R (R (R ZoX (R (R (R ZCy (R ZQO (R ZvS (R (R (R (R (R (R Zvx (R Zsx (R ZAD (R ZJO (R (R ZrF (R (R (R (R (R ZnU ZVW 116) ZkD 53) Zyw 50) Ztw 20) Zix 57) 75) ZzR 82) 22) 61) 18) 25) ZQE 68) ZGE 86) ZFD 190) ZFy 154) ZDy 148) 70) 102) 160) ZdA 38) Zmy 31) 46) ZPF 80) ZGM 128) 36) ZnJ 108) 62) Zsw 16) ZLx 28) 26) 63) ZKU 30) ZrH 92) 62) 111) ZqX 110) 26) ZPF 80) ZnJ 108) ZOI 104) ZGM 128) (R ZaX (R (R (R (R Zaa ZOU 84) ZHJ 107) ZyF 79) Zex 20) 109) 24) ZkO 91) 32) ZbF 78) ZdF 10) ZhL 58) 74) 122) 111) ZqX 110) ZKU 30) ZrH 92) ZUG 88) 26) ZkT 90) ZiT 40) 48) ZOI 104) ZPF 80) ZGM 128) 120) 62) ZzT 126) ZnJ 108) ZmX 56) 96) 26) ZkT 90) ZiT 40) 48) ZOI 104) ZPF 80) ZGM 128) 120) 36) 62) ZzT 126) ZnJ 108) ZmX 56
    have ZvX:= R Zaa (R (R (R ZWO (R (R (R (R ZVW ZZW 57) ZsS 23) ZFD 190) ZDy 148) 62) ZMx 28) ZHv 4) 20
    have ZwX:= R (R ZCy ZfT 31) Zsw 16
    have ZxX:= R (R (R (R ZJO (R (R ZYK (R (R ZaL (R Zaa (R (R (R ZHR ZvX 160) Zex 24) ZfT 31) 20) 119) ZVR 84) 116) ZRG 88) 86) ZAB 22) ZzB 50) ZsB 53
    have ZyX:= R (R (R ZWO (R ZiS (R ZIW (R (R (R ZiX (R (R ZNO (R (R ZuX (R (R (R ZOO (R (R (R (R ZgV (R ZxX ZdA 46) 38) (R ZWO (R ZOO (R (R (R (R (R (R (R (R ZQO ZxX 38) ZxJ 102) ZYR 46) ZOI 104) ZGM 128) ZES 118) ZLx 28) Zay 30) 32) 62) 110) Zay 30) ZLx 28) 32) (R ZIW (R (R (R ZWO (R ZuX (R (R (R ZiS (R (R (R (R ZiX (R (R (R ZNO (R (R (R ZYK (R (R ZaL (R (R (R Zaa (R (R (R (R ZmK (R ZUI (R ZgV (R (R (R (R (R (R (R (R ZjS (R ZYS (R (R (R (R ZXO (R ZSO (R ZRO (R (R (R (R (R ZuT (R ZRD ZaE 191) 164) ZTB 55) ZLC 59) ZQz 44) Zry 31) 39) 43) 63) ZIJ 103) ZHJ 107) ZkM 127) 109) 95) ZUG 88) ZuA 47) (R (R ZwX ZvX 160) Zex 24) 32) ZzB 50) ZsB 53) ZdA 46) ZbF 78) 38) 74) 111) (R (R ZWO (R (R (R (R Zaa (R (R ZaL (R ZYK (R (R (R ZiS (R (R (R (R (R (R (R ZQO (R (R (R (R Zaa (R (R (R ZWO (R (R (R (R (R (R (R ZjS (R (R (R (R ZAF (R ZXO (R ZMO (R (R (R ZsS (R (R (R ZAS (R (R ZTw ZNv 7) ZWw 151) 39) ZUB 55) ZAw 19) 148) ZbI 31) ZHF 71) 23) 63) 79) ZnS 87) ZbS 127) ZqR 93) 95) ZwX 32) ZvX 160) ZOI 104) ZUG 88) ZKU 30) ZGM 128) 62) ZMx 28) ZHv 4) 20) (R (R (R ZjS ZZU 95) ZYw 23) ZpX 32) 24) ZzB 50) ZsB 53) 38) ZuJ 109) ZxJ 102) ZeK 111) ZzJ 78) ZYR 46) ZPF 80) 36) ZnJ 108) ZrH 92) 116) 119) ZGM 128) 20) ZVR 84) ZUG 88) ZES 118) 62) ZOI 104) 110) ZHv 4) ZMx 28) 20) ZnK 100) ZKU 30) 119) ZVR 84) 116) ZrH 92) ZUG 88) 26) ZkT 90) ZiT 40) 48) ZOI 104) ZPF 80) ZGM 128) 36) ZmX 56) ZES 118) 54) 62) ZzT 126) ZnJ 108) 120) 96) ZES 118) 54) ZmX 56) 26) ZkT 90) 48) ZOI 104) ZGM 128) 120) 36) 62) ZzT 126) ZnJ 108
    have ZzX:= R ZwX ZLx 28
    have ZAX:= R ZSO ZbJ 107
    have ZBX:= R ZIW (R ZyX (R (R (R (R ZWO (R (R (R (R ZiX (R (R ZNO (R (R (R (R (R ZmK (R ZUI (R (R (R (R (R (R ZiS (R (R (R ZjS (R (R ZYS (R ZrF (R (R (R Zaa (R (R (R ZFL (R ZKR ZhT 119) 123) ZxT 56) ZmB 60) 20) ZCE 84) ZHJ 107) 68) 109) ZMU 75) 95) ZPF 80) ZGM 128) 36) ZpK 116) ZUG 88) ZrH 92) (R (R (R (R (R (R (R (R (R (R (R (R (R ZKR (R ZFL (R ZCy (R (R (R (R (R ZXO ZRD 63) ZZD 191) ZgM 127) ZtO 59) ZrO 55) 160) 123) 119) ZgX 31) ZLx 28) ZuO 60) ZsO 56) Zsw 16) ZGM 128) ZUG 88) ZuA 47) (R ZKR (R ZFL (R ZpX (R (R (R ZtL ZHJ 107) ZgM 127) ZtO 59) 109) 123) 119) 24) ZuO 60) ZkO 91) ZsO 56) 32) ZbF 78) 74) 111) (R (R (R ZWO (R (R (R (R (R (R (R ZiS (R (R (R (R (R (R (R (R ZwD (R ZQO (R ZKR (R (R (R (R (R (R ZWO (R (R (R (R (R (R ZwD (R (R (R (R (R (R ZiS (R (R (R (R ZXO (R (R ZjS (R (R (R ZAF (R ZMO (R (R (R (R ZtF (R ZAS (R ZSK (R (R ZEL ZEO 60) ZRI 122) 103) 39) 74) ZUB 55) ZHF 71) ZFF 75) 23) 79) ZnS 87) ZqR 93) 95) ZzX 32) 63) ZnX 127) ZiT 40) ZOI 104) 36) ZUG 88) ZzJ 78) ZeK 111) ZuJ 109) ZFD 160) 190) ZYR 46) ZKU 30) ZPF 80) ZfX 58) ZrH 92) 62) ZGM 128) ZnJ 108) (R (R (R (R Zoz (R ZjS (R (R (R ZAF (R (R ZAX ZFF 75) ZKT 43) 79) ZVy 44) ZqR 93) 95) 34) ZpX 32) ZYv 16) ZUv 6) 24) ZID 176) ZHD 166) 119) 38) 190) ZeX 56) ZuJ 109) ZxJ 102) ZeK 111) ZzJ 78) ZYR 46) ZiT 40) 36) ZUG 88) ZKU 30) ZPF 80) ZfX 58) ZrH 92) ZpK 116) 62) ZGM 128) ZnJ 108) 110) ZKU 30) ZrH 92) ZUG 88) 26) ZkT 90) 48) ZOI 104) ZPF 80) ZGM 128) 62) ZzT 126) ZnJ 108) ZpK 116) 52) 120
    have ZCX:= R ZiX (R (R ZNO (R (R ZIW (R (R (R (R ZiS (R ZWO (R ZyX (R (R (R ZyX (R (R (R ZiX (R (R ZIW (R (R ZOO (R (R ZVI (R ZUI (R (R (R (R ZNO (R ZWO (R ZOO (R (R (R (R ZsX (R ZqS (R Zxy (R (R (R (R Zaa (R ZQO (R ZgV (R Zsx (R (R ZJO Ztw 22) ZAK 86) 18) 118) 102) 20) ZFy 154) ZdA 38) ZtH 84) 160) 46) 92) Zsw 16) ZLx 28) Zay 30) 32) 62) 26) ZhL 58) (R (R (R ZtX ZdX 92) Zex 20) ZZB 56) 24) ZdF 10) 74) 122) (R (R ZNO (R (R (R ZWO (R (R ZOO (R (R (R ZiX (R (R ZIW (R ZyX (R (R ZiS (R (R (R (R (R (R (R (R ZHR (R (R (R ZwD (R (R ZfX (R ZTI (R (R ZAX ZkX 43) ZnF 75) 74) 92) ZhL 122) 58) ZFD 190) ZOA 176) 160) ZgX 31) ZeX 56) ZeK 111) ZYR 46) ZiT 40) ZPF 80) ZGM 128) 36) ZpK 116) 52) 120) Zsw 16) 48) ZLx 28) Zay 30) 32) ZBX 96) 62) ZzT 126) ZnJ 108) 26) ZkT 90) 110) 32) ZBX 96) 120) ZkT 90) 48) ZzT 126) ZnJ 108) 52) (R (R (R ZYK (R ZdL (R (R (R (R (R (R ZOO (R ZMO (R Zaa (R ZJO (R (R (R ZzX (R (R (R (R ZLw ZDy 148) Ztw 18) ZHv 4) ZAw 19) 160) Zay 30) ZLx 28) 22) 20) 23) 32) ZRG 86) ZTG 84) ZOG 87) ZUG 96) Zbw 24) 119) 88) ZES 118) ZYB 56) 54) ZpK 116) 52) 62) 36) ZGM 128) ZzT 126) ZOI 104) 120) ZnJ 108) 26) ZkT 90) 48
    have ZDX:= R (R ZBA ZwT 176) ZQz 44
    have ZEX:= R Zaa (R (R (R ZDX Zsw 16) ZLx 28) ZHv 4) 20
    have ZFX:= R ZtV (R ZpM ZxH 125) 93
    have ZGX:= R ZXO (R ZSO (R (R (R (R (R (R (R (R (R ZCy (R (R ZpI (R ZFX ZDF 78) 94) Zny 95) 31) ZzX 119) ZUG 88) ZHM 128) ZOF 80) ZrH 92) Zsw 16) ZLx 28) ZmL 123) 107) 127
    have ZHX:= R (R ZNO (R (R (R ZWO (R (R (R ZrX ZnJ 108) ZUG 88) ZKU 30) 62) ZHM 128) ZrH 92) 26) ZOF 80
    have ZIX:= R (R (R ZCy (R ZGX Zmy 63) 31) Zsw 16) ZLx 28
    have ZJX:= R ZDA (R (R ZMO (R ZcJ (R ZlT (R (R ZXO ZnA 63) ZmL 127) 39) 123) 87) ZIS 111) 47
    have ZKX:= R (R (R (R (R (R (R (R (R ZPO (R Zaa (R (R (R ZSO (R ZIX (R (R (R ZJX ZsS 23) ZOA 176) ZDy 148) 160) 107) ZHv 4) ZEX 43) 20) 36) ZoK 84) ZnK 100) Zsw 16) ZLx 28) ZKU 30) ZHM 128) ZrH 92) ZOF 80
    have ZLX:= R (R ZeL (R ZcL (R ZoS ZLI 102) 56) 104) ZES 118
    have ZMX:= R (R (R (R (R (R (R (R (R (R (R ZCy (R ZIX (R (R (R (R ZXO (R ZpI (R ZtS (R (R ZxR (R (R ZnM ZqV 111) ZPA 164) 79) ZUL 125) 176) 94) 127) ZQz 44) Zny 95) Zmy 63) 43) 31) ZzX 119) ZnJ 108) ZiT 40) ZUG 88) ZHM 128) ZOF 80) ZrH 92) Zsw 16) ZLx 28) ZwJ 109
    have ZNX:= R (R ZPO (R (R Zaa (R (R (R (R (R (R (R (R ZDA (R ZMO (R ZXO (R ZlT ZnA 39) 63) 87) 47) ZlV 127) ZsS 23) ZOA 176) ZDy 148) ZiT 40) ZYR 46) ZHv 4) 20) ZoK 84) 36) ZnK 100
    have ZOX:= R ZDR ZnS 95
    have ZPX:= R ZVS (R ZzR ZOX 86) 87
    have ZQX:= R (R (R (R (R ZNO (R (R (R (R ZNO (R (R (R (R (R (R (R (R (R ZWO (R (R (R (R ZNO (R (R (R ZWO (R (R (R (R (R (R ZHX (R (R (R (R (R (R ZWO (R (R (R (R (R (R ZJS (R (R (R ZIR (R ZwD (R (R ZGX ZFD 160) ZQz 43) 190) 44) ZoX 63) ZfX 58) 36) (R (R (R (R ZWO (R (R (R (R (R (R (R (R ZPO (R (R ZXO (R (R ZSO (R (R ZcJ (R ZGX (R ZIS ZOA 176) 160) 111) ZmL 123) 107) ZEX 43) 127) ZoX 63) 36) ZoK 84) ZnK 100) ZnJ 108) ZiT 40) Zsw 16) ZYR 46) ZKU 30) 62) ZHM 128) ZrH 92) ZOF 80) 116) ZnJ 108) ZiT 40) ZYR 46) ZKU 30) 62) ZHM 128) ZrH 92) ZOF 80) (R (R (R ZmT (R (R (R ZwD (R ZqF (R (R (R ZZK ZzX 119) ZWE 104) ZFD 160) 68) 190) ZRI 74) ZfX 58) 122) ZeX 56) ZpK 116) 52) Zex 24) 20) ZnJ 108) ZUG 88) ZLx 28) ZYR 46) ZKU 30) 62) ZHM 128) ZrH 92) 26) ZOF 80) (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZJS (R ZLX (R ZzX (R (R ZDA (R ZBA (R (R (R ZSO (R ZEL (R ZFL (R (R (R (R ZqF (R ZXO (R (R (R ZAS ZnA 39) ZME 71) ZWE 104) 63) 68) ZmL 127) ZRI 74) ZIS 111) 123) 122) 107) ZTz 60) ZLT 43) 44) 47) ZOA 176) 160) 119) 36) ZKX 116) ZnJ 108) ZiT 40) ZUG 88) Zsw 16) ZYR 46) ZKU 30) ZHM 128) ZrH 92) ZOF 80) (R (R (R ZJS (R ZLX (R ZYK (R ZzX (R (R (R ZqF (R ZBA (R (R ZEL ZTz 60) ZRI 122) 44) 74) ZOA 176) ZWE 68) 160) 104) 119) 36) ZeX 56) ZpK 116) 52) (R (R ZNO (R (R (R (R (R (R (R (R (R (R (R ZMO (R Zaa (R ZlT (R ZWS (R (R (R ZbG (R ZqF (R (R ZLX (R (R (R (R (R Zsx (R ZEL (R ZXO (R (R ZsR ZTz 44) ZMA 176) 63) 60) 154) ZJK 127) ZRI 122) ZdF 10) ZAR 18) 119) ZfX 58) 74) 82) ZoK 116) ZCE 68) 36) 39) 84) 87) Zex 20) ZZw 23) ZnJ 108) ZiT 40) ZUG 88) Zsw 16) ZYR 46) ZKU 30) ZHM 128) ZrH 92) 26) ZOF 80) 24) ZES 118) 54) ZKU 30) 62) ZnJ 108) ZiT 40) ZUG 88) ZHM 128) ZOF 80) ZrH 92) Zsw 16) ZLx 28) 26) ZYR 46) (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZJS (R ZEL (R ZKL (R (R (R (R (R ZtS (R (R (R (R ZMX (R ZYC (R (R (R (R (R (R ZJO (R ZJx (R ZtL (R (R ZPR (R ZYK ZWE 104) 68) ZzK 118) 107) 11) 86) ZxW 127) Zmx 25) Zty 31) ZYx 22) ZPH 94) 58) 30) ZNA 155) ZhD 188) ZOA 160) 176) ZzO 59) ZmO 91) ZyO 56) ZTz 44) 123) 60) 36) (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZPO (R Zaa (R (R (R ZMX (R (R (R (R ZpI (R ZJO (R ZXO (R (R (R (R ZcM (R ZRO (R (R (R (R ZAF (R ZAS ZHF 71) 79) ZII 104) (R (R (R ZAF ZsJ 109) ZzH 93) ZJF 79) 111) ZzH 93) 103) 125) (R (R Zaa (R (R ZMO (R (R (R ZmS ZNv 7) ZSB 55) ZAw 19) 23) Zex 24) 20) Zmy 31) 39) ZzK 118) ZnS 87) 63) 86) 95) ZxW 127) ZYx 22) ZPH 94) 30) ZNX 160) ZHv 4) 20) 36) ZKX 62) ZoK 84) ZnK 100) ZnJ 108) ZiT 40) ZUG 88) ZHM 128) ZOF 80) ZrH 92) Zsw 16) ZLx 28) ZYR 46) ZfL 122) ZwJ 109) ZEJ 78) 116) ZnJ 108) ZUG 88) ZHM 128) ZOF 80) ZrH 92) Zsw 16) ZLx 28) ZfL 122) (R (R (R ZEL (R Zaa (R (R (R (R (R ZcG ZrK 116) ZTG 88) (R ZbG ZPX 82) 83) ZCE 68) ZmO 91) 84) 60) ZmT 20) ZpK 116) 52) (R (R (R ZMO (R ZJO ZOX 86) 87) Zcx 22) ZZw 23) 24) ZEJ 78) ZwJ 109) ZfL 122) 126) ZnJ 108) 26) ZUG 88) ZHM 128) ZOF 80) ZrH 92
    have ZRX:= R (R ZQw (R Zsx Zyx 154) 150) Ztw 18
    have ZSX:= R (R (R ZJS (R (R ZNO (R (R (R ZWO (R (R (R (R (R (R (R (R ZJS (R (R ZNO (R (R (R ZWO (R (R (R (R (R (R ZCy (R (R (R (R (R ZXO (R ZpI (R ZHX (R ZkW (R ZIR (R (R (R ZJO (R ZtV ZDH 93) 86) ZQz 43) Ztw 22) 44) 18) 20) 94) 127) ZLX 54) Zny 95) Zmy 63) ZzX 119) 31) ZiT 40) ZUG 88) Zsw 16) ZLx 28) ZKU 30) 62) ZHM 128) ZrH 92) 26) ZOF 80) 36) ZnJ 108) (R (R (R ZDA (R ZBA (R ZwD (R (R (R (R (R ZLX (R ZSO (R ZFL (R ZYK (R (R (R ZXO (R ZRO ZnA 39) 63) ZEI 103) ZmL 127) 104) 123) 107) 119) ZvV 56) ZES 118) ZTz 60) ZLT 43) 54) 44) 47) ZFD 190) ZOA 176) 160) ZiT 40) ZUG 88) Zsw 16) ZQX 110) ZKU 30) 62) ZHM 128) ZrH 92) 26) ZOF 80) 36) ZnJ 108) (R (R ZQO (R ZuV (R (R (R (R ZxI (R ZJO (R (R (R (R ZrF (R ZnU ZRX 20) 75) ZQE 68) ZKv 6) ZzR 82) 22) 70) ZAK 86) ZES 54) ZLI 104) 118) 102) ZdA 38) 46
    have ZTX:= R ZQO (R ZuV ZAK 118) 102
    have ZUX:= R (R (R ZIW (R (R (R ZiX (R (R ZNO (R (R (R (R ZVI (R ZUI (R (R (R (R (R ZWO (R (R (R (R (R ZNO (R (R (R (R ZWO (R (R (R (R (R (R (R ZSX (R (R ZNO (R (R (R (R (R (R (R (R ZPO (R Zaa (R (R Zaa (R (R (R (R (R (R (R (R (R ZSO (R ZcJ (R (R (R (R (R (R (R (R ZCy (R (R (R (R ZXO (R ZpI ZFX 94) 127) Zny 95) Zmy 63) ZzX 119) 31) ZUG 88) ZHM 128) ZOF 80) ZrH 92) Zsw 16) ZLx 28) (R (R (R (R ZDA (R ZMO (R ZlT ZoA 39) 87) 47) ZsS 23) ZOA 176) ZDy 148) 160) 111) 107) ZEX 43) Zsw 16) ZLx 28) ZKU 30) ZHM 128) ZrH 92) ZOF 80) ZHv 4) 20) (R (R ZQO (R ZuV (R (R (R (R ZxI (R ZJO (R ZRX ZKv 6) 22) 70) ZAK 86) ZES 54) ZLI 104) 118) 102) ZdA 38) 46) 20) 36) ZxL 123) ZoK 84) ZnK 100) ZLx 28) ZKU 30) ZHM 128) ZrH 92) 26) ZOF 80) 116) ZnJ 108) ZiT 40) ZLx 28) ZQX 110) ZhL 58) ZKU 30) 62) ZfL 126) ZHM 128) ZrH 92) 26) ZOF 80) (R ZSX ZpK 116) 52) (R (R ZNO (R (R (R ZWO (R (R (R (R (R (R (R ZMO (R ZJO (R Zaa (R (R (R ZbG (R (R Zsx (R (R (R Zaa (R (R ZlT (R ZWO (R (R (R (R ZHX (R ZDA (R ZLX (R (R ZXO ZJK 127) ZnA 63) 119) 47) 54) ZiT 40) ZUG 88) ZHM 128) 62) 39) ZoK 116) 84) (R ZTX ZdA 38) 46) ZMA 176) 154) ZAR 18) 82) ZoK 116) ZCE 68) 84) 86) 87) Zex 20) Zcx 22) ZZw 23) ZUG 88) Zsw 16) ZKU 30) 62) ZHM 128) ZrH 92) 26) ZOF 80) 24) ZKU 30) 62) ZbF 78) ZdF 10) ZhL 58) ZfL 126) 74) 122) ZQX 110) ZLx 28) ZnJ 108) 26) ZkT 90) 48) ZCX 112) ZHM 128) 120) ZOF 80) ZrH 92
    have ZVX:= R (R ZPO (R (R Zaa (R (R (R (R (R ZGA ZwT 176) ZLT 47) ZQz 44) ZMx 28) ZHv 4) 20) ZoK 84) 36) ZnK 100
    have ZWX:= R (R (R (R (R (R (R (R (R (R (R ZuG (R ZPM (R ZhN ZhG 21) 213) 85) ZcN 210) ZjN 214) Zww 82) Ztw 22) ZQN 247) ZBN 231) ZVK 119) ZII 103) ZTE 70) ZON 246
    have ZXX:= R (R ZGA ZLT 47) ZQz 44
    have ZYX:= R (R ZNO (R (R ZWO (R (R (R ZJS (R (R (R (R (R ZHX (R ZwD (R (R (R (R (R (R ZSO (R (R ZuS (R (R (R (R ZXO (R ZAF (R (R (R (R ZfI (R ZQO (R ZbJ (R ZlT (R (R (R ZIx (R ZJx (R ZDA (R ZTD (R (R (R (R ZOR Zrw 14) Zpw 15) Zhx 29) ZBw 3) 61) 16) 25) 19) ZnA 47) ZVQ 11) 39) 75) 38) 87) ZqJ 111) ZvJ 102) Zry 31) 109) 63) ZXR 79) ZpL 91) ZqL 59) 123) ZtV 127) 107) ZXX 43) ZfE 191) ZID 176) ZHD 166) ZED 155) 190) 20) ZiT 40) ZYR 46) ZKU 30) ZOF 80) 36) ZfX 58) ZrH 92) 62) ZHM 128) 26) ZnJ 108
    have ZZX:= R ZJS (R ZtV (R (R (R ZXX (R ZFL (R (R ZYC ZIC 59) ZhD 188) 60) 176) ZQz 44) ZhM 123) 43) 36
    have ZaY:= R (R ZMO ZUB 23) ZNK 87
    have ZbY:= R ZXO (R (R ZDV (R ZBQ ZLC 59) 176) ZLT 47) 63
    have ZcY:= R (R ZSU ZMx 20) ZNx 60
    have ZdY:= R (R (R ZNO (R (R ZWO (R (R (R ZJS (R (R (R (R (R (R ZYX (R (R ZLX (R (R ZXO (R (R (R (R ZSO (R ZuS (R (R (R (R ZfI (R ZAF (R ZlT (R (R (R (R ZQO (R ZbJ (R ZRD (R (R (R (R (R (R (R ZYK (R ZIx (R ZzD (R ZDA (R (R ZCV (R (R (R ZMR Zrw 14) Zpw 15) ZCw 51) 20) ZWE 68) 16) 61) 19) 104) ZcE 176) ZYD 155) ZfE 190) ZVQ 11) ZtB 56) ZzB 50) 191) 75) 38) ZnA 47) ZqJ 111) ZvJ 102) 39) 109) 87) ZXR 79) ZpL 91) ZqL 59) 123) 107) ZbY 43) ZaY 55) Zry 31) 63) ZZX 127) 119) ZES 118) 54) ZiT 40) ZUG 88) ZYR 46) ZKU 30) ZOF 80) 36) ZfX 58) ZrH 92) 62) ZHM 128) 26) ZnJ 108) ZcY 28
    have ZeY:= R ZVS ZAG 87
    have ZfY:= R ZWO (R (R (R (R (R ZNO (R (R (R (R ZYX ZcY 28) (R (R (R (R (R ZLX (R ZYK (R (R ZqF (R ZrF (R (R (R (R Zaa (R ZcG ZeY 83) 84) ZmT 20) ZeH 91) ZRI 122) 75) 74) ZWE 68) 104) 119) ZES 118) ZnJ 108) ZpK 116) ZeX 56) 54) ZpK 116) ZnJ 108) 26) ZUG 88) ZHM 128) ZOF 80) ZrH 92) 62
    have ZgY:= R ZIW (R (R (R (R (R (R ZjI (R ZrR (R (R ZiX (R (R (R (R (R (R ZIW (R (R (R (R (R (R ZjI (R (R (R ZrR (R (R ZiX (R (R ZNO (R (R (R ZdY (R ZIW (R (R ZiX (R (R (R (R (R ZrR (R (R (R (R ZjI (R (R (R (R ZIW (R (R (R (R (R (R ZjI (R (R (R ZrR (R (R ZiX (R (R ZNO (R (R ZdY (R (R (R ZIW (R (R (R (R (R (R (R ZjI (R (R ZNO (R ZWO (R (R ZQH (R (R (R ZiX (R (R (R ZrR (R (R (R (R (R (R (R (R (R (R (R (R (R ZPO (R (R Zaa (R (R (R (R (R ZSO (R (R ZuS (R (R (R (R (R ZXO (R (R (R (R (R (R ZAF (R (R (R (R ZTI (R (R (R (R (R (R ZfI (R (R (R ZQO (R ZbJ (R ZlT (R (R (R (R (R (R (R (R ZWO (R (R (R ZXO (R ZSO (R (R ZuS (R (R (R ZfI (R ZlT (R (R ZAF (R (R ZbJ (R (R (R (R ZPO (R (R Zaa (R (R (R (R (R ZPO (R (R Zaa (R (R (R ZWO (R (R ZSO (R (R ZuS (R (R (R (R ZXO (R ZAF (R (R (R ZfI (R ZbJ (R ZlT (R (R (R ZDA (R (R (R (R ZwD (R ZJx (R ZIw Znx 18) 25) 58) ZLA 148) ZNA 155) ZID 190) 176) ZnA 47) ZVQ 11) 39) 75) 87) ZqJ 111) Zry 31) 109) 63) ZXR 79) ZpL 91) ZqL 59) 123) ZtV 127) 107) (R Zaa (R (R ZDX ZMx 28) ZHv 4) 20) 43) 62) ZMx 28) ZHv 4) 20) ZoK 84) 36) ZnK 100) (R (R (R (R ZyQ (R ZIw (R (R (R ZYV (R (R ZTD ZfE 191) ZMR 61) 190) Zvw 50) ZCw 51) 18) 19) (R ZXO (R (R (R (R ZYV (R ZRD (R ZIx ZaB 19) 55) 51) ZKx 155) ZWD 191) ZCD 190) 63) 148) Zrw 14) Zpw 15) 16) ZMx 28) ZHv 4) 20) ZoK 84) 36) ZnK 100) ZqL 59) ZVQ 11) 75) ZqJ 111) 109) ZnA 47) 39) 87) Zry 31) ZpL 91) 123) ZXR 79) 107) 63) ZtV 127) ZVX 43) 62) (R (R (R (R (R (R ZIw (R (R (R ZTD (R Zsx ZtD 58) 61) Zxx 154) ZWD 191) 148) (R (R (R (R (R (R (R ZaL (R (R (R (R (R (R ZWM ZiN 213) ZeN 211) ZBN 231) ZxG 85) ZAG 83) (R (R ZDI ZJE 71) ZLK 119) 103) 119) ZWX 104) ZcN 210) Zww 82) ZJN 239) ZON 246) ZRN 248) 18) ZjN 214) ZtB 56) ZES 118) ZAB 22) 54) ZkN 215) (R (R (R (R ZIx (R ZRD ZYD 191) 155) ZSB 55) Zpy 31) ZAw 19) 23) ZZM 203) ZnA 47) ZVQ 11) ZXM 202) 39) 75) 38) ZzN 230) ZdF 10) 87) ZtN 223) ZqJ 111) ZvJ 102) ZmN 217) ZXN 252) 74) ZUN 250) Zry 31) ZpW 253) 109) ZXG 89) ZoN 219) ZVN 251) ZzL 60) ZxL 122) 63) ZdO 255) ZXR 79) ZpL 91) ZqL 59) 123) ZtV 127) 107) ZCN 235) ZVX 43) ZHv 4) ZMx 28) 20) ZgN 212) 36) ZxN 228) ZoK 84) ZnK 100) ZeO 256) ZFN 236) ZnJ 108) ZnN 218) ZiT 40) ZKN 240) ZCX 112) ZqN 220) ZvN 224) 95) ZGN 238) ZYR 46) 48) ZcO 254) ZrN 222) 86) ZKU 30) 62) 26) ZDF 78) 94) ZqR 93) ZUX 32) ZUG 88) ZOF 80) ZrH 92) ZHM 128) 120) ZkT 90) ZLN 244) 116) ZnJ 108) 26) ZkT 90) 48) ZCX 112) 95) ZqR 93) ZDF 78) 94) ZUX 32) ZOF 80) ZrH 92) ZHM 128) ZUG 88) 120) (R (R (R ZNO (R ZWO (R (R (R (R (R (R (R Zaa (R ZSO (R (R (R (R ZuS (R (R (R (R ZXO (R ZMO (R (R ZAF (R (R ZlT (R ZTI (R (R (R (R ZbJ (R ZDA (R (R (R (R (R (R ZIx (R (R ZTD (R (R (R (R ZMR (R Zsx ZEC 58) 50) ZCw 51) ZHw 18) Zmw 14) 61) ZlW 15) 19) ZMA 154) ZJA 142) ZNA 155) ZcE 191) ZVQ 11) 176) 75) ZdF 10) ZnA 47) ZqJ 111) 74) 39) Zry 31) 109) ZxL 122) 87) 63) ZXR 79) ZpL 91) ZqL 59) 123) ZYw 23) ZMx 28) ZtV 127) 107) 20) ZVX 43) ZoK 84) ZnJ 108) ZiT 40) ZYR 46) ZKU 30) 62) 26) ZUv 6) ZYv 16) 24) ZfY 52) ZDF 78) 94) ZqR 93) ZOF 80) ZrH 92) 95) ZUX 32) ZUG 88) ZHM 128) ZCX 112) 48) ZkT 90) 120) 116) ZfY 52) ZnJ 108) 26) ZkT 90) 48) ZCX 112) 95) ZqR 93) ZDF 78) 94) ZUX 32) ZOF 80) ZrH 92) ZHM 128) ZUG 88) 120) (R (R (R ZxR (R (R (R ZXO (R (R (R (R ZMO (R ZrF (R (R ZOT (R ZAS (R (R (R ZSO ZXR 107) ZbY 43) ZSB 55) 39) 36) ZWE 104) 68) 23) ZbI 31) ZHF 71) ZFF 75) 63) ZnS 87) ZYS 111) 79) ZwW 127) ZwJ 109) 126) ZDF 78) ZYR 46) ZnJ 108) ZiT 40) 48) ZCX 112) 95) 94) ZUX 32) ZOF 80) ZrH 92) ZHM 128) ZUG 88) 120
    have ZhY:= R (R (R (R ZaL (R (R ZWX ZzN 230) ZLI 102) 104) (R (R (R (R (R (R ZaF (R (R (R (R (R ZOM ZzN 230) ZGE 102) ZiN 213) ZeN 211) ZPN 247) 70) ZDG 71) ZxG 85) ZAG 83) ZaY 55) ZVK 104) 119) ZON 246) ZRN 248
    have ZiY:= R ZXO (R (R (R (R ZfI (R ZlT (R (R ZDA (R ZRD (R ZTD (R (R (R ZMR ZPB 51) Zrw 14) Zpw 15) 61) 55) 16) ZnA 47) 39) 87) ZMC 59) ZfH 91) Zry 31) 63
    have ZjY:= R (R ZJS (R (R ZNO (R (R (R ZWO (R (R (R ZwD (R ZkW (R ZHX (R (R (R (R (R ZSO (R (R (R ZXO (R (R ZFL (R ZcJ (R (R ZGA ZqA 47) ZTz 44) 111) 60) ZiY 123) 63) ZXR 79) ZtV 127) 107) ZXX 43) Zvw 50) ZfE 191) ZID 176) 20) 18) 190) ZiT 40) ZKU 30) 62) ZHM 128) ZrH 92) 26) ZOF 80) 36) ZnJ 108
    have ZkY:= R (R ZiX (R (R ZNO (R (R ZIW (R (R (R (R (R (R ZrR (R ZjI (R (R (R ZVI (R ZUI (R (R (R (R (R ZWO (R (R ZQH (R ZTX (R (R (R (R (R ZVI (R (R ZWO (R ZiX (R ZIW (R (R (R (R (R (R (R (R ZjI (R ZUI (R (R ZNO (R (R ZQH (R ZTX (R (R (R (R ZrR (R (R (R (R (R ZWO (R ZTX (R (R (R ZNO (R (R (R (R (R (R (R ZjY (R (R (R ZLX (R (R (R ZYK (R (R (R (R (R ZXO (R ZrF (R ZRO (R (R (R (R (R ZSK (R (R (R ZuG (R ZyS (R (R Zsx (R (R (R (R ZRD (R ZFL ZHC 60) 59) ZiY 123) ZMA 176) ZXD 191) 154) Zww 18) 20) 82) ZxG 85) ZAG 83) 87) ZnA 47) ZFF 79) ZaY 55) Zry 31) 39) 75) 63) ZII 103) ZWE 68) ZTE 70) ZZX 127) 104) ZAB 22) ZzB 50) 119) ZvV 56) ZES 118) 54) ZnJ 108) ZiT 40) ZUG 88) ZKU 30) ZHM 128) ZrH 92) 26) ZOF 80) ZdA 46) 38) 62) (R (R (R (R ZFL (R Zaa (R (R (R ZbG (R (R ZUQ (R ZrW (R ZVS (R ZLX ZAG 119) 87) 54) 83) ZAR 18) 82) ZCE 68) ZfH 91) 84) 123) Zkx 25) ZMx 20) ZNx 60) 28) (R ZWO (R (R (R (R (R (R ZjI (R ZNO (R (R ZQH (R ZTX (R (R (R (R (R ZNO (R (R Zaa (R (R (R (R (R (R (R (R (R (R (R (R ZjI (R ZWO (R (R ZQH (R (R (R (R (R (R ZrR (R (R (R (R (R (R (R (R (R ZSO (R (R ZcJ (R ZaJ (R (R (R ZXO (R (R ZYS (R (R (R (R (R (R (R (R (R (R (R (R ZfI (R (R (R (R ZXO (R (R (R (R ZWO (R (R (R (R ZPO (R (R Zaa (R (R ZNO (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZXO (R (R ZPO (R (R Zaa (R (R ZNO (R (R ZWO (R ZwD (R ZkW (R (R (R (R (R (R ZyQ (R Zvx (R ZDA (R (R (R (R (R ZTD ZMR 61) Zrw 14) Zpw 15) ZEx 59) ZCw 51) 16) 25) 19) Zvw 50) ZfE 191) ZID 176) ZDD 154) ZCD 148) 18) 190) 62) ZMx 28) 26) ZHv 4) 20) ZoK 84) 36) ZnK 100) 63) (R (R (R ZuV (R (R (R ZlR (R (R ZhY (R ZkN (R (R (R ZuG (R ZaL ZTE 104) 70) ZEG 119) ZyG 85) 23) 215) Zww 82) 18) ZjN 214) ZAB 22) 38) ZvV 56) ZES 118) 54) ZeO 256) ZnN 218) ZKN 240) ZHN 238) ZcO 254) ZTN 250) ZXM 202) ZrN 222) ZLN 244) ZxN 228) ZgN 212) ZMx 28) 26) ZHv 4) 20) ZoK 84) 36) ZnK 100) ZdO 255) ZpW 253) 62) ZIN 239) ZtN 223) Zry 31) 63) (R (R (R (R (R ZDA (R (R (R (R (R ZwD (R Zsx (R ZhY ZES 118) 18) 54) ZMA 154) ZID 190) ZkN 215) ZjN 214) 176) Zfx 56) ZYw 23) Zbx 22) ZYv 16) 24) ZmN 217) ZBN 231) 87) ZtN 223) ZXG 89) ZoN 219) ZZM 203) ZTJ 103) ZIN 239) Zry 31) ZpW 253) ZmF 68) ZeH 91) ZVQ 11) 109) ZqA 47) 63) ZdO 255) ZXR 79) 75) 111) ZtV 127) 107) ZCN 235) ZVX 43) ZeO 256) ZFN 236) ZnN 218) ZKN 240) ZqN 220) ZvN 224) 95) ZHN 238) ZcO 254) ZTN 250) ZXM 202) ZrN 222) 86) ZKU 30) 62) 94) ZqR 93) ZUG 88) ZOF 80) ZrH 92) ZHM 128) ZLN 244) ZxN 228) ZnK 100) ZgN 212) ZWN 251) ZMx 28) 20) ZoK 84) 26) ZXN 252) ZDL 60) ZxL 123) ZdA 46) 38) 86) ZKU 30) 26) 94) ZqR 93) ZUG 88) ZOF 80) ZrH 92) ZHM 128) 62) 116) ZiT 40) ZCX 112) 95) ZhL 58) ZdF 10) ZdA 46) 38) 86) ZKU 30) 26) ZbF 78) 74) 94) ZqR 93) ZUX 32) ZUG 88) ZOF 80) ZrH 92) ZHM 128) ZkT 90) 120) 48) 62) ZfL 126) 122) ZgY 110) ZnJ 108) (R (R (R ZwD (R ZjY (R (R (R (R Ztx ZdV 18) Zkx 25) ZMx 20) ZDD 154) 28) 190) (R (R ZJS (R ZWO (R (R (R ZLX (R ZYK (R (R ZrF (R (R (R (R ZkF (R ZAF (R (R ZyS (R (R ZFL (R (R (R ZXO (R ZpR (R ZQL ZnD 61) 125) 63) ZXI 111) ZhM 127) 123) ZmB 60) 20) ZeY 83) 109) 107) ZeH 91) ZFF 79) ZVQ 11) 75) ZWE 68) 104) 119) ZvV 56) ZES 118) 62) 36) ZpK 116) 54) ZpK 116) 52) ZdA 46) 38) 86) ZKU 30) 62) ZbF 78) ZdF 10) ZhL 58) ZfL 126) 74) 122) ZgY 110) ZqR 93) 94) 95) ZUX 32) ZrH 92) ZOF 80) ZHM 128) ZUG 88) 120) ZnJ 108) 26) ZkT 90) 48) ZCX 112
    have ZlY:= R ZOO (R (R (R (R (R (R (R (R ZPO (R Zaa (R ZSO (R (R (R Zxy (R (R (R ZJX ZrS 23) ZOA 176) ZDy 148) 160) ZHv 4) Zex 24) 107) 20) 36) ZVX 43) ZpK 52) ZoK 84) ZnK 100) Zsw 16) ZLx 28) Zay 30) 32
    have ZmY:= R (R (R (R (R Zsx (R ZEL (R (R ZBA ZTz 44) ZMA 176) 60) 154) ZRI 122) ZdF 10) ZnJ 108) ZYR 46
    have ZnY:= R (R ZJS (R ZiX (R (R (R ZNO (R (R ZOO (R (R (R (R (R ZIW (R Zaa (R (R ZbG (R ZUQ (R (R (R ZTI (R ZqF (R ZsF (R (R (R (R (R ZDA (R ZBA (R ZkF (R ZVS (R (R ZlT (R (R ZFL (R ZXO ZmL 127) 123) ZnA 63) 39) ZTz 60) 87) 107) 44) 47) ZgH 91) ZVQ 11) ZLF 79) (R (R (R ZOO (R (R (R (R ZNO (R ZWO (R (R Zxy (R ZHR (R (R (R (R (R (R ZUO (R Zaa (R ZMO (R ZXO (R (R (R ZwD (R (R ZcL ZuM 128) ZES 118) 54) ZJK 119) ZoK 116) 127) 87) 84) 120) Zmy 63) ZZw 23) Zex 20) Zgx 56) Zbw 88) 31) 24) Zay 30) 62) 26) ZhL 58) ZfL 126) ZgL 90) 32) ZOA 160) ZID 190) 176) 75) 80) 122) ZmY 74) ZAR 18) 83) 82) ZCE 68) 84) 120) ZiT 40) ZCX 112) Zsw 16) ZLx 28) 32) ZkY 96) 26) ZkT 90) ZYR 46) 48) 36) ZnJ 108
    have ZoY:= R ZIx (R (R ZpT ZAw 23) ZnA 39) 19
    have ZpY:= R (R ZNO (R (R ZOO (R (R ZiX (R (R (R (R (R ZIW (R ZWO (R (R (R ZVI (R ZUI (R (R (R (R (R ZJS (R (R ZNO (R ZOO (R ZWO (R (R (R Zaa (R (R (R (R ZbG (R ZzR (R (R ZTX (R Zsx (R (R (R (R ZwD (R ZHR (R (R (R ZXO (R ZLX ZuM 128) 127) ZfT 119) Zmy 63) 31) 54) ZDD 190) ZFy 160) ZdA 46) 154) 38) ZAR 18) 86) 82) ZtH 92) ZTG 88) ZCE 68) 84) ZLx 28) Zay 30) 62) 32) 26) (R (R Zxy (R (R (R (R Zsx (R (R (R ZJO (R (R ZTX (R (R (R ZDA (R ZwD (R ZSO (R (R (R (R ZsG (R ZRH (R ZuG (R ZsG ZwH 94) 85) 93) 94) (R (R (R ZhX (R ZXO (R (R ZcJ ZqA 111) ZwL 123) 63) 128) ZPQ 127) ZTE 104) 70) ZvV 56) ZES 118) 107) 54) 47) ZXX 43) ZdA 46) 38) ZRG 88) 86) Zww 82) Ztw 22) 18) ZFD 190) ZOA 176) ZFy 154) 160) Zex 24) 20) 36) (R (R ZNO (R ZOO (R ZWO (R (R (R (R (R (R (R ZPO (R Zaa (R (R (R Zxy (R ZlR (R (R (R (R (R Zvx (R ZJO (R (R ZTX (R ZVW (R (R ZqS ZsB 54) ZdA 46) 53) 38) Zix 57) 86) 25) Ztw 22) Zvw 50) ZFy 154) ZDy 148) 18) 160) ZHv 4) Zex 24) 20) 36) ZpK 52) ZoK 84) ZnK 100) Zsw 16) ZLx 28) Zay 30) 62) 32) 26) ZhL 58) 116) ZbF 78) ZdF 10) ZhL 58) 74) 122) (R (R ZNO (R (R ZOO (R ZWO (R (R (R ZiX (R (R (R (R (R ZIW (R (R (R ZJS (R (R Zaa (R (R Zxy (R (R (R (R ZDA (R ZSO (R (R ZcJ (R ZbJ (R (R (R (R (R ZXO (R ZoY Zmy 31) 63) ZVQ 11) ZmL 127) ZqL 59) ZpL 91) 75) 123) ZIS 111) 107) 47) ZXX 43) ZOA 176) ZGy 155) 160) Zex 24) 20) (R (R ZIW (R (R ZNO (R ZiX (R (R (R (R ZWO (R (R (R ZJS (R ZOO (R (R (R (R (R (R (R (R (R ZIW (R (R ZNO (R ZiX (R (R (R (R ZWO (R (R (R ZJS (R ZOO (R (R (R (R (R (R (R (R ZNO (R ZIW (R ZiX (R (R (R (R ZWO (R (R (R (R ZJS (R ZOO (R (R (R (R ZnY (R (R Zxy (R (R (R (R (R ZDA (R ZBA (R ZwD (R ZSO (R (R ZLX (R (R ZFL (R (R ZbJ (R (R (R (R (R ZXO ZoY 63) ZVQ 11) ZmL 127) ZqL 59) ZpL 91) 75) ZfT 31) 123) ZIS 111) 119) ZTz 60) 107) 54) 44) 47) ZXX 43) ZFD 190) ZOA 176) ZGy 155) 160) Zex 24) 20) Zsw 16) ZLx 28) Zay 30) 32) 36) ZfX 58) ZlY 116) ZYR 46) 62) ZkY 96) ZCX 112) ZiT 40) 48) 120) 26) ZkT 90) ZnJ 108) (R (R (R (R (R ZqF (R Zaa (R ZJO (R ZmY Ztw 18) 22) 20) 74) ZRG 86) ZTG 84) ZVE 68) ZXE 80) 88) ZfX 58) Zsw 16) ZLx 28) Zay 30) 32) 36) ZlY 116) ZYR 46) 62) ZkY 96) ZCX 112) ZiT 40) 48) 26) ZkT 90) 120) ZnJ 108) (R (R ZXO (R (R ZHR (R (R (R (R ZDA (R ZSO (R (R (R (R ZcJ (R ZbJ (R ZMO (R (R (R (R (R ZIx (R ZyS ZAw 20) 19) ZVS 83) ZVQ 11) ZqL 59) ZpL 91) 23) 75) 123) ZlT 87) ZqA 111) ZnA 39) 107) 47) ZXX 43) ZOA 176) ZGy 155) 160) Zmy 31) 63) ZuM 127) 128) ZtH 92) ZTG 88) ZCE 68) Zsw 16) ZLx 28) Zay 30) 32) 36) ZlY 116) ZYR 46) 62) ZkY 96) ZCX 112) ZiT 40) 48) 26) ZkT 90) 120) ZnJ 108) 84) 36) ZlY 116) ZYR 46) 120) ZnJ 108) ZiT 40) ZCX 112) Zsw 16) 48) ZLx 28) Zay 30) 62) 32) ZkY 96) 26) ZkT 90) 110) Zay 30) 62) 120) ZnJ 108) ZiT 40) ZCX 112) Zsw 16) 48) ZLx 28) 32) ZkY 96) 26) ZkT 90
    have ZqY:= R (R (R (R (R ZOO (R (R (R (R (R (R (R (R (R (R ZPO (R Zaa (R (R (R (R ZMO (R Zxy (R Zyy (R ZlT (R (R (R (R ZJO (R ZXO (R (R ZlV (R ZcM (R (R (R ZtV (R ZuT ZQz 44) 43) ZML 93) ZPA 164) 125) 176) ZzK 118) 127) 86) Zmy 63) Zby 94) ZYx 22) 39) 31) 30) 87) ZHv 4) Zex 24) ZMS 23) 20) 36) ZlY 62) ZNX 160) ZpK 52) ZoK 84) ZnK 100) ZnJ 108) ZiT 40) Zsw 16) ZLx 28) 32) ZfL 122) ZAM 128) ZYR 46) ZEJ 78
    have ZrY:= R ZbJ ZnF 75
    have ZsY:= R (R ZJS (R (R (R (R (R (R ZtS (R (R ZDA (R ZXO (R (R ZSO (R (R ZEL ZrY 92) ZqA 111) 107) ZTz 60) 63) 47) ZXX 43) 44) ZlV 127) ZiT 40) ZfL 122) ZAM 128) ZYR 46) 36) ZnJ 108
    have ZtY:= R (R ZOO (R ZHR (R Zxy (R (R (R (R (R ZXO (R ZJO ZUS 86) 127) Zcx 22) Zgx 56) ZfT 119) Zmy 63) 24) 31) 32) ZET 88
    have ZuY:= R ZIW (R (R (R ZNO (R ZiX (R (R (R ZOO (R (R (R ZpY (R (R (R ZVI (R ZTI (R (R ZJS (R ZsY (R (R (R (R (R (R (R ZtY (R (R (R ZJO (R (R ZcM (R (R ZOO (R (R (R ZMO (R ZlT (R (R (R ZJS (R (R (R (R ZKL (R ZEL (R (R (R (R ZXO (R (R (R (R ZCQ (R ZcL ZNK 119) 55) ZMT 56) ZnA 47) Zmy 31) 63) (R (R ZJS (R (R (R ZEL (R (R ZKL (R (R (R (R (R (R (R (R ZeL (R ZcL (R ZAF (R (R (R (R ZrV Ziw 15) ZjV 52) ZPE 71) ZYE 80) 79) 56) 104) ZeM 95) ZfM 63) ZML 93) ZJK 119) ZiT 40) ZwJ 109) ZEJ 78) 123) ZTz 44) 60) ZAM 128) ZfL 122) 36) ZnJ 108) 127) ZJC 59) ZTz 44) 60) 123) ZfL 122) ZAM 128) ZYR 46) 36) ZnJ 108) ZET 88) 39) 87) ZMS 23) Zsw 16) 32) (R (R Zaa (R (R (R Zyy (R (R ZeL (R ZcL (R (R ZyR (R ZsG Zww 82) 18) ZTE 70) 56) 104) ZfT 119) 31) ZHv 4) Zex 24) 20) ZtH 84) 92) 125) ZzK 118) 86) Zby 94) ZYx 22) 30) (R ZIW (R ZiX (R (R (R ZOO (R (R ZpY (R (R (R ZVI (R ZTI (R (R ZNO (R (R ZsY (R (R (R (R (R (R ZNO (R (R ZOO (R (R ZIW (R ZiX (R (R ZpY (R (R (R ZVI (R (R (R Zaa (R (R (R ZnY ZfX 58) ZtH 92) ZTG 88) 84) ZAM 128) ZqY 116) 110) ZfL 122) ZnJ 108) 126) ZCX 112) 48) 120) Zay 30) 32) ZkY 96) 26) ZkT 90) (R Zxy Zex 24) 20) Zay 30) ZLx 28) ZOA 160) 176) ZqY 116) 26) ZkT 90) 74) 110) ZfL 122) ZnJ 108) 126) Zsw 16) 32) ZkY 96) ZCX 112) 48) 120) 62) ZET 88) ZSA 171) ZPA 164) ZLA 148) ZOA 160) 176) 36) ZqY 116) 74) 110) ZAM 128) ZfL 122) 126) ZLx 28) Zsw 16) 32) ZkY 96) ZCX 112) 48) 26) ZkT 90) ZnJ 108) 120
    have ZvY:= R ZWO (R (R (R (R ZVO (R (R ZTO (R (R ZWC (R (R (R ZJO (R ZiS (R (R (R (R (R ZIW (R (R (R ZaS (R (R (R ZwD (R (R (R (R (R ZaL (R (R (R (R (R (R (R ZXO (R (R (R ZSK (R ZRD ZQJ 47) 103) ZaY 55) ZRW 87) 63) ZYW 127) ZUG 88) ZOF 80) ZLM 128) (R (R (R ZPS (R Zaa (R (R (R (R ZJw (R Zvx (R (R (R (R ZAv (R ZMQ Zix 57) 129) ZBw 3) ZCw 51) ZNQ 2) 25) 19) ZHv 4) Zex 24) ZdF 10) 20) 74) ZpH 84) ZnH 90) 92) ZfT 31) 119) ZzB 50) ZsB 53) ZBU 56) ZES 118) 54) Zay 30) ZUG 88) 111) ZOI 104) ZLM 128) 120) ZeE 191) ZaD 148) ZbD 154) ZCz 40) 36) 86) ZtR 22) ZKD 190) 188) ZVT 59) 112) ZZT 28) 60) ZOF 80) ZHU 58) ZuY 124) 62
    have ZwY:= R (R (R ZvK ZCE 84) ZDE 100) ZQS 52
    have ZxY:= R (R ZuW (R ZBA ZhD 176) 188) ZuY 124
    have ZyY:= R ZPO (R ZOT ZNI 104) 100
    have ZzY:= R (R (R (R ZaR (R ZjS (R (R ZAF ZFF 79) ZqR 93) 95) 75) ZpH 92) ZUG 88) ZOF 80
    have ZAY:= R (R ZMO (R ZAF (R (R (R (R ZjS (R ZKF ZnF 75) 92) ZIE 71) Ziw 15) ZnS 95) 79) 87) ZZS 93
    have ZBY:= R ZSO (R ZVO (R ZXO (R (R (R ZcJ ZvL 123) ZHC 59) ZqA 111) 63) 60) 107
    have ZCY:= R ZIW (R ZyY (R ZWO (R (R (R (R ZVO (R (R (R (R (R (R ZNO (R ZPS (R (R (R (R (R (R (R ZPS (R (R (R ZIW (R ZyY (R ZWO (R (R ZVO (R (R (R ZTO (R ZaS (R (R (R (R (R (R (R (R ZWC (R ZYS (R Zaa (R (R (R (R (R (R ZMO (R ZAF (R (R (R ZWR (R ZlI (R (R ZHE (R (R ZJG ZmV 83) ZmG 85) 86) ZKv 6) 94) 70) ZIE 71) ZnS 95) 79) 87) ZZS 93) ZrS 23) ZHv 4) ZkH 91) ZaD 148) 20) 92) 188) ZbT 84) ZLM 128) ZuJ 109) ZxJ 102) ZVT 59) ZOI 104) (R (R (R (R (R ZPS (R (R ZNO (R (R ZTO (R (R (R (R ZQO ZvY 38) ZuJ 109) ZxJ 102) ZAJ 46) 112) ZQS 52) 26) ZbF 78) 74) ZRQ 90) ZwY 68) ZOF 80) ZuY 124) 32) 111) 112) ZUG 88) ZZT 28) 60) ZHU 58) 62) 36) 120) ZQS 52) ZbF 78) 74) ZRQ 90) ZwY 68) ZOF 80) ZuY 124) (R (R (R (R ZuW (R (R (R (R (R (R ZxY (R ZGA (R (R (R (R ZSO (R (R ZBY (R (R (R ZkR (R ZcJ (R (R (R (R ZvR (R (R (R (R Zsx (R ZMO (R (R ZIx (R ZsS (R (R ZeG ZAR 82) ZAw 20) 84) 19) ZVS 83) 23) 18) ZcI 31) ZYH 87) ZKU 30) 95) ZJC 59) ZnF 92) ZVQ 11) 123) 75) ZYJ 111) ZyM 128) 127) ZKQ 91) 107) Zsw 32) ZVv 4) ZXX 43) 47) 16) (R (R (R (R (R (R (R ZyY (R ZVO (R (R (R (R (R (R (R (R Zaa (R (R ZAY ZrS 23) ZHv 4) 20) ZzY 84) (R (R (R (R (R ZWO (R ZNO (R (R (R (R ZVO (R (R ZiS (R (R (R (R (R (R (R ZWC (R ZvK (R (R (R (R (R (R ZwD (R Zsx (R (R (R (R ZSO (R ZcJ (R ZaL (R ZeG (R ZvL (R ZVS ZJK 87) 127) 83) 119) 123) 107) ZfO 82) ZES 118) ZkX 43) 18) 54) ZiO 20) ZpH 92) ZhD 176) ZbD 154) ZKD 190) 84) 188) ZoO 100) ZkO 91) ZsO 56) ZeK 111) ZgK 128) ZVT 59) 36) ZOI 104) 60) ZUG 88) ZQS 52) Zay 30) 26) 62) ZYR 46) Zsw 16) ZOS 40) ZwY 68) 32) ZuJ 109) ZeK 111) ZgK 128) ZUG 88) ZZT 28) 60) 36) ZQS 52) ZRQ 90) ZwY 68) ZOF 80) ZdF 10) ZbF 78) 112) ZhD 176) ZcD 155) ZbD 154) ZaD 148) 188) ZTz 44) ZOS 40) ZYR 46) 48) ZdF 10) 74) 26) ZRQ 90) ZwY 68) ZQS 52) ZUG 88) ZZT 28) 60) ZOF 80) ZHU 58) ZuY 124) 62) 36) 120
    have ZDY:= R (R Zaa (R (R (R (R ZyS (R ZbG (R ZrF (R (R ZVS (R ZzR (R (R ZXW ZnS 95) ZGF 79) 86) 87) ZgH 91) 75) 82) 83) ZFQ 90) ZpH 92) ZCE 68) 84) ZOF 80
    have ZEY:= R (R ZIW (R ZyY (R ZWO (R (R (R (R ZVO (R (R (R ZTO (R ZaS (R (R (R (R (R (R (R (R ZQO (R (R ZDY (R (R (R ZWC (R (R (R (R (R ZYS (R (R (R (R ZAF (R ZRO (R ZPS (R (R (R ZSO (R (R ZuT ZSz 44) ZuI 100) 43) ZpF 68) ZMJ 107) 74) 39) 79) ZnH 90) (R ZOO (R ZTO (R (R (R ZaS (R (R ZAF ZPJ 79) ZZS 93) 111) ZLM 128) ZUG 88) 112) 96) 103) ZZS 93) 92) ZbT 84) (R (R ZVO (R ZTO (R (R ZWO (R (R (R (R ZWC (R (R (R ZIW (R (R ZaS (R (R (R ZNO (R (R ZRQ (R (R (R ZJO (R (R ZtF (R (R (R (R ZpI (R ZMO (R ZAF ZSH 93) 87) 95) ZGF 79) ZsS 23) ZHH 94) 75) ZCE 84) 86) ZnH 92) ZcF 74) 68) ZtR 22) 90) ZvY 26) ZUG 88) 111) ZLM 128) 120) ZKD 190) ZaD 148) 188) ZZT 28) ZOF 80) ZHU 58) 62) ZVT 59) 112) 60) ZuY 124) 32) ZeD 164) ZaD 148) 188) ZmB 52) ZHv 4) 20) ZCz 40) 38) ZLM 128) ZuJ 109) ZxJ 102) ZzJ 78) ZAJ 46) ZVT 59) ZOI 104) 111) 112) ZUG 88) ZZT 28) 60) ZOF 80) ZHU 58) ZuY 124) 62) 36) 120) ZCY 116
    have ZFY:= R ZzY ZCE 68
    have ZGY:= R ZIW (R ZyY (R (R ZVO (R ZEY (R (R (R ZWO (R (R (R (R (R (R (R (R (R (R ZVC (R (R (R (R ZIW (R ZyY (R (R ZVO (R (R (R ZPS (R (R Zaa (R (R (R ZAY ZsS 23) ZmB 52) ZHv 4) 20) ZFY 84) 74) ZUG 88) ZZT 28) 60) ZOF 80) 36) 120) (R (R (R ZtF (R (R ZOO (R ZkI (R ZnI (R (R (R ZAF ZNF 78) ZMF 79) ZCH 93) 94) 80) 96) (R ZjI (R ZFR ZFF 79) 94) 95) 75) ZnH 92) ZcF 74) 90) (R ZyY (R ZVO (R (R (R (R (R ZVC (R (R (R (R ZQO (R (R (R (R (R (R ZWO (R (R (R (R (R (R ZHA (R ZZK (R ZhX (R ZSO (R ZcJ (R ZBY (R (R (R (R ZbJ (R ZNO (R ZpI (R ZRQ ZoF 68) 92) 90) 75) Ziy 94) Zay 26) ZhM 95) 127) 123) 107) 30) 119) 47) ZKT 43) ZkO 91) ZsO 56) Zsw 16) ZUG 88) 62) ZYR 46) ZEz 40) ZOI 104) ZgK 128) ZeK 111) 38) ZxJ 102) ZKD 190) ZhD 176) 188) ZVT 59) ZZT 28) ZOF 80) ZTz 44) 60) 36) 32) ZaD 148) 188) ZuJ 109) ZeK 111) ZzJ 78) ZgK 128) ZVT 59) ZUG 88) ZZT 28) ZOF 80) ZHU 58) 62) ZCY 116) ZTz 44) 48) 60) ZuY 124) 36) 120
    have ZHY:= R ZIW (R ZyY (R (R ZVO (R (R (R (R (R (R (R (R ZxY (R ZBA (R (R (R Zaa (R ZVC (R (R (R (R (R (R ZqF (R ZSO (R ZXO (R ZcJ (R (R (R ZDY ZqJ 109) ZyM 128) ZbF 78) 111) 127) 107) 74) ZJC 123) ZHC 63) ZIC 43) ZpH 92) ZCE 68) 59) 84) ZhD 188) ZmB 20) 176) 52) ZUG 88) ZZT 28) ZOF 80) ZHU 58) ZYR 46) ZEz 40) ZTz 44) 60) ZuY 124) 36) 120
    have ZIY:= R ZSO ZkR 107
    have ZJY:= R ZVO (R ZSO (R (R (R (R (R (R Zaa (R (R (R ZcG (R ZvF (R (R ZVS (R (R ZlT ZyT 39) ZVQ 11) 87) ZgH 91) 75) 83) ZpH 92) ZCE 68) 84) ZmB 20) ZQS 116) ZUG 88) ZOF 80) ZIC 59) 43) 60
    have ZKY:= R (R ZkF ZFF 79) ZeH 91
    have ZLY:= R (R ZIW (R (R (R ZVO (R ZWO (R (R ZWO (R (R (R ZVO (R ZIW (R (R (R ZyY (R ZEY (R (R (R (R (R (R ZEY (R ZWO (R (R (R ZHY (R (R ZIW (R ZyY (R (R ZVO (R (R (R (R (R (R (R ZEY (R ZWO (R (R (R ZHY (R (R ZIW (R ZyY (R (R ZVO (R (R (R (R (R (R (R ZNO (R ZPS (R (R (R (R ZNO (R ZyY (R ZVO (R (R (R ZWO (R (R (R (R ZkI (R (R (R (R ZNO (R ZWO (R (R (R Zaa (R (R ZaR (R ZcG (R ZbG (R (R (R (R ZkW ZLX 54) ZAR 18) ZeY 119) ZeH 91) 82) 83) 75) ZCE 68) 84) ZUG 88) ZKU 30) 62) 26) ZOF 80) (R (R ZxQ (R (R (R (R (R ZwD (R Zsx (R (R ZLX (R (R ZSO (R ZuS (R (R ZiY ZhM 127) ZXR 79) 123) 107) ZXA 50) 119) ZXX 43) 18) 54) ZhD 176) ZbD 154) ZeE 191) ZKD 190) 188) ZmB 52) 20) ZKU 30) 95) ZqR 93) ZUG 88) ZOF 80) 62) ZEz 40) ZTz 44) 60) 36) 26) (R (R (R (R Zaa (R (R ZxQ (R (R ZGA (R (R ZBY ZIY 127) ZXX 43) 47) ZhD 176) 188) ZmB 52) 20) ZnF 75) ZpH 84) ZkH 91) 92) ZbF 78) ZdF 10) 74) 26) ZZT 28) ZOF 80) ZHU 58) ZYR 46) ZEz 40) ZTz 44) 60) ZuY 124) 36) 120) Zsw 32) 16) ZGY 112) ZCY 116) 62) 48) (R ZRQ (R (R (R (R ZtF (R ZjI (R ZkI (R Zaa (R (R (R (R (R ZFR (R ZJO (R ZuW (R (R (R ZQO (R ZwD ZAB 54) 38) ZKD 190) ZvJ 102) 188) 22) 109) ZmB 52) ZHH 86) ZKH 30) ZFF 79) 20) 95) 94) 75) ZCE 84) ZnH 92) ZcF 74) 68) 90) ZUG 88) ZOF 80) ZHU 58) ZYR 46) ZTz 44) 60) ZuY 124) 36) 120) Zsw 32) 16) ZGY 112) ZCY 116) 62) 48) (R (R ZXO (R (R ZVC (R (R ZGA (R (R ZBY (R (R ZSO (R ZbJ ZiF 75) 107) ZqA 111) 91) ZXX 43) 47) ZhD 176) 188) ZHC 59) 63) ZyM 127) 128) ZGY 112) ZTz 44) ZEz 40) ZYR 46) 48) 36) ZHU 58) ZZT 28) 120) 60) ZuY 124) ZOF 80) 62) (R (R (R (R (R (R ZSO (R ZPO (R ZTO (R (R (R (R (R ZGA (R (R (R (R (R (R ZTC (R ZUC ZGC 58) 64) (R (R (R (R (R ZNO (R Zaa (R (R ZvF (R (R (R (R ZRO (R (R ZoI (R (R (R ZAI (R ZTS (R (R ZFR ZqJ 109) ZIF 79) 111) 71) ZCT 119) ZII 104) 94) ZvR 127) 103) ZKY 95) ZyT 39) ZVQ 11) 75) ZCE 68) 84) 90) ZRx 92) ZQx 20) ZNx 26) ZiR 32) 28) ZJY 52) ZSA 171) ZhD 188) ZcE 191) 176) ZEz 40) ZYR 46) ZIC 59) ZLT 47) 48) 36) 43) ZeF 74) ZkJ 112) ZmJ 100) ZgJ 107) ZoJ 44) 108) 62) 60) ZuY 124) ZUG 88) 120) ZOF 80
    have ZMY:= R (R Zaa (R (R ZaR (R ZcG (R ZbG (R ZPX ZgH 91) 82) 83) 75) ZCE 68) 84) ZOF 80
    have ZNY:= R (R ZVO (R ZIW (R (R ZLY (R (R (R (R ZTO (R ZQO (R (R (R ZLY (R (R ZTO (R (R ZQO (R (R ZIW (R (R (R (R (R (R (R (R (R ZVO (R (R ZyY (R ZTI (R (R (R (R (R ZyY (R ZTO (R (R (R (R ZVO (R ZWQ (R (R ZkI (R (R (R ZxR (R ZXO (R (R (R (R (R ZrF (R (R (R (R (R ZYK (R ZeL (R ZSO (R ZbY ZWB 55) 43) 119) 56) ZdJ 107) ZwY 116) ZWE 104) ZvL 123) 68) ZHC 59) ZbI 31) ZVH 91) ZFF 75) 63) 79) ZaM 118) ZwW 127) 95) ZYS 111) 94) 60) ZUG 88) ZOF 80) ZDM 128) 48) 36) (R (R (R (R Zaa (R (R (R (R ZVO (R ZTC (R (R (R ZSO ZaJ 107) ZJC 123) ZwR 43) 59) 60) (R (R (R (R ZGA (R (R ZAF (R ZBY ZnV 127) 79) ZXX 43) 47) ZZS 93) ZhD 176) ZaD 148) 188) ZmB 52) ZHv 4) 20) ZnF 75) ZpH 84) ZkH 91) 92) (R ZNO (R (R ZTO (R ZVO (R (R (R (R (R ZQO (R (R (R (R ZBA (R (R (R (R (R (R ZTO (R ZVO (R (R (R ZQO (R (R (R (R ZBA (R (R (R (R (R (R (R ZMY (R (R (R ZTC (R ZSO (R (R (R ZXO (R ZuS (R ZxW ZEH 94) 93) 127) ZJC 123) ZHC 63) 107) 59) ZiR 43) ZmB 52) 20) (R (R ZTO (R (R ZQO (R (R (R (R ZBA (R (R (R ZVO (R (R (R (R (R (R ZTC (R ZrF (R ZSO (R (R (R ZXO (R ZxW ZxR 94) 127) ZhF 79) ZHC 63) 107) 75) 59) ZiR 43) ZwY 68) ZQS 52) ZwJ 109) ZZT 28) 60) ZOF 80) ZhD 188) 176) Zsw 16) ZFJ 46) ZDz 40) 38) ZBJ 102) 48) ZyJ 112) 116) ZwJ 109) ZEJ 78) ZZT 28) ZOF 80) ZhD 188) 176) Zsw 16) ZFJ 46) ZDz 40) 38) ZBJ 102) ZTz 44) 60) 48) ZyJ 112) (R (R Zaa (R (R (R (R ZJw (R ZIw (R ZTC (R ZSC (R (R (R (R (R (R ZCy ZTx 28) Zex 24) Zsw 16) ZyE 64) Zrx 30) ZFx 31) 58) 59) 18) 19) ZmB 52) ZHv 4) Zex 24) 20) ZpH 84) 92) ZLA 148) ZhD 188) ZOA 160) 176) Zsw 16) ZFJ 46) ZDz 40) 38) ZBJ 102) ZZT 28) ZOF 80) ZTz 44) 60) 48) ZyJ 112) 26) 32) ZcF 90) ZTz 44) 74) 36) ZZT 28) 60) ZuY 124) ZUG 88) ZOF 80) ZWI 122) ZFJ 46) ZwJ 109) ZEJ 78) ZDM 128) 120) ZDz 40) 38) ZBJ 102) 48) ZyJ 112) 126) (R (R (R (R (R ZSO (R ZPO (R ZXX (R (R (R (R (R ZwR (R (R (R ZNO (R ZWQ ZJH 94) 90) ZRx 92) ZNx 26) 28) ZiR 32) ZJY 52) ZSA 171) ZhD 188) 176) 36) 43) ZeF 74) ZmJ 100) ZgJ 107) ZoJ 44) 108) ZDz 40) 38) 48) ZBJ 102) ZFJ 46) ZyJ 112) 126) ZOF 80) 120) 60) ZuY 124
    have ZOY:= R ZSO ZcJ 107
    have ZPY:= R ZlT (R ZTO (R (R (R (R (R ZXO (R (R ZCQ ZnA 47) ZHC 59) 63) ZJK 127) ZNK 55) ZfT 31) Zsw 16) 48) 39
    have ZQY:= R ZJO ZzK 86
    have ZRY:= R ZQY ZYx 22
    have ZSY:= R (R ZVO (R (R (R ZIW (R (R (R ZOO (R (R (R (R (R ZVO (R (R ZOO (R (R ZIW (R ZyY (R (R ZIW (R ZyY (R (R ZVO (R (R ZOO (R (R ZWO (R (R (R (R ZWO (R (R ZIW (R ZyY (R ZVO (R (R ZOO (R (R ZTO (R (R (R (R (R (R (R (R ZQO (R (R (R ZVO (R ZTO (R (R (R ZWO (R ZOO (R (R (R ZVC (R (R (R ZHR (R (R ZwD (R (R (R ZJO (R (R ZXO (R (R (R ZaL ZRG 88) ZxM 128) ZjX 56) 127) ZES 118) 86) ZfT 119) Zmy 63) 54) ZtR 22) 31) ZKD 190) ZdD 160) 188) (R ZVO (R ZTO (R (R ZOO (R (R (R (R ZSO (R ZWC (R (R (R ZXO (R ZHR Zmy 31) 63) ZdD 160) ZBR 127) 188) 107) Zcz 52) ZSz 43) ZPx 28) 32) ZVT 59) 112) 60) 44) ZPx 28) 32) 62) ZOI 104) ZVT 59) 112) 60) (R (R (R (R (R (R ZNO (R (R ZTI (R (R ZJO (R (R ZNO (R ZQO (R ZWO (R ZyY (R ZVO (R ZOO (R (R ZqF (R ZtF (R (R (R (R Zaa (R (R (R ZWC (R (R (R (R (R ZIw (R ZJw (R (R (R (R ZMO (R ZaH (R ZvG (R ZsG (R (R (R (R ZAF (R ZVG (R ZBD (R (R (R Zyy ZOR 16) ZAx 31) Ziw 15) 61) 25) 79) ZES 54) ZgG 93) ZdH 91) 118) 85) 89) 87) ZBw 3) ZTF 82) ZsS 23) 19) 18) ZfD 166) ZaD 148) ZKD 190) ZdD 160) 188) ZmB 52) Zex 24) 20) ZCE 84) ZQE 70) ZIv 4) 75) 68) ZPx 28) 32) 60) 36) 62) 38) 90) ZRG 88) 86) (R (R (R (R Zaa (R (R (R (R ZWC (R (R (R (R (R (R ZJw (R (R (R (R ZMO (R ZlT (R (R ZiK (R (R ZXO (R (R (R Zyy (R (R ZOY (R (R (R (R Zbz (R ZTD (R ZMR ZHy 50) 61) 34) ZrA 47) ZMy 35) ZSz 44) 43) Zow 15) 16) Zmy 31) ZvL 123) 63) ZxM 127) 128) (R ZMO (R ZlT (R ZTO (R (R (R ZyY (R (R ZSO (R (R (R (R ZuT (R ZMz (R (R (R (R ZuF ZpJ 108) ZPF 80) ZVQ 75) ZDE 68) 11) 100) ZMy 35) ZSz 44) ZsA 47) 43) (R ZMO (R ZJO (R (R ZTO (R (R (R (R ZXO (R ZAF (R (R (R (R ZvG (R ZHG ZLE 71) 70) ZCR 119) ZgG 85) Zmy 31) 93) 63) ZMJ 79) ZNJ 47) ZBR 127) 112) ZRG 88) 86) 87) 107) 36) ZPF 80) ZVT 59) 112) 39) 87) 111) 39) 87) ZDw 83) ZCw 51) ZsS 23) 19) ZgD 171) ZeD 164) ZaD 148) ZeE 191) ZdD 160) 188) ZmB 52) ZHv 4) Zex 24) 20) ZoH 84) ZYG 82) ZjH 91) 92) 122) ZcF 74) 90) Zey 94) Zcy 22) Zdy 14) ZWx 29) Zay 26) 30) ZCz 40) 38) ZuJ 109) ZxJ 102) ZzJ 78) ZAJ 46) ZVT 59) ZPF 80) ZOI 104) 112) ZPx 28) 32) ZNY 96) 60) 36) 120) ZHU 58) 62) ZuY 124) (R (R (R (R (R (R ZBA (R (R (R (R (R (R ZVC (R ZSC (R ZMO (R ZJO (R (R (R (R (R (R (R ZXO (R ZOY (R Zaa (R (R (R (R (R ZGJ (R (R (R ZPS ZFQ 90) ZbF 74) ZBF 80) 78) (R (R ZbL ZAK 118) ZLI 104) 102) ZCE 68) ZqJ 109) ZJK 119) 84) 111) 127) ZmB 20) ZGT 56) ZQS 116) ZJC 123) ZHC 63) ZIC 43) 86) 87) 52) 59) ZET 88) ZKS 22) ZMS 23) ZhD 188) ZOA 160) 176) (R ZyY (R ZVO (R (R (R ZOO (R (R (R ZWO (R (R (R (R (R (R (R ZVC (R (R (R (R (R (R (R (R ZMO (R ZJO (R ZSO (R ZOY (R ZlT (R ZbJ (R (R (R ZvL (R (R ZAF (R (R (R (R ZnM (R ZGG (R (R (R (R ZBD (R ZtG ZES 118) 54) ZLE 70) ZPL 61) ZxH 94) 71) 125) ZdI 95) ZgG 85) ZJK 119) 93) ZsR 63) 127) ZhF 79) ZiF 91) 75) 39) 123) 107) 86) 87) ZKT 43) ZET 88) ZKS 22) ZMS 23) ZhD 176) ZKD 190) ZdD 160) 188) ZuJ 109) ZeK 111) ZzJ 78) ZgK 128) ZVT 59) ZPx 28) 62) ZYR 46) Zsw 16) 32) ZEz 40) ZTz 44) 60) 36) 112) ZTz 44) ZEz 40) Zsw 16) ZYR 46) 48) ZHU 58) 62) ZPx 28) 32) ZNY 96) 60) ZuY 124) 36) 120) (R (R (R (R (R (R ZTO (R ZTI (R ZQO (R (R (R (R (R ZtS (R ZNO (R (R (R (R (R (R ZMO (R ZlT (R (R (R ZVO (R ZOO (R (R (R ZMO (R (R (R ZVO (R (R ZTC (R (R (R (R ZSO (R ZXO (R ZuS (R (R (R ZpM ZdI 95) ZML 125) ZJK 119) 93) 127) 107) ZJC 123) ZHC 63) ZiR 43) 59) ZPx 28) 60) (R (R (R ZtY (R ZcL ZRY 118) 30) ZGT 56) ZQS 116) 52) ZET 88) 87) ZMS 23) ZPx 28) 32) 60) (R (R (R (R (R ZXO (R (R (R (R (R ZHR (R Zyy (R ZVC (R ZTC (R ZCQ (R ZTD (R (R (R (R (R (R (R (R ZTA (R (R (R (R ZqD (R Zpz Zgz 37) 45) ZDB 54) ZsD 189) ZEB 182) 177) ZqB 53) ZeB 51) ZyC 57) ZCC 50) ZUv 6) ZYx 22) ZVx 29) 61) 55) 52) 58) 24) 30) ZMT 56) ZnA 47) ZHC 59) Zmy 31) 63) ZSL 125) ZVL 118) ZWL 62) ZrM 127) 128) ZPY 119) 39) 87) ZMS 23) ZQA 166) ZhD 188) ZcE 191) ZOA 160) 26) 176) ZcF 90) ZTz 44) ZEz 40) Zsw 16) 38) 74) 48) ZEJ 78) ZBJ 102) ZFJ 46) ZWI 122) ZyJ 112) 126) 36) 120) ZPx 28) 32) ZNY 96) 60) ZuY 124) (R (R (R (R (R (R (R (R (R ZSO (R (R ZPO (R (R ZTO (R (R (R (R (R (R (R (R (R ZGA (R (R (R (R (R (R (R (R ZiR (R ZVC (R (R ZMO (R (R (R (R ZlT (R (R (R (R Zaa (R (R ZyT (R (R (R (R (R (R (R ZWO (R (R ZtY (R ZOQ (R (R (R (R (R ZvF (R (R (R (R (R ZNO (R (R (R (R (R (R ZJO (R (R (R (R (R (R ZcL (R ZtG (R ZsG (R (R ZXO (R (R (R (R (R (R (R (R ZOM ZtN 223) ZeN 211) ZhN 213) ZaO 253) Zmy 31) ZZF 83) ZhG 21) ZSL 125) 63) ZdO 255) 82) 85) 128) ZON 246) ZUS 127) ZzK 118) ZlN 217) ZsN 222) 86) ZjN 214) Zmx 25) Zby 94) ZYx 22) ZoN 219) 26) ZnN 218) ZlH 91) ZoH 90) ZBN 231) 92) ZII 103) ZTE 70) ZYE 80) ZzN 230) 104) 30) ZBJ 102) 126) ZbO 254) (R Zaa (R (R ZOO (R (R (R ZNO (R ZJO (R (R ZbG ZoH 92) ZRF 82) 86) 90) ZKS 22) ZAC 26) 32) ZCE 68) 84) 62) ZaN 203) ZVQ 75) ZCE 68) ZQN 247) 11) ZRN 248) 84) ZfN 212) ZMN 244) ZPY 119) 39) ZgB 56) ZmB 20) ZQS 116) 87) ZkN 215) 58) 52) ZET 88) ZMS 23) ZSA 171) ZhD 188) ZOA 160) ZGN 238) ZVN 251) 176) ZIN 239) ZEz 40) Zsw 16) ZYR 46) ZIC 59) ZLT 47) ZUN 250) ZYM 202) 48) ZKN 240) 36) ZxN 228) 43) ZDN 235) ZEN 236) ZPI 122) ZeF 74) ZkJ 112) ZmJ 100) ZgJ 107) ZoJ 44) 108) ZpN 220) ZPx 28) 32) ZwN 224) ZNY 96) 120) ZeO 256) ZYN 252) 60) ZuY 124
    have ZTY:= R ZTO ZgR 112
    have ZUY:= R (R ZkF ZGF 79) ZVQ 11
    have ZVY:= R (R ZpT ZsS 23) ZuT 39
    have ZWY:= R ZVO (R (R (R ZVC (R ZDW (R (R (R (R (R (R ZSO (R ZXO (R ZOY (R ZDY ZUJ 109) 111) 127) 107) ZmB 20) ZQS 116) ZJC 123) ZHC 63) ZIC 43) 52) 59) ZbF 78) ZTz 44) 60
    have ZXY:= R ZSO (R (R (R (R ZrF (R ZBY (R (R ZCW ZNS 109) ZhF 79) 127) 75) ZHQ 91) ZCE 68) ZOF 80) 107
    have ZYY:= R ZTO (R ZgR ZPF 80) 112
    have ZZY:= R (R ZyT ZYI 107) ZVQ 11
    have ZaZ:= R (R (R ZVO (R ZIW (R (R (R (R ZyY (R ZkS (R (R ZUI (R (R ZNO (R (R ZYY (R (R (R (R (R (R ZyY (R ZVO (R ZVC (R ZSC (R (R (R (R (R (R (R ZSO (R ZXO (R Zaa (R ZaJ (R (R (R (R ZnU (R (R ZyS (R ZzR (R ZVS (R ZUS ZJK 119) 87) 86) 83) ZiF 91) 82) ZnF 92) ZTG 88) ZCE 68) 75) 84) 127) 107) ZmB 20) ZGT 56) ZQS 116) ZJC 123) ZHC 63) ZIC 43) 52) 59) 60) 36) (R (R (R (R ZCA (R ZMO (R (R ZlT (R ZSO (R (R (R ZbJ (R ZXO (R (R (R (R (R ZAF (R (R ZnM ZdI 95) ZML 125) 93) ZJK 119) ZNS 109) ZrM 128) ZhF 79) 127) 75) ZnA 63) ZoA 111) 107) 39) ZLT 43) 87) 47) ZMS 23) ZhD 176) ZdD 160) 188) (R ZyY (R ZVO (R (R (R (R (R (R (R (R ZmK (R ZVC (R (R (R (R (R (R (R (R ZMO (R (R ZXO (R (R (R ZSO (R (R (R ZVO (R (R (R (R ZMO (R ZlT (R (R (R ZyY (R (R (R (R (R (R ZrF (R (R (R (R ZMO (R ZlT (R (R (R (R (R (R ZAF (R (R (R ZpM (R (R (R ZuT (R Zyy ZWv 24) 4) Zmy 31) ZCO 100) 63) ZdI 95) ZML 125) 93) ZJK 119) ZRJ 79) ZJJ 109) ZEz 40) ZCM 128) 39) 87) ZMS 23) Zsw 16) (R ZuL ZcH 91) 123) 92) ZpV 68) ZZY 75) ZMy 35) ZEz 40) ZTz 44) 36) ZPF 80) ZVT 59) 39) 87) ZMS 23) Zsw 16) ZPx 28) 60) ZLJ 107) (R (R ZOQ ZGT 56) ZQS 116) 52) 43) ZJK 119) ZLJ 107) 127) (R (R ZMO (R (R (R (R (R ZHR (R ZaL ZRY 118) 30) ZCR 119) ZMT 56) Zmy 31) ZET 88) 87) ZMS 23) 63) 87) ZET 88) ZMS 23) ZgD 171) ZeD 164) ZeE 191) ZdD 160) ZuA 47) 188) 111) ZCM 128) ZVT 59) ZPF 80) ZOI 104) ZPx 28) Zsw 16) ZTz 44) 60) 36) 112) ZTz 44) ZEz 40) Zsw 16) 48) ZbF 78) 26) (R (R ZIW (R (R (R ZVO (R (R (R (R ZyY (R ZkS (R (R ZUI (R ZNO (R (R (R ZTY (R (R (R (R (R ZWY (R (R (R ZCA (R (R (R (R (R (R ZTY (R (R (R ZyY (R (R ZVO (R (R (R Zaa (R (R (R ZIw (R (R (R ZMO (R ZJO (R ZlT (R (R (R ZXO (R (R ZpI ZYH 95) ZyM 128) 127) ZnA 63) ZMH 94) 39) 86) 87) Ztw 22) ZsS 23) 18) ZHv 4) Zex 24) 20) ZXY 84) ZPx 28) 60) ZUG 88) 36) ZDM 128) ZLT 43) 48) ZOF 80) (R Zaa ZmB 20) 52) ZXY 84) (R ZSO (R (R (R ZBY ZkR 127) ZnF 75) ZkH 91) 107) 92) ZLT 43) 47) ZhD 176) ZaD 148) 188) (R ZyY (R ZVO (R (R (R ZNO (R (R (R (R (R (R (R ZmK (R ZVC (R (R (R (R (R ZyY (R (R (R ZVO (R (R (R (R (R (R (R (R (R (R (R (R (R ZSO (R (R (R (R (R ZXO (R ZRO (R (R ZAF (R (R ZpI (R ZRD (R (R ZMO ZSB 23) ZSH 87) 55) 95) Zmy 31) 93) ZxR 94) 39) 63) ZHJ 109) ZMJ 79) ZKJ 103) ZLJ 127) 107) (R ZyY (R (R (R (R (R (R (R ZrF (R (R ZVY ZCE 84) ZIv 4) 68) ZUY 75) ZqO 107) ZOF 80) ZEz 40) ZkO 91) ZoO 100) 36) 43) ZUG 88) ZOF 80) ZDM 128) ZuA 47) (R (R Zaa (R (R (R (R ZIw (R ZYK (R ZQY Ztw 22) 118) 18) ZHv 4) Zex 24) ZvK 116) 20) ZpH 84) 92) ZPx 28) ZUG 88) ZDM 128) ZTz 44) ZOI 104) ZVT 59) 60) ZsO 56) ZoO 100) 36) (R (R (R ZYK (R Zaa (R (R (R (R ZbG ZzR 82) ZpH 92) ZCE 68) ZzK 86) 84) 118) ZmB 20) ZQS 116) 52) ZeD 164) ZaD 148) ZeE 191) 188) 111) ZsO 56) ZVT 59) ZOI 104) ZPx 28) ZUG 88) ZOF 80) 26) ZDM 128) ZTz 44) 60) 36) 112) ZTz 44) ZEz 40) Zsw 16) 48) ZbF 78) ZDM 128) 26) 74) ZLS 58) 126) 36) ZJQ 90) ZSY 110) ZPx 28) 60) ZuY 124) ZUG 88) 120) ZOF 80) 96) 74) ZLS 58) 126) 36) ZJQ 90) (R (R ZVO (R (R (R ZIW (R (R (R (R (R (R ZSO (R ZPO (R ZTO (R ZSI (R (R (R (R (R (R ZCA (R ZVC ZhD 188) 176) ZRS 58) ZEz 40) Zsw 16) ZIC 59) ZLT 47) 122) 48) 36) 43) ZeF 74) ZkJ 112) ZmJ 100) ZgJ 107) ZoJ 44) 120) ZSY 110) ZPx 28) 60) ZuY 124) 108) ZPx 28) 120) 60) ZuY 124) ZSY 110
    have ZbZ:= R (R ZIw Zbx 24) Ztw 18
    have ZcZ:= R ZOO (R (R ZNO (R (R (R ZWQ (R (R ZkI (R (R (R (R Zsx (R ZJO (R (R (R (R ZAF (R ZMY (R (R Zaa (R (R (R ZeG (R ZXF ZXQ 19) 83) ZwY 68) ZVH 91) 84) ZnS 87) 116) 79) Ztw 20) ZpR 109) ZzR 82) 22) 18) ZTL 125) ZMH 86) ZPH 30) 95) ZqR 93) 94) ZUG 88) ZOF 80) 26) ZDM 128) 96
    have ZdZ:= R ZIW (R (R ZVO (R (R (R ZOO (R (R (R (R (R ZOO (R (R ZIW (R (R (R (R ZVO (R (R (R ZyY (R ZkS (R ZVI (R (R ZUI (R (R ZYY (R (R (R ZWY (R (R (R (R (R (R (R (R (R ZSO (R (R ZSO (R ZcZ ZrY 92) 107) (R (R ZSO (R ZyY (R ZVO (R ZYY (R (R (R (R (R ZOO (R (R (R ZOO (R (R ZNO (R (R ZWQ (R ZkI (R ZYS (R (R (R (R (R (R (R (R Zsx (R Zvx (R ZJO (R ZuV (R ZXO (R ZCA (R ZGA (R ZRO (R (R (R (R (R (R (R Zgw (R ZTD (R ZRD (R (R (R ZTA ZPB 51) ZqB 53) ZVA 177) 55) 61) 141) Zpw 15) Zry 31) ZeA 14) Zix 57) Zhx 29) Zyw 50) 39) 46) 16) 63) 38) 22) 25) 18) ZTJ 103) ZVJ 47) ZNS 127) Zkw 45) ZXL 118) ZMH 86) ZPH 30) 109) 95) 94) ZUG 88) 26) ZDM 128) 96) (R (R (R ZaJ (R ZvL ZkR 127) 123) ZnF 75) ZkH 91) 92) ZOF 80) 96) ZdF 10) ZbF 78) ZEz 40) ZTz 44) 48) 60) 36) 107) (R (R (R ZXO (R ZaJ (R (R ZYS ZnF 92) ZNS 109) 75) 127) ZJC 123) ZHC 63) 59) 111) 107) (R ZyY (R ZVO (R (R (R ZNO (R ZOO (R (R (R (R ZXX (R ZCA (R (R (R Zaa (R (R ZOO (R (R (R Zaa (R (R (R ZMO (R ZJO (R (R (R ZTX (R ZlI (R (R (R ZnS (R (R ZbM (R ZXO (R ZTD ZNL 61) 63) 125) ZZH 31) 109) ZYH 127) ZdA 62) 95) 38) ZMH 94) ZzK 118) 86) 87) ZbZ 22) ZsS 23) 20) ZUG 88) ZDM 128) 96) ZmB 52) 20) (R ZOO (R (R (R (R (R (R ZrF (R ZkI (R ZcZ (R (R ZUY ZeH 91) ZYI 107) 111) 95) 75) ZpH 92) ZCE 68) ZUG 88) ZOF 80) ZDM 128) 96) 84) ZVv 4) 16) 46) ZIC 59) ZLT 47) ZOF 80) 96) 26) ZEz 40) ZTz 44) 60) 36) 43) (R ZyY (R ZVO (R ZYY (R (R (R ZOO (R (R ZNO (R (R (R (R (R (R ZmK (R (R (R ZSO (R (R (R (R ZAF (R Zaa (R ZZS ZHv 4) 20) 93) ZFY 84) ZHJ 109) ZMJ 79) 107) (R ZOO (R (R (R (R ZmK (R ZyY (R (R (R (R (R ZOO (R (R ZYS (R (R ZRO (R (R (R ZrF ZpV 68) ZZY 75) ZMy 35) 39) ZIJ 103) 109) ZOF 80) 96) ZEz 40) (R (R (R Zaa (R (R (R (R ZMO (R ZlT (R ZuT (R (R (R ZOO (R (R ZAF (R ZlI (R ZWR (R (R (R (R ZHE (R ZgV ZAO 38) 102) ZKv 6) ZXL 118) ZMH 86) 70) 94) 79) ZnS 95) 96) (R (R (R ZJO (R (R ZbM ZMH 94) ZzK 118) 86) ZbZ 22) ZsJ 125) 109) ZBO 62) 100) 39) 87) ZZS 93) ZsS 23) ZHv 4) 20) ZpF 68) ZpH 84) 92) ZUG 88) ZEz 40) 36) 111) ZOI 104) ZOF 80) ZDM 128) 96) 43) (R ZOO (R (R (R (R (R ZmK (R (R ZXO (R ZVO (R (R ZYY (R ZyY (R (R (R (R ZKR (R ZYK (R Zaa (R ZDY (R (R ZGW ZXL 94) ZaY 55) 109) 84) 118) 119) ZmB 20) ZGT 56) ZQS 116) 36) 48) ZVT 59) 60) 63) (R ZOO ZXT 96) 127) 111) ZOI 104) ZDM 128) ZOF 80) ZUG 88) 96) 52) 111) ZVT 59) ZOI 104) ZUG 88) ZZT 28) ZOF 80) 26) ZDM 128) 96) ZbF 78) ZTz 44) 48) 60) 36) 112) ZhD 176) ZgD 171) ZeD 164) ZbD 154) ZaD 148) ZeE 191) 188) ZbF 78) ZdF 10) 48) ZDM 128) 74) ZLS 58) 122) 126) 36) ZZT 28) ZJQ 90) 60) ZuY 124) ZSY 110) ZUG 88) 120) ZOF 80) 96) ZaZ 32) (R (R (R (R (R (R ZSO (R ZPO (R ZTO (R ZSI (R (R (R (R (R (R ZPO (R ZTO (R (R ZSO (R (R ZOO (R (R ZWO (R ZlL (R (R (R ZOO (R (R ZVO (R ZSO (R (R (R ZVC (R ZXC (R (R (R Zaa (R (R ZbG (R ZvF (R (R (R ZoI ZKY 95) ZVQ 11) ZZG 94) 75) 82) ZCE 68) 84) ZQS 116) ZQx 20) 52) 28) ZOF 80) ZIC 59) 43) 60) ZnH 92) 96) (R (R (R (R (R (R ZCA (R ZGA (R (R (R (R ZQO (R ZRO (R (R ZxI (R (R (R (R ZvF ZQE 68) ZRE 80) (R ZAI (R (R ZCT ZIK 127) ZVQ 11) 119) 75) ZLE 71) 70) ZLI 104) 103) 102) ZuT 39) ZdA 38) ZVv 4) 46) 16) ZJY 52) ZhD 176) ZgD 171) ZeD 164) ZeE 191) 188) ZnH 92) 90) 62) ZUG 88) 96) ZLT 47) 43) ZEz 40) 48) 36) (R (R (R ZNO (R (R ZVC (R (R (R (R (R (R ZCA (R (R (R (R ZMO (R ZsS (R (R (R ZvF (R ZkI (R ZKY ZVQ 11) 95) 75) ZpH 92) ZCE 68) 84) 23) ZlT 87) ZuT 39) ZVv 4) 16) ZJY 52) ZhD 176) ZgD 171) ZeD 164) ZaD 148) 188) ZNx 28) 26) ZiL 90) ZDM 128) 126) ZRS 58) ZEz 40) ZIC 59) ZLT 47) 122) 48) 36) 43) ZeF 74) ZkJ 112) ZmJ 100) ZgJ 107) ZoJ 44) 108) ZOF 80) ZUG 88) 96) ZaZ 32) ZSY 110) 60) ZuY 124) 120
    have ZeZ:= R (R (R (R ZNR Zdw 3) Zgz 45) Zqw 14) Zow 15
    have ZfZ:= R Zaa (R (R (R ZJw (R ZMO (R (R (R (R ZIG ZNW 85) ZJK 119) ZdI 95) ZDw 83) 87) 19) ZsS 23) ZHv 4) 20
    have ZgZ:= R ZTO (R ZdU (R (R ZiK (R (R ZRO (R (R (R (R (R (R ZJO (R (R (R (R ZTO (R (R ZaL ZBU 56) ZOI 104) 112) ZES 118) (R (R ZPQ (R (R (R Zaa (R (R ZMO (R (R ZsS (R (R Zuz Zyz 167) ZNv 7) 148) ZHv 4) 23) ZpK 52) 20) ZJK 87) ZKK 55) 116) ZVR 84) 119) ZRG 88) 86) ZAB 22) ZES 118) ZSJ 47) ZCz 40) ZMy 35) 39) ZOJ 103) 111) ZOI 104) 43) 112
    have ZhZ:= R (R ZBy (R Zuz ZQv 7) 16) ZKK 55
    have ZiZ:= R ZOO (R (R ZjI (R (R (R (R (R ZXO (R ZaS ZiE 48) 63) ZYS 111) ZbS 127) ZuJ 109) ZDF 78) 94) ZUG 88) 96
    have ZjZ:= R (R (R (R (R (R (R ZUO (R (R (R (R (R (R (R (R (R ZOO (R ZrR (R ZXO (R ZEL (R ZFL (R (R (R (R (R ZbR (R (R (R (R ZWO (R ZUO (R ZcL (R ZZK (R (R ZEK ZLI 102) ZES 54) 104) 118) 120) 62) (R ZcL (R ZfG ZoG 82) 118) 86) ZVS 83) ZfL 126) 94) ZhT 119) ZYH 87) ZWH 91) ZOF 80) 123) 122) 127) 95) 96) ZqE 60) ZiE 63) ZuE 32) ZnJ 108) ZCE 68) ZTG 88) ZIM 128) ZoK 116) 120) (R ZrF (R ZFL ZZI 123) 75) 107) ZoK 116) ZCE 68) ZIM 128) ZsE 56) ZqE 60
    have ZkZ:= R ZyY (R Zaa (R (R (R ZsS (R (R (R ZgT (R (R ZuT (R (R ZvT ZNI 104) ZpV 68) 100) ZMy 35) 39) ZlC 184) Zdz 164) 148) ZQz 44) ZHv 4) 20) 36
    have ZlZ:= R (R (R ZWO ZYY 126) ZyE 48) ZrE 62
    exact finish (R ZIW (R ZdZ (R (R ZdZ (R ZIW (R ZyY (R (R (R ZVI (R ZUI (R ZNO (R (R (R ZVO (R ZkS (R (R (R (R (R ZYY (R ZOO (R (R (R (R (R (R ZXO (R (R ZOO (R (R (R ZjI (R ZkI (R ZwW (R (R (R (R (R ZpR (R (R (R ZcL (R ZrF ZwY 68) 116) ZUY 75) ZkM 119) 111) ZNS 107) ZWH 91) ZTL 125) ZXL 118) 109) 95) 94) ZUG 88) ZOF 80) 96) (R (R (R Zaa (R ZIY (R (R (R (R ZUC (R (R (R (R ZMO (R ZJO (R (R ZlI ZMH 94) ZYH 95) 86) 87) ZbZ 22) ZsS 23) ZaD 148) 188) ZIC 59) ZmB 52) ZHv 4) 43) 20) ZnF 75) ZpH 84) 92) 127) ZOF 80) ZUG 88) ZlE 63) ZXz 44) ZvE 56) 96) 48) ZEM 128) ZNx 28) ZlZ 32) ZLS 58) 126) 60) (R (R (R ZWO (R (R ZTO (R (R ZhK ZPF 80) ZOI 104) 112) (R (R (R (R (R ZOO (R ZXO (R (R (R (R ZrR (R (R (R ZeR (R ZtV (R ZMO (R (R Zaa (R (R (R ZyY (R Zaa (R (R (R ZrS (R ZkZ (R (R (R (R ZFL (R ZRO (R ZuT ZnK 100) 39) 116) ZWJ 103) ZiM 123) Zdz 164) 111) 148) ZQz 44) ZHv 4) 20) 36) (R (R ZFL (R (R ZpR ZeM 125) ZiM 111) 123) ZpK 116) 52) ZMx 28) 20) ZjZ 84) 23) 43) 109) ZYH 87) ZqR 93) 95) ZrH 92) ZOF 80) ZUG 88) 127) 96) ZiE 63) ZqE 60) ZuE 32) ZiT 40) 48) 62) ZfL 126) ZIM 128) 124) ZbF 78) 26) 74) 122) ZJQ 90) (R ZIW (R ZyY (R ZdZ (R (R ZVO (R (R ZOO (R (R (R (R (R (R ZWO (R (R (R (R (R (R (R ZYY (R ZTI (R ZQO (R (R (R (R (R ZXO (R ZNO (R ZwW (R (R (R (R (R (R ZlI (R Zaa (R ZIY (R (R (R ZxR (R (R (R (R (R ZJO (R ZbZ (R (R (R (R (R (R ZFA (R (R (R ZXO (R ZoM (R ZnM (R ZuL (R (R (R (R ZRO (R ZSS ZXJ 111) 103) (R Zuz ZMy 35) 39) ZIK 103) ZKK 55) 107) 119) 123) 127) (R (R (R ZRO (R ZaF (R ZuT ZNI 100) 104) 39) ZIF 71) ZZJ 103) 111) ZQv 7) 16) ZHE 70) Zdz 164) ZLA 176) Zyz 167) ZJv 6) 148) 22) ZIC 59) ZLT 47) ZmB 52) ZHv 4) 79) ZUL 125) ZMH 86) 43) 20) 94) ZnF 75) ZpF 68) ZpH 84) ZkH 91) ZBT 95) 92) 26) 127) ZcF 90) ZlE 63) ZXz 44) ZEz 40) 38) 74) 48) ZEJ 78) ZwJ 109) ZBJ 102) ZFJ 46) ZWI 122) ZyJ 112) 126) (R (R ZOO (R (R (R (R ZyY (R (R (R ZTO (R ZaS (R ZXO (R (R (R (R ZiZ (R (R (R ZQO (R (R (R ZAF (R Zaa (R ZlI (R ZNO (R (R (R (R Zaa (R ZZS (R (R (R (R ZJO (R (R (R ZQw Ztw 18) ZAB 54) ZJv 6) 22) ZSw 150) ZDH 86) ZlS 24) 148) 20) Zhy 30) ZmB 52) ZHv 4) 26) 94) 20) 93) ZnH 90) ZeR 95) 38) ZbT 84) ZRJ 79) 92) ZuJ 109) ZxJ 102) ZzJ 78) 127) 111) 112) ZgE 63) ZqE 48) 36) ZUG 88) ZOF 80) ZMM 128) 96) ZlZ 32) 62) ZZT 28) ZMM 128) ZOF 80) ZUG 88) 96) ZlZ 32) 60) (R ZIW (R ZyY (R ZdZ (R (R (R ZNO (R (R ZOO (R (R (R (R ZrR (R ZjI (R (R (R ZWO (R (R (R ZYY (R (R (R (R ZxR (R (R (R (R ZJO (R ZXO (R (R (R (R (R ZMO (R (R (R (R ZrF (R (R ZEL (R ZHL (R (R (R (R (R (R ZaL (R ZAS (R Zaa (R ZtL (R (R (R (R ZbJ (R ZTw (R (R ZuT Zez 164) ZQz 44) 151) 43) ZAw 19) ZNv 7) ZUB 55) 107) 20) 39) 119) ZMC 59) ZpK 52) ZCE 84) ZIv 4) ZWE 104) 123) 116) ZcR 100) 68) ZmE 56) ZlE 60) ZXw 24) 23) ZbI 31) ZHF 71) ZVH 91) ZFF 75) 63) 22) ZiT 40) ZnS 87) ZYS 111) 79) ZaM 118) ZBT 127) (R (R ZjI ZMH 94) ZBM 128) 86) 48) ZwJ 109) ZfL 122) 126) (R ZOO (R (R (R (R (R ZjI (R (R (R ZrR (R (R ZTO (R (R (R (R (R ZXO (R (R ZeR (R ZtV (R ZMO (R (R (R Zaa (R (R ZkZ (R (R ZEL (R ZFL (R (R (R (R ZqF (R ZZK ZWE 104) 68) ZhT 119) ZmL 107) ZRI 74) 123) 122) ZpK 116) 52) ZMx 28) 20) ZjZ 84) ZqJ 111) 23) 43) 109) ZYH 87) 127) ZiE 63) ZqE 60) ZsE 56) ZiT 40) 48) ZiZ 112) 95) ZqR 93) ZDF 78) 94) ZrH 92) ZOF 80) ZIM 128) ZUG 88) 96) 62) ZDF 78) 94) 95) ZrH 92) ZOF 80) ZUG 88) 96) (R (R ZNO (R ZdZ (R ZIW (R (R ZyY (R (R (R (R ZNO (R (R ZdZ (R ZIW (R (R ZyY (R ZWO (R (R (R (R (R ZTO (R ZXO (R (R (R ZQO (R (R (R ZIW (R ZyY (R ZdZ (R (R (R ZNO (R (R ZWO (R (R (R (R ZXO (R ZTO (R (R (R ZQO (R (R (R (R (R ZiK (R (R ZdU (R (R ZRO (R (R (R ZAF (R (R (R (R (R (R (R ZyY (R ZRO (R (R ZQO (R (R ZXO (R ZWO (R (R (R (R (R ZyY (R ZRO (R (R ZQO (R (R ZWO (R (R (R ZEL (R ZHL (R (R (R (R (R (R (R (R Zaa (R (R (R (R ZrF (R (R (R (R (R Zaa (R (R (R ZyQ (R (R ZMO ZFG 87) ZDw 83) 19) ZsS 23) ZpK 52) 20) ZoK 84) (R (R (R (R (R ZZy (R (R (R ZyY (R ZMO (R ZMW ZNW 85) 87) 36) (R (R (R (R ZBy (R Zxz (R ZIx ZeZ 11) 37) 16) ZAw 19) ZNv 7) Zky 31) 23) ZIy 2) 34) Zdz 164) Zyz 167) ZKx 155) ZDy 160) 148) ZVE 88) ZME 71) 68) ZHv 4) Zex 24) ZUY 75) 20) ZgM 119) ZnL 91) ZiM 95) ZoL 59) ZpK 52) ZoK 84) ZnK 100) 123) 116) ZLx 28) Zay 30) 62) ZCz 40) 38) ZMy 35) 39) 36) Zjw 29) (R (R (R ZqF (R ZtF (R (R (R ZUY (R Zaa (R (R (R (R ZFL (R (R ZfZ (R (R (R (R ZxD (R (R ZpM (R ZhZ ZfT 31) 119) ZPL 125) 61) Zyz 167) ZCD 190) ZDy 160) 148) ZpK 52) 116) Zex 24) ZiH 123) ZKY 95) 20) 91) ZVQ 11) ZCE 84) 75) 68) ZRI 74) ZhL 58) 122) ZLx 28) Zay 30) 62) 127) ZCz 40) 38) ZMy 35) 39) 36) (R (R Zaa (R (R (R (R Zaa (R (R (R ZIW (R ZyY (R ZdZ (R (R (R ZNO (R (R ZWO (R (R (R (R ZXO (R ZTO (R (R ZQO (R (R ZdU (R (R ZiK (R (R ZRO (R (R (R (R (R ZfZ (R (R (R Zaa (R (R (R (R (R ZRO (R (R ZQO (R (R (R (R (R ZWO (R (R (R ZfZ (R (R (R (R (R (R (R (R ZJW (R (R (R (R ZRO (R ZMO (R (R (R (R ZBy (R Zuz (R Zxz (R (R ZVw (R (R (R (R (R (R ZaF (R (R Zgw (R ZaL (R (R ZOw ZPw 149) ZrG 22) 118) 141) ZiG 85) 70) Zgz 45) ZOB 53) ZKK 119) Zqw 14) Zow 15) 21) ZKE 71) 37) 55) 16) ZAw 19) ZNv 7) Zky 31) 23) 39) Zjw 29) Zex 24) (R (R (R (R (R (R (R (R ZRO (R (R ZQO (R (R (R ZWO (R (R (R (R (R ZJR (R ZIG (R (R (R (R (R ZZy (R ZBy (R Zxz (R ZIx (R ZeZ ZIy 2) 11) 37) 16) 34) ZAw 19) ZNv 7) Zky 31) ZnK 100) 23) 116) ZNW 85) ZJK 119) ZLx 28) Zay 30) 62) ZOI 104) ZCz 40) 38) ZMy 35) 39) Zjw 29) Zex 24) ZHv 4) (R ZJR (R ZIG (R (R (R (R (R ZZy (R ZBy (R Zxz (R (R (R (R (R Zgw (R (R (R (R (R ZRO (R ZJR (R (R (R ZYy ZpK 52) ZnK 100) ZMy 35) 116) 39) ZJK 119) ZOJ 103) (R (R ZAv ZRR 3) ZKz 11) 44) Zlw 129) 141) Zgz 45) Zqw 14) Zow 15) ZIy 2) 37) 16) 34) ZAw 19) ZNv 7) Zky 31) ZnK 100) 23) 116) 59) ZNW 85) ZJK 119) ZdI 95) 87) 86) Zdz 164) ZWw 151) ZSw 150) ZNw 131) Zyz 167) ZKx 155) ZDy 160) 148) ZLx 28) Zay 30) 62) ZOI 104) ZSJ 47) ZRJ 79) ZCz 40) 38) ZMy 35) 39) ZOJ 103) Zjw 29) Zex 24) ZHv 4) 20) ZOW 83) (R (R (R (R ZTI (R (R (R ZZK ZhZ 119) ZgX 31) ZCL 116) 122) ZpF 74) Zyz 167) ZDy 160) 68) 148) Zay 30) ZSJ 47) ZCz 40) ZMy 35) 39) ZOJ 103) 111) ZOI 104) 43) ZgZ 54) 38) ZPF 80) 112) 127) ZjE 63) ZuE 48) ZtE 56) 62) ZLx 28) 26) ZkT 90) ZIM 128) 64) 36) 120) ZmH 91) Zex 24) 20) ZtH 84) (R (R (R ZZK (R (R (R ZMO (R (R (R Zuz (R ZTw Zzz 151) 167) ZAw 19) ZNv 7) 23) ZJK 87) ZKK 55) 119) ZgX 31) ZpK 116) 52) Zex 24) 20) ZtH 84) 92) ZrE 60) ZAJ 46) ZBR 107) ZSJ 47) ZCz 40) 93) ZRJ 79) ZMy 35) 39) ZOJ 103) 43) (R ZQO (R ZWO (R (R ZTO (R (R (R ZXO (R (R (R (R (R (R (R (R (R ZQW (R ZJO ZAB 22) 54) ZYW 86) ZcX 52) Zwy 24) ZrH 92) ZUG 88) ZIM 128) ZLx 28) ZtE 56) 127) ZjE 63) ZPF 80) 112) ZuE 48) 62) 38) 96) 111) ZOI 104) ZuJ 109) ZzJ 78) ZgZ 54) 38) ZxJ 102) ZPF 80) 112) 127) ZjE 63) ZuE 48) ZtE 56) 62) ZLx 28) 26) ZkT 90) ZIM 128) 64) 36) 120) (R (R (R (R (R ZMO (R Zaa (R ZJO (R (R (R (R (R ZLw ZnR 148) Ztw 18) ZJv 6) ZHv 4) ZAw 19) 22) 20) 23) ZRG 86) ZTG 84) ZOG 87) Zbw 24) 88) ZgZ 54) 38) ZxJ 102) ZPF 80) 127) 112) ZjE 63) ZuE 48) ZtE 56) Zay 30) 62) 36) ZIM 128) 120) 64) ZLx 28) 26) ZkT 90) (R (R (R (R (R (R (R ZYY (R ZTI (R ZQO (R (R (R (R (R (R ZXO (R (R (R (R ZEL (R ZHL (R (R (R (R Zaa (R ZSO (R (R (R ZoT (R (R ZVY ZPA 164) ZLA 148) 176) ZQz 44) ZHv 4) 43) 20) ZmL 107) ZpK 52) ZoK 84) 123) 116) ZcR 100) Zsw 16) (R (R (R (R (R Zaa (R (R ZIY (R (R ZoT (R (R (R (R (R ZoT (R (R Zaa (R (R (R (R Zaa (R (R (R (R (R ZoT (R (R (R (R (R ZMO (R ZJO (R ZlT (R (R ZuT (R (R (R ZaL ZzK 118) ZrM 128) ZNI 104) 100) ZJK 119) 39) 86) 87) ZbZ 22) ZsS 23) ZPA 164) ZLA 148) 176) ZQz 44) ZLx 28) Zsw 16) ZHv 4) 20) (R (R (R (R ZOQ (R ZRO ZIK 103) 119) (R ZYK (R ZZK (R (R (R (R ZQO (R ZJO (R ZMO (R (R (R (R Zaw ZJv 6) ZDz 40) ZXw 24) ZNv 7) 23) 22) 38) ZJK 87) ZzK 86) ZyK 102) 119) 118) 39) (R (R (R (R (R (R ZRO (R (R (R ZFA (R (R (R (R Zaw (R Zaz (R Zxz Zlz 37) 34) 6) ZRA 167) ZPA 164) ZIA 136) 176) (R (R ZMO (R (R ZFG (R (R ZAF ZdI 93) ZeI 79) 95) ZJK 119) 87) ZNv 23) 7) ZMy 35) 39) ZII 103) ZNI 100) ZPE 71) ZQz 44) ZLT 47) 104) ZpK 116) 52) Zex 24) ZHv 4) 20) ZIA 136) 176) ZQz 44) Zsw 16) (R (R (R ZMO (R ZJO (R (R (R ZBy ZrH 96) ZYx 30) Zky 31) 22) 23) ZRG 86) ZOG 87) 88) ZOA 160) 176) ZQz 44) 43) Zex 24) 20) ZOW 83) ZnF 75) ZtH 84) ZmH 91) 92) 127) ZoE 63) ZyE 60) ZAE 56) Zsw 16) ZiT 40) 38) 74) 48) ZEJ 78) ZwJ 109) ZBJ 102) ZFJ 46) ZzT 112) ZfL 122) 126) ZLx 28) 36) ZIM 128) 120) 64) 26) ZkT 90) 32) 26) ZIM 128) ZkT 90) 64) 36) 120) 124) 64) 36) 120) 110) 36) 120) 64) (R (R (R (R (R (R (R ZVO (R ZSO (R ZPO (R ZTO (R (R (R (R (R (R (R (R ZOO (R ZWO (R ZXO (R (R (R ZSI (R (R (R ZNO (R (R (R ZOO (R (R (R ZjI (R ZkI (R (R (R (R ZeR (R (R ZpR (R (R (R ZcL (R ZvF ZwY 68) 116) ZUY 75) ZkM 119) 111) ZWH 91) 109) ZTL 125) ZXL 118) ZOH 78) 95) 94) ZUG 88) ZOF 80) 96) (R (R Zaa (R (R (R ZUC (R (R ZVY ZeD 164) ZaD 148) 188) ZmB 52) ZHv 4) 20) ZpH 84) 92) ZNx 28) 26) ZiL 90) ZRS 58) 122) (R ZOO (R (R ZXO (R ZPO (R ZSO (R ZVO (R (R (R (R ZwW (R ZlI (R (R (R (R (R (R (R ZxR (R (R ZNO (R Zaa (R ZJO (R ZoM (R (R (R ZbZ (R (R ZTT Zdz 164) ZZJ 103) 148) ZmB 52) ZHv 4) 111) 22) 20) 26) ZuL 123) 79) ZUL 125) ZMH 86) ZpH 84) ZnH 90) ZkH 91) ZsH 28) 94) 92) ZBT 95) ZEJ 78) ZwJ 109) 60) 43) 36) 127) ZOF 80) 96) 110) ZUG 88) 127) 126) 96) ZzE 128) ZlE 63) ZvE 56) ZqE 62) ZyE 32) ZEz 40) ZIC 59) 48) 36) 43) 60) ZeF 74) ZkJ 112) ZmJ 100) ZgJ 107) ZoJ 44) ZnJ 124) 108) 64) 120)
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact Zzv
