import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2:= by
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
  have Zca:= fun t6 t22 t38 => upper 6 8 22 38 (by decide) t6 (basePin 7 (by simp) (by decide)) t22 t38
  have Zda:= fun n6 n70 => square 6 8 70 72 (by unfold near; decide) n6 (basePin 7 (by simp) (by decide)) n70 (alt 7 (by simp) (by decide))
  have Zea:= fun t7 t15 t23 => upper 7 8 15 23 (by decide) t7 (basePin 7 (by simp) (by decide)) t15 t23
  have Zfa:= fun t7 t15 t39 => upper 7 8 15 39 (by decide) t7 (basePin 7 (by simp) (by decide)) t15 t39
  have Zga:= fun t7 t23 t39 => upper 7 8 23 39 (by decide) t7 (basePin 7 (by simp) (by decide)) t23 t39
  have Zha:= fun t7 t16 => upper 8 7 16 72 (by decide) (basePin 7 (by simp) (by decide)) t7 t16 (alt 7 (by simp) (by decide))
  have Zia:= fun t7 t24 => upper 8 7 24 72 (by decide) (basePin 7 (by simp) (by decide)) t7 t24 (alt 7 (by simp) (by decide))
  have Zja:= fun t6 t16 => upper 8 6 16 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t16 (alt 7 (by simp) (by decide))
  have Zka:= fun t6 t24 => upper 8 6 24 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t24 (alt 7 (by simp) (by decide))
  have Zla:= fun t16 t24 => upper 8 16 24 72 (by decide) (basePin 7 (by simp) (by decide)) t16 t24 (alt 7 (by simp) (by decide))
  have Zma : (¬f 4 → ¬f 6 → ¬f 7 → ¬f 16 → ¬f 24 → ¬f 40 → ¬f 136 → False):= by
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
  have Zna:= fun n16 n80 => square 8 16 72 80 (by unfold near; decide) (basePin 7 (by simp) (by decide)) n16 (alt 7 (by simp) (by decide)) n80
  have Zoa:= fun n24 n88 => square 8 24 72 88 (by unfold near; decide) (basePin 7 (by simp) (by decide)) n24 (alt 7 (by simp) (by decide)) n88
  have Zpa:= fun t10 t12 t14 t26 => upper 10 12 14 26 (by decide) t10 t12 t14 t26
  have Zqa:= fun t10 t12 t26 t74 => upper 10 12 26 74 (by decide) t10 t12 t26 t74
  have Zra:= fun n2 n9 n10 n14 n26 n42 n74 n138 => lowFive 9 1 8 13 25 41 11 (by decide +kernel) n10 n74 n138 n2 n9 n14 n26 n42
  have Zsa:= exclude 0 9 (by decide +kernel)
  have Zta:= fun t11 t12 t15 t27 => upper 11 12 15 27 (by decide) t11 t12 t15 t27
  have Zua:= fun t3 t11 t12 t27 => upper 11 3 12 27 (by decide) t11 t3 t12 t27
  have Zva:= fun t11 t12 t27 t43 => upper 11 12 27 43 (by decide) t11 t12 t27 t43
  have Zwa:= fun t11 t12 t27 t75 => upper 11 12 27 75 (by decide) t11 t12 t27 t75
  have Zxa:= fun t11 t27 t43 t75 => upper 11 27 43 75 (by decide) t11 t27 t43 t75
  have Zya:= square 11 12 27 28 (by unfold near; decide)
  have Zza:= fun t10 t11 t12 t76 => upper 12 10 11 76 (by decide) t12 t10 t11 t76
  have ZAa:= fun n4 n10 n12 n16 n28 n44 n76 n140 => lowFive 11 3 9 15 27 43 10 (by decide +kernel) n12 n76 n140 n4 n10 n16 n28 n44
  have ZBa:= fun n4 n11 n12 n16 n28 n44 n76 n140 => lowFive 11 3 10 15 27 43 9 (by decide +kernel) n12 n76 n140 n4 n11 n16 n28 n44
  have ZCa:= fun n4 n10 n11 n12 n28 n44 n76 n140 => lowFive 11 3 9 10 27 43 15 (by decide +kernel) n12 n76 n140 n4 n10 n11 n28 n44
  have ZDa:= fun n4 n10 n11 n12 n16 n44 n76 n140 => lowFive 11 3 9 10 15 43 27 (by decide +kernel) n12 n76 n140 n4 n10 n11 n16 n44
  have ZEa:= fun n4 n10 n11 n12 n16 n28 n76 n140 => lowFive 11 3 9 10 15 27 43 (by decide +kernel) n12 n76 n140 n4 n10 n11 n16 n28
  have ZFa:= fun n4 n10 n11 n12 n16 n28 n44 n140 => lowSix 11 3 9 10 15 27 43 (by decide +kernel) n12 n140 n4 n10 n11 n16 n28 n44
  have ZGa:= exclude 7 11 (by decide +kernel)
  have ZHa:= fun t14 t45 => upper 13 14 45 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t45 (alt 12 (by simp) (by decide))
  have ZIa:= fun t29 t45 => upper 13 29 45 77 (by decide) (basePin 12 (by simp) (by decide)) t29 t45 (alt 12 (by simp) (by decide))
  have ZJa : (¬f 5 → ¬f 9 → ¬f 14 → ¬f 15 → ¬f 29 → ¬f 45 → ¬f 141 → False):= by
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
  have ZKa:= fun n14 n78 => square 13 14 77 78 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n14 (alt 12 (by simp) (by decide)) n78
  have ZLa:= fun n15 n79 => square 13 15 77 79 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n15 (alt 12 (by simp) (by decide)) n79
  have ZMa:= fun n29 n93 => square 13 29 77 93 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n29 (alt 12 (by simp) (by decide)) n93
  have ZNa:= fun n45 n109 => square 13 45 77 109 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n45 (alt 12 (by simp) (by decide)) n109
  have ZOa:= exclude 0 12 (by decide +kernel)
  have ZPa:= fun t6 t10 t14 => upper 14 6 10 13 (by decide) t14 t6 t10 (basePin 12 (by simp) (by decide))
  have ZQa:= fun t10 t14 t30 => upper 14 10 13 30 (by decide) t14 t10 (basePin 12 (by simp) (by decide)) t30
  have ZRa:= fun t10 t14 t46 => upper 14 10 13 46 (by decide) t14 t10 (basePin 12 (by simp) (by decide)) t46
  have ZSa:= fun n6 n10 n14 n16 n30 n46 n78 n142 => lowFive 13 5 9 15 29 45 12 (by decide +kernel) n14 n78 n142 n6 n10 n16 n30 n46
  have ZTa:= fun n7 n11 n15 n16 n31 n47 n79 n143 => lowFive 14 6 10 15 30 46 12 (by decide +kernel) n15 n79 n143 n7 n11 n16 n31 n47
  have ZUa:= fun t12 t15 t16 => upper 16 8 12 15 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t15
  have ZVa:= fun t15 t16 t32 => upper 16 8 15 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t15 t32
  have ZWa:= fun t15 t16 t48 => upper 16 8 15 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t15 t48
  have ZXa:= fun t12 t14 t16 => upper 16 8 12 14 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t14
  have ZYa:= fun t14 t16 t32 => upper 16 8 14 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t14 t32
  have ZZa:= fun t14 t16 t48 => upper 16 8 14 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t14 t48
  have Zab:= fun t12 t16 t32 => upper 16 8 12 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t32
  have Zbb:= fun t12 t16 t48 => upper 16 8 12 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t48
  have Zcb:= fun t16 t32 t48 => upper 16 8 32 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t32 t48
  have Zdb:= fun t18 t20 t22 t26 => upper 18 20 22 26 (by decide) t18 t20 t22 t26
  have Zeb:= fun t18 t20 t26 t82 => upper 18 20 26 82 (by decide) t18 t20 t26 t82
  have Zfb:= fun t18 t22 t26 t82 => upper 18 22 26 82 (by decide) t18 t22 t26 t82
  have Zgb:= fun n2 n17 n18 n20 n22 n50 n82 n146 => lowFive 17 1 16 19 21 49 25 (by decide +kernel) n18 n82 n146 n2 n17 n20 n22 n50
  have Zhb:= exclude 0 17 (by decide +kernel)
  have Zib:= fun t19 t20 t23 t27 => upper 19 20 23 27 (by decide) t19 t20 t23 t27
  have Zjb:= fun t3 t19 t20 t27 => upper 19 3 20 27 (by decide) t19 t3 t20 t27
  have Zkb:= fun t19 t20 t27 t51 => upper 19 20 27 51 (by decide) t19 t20 t27 t51
  have Zlb:= fun t19 t20 t27 t83 => upper 19 20 27 83 (by decide) t19 t20 t27 t83
  have Zmb:= fun t19 t23 t27 t83 => upper 19 23 27 83 (by decide) t19 t23 t27 t83
  have Znb:= fun t3 t19 t27 t51 => upper 19 3 27 51 (by decide) t19 t3 t27 t51
  have Zob:= fun n3 n17 n19 n20 n23 n51 n83 n147 => lowFive 18 2 16 19 22 50 26 (by decide +kernel) n19 n83 n147 n3 n17 n20 n23 n51
  have Zpb:= exclude 0 18 (by decide +kernel)
  have Zqb:= fun t18 t20 t24 t84 => upper 20 18 24 84 (by decide) t20 t18 t24 t84
  have Zrb:= fun n4 n18 n20 n24 n28 n52 n84 n148 => lowFive 19 3 17 23 27 51 18 (by decide +kernel) n20 n84 n148 n4 n18 n24 n28 n52
  have Zsb:= fun n4 n19 n20 n24 n28 n52 n84 n148 => lowFive 19 3 18 23 27 51 17 (by decide +kernel) n20 n84 n148 n4 n19 n24 n28 n52
  have Ztb:= fun n4 n18 n19 n20 n24 n52 n84 n148 => lowFive 19 3 17 18 23 51 27 (by decide +kernel) n20 n84 n148 n4 n18 n19 n24 n52
  have Zub:= fun n4 n18 n19 n20 n24 n28 n84 n148 => lowFive 19 3 17 18 23 27 51 (by decide +kernel) n20 n84 n148 n4 n18 n19 n24 n28
  have Zvb:= fun n4 n18 n19 n20 n24 n28 n52 n148 => lowSix 19 3 17 18 23 27 51 (by decide +kernel) n20 n148 n4 n18 n19 n24 n28 n52
  have Zwb:= exclude 7 19 (by decide +kernel)
  have Zxb:= exclude 11 19 (by decide +kernel)
  have Zyb:= fun n5 n17 n21 n22 n29 n53 n85 n149 => lowFive 20 4 16 21 28 52 22 (by decide +kernel) n21 n85 n149 n5 n17 n22 n29 n53
  have Zzb:= exclude 12 20 (by decide +kernel)
  have ZAb:= fun t6 t21 t22 t54 => upper 22 6 21 54 (by decide) t22 t6 t21 t54
  have ZBb:= fun n6 n18 n22 n24 n30 n54 n86 n150 => lowFive 21 5 17 23 29 53 20 (by decide +kernel) n22 n86 n150 n6 n18 n24 n30 n54
  have ZCb:= fun n6 n21 n22 n24 n30 n54 n86 n150 => lowFive 21 5 20 23 29 53 17 (by decide +kernel) n22 n86 n150 n6 n21 n24 n30 n54
  have ZDb:= exclude 11 21 (by decide +kernel)
  have ZEb:= exclude 19 21 (by decide +kernel)
  have ZFb:= fun n7 n19 n21 n23 n31 n55 n87 n151 => lowFive 22 6 18 20 30 54 23 (by decide +kernel) n23 n87 n151 n7 n19 n21 n31 n55
  have ZGb:= fun n7 n19 n23 n24 n31 n55 n87 n151 => lowFive 22 6 18 23 30 54 20 (by decide +kernel) n23 n87 n151 n7 n19 n24 n31 n55
  have ZHb:= fun n7 n21 n23 n24 n31 n55 n87 n151 => lowFive 22 6 20 23 30 54 18 (by decide +kernel) n23 n87 n151 n7 n21 n24 n31 n55
  have ZIb:= exclude 11 22 (by decide +kernel)
  have ZJb:= exclude 19 22 (by decide +kernel)
  have ZKb:= fun t22 t23 t24 => upper 24 8 22 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t23
  have ZLb:= fun t20 t23 t24 => upper 24 8 20 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t23
  have ZMb:= fun t23 t24 t32 => upper 24 8 23 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t32
  have ZNb:= fun t23 t24 t56 => upper 24 8 23 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t56
  have ZOb:= fun t20 t22 t24 => upper 24 8 20 22 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t22
  have ZPb:= fun t22 t24 t32 => upper 24 8 22 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t32
  have ZQb:= fun t22 t24 t56 => upper 24 8 22 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t56
  have ZRb:= fun t20 t24 t32 => upper 24 8 20 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t32
  have ZSb:= fun t20 t24 t56 => upper 24 8 20 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t56
  have ZTb:= fun t24 t32 t56 => upper 24 8 32 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t32 t56
  have ZUb:= fun t25 t26 t27 t29 => upper 25 26 27 29 (by decide) t25 t26 t27 t29
  have ZVb:= fun t25 t26 t27 t57 => upper 25 26 27 57 (by decide) t25 t26 t27 t57
  have ZWb:= square 25 26 27 28 (by unfold near; decide)
  have ZXb:= fun t10 t25 t26 t30 => upper 26 10 25 30 (by decide) t26 t10 t25 t30
  have ZYb:= fun t25 t26 t30 t58 => upper 26 25 30 58 (by decide) t26 t25 t30 t58
  have ZZb:= fun t10 t18 t25 t26 => upper 26 10 18 25 (by decide) t26 t10 t18 t25
  have Zac:= fun t18 t25 t26 t58 => upper 26 18 25 58 (by decide) t26 t18 t25 t58
  have Zbc:= fun t26 t28 t30 t58 => upper 26 28 30 58 (by decide) t26 t28 t30 t58
  have Zcc:= fun t10 t18 t26 t30 => upper 26 10 18 30 (by decide) t26 t10 t18 t30
  have Zdc:= fun t18 t26 t30 t58 => upper 26 18 30 58 (by decide) t26 t18 t30 t58
  have Zec:= fun t10 t26 t30 t58 => upper 26 10 30 58 (by decide) t26 t10 t30 t58
  have Zfc:= fun t26 t30 t58 t90 => upper 26 30 58 90 (by decide) t26 t30 t58 t90
  have Zgc:= fun t10 t18 t26 t58 => upper 26 10 18 58 (by decide) t26 t10 t18 t58
  have Zhc:= fun t18 t26 t58 t90 => upper 26 18 58 90 (by decide) t26 t18 t58 t90
  have Zic:= fun t10 t26 t58 t90 => upper 26 10 58 90 (by decide) t26 t10 t58 t90
  have Zjc:= fun n10 n18 n26 n28 n30 n58 n90 n154 => lowFive 25 9 17 27 29 57 24 (by decide +kernel) n26 n90 n154 n10 n18 n28 n30 n58
  have Zkc:= fun n10 n18 n25 n26 n30 n58 n90 n154 => lowFive 25 9 17 24 29 57 27 (by decide +kernel) n26 n90 n154 n10 n18 n25 n30 n58
  have Zlc:= fun n10 n25 n26 n28 n30 n58 n90 n154 => lowFive 25 9 24 27 29 57 17 (by decide +kernel) n26 n90 n154 n10 n25 n28 n30 n58
  have Zmc:= fun n18 n25 n26 n28 n30 n58 n90 n154 => lowFive 25 17 24 27 29 57 9 (by decide +kernel) n26 n90 n154 n18 n25 n28 n30 n58
  have Znc:= square 26 30 58 62 (by unfold near; decide)
  have Zoc:= exclude 11 25 (by decide +kernel)
  have Zpc:= exclude 19 25 (by decide +kernel)
  have Zqc:= fun t27 t28 t31 t91 => upper 27 28 31 91 (by decide) t27 t28 t31 t91
  have Zrc:= fun t19 t25 t27 t31 => upper 27 19 25 31 (by decide) t27 t19 t25 t31
  have Zsc:= fun t11 t25 t27 t31 => upper 27 11 25 31 (by decide) t27 t11 t25 t31
  have Ztc:= fun t25 t27 t31 t59 => upper 27 25 31 59 (by decide) t27 t25 t31 t59
  have Zuc:= fun t25 t27 t31 t91 => upper 27 25 31 91 (by decide) t27 t25 t31 t91
  have Zvc:= fun t19 t25 t27 t59 => upper 27 19 25 59 (by decide) t27 t19 t25 t59
  have Zwc:= fun t11 t25 t27 t91 => upper 27 11 25 91 (by decide) t27 t11 t25 t91
  have Zxc:= fun t11 t19 t27 t31 => upper 27 11 19 31 (by decide) t27 t11 t19 t31
  have Zyc:= fun t19 t27 t31 t59 => upper 27 19 31 59 (by decide) t27 t19 t31 t59
  have Zzc:= fun t19 t27 t31 t91 => upper 27 19 31 91 (by decide) t27 t19 t31 t91
  have ZAc:= fun t11 t27 t31 t59 => upper 27 11 31 59 (by decide) t27 t11 t31 t59
  have ZBc:= fun t11 t27 t31 t91 => upper 27 11 31 91 (by decide) t27 t11 t31 t91
  have ZCc:= fun t27 t31 t59 t91 => upper 27 31 59 91 (by decide) t27 t31 t59 t91
  have ZDc:= fun t11 t19 t27 t59 => upper 27 11 19 59 (by decide) t27 t11 t19 t59
  have ZEc:= fun t19 t27 t59 t91 => upper 27 19 59 91 (by decide) t27 t19 t59 t91
  have ZFc:= fun n11 n19 n25 n27 n31 n59 n91 n155 => lowFive 26 10 18 24 30 58 27 (by decide +kernel) n27 n91 n155 n11 n19 n25 n31 n59
  have ZGc:= fun n11 n19 n27 n28 n31 n59 n91 n155 => lowFive 26 10 18 27 30 58 24 (by decide +kernel) n27 n91 n155 n11 n19 n28 n31 n59
  have ZHc:= fun n11 n25 n27 n28 n31 n59 n91 n155 => lowFive 26 10 24 27 30 58 18 (by decide +kernel) n27 n91 n155 n11 n25 n28 n31 n59
  have ZIc:= fun n11 n19 n25 n27 n28 n31 n91 n155 => lowFive 26 10 18 24 27 30 58 (by decide +kernel) n27 n91 n155 n11 n19 n25 n28 n31
  have ZJc:= square 27 31 59 63 (by unfold near; decide)
  have ZKc:= exclude 11 26 (by decide +kernel)
  have ZLc:= exclude 19 26 (by decide +kernel)
  have ZMc:= fun t26 t27 t28 t32 => upper 28 26 27 32 (by decide) t28 t26 t27 t32
  have ZNc:= fun t20 t26 t27 t28 => upper 28 20 26 27 (by decide) t28 t20 t26 t27
  have ZOc:= fun t12 t26 t27 t28 => upper 28 12 26 27 (by decide) t28 t12 t26 t27
  have ZPc:= fun t26 t27 t28 t60 => upper 28 26 27 60 (by decide) t28 t26 t27 t60
  have ZQc:= fun t26 t27 t28 t92 => upper 28 26 27 92 (by decide) t28 t26 t27 t92
  have ZRc:= fun t12 t27 t28 t32 => upper 28 12 27 32 (by decide) t28 t12 t27 t32
  have ZSc:= fun t27 t28 t32 t60 => upper 28 27 32 60 (by decide) t28 t27 t32 t60
  have ZTc:= fun t12 t20 t27 t28 => upper 28 12 20 27 (by decide) t28 t12 t20 t27
  have ZUc:= fun t20 t27 t28 t60 => upper 28 20 27 60 (by decide) t28 t20 t27 t60
  have ZVc:= fun t12 t27 t28 t60 => upper 28 12 27 60 (by decide) t28 t12 t27 t60
  have ZWc:= fun t12 t27 t28 t92 => upper 28 12 27 92 (by decide) t28 t12 t27 t92
  have ZXc:= fun t27 t28 t60 t92 => upper 28 27 60 92 (by decide) t28 t27 t60 t92
  have ZYc:= fun t20 t26 t28 t60 => upper 28 20 26 60 (by decide) t28 t20 t26 t60
  have ZZc:= fun t20 t28 t32 t60 => upper 28 20 32 60 (by decide) t28 t20 t32 t60
  have Zad:= fun t21 t29 t30 => upper 29 13 21 30 (by decide) t29 (basePin 12 (by simp) (by decide)) t21 t30
  have Zbd:= fun t29 t30 t61 => upper 29 13 30 61 (by decide) t29 (basePin 12 (by simp) (by decide)) t30 t61
  have Zcd:= fun t29 t30 t32 t62 => upper 30 29 32 62 (by decide) t30 t29 t32 t62
  have Zdd:= fun t22 t26 t29 t30 => upper 30 22 26 29 (by decide) t30 t22 t26 t29
  have Zed:= fun t26 t29 t30 t62 => upper 30 26 29 62 (by decide) t30 t26 t29 t62
  have Zfd:= fun t22 t26 t30 t32 => upper 30 22 26 32 (by decide) t30 t22 t26 t32
  have Zgd:= fun t26 t30 t32 t62 => upper 30 26 32 62 (by decide) t30 t26 t32 t62
  have Zhd:= fun t26 t30 t32 t94 => upper 30 26 32 94 (by decide) t30 t26 t32 t94
  have Zid:= fun t22 t30 t32 t62 => upper 30 22 32 62 (by decide) t30 t22 t32 t62
  have Zjd:= fun t14 t30 t32 t62 => upper 30 14 32 62 (by decide) t30 t14 t32 t62
  have Zkd:= fun t30 t32 t62 t94 => upper 30 32 62 94 (by decide) t30 t32 t62 t94
  have Zld:= fun t22 t26 t30 t62 => upper 30 22 26 62 (by decide) t30 t22 t26 t62
  have Zmd:= fun t14 t26 t30 t62 => upper 30 14 26 62 (by decide) t30 t14 t26 t62
  have Znd:= fun t26 t30 t62 t94 => upper 30 26 62 94 (by decide) t30 t26 t62 t94
  have Zod:= square 30 32 62 64 (by unfold near; decide)
  have Zpd:= square 30 32 94 96 (by unfold near; decide)
  have Zqd:= fun t27 t29 t31 t32 => upper 31 27 29 32 (by decide) t31 t27 t29 t32
  have Zrd:= fun t23 t27 t31 t32 => upper 31 23 27 32 (by decide) t31 t23 t27 t32
  have Zsd:= fun t15 t27 t31 t32 => upper 31 15 27 32 (by decide) t31 t15 t27 t32
  have Ztd:= fun t27 t31 t32 t63 => upper 31 27 32 63 (by decide) t31 t27 t32 t63
  have Zud:= fun t27 t31 t32 t95 => upper 31 27 32 95 (by decide) t31 t27 t32 t95
  have Zvd:= fun t23 t27 t31 t63 => upper 31 23 27 63 (by decide) t31 t23 t27 t63
  have Zwd:= fun t15 t27 t31 t63 => upper 31 15 27 63 (by decide) t31 t15 t27 t63
  have Zxd:= fun t27 t31 t63 t95 => upper 31 27 63 95 (by decide) t31 t27 t63 t95
  have Zyd:= square 31 32 95 96 (by unfold near; decide)
  have Zzd:= fun t30 t31 t32 t96 => upper 32 30 31 96 (by decide) t32 t30 t31 t96
  have ZAd:= fun t16 t31 t32 t96 => upper 32 16 31 96 (by decide) t32 t16 t31 t96
  have ZBd:= fun t16 t30 t32 t96 => upper 32 16 30 96 (by decide) t32 t16 t30 t96
  have ZCd:= fun n16 n24 n28 n30 n32 n64 n96 n160 => lowFive 31 15 23 27 29 63 30 (by decide +kernel) n32 n96 n160 n16 n24 n28 n30 n64
  have ZDd:= fun n16 n24 n28 n31 n32 n64 n96 n160 => lowFive 31 15 23 27 30 63 29 (by decide +kernel) n32 n96 n160 n16 n24 n28 n31 n64
  have ZEd:= fun n16 n28 n30 n31 n32 n64 n96 n160 => lowFive 31 15 27 29 30 63 23 (by decide +kernel) n32 n96 n160 n16 n28 n30 n31 n64
  have ZFd:= fun n24 n28 n30 n31 n32 n64 n96 n160 => lowFive 31 23 27 29 30 63 15 (by decide +kernel) n32 n96 n160 n24 n28 n30 n31 n64
  have ZGd:= fun n16 n24 n28 n30 n31 n32 n96 n160 => lowFive 31 15 23 27 29 30 63 (by decide +kernel) n32 n96 n160 n16 n24 n28 n30 n31
  have ZHd:= fun n16 n24 n28 n30 n31 n32 n64 n160 => lowSix 31 15 23 27 29 30 63 (by decide +kernel) n32 n160 n16 n24 n28 n30 n31 n64
  have ZId:= exclude 11 31 (by decide +kernel)
  have ZJd:= exclude 19 31 (by decide +kernel)
  have ZKd:= exclude 21 31 (by decide +kernel)
  have ZLd:= exclude 25 31 (by decide +kernel)
  have ZMd:= exclude 26 31 (by decide +kernel)
  have ZNd:= fun t34 t36 t38 t42 => upper 34 36 38 42 (by decide) t34 t36 t38 t42
  have ZOd:= fun t34 t36 t38 t50 => upper 34 36 38 50 (by decide) t34 t36 t38 t50
  have ZPd:= fun t2 t34 t36 t38 => upper 34 2 36 38 (by decide) t34 t2 t36 t38
  have ZQd:= fun t35 t36 t39 t43 => upper 35 36 39 43 (by decide) t35 t36 t39 t43
  have ZRd:= fun t35 t36 t39 t51 => upper 35 36 39 51 (by decide) t35 t36 t39 t51
  have ZSd:= fun t3 t35 t36 t39 => upper 35 3 36 39 (by decide) t35 t3 t36 t39
  have ZTd:= fun t35 t36 t43 t51 => upper 35 36 43 51 (by decide) t35 t36 t43 t51
  have ZUd:= fun t3 t35 t36 t43 => upper 35 3 36 43 (by decide) t35 t3 t36 t43
  have ZVd:= fun t3 t35 t36 t51 => upper 35 3 36 51 (by decide) t35 t3 t36 t51
  have ZWd:= fun n3 n33 n35 n39 n43 n51 n99 n163 => lowFive 34 2 32 38 42 50 35 (by decide +kernel) n35 n99 n163 n3 n33 n39 n43 n51
  have ZXd:= exclude 0 34 (by decide +kernel)
  have ZYd:= fun n4 n34 n36 n40 n44 n52 n100 n164 => lowFive 35 3 33 39 43 51 34 (by decide +kernel) n36 n100 n164 n4 n34 n40 n44 n52
  have ZZd:= fun n4 n35 n36 n40 n44 n52 n100 n164 => lowFive 35 3 34 39 43 51 33 (by decide +kernel) n36 n100 n164 n4 n35 n40 n44 n52
  have Zae:= fun t37 t38 t39 t45 => upper 37 38 39 45 (by decide) t37 t38 t39 t45
  have Zbe:= fun n5 n33 n37 n39 n45 n53 n101 n165 => lowFive 36 4 32 38 44 52 37 (by decide +kernel) n37 n101 n165 n5 n33 n39 n45 n53
  have Zce:= exclude 12 36 (by decide +kernel)
  have Zde:= fun t34 t37 t38 t54 => upper 38 34 37 54 (by decide) t38 t34 t37 t54
  have Zee:= fun t34 t38 t46 t54 => upper 38 34 46 54 (by decide) t38 t34 t46 t54
  have Zfe:= fun t6 t34 t38 t46 => upper 38 6 34 46 (by decide) t38 t6 t34 t46
  have Zge:= fun t6 t38 t46 t54 => upper 38 6 46 54 (by decide) t38 t6 t46 t54
  have Zhe:= fun n6 n37 n38 n40 n46 n54 n102 n166 => lowFive 37 5 36 39 45 53 33 (by decide +kernel) n38 n102 n166 n6 n37 n40 n46 n54
  have Zie:= exclude 19 37 (by decide +kernel)
  have Zje:= fun t35 t37 t39 t47 => upper 39 35 37 47 (by decide) t39 t35 t37 t47
  have Zke:= fun t35 t39 t47 t55 => upper 39 35 47 55 (by decide) t39 t35 t47 t55
  have Zle:= fun t7 t35 t39 t47 => upper 39 7 35 47 (by decide) t39 t7 t35 t47
  have Zme:= fun t35 t39 t47 t103 => upper 39 35 47 103 (by decide) t39 t35 t47 t103
  have Zne:= fun t7 t39 t47 t55 => upper 39 7 47 55 (by decide) t39 t7 t47 t55
  have Zoe:= fun n7 n37 n39 n40 n47 n55 n103 n167 => lowFive 38 6 36 39 46 54 34 (by decide +kernel) n39 n103 n167 n7 n37 n40 n47 n55
  have Zpe:= fun t36 t38 t40 => upper 40 8 36 38 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t38
  have Zqe:= fun t41 t43 t45 t57 => upper 41 43 45 57 (by decide) t41 t43 t45 t57
  have Zre:= fun n9 n33 n41 n42 n45 n57 n105 n169 => lowFive 40 8 32 41 44 56 42 (by decide +kernel) n41 n105 n169 n9 n33 n42 n45 n57
  have Zse:= fun n9 n33 n41 n42 n43 n45 n105 n169 => lowFive 40 8 32 41 42 44 56 (by decide +kernel) n41 n105 n169 n9 n33 n42 n43 n45
  have Zte:= exclude 0 40 (by decide +kernel)
  have Zue:= fun t35 t43 t47 t107 => upper 43 35 47 107 (by decide) t43 t35 t47 t107
  have Zve:= fun t35 t43 t59 t107 => upper 43 35 59 107 (by decide) t43 t35 t59 t107
  have Zwe:= fun t11 t35 t43 t107 => upper 43 11 35 107 (by decide) t43 t11 t35 t107
  have Zxe:= fun n11 n41 n43 n44 n47 n59 n107 n171 => lowFive 42 10 40 43 46 58 34 (by decide +kernel) n43 n107 n171 n11 n41 n44 n47 n59
  have Zye:= square 43 47 107 111 (by unfold near; decide)
  have Zze:= exclude 11 42 (by decide +kernel)
  have ZAe:= exclude 19 42 (by decide +kernel)
  have ZBe:= exclude 31 42 (by decide +kernel)
  have ZCe:= fun t45 t46 t47 => upper 45 13 46 47 (by decide) t45 (basePin 12 (by simp) (by decide)) t46 t47
  have ZDe:= fun t37 t41 t45 => upper 45 13 37 41 (by decide) t45 (basePin 12 (by simp) (by decide)) t37 t41
  have ZEe:= fun t41 t45 t61 => upper 45 13 41 61 (by decide) t45 (basePin 12 (by simp) (by decide)) t41 t61
  have ZFe:= fun t37 t45 t61 => upper 45 13 37 61 (by decide) t45 (basePin 12 (by simp) (by decide)) t37 t61
  have ZGe:= fun t38 t46 t48 t62 => upper 46 38 48 62 (by decide) t46 t38 t48 t62
  have ZHe:= fun t14 t38 t46 t48 => upper 46 14 38 48 (by decide) t46 t14 t38 t48
  have ZIe:= fun t38 t46 t48 t110 => upper 46 38 48 110 (by decide) t46 t38 t48 t110
  have ZJe:= fun t38 t46 t62 t110 => upper 46 38 62 110 (by decide) t46 t38 t62 t110
  have ZKe:= square 46 48 62 64 (by unfold near; decide)
  have ZLe:= fun t39 t43 t47 t48 => upper 47 39 43 48 (by decide) t47 t39 t43 t48
  have ZMe:= fun t43 t47 t48 t63 => upper 47 43 48 63 (by decide) t47 t43 t48 t63
  have ZNe:= fun t43 t47 t48 t111 => upper 47 43 48 111 (by decide) t47 t43 t48 t111
  have ZOe:= fun t39 t47 t48 t63 => upper 47 39 48 63 (by decide) t47 t39 t48 t63
  have ZPe:= fun t39 t47 t48 t111 => upper 47 39 48 111 (by decide) t47 t39 t48 t111
  have ZQe:= fun t15 t47 t48 t63 => upper 47 15 48 63 (by decide) t47 t15 t48 t63
  have ZRe:= fun t47 t48 t63 t111 => upper 47 48 63 111 (by decide) t47 t48 t63 t111
  have ZSe:= fun t39 t43 t47 t63 => upper 47 39 43 63 (by decide) t47 t39 t43 t63
  have ZTe:= fun t43 t47 t63 t111 => upper 47 43 63 111 (by decide) t47 t43 t63 t111
  have ZUe:= fun t39 t47 t63 t111 => upper 47 39 63 111 (by decide) t47 t39 t63 t111
  have ZVe:= fun n15 n39 n43 n45 n47 n63 n111 n175 => lowFive 46 14 38 42 44 62 47 (by decide +kernel) n47 n111 n175 n15 n39 n43 n45 n63
  have ZWe:= square 47 48 63 64 (by unfold near; decide)
  have ZXe:= square 47 48 111 112 (by unfold near; decide)
  have ZYe:= exclude 0 46 (by decide +kernel)
  have ZZe:= fun t46 t47 t48 t112 => upper 48 46 47 112 (by decide) t48 t46 t47 t112
  have Zaf:= fun n16 n40 n44 n46 n48 n64 n112 n176 => lowFive 47 15 39 43 45 63 46 (by decide +kernel) n48 n112 n176 n16 n40 n44 n46 n64
  have Zbf:= fun n16 n40 n44 n47 n48 n64 n112 n176 => lowFive 47 15 39 43 46 63 45 (by decide +kernel) n48 n112 n176 n16 n40 n44 n47 n64
  have Zcf:= fun n16 n40 n46 n47 n48 n64 n112 n176 => lowFive 47 15 39 45 46 63 43 (by decide +kernel) n48 n112 n176 n16 n40 n46 n47 n64
  have Zdf:= fun n16 n44 n46 n47 n48 n64 n112 n176 => lowFive 47 15 43 45 46 63 39 (by decide +kernel) n48 n112 n176 n16 n44 n46 n47 n64
  have Zef:= fun n16 n40 n44 n46 n47 n48 n112 n176 => lowFive 47 15 39 43 45 46 63 (by decide +kernel) n48 n112 n176 n16 n40 n44 n46 n47
  have Zff:= fun n40 n44 n46 n47 n48 n64 n112 n176 => lowFive 47 39 43 45 46 63 15 (by decide +kernel) n48 n112 n176 n40 n44 n46 n47 n64
  have Zgf:= fun n16 n40 n44 n46 n47 n48 n64 n176 => lowSix 47 15 39 43 45 46 63 (by decide +kernel) n48 n176 n16 n40 n44 n46 n47 n64
  have Zhf:= exclude 11 47 (by decide +kernel)
  have Zif:= exclude 13 47 (by decide +kernel)
  have Zjf:= exclude 14 47 (by decide +kernel)
  have Zkf:= exclude 19 47 (by decide +kernel)
  have Zlf:= exclude 22 47 (by decide +kernel)
  have Zmf:= exclude 25 47 (by decide +kernel)
  have Znf:= exclude 26 47 (by decide +kernel)
  have Zof:= exclude 31 47 (by decide +kernel)
  have Zpf:= exclude 38 47 (by decide +kernel)
  have Zqf:= exclude 42 47 (by decide +kernel)
  have Zrf:= fun t51 t53 => upper 49 51 53 113 (by decide) (basePin 48 (by simp) (by decide)) t51 t53 (alt 48 (by simp) (by decide))
  have Zsf:= fun t51 t57 => upper 49 51 57 113 (by decide) (basePin 48 (by simp) (by decide)) t51 t57 (alt 48 (by simp) (by decide))
  have Ztf:= fun t53 t57 => upper 49 53 57 113 (by decide) (basePin 48 (by simp) (by decide)) t53 t57 (alt 48 (by simp) (by decide))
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
  have Zyf:= fun t35 t51 t55 => upper 51 35 49 55 (by decide) t51 t35 (basePin 48 (by simp) (by decide)) t55
  have Zzf:= fun t19 t51 t55 => upper 51 19 49 55 (by decide) t51 t19 (basePin 48 (by simp) (by decide)) t55
  have ZAf:= fun t19 t35 t51 => upper 51 19 35 49 (by decide) t51 t19 t35 (basePin 48 (by simp) (by decide))
  have ZBf:= fun t53 t54 t55 => upper 53 49 54 55 (by decide) t53 (basePin 48 (by simp) (by decide)) t54 t55
  have ZCf:= fun t53 t55 t61 => upper 53 49 55 61 (by decide) t53 (basePin 48 (by simp) (by decide)) t55 t61
  have ZDf:= fun t37 t53 t61 => upper 53 37 49 61 (by decide) t53 t37 (basePin 48 (by simp) (by decide)) t61
  have ZEf:= fun t21 t37 t53 => upper 53 21 37 49 (by decide) t53 t21 t37 (basePin 48 (by simp) (by decide))
  have ZFf:= fun n21 n37 n53 n54 n55 n61 n117 n181 => lowFive 52 20 36 53 54 60 48 (by decide +kernel) n53 n117 n181 n21 n37 n54 n55 n61
  have ZGf:= fun t38 t53 t54 t62 => upper 54 38 53 62 (by decide) t54 t38 t53 t62
  have ZHf:= fun t38 t54 t56 t62 => upper 54 38 56 62 (by decide) t54 t38 t56 t62
  have ZIf:= fun t22 t54 t56 t62 => upper 54 22 56 62 (by decide) t54 t22 t56 t62
  have ZJf:= fun t22 t38 t54 t56 => upper 54 22 38 56 (by decide) t54 t22 t38 t56
  have ZKf:= fun t38 t54 t56 t118 => upper 54 38 56 118 (by decide) t54 t38 t56 t118
  have ZLf:= fun t22 t38 t54 t62 => upper 54 22 38 62 (by decide) t54 t22 t38 t62
  have ZMf:= fun t38 t54 t62 t118 => upper 54 38 62 118 (by decide) t54 t38 t62 t118
  have ZNf:= fun t22 t38 t54 t118 => upper 54 22 38 118 (by decide) t54 t22 t38 t118
  have ZOf:= fun t51 t55 t56 t63 => upper 55 51 56 63 (by decide) t55 t51 t56 t63
  have ZPf:= fun t39 t55 t56 t63 => upper 55 39 56 63 (by decide) t55 t39 t56 t63
  have ZQf:= fun t23 t55 t56 t63 => upper 55 23 56 63 (by decide) t55 t23 t56 t63
  have ZRf:= fun t55 t56 t63 t119 => upper 55 56 63 119 (by decide) t55 t56 t63 t119
  have ZSf:= fun t23 t39 t55 t56 => upper 55 23 39 56 (by decide) t55 t23 t39 t56
  have ZTf:= fun t39 t55 t56 t119 => upper 55 39 56 119 (by decide) t55 t39 t56 t119
  have ZUf:= fun t39 t53 t55 t63 => upper 55 39 53 63 (by decide) t55 t39 t53 t63
  have ZVf:= fun t23 t53 t55 t63 => upper 55 23 53 63 (by decide) t55 t23 t53 t63
  have ZWf:= fun t39 t51 t55 t63 => upper 55 39 51 63 (by decide) t55 t39 t51 t63
  have ZXf:= fun t23 t51 t55 t63 => upper 55 23 51 63 (by decide) t55 t23 t51 t63
  have ZYf:= fun t23 t39 t55 t63 => upper 55 23 39 63 (by decide) t55 t23 t39 t63
  have ZZf:= fun t39 t55 t63 t119 => upper 55 39 63 119 (by decide) t55 t39 t63 t119
  have Zag:= fun t23 t55 t63 t119 => upper 55 23 63 119 (by decide) t55 t23 t63 t119
  have Zbg:= square 55 56 63 64 (by unfold near; decide)
  have Zcg:= square 55 56 119 120 (by unfold near; decide)
  have Zdg:= fun t24 t54 t55 t56 => upper 56 24 54 55 (by decide) t56 t24 t54 t55
  have Zeg:= fun n24 n40 n52 n54 n56 n64 n120 n184 => lowFive 55 23 39 51 53 63 54 (by decide +kernel) n56 n120 n184 n24 n40 n52 n54 n64
  have Zfg:= fun n24 n40 n52 n55 n56 n64 n120 n184 => lowFive 55 23 39 51 54 63 53 (by decide +kernel) n56 n120 n184 n24 n40 n52 n55 n64
  have Zgg:= fun n24 n40 n54 n55 n56 n64 n120 n184 => lowFive 55 23 39 53 54 63 51 (by decide +kernel) n56 n120 n184 n24 n40 n54 n55 n64
  have Zhg:= fun n24 n40 n52 n54 n55 n56 n120 n184 => lowFive 55 23 39 51 53 54 63 (by decide +kernel) n56 n120 n184 n24 n40 n52 n54 n55
  have Zig:= fun n40 n52 n54 n55 n56 n64 n120 n184 => lowFive 55 39 51 53 54 63 23 (by decide +kernel) n56 n120 n184 n40 n52 n54 n55 n64
  have Zjg:= fun n24 n40 n52 n54 n55 n56 n64 n184 => lowSix 55 23 39 51 53 54 63 (by decide +kernel) n56 n184 n24 n40 n52 n54 n55 n64
  have Zkg:= exclude 11 55 (by decide +kernel)
  have Zlg:= exclude 19 55 (by decide +kernel)
  have Zmg:= exclude 21 55 (by decide +kernel)
  have Zng:= exclude 22 55 (by decide +kernel)
  have Zog:= exclude 25 55 (by decide +kernel)
  have Zpg:= exclude 26 55 (by decide +kernel)
  have Zqg:= exclude 31 55 (by decide +kernel)
  have Zrg:= exclude 37 55 (by decide +kernel)
  have Zsg:= exclude 38 55 (by decide +kernel)
  have Ztg:= exclude 47 55 (by decide +kernel)
  have Zug:= fun t41 t57 t58 => upper 57 41 49 58 (by decide) t57 t41 (basePin 48 (by simp) (by decide)) t58
  have Zvg:= fun n25 n41 n57 n58 n59 n61 n121 n185 => lowFive 56 24 40 57 58 60 48 (by decide +kernel) n57 n121 n185 n25 n41 n58 n59 n61
  have Zwg:= fun t26 t57 t58 t60 => upper 58 26 57 60 (by decide) t58 t26 t57 t60
  have Zxg:= fun t26 t57 t58 t62 => upper 58 26 57 62 (by decide) t58 t26 t57 t62
  have Zyg:= fun t26 t58 t60 t62 => upper 58 26 60 62 (by decide) t58 t26 t60 t62
  have Zzg:= fun t58 t60 t62 t122 => upper 58 60 62 122 (by decide) t58 t60 t62 t122
  have ZAg:= fun t26 t58 t60 t122 => upper 58 26 60 122 (by decide) t58 t26 t60 t122
  have ZBg:= fun t26 t58 t62 t122 => upper 58 26 62 122 (by decide) t58 t26 t62 t122
  have ZCg:= fun n26 n42 n50 n57 n58 n62 n122 n186 => lowFive 57 25 41 49 56 61 59 (by decide +kernel) n58 n122 n186 n26 n42 n50 n57 n62
  have ZDg:= square 58 60 62 64 (by unfold near; decide)
  have ZEg:= exclude 0 57 (by decide +kernel)
  have ZFg:= fun t27 t57 t59 t60 => upper 59 27 57 60 (by decide) t59 t27 t57 t60
  have ZGg:= fun t27 t59 t60 t63 => upper 59 27 60 63 (by decide) t59 t27 t60 t63
  have ZHg:= fun t27 t51 t59 t60 => upper 59 27 51 60 (by decide) t59 t27 t51 t60
  have ZIg:= fun t27 t43 t59 t60 => upper 59 27 43 60 (by decide) t59 t27 t43 t60
  have ZJg:= fun t27 t59 t60 t123 => upper 59 27 60 123 (by decide) t59 t27 t60 t123
  have ZKg:= fun t27 t57 t59 t63 => upper 59 27 57 63 (by decide) t59 t27 t57 t63
  have ZLg:= fun t27 t51 t59 t63 => upper 59 27 51 63 (by decide) t59 t27 t51 t63
  have ZMg:= fun t27 t43 t59 t63 => upper 59 27 43 63 (by decide) t59 t27 t43 t63
  have ZNg:= fun t27 t59 t63 t123 => upper 59 27 63 123 (by decide) t59 t27 t63 t123
  have ZOg:= fun t27 t43 t59 t123 => upper 59 27 43 123 (by decide) t59 t27 t43 t123
  have ZPg:= fun n28 n44 n52 n58 n60 n64 n124 n188 => lowFive 59 27 43 51 57 63 58 (by decide +kernel) n60 n124 n188 n28 n44 n52 n58 n64
  have ZQg:= fun n28 n44 n52 n59 n60 n64 n124 n188 => lowFive 59 27 43 51 58 63 57 (by decide +kernel) n60 n124 n188 n28 n44 n52 n59 n64
  have ZRg:= fun n28 n44 n52 n58 n59 n60 n124 n188 => lowFive 59 27 43 51 57 58 63 (by decide +kernel) n60 n124 n188 n28 n44 n52 n58 n59
  have ZSg:= fun n28 n44 n58 n59 n60 n64 n124 n188 => lowFive 59 27 43 57 58 63 51 (by decide +kernel) n60 n124 n188 n28 n44 n58 n59 n64
  have ZTg:= fun n28 n52 n58 n59 n60 n64 n124 n188 => lowFive 59 27 51 57 58 63 43 (by decide +kernel) n60 n124 n188 n28 n52 n58 n59 n64
  have ZUg:= fun n44 n52 n58 n59 n60 n64 n124 n188 => lowFive 59 43 51 57 58 63 27 (by decide +kernel) n60 n124 n188 n44 n52 n58 n59 n64
  have ZVg:= fun n28 n44 n52 n58 n59 n60 n64 n188 => lowSix 59 27 43 51 57 58 63 (by decide +kernel) n60 n188 n28 n44 n52 n58 n59 n64
  have ZWg:= exclude 7 59 (by decide +kernel)
  have ZXg:= exclude 11 59 (by decide +kernel)
  have ZYg:= exclude 14 59 (by decide +kernel)
  have ZZg:= exclude 19 59 (by decide +kernel)
  have Zah:= exclude 25 59 (by decide +kernel)
  have Zbh:= exclude 26 59 (by decide +kernel)
  have Zch:= exclude 31 59 (by decide +kernel)
  have Zdh:= exclude 37 59 (by decide +kernel)
  have Zeh:= exclude 38 59 (by decide +kernel)
  have Zfh:= exclude 42 59 (by decide +kernel)
  have Zgh:= exclude 47 59 (by decide +kernel)
  have Zhh:= exclude 52 59 (by decide +kernel)
  have Zih:= exclude 55 59 (by decide +kernel)
  have Zjh:= exclude 56 59 (by decide +kernel)
  have Zkh:= fun t57 t61 t62 t63 => upper 61 57 62 63 (by decide) t61 t57 t62 t63
  have Zlh:= fun t53 t61 t62 t63 => upper 61 53 62 63 (by decide) t61 t53 t62 t63
  have Zmh:= fun t45 t61 t62 t63 => upper 61 45 62 63 (by decide) t61 t45 t62 t63
  have Znh:= fun t29 t61 t62 t63 => upper 61 29 62 63 (by decide) t61 t29 t62 t63
  have Zoh:= fun t61 t62 t63 t125 => upper 61 62 63 125 (by decide) t61 t62 t63 t125
  have Zph:= fun t53 t61 t63 t125 => upper 61 53 63 125 (by decide) t61 t53 t63 t125
  have Zqh:= fun t29 t61 t63 t125 => upper 61 29 63 125 (by decide) t61 t29 t63 t125
  have Zrh:= fun t54 t58 t61 t62 => upper 62 54 58 61 (by decide) t62 t54 t58 t61
  have Zsh:= fun t46 t58 t61 t62 => upper 62 46 58 61 (by decide) t62 t46 t58 t61
  have Zth:= fun t30 t58 t61 t62 => upper 62 30 58 61 (by decide) t62 t30 t58 t61
  have Zuh:= fun n30 n46 n54 n58 n62 n64 n126 n190 => lowFive 61 29 45 53 57 63 60 (by decide +kernel) n62 n126 n190 n30 n46 n54 n58 n64
  have Zvh:= fun n30 n46 n54 n61 n62 n64 n126 n190 => lowFive 61 29 45 53 60 63 57 (by decide +kernel) n62 n126 n190 n30 n46 n54 n61 n64
  have Zwh:= fun n30 n46 n58 n61 n62 n64 n126 n190 => lowFive 61 29 45 57 60 63 53 (by decide +kernel) n62 n126 n190 n30 n46 n58 n61 n64
  have Zxh:= fun n46 n54 n58 n61 n62 n64 n126 n190 => lowFive 61 45 53 57 60 63 29 (by decide +kernel) n62 n126 n190 n46 n54 n58 n61 n64
  have Zyh:= exclude 11 61 (by decide +kernel)
  have Zzh:= exclude 19 61 (by decide +kernel)
  have ZAh:= exclude 25 61 (by decide +kernel)
  have ZBh:= exclude 26 61 (by decide +kernel)
  have ZCh:= exclude 31 61 (by decide +kernel)
  have ZDh:= exclude 37 61 (by decide +kernel)
  have ZEh:= exclude 47 61 (by decide +kernel)
  have ZFh:= exclude 55 61 (by decide +kernel)
  have ZGh:= exclude 59 61 (by decide +kernel)
  have ZHh:= fun t55 t59 t61 t63 => upper 63 55 59 61 (by decide) t63 t55 t59 t61
  have ZIh:= fun t47 t59 t61 t63 => upper 63 47 59 61 (by decide) t63 t47 t59 t61
  have ZJh:= fun t47 t55 t61 t63 => upper 63 47 55 61 (by decide) t63 t47 t55 t61
  have ZKh:= fun t31 t47 t61 t63 => upper 63 31 47 61 (by decide) t63 t31 t47 t61
  have ZLh:= fun n31 n47 n55 n59 n61 n63 n127 n191 => lowFive 62 30 46 54 58 60 63 (by decide +kernel) n63 n127 n191 n31 n47 n55 n59 n61
  have ZMh:= fun n31 n47 n55 n59 n63 n64 n127 n191 => lowFive 62 30 46 54 58 63 60 (by decide +kernel) n63 n127 n191 n31 n47 n55 n59 n64
  have ZNh:= fun n31 n47 n55 n61 n63 n64 n127 n191 => lowFive 62 30 46 54 60 63 58 (by decide +kernel) n63 n127 n191 n31 n47 n55 n61 n64
  have ZOh:= fun n31 n47 n59 n61 n63 n64 n127 n191 => lowFive 62 30 46 58 60 63 54 (by decide +kernel) n63 n127 n191 n31 n47 n59 n61 n64
  have ZPh:= fun n31 n55 n59 n61 n63 n64 n127 n191 => lowFive 62 30 54 58 60 63 46 (by decide +kernel) n63 n127 n191 n31 n55 n59 n61 n64
  have ZQh:= fun n47 n55 n59 n61 n63 n64 n127 n191 => lowFive 62 46 54 58 60 63 30 (by decide +kernel) n63 n127 n191 n47 n55 n59 n61 n64
  have ZRh:= exclude 11 62 (by decide +kernel)
  have ZSh:= exclude 19 62 (by decide +kernel)
  have ZTh:= exclude 25 62 (by decide +kernel)
  have ZUh:= exclude 26 62 (by decide +kernel)
  have ZVh:= exclude 31 62 (by decide +kernel)
  have ZWh:= exclude 47 62 (by decide +kernel)
  have ZXh:= exclude 55 62 (by decide +kernel)
  have ZYh:= exclude 59 62 (by decide +kernel)
  have ZZh:= exclude 61 62 (by decide +kernel)
  have Zai:= fun t60 t62 t63 t64 => upper 64 60 62 63 (by decide) t64 t60 t62 t63
  have Zbi:= fun t56 t62 t63 t64 => upper 64 56 62 63 (by decide) t64 t56 t62 t63
  have Zci:= fun t48 t62 t63 t64 => upper 64 48 62 63 (by decide) t64 t48 t62 t63
  have Zdi:= fun t32 t62 t63 t64 => upper 64 32 62 63 (by decide) t64 t32 t62 t63
  have Zei:= fun t56 t60 t63 t64 => upper 64 56 60 63 (by decide) t64 t56 t60 t63
  have Zfi:= fun t48 t60 t63 t64 => upper 64 48 60 63 (by decide) t64 t48 t60 t63
  have Zgi:= fun t32 t60 t63 t64 => upper 64 32 60 63 (by decide) t64 t32 t60 t63
  have Zhi:= fun t48 t56 t63 t64 => upper 64 48 56 63 (by decide) t64 t48 t56 t63
  have Zii:= fun t32 t56 t63 t64 => upper 64 32 56 63 (by decide) t64 t32 t56 t63
  have Zji:= fun t32 t48 t63 t64 => upper 64 32 48 63 (by decide) t64 t32 t48 t63
  have Zki:= fun t56 t60 t62 t64 => upper 64 56 60 62 (by decide) t64 t56 t60 t62
  have Zli:= fun t48 t60 t62 t64 => upper 64 48 60 62 (by decide) t64 t48 t60 t62
  have Zmi:= fun t32 t60 t62 t64 => upper 64 32 60 62 (by decide) t64 t32 t60 t62
  have Zni:= fun t48 t56 t62 t64 => upper 64 48 56 62 (by decide) t64 t48 t56 t62
  have Zoi:= fun t32 t56 t62 t64 => upper 64 32 56 62 (by decide) t64 t32 t56 t62
  have Zpi:= fun t32 t48 t62 t64 => upper 64 32 48 62 (by decide) t64 t32 t48 t62
  have Zqi:= fun t48 t62 t64 t128 => upper 64 48 62 128 (by decide) t64 t48 t62 t128
  have Zri:= fun t48 t56 t60 t64 => upper 64 48 56 60 (by decide) t64 t48 t56 t60
  have Zsi:= fun t32 t56 t60 t64 => upper 64 32 56 60 (by decide) t64 t32 t56 t60
  have Zti:= fun t56 t60 t64 t128 => upper 64 56 60 128 (by decide) t64 t56 t60 t128
  have Zui:= fun t32 t48 t60 t64 => upper 64 32 48 60 (by decide) t64 t32 t48 t60
  have Zvi:= fun t48 t60 t64 t128 => upper 64 48 60 128 (by decide) t64 t48 t60 t128
  have Zwi:= fun t32 t48 t56 t64 => upper 64 32 48 56 (by decide) t64 t32 t48 t56
  have Zxi:= fun t48 t56 t64 t128 => upper 64 48 56 128 (by decide) t64 t48 t56 t128
  have Zyi:= fun t32 t48 t64 t128 => upper 64 32 48 128 (by decide) t64 t32 t48 t128
  have Zzi:= fun t66 t97 => upper 65 1 66 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t66 t97
  have ZAi:= fun t67 t97 => upper 65 1 67 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t97
  have ZBi:= fun t68 t76 t84 => upper 68 72 76 84 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t84
  have ZCi:= fun t70 t78 t86 => upper 70 72 78 86 (by decide) t70 (alt 7 (by simp) (by decide)) t78 t86
  have ZDi:= fun t70 t86 t102 => upper 70 72 86 102 (by decide) t70 (alt 7 (by simp) (by decide)) t86 t102
  have ZEi:= fun n6 n66 n69 n70 n78 n86 n102 => sideFive 5 1 4 13 21 37 7 (by decide +kernel) n70 n6 n66 n69 n78 n86 n102
  have ZFi:= fun t71 t79 t87 => upper 71 72 79 87 (by decide) t71 (alt 7 (by simp) (by decide)) t79 t87
  have ZGi:= fun t71 t79 t103 => upper 71 72 79 103 (by decide) t71 (alt 7 (by simp) (by decide)) t79 t103
  have ZHi:= fun t71 t87 t103 => upper 71 72 87 103 (by decide) t71 (alt 7 (by simp) (by decide)) t87 t103
  have ZIi:= fun t70 t71 => upper 72 8 70 71 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t71
  have ZJi:= fun t68 t71 => upper 72 8 68 71 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t71
  have ZKi:= fun t71 t80 => upper 72 8 71 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t80
  have ZLi:= fun t71 t88 => upper 72 8 71 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t88
  have ZMi:= fun t71 t104 => upper 72 8 71 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t104
  have ZNi:= fun t68 t70 => upper 72 8 68 70 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t70
  have ZOi:= fun t70 t80 => upper 72 8 70 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t80
  have ZPi:= fun t70 t104 => upper 72 8 70 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t104
  have ZQi:= fun t68 t80 => upper 72 8 68 80 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t80
  have ZRi:= fun t68 t88 => upper 72 8 68 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t88
  have ZSi:= fun t68 t104 => upper 72 8 68 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t104
  have ZTi:= fun t80 t88 => upper 72 8 80 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t80 t88
  have ZUi:= fun t80 t104 => upper 72 8 80 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t80 t104
  have ZVi:= fun t88 t104 => upper 72 8 88 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t88 t104
  have ZWi : (¬f 68 → ¬f 70 → ¬f 71 → ¬f 80 → ¬f 88 → ¬f 104 → False):= by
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
  have ZXi:= fun t74 t76 t78 t106 => upper 74 76 78 106 (by decide) t74 t76 t78 t106
  have ZYi:= fun t74 t76 t90 t106 => upper 74 76 90 106 (by decide) t74 t76 t90 t106
  have ZZi:= fun t10 t74 t76 t106 => upper 74 10 76 106 (by decide) t74 t10 t76 t106
  have Zaj:= fun t74 t78 t90 t106 => upper 74 78 90 106 (by decide) t74 t78 t90 t106
  have Zbj:= fun t10 t74 t90 t106 => upper 74 10 90 106 (by decide) t74 t10 t90 t106
  have Zcj:= fun n10 n66 n73 n74 n76 n78 n90 => sideFive 9 1 8 11 13 25 41 (by decide +kernel) n74 n10 n66 n73 n76 n78 n90
  have Zdj:= square 74 76 106 108 (by unfold near; decide)
  have Zej:= square 74 90 106 122 (by unfold near; decide)
  have Zfj:= fun t75 t76 t79 t107 => upper 75 76 79 107 (by decide) t75 t76 t79 t107
  have Zgj:= fun t75 t76 t91 t107 => upper 75 76 91 107 (by decide) t75 t76 t91 t107
  have Zhj:= fun t11 t75 t76 t107 => upper 75 11 76 107 (by decide) t75 t11 t76 t107
  have Zij:= fun n11 n67 n73 n75 n79 n91 n107 => sideFive 10 2 8 14 26 42 11 (by decide +kernel) n75 n11 n67 n73 n79 n91 n107
  have Zjj:= fun n11 n67 n73 n75 n76 n79 n91 => sideFive 10 2 8 11 14 26 42 (by decide +kernel) n75 n11 n67 n73 n76 n79 n91
  have Zkj:= square 75 91 107 123 (by unfold near; decide)
  have Zlj:= fun t68 t74 t75 t76 => upper 76 68 74 75 (by decide) t76 t68 t74 t75
  have Zmj:= fun t74 t75 t76 t92 => upper 76 74 75 92 (by decide) t76 t74 t75 t92
  have Znj:= fun t12 t74 t75 t76 => upper 76 12 74 75 (by decide) t76 t12 t74 t75
  have Zoj:= fun t68 t75 t76 t92 => upper 76 68 75 92 (by decide) t76 t68 t75 t92
  have Zpj:= fun t12 t68 t75 t76 => upper 76 12 68 75 (by decide) t76 t12 t68 t75
  have Zqj:= fun t12 t75 t76 t92 => upper 76 12 75 92 (by decide) t76 t12 t75 t92
  have Zrj:= fun t12 t74 t76 t80 => upper 76 12 74 80 (by decide) t76 t12 t74 t80
  have Zsj:= fun t12 t68 t74 t76 => upper 76 12 68 74 (by decide) t76 t12 t68 t74
  have Ztj:= fun t12 t74 t76 t92 => upper 76 12 74 92 (by decide) t76 t12 t74 t92
  have Zuj:= fun t12 t76 t80 t108 => upper 76 12 80 108 (by decide) t76 t12 t80 t108
  have Zvj:= fun t12 t76 t92 t108 => upper 76 12 92 108 (by decide) t76 t12 t92 t108
  have Zwj:= fun n12 n68 n74 n76 n80 n92 n108 => sideFive 11 3 9 15 27 43 10 (by decide +kernel) n76 n12 n68 n74 n80 n92 n108
  have Zxj:= fun n12 n68 n75 n76 n80 n92 n108 => sideFive 11 3 10 15 27 43 9 (by decide +kernel) n76 n12 n68 n75 n80 n92 n108
  have Zyj:= fun n12 n74 n75 n76 n80 n92 n108 => sideFive 11 9 10 15 27 43 3 (by decide +kernel) n76 n12 n74 n75 n80 n92 n108
  have Zzj:= fun n12 n68 n74 n75 n76 n80 n92 => sideFive 11 3 9 10 15 27 43 (by decide +kernel) n76 n12 n68 n74 n75 n80 n92
  have ZAj:= fun n68 n74 n75 n76 n80 n92 n108 => sideSix 11 3 9 10 15 27 43 (by decide +kernel) n76 n68 n74 n75 n80 n92 n108
  have ZBj:= fun t78 t79 => upper 77 13 78 79 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t79
  have ZCj:= fun t78 t93 => upper 77 13 78 93 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t93
  have ZDj:= fun t78 t109 => upper 77 13 78 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t109
  have ZEj:= fun t79 t93 => upper 77 13 79 93 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t79 t93
  have ZFj:= fun t79 t109 => upper 77 13 79 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t79 t109
  have ZGj:= fun t93 t109 => upper 77 13 93 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t93 t109
  have ZHj : (¬f 69 → ¬f 73 → ¬f 78 → ¬f 79 → ¬f 93 → ¬f 109 → False):= by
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
  have ZIj:= fun t74 t78 t80 => upper 78 74 77 80 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t80
  have ZJj:= fun t70 t74 t78 => upper 78 70 74 77 (by decide) t78 t70 t74 (alt 12 (by simp) (by decide))
  have ZKj:= fun t74 t78 t94 => upper 78 74 77 94 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t94
  have ZLj:= fun t74 t78 t110 => upper 78 74 77 110 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t110
  have ZMj:= fun t78 t94 t110 => upper 78 77 94 110 (by decide) t78 (alt 12 (by simp) (by decide)) t94 t110
  have ZNj:= fun n14 n70 n74 n78 n80 n94 n110 => sideFive 13 5 9 15 29 45 12 (by decide +kernel) n78 n14 n70 n74 n80 n94 n110
  have ZOj:= fun t75 t79 t80 => upper 79 75 77 80 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t80
  have ZPj:= fun t71 t75 t79 => upper 79 71 75 77 (by decide) t79 t71 t75 (alt 12 (by simp) (by decide))
  have ZQj:= fun t75 t79 t95 => upper 79 75 77 95 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t95
  have ZRj:= fun t75 t79 t111 => upper 79 75 77 111 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t111
  have ZSj:= fun t71 t79 t95 => upper 79 71 77 95 (by decide) t79 t71 (alt 12 (by simp) (by decide)) t95
  have ZTj:= fun t71 t79 t111 => upper 79 71 77 111 (by decide) t79 t71 (alt 12 (by simp) (by decide)) t111
  have ZUj:= fun t79 t95 t111 => upper 79 77 95 111 (by decide) t79 (alt 12 (by simp) (by decide)) t95 t111
  have ZVj:= fun n15 n71 n75 n79 n80 n95 n111 => sideFive 14 6 10 15 30 46 12 (by decide +kernel) n79 n15 n71 n75 n80 n95 n111
  have ZWj:= fun t79 t80 t96 => upper 80 72 79 96 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t96
  have ZXj:= fun t79 t80 t112 => upper 80 72 79 112 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t112
  have ZYj:= fun t78 t80 t96 => upper 80 72 78 96 (by decide) t80 (alt 7 (by simp) (by decide)) t78 t96
  have ZZj:= fun t78 t80 t112 => upper 80 72 78 112 (by decide) t80 (alt 7 (by simp) (by decide)) t78 t112
  have Zak:= fun t76 t80 t96 => upper 80 72 76 96 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t96
  have Zbk:= fun t76 t80 t112 => upper 80 72 76 112 (by decide) t80 (alt 7 (by simp) (by decide)) t76 t112
  have Zck:= fun t80 t96 t112 => upper 80 72 96 112 (by decide) t80 (alt 7 (by simp) (by decide)) t96 t112
  have Zdk:= fun t82 t84 t86 t90 => upper 82 84 86 90 (by decide) t82 t84 t86 t90
  have Zek:= fun t18 t82 t84 t86 => upper 82 18 84 86 (by decide) t82 t18 t84 t86
  have Zfk:= fun t18 t82 t86 t90 => upper 82 18 86 90 (by decide) t82 t18 t86 t90
  have Zgk:= fun n18 n66 n81 n82 n86 n90 n114 => sideFive 17 1 16 21 25 49 19 (by decide +kernel) n82 n18 n66 n81 n86 n90 n114
  have Zhk:= fun t19 t83 t84 t87 => upper 83 19 84 87 (by decide) t83 t19 t84 t87
  have Zik:= fun n19 n67 n81 n83 n87 n91 n115 => sideFive 18 2 16 22 26 50 19 (by decide +kernel) n83 n19 n67 n81 n87 n91 n115
  have Zjk:= fun n19 n67 n81 n83 n84 n91 n115 => sideFive 18 2 16 19 26 50 22 (by decide +kernel) n83 n19 n67 n81 n84 n91 n115
  have Zkk:= fun t83 t84 t92 t116 => upper 84 83 92 116 (by decide) t84 t83 t92 t116
  have Zlk:= fun t20 t68 t84 t92 => upper 84 20 68 92 (by decide) t84 t20 t68 t92
  have Zmk:= fun t20 t84 t92 t116 => upper 84 20 92 116 (by decide) t84 t20 t92 t116
  have Znk:= fun t20 t68 t84 t116 => upper 84 20 68 116 (by decide) t84 t20 t68 t116
  have Zok:= fun n20 n68 n82 n84 n88 n92 n116 => sideFive 19 3 17 23 27 51 18 (by decide +kernel) n84 n20 n68 n82 n88 n92 n116
  have Zpk:= fun n20 n68 n83 n84 n88 n92 n116 => sideFive 19 3 18 23 27 51 17 (by decide +kernel) n84 n20 n68 n83 n88 n92 n116
  have Zqk:= fun n20 n68 n82 n83 n84 n92 n116 => sideFive 19 3 17 18 27 51 23 (by decide +kernel) n84 n20 n68 n82 n83 n92 n116
  have Zrk:= fun n20 n68 n82 n83 n84 n88 n116 => sideFive 19 3 17 18 23 51 27 (by decide +kernel) n84 n20 n68 n82 n83 n88 n116
  have Zsk:= fun n20 n82 n83 n84 n88 n92 n116 => sideFive 19 17 18 23 27 51 3 (by decide +kernel) n84 n20 n82 n83 n88 n92 n116
  have Ztk:= fun n20 n68 n82 n83 n84 n88 n92 => sideFive 19 3 17 18 23 27 51 (by decide +kernel) n84 n20 n68 n82 n83 n88 n92
  have Zuk:= fun n68 n82 n83 n84 n88 n92 n116 => sideSix 19 3 17 18 23 27 51 (by decide +kernel) n84 n68 n82 n83 n88 n92 n116
  have Zvk:= fun t85 t86 t87 t93 => upper 85 86 87 93 (by decide) t85 t86 t87 t93
  have Zwk:= fun t21 t85 t86 t87 => upper 85 21 86 87 (by decide) t85 t21 t86 t87
  have Zxk:= fun t21 t85 t87 t93 => upper 85 21 87 93 (by decide) t85 t21 t87 t93
  have Zyk:= fun n21 n69 n81 n85 n86 n93 n117 => sideFive 20 4 16 21 28 52 22 (by decide +kernel) n85 n21 n69 n81 n86 n93 n117
  have Zzk:= fun n69 n81 n85 n86 n87 n93 n117 => sideSix 20 4 16 21 22 28 52 (by decide +kernel) n85 n69 n81 n86 n87 n93 n117
  have ZAk:= fun t82 t85 t86 t94 => upper 86 82 85 94 (by decide) t86 t82 t85 t94
  have ZBk:= fun t70 t85 t86 t94 => upper 86 70 85 94 (by decide) t86 t70 t85 t94
  have ZCk:= fun t70 t82 t86 t94 => upper 86 70 82 94 (by decide) t86 t70 t82 t94
  have ZDk:= fun t82 t86 t94 t118 => upper 86 82 94 118 (by decide) t86 t82 t94 t118
  have ZEk:= fun t70 t82 t86 t118 => upper 86 70 82 118 (by decide) t86 t70 t82 t118
  have ZFk:= fun n22 n70 n82 n86 n88 n94 n118 => sideFive 21 5 17 23 29 53 20 (by decide +kernel) n86 n22 n70 n82 n88 n94 n118
  have ZGk:= fun n22 n70 n85 n86 n88 n94 n118 => sideFive 21 5 20 23 29 53 17 (by decide +kernel) n86 n22 n70 n85 n88 n94 n118
  have ZHk:= fun n22 n70 n82 n85 n86 n88 n118 => sideFive 21 5 17 20 23 53 29 (by decide +kernel) n86 n22 n70 n82 n85 n88 n118
  have ZIk:= fun n22 n82 n85 n86 n88 n94 n118 => sideFive 21 17 20 23 29 53 5 (by decide +kernel) n86 n22 n82 n85 n88 n94 n118
  have ZJk:= fun n22 n70 n82 n85 n86 n88 n94 => sideFive 21 5 17 20 23 29 53 (by decide +kernel) n86 n22 n70 n82 n85 n88 n94
  have ZKk:= fun t83 t85 t87 t119 => upper 87 83 85 119 (by decide) t87 t83 t85 t119
  have ZLk:= fun t85 t87 t95 t119 => upper 87 85 95 119 (by decide) t87 t85 t95 t119
  have ZMk:= fun t23 t85 t87 t95 => upper 87 23 85 95 (by decide) t87 t23 t85 t95
  have ZNk:= fun t83 t87 t95 t119 => upper 87 83 95 119 (by decide) t87 t83 t95 t119
  have ZOk:= fun t71 t83 t87 t119 => upper 87 71 83 119 (by decide) t87 t71 t83 t119
  have ZPk:= fun t71 t87 t95 t119 => upper 87 71 95 119 (by decide) t87 t71 t95 t119
  have ZQk:= fun t23 t87 t95 t119 => upper 87 23 95 119 (by decide) t87 t23 t95 t119
  have ZRk:= fun n23 n71 n83 n87 n88 n95 n119 => sideFive 22 6 18 23 30 54 20 (by decide +kernel) n87 n23 n71 n83 n88 n95 n119
  have ZSk:= fun n23 n71 n85 n87 n88 n95 n119 => sideFive 22 6 20 23 30 54 18 (by decide +kernel) n87 n23 n71 n85 n88 n95 n119
  have ZTk:= fun n23 n71 n83 n85 n87 n88 n119 => sideFive 22 6 18 20 23 54 30 (by decide +kernel) n87 n23 n71 n83 n85 n88 n119
  have ZUk:= fun n23 n83 n85 n87 n88 n95 n119 => sideFive 22 18 20 23 30 54 6 (by decide +kernel) n87 n23 n83 n85 n88 n95 n119
  have ZVk:= fun n23 n71 n83 n85 n87 n88 n95 => sideFive 22 6 18 20 23 30 54 (by decide +kernel) n87 n23 n71 n83 n85 n88 n95
  have ZWk:= square 87 88 95 96 (by unfold near; decide)
  have ZXk:= fun t86 t87 t88 => upper 88 72 86 87 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t87
  have ZYk:= fun t84 t87 t88 => upper 88 72 84 87 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t87
  have ZZk:= fun t87 t88 t96 => upper 88 72 87 96 (by decide) t88 (alt 7 (by simp) (by decide)) t87 t96
  have Zal:= fun t87 t88 t120 => upper 88 72 87 120 (by decide) t88 (alt 7 (by simp) (by decide)) t87 t120
  have Zbl:= fun t84 t86 t88 => upper 88 72 84 86 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t86
  have Zcl:= fun t86 t88 t96 => upper 88 72 86 96 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t96
  have Zdl:= fun t86 t88 t120 => upper 88 72 86 120 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t120
  have Zel:= fun t84 t88 t96 => upper 88 72 84 96 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t96
  have Zfl:= fun t84 t88 t120 => upper 88 72 84 120 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t120
  have Zgl:= fun t88 t96 t120 => upper 88 72 96 120 (by decide) t88 (alt 7 (by simp) (by decide)) t96 t120
  have Zhl:= fun n25 n73 n81 n89 n91 n93 n121 => sideFive 24 8 16 26 28 56 25 (by decide +kernel) n89 n25 n73 n81 n91 n93 n121
  have Zil:= fun n25 n73 n81 n89 n90 n91 n121 => sideFive 24 8 16 25 26 56 28 (by decide +kernel) n89 n25 n73 n81 n90 n91 n121
  have Zjl:= fun n73 n81 n89 n90 n91 n93 n121 => sideSix 24 8 16 25 26 28 56 (by decide +kernel) n89 n73 n81 n90 n91 n93 n121
  have Zkl:= fun t82 t90 t92 t122 => upper 90 82 92 122 (by decide) t90 t82 t92 t122
  have Zll:= fun t26 t74 t90 t92 => upper 90 26 74 92 (by decide) t90 t26 t74 t92
  have Zml:= fun t26 t90 t92 t122 => upper 90 26 92 122 (by decide) t90 t26 t92 t122
  have Znl:= fun t74 t82 t90 t94 => upper 90 74 82 94 (by decide) t90 t74 t82 t94
  have Zol:= fun t26 t74 t90 t94 => upper 90 26 74 94 (by decide) t90 t26 t74 t94
  have Zpl:= fun t26 t90 t94 t122 => upper 90 26 94 122 (by decide) t90 t26 t94 t122
  have Zql:= fun n26 n82 n89 n90 n92 n94 n122 => sideFive 25 17 24 27 29 57 9 (by decide +kernel) n90 n26 n82 n89 n92 n94 n122
  have Zrl:= fun n26 n74 n82 n89 n90 n92 n94 => sideFive 25 9 17 24 27 29 57 (by decide +kernel) n90 n26 n74 n82 n89 n92 n94
  have Zsl:= square 90 92 94 96 (by unfold near; decide)
  have Ztl:= fun t27 t75 t91 t92 => upper 91 27 75 92 (by decide) t91 t27 t75 t92
  have Zul:= fun t27 t91 t92 t123 => upper 91 27 92 123 (by decide) t91 t27 t92 t123
  have Zvl:= fun t27 t75 t89 t91 => upper 91 27 75 89 (by decide) t91 t27 t75 t89
  have Zwl:= fun t27 t89 t91 t123 => upper 91 27 89 123 (by decide) t91 t27 t89 t123
  have Zxl:= fun t27 t75 t91 t95 => upper 91 27 75 95 (by decide) t91 t27 t75 t95
  have Zyl:= fun t27 t91 t95 t123 => upper 91 27 95 123 (by decide) t91 t27 t95 t123
  have Zzl:= fun t27 t75 t83 t91 => upper 91 27 75 83 (by decide) t91 t27 t75 t83
  have ZAl:= fun t27 t75 t91 t123 => upper 91 27 75 123 (by decide) t91 t27 t75 t123
  have ZBl:= square 91 92 95 96 (by unfold near; decide)
  have ZCl:= fun t90 t91 t92 t96 => upper 92 90 91 96 (by decide) t92 t90 t91 t96
  have ZDl:= fun t84 t90 t91 t92 => upper 92 84 90 91 (by decide) t92 t84 t90 t91
  have ZEl:= fun t76 t90 t91 t92 => upper 92 76 90 91 (by decide) t92 t76 t90 t91
  have ZFl:= fun t90 t91 t92 t124 => upper 92 90 91 124 (by decide) t92 t90 t91 t124
  have ZGl:= fun t84 t91 t92 t96 => upper 92 84 91 96 (by decide) t92 t84 t91 t96
  have ZHl:= fun t76 t91 t92 t96 => upper 92 76 91 96 (by decide) t92 t76 t91 t96
  have ZIl:= fun t91 t92 t96 t124 => upper 92 91 96 124 (by decide) t92 t91 t96 t124
  have ZJl:= fun t76 t84 t91 t92 => upper 92 76 84 91 (by decide) t92 t76 t84 t91
  have ZKl:= fun t84 t91 t92 t124 => upper 92 84 91 124 (by decide) t92 t84 t91 t124
  have ZLl:= fun t76 t91 t92 t124 => upper 92 76 91 124 (by decide) t92 t76 t91 t124
  have ZMl:= fun t84 t90 t92 t96 => upper 92 84 90 96 (by decide) t92 t84 t90 t96
  have ZNl:= fun t76 t90 t92 t96 => upper 92 76 90 96 (by decide) t92 t76 t90 t96
  have ZOl:= fun t90 t92 t96 t124 => upper 92 90 96 124 (by decide) t92 t90 t96 t124
  have ZPl:= fun t76 t84 t90 t92 => upper 92 76 84 90 (by decide) t92 t76 t84 t90
  have ZQl:= fun t84 t90 t92 t124 => upper 92 84 90 124 (by decide) t92 t84 t90 t124
  have ZRl:= fun t76 t90 t92 t124 => upper 92 76 90 124 (by decide) t92 t76 t90 t124
  have ZSl:= fun t76 t84 t92 t96 => upper 92 76 84 96 (by decide) t92 t76 t84 t96
  have ZTl:= fun t84 t92 t96 t124 => upper 92 84 96 124 (by decide) t92 t84 t96 t124
  have ZUl:= fun t76 t92 t96 t124 => upper 92 76 96 124 (by decide) t92 t76 t96 t124
  have ZVl:= fun t28 t76 t92 t96 => upper 92 28 76 96 (by decide) t92 t28 t76 t96
  have ZWl:= fun t76 t84 t92 t124 => upper 92 76 84 124 (by decide) t92 t76 t84 t124
  have ZXl:= fun t28 t76 t92 t124 => upper 92 28 76 124 (by decide) t92 t28 t76 t124
  have ZYl:= fun n28 n76 n84 n90 n91 n92 n124 => sideFive 27 11 19 25 26 59 31 (by decide +kernel) n92 n28 n76 n84 n90 n91 n124
  have ZZl:= fun t93 t94 t95 => upper 93 77 94 95 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t95
  have Zam:= fun t85 t93 t94 => upper 93 77 85 94 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t94
  have Zbm:= fun t93 t94 t125 => upper 93 77 94 125 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t125
  have Zcm:= fun t89 t93 t95 => upper 93 77 89 95 (by decide) t93 (alt 12 (by simp) (by decide)) t89 t95
  have Zdm:= fun t85 t93 t95 => upper 93 77 85 95 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t95
  have Zem:= fun t93 t95 t125 => upper 93 77 95 125 (by decide) t93 (alt 12 (by simp) (by decide)) t95 t125
  have Zfm:= fun t85 t93 t125 => upper 93 77 85 125 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t125
  have Zgm:= fun n29 n85 n89 n93 n94 n95 n125 => sideFive 28 20 24 29 30 60 12 (by decide +kernel) n93 n29 n85 n89 n94 n95 n125
  have Zhm:= fun t90 t93 t94 t96 => upper 94 90 93 96 (by decide) t94 t90 t93 t96
  have Zim:= fun t86 t93 t94 t96 => upper 94 86 93 96 (by decide) t94 t86 t93 t96
  have Zjm:= fun t93 t94 t96 t126 => upper 94 93 96 126 (by decide) t94 t93 t96 t126
  have Zkm:= fun t30 t93 t94 t96 => upper 94 30 93 96 (by decide) t94 t30 t93 t96
  have Zlm:= fun t86 t90 t94 t96 => upper 94 86 90 96 (by decide) t94 t86 t90 t96
  have Zmm:= fun t78 t90 t94 t96 => upper 94 78 90 96 (by decide) t94 t78 t90 t96
  have Znm:= fun t90 t94 t96 t126 => upper 94 90 96 126 (by decide) t94 t90 t96 t126
  have Zom:= fun t30 t90 t94 t96 => upper 94 30 90 96 (by decide) t94 t30 t90 t96
  have Zpm:= fun t78 t86 t94 t96 => upper 94 78 86 96 (by decide) t94 t78 t86 t96
  have Zqm:= fun t86 t94 t96 t126 => upper 94 86 96 126 (by decide) t94 t86 t96 t126
  have Zrm:= fun t30 t86 t94 t96 => upper 94 30 86 96 (by decide) t94 t30 t86 t96
  have Zsm:= fun t78 t94 t96 t126 => upper 94 78 96 126 (by decide) t94 t78 t96 t126
  have Ztm:= fun t30 t94 t96 t126 => upper 94 30 96 126 (by decide) t94 t30 t96 t126
  have Zum:= fun t30 t90 t94 t126 => upper 94 30 90 126 (by decide) t94 t30 t90 t126
  have Zvm:= fun n30 n78 n86 n90 n93 n94 n126 => sideFive 29 13 21 25 28 61 31 (by decide +kernel) n94 n30 n78 n86 n90 n93 n126
  have Zwm:= fun n30 n78 n90 n93 n94 n96 n126 => sideFive 29 13 25 28 31 61 21 (by decide +kernel) n94 n30 n78 n90 n93 n96 n126
  have Zxm:= fun t91 t93 t95 t96 => upper 95 91 93 96 (by decide) t95 t91 t93 t96
  have Zym:= fun t87 t93 t95 t96 => upper 95 87 93 96 (by decide) t95 t87 t93 t96
  have Zzm:= fun t93 t95 t96 t127 => upper 95 93 96 127 (by decide) t95 t93 t96 t127
  have ZAm:= fun t31 t93 t95 t96 => upper 95 31 93 96 (by decide) t95 t31 t93 t96
  have ZBm:= fun t79 t91 t95 t96 => upper 95 79 91 96 (by decide) t95 t79 t91 t96
  have ZCm:= fun t91 t95 t96 t127 => upper 95 91 96 127 (by decide) t95 t91 t96 t127
  have ZDm:= fun t79 t87 t95 t96 => upper 95 79 87 96 (by decide) t95 t79 t87 t96
  have ZEm:= fun t87 t95 t96 t127 => upper 95 87 96 127 (by decide) t95 t87 t96 t127
  have ZFm:= fun t31 t87 t95 t96 => upper 95 31 87 96 (by decide) t95 t31 t87 t96
  have ZGm:= fun t79 t95 t96 t127 => upper 95 79 96 127 (by decide) t95 t79 t96 t127
  have ZHm:= fun t31 t79 t95 t96 => upper 95 31 79 96 (by decide) t95 t31 t79 t96
  have ZIm:= fun t31 t95 t96 t127 => upper 95 31 96 127 (by decide) t95 t31 t96 t127
  have ZJm:= fun t87 t93 t95 t127 => upper 95 87 93 127 (by decide) t95 t87 t93 t127
  have ZKm:= fun n31 n79 n87 n91 n93 n95 n127 => sideFive 30 14 22 26 28 62 31 (by decide +kernel) n95 n31 n79 n87 n91 n93 n127
  have ZLm:= square 95 96 127 128 (by unfold near; decide)
  have ZMm:= fun n32 n80 n88 n92 n94 n96 n128 => sideFive 31 15 23 27 29 63 30 (by decide +kernel) n96 n32 n80 n88 n92 n94 n128
  have ZNm:= fun n32 n80 n88 n92 n95 n96 n128 => sideFive 31 15 23 27 30 63 29 (by decide +kernel) n96 n32 n80 n88 n92 n95 n128
  have ZOm:= fun n32 n80 n88 n94 n95 n96 n128 => sideFive 31 15 23 29 30 63 27 (by decide +kernel) n96 n32 n80 n88 n94 n95 n128
  have ZPm:= fun n32 n80 n92 n94 n95 n96 n128 => sideFive 31 15 27 29 30 63 23 (by decide +kernel) n96 n32 n80 n92 n94 n95 n128
  have ZQm:= fun n32 n88 n92 n94 n95 n96 n128 => sideFive 31 23 27 29 30 63 15 (by decide +kernel) n96 n32 n88 n92 n94 n95 n128
  have ZRm:= fun n32 n80 n88 n92 n94 n95 n96 => sideFive 31 15 23 27 29 30 63 (by decide +kernel) n96 n32 n80 n88 n92 n94 n95
  have ZSm:= fun n80 n88 n92 n94 n95 n96 n128 => sideSix 31 15 23 27 29 30 63 (by decide +kernel) n96 n80 n88 n92 n94 n95 n128
  have ZTm:= fun t97 t98 => upper 97 65 98 113 (by decide) t97 (alt 0 (by simp) (by decide)) t98 (alt 48 (by simp) (by decide))
  have ZUm:= fun t97 t99 => upper 97 65 99 113 (by decide) t97 (alt 0 (by simp) (by decide)) t99 (alt 48 (by simp) (by decide))
  have ZVm:= fun t97 t101 => upper 97 65 101 113 (by decide) t97 (alt 0 (by simp) (by decide)) t101 (alt 48 (by simp) (by decide))
  have ZWm:= fun t97 t105 => upper 97 65 105 113 (by decide) t97 (alt 0 (by simp) (by decide)) t105 (alt 48 (by simp) (by decide))
  have ZXm:= fun t33 t97 => upper 97 33 65 113 (by decide) t97 t33 (alt 0 (by simp) (by decide)) (alt 48 (by simp) (by decide))
  have ZYm:= fun t71 t103 t111 t119 => upper 103 71 111 119 (by decide) t103 t71 t111 t119
  have ZZm:= fun n39 n71 n99 n101 n103 n111 n119 => sideFive 38 6 34 36 46 54 39 (by decide +kernel) n103 n39 n71 n99 n101 n111 n119
  have Zan:= fun n39 n71 n99 n101 n103 n104 n119 => sideFive 38 6 34 36 39 54 46 (by decide +kernel) n103 n39 n71 n99 n101 n104 n119
  have Zbn:= fun n39 n71 n99 n101 n103 n104 n111 => sideFive 38 6 34 36 39 46 54 (by decide +kernel) n103 n39 n71 n99 n101 n104 n111
  have Zcn:= fun n39 n99 n101 n103 n104 n111 n119 => sideFive 38 34 36 39 46 54 6 (by decide +kernel) n103 n39 n99 n101 n104 n111 n119
  have Zdn:= fun n71 n99 n101 n103 n104 n111 n119 => sideSix 38 6 34 36 39 46 54 (by decide +kernel) n103 n71 n99 n101 n104 n111 n119
  have Zen:= square 103 111 119 127 (by unfold near; decide)
  have Zfn:= fun t102 t103 t104 => upper 104 72 102 103 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t103
  have Zgn:= fun t103 t104 t112 => upper 104 72 103 112 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t112
  have Zhn:= fun t103 t104 t120 => upper 104 72 103 120 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t120
  have Zin:= fun t102 t104 t112 => upper 104 72 102 112 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t112
  have Zjn:= fun t102 t104 t120 => upper 104 72 102 120 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t120
  have Zkn:= fun t104 t112 t120 => upper 104 72 112 120 (by decide) t104 (alt 7 (by simp) (by decide)) t112 t120
  have Zln:= fun t106 t108 t110 t122 => upper 106 108 110 122 (by decide) t106 t108 t110 t122
  have Zmn:= fun t74 t106 t108 t122 => upper 106 74 108 122 (by decide) t106 t74 t108 t122
  have Znn:= fun t74 t106 t110 t122 => upper 106 74 110 122 (by decide) t106 t74 t110 t122
  have Zon:= fun n42 n74 n98 n105 n106 n110 n122 => sideFive 41 9 33 40 45 57 43 (by decide +kernel) n106 n42 n74 n98 n105 n110 n122
  have Zpn:= fun n42 n74 n98 n105 n106 n108 n122 => sideFive 41 9 33 40 43 57 45 (by decide +kernel) n106 n42 n74 n98 n105 n108 n122
  have Zqn:= fun n42 n74 n98 n105 n106 n108 n110 => sideFive 41 9 33 40 43 45 57 (by decide +kernel) n106 n42 n74 n98 n105 n108 n110
  have Zrn:= fun n42 n98 n105 n106 n108 n110 n122 => sideFive 41 33 40 43 45 57 9 (by decide +kernel) n106 n42 n98 n105 n108 n110 n122
  have Zsn:= square 106 108 110 112 (by unfold near; decide)
  have Ztn:= square 106 108 122 124 (by unfold near; decide)
  have Zun:= square 106 110 122 126 (by unfold near; decide)
  have Zvn:= fun t107 t108 t111 t123 => upper 107 108 111 123 (by decide) t107 t108 t111 t123
  have Zwn:= fun t75 t107 t108 t111 => upper 107 75 108 111 (by decide) t107 t75 t108 t111
  have Zxn:= fun t43 t107 t108 t111 => upper 107 43 108 111 (by decide) t107 t43 t108 t111
  have Zyn:= fun t75 t107 t108 t123 => upper 107 75 108 123 (by decide) t107 t75 t108 t123
  have Zzn:= fun t43 t107 t108 t123 => upper 107 43 108 123 (by decide) t107 t43 t108 t123
  have ZAn:= fun t75 t107 t111 t123 => upper 107 75 111 123 (by decide) t107 t75 t111 t123
  have ZBn:= fun t43 t107 t111 t123 => upper 107 43 111 123 (by decide) t107 t43 t111 t123
  have ZCn:= fun t43 t75 t107 t111 => upper 107 43 75 111 (by decide) t107 t43 t75 t111
  have ZDn:= fun t43 t75 t107 t123 => upper 107 43 75 123 (by decide) t107 t43 t75 t123
  have ZEn:= fun n43 n75 n99 n105 n107 n111 n123 => sideFive 42 10 34 40 46 58 43 (by decide +kernel) n107 n43 n75 n99 n105 n111 n123
  have ZFn:= fun n43 n75 n99 n105 n107 n108 n123 => sideFive 42 10 34 40 43 58 46 (by decide +kernel) n107 n43 n75 n99 n105 n108 n123
  have ZGn:= fun n43 n75 n99 n105 n107 n108 n111 => sideFive 42 10 34 40 43 46 58 (by decide +kernel) n107 n43 n75 n99 n105 n108 n111
  have ZHn:= fun n43 n99 n105 n107 n108 n111 n123 => sideFive 42 34 40 43 46 58 10 (by decide +kernel) n107 n43 n99 n105 n108 n111 n123
  have ZIn:= fun n75 n99 n105 n107 n108 n111 n123 => sideSix 42 10 34 40 43 46 58 (by decide +kernel) n107 n75 n99 n105 n108 n111 n123
  have ZJn:= square 107 111 123 127 (by unfold near; decide)
  have ZKn:= fun t106 t107 t108 t112 => upper 108 106 107 112 (by decide) t108 t106 t107 t112
  have ZLn:= fun t106 t107 t108 t124 => upper 108 106 107 124 (by decide) t108 t106 t107 t124
  have ZMn:= fun t76 t106 t107 t108 => upper 108 76 106 107 (by decide) t108 t76 t106 t107
  have ZNn:= fun t76 t107 t108 t124 => upper 108 76 107 124 (by decide) t108 t76 t107 t124
  have ZOn:= fun t106 t108 t112 t124 => upper 108 106 112 124 (by decide) t108 t106 t112 t124
  have ZPn:= fun t76 t106 t108 t112 => upper 108 76 106 112 (by decide) t108 t76 t106 t112
  have ZQn:= fun t76 t106 t108 t124 => upper 108 76 106 124 (by decide) t108 t76 t106 t124
  have ZRn:= fun n44 n76 n100 n107 n108 n112 n124 => sideFive 43 11 35 42 47 59 41 (by decide +kernel) n108 n44 n76 n100 n107 n112 n124
  have ZSn:= fun t109 t110 t111 => upper 109 77 110 111 (by decide) t109 (alt 12 (by simp) (by decide)) t110 t111
  have ZTn:= fun t109 t110 t125 => upper 109 77 110 125 (by decide) t109 (alt 12 (by simp) (by decide)) t110 t125
  have ZUn:= fun t109 t111 t125 => upper 109 77 111 125 (by decide) t109 (alt 12 (by simp) (by decide)) t111 t125
  have ZVn:= fun n45 n101 n105 n109 n110 n111 n125 => sideFive 44 36 40 45 46 60 12 (by decide +kernel) n109 n45 n101 n105 n110 n111 n125
  have ZWn:= fun t106 t109 t110 t112 => upper 110 106 109 112 (by decide) t110 t106 t109 t112
  have ZXn:= fun t102 t106 t109 t110 => upper 110 102 106 109 (by decide) t110 t102 t106 t109
  have ZYn:= fun t106 t109 t110 t126 => upper 110 106 109 126 (by decide) t110 t106 t109 t126
  have ZZn:= fun t102 t106 t110 t112 => upper 110 102 106 112 (by decide) t110 t102 t106 t112
  have Zao:= fun t106 t110 t112 t126 => upper 110 106 112 126 (by decide) t110 t106 t112 t126
  have Zbo:= fun t78 t106 t110 t112 => upper 110 78 106 112 (by decide) t110 t78 t106 t112
  have Zco:= fun t46 t106 t110 t112 => upper 110 46 106 112 (by decide) t110 t46 t106 t112
  have Zdo:= fun t102 t106 t110 t126 => upper 110 102 106 126 (by decide) t110 t102 t106 t126
  have Zeo:= fun t78 t102 t106 t110 => upper 110 78 102 106 (by decide) t110 t78 t102 t106
  have Zfo:= fun t78 t106 t110 t126 => upper 110 78 106 126 (by decide) t110 t78 t106 t126
  have Zgo:= fun t46 t106 t110 t126 => upper 110 46 106 126 (by decide) t110 t46 t106 t126
  have Zho:= fun n46 n78 n102 n109 n110 n112 n126 => sideFive 45 13 37 44 47 61 41 (by decide +kernel) n110 n46 n78 n102 n109 n112 n126
  have Zio:= fun t107 t109 t111 t112 => upper 111 107 109 112 (by decide) t111 t107 t109 t112
  have Zjo:= fun t103 t109 t111 t112 => upper 111 103 109 112 (by decide) t111 t103 t109 t112
  have Zko:= fun t109 t111 t112 t127 => upper 111 109 112 127 (by decide) t111 t109 t112 t127
  have Zlo:= fun t103 t107 t111 t112 => upper 111 103 107 112 (by decide) t111 t103 t107 t112
  have Zmo:= fun t107 t111 t112 t127 => upper 111 107 112 127 (by decide) t111 t107 t112 t127
  have Zno:= fun t79 t107 t111 t112 => upper 111 79 107 112 (by decide) t111 t79 t107 t112
  have Zoo:= fun t47 t107 t111 t112 => upper 111 47 107 112 (by decide) t111 t47 t107 t112
  have Zpo:= fun t103 t111 t112 t127 => upper 111 103 112 127 (by decide) t111 t103 t112 t127
  have Zqo:= fun t79 t103 t111 t112 => upper 111 79 103 112 (by decide) t111 t79 t103 t112
  have Zro:= fun t47 t103 t111 t112 => upper 111 47 103 112 (by decide) t111 t47 t103 t112
  have Zso:= fun t79 t111 t112 t127 => upper 111 79 112 127 (by decide) t111 t79 t112 t127
  have Zto:= fun t103 t107 t109 t111 => upper 111 103 107 109 (by decide) t111 t103 t107 t109
  have Zuo:= fun t107 t109 t111 t127 => upper 111 107 109 127 (by decide) t111 t107 t109 t127
  have Zvo:= fun t47 t107 t109 t111 => upper 111 47 107 109 (by decide) t111 t47 t107 t109
  have Zwo:= fun t103 t109 t111 t127 => upper 111 103 109 127 (by decide) t111 t103 t109 t127
  have Zxo:= fun t103 t107 t111 t127 => upper 111 103 107 127 (by decide) t111 t103 t107 t127
  have Zyo:= fun t79 t103 t107 t111 => upper 111 79 103 107 (by decide) t111 t79 t103 t107
  have Zzo:= fun t79 t107 t111 t127 => upper 111 79 107 127 (by decide) t111 t79 t107 t127
  have ZAo:= fun t47 t107 t111 t127 => upper 111 47 107 127 (by decide) t111 t47 t107 t127
  have ZBo:= fun t79 t103 t111 t127 => upper 111 79 103 127 (by decide) t111 t79 t103 t127
  have ZCo:= fun t47 t103 t111 t127 => upper 111 47 103 127 (by decide) t111 t47 t103 t127
  have ZDo:= fun n47 n79 n103 n109 n111 n112 n127 => sideFive 46 14 38 44 47 62 42 (by decide +kernel) n111 n47 n79 n103 n109 n112 n127
  have ZEo:= fun n47 n79 n107 n109 n111 n112 n127 => sideFive 46 14 42 44 47 62 38 (by decide +kernel) n111 n47 n79 n107 n109 n112 n127
  have ZFo:= fun t104 t110 t111 t112 => upper 112 104 110 111 (by decide) t112 t104 t110 t111
  have ZGo:= fun t110 t111 t112 t128 => upper 112 110 111 128 (by decide) t112 t110 t111 t128
  have ZHo:= fun t80 t110 t111 t112 => upper 112 80 110 111 (by decide) t112 t80 t110 t111
  have ZIo:= fun t48 t110 t111 t112 => upper 112 48 110 111 (by decide) t112 t48 t110 t111
  have ZJo:= fun t108 t111 t112 t128 => upper 112 108 111 128 (by decide) t112 t108 t111 t128
  have ZKo:= fun t80 t108 t111 t112 => upper 112 80 108 111 (by decide) t112 t80 t108 t111
  have ZLo:= fun t48 t108 t111 t112 => upper 112 48 108 111 (by decide) t112 t48 t108 t111
  have ZMo:= fun t48 t104 t110 t112 => upper 112 48 104 110 (by decide) t112 t48 t104 t110
  have ZNo:= fun t80 t110 t112 t128 => upper 112 80 110 128 (by decide) t112 t80 t110 t128
  have ZOo:= fun t48 t110 t112 t128 => upper 112 48 110 128 (by decide) t112 t48 t110 t128
  have ZPo:= fun t48 t80 t110 t112 => upper 112 48 80 110 (by decide) t112 t48 t80 t110
  have ZQo:= fun n48 n80 n104 n108 n110 n112 n128 => sideFive 47 15 39 43 45 63 46 (by decide +kernel) n112 n48 n80 n104 n108 n110 n128
  have ZRo:= fun n48 n80 n104 n108 n111 n112 n128 => sideFive 47 15 39 43 46 63 45 (by decide +kernel) n112 n48 n80 n104 n108 n111 n128
  have ZSo:= fun n48 n80 n104 n110 n111 n112 n128 => sideFive 47 15 39 45 46 63 43 (by decide +kernel) n112 n48 n80 n104 n110 n111 n128
  have ZTo:= fun n48 n80 n108 n110 n111 n112 n128 => sideFive 47 15 43 45 46 63 39 (by decide +kernel) n112 n48 n80 n108 n110 n111 n128
  have ZUo:= fun n48 n80 n104 n108 n110 n111 n112 => sideFive 47 15 39 43 45 46 63 (by decide +kernel) n112 n48 n80 n104 n108 n110 n111
  have ZVo:= fun n48 n104 n108 n110 n111 n112 n128 => sideFive 47 39 43 45 46 63 15 (by decide +kernel) n112 n48 n104 n108 n110 n111 n128
  have ZWo:= fun n80 n104 n108 n110 n111 n112 n128 => sideSix 47 15 39 43 45 46 63 (by decide +kernel) n112 n80 n104 n108 n110 n111 n128
  have ZXo:= fun t97 t114 => upper 113 49 97 114 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t114
  have ZYo:= fun t97 t115 => upper 113 49 97 115 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t115
  have ZZo:= fun t97 t117 => upper 113 49 97 117 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t117
  have Zap:= fun t97 t121 => upper 113 49 97 121 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t121
  have Zbp:= fun t84 t116 t120 t124 => upper 116 84 120 124 (by decide) t116 t84 t120 t124
  have Zcp:= fun n52 n84 n100 n114 n115 n116 n124 => sideFive 51 19 35 49 50 59 55 (by decide +kernel) n116 n52 n84 n100 n114 n115 n124
  have Zdp:= fun n52 n84 n100 n114 n115 n116 n120 => sideFive 51 19 35 49 50 55 59 (by decide +kernel) n116 n52 n84 n100 n114 n115 n120
  have Zep:= fun n52 n100 n114 n115 n116 n120 n124 => sideFive 51 35 49 50 55 59 19 (by decide +kernel) n116 n52 n100 n114 n115 n120 n124
  have Zfp:= fun t102 t118 t120 t126 => upper 118 102 120 126 (by decide) t118 t102 t120 t126
  have Zgp:= fun t86 t118 t120 t126 => upper 118 86 120 126 (by decide) t118 t86 t120 t126
  have Zhp:= fun t54 t118 t120 t126 => upper 118 54 120 126 (by decide) t118 t54 t120 t126
  have Zip:= fun t54 t102 t118 t120 => upper 118 54 102 120 (by decide) t118 t54 t102 t120
  have Zjp:= fun t54 t86 t118 t120 => upper 118 54 86 120 (by decide) t118 t54 t86 t120
  have Zkp:= fun t54 t86 t118 t126 => upper 118 54 86 126 (by decide) t118 t54 t86 t126
  have Zlp:= fun n54 n86 n102 n114 n117 n118 n126 => sideFive 53 21 37 49 52 61 55 (by decide +kernel) n118 n54 n86 n102 n114 n117 n126
  have Zmp:= fun n54 n102 n114 n117 n118 n120 n126 => sideFive 53 37 49 52 55 61 21 (by decide +kernel) n118 n54 n102 n114 n117 n120 n126
  have Znp:= square 118 120 126 128 (by unfold near; decide)
  have Zop:= fun t103 t119 t120 t127 => upper 119 103 120 127 (by decide) t119 t103 t120 t127
  have Zpp:= fun t87 t119 t120 t127 => upper 119 87 120 127 (by decide) t119 t87 t120 t127
  have Zqp:= fun t55 t119 t120 t127 => upper 119 55 120 127 (by decide) t119 t55 t120 t127
  have Zrp:= fun t87 t103 t119 t120 => upper 119 87 103 120 (by decide) t119 t87 t103 t120
  have Zsp:= fun t55 t103 t119 t120 => upper 119 55 103 120 (by decide) t119 t55 t103 t120
  have Ztp:= fun t55 t87 t119 t120 => upper 119 55 87 120 (by decide) t119 t55 t87 t120
  have Zup:= fun t87 t103 t119 t127 => upper 119 87 103 127 (by decide) t119 t87 t103 t127
  have Zvp:= fun t55 t103 t119 t127 => upper 119 55 103 127 (by decide) t119 t55 t103 t127
  have Zwp:= fun t55 t87 t119 t127 => upper 119 55 87 127 (by decide) t119 t55 t87 t127
  have Zxp:= fun t55 t87 t103 t119 => upper 119 55 87 103 (by decide) t119 t55 t87 t103
  have Zyp:= fun n55 n87 n103 n115 n117 n119 n127 => sideFive 54 22 38 50 52 62 55 (by decide +kernel) n119 n55 n87 n103 n115 n117 n127
  have Zzp:= fun n55 n87 n115 n117 n119 n120 n127 => sideFive 54 22 50 52 55 62 38 (by decide +kernel) n119 n55 n87 n115 n117 n120 n127
  have ZAp:= fun n55 n103 n115 n117 n119 n120 n127 => sideFive 54 38 50 52 55 62 22 (by decide +kernel) n119 n55 n103 n115 n117 n120 n127
  have ZBp:= square 119 120 127 128 (by unfold near; decide)
  have ZCp:= fun t116 t118 t119 t120 => upper 120 116 118 119 (by decide) t120 t116 t118 t119
  have ZDp:= fun t116 t119 t120 t128 => upper 120 116 119 128 (by decide) t120 t116 t119 t128
  have ZEp:= fun t104 t116 t119 t120 => upper 120 104 116 119 (by decide) t120 t104 t116 t119
  have ZFp:= fun t56 t116 t119 t120 => upper 120 56 116 119 (by decide) t120 t56 t116 t119
  have ZGp:= fun n56 n88 n104 n116 n118 n120 n128 => sideFive 55 23 39 51 53 63 54 (by decide +kernel) n120 n56 n88 n104 n116 n118 n128
  have ZHp:= fun n56 n88 n104 n116 n119 n120 n128 => sideFive 55 23 39 51 54 63 53 (by decide +kernel) n120 n56 n88 n104 n116 n119 n128
  have ZIp:= fun n56 n88 n104 n118 n119 n120 n128 => sideFive 55 23 39 53 54 63 51 (by decide +kernel) n120 n56 n88 n104 n118 n119 n128
  have ZJp:= fun n56 n88 n104 n116 n118 n119 n120 => sideFive 55 23 39 51 53 54 63 (by decide +kernel) n120 n56 n88 n104 n116 n118 n119
  have ZKp:= fun n56 n88 n116 n118 n119 n120 n128 => sideFive 55 23 51 53 54 63 39 (by decide +kernel) n120 n56 n88 n116 n118 n119 n128
  have ZLp:= fun n88 n104 n116 n118 n119 n120 n128 => sideSix 55 23 39 51 53 54 63 (by decide +kernel) n120 n88 n104 n116 n118 n119 n128
  have ZMp:= fun t106 t122 t124 t126 => upper 122 106 124 126 (by decide) t122 t106 t124 t126
  have ZNp:= fun t90 t106 t122 t124 => upper 122 90 106 124 (by decide) t122 t90 t106 t124
  have ZOp:= fun t58 t106 t122 t124 => upper 122 58 106 124 (by decide) t122 t58 t106 t124
  have ZPp:= fun t90 t106 t122 t126 => upper 122 90 106 126 (by decide) t122 t90 t106 t126
  have ZQp:= fun t58 t106 t122 t126 => upper 122 58 106 126 (by decide) t122 t58 t106 t126
  have ZRp:= fun t58 t90 t106 t122 => upper 122 58 90 106 (by decide) t122 t58 t90 t106
  have ZSp:= fun n58 n90 n114 n121 n122 n124 n126 => sideFive 57 25 49 56 59 61 41 (by decide +kernel) n122 n58 n90 n114 n121 n124 n126
  have ZTp:= fun t107 t123 t124 t127 => upper 123 107 124 127 (by decide) t123 t107 t124 t127
  have ZUp:= fun t91 t107 t123 t124 => upper 123 91 107 124 (by decide) t123 t91 t107 t124
  have ZVp:= fun t59 t107 t123 t124 => upper 123 59 107 124 (by decide) t123 t59 t107 t124
  have ZWp:= fun t91 t107 t123 t127 => upper 123 91 107 127 (by decide) t123 t91 t107 t127
  have ZXp:= fun t59 t107 t123 t127 => upper 123 59 107 127 (by decide) t123 t59 t107 t127
  have ZYp:= fun n59 n91 n107 n115 n121 n123 n127 => sideFive 58 26 42 50 56 62 59 (by decide +kernel) n123 n59 n91 n107 n115 n121 n127
  have ZZp:= fun n59 n91 n107 n115 n121 n123 n124 => sideFive 58 26 42 50 56 59 62 (by decide +kernel) n123 n59 n91 n107 n115 n121 n124
  have Zaq:= fun n59 n91 n115 n121 n123 n124 n127 => sideFive 58 26 50 56 59 62 42 (by decide +kernel) n123 n59 n91 n115 n121 n124 n127
  have Zbq:= fun t122 t123 t124 t128 => upper 124 122 123 128 (by decide) t124 t122 t123 t128
  have Zcq:= fun t116 t122 t123 t124 => upper 124 116 122 123 (by decide) t124 t116 t122 t123
  have Zdq:= fun t92 t122 t123 t124 => upper 124 92 122 123 (by decide) t124 t92 t122 t123
  have Zeq:= fun t60 t122 t123 t124 => upper 124 60 122 123 (by decide) t124 t60 t122 t123
  have Zfq:= fun t116 t123 t124 t128 => upper 124 116 123 128 (by decide) t124 t116 t123 t128
  have Zgq:= fun t60 t123 t124 t128 => upper 124 60 123 128 (by decide) t124 t60 t123 t128
  have Zhq:= fun t60 t116 t123 t124 => upper 124 60 116 123 (by decide) t124 t60 t116 t123
  have Ziq:= fun t60 t92 t123 t124 => upper 124 60 92 123 (by decide) t124 t60 t92 t123
  have Zjq:= fun t116 t122 t124 t128 => upper 124 116 122 128 (by decide) t124 t116 t122 t128
  have Zkq:= fun t60 t122 t124 t128 => upper 124 60 122 128 (by decide) t124 t60 t122 t128
  have Zlq:= fun t92 t116 t122 t124 => upper 124 92 116 122 (by decide) t124 t92 t116 t122
  have Zmq:= fun t60 t116 t122 t124 => upper 124 60 116 122 (by decide) t124 t60 t116 t122
  have Znq:= fun t60 t92 t122 t124 => upper 124 60 92 122 (by decide) t124 t60 t92 t122
  have Zoq:= fun t92 t108 t116 t124 => upper 124 92 108 116 (by decide) t124 t92 t108 t116
  have Zpq:= fun n60 n92 n108 n116 n122 n124 n128 => sideFive 59 27 43 51 57 63 58 (by decide +kernel) n124 n60 n92 n108 n116 n122 n128
  have Zqq:= fun n60 n92 n108 n116 n123 n124 n128 => sideFive 59 27 43 51 58 63 57 (by decide +kernel) n124 n60 n92 n108 n116 n123 n128
  have Zrq:= fun n60 n92 n108 n122 n123 n124 n128 => sideFive 59 27 43 57 58 63 51 (by decide +kernel) n124 n60 n92 n108 n122 n123 n128
  have Zsq:= fun n60 n92 n116 n122 n123 n124 n128 => sideFive 59 27 51 57 58 63 43 (by decide +kernel) n124 n60 n92 n116 n122 n123 n128
  have Ztq:= fun n60 n108 n116 n122 n123 n124 n128 => sideFive 59 43 51 57 58 63 27 (by decide +kernel) n124 n60 n108 n116 n122 n123 n128
  have Zuq:= fun n92 n108 n116 n122 n123 n124 n128 => sideSix 59 27 43 51 57 58 63 (by decide +kernel) n124 n92 n108 n116 n122 n123 n128
  have Zvq:= fun t109 t125 t126 t127 => upper 125 109 126 127 (by decide) t125 t109 t126 t127
  have Zwq:= fun t93 t125 t126 t127 => upper 125 93 126 127 (by decide) t125 t93 t126 t127
  have Zxq:= fun t61 t109 t125 t126 => upper 125 61 109 126 (by decide) t125 t61 t109 t126
  have Zyq:= fun t61 t93 t125 t127 => upper 125 61 93 127 (by decide) t125 t61 t93 t127
  have Zzq:= fun n61 n93 n109 n117 n121 n125 n127 => sideFive 60 28 44 52 56 62 61 (by decide +kernel) n125 n61 n93 n109 n117 n121 n127
  have ZAq:= fun n61 n93 n109 n117 n121 n125 n126 => sideFive 60 28 44 52 56 61 62 (by decide +kernel) n125 n61 n93 n109 n117 n121 n126
  have ZBq:= fun t122 t125 t126 t128 => upper 126 122 125 128 (by decide) t126 t122 t125 t128
  have ZCq:= fun t94 t122 t125 t126 => upper 126 94 122 125 (by decide) t126 t94 t122 t125
  have ZDq:= fun t94 t118 t125 t126 => upper 126 94 118 125 (by decide) t126 t94 t118 t125
  have ZEq:= fun t94 t110 t125 t126 => upper 126 94 110 125 (by decide) t126 t94 t110 t125
  have ZFq:= fun t94 t118 t122 t126 => upper 126 94 118 122 (by decide) t126 t94 t118 t122
  have ZGq:= fun t62 t118 t122 t126 => upper 126 62 118 122 (by decide) t126 t62 t118 t122
  have ZHq:= fun t62 t110 t122 t126 => upper 126 62 110 122 (by decide) t126 t62 t110 t122
  have ZIq:= fun t62 t94 t122 t126 => upper 126 62 94 122 (by decide) t126 t62 t94 t122
  have ZJq:= fun t94 t110 t118 t126 => upper 126 94 110 118 (by decide) t126 t94 t110 t118
  have ZKq:= fun n62 n94 n110 n118 n122 n126 n128 => sideFive 61 29 45 53 57 63 60 (by decide +kernel) n126 n62 n94 n110 n118 n122 n128
  have ZLq:= fun n62 n94 n110 n118 n125 n126 n128 => sideFive 61 29 45 53 60 63 57 (by decide +kernel) n126 n62 n94 n110 n118 n125 n128
  have ZMq:= fun n62 n94 n110 n122 n125 n126 n128 => sideFive 61 29 45 57 60 63 53 (by decide +kernel) n126 n62 n94 n110 n122 n125 n128
  have ZNq:= fun n62 n94 n118 n122 n125 n126 n128 => sideFive 61 29 53 57 60 63 45 (by decide +kernel) n126 n62 n94 n118 n122 n125 n128
  have ZOq:= fun t119 t123 t125 t127 => upper 127 119 123 125 (by decide) t127 t119 t123 t125
  have ZPq:= fun t111 t123 t125 t127 => upper 127 111 123 125 (by decide) t127 t111 t123 t125
  have ZQq:= fun t95 t123 t125 t127 => upper 127 95 123 125 (by decide) t127 t95 t123 t125
  have ZRq:= fun t63 t123 t125 t127 => upper 127 63 123 125 (by decide) t127 t63 t123 t125
  have ZSq:= fun t95 t119 t125 t127 => upper 127 95 119 125 (by decide) t127 t95 t119 t125
  have ZTq:= fun t95 t111 t125 t127 => upper 127 95 111 125 (by decide) t127 t95 t111 t125
  have ZUq:= fun t95 t119 t123 t127 => upper 127 95 119 123 (by decide) t127 t95 t119 t123
  have ZVq:= fun t63 t119 t123 t127 => upper 127 63 119 123 (by decide) t127 t63 t119 t123
  have ZWq:= fun t95 t111 t123 t127 => upper 127 95 111 123 (by decide) t127 t95 t111 t123
  have ZXq:= fun t95 t111 t119 t127 => upper 127 95 111 119 (by decide) t127 t95 t111 t119
  have ZYq:= fun t63 t111 t119 t127 => upper 127 63 111 119 (by decide) t127 t63 t111 t119
  have ZZq:= fun n63 n95 n111 n119 n123 n127 n128 => sideFive 62 30 46 54 58 63 60 (by decide +kernel) n127 n63 n95 n111 n119 n123 n128
  have Zar:= fun n63 n95 n111 n119 n125 n127 n128 => sideFive 62 30 46 54 60 63 58 (by decide +kernel) n127 n63 n95 n111 n119 n125 n128
  have Zbr:= fun n63 n95 n111 n123 n125 n127 n128 => sideFive 62 30 46 58 60 63 54 (by decide +kernel) n127 n63 n95 n111 n123 n125 n128
  have Zcr:= fun n63 n95 n119 n123 n125 n127 n128 => sideFive 62 30 54 58 60 63 46 (by decide +kernel) n127 n63 n95 n119 n123 n125 n128
  have Zdr:= fun n63 n111 n119 n123 n125 n127 n128 => sideFive 62 46 54 58 60 63 30 (by decide +kernel) n127 n63 n111 n119 n123 n125 n128
  have Zer:= fun t124 t126 t127 t128 => upper 128 124 126 127 (by decide) t128 t124 t126 t127
  have Zfr:= fun t120 t126 t127 t128 => upper 128 120 126 127 (by decide) t128 t120 t126 t127
  have Zgr:= fun t112 t126 t127 t128 => upper 128 112 126 127 (by decide) t128 t112 t126 t127
  have Zhr:= fun t96 t126 t127 t128 => upper 128 96 126 127 (by decide) t128 t96 t126 t127
  have Zir:= fun t120 t124 t127 t128 => upper 128 120 124 127 (by decide) t128 t120 t124 t127
  have Zjr:= fun t112 t124 t127 t128 => upper 128 112 124 127 (by decide) t128 t112 t124 t127
  have Zkr:= fun t96 t124 t127 t128 => upper 128 96 124 127 (by decide) t128 t96 t124 t127
  have Zlr:= fun t112 t120 t127 t128 => upper 128 112 120 127 (by decide) t128 t112 t120 t127
  have Zmr:= fun t96 t120 t127 t128 => upper 128 96 120 127 (by decide) t128 t96 t120 t127
  have Znr:= fun t96 t112 t127 t128 => upper 128 96 112 127 (by decide) t128 t96 t112 t127
  have Zor:= fun t120 t124 t126 t128 => upper 128 120 124 126 (by decide) t128 t120 t124 t126
  have Zpr:= fun t96 t124 t126 t128 => upper 128 96 124 126 (by decide) t128 t96 t124 t126
  have Zqr:= fun t64 t124 t126 t128 => upper 128 64 124 126 (by decide) t128 t64 t124 t126
  have Zrr:= fun t112 t120 t126 t128 => upper 128 112 120 126 (by decide) t128 t112 t120 t126
  have Zsr:= fun t96 t120 t126 t128 => upper 128 96 120 126 (by decide) t128 t96 t120 t126
  have Ztr:= fun t64 t120 t126 t128 => upper 128 64 120 126 (by decide) t128 t64 t120 t126
  have Zur:= fun t96 t112 t126 t128 => upper 128 96 112 126 (by decide) t128 t96 t112 t126
  have Zvr:= fun t112 t120 t124 t128 => upper 128 112 120 124 (by decide) t128 t112 t120 t124
  have Zwr:= fun t96 t120 t124 t128 => upper 128 96 120 124 (by decide) t128 t96 t120 t124
  have Zxr:= fun t64 t120 t124 t128 => upper 128 64 120 124 (by decide) t128 t64 t120 t124
  have Zyr:= fun t96 t112 t124 t128 => upper 128 96 112 124 (by decide) t128 t96 t112 t124
  have Zzr:= fun t64 t112 t124 t128 => upper 128 64 112 124 (by decide) t128 t64 t112 t124
  have ZAr:= fun t64 t96 t124 t128 => upper 128 64 96 124 (by decide) t128 t64 t96 t124
  have ZBr:= fun t96 t112 t120 t128 => upper 128 96 112 120 (by decide) t128 t96 t112 t120
  have ZCr:= fun t64 t96 t120 t128 => upper 128 64 96 120 (by decide) t128 t64 t96 t120
  have ZDr:= fun n64 n112 n120 n124 n126 n127 n128 => sideFive 63 47 55 59 61 62 31 (by decide +kernel) n128 n64 n112 n120 n124 n126 n127
  have ZEr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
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
  have ZFr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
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
  have ZGr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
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
  have ZHr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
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
  have ZIr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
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
  have ZJr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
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
  have ZKr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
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
  have ZLr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 248 → ¬f 250 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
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
  have ZMr : (¬f 202 → ¬f 203 → ¬f 204 → ¬f 210 → ¬f 211 → ¬f 212 → ¬f 213 → ¬f 214 → ¬f 215 → ¬f 217 → ¬f 218 → ¬f 219 → ¬f 220 → ¬f 222 → ¬f 223 → ¬f 224 → ¬f 226 → ¬f 227 → ¬f 228 → ¬f 229 → ¬f 230 → ¬f 231 → ¬f 233 → ¬f 234 → ¬f 235 → ¬f 236 → ¬f 238 → ¬f 239 → ¬f 240 → ¬f 244 → ¬f 246 → ¬f 247 → ¬f 248 → ¬f 251 → ¬f 252 → ¬f 253 → ¬f 254 → ¬f 255 → ¬f 256 → False):= by
    intro n9 n10 n11 n17 n18 n19 n20 n21 n22 n24 n25 n26 n27 n29 n30 n31 n33 n34 n35 n36 n37 n38 n40 n41 n42 n43 n45 n46 n47 n51 n53 n54 n55 n58 n59 n60 n61 n62 n63
    apply extras 57 (by decide)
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
    · exact n54
    · exact n55
    · exact (ne rfl).elim
    · exact n58
    · exact n59
    · exact n60
    · exact n61
    · exact n62
    · exact n63
  have ZNr : (¬f 10 → f 202 → False):= by
    intro n q
    exact n (cross0 9 (by decide) q)
  have ZOr : (¬f 74 → f 202 → False):= by
    intro n q
    exact n (cross1 9 (by decide) q)
  have ZPr : (¬f 11 → f 203 → False):= by
    intro n q
    exact n (cross0 10 (by decide) q)
  have ZQr : (¬f 75 → f 203 → False):= by
    intro n q
    exact n (cross1 10 (by decide) q)
  have ZRr : (¬f 12 → f 204 → False):= by
    intro n q
    exact n (cross0 11 (by decide) q)
  have ZSr : (¬f 76 → f 204 → False):= by
    intro n q
    exact n (cross1 11 (by decide) q)
  have ZTr : (¬f 18 → f 210 → False):= by
    intro n q
    exact n (cross0 17 (by decide) q)
  have ZUr : (¬f 82 → f 210 → False):= by
    intro n q
    exact n (cross1 17 (by decide) q)
  have ZVr : (¬f 19 → f 211 → False):= by
    intro n q
    exact n (cross0 18 (by decide) q)
  have ZWr : (¬f 83 → f 211 → False):= by
    intro n q
    exact n (cross1 18 (by decide) q)
  have ZXr : (¬f 20 → f 212 → False):= by
    intro n q
    exact n (cross0 19 (by decide) q)
  have ZYr : (¬f 84 → f 212 → False):= by
    intro n q
    exact n (cross1 19 (by decide) q)
  have ZZr : (¬f 21 → f 213 → False):= by
    intro n q
    exact n (cross0 20 (by decide) q)
  have Zas : (¬f 85 → f 213 → False):= by
    intro n q
    exact n (cross1 20 (by decide) q)
  have Zbs : (¬f 22 → f 214 → False):= by
    intro n q
    exact n (cross0 21 (by decide) q)
  have Zcs : (¬f 86 → f 214 → False):= by
    intro n q
    exact n (cross1 21 (by decide) q)
  have Zds : (¬f 23 → f 215 → False):= by
    intro n q
    exact n (cross0 22 (by decide) q)
  have Zes : (¬f 87 → f 215 → False):= by
    intro n q
    exact n (cross1 22 (by decide) q)
  have Zfs : (¬f 25 → f 217 → False):= by
    intro n q
    exact n (cross0 24 (by decide) q)
  have Zgs : (¬f 89 → f 217 → False):= by
    intro n q
    exact n (cross1 24 (by decide) q)
  have Zhs : (¬f 90 → f 218 → False):= by
    intro n q
    exact n (cross1 25 (by decide) q)
  have Zis : (¬f 91 → f 219 → False):= by
    intro n q
    exact n (cross1 26 (by decide) q)
  have Zjs : (¬f 28 → f 220 → False):= by
    intro n q
    exact n (cross0 27 (by decide) q)
  have Zks : (¬f 92 → f 220 → False):= by
    intro n q
    exact n (cross1 27 (by decide) q)
  have Zls : (¬f 30 → f 222 → False):= by
    intro n q
    exact n (cross0 29 (by decide) q)
  have Zms : (¬f 94 → f 222 → False):= by
    intro n q
    exact n (cross1 29 (by decide) q)
  have Zns : (¬f 31 → f 223 → False):= by
    intro n q
    exact n (cross0 30 (by decide) q)
  have Zos : (¬f 95 → f 223 → False):= by
    intro n q
    exact n (cross1 30 (by decide) q)
  have Zps : (¬f 32 → f 224 → False):= by
    intro n q
    exact n (cross0 31 (by decide) q)
  have Zqs : (¬f 98 → f 226 → False):= by
    intro n q
    exact n (cross1 33 (by decide) q)
  have Zrs : (¬f 99 → f 227 → False):= by
    intro n q
    exact n (cross1 34 (by decide) q)
  have Zss : (¬f 100 → f 228 → False):= by
    intro n q
    exact n (cross1 35 (by decide) q)
  have Zts : (¬f 101 → f 229 → False):= by
    intro n q
    exact n (cross1 36 (by decide) q)
  have Zus : (¬f 102 → f 230 → False):= by
    intro n q
    exact n (cross1 37 (by decide) q)
  have Zvs : (¬f 39 → f 231 → False):= by
    intro n q
    exact n (cross0 38 (by decide) q)
  have Zws : (¬f 103 → f 231 → False):= by
    intro n q
    exact n (cross1 38 (by decide) q)
  have Zxs : (¬f 105 → f 233 → False):= by
    intro n q
    exact n (cross1 40 (by decide) q)
  have Zys : (¬f 42 → f 234 → False):= by
    intro n q
    exact n (cross0 41 (by decide) q)
  have Zzs : (¬f 43 → f 235 → False):= by
    intro n q
    exact n (cross0 42 (by decide) q)
  have ZAs : (¬f 107 → f 235 → False):= by
    intro n q
    exact n (cross1 42 (by decide) q)
  have ZBs : (¬f 44 → f 236 → False):= by
    intro n q
    exact n (cross0 43 (by decide) q)
  have ZCs : (¬f 46 → f 238 → False):= by
    intro n q
    exact n (cross0 45 (by decide) q)
  have ZDs : (¬f 110 → f 238 → False):= by
    intro n q
    exact n (cross1 45 (by decide) q)
  have ZEs : (¬f 47 → f 239 → False):= by
    intro n q
    exact n (cross0 46 (by decide) q)
  have ZFs : (¬f 111 → f 239 → False):= by
    intro n q
    exact n (cross1 46 (by decide) q)
  have ZGs : (¬f 48 → f 240 → False):= by
    intro n q
    exact n (cross0 47 (by decide) q)
  have ZHs : (¬f 112 → f 240 → False):= by
    intro n q
    exact n (cross1 47 (by decide) q)
  have ZIs : (¬f 52 → f 244 → False):= by
    intro n q
    exact n (cross0 51 (by decide) q)
  have ZJs : (¬f 54 → f 246 → False):= by
    intro n q
    exact n (cross0 53 (by decide) q)
  have ZKs : (¬f 118 → f 246 → False):= by
    intro n q
    exact n (cross1 53 (by decide) q)
  have ZLs : (¬f 55 → f 247 → False):= by
    intro n q
    exact n (cross0 54 (by decide) q)
  have ZMs : (¬f 119 → f 247 → False):= by
    intro n q
    exact n (cross1 54 (by decide) q)
  have ZNs : (¬f 56 → f 248 → False):= by
    intro n q
    exact n (cross0 55 (by decide) q)
  have ZOs : (¬f 120 → f 248 → False):= by
    intro n q
    exact n (cross1 55 (by decide) q)
  have ZPs : (¬f 58 → f 250 → False):= by
    intro n q
    exact n (cross0 57 (by decide) q)
  have ZQs : (¬f 122 → f 250 → False):= by
    intro n q
    exact n (cross1 57 (by decide) q)
  have ZRs : (¬f 59 → f 251 → False):= by
    intro n q
    exact n (cross0 58 (by decide) q)
  have ZSs : (¬f 123 → f 251 → False):= by
    intro n q
    exact n (cross1 58 (by decide) q)
  have ZTs : (¬f 60 → f 252 → False):= by
    intro n q
    exact n (cross0 59 (by decide) q)
  have ZUs : (¬f 124 → f 252 → False):= by
    intro n q
    exact n (cross1 59 (by decide) q)
  have ZVs : (¬f 61 → f 253 → False):= by
    intro n q
    exact n (cross0 60 (by decide) q)
  have ZWs : (¬f 125 → f 253 → False):= by
    intro n q
    exact n (cross1 60 (by decide) q)
  have ZXs : (¬f 62 → f 254 → False):= by
    intro n q
    exact n (cross0 61 (by decide) q)
  have ZYs : (¬f 126 → f 254 → False):= by
    intro n q
    exact n (cross1 61 (by decide) q)
  have ZZs : (¬f 63 → f 255 → False):= by
    intro n q
    exact n (cross0 62 (by decide) q)
  have Zat : (¬f 127 → f 255 → False):= by
    intro n q
    exact n (cross1 62 (by decide) q)
  have Zbt : (¬f 64 → f 256 → False):= by
    intro n q
    exact n (cross0 63 (by decide) q)
  have Zct : (¬f 128 → f 256 → False):= by
    intro n q
    exact n (cross1 63 (by decide) q)
  have Zdt:= triple 10 42 59 (by decide +kernel)
  have Zet:= triple 11 17 31 (by decide +kernel)
  have Zft:= triple 11 18 31 (by decide +kernel)
  have Zgt:= triple 11 19 26 (by decide +kernel)
  have Zht:= triple 11 19 47 (by decide +kernel)
  have Zit:= triple 11 19 59 (by decide +kernel)
  have Zjt:= triple 11 19 61 (by decide +kernel)
  have Zkt:= triple 11 24 42 (by decide +kernel)
  have Zlt:= triple 11 26 42 (by decide +kernel)
  have Zmt:= triple 11 26 47 (by decide +kernel)
  have Znt:= triple 11 26 59 (by decide +kernel)
  have Zot:= triple 11 29 31 (by decide +kernel)
  have Zpt:= triple 11 29 42 (by decide +kernel)
  have Zqt:= triple 11 31 42 (by decide +kernel)
  have Zrt:= triple 11 31 47 (by decide +kernel)
  have Zst:= triple 11 31 54 (by decide +kernel)
  have Ztt:= triple 11 31 59 (by decide +kernel)
  have Zut:= triple 11 37 59 (by decide +kernel)
  have Zvt:= triple 11 38 42 (by decide +kernel)
  have Zwt:= triple 11 38 59 (by decide +kernel)
  have Zxt:= triple 11 42 46 (by decide +kernel)
  have Zyt:= triple 11 42 47 (by decide +kernel)
  have Zzt:= triple 11 42 54 (by decide +kernel)
  have ZAt:= triple 11 42 55 (by decide +kernel)
  have ZBt:= triple 11 42 59 (by decide +kernel)
  have ZCt:= triple 11 42 60 (by decide +kernel)
  have ZDt:= triple 11 46 59 (by decide +kernel)
  have ZEt:= triple 11 47 53 (by decide +kernel)
  have ZFt:= triple 11 47 55 (by decide +kernel)
  have ZGt:= triple 11 47 59 (by decide +kernel)
  have ZHt:= triple 11 47 60 (by decide +kernel)
  have ZIt:= triple 11 47 61 (by decide +kernel)
  have ZJt:= triple 11 47 62 (by decide +kernel)
  have ZKt:= triple 11 53 59 (by decide +kernel)
  have ZLt:= triple 11 54 59 (by decide +kernel)
  have ZMt:= triple 11 55 59 (by decide +kernel)
  have ZNt:= triple 17 31 47 (by decide +kernel)
  have ZOt:= triple 18 31 55 (by decide +kernel)
  have ZPt:= triple 19 31 47 (by decide +kernel)
  have ZQt:= triple 19 31 59 (by decide +kernel)
  have ZRt:= triple 19 42 59 (by decide +kernel)
  have ZSt:= triple 20 31 60 (by decide +kernel)
  have ZTt:= triple 26 31 42 (by decide +kernel)
  have ZUt:= triple 26 31 47 (by decide +kernel)
  have ZVt:= triple 26 31 55 (by decide +kernel)
  have ZWt:= triple 26 31 59 (by decide +kernel)
  have ZXt:= triple 26 42 47 (by decide +kernel)
  have ZYt:= triple 26 42 59 (by decide +kernel)
  have ZZt:= triple 26 47 55 (by decide +kernel)
  have Zau:= triple 26 47 59 (by decide +kernel)
  have Zbu:= triple 30 47 55 (by decide +kernel)
  have Zcu:= triple 31 37 47 (by decide +kernel)
  have Zdu:= triple 31 42 47 (by decide +kernel)
  have Zeu:= triple 31 42 59 (by decide +kernel)
  have Zfu:= triple 31 47 55 (by decide +kernel)
  have Zgu:= triple 31 47 59 (by decide +kernel)
  have Zhu:= triple 31 47 60 (by decide +kernel)
  have Ziu:= triple 31 47 62 (by decide +kernel)
  have Zju:= triple 31 54 55 (by decide +kernel)
  have Zku:= triple 31 54 59 (by decide +kernel)
  have Zlu:= triple 31 55 59 (by decide +kernel)
  have Zmu:= triple 31 58 59 (by decide +kernel)
  have Znu:= triple 37 47 55 (by decide +kernel)
  have Zou:= triple 38 53 55 (by decide +kernel)
  have Zpu:= triple 42 47 59 (by decide +kernel)
  have Zqu:= triple 42 47 60 (by decide +kernel)
  have Zru:= triple 42 59 60 (by decide +kernel)
  have Zsu:= triple 47 55 58 (by decide +kernel)
  have Ztu:= triple 47 55 59 (by decide +kernel)
  have Zuu : (f 5 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 4 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have Zvu : (f 69 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=4 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 4 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have Zwu : (f 9 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 8 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have Zxu : (f 73 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=8 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 8 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have Zyu : (¬f 12 → ¬f 76 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 11 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 11 (by decide) lo hi)
  have Zzu : (f 17 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 16 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have ZAu : (f 81 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 16 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have ZBu : (¬f 20 → ¬f 84 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 19 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 19 (by decide) lo hi)
  have ZCu : (¬f 22 → ¬f 86 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 21 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 21 (by decide) lo hi)
  have ZDu:= pair 21 55 (by decide +kernel)
  have ZEu : (¬f 23 → ¬f 87 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 22 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 22 (by decide) lo hi)
  have ZFu : (¬f 26 → ¬f 90 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have ZGu : (¬f 32 → ¬f 96 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 31 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 31 (by decide) lo hi)
  have ZHu : (¬f 36 → f 97 → ¬f 100 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 35 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 35 (by decide) lo hi)
  have ZIu : (¬f 39 → f 97 → ¬f 103 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 38 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 38 (by decide) lo hi)
  have ZJu : (¬f 42 → f 97 → ¬f 106 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have ZKu : (¬f 43 → f 97 → ¬f 107 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 42 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 42 (by decide) lo hi)
  have ZLu : (¬f 48 → f 97 → ¬f 112 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 47 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 47 (by decide) lo hi)
  have ZMu : (¬f 56 → f 97 → ¬f 120 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 55 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 55 (by decide) lo hi)
  have ZNu : (¬f 60 → f 97 → ¬f 124 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 59 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 59 (by decide) lo hi)
  have ZOu : (¬f 62 → f 97 → ¬f 126 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 61 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 61 (by decide) lo hi)
  have ZPu : (¬f 63 → f 97 → ¬f 127 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 62 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 62 (by decide) lo hi)
  have ZQu : (¬f 2 → ¬f 66 → ¬(1 ∉ w) → False):= fun a b n => n (absent 1 (by decide) a b)
  have ZRu : (1 ∉ w) → ¬c 1 1 → False:= fun u h => h (advance 0 0 (by decide) u (Nat.zero_le _))
  have ZSu : (¬f 3 → ¬f 67 → ¬(2 ∉ w) → False):= fun a b n => n (absent 2 (by decide) a b)
  have ZTu : ((2 ∉ w) → c 1 1 → ¬c 2 2 → False):= fun m u h => h (advance 1 1 (by decide) m u)
  have ZUu : (¬f 5 → ¬f 69 → ¬(4 ∉ w) → False):= fun a b n => n (absent 4 (by decide) a b)
  have ZVu : ((4 ∉ w) → c 2 2 → ¬c 3 3 → False):= fun m u h => h (advance 2 2 (by decide) m u)
  have ZWu : (c 3 3 → ¬c 4 3 → False):= fun u h => h (stay 3 3 (by decide) u)
  have ZXu : (¬f 9 → ¬f 73 → ¬(8 ∉ w) → False):= fun a b n => n (absent 8 (by decide) a b)
  have ZYu : ((8 ∉ w) → c 4 3 → ¬c 5 4 → False):= fun m u h => h (advance 4 3 (by decide) m u)
  have ZZu : (c 5 4 → ¬c 6 4 → False):= fun u h => h (stay 5 4 (by decide) u)
  have Zav : (¬f 14 → ¬f 78 → ¬(13 ∉ w) → False):= fun a b n => n (absent 13 (by decide) a b)
  have Zbv : (c 6 4 → ¬c 7 4 → False):= fun u h => h (stay 6 4 (by decide) u)
  have Zcv : ((13 ∉ w) → c 6 4 → ¬c 7 5 → False):= fun m u h => h (advance 6 4 (by decide) m u)
  have Zdv : (¬f 15 → ¬f 79 → ¬(14 ∉ w) → False):= fun a b n => n (absent 14 (by decide) a b)
  have Zev : (c 7 5 → ¬c 8 5 → False):= fun u h => h (stay 7 5 (by decide) u)
  have Zfv : ((14 ∉ w) → c 7 4 → ¬c 8 5 → False):= fun m u h => h (advance 7 4 (by decide) m u)
  have Zgv : ((14 ∉ w) → c 7 5 → ¬c 8 6 → False):= fun m u h => h (advance 7 5 (by decide) m u)
  have Zhv : (¬f 17 → ¬f 81 → ¬(16 ∉ w) → False):= fun a b n => n (absent 16 (by decide) a b)
  have Ziv : ((16 ∉ w) → c 8 5 → ¬c 9 6 → False):= fun m u h => h (advance 8 5 (by decide) m u)
  have Zjv : ((16 ∉ w) → c 8 6 → ¬c 9 7 → False):= fun m u h => h (advance 8 6 (by decide) m u)
  have Zkv : (c 9 6 → ¬c 10 6 → False):= fun u h => h (stay 9 6 (by decide) u)
  have Zlv : (c 9 7 → ¬c 10 7 → False):= fun u h => h (stay 9 7 (by decide) u)
  have Zmv : (c 10 6 → ¬c 11 6 → False):= fun u h => h (stay 10 6 (by decide) u)
  have Znv : (c 10 7 → ¬c 11 7 → False):= fun u h => h (stay 10 7 (by decide) u)
  have Zov : (c 11 6 → ¬c 12 6 → False):= fun u h => h (stay 11 6 (by decide) u)
  have Zpv : (c 11 7 → ¬c 12 7 → False):= fun u h => h (stay 11 7 (by decide) u)
  have Zqv : (c 12 6 → ¬c 13 6 → False):= fun u h => h (stay 12 6 (by decide) u)
  have Zrv : (c 12 7 → ¬c 13 7 → False):= fun u h => h (stay 12 7 (by decide) u)
  have Zsv : (c 13 6 → ¬c 14 6 → False):= fun u h => h (stay 13 6 (by decide) u)
  have Ztv : (c 13 7 → ¬c 14 7 → False):= fun u h => h (stay 13 7 (by decide) u)
  have Zuv : (¬f 29 → ¬f 93 → ¬(28 ∉ w) → False):= fun a b n => n (absent 28 (by decide) a b)
  have Zvv : (c 14 6 → ¬c 15 6 → False):= fun u h => h (stay 14 6 (by decide) u)
  have Zwv : (c 14 7 → ¬c 15 7 → False):= fun u h => h (stay 14 7 (by decide) u)
  have Zxv : ((28 ∉ w) → c 14 6 → ¬c 15 7 → False):= fun m u h => h (advance 14 6 (by decide) m u)
  have Zyv : (c 15 6 → ¬c 16 6 → False):= fun u h => h (stay 15 6 (by decide) u)
  have Zzv : (c 15 7 → ¬c 16 7 → False):= fun u h => h (stay 15 7 (by decide) u)
  have ZAv : (c 16 6 → ¬c 17 6 → False):= fun u h => h (stay 16 6 (by decide) u)
  have ZBv : (c 16 7 → ¬c 17 7 → False):= fun u h => h (stay 16 7 (by decide) u)
  have ZCv : (c 17 6 → ¬c 18 6 → False):= fun u h => h (stay 17 6 (by decide) u)
  have ZDv : (c 17 7 → ¬c 18 7 → False):= fun u h => h (stay 17 7 (by decide) u)
  have ZEv : (c 18 6 → ¬c 19 6 → False):= fun u h => h (stay 18 6 (by decide) u)
  have ZFv : (c 18 7 → ¬c 19 7 → False):= fun u h => h (stay 18 7 (by decide) u)
  have ZGv : (c 19 6 → ¬c 20 6 → False):= fun u h => h (stay 19 6 (by decide) u)
  have ZHv : (c 19 7 → ¬c 20 7 → False):= fun u h => h (stay 19 7 (by decide) u)
  have ZIv : (c 20 6 → ¬c 21 6 → False):= fun u h => h (stay 20 6 (by decide) u)
  have ZJv : (c 20 7 → ¬c 21 7 → False):= fun u h => h (stay 20 7 (by decide) u)
  have ZKv : (c 21 6 → ¬c 22 6 → False):= fun u h => h (stay 21 6 (by decide) u)
  have ZLv : (c 21 7 → ¬c 22 7 → False):= fun u h => h (stay 21 7 (by decide) u)
  have ZMv : (¬f 45 → ¬f 109 → ¬(44 ∉ w) → False):= fun a b n => n (absent 44 (by decide) a b)
  have ZNv : (c 22 7 → ¬c 23 7 → False):= fun u h => h (stay 22 7 (by decide) u)
  have ZOv : ((44 ∉ w) → c 22 6 → ¬c 23 7 → False):= fun m u h => h (advance 22 6 (by decide) m u)
  have ZPv : (c 23 7 → ¬c 24 7 → False):= fun u h => h (stay 23 7 (by decide) u)
  have ZQv : (¬f 50 → ¬f 114 → ¬(49 ∉ w) → False):= fun a b n => n (absent 49 (by decide) a b)
  have ZRv : (c 24 7 → ¬c 25 7 → False):= fun u h => h (stay 24 7 (by decide) u)
  have ZSv : ((49 ∉ w) → c 24 7 → ¬c 25 8 → False):= fun m u h => h (advance 24 7 (by decide) m u)
  have ZTv : (¬f 51 → ¬f 115 → ¬(50 ∉ w) → False):= fun a b n => n (absent 50 (by decide) a b)
  have ZUv : (c 25 8 → ¬c 26 8 → False):= fun u h => h (stay 25 8 (by decide) u)
  have ZVv : ((50 ∉ w) → c 25 7 → ¬c 26 8 → False):= fun m u h => h (advance 25 7 (by decide) m u)
  have ZWv : ((50 ∉ w) → c 25 8 → ¬c 26 9 → False):= fun m u h => h (advance 25 8 (by decide) m u)
  have ZXv : (¬f 53 → ¬f 117 → ¬(52 ∉ w) → False):= fun a b n => n (absent 52 (by decide) a b)
  have ZYv : (c 26 9 → ¬c 27 9 → False):= fun u h => h (stay 26 9 (by decide) u)
  have ZZv : ((52 ∉ w) → c 26 8 → ¬c 27 9 → False):= fun m u h => h (advance 26 8 (by decide) m u)
  have Zaw : ((52 ∉ w) → c 26 9 → ¬c 27 10 → False):= fun m u h => h (advance 26 9 (by decide) m u)
  have Zbw : (c 27 9 → ¬c 28 9 → False):= fun u h => h (stay 27 9 (by decide) u)
  have Zcw : (c 27 10 → ¬c 28 10 → False):= fun u h => h (stay 27 10 (by decide) u)
  have Zdw : (¬f 57 → ¬f 121 → ¬(56 ∉ w) → False):= fun a b n => n (absent 56 (by decide) a b)
  have Zew : (c 28 10 → ¬c 29 10 → False):= fun u h => h (stay 28 10 (by decide) u)
  have Zfw : ((56 ∉ w) → c 28 9 → ¬c 29 10 → False):= fun m u h => h (advance 28 9 (by decide) m u)
  have Zgw : (c 29 10 → ¬c 30 10 → False):= fun u h => h (stay 29 10 (by decide) u)
  have Zhw : (c 30 10 → ¬c 31 10 → False):= fun u h => h (stay 30 10 (by decide) u)
  have Ziw : (c 31 10 → ¬c 32 10 → False):= fun u h => h (stay 31 10 (by decide) u)
  have Zjw : c 32 10 → False:= tooMany
  have Zkw : (¬f 4 → f 38 → ¬f 44 → ¬f 52 → f 97 → ¬f 100 → ¬f 164 → False):= by
    intro h4 h38 h44 h52 h97 h100 h164
    have h66 : ¬f 66:= fun tmp => Zzi tmp h97
    have h67 : ¬f 67:= fun tmp => ZAi tmp h97
    have h98 : ¬f 98:= fun tmp => ZTm h97 tmp
    have h99 : ¬f 99:= fun tmp => ZUm h97 tmp
    have h101 : ¬f 101:= fun tmp => ZVm h97 tmp
    have h105 : ¬f 105:= fun tmp => ZWm h97 tmp
    have h33 : ¬f 33:= fun tmp => ZXm tmp h97
    have h114 : ¬f 114:= fun tmp => ZXo h97 tmp
    have h115 : ¬f 115:= fun tmp => ZYo h97 tmp
    have h117 : ¬f 117:= fun tmp => ZZo h97 tmp
    have h121 : ¬f 121:= fun tmp => Zap h97 tmp
    have h226 : ¬f 226:= fun tmp => Zqs h98 tmp
    have h227 : ¬f 227:= fun tmp => Zrs h99 tmp
    have h228 : ¬f 228:= fun tmp => Zss h100 tmp
    have h229 : ¬f 229:= fun tmp => Zts h101 tmp
    have h233 : ¬f 233:= fun tmp => Zxs h105 tmp
    have h236 : ¬f 236:= fun tmp => ZBs h44 tmp
    have h244 : ¬f 244:= fun tmp => ZIs h52 tmp
    have h5 : ¬f 5:= fun tmp => Zuu tmp h97
    have h69 : ¬f 69:= fun tmp => Zvu tmp h97
    have h9 : ¬f 9:= fun tmp => Zwu tmp h97
    have h73 : ¬f 73:= fun tmp => Zxu tmp h97
    have h17 : ¬f 17:= fun tmp => Zzu tmp h97
    have h81 : ¬f 81:= fun tmp => ZAu tmp h97
    have h36 : f 36:= Classical.byContradiction (fun tmp => ZHu tmp h97 h100)
    have h261 : (4 ∉ w):= Classical.byContradiction (fun tmp => ZUu h5 h69 tmp)
    have h265 : (8 ∉ w):= Classical.byContradiction (fun tmp => ZXu h9 h73 tmp)
    have h273 : (16 ∉ w):= Classical.byContradiction (fun tmp => Zhv h17 h81 tmp)
    have h980 : ¬c 32 10:= fun tmp => Zjw tmp
    have h40 : ¬f 40:= fun tmp => Zpe h36 h38 tmp
    have h970 : ¬c 31 10:= fun tmp => Ziw tmp h980
    have h34 : f 34:= Classical.byContradiction (fun tmp => ZYd h4 tmp h36 h40 h44 h52 h100 h164)
    have h35 : f 35:= Classical.byContradiction (fun tmp => ZZd h4 tmp h36 h40 h44 h52 h100 h164)
    have h960 : ¬c 30 10:= fun tmp => Zhw tmp h970
    have h42 : ¬f 42:= fun tmp => ZNd h34 h36 h38 tmp
    have h50 : ¬f 50:= fun tmp => ZOd h34 h36 h38 tmp
    have h2 : ¬f 2:= fun tmp => ZPd tmp h34 h36 h38
    have h234 : ¬f 234:= fun tmp => Zys h42 tmp
    have h106 : f 106:= Classical.byContradiction (fun tmp => ZJu h42 h97 tmp)
    have h258 : (1 ∉ w):= Classical.byContradiction (fun tmp => ZQu h2 h66 tmp)
    have h661 : c 1 1:= Classical.byContradiction (fun tmp => ZRu h258 tmp)
    have h306 : (49 ∉ w):= Classical.byContradiction (fun tmp => ZQv h50 h114 tmp)
    have h950 : ¬c 29 10:= fun tmp => Zgw tmp h960
    have h940 : ¬c 28 10:= fun tmp => Zew tmp h950
    have h930 : ¬c 27 10:= fun tmp => Zcw tmp h940
    let F:= fun n : Nat => if n < 257 then f n else if n < 321 then n-257 ∉ w else if n < 651 then ce ((n-321)/10) ((n-321)%10+1) else c ((n-651)/10) ((n-651)%10+1)
    have Zlw:= L2 F 6 258 (fun u0 u1 => Zba h2 u0 h5 h9 h17 h33 u1)
    have Zmw:= L2 F 13 45 (fun u0 u1 => Zca u0 u1 h38)
    have Znw:= L2 F 13 141 Zda
    have Zow:= L3 F 15 31 47 Zea
    have Zpw:= L3 F 15 31 79 Zfa
    have Zqw:= L3 F 15 47 79 Zga
    have Zrw:= L2 F 15 33 Zha
    have Zsw:= L2 F 15 49 Zia
    have Ztw:= L2 F 13 33 Zja
    have Zuw:= L2 F 13 49 Zka
    have Zvw:= L2 F 33 49 Zla
    have Zww:= L5 F 12 14 32 48 272 (fun u0 u1 u2 u3 u4 => Zma h4 u0 u1 u2 u3 h40 u4)
    have Zxw:= L2 F 33 161 Zna
    have Zyw:= L2 F 49 177 Zoa
    have Zzw:= L4 F 21 25 29 53 Zpa
    have ZAw:= L4 F 21 25 53 149 Zqa
    have ZBw:= L5 F 21 28 52 148 276 (fun u0 u1 u2 u3 u4 => Zra h2 h9 u0 u1 u2 h42 u3 u4)
    have ZCw:= L2 F 259 277 Zsa
    have ZDw:= L3 F 23 25 31 (fun u0 u1 u2 => Zta u0 u1 u2 h27)
    have ZEw:= L3 F 7 23 25 (fun u0 u1 u2 => Zua u0 u1 u2 h27)
    have ZFw:= L3 F 23 25 87 (fun u0 u1 u2 => Zva u0 u1 h27 u2)
    have ZGw:= L3 F 23 25 151 (fun u0 u1 u2 => Zwa u0 u1 h27 u2)
    have ZHw:= L3 F 23 87 151 (fun u0 u1 u2 => Zxa u0 h27 u1 u2)
    have ZIw:= L3 F 23 25 57 (fun u0 u1 u2 => Zya u0 u1 h27 u2)
    have ZJw:= L4 F 21 23 25 153 Zza
    have ZKw:= L6 F 20 25 32 56 152 280 (fun u0 u1 u2 u3 u4 u5 => ZAa h4 u0 u1 u2 u3 h44 u4 u5)
    have ZLw:= L6 F 22 25 32 56 152 280 (fun u0 u1 u2 u3 u4 u5 => ZBa h4 u0 u1 u2 u3 h44 u4 u5)
    have ZMw:= L6 F 20 22 25 56 152 280 (fun u0 u1 u2 u3 u4 u5 => ZCa h4 u0 u1 u2 u3 h44 u4 u5)
    have ZNw:= L6 F 20 22 25 32 152 280 (fun u0 u1 u2 u3 u4 u5 => ZDa h4 u0 u1 u2 u3 h44 u4 u5)
    have ZOw:= L7 F 20 22 25 32 56 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => ZEa h4 u0 u1 u2 u3 u4 u5 u6)
    have ZPw:= L6 F 20 22 25 32 56 280 (fun u0 u1 u2 u3 u4 u5 => ZFa h4 u0 u1 u2 u3 u4 h44 u5)
    have ZQw:= L2 F 273 281 ZGa
    have ZRw:= L2 F 29 91 ZHa
    have ZSw:= L2 F 59 91 ZIa
    have ZTw:= L5 F 28 30 58 90 282 (fun u0 u1 u2 u3 u4 => ZJa h5 h9 u0 u1 u2 u3 u4)
    have ZUw:= L2 F 29 157 ZKa
    have ZVw:= L2 F 31 159 ZLa
    have ZWw:= L2 F 59 187 ZMa
    have ZXw:= L2 F 91 219 ZNa
    have ZYw:= L2 F 259 283 ZOa
    have ZZw:= L3 F 13 21 29 ZPa
    have Zax:= L3 F 21 29 61 ZQa
    have Zbx:= L3 F 21 29 93 ZRa
    have Zcx:= L8 F 12 20 29 32 60 92 156 284 ZSa
    have Zdx:= L8 F 14 22 31 32 62 94 158 286 ZTa
    have Zex:= L3 F 25 31 33 ZUa
    have Zfx:= L3 F 31 33 65 ZVa
    have Zgx:= L3 F 31 33 97 ZWa
    have Zhx:= L3 F 25 29 33 ZXa
    have Zix:= L3 F 29 33 65 ZYa
    have Zjx:= L3 F 29 33 97 ZZa
    have Zkx:= L3 F 25 33 65 Zab
    have Zlx:= L3 F 25 33 97 Zbb
    have Zmx:= L3 F 33 65 97 Zcb
    have Znx:= L4 F 37 41 45 53 Zdb
    have Zox:= L4 F 37 41 53 165 Zeb
    have Zpx:= L4 F 37 45 53 165 Zfb
    have Zqx:= L5 F 37 40 44 164 292 (fun u0 u1 u2 u3 u4 => Zgb h2 h17 u0 u1 u2 h50 u3 u4)
    have Zrx:= L2 F 259 293 Zhb
    have Zsx:= L3 F 39 41 47 (fun u0 u1 u2 => Zib u0 u1 u2 h27)
    have Ztx:= L3 F 7 39 41 (fun u0 u1 u2 => Zjb u0 u1 u2 h27)
    have Zux:= L3 F 39 41 103 (fun u0 u1 u2 => Zkb u0 u1 h27 u2)
    have Zvx:= L3 F 39 41 167 (fun u0 u1 u2 => Zlb u0 u1 h27 u2)
    have Zwx:= L3 F 39 47 167 (fun u0 u1 u2 => Zmb u0 u1 h27 u2)
    have Zxx:= L3 F 7 39 103 (fun u0 u1 u2 => Znb u0 u1 h27 u2)
    have Zyx:= L7 F 6 39 40 46 102 166 294 (fun u0 u1 u2 u3 u4 u5 u6 => Zob u0 h17 u1 u2 u3 u4 u5 u6)
    have Zzx:= L2 F 259 295 Zpb
    have ZAx:= L4 F 37 41 49 169 Zqb
    have ZBx:= L6 F 36 41 48 56 168 296 (fun u0 u1 u2 u3 u4 u5 => Zrb h4 u0 u1 u2 u3 h52 u4 u5)
    have ZCx:= L6 F 38 41 48 56 168 296 (fun u0 u1 u2 u3 u4 u5 => Zsb h4 u0 u1 u2 u3 h52 u4 u5)
    have ZDx:= L6 F 36 38 41 48 168 296 (fun u0 u1 u2 u3 u4 u5 => Ztb h4 u0 u1 u2 u3 h52 u4 u5)
    have ZEx:= L7 F 36 38 41 48 56 168 296 (fun u0 u1 u2 u3 u4 u5 u6 => Zub h4 u0 u1 u2 u3 u4 u5 u6)
    have ZFx:= L6 F 36 38 41 48 56 296 (fun u0 u1 u2 u3 u4 u5 => Zvb h4 u0 u1 u2 u3 u4 h52 u5)
    have ZGx:= L2 F 273 297 Zwb
    have ZHx:= L2 F 281 297 Zxb
    have ZIx:= L6 F 43 44 58 106 170 298 (fun u0 u1 u2 u3 u4 u5 => Zyb h5 h17 u0 u1 u2 u3 u4 u5)
    have ZJx:= L2 F 283 299 Zzb
    have ZKx:= L4 F 13 43 45 109 ZAb
    have ZLx:= L8 F 12 36 45 48 60 108 172 300 ZBb
    have ZMx:= L8 F 12 42 45 48 60 108 172 300 ZCb
    have ZNx:= L2 F 281 301 ZDb
    have ZOx:= L2 F 297 301 ZEb
    have ZPx:= L8 F 14 38 42 47 62 110 174 302 ZFb
    have ZQx:= L8 F 14 38 47 48 62 110 174 302 ZGb
    have ZRx:= L8 F 14 42 47 48 62 110 174 302 ZHb
    have ZSx:= L2 F 281 303 ZIb
    have ZTx:= L2 F 297 303 ZJb
    have ZUx:= L3 F 45 47 49 ZKb
    have ZVx:= L3 F 41 47 49 ZLb
    have ZWx:= L3 F 47 49 65 ZMb
    have ZXx:= L3 F 47 49 113 ZNb
    have ZYx:= L3 F 41 45 49 ZOb
    have ZZx:= L3 F 45 49 65 ZPb
    have Zay:= L3 F 45 49 113 ZQb
    have Zby:= L3 F 41 49 65 ZRb
    have Zcy:= L3 F 41 49 113 ZSb
    have Zdy:= L3 F 49 65 113 ZTb
    have Zey:= L3 F 51 53 59 (fun u0 u1 u2 => ZUb u0 u1 h27 u2)
    have Zfy:= L3 F 51 53 115 (fun u0 u1 u2 => ZVb u0 u1 h27 u2)
    have Zgy:= L3 F 51 53 57 (fun u0 u1 u2 => ZWb u0 u1 h27 u2)
    have Zhy:= L4 F 21 51 53 61 ZXb
    have Ziy:= L4 F 51 53 61 117 ZYb
    have Zjy:= L4 F 21 37 51 53 ZZb
    have Zky:= L4 F 37 51 53 117 Zac
    have Zly:= L4 F 53 57 61 117 Zbc
    have Zmy:= L4 F 21 37 53 61 Zcc
    have Zny:= L4 F 37 53 61 117 Zdc
    have Zoy:= L4 F 21 53 61 117 Zec
    have Zpy:= L4 F 53 61 117 181 Zfc
    have Zqy:= L4 F 21 37 53 117 Zgc
    have Zry:= L4 F 37 53 117 181 Zhc
    have Zsy:= L4 F 21 53 117 181 Zic
    have Zty:= L8 F 20 36 53 56 60 116 180 308 Zjc
    have Zuy:= L8 F 20 36 50 53 60 116 180 308 Zkc
    have Zvy:= L8 F 20 50 53 56 60 116 180 308 Zlc
    have Zwy:= L8 F 36 50 53 56 60 116 180 308 Zmc
    have Zxy:= L4 F 53 61 117 125 Znc
    have Zyy:= L2 F 281 309 Zoc
    have Zzy:= L2 F 297 309 Zpc
    have ZAy:= L3 F 57 63 183 (fun u0 u1 u2 => Zqc h27 u0 u1 u2)
    have ZBy:= L3 F 39 51 63 (fun u0 u1 u2 => Zrc u0 u1 h27 u2)
    have ZCy:= L3 F 23 51 63 (fun u0 u1 u2 => Zsc u0 u1 h27 u2)
    have ZDy:= L3 F 51 63 119 (fun u0 u1 u2 => Ztc u0 h27 u1 u2)
    have ZEy:= L3 F 51 63 183 (fun u0 u1 u2 => Zuc u0 h27 u1 u2)
    have ZFy:= L3 F 39 51 119 (fun u0 u1 u2 => Zvc u0 u1 h27 u2)
    have ZGy:= L3 F 23 51 183 (fun u0 u1 u2 => Zwc u0 u1 h27 u2)
    have ZHy:= L3 F 23 39 63 (fun u0 u1 u2 => Zxc u0 u1 h27 u2)
    have ZIy:= L3 F 39 63 119 (fun u0 u1 u2 => Zyc u0 h27 u1 u2)
    have ZJy:= L3 F 39 63 183 (fun u0 u1 u2 => Zzc u0 h27 u1 u2)
    have ZKy:= L3 F 23 63 119 (fun u0 u1 u2 => ZAc u0 h27 u1 u2)
    have ZLy:= L3 F 23 63 183 (fun u0 u1 u2 => ZBc u0 h27 u1 u2)
    have ZMy:= L3 F 63 119 183 (fun u0 u1 u2 => ZCc h27 u0 u1 u2)
    have ZNy:= L3 F 23 39 119 (fun u0 u1 u2 => ZDc u0 u1 h27 u2)
    have ZOy:= L3 F 39 119 183 (fun u0 u1 u2 => ZEc u0 h27 u1 u2)
    have ZPy:= L7 F 22 38 50 62 118 182 310 (fun u0 u1 u2 u3 u4 u5 u6 => ZFc u0 u1 u2 h27 u3 u4 u5 u6)
    have ZQy:= L7 F 22 38 56 62 118 182 310 (fun u0 u1 u2 u3 u4 u5 u6 => ZGc u0 u1 h27 u2 u3 u4 u5 u6)
    have ZRy:= L7 F 22 50 56 62 118 182 310 (fun u0 u1 u2 u3 u4 u5 u6 => ZHc u0 u1 h27 u2 u3 u4 u5 u6)
    have ZSy:= L7 F 22 38 50 56 62 182 310 (fun u0 u1 u2 u3 u4 u5 u6 => ZIc u0 u1 u2 h27 u3 u4 u5 u6)
    have ZTy:= L3 F 63 119 127 (fun u0 u1 u2 => ZJc h27 u0 u1 u2)
    have ZUy:= L2 F 281 311 ZKc
    have ZVy:= L2 F 297 311 ZLc
    have ZWy:= L3 F 53 57 65 (fun u0 u1 u2 => ZMc u0 h27 u1 u2)
    have ZXy:= L3 F 41 53 57 (fun u0 u1 u2 => ZNc u0 u1 h27 u2)
    have ZYy:= L3 F 25 53 57 (fun u0 u1 u2 => ZOc u0 u1 h27 u2)
    have ZZy:= L3 F 53 57 121 (fun u0 u1 u2 => ZPc u0 h27 u1 u2)
    have Zaz:= L3 F 53 57 185 (fun u0 u1 u2 => ZQc u0 h27 u1 u2)
    have Zbz:= L3 F 25 57 65 (fun u0 u1 u2 => ZRc u0 h27 u1 u2)
    have Zcz:= L3 F 57 65 121 (fun u0 u1 u2 => ZSc h27 u0 u1 u2)
    have Zdz:= L3 F 25 41 57 (fun u0 u1 u2 => ZTc u0 u1 h27 u2)
    have Zez:= L3 F 41 57 121 (fun u0 u1 u2 => ZUc u0 h27 u1 u2)
    have Zfz:= L3 F 25 57 121 (fun u0 u1 u2 => ZVc u0 h27 u1 u2)
    have Zgz:= L3 F 25 57 185 (fun u0 u1 u2 => ZWc u0 h27 u1 u2)
    have Zhz:= L3 F 57 121 185 (fun u0 u1 u2 => ZXc h27 u0 u1 u2)
    have Ziz:= L4 F 41 53 57 121 ZYc
    have Zjz:= L4 F 41 57 65 121 ZZc
    have Zkz:= L3 F 43 59 61 Zad
    have Zlz:= L3 F 59 61 123 Zbd
    have Zmz:= L4 F 59 61 65 125 Zcd
    have Znz:= L4 F 45 53 59 61 Zdd
    have Zoz:= L4 F 53 59 61 125 Zed
    have Zpz:= L4 F 45 53 61 65 Zfd
    have Zqz:= L4 F 53 61 65 125 Zgd
    have Zrz:= L4 F 53 61 65 189 Zhd
    have Zsz:= L4 F 45 61 65 125 Zid
    have Ztz:= L4 F 29 61 65 125 Zjd
    have Zuz:= L4 F 61 65 125 189 Zkd
    have Zvz:= L4 F 45 53 61 125 Zld
    have Zwz:= L4 F 29 53 61 125 Zmd
    have Zxz:= L4 F 53 61 125 189 Znd
    have Zyz:= L4 F 61 65 125 129 Zod
    have Zzz:= L4 F 61 65 189 193 Zpd
    have ZAz:= L3 F 59 63 65 (fun u0 u1 u2 => Zqd h27 u0 u1 u2)
    have ZBz:= L3 F 47 63 65 (fun u0 u1 u2 => Zrd u0 h27 u1 u2)
    have ZCz:= L3 F 31 63 65 (fun u0 u1 u2 => Zsd u0 h27 u1 u2)
    have ZDz:= L3 F 63 65 127 (fun u0 u1 u2 => Ztd h27 u0 u1 u2)
    have ZEz:= L3 F 63 65 191 (fun u0 u1 u2 => Zud h27 u0 u1 u2)
    have ZFz:= L3 F 47 63 127 (fun u0 u1 u2 => Zvd u0 h27 u1 u2)
    have ZGz:= L3 F 31 63 127 (fun u0 u1 u2 => Zwd u0 h27 u1 u2)
    have ZHz:= L3 F 63 127 191 (fun u0 u1 u2 => Zxd h27 u0 u1 u2)
    have ZIz:= L4 F 63 65 191 193 Zyd
    have ZJz:= L4 F 61 63 65 193 Zzd
    have ZKz:= L4 F 33 63 65 193 ZAd
    have ZLz:= L4 F 33 61 65 193 ZBd
    have ZMz:= L8 F 32 48 56 60 65 128 192 320 ZCd
    have ZNz:= L8 F 32 48 56 62 65 128 192 320 ZDd
    have ZOz:= L8 F 32 56 60 62 65 128 192 320 ZEd
    have ZPz:= L8 F 48 56 60 62 65 128 192 320 ZFd
    have ZQz:= L8 F 32 48 56 60 62 65 192 320 ZGd
    have ZRz:= L8 F 32 48 56 60 62 65 128 320 ZHd
    have ZSz:= L2 F 281 321 ZId
    have ZTz:= L2 F 297 321 ZJd
    have ZUz:= L2 F 301 321 ZKd
    have ZVz:= L2 F 309 321 ZLd
    have ZWz:= L2 F 311 321 ZMd
    have ZXz:= L2 F 79 87 (fun u0 u1 => ZQd h35 h36 u0 u1)
    have ZYz:= L2 F 79 103 (fun u0 u1 => ZRd h35 h36 u0 u1)
    have ZZz:= L2 F 7 79 (fun u0 u1 => ZSd u0 h35 h36 u1)
    have ZaA:= L2 F 87 103 (fun u0 u1 => ZTd h35 h36 u0 u1)
    have ZbA:= L2 F 7 87 (fun u0 u1 => ZUd u0 h35 h36 u1)
    have ZcA:= L2 F 7 103 (fun u0 u1 => ZVd u0 h35 h36 u1)
    have ZdA:= L5 F 6 78 86 102 326 (fun u0 u1 u2 u3 u4 => ZWd u0 h33 h35 u1 u2 u3 h99 u4)
    have ZeA:= L2 F 259 327 ZXd
    have ZfA:= L3 F 75 79 91 (fun u0 u1 u2 => Zae u0 h38 u1 u2)
    have ZgA:= L5 F 75 78 90 106 330 (fun u0 u1 u2 u3 u4 => Zbe h5 h33 u0 u1 u2 u3 h101 u4)
    have ZhA:= L2 F 283 331 Zce
    have ZiA:= L2 F 75 109 (fun u0 u1 => Zde h34 u0 h38 u1)
    have ZjA:= L2 F 93 109 (fun u0 u1 => Zee h34 h38 u0 u1)
    have ZkA:= L2 F 13 93 (fun u0 u1 => Zfe u0 h34 h38 u1)
    have ZlA:= L3 F 13 93 109 (fun u0 u1 u2 => Zge u0 h38 u1 u2)
    have ZmA:= L6 F 12 74 92 108 204 332 (fun u0 u1 u2 u3 u4 u5 => Zhe u0 u1 h38 h40 u2 u3 u4 u5)
    have ZnA:= L2 F 297 333 Zie
    have ZoA:= L3 F 75 79 95 (fun u0 u1 u2 => Zje h35 u0 u1 u2)
    have ZpA:= L3 F 79 95 111 (fun u0 u1 u2 => Zke h35 u0 u1 u2)
    have ZqA:= L3 F 15 79 95 (fun u0 u1 u2 => Zle u0 h35 u1 u2)
    have ZrA:= L3 F 79 95 207 (fun u0 u1 u2 => Zme h35 u0 u1 u2)
    have ZsA:= L4 F 15 79 95 111 Zne
    have ZtA:= L7 F 14 74 79 94 110 206 334 (fun u0 u1 u2 u3 u4 u5 u6 => Zoe u0 u1 u2 h40 u3 u4 u5 u6)
    have ZuA:= L4 F 83 87 91 115 Zqe
    have ZvA:= L4 F 83 90 114 338 (fun u0 u1 u2 u3 => Zre h9 h33 u0 h42 u1 u2 h105 u3)
    have ZwA:= L4 F 83 86 90 338 (fun u0 u1 u2 u3 => Zse h9 h33 u0 h42 u1 u2 h105 u3)
    have ZxA:= L2 F 259 339 Zte
    have ZyA:= L3 F 87 95 215 (fun u0 u1 u2 => Zue h35 u0 u1 u2)
    have ZzA:= L3 F 87 119 215 (fun u0 u1 u2 => Zve h35 u0 u1 u2)
    have ZAA:= L3 F 23 87 215 (fun u0 u1 u2 => Zwe u0 h35 u1 u2)
    have ZBA:= L7 F 22 82 87 94 118 214 342 (fun u0 u1 u2 u3 u4 u5 u6 => Zxe u0 u1 u2 h44 u3 u4 u5 u6)
    have ZCA:= L4 F 87 95 215 223 Zye
    have ZDA:= L2 F 281 343 Zze
    have ZEA:= L2 F 297 343 ZAe
    have ZFA:= L2 F 321 343 ZBe
    have ZGA:= L3 F 91 93 95 ZCe
    have ZHA:= L3 F 75 83 91 ZDe
    have ZIA:= L3 F 83 91 123 ZEe
    have ZJA:= L3 F 75 91 123 ZFe
    have ZKA:= L3 F 93 97 125 (fun u0 u1 u2 => ZGe h38 u0 u1 u2)
    have ZLA:= L3 F 29 93 97 (fun u0 u1 u2 => ZHe u0 h38 u1 u2)
    have ZMA:= L3 F 93 97 221 (fun u0 u1 u2 => ZIe h38 u0 u1 u2)
    have ZNA:= L3 F 93 125 221 (fun u0 u1 u2 => ZJe h38 u0 u1 u2)
    have ZOA:= L4 F 93 97 125 129 ZKe
    have ZPA:= L4 F 79 87 95 97 ZLe
    have ZQA:= L4 F 87 95 97 127 ZMe
    have ZRA:= L4 F 87 95 97 223 ZNe
    have ZSA:= L4 F 79 95 97 127 ZOe
    have ZTA:= L4 F 79 95 97 223 ZPe
    have ZUA:= L4 F 31 95 97 127 ZQe
    have ZVA:= L4 F 95 97 127 223 ZRe
    have ZWA:= L4 F 79 87 95 127 ZSe
    have ZXA:= L4 F 87 95 127 223 ZTe
    have ZYA:= L4 F 79 95 127 223 ZUe
    have ZZA:= L8 F 30 78 86 90 95 126 222 350 ZVe
    have ZaB:= L4 F 95 97 127 129 ZWe
    have ZbB:= L4 F 95 97 223 225 ZXe
    have ZcB:= L2 F 259 351 ZYe
    have ZdB:= L4 F 93 95 97 225 ZZe
    have ZeB:= L6 F 32 92 97 128 224 352 (fun u0 u1 u2 u3 u4 u5 => Zaf u0 h40 h44 u1 u2 u3 u4 u5)
    have ZfB:= L6 F 32 94 97 128 224 352 (fun u0 u1 u2 u3 u4 u5 => Zbf u0 h40 h44 u1 u2 u3 u4 u5)
    have ZgB:= L7 F 32 92 94 97 128 224 352 (fun u0 u1 u2 u3 u4 u5 u6 => Zcf u0 h40 u1 u2 u3 u4 u5 u6)
    have ZhB:= L7 F 32 92 94 97 128 224 352 (fun u0 u1 u2 u3 u4 u5 u6 => Zdf u0 h44 u1 u2 u3 u4 u5 u6)
    have ZiB:= L6 F 32 92 94 97 224 352 (fun u0 u1 u2 u3 u4 u5 => Zef u0 h40 h44 u1 u2 u3 u4 u5)
    have ZjB:= L6 F 92 94 97 128 224 352 (fun u0 u1 u2 u3 u4 u5 => Zff h40 h44 u0 u1 u2 u3 u4 u5)
    have ZkB:= L6 F 32 92 94 97 128 352 (fun u0 u1 u2 u3 u4 u5 => Zgf u0 h40 h44 u1 u2 u3 u4 u5)
    have ZlB:= L2 F 281 353 Zhf
    have ZmB:= L2 F 285 353 Zif
    have ZnB:= L2 F 287 353 Zjf
    have ZoB:= L2 F 297 353 Zkf
    have ZpB:= L2 F 303 353 Zlf
    have ZqB:= L2 F 309 353 Zmf
    have ZrB:= L2 F 311 353 Znf
    have ZsB:= L2 F 321 353 Zof
    have ZtB:= L2 F 335 353 Zpf
    have ZuB:= L2 F 343 353 Zqf
    have ZvB:= L2 F 103 107 Zrf
    have ZwB:= L2 F 103 115 Zsf
    have ZxB:= L2 F 107 115 Ztf
    have ZyB:= L4 F 102 106 114 354 (fun u0 u1 u2 u3 => Zuf h17 h33 h50 u0 u1 u2 u3)
    have ZzB:= L2 F 259 355 Zvf
    have ZAB:= L2 F 283 355 Zwf
    have ZBB:= L2 F 339 355 Zxf
    have ZCB:= L2 F 103 111 (fun u0 u1 => Zyf h35 u0 u1)
    have ZDB:= L3 F 39 103 111 Zzf
    have ZEB:= L2 F 39 103 (fun u0 u1 => ZAf u0 h35 u1)
    have ZFB:= L3 F 107 109 111 ZBf
    have ZGB:= L3 F 107 111 123 ZCf
    have ZHB:= L3 F 75 107 123 ZDf
    have ZIB:= L3 F 43 75 107 ZEf
    have ZJB:= L7 F 42 74 107 108 110 122 362 (fun u0 u1 u2 u3 u4 u5 u6 => ZFf u0 u1 u2 u3 u4 u5 h117 u6)
    have ZKB:= L3 F 107 109 125 (fun u0 u1 u2 => ZGf h38 u0 u1 u2)
    have ZLB:= L3 F 109 113 125 (fun u0 u1 u2 => ZHf h38 u0 u1 u2)
    have ZMB:= L4 F 45 109 113 125 ZIf
    have ZNB:= L3 F 45 109 113 (fun u0 u1 u2 => ZJf u0 h38 u1 u2)
    have ZOB:= L3 F 109 113 237 (fun u0 u1 u2 => ZKf h38 u0 u1 u2)
    have ZPB:= L3 F 45 109 125 (fun u0 u1 u2 => ZLf u0 h38 u1 u2)
    have ZQB:= L3 F 109 125 237 (fun u0 u1 u2 => ZMf h38 u0 u1 u2)
    have ZRB:= L3 F 45 109 237 (fun u0 u1 u2 => ZNf u0 h38 u1 u2)
    have ZSB:= L4 F 103 111 113 127 ZOf
    have ZTB:= L4 F 79 111 113 127 ZPf
    have ZUB:= L4 F 47 111 113 127 ZQf
    have ZVB:= L4 F 111 113 127 239 ZRf
    have ZWB:= L4 F 47 79 111 113 ZSf
    have ZXB:= L4 F 79 111 113 239 ZTf
    have ZYB:= L4 F 79 107 111 127 ZUf
    have ZZB:= L4 F 47 107 111 127 ZVf
    have ZaC:= L4 F 79 103 111 127 ZWf
    have ZbC:= L4 F 47 103 111 127 ZXf
    have ZcC:= L4 F 47 79 111 127 ZYf
    have ZdC:= L4 F 79 111 127 239 ZZf
    have ZeC:= L4 F 47 111 127 239 Zag
    have ZfC:= L4 F 111 113 127 129 Zbg
    have ZgC:= L4 F 111 113 239 241 Zcg
    have ZhC:= L4 F 49 109 111 113 Zdg
    have ZiC:= L6 F 48 108 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 => Zeg u0 h40 h52 u1 u2 u3 u4 u5)
    have ZjC:= L6 F 48 110 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 => Zfg u0 h40 h52 u1 u2 u3 u4 u5)
    have ZkC:= L7 F 48 108 110 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 u6 => Zgg u0 h40 u1 u2 u3 u4 u5 u6)
    have ZlC:= L6 F 48 108 110 113 240 368 (fun u0 u1 u2 u3 u4 u5 => Zhg u0 h40 h52 u1 u2 u3 u4 u5)
    have ZmC:= L6 F 108 110 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 => Zig h40 h52 u0 u1 u2 u3 u4 u5)
    have ZnC:= L6 F 48 108 110 113 128 368 (fun u0 u1 u2 u3 u4 u5 => Zjg u0 h40 h52 u1 u2 u3 u4 u5)
    have ZoC:= L2 F 281 369 Zkg
    have ZpC:= L2 F 297 369 Zlg
    have ZqC:= L2 F 301 369 Zmg
    have ZrC:= L2 F 303 369 Zng
    have ZsC:= L2 F 309 369 Zog
    have ZtC:= L2 F 311 369 Zpg
    have ZuC:= L2 F 321 369 Zqg
    have ZvC:= L2 F 333 369 Zrg
    have ZwC:= L2 F 335 369 Zsg
    have ZxC:= L2 F 353 369 Ztg
    have ZyC:= L3 F 83 115 117 Zug
    have ZzC:= L7 F 50 82 115 116 118 122 370 (fun u0 u1 u2 u3 u4 u5 u6 => Zvg u0 u1 u2 u3 u4 u5 h121 u6)
    have ZAC:= L4 F 53 115 117 121 Zwg
    have ZBC:= L4 F 53 115 117 125 Zxg
    have ZCC:= L4 F 53 117 121 125 Zyg
    have ZDC:= L4 F 117 121 125 245 Zzg
    have ZEC:= L4 F 53 117 121 245 ZAg
    have ZFC:= L4 F 53 117 125 245 ZBg
    have ZGC:= L6 F 52 114 117 124 244 372 (fun u0 u1 u2 u3 u4 u5 => ZCg u0 h42 h50 u1 u2 u3 u4 u5)
    have ZHC:= L4 F 117 121 125 129 ZDg
    have ZIC:= L2 F 259 373 ZEg
    have ZJC:= L3 F 115 119 121 (fun u0 u1 u2 => ZFg h27 u0 u1 u2)
    have ZKC:= L3 F 119 121 127 (fun u0 u1 u2 => ZGg h27 u0 u1 u2)
    have ZLC:= L3 F 103 119 121 (fun u0 u1 u2 => ZHg h27 u0 u1 u2)
    have ZMC:= L3 F 87 119 121 (fun u0 u1 u2 => ZIg h27 u0 u1 u2)
    have ZNC:= L3 F 119 121 247 (fun u0 u1 u2 => ZJg h27 u0 u1 u2)
    have ZOC:= L3 F 115 119 127 (fun u0 u1 u2 => ZKg h27 u0 u1 u2)
    have ZPC:= L3 F 103 119 127 (fun u0 u1 u2 => ZLg h27 u0 u1 u2)
    have ZQC:= L3 F 87 119 127 (fun u0 u1 u2 => ZMg h27 u0 u1 u2)
    have ZRC:= L3 F 119 127 247 (fun u0 u1 u2 => ZNg h27 u0 u1 u2)
    have ZSC:= L3 F 87 119 247 (fun u0 u1 u2 => ZOg h27 u0 u1 u2)
    have ZTC:= L6 F 56 116 121 128 248 376 (fun u0 u1 u2 u3 u4 u5 => ZPg u0 h44 h52 u1 u2 u3 u4 u5)
    have ZUC:= L6 F 56 118 121 128 248 376 (fun u0 u1 u2 u3 u4 u5 => ZQg u0 h44 h52 u1 u2 u3 u4 u5)
    have ZVC:= L6 F 56 116 118 121 248 376 (fun u0 u1 u2 u3 u4 u5 => ZRg u0 h44 h52 u1 u2 u3 u4 u5)
    have ZWC:= L7 F 56 116 118 121 128 248 376 (fun u0 u1 u2 u3 u4 u5 u6 => ZSg u0 h44 u1 u2 u3 u4 u5 u6)
    have ZXC:= L7 F 56 116 118 121 128 248 376 (fun u0 u1 u2 u3 u4 u5 u6 => ZTg u0 h52 u1 u2 u3 u4 u5 u6)
    have ZYC:= L6 F 116 118 121 128 248 376 (fun u0 u1 u2 u3 u4 u5 => ZUg h44 h52 u0 u1 u2 u3 u4 u5)
    have ZZC:= L6 F 56 116 118 121 128 376 (fun u0 u1 u2 u3 u4 u5 => ZVg u0 h44 h52 u1 u2 u3 u4 u5)
    have ZaD:= L2 F 273 377 ZWg
    have ZbD:= L2 F 281 377 ZXg
    have ZcD:= L2 F 287 377 ZYg
    have ZdD:= L2 F 297 377 ZZg
    have ZeD:= L2 F 309 377 Zah
    have ZfD:= L2 F 311 377 Zbh
    have ZgD:= L2 F 321 377 Zch
    have ZhD:= L2 F 333 377 Zdh
    have ZiD:= L2 F 335 377 Zeh
    have ZjD:= L2 F 343 377 Zfh
    have ZkD:= L2 F 353 377 Zgh
    have ZlD:= L2 F 363 377 Zhh
    have ZmD:= L2 F 369 377 Zih
    have ZnD:= L2 F 371 377 Zjh
    have ZoD:= L4 F 115 123 125 127 Zkh
    have ZpD:= L4 F 107 123 125 127 Zlh
    have ZqD:= L4 F 91 123 125 127 Zmh
    have ZrD:= L4 F 59 123 125 127 Znh
    have ZsD:= L4 F 123 125 127 251 Zoh
    have ZtD:= L4 F 107 123 127 251 Zph
    have ZuD:= L4 F 59 123 127 251 Zqh
    have ZvD:= L4 F 109 117 123 125 Zrh
    have ZwD:= L4 F 93 117 123 125 Zsh
    have ZxD:= L4 F 61 117 123 125 Zth
    have ZyD:= L8 F 60 92 108 116 125 128 252 380 Zuh
    have ZzD:= L8 F 60 92 108 122 125 128 252 380 Zvh
    have ZAD:= L8 F 60 92 116 122 125 128 252 380 Zwh
    have ZBD:= L8 F 92 108 116 122 125 128 252 380 Zxh
    have ZCD:= L2 F 281 381 Zyh
    have ZDD:= L2 F 297 381 Zzh
    have ZED:= L2 F 309 381 ZAh
    have ZFD:= L2 F 311 381 ZBh
    have ZGD:= L2 F 321 381 ZCh
    have ZHD:= L2 F 333 381 ZDh
    have ZID:= L2 F 353 381 ZEh
    have ZJD:= L2 F 369 381 ZFh
    have ZKD:= L2 F 377 381 ZGh
    have ZLD:= L4 F 111 119 123 127 ZHh
    have ZMD:= L4 F 95 119 123 127 ZIh
    have ZND:= L4 F 95 111 123 127 ZJh
    have ZOD:= L4 F 63 95 123 127 ZKh
    have ZPD:= L8 F 62 94 110 118 122 127 254 382 ZLh
    have ZQD:= L8 F 62 94 110 118 127 128 254 382 ZMh
    have ZRD:= L8 F 62 94 110 122 127 128 254 382 ZNh
    have ZSD:= L8 F 62 94 118 122 127 128 254 382 ZOh
    have ZTD:= L8 F 62 110 118 122 127 128 254 382 ZPh
    have ZUD:= L8 F 94 110 118 122 127 128 254 382 ZQh
    have ZVD:= L2 F 281 383 ZRh
    have ZWD:= L2 F 297 383 ZSh
    have ZXD:= L2 F 309 383 ZTh
    have ZYD:= L2 F 311 383 ZUh
    have ZZD:= L2 F 321 383 ZVh
    have ZaE:= L2 F 353 383 ZWh
    have ZbE:= L2 F 369 383 ZXh
    have ZcE:= L2 F 377 383 ZYh
    have ZdE:= L2 F 381 383 ZZh
    have ZeE:= L4 F 121 125 127 129 Zai
    have ZfE:= L4 F 113 125 127 129 Zbi
    have ZgE:= L4 F 97 125 127 129 Zci
    have ZhE:= L4 F 65 125 127 129 Zdi
    have ZiE:= L4 F 113 121 127 129 Zei
    have ZjE:= L4 F 97 121 127 129 Zfi
    have ZkE:= L4 F 65 121 127 129 Zgi
    have ZlE:= L4 F 97 113 127 129 Zhi
    have ZmE:= L4 F 65 113 127 129 Zii
    have ZnE:= L4 F 65 97 127 129 Zji
    have ZoE:= L4 F 113 121 125 129 Zki
    have ZpE:= L4 F 97 121 125 129 Zli
    have ZqE:= L4 F 65 121 125 129 Zmi
    have ZrE:= L4 F 97 113 125 129 Zni
    have ZsE:= L4 F 65 113 125 129 Zoi
    have ZtE:= L4 F 65 97 125 129 Zpi
    have ZuE:= L4 F 97 125 129 257 Zqi
    have ZvE:= L4 F 97 113 121 129 Zri
    have ZwE:= L4 F 65 113 121 129 Zsi
    have ZxE:= L4 F 113 121 129 257 Zti
    have ZyE:= L4 F 65 97 121 129 Zui
    have ZzE:= L4 F 97 121 129 257 Zvi
    have ZAE:= L4 F 65 97 113 129 Zwi
    have ZBE:= L4 F 97 113 129 257 Zxi
    have ZCE:= L4 F 65 97 129 257 Zyi
    have ZDE:= L3 F 137 153 169 ZBi
    have ZEE:= L3 F 141 157 173 ZCi
    have ZFE:= L3 F 141 173 205 ZDi
    have ZGE:= L5 F 12 141 156 172 204 (fun u0 u1 u2 u3 u4 => ZEi u0 h66 h69 u1 u2 u3 u4)
    have ZHE:= L3 F 143 159 175 ZFi
    have ZIE:= L3 F 143 159 207 ZGi
    have ZJE:= L3 F 143 175 207 ZHi
    have ZKE:= L2 F 141 143 ZIi
    have ZLE:= L2 F 137 143 ZJi
    have ZME:= L2 F 143 161 ZKi
    have ZNE:= L2 F 143 177 ZLi
    have ZOE:= L2 F 143 209 ZMi
    have ZPE:= L2 F 137 141 ZNi
    have ZQE:= L2 F 141 161 ZOi
    have ZRE:= L2 F 141 209 ZPi
    have ZSE:= L2 F 137 161 ZQi
    have ZTE:= L2 F 137 177 ZRi
    have ZUE:= L2 F 137 209 ZSi
    have ZVE:= L2 F 161 177 ZTi
    have ZWE:= L2 F 161 209 ZUi
    have ZXE:= L2 F 177 209 ZVi
    have ZYE:= L6 F 136 140 142 160 176 208 ZWi
    have ZZE:= L3 F 149 153 157 (fun u0 u1 u2 => ZXi u0 u1 u2 h106)
    have ZaF:= L3 F 149 153 181 (fun u0 u1 u2 => ZYi u0 u1 u2 h106)
    have ZbF:= L3 F 21 149 153 (fun u0 u1 u2 => ZZi u0 u1 u2 h106)
    have ZcF:= L3 F 149 157 181 (fun u0 u1 u2 => Zaj u0 u1 u2 h106)
    have ZdF:= L3 F 21 149 181 (fun u0 u1 u2 => Zbj u0 u1 u2 h106)
    have ZeF:= L5 F 20 149 152 156 180 (fun u0 u1 u2 u3 u4 => Zcj u0 h66 h73 u1 u2 u3 u4)
    have ZfF:= L3 F 149 153 217 (fun u0 u1 u2 => Zdj u0 u1 h106 u2)
    have ZgF:= L3 F 149 181 245 (fun u0 u1 u2 => Zej u0 u1 h106 u2)
    have ZhF:= L4 F 151 153 159 215 Zfj
    have ZiF:= L4 F 151 153 183 215 Zgj
    have ZjF:= L4 F 23 151 153 215 Zhj
    have ZkF:= L5 F 22 151 158 182 214 (fun u0 u1 u2 u3 u4 => Zij u0 h67 h73 u1 u2 u3 u4)
    have ZlF:= L5 F 22 151 152 158 182 (fun u0 u1 u2 u3 u4 => Zjj u0 h67 h73 u1 u2 u3 u4)
    have ZmF:= L4 F 151 183 215 247 Zkj
    have ZnF:= L4 F 137 149 151 153 Zlj
    have ZoF:= L4 F 149 151 153 185 Zmj
    have ZpF:= L4 F 25 149 151 153 Znj
    have ZqF:= L4 F 137 151 153 185 Zoj
    have ZrF:= L4 F 25 137 151 153 Zpj
    have ZsF:= L4 F 25 151 153 185 Zqj
    have ZtF:= L4 F 25 149 153 161 Zrj
    have ZuF:= L4 F 25 137 149 153 Zsj
    have ZvF:= L4 F 25 149 153 185 Ztj
    have ZwF:= L4 F 25 153 161 217 Zuj
    have ZxF:= L4 F 25 153 185 217 Zvj
    have ZyF:= L7 F 24 136 148 153 160 184 216 Zwj
    have ZzF:= L7 F 24 136 150 153 160 184 216 Zxj
    have ZAF:= L7 F 24 148 150 153 160 184 216 Zyj
    have ZBF:= L7 F 24 136 148 150 153 160 184 Zzj
    have ZCF:= L7 F 136 148 150 153 160 184 216 ZAj
    have ZDF:= L2 F 157 159 ZBj
    have ZEF:= L2 F 157 187 ZCj
    have ZFF:= L2 F 157 219 ZDj
    have ZGF:= L2 F 159 187 ZEj
    have ZHF:= L2 F 159 219 ZFj
    have ZIF:= L2 F 187 219 ZGj
    have ZJF:= L4 F 156 158 186 218 (fun u0 u1 u2 u3 => ZHj h69 h73 u0 u1 u2 u3)
    have ZKF:= L3 F 149 157 161 ZIj
    have ZLF:= L3 F 141 149 157 ZJj
    have ZMF:= L3 F 149 157 189 ZKj
    have ZNF:= L3 F 149 157 221 ZLj
    have ZOF:= L3 F 157 189 221 ZMj
    have ZPF:= L7 F 28 140 148 157 160 188 220 ZNj
    have ZQF:= L3 F 151 159 161 ZOj
    have ZRF:= L3 F 143 151 159 ZPj
    have ZSF:= L3 F 151 159 191 ZQj
    have ZTF:= L3 F 151 159 223 ZRj
    have ZUF:= L3 F 143 159 191 ZSj
    have ZVF:= L3 F 143 159 223 ZTj
    have ZWF:= L3 F 159 191 223 ZUj
    have ZXF:= L7 F 30 142 150 159 160 190 222 ZVj
    have ZYF:= L3 F 159 161 193 ZWj
    have ZZF:= L3 F 159 161 225 ZXj
    have ZaG:= L3 F 157 161 193 ZYj
    have ZbG:= L3 F 157 161 225 ZZj
    have ZcG:= L3 F 153 161 193 Zak
    have ZdG:= L3 F 153 161 225 Zbk
    have ZeG:= L3 F 161 193 225 Zck
    have ZfG:= L4 F 165 169 173 181 Zdk
    have ZgG:= L4 F 37 165 169 173 Zek
    have ZhG:= L4 F 37 165 173 181 Zfk
    have ZiG:= L4 F 36 165 172 180 (fun u0 u1 u2 u3 => Zgk u0 h66 h81 u1 u2 u3 h114)
    have ZjG:= L4 F 39 167 169 175 Zhk
    have ZkG:= L4 F 38 167 174 182 (fun u0 u1 u2 u3 => Zik u0 h67 h81 u1 u2 u3 h115)
    have ZlG:= L4 F 38 167 168 182 (fun u0 u1 u2 u3 => Zjk u0 h67 h81 u1 u2 u3 h115)
    have ZmG:= L4 F 167 169 185 233 Zkk
    have ZnG:= L4 F 41 137 169 185 Zlk
    have ZoG:= L4 F 41 169 185 233 Zmk
    have ZpG:= L4 F 41 137 169 233 Znk
    have ZqG:= L7 F 40 136 164 169 176 184 232 Zok
    have ZrG:= L7 F 40 136 166 169 176 184 232 Zpk
    have ZsG:= L7 F 40 136 164 166 169 184 232 Zqk
    have ZtG:= L7 F 40 136 164 166 169 176 232 Zrk
    have ZuG:= L7 F 40 164 166 169 176 184 232 Zsk
    have ZvG:= L7 F 40 136 164 166 169 176 184 Ztk
    have ZwG:= L7 F 136 164 166 169 176 184 232 Zuk
    have ZxG:= L4 F 171 173 175 187 Zvk
    have ZyG:= L4 F 43 171 173 175 Zwk
    have ZzG:= L4 F 43 171 175 187 Zxk
    have ZAG:= L4 F 42 171 172 186 (fun u0 u1 u2 u3 => Zyk u0 h69 h81 u1 u2 u3 h117)
    have ZBG:= L4 F 171 172 174 186 (fun u0 u1 u2 u3 => Zzk h69 h81 u0 u1 u2 u3 h117)
    have ZCG:= L4 F 165 171 173 189 ZAk
    have ZDG:= L4 F 141 171 173 189 ZBk
    have ZEG:= L4 F 141 165 173 189 ZCk
    have ZFG:= L4 F 165 173 189 237 ZDk
    have ZGG:= L4 F 141 165 173 237 ZEk
    have ZHG:= L7 F 44 140 164 173 176 188 236 ZFk
    have ZIG:= L7 F 44 140 170 173 176 188 236 ZGk
    have ZJG:= L7 F 44 140 164 170 173 176 236 ZHk
    have ZKG:= L7 F 44 164 170 173 176 188 236 ZIk
    have ZLG:= L7 F 44 140 164 170 173 176 188 ZJk
    have ZMG:= L4 F 167 171 175 239 ZKk
    have ZNG:= L4 F 171 175 191 239 ZLk
    have ZOG:= L4 F 47 171 175 191 ZMk
    have ZPG:= L4 F 167 175 191 239 ZNk
    have ZQG:= L4 F 143 167 175 239 ZOk
    have ZRG:= L4 F 143 175 191 239 ZPk
    have ZSG:= L4 F 47 175 191 239 ZQk
    have ZTG:= L7 F 46 142 166 175 176 190 238 ZRk
    have ZUG:= L7 F 46 142 170 175 176 190 238 ZSk
    have ZVG:= L7 F 46 142 166 170 175 176 238 ZTk
    have ZWG:= L7 F 46 166 170 175 176 190 238 ZUk
    have ZXG:= L7 F 46 142 166 170 175 176 190 ZVk
    have ZYG:= L4 F 175 177 191 193 ZWk
    have ZZG:= L3 F 173 175 177 ZXk
    have ZaH:= L3 F 169 175 177 ZYk
    have ZbH:= L3 F 175 177 193 ZZk
    have ZcH:= L3 F 175 177 241 Zal
    have ZdH:= L3 F 169 173 177 Zbl
    have ZeH:= L3 F 173 177 193 Zcl
    have ZfH:= L3 F 173 177 241 Zdl
    have ZgH:= L3 F 169 177 193 Zel
    have ZhH:= L3 F 169 177 241 Zfl
    have ZiH:= L3 F 177 193 241 Zgl
    have ZjH:= L4 F 50 179 182 186 (fun u0 u1 u2 u3 => Zhl u0 h73 h81 u1 u2 u3 h121)
    have ZkH:= L4 F 50 179 180 182 (fun u0 u1 u2 u3 => Zil u0 h73 h81 u1 u2 u3 h121)
    have ZlH:= L4 F 179 180 182 186 (fun u0 u1 u2 u3 => Zjl h73 h81 u0 u1 u2 u3 h121)
    have ZmH:= L4 F 165 181 185 245 Zkl
    have ZnH:= L4 F 53 149 181 185 Zll
    have ZoH:= L4 F 53 181 185 245 Zml
    have ZpH:= L4 F 149 165 181 189 Znl
    have ZqH:= L4 F 53 149 181 189 Zol
    have ZrH:= L4 F 53 181 189 245 Zpl
    have ZsH:= L7 F 52 164 178 181 184 188 244 Zql
    have ZtH:= L7 F 52 148 164 178 181 184 188 Zrl
    have ZuH:= L4 F 181 185 189 193 Zsl
    have ZvH:= L3 F 151 183 185 (fun u0 u1 u2 => Ztl h27 u0 u1 u2)
    have ZwH:= L3 F 183 185 247 (fun u0 u1 u2 => Zul h27 u0 u1 u2)
    have ZxH:= L3 F 151 179 183 (fun u0 u1 u2 => Zvl h27 u0 u1 u2)
    have ZyH:= L3 F 179 183 247 (fun u0 u1 u2 => Zwl h27 u0 u1 u2)
    have ZzH:= L3 F 151 183 191 (fun u0 u1 u2 => Zxl h27 u0 u1 u2)
    have ZAH:= L3 F 183 191 247 (fun u0 u1 u2 => Zyl h27 u0 u1 u2)
    have ZBH:= L3 F 151 167 183 (fun u0 u1 u2 => Zzl h27 u0 u1 u2)
    have ZCH:= L3 F 151 183 247 (fun u0 u1 u2 => ZAl h27 u0 u1 u2)
    have ZDH:= L4 F 183 185 191 193 ZBl
    have ZEH:= L4 F 181 183 185 193 ZCl
    have ZFH:= L4 F 169 181 183 185 ZDl
    have ZGH:= L4 F 153 181 183 185 ZEl
    have ZHH:= L4 F 181 183 185 249 ZFl
    have ZIH:= L4 F 169 183 185 193 ZGl
    have ZJH:= L4 F 153 183 185 193 ZHl
    have ZKH:= L4 F 183 185 193 249 ZIl
    have ZLH:= L4 F 153 169 183 185 ZJl
    have ZMH:= L4 F 169 183 185 249 ZKl
    have ZNH:= L4 F 153 183 185 249 ZLl
    have ZOH:= L4 F 169 181 185 193 ZMl
    have ZPH:= L4 F 153 181 185 193 ZNl
    have ZQH:= L4 F 181 185 193 249 ZOl
    have ZRH:= L4 F 153 169 181 185 ZPl
    have ZSH:= L4 F 169 181 185 249 ZQl
    have ZTH:= L4 F 153 181 185 249 ZRl
    have ZUH:= L4 F 153 169 185 193 ZSl
    have ZVH:= L4 F 169 185 193 249 ZTl
    have ZWH:= L4 F 153 185 193 249 ZUl
    have ZXH:= L4 F 57 153 185 193 ZVl
    have ZYH:= L4 F 153 169 185 249 ZWl
    have ZZH:= L4 F 57 153 185 249 ZXl
    have ZaI:= L7 F 56 152 168 180 182 185 248 ZYl
    have ZbI:= L3 F 187 189 191 ZZl
    have ZcI:= L3 F 171 187 189 Zam
    have ZdI:= L3 F 187 189 251 Zbm
    have ZeI:= L3 F 179 187 191 Zcm
    have ZfI:= L3 F 171 187 191 Zdm
    have ZgI:= L3 F 187 191 251 Zem
    have ZhI:= L3 F 171 187 251 Zfm
    have ZiI:= L7 F 58 170 178 187 188 190 250 Zgm
    have ZjI:= L4 F 181 187 189 193 Zhm
    have ZkI:= L4 F 173 187 189 193 Zim
    have ZlI:= L4 F 187 189 193 253 Zjm
    have ZmI:= L4 F 61 187 189 193 Zkm
    have ZnI:= L4 F 173 181 189 193 Zlm
    have ZoI:= L4 F 157 181 189 193 Zmm
    have ZpI:= L4 F 181 189 193 253 Znm
    have ZqI:= L4 F 61 181 189 193 Zom
    have ZrI:= L4 F 157 173 189 193 Zpm
    have ZsI:= L4 F 173 189 193 253 Zqm
    have ZtI:= L4 F 61 173 189 193 Zrm
    have ZuI:= L4 F 157 189 193 253 Zsm
    have ZvI:= L4 F 61 189 193 253 Ztm
    have ZwI:= L4 F 61 181 189 253 Zum
    have ZxI:= L7 F 60 156 172 180 186 189 252 Zvm
    have ZyI:= L7 F 60 156 180 186 189 192 252 Zwm
    have ZzI:= L4 F 183 187 191 193 Zxm
    have ZAI:= L4 F 175 187 191 193 Zym
    have ZBI:= L4 F 187 191 193 255 Zzm
    have ZCI:= L4 F 63 187 191 193 ZAm
    have ZDI:= L4 F 159 183 191 193 ZBm
    have ZEI:= L4 F 183 191 193 255 ZCm
    have ZFI:= L4 F 159 175 191 193 ZDm
    have ZGI:= L4 F 175 191 193 255 ZEm
    have ZHI:= L4 F 63 175 191 193 ZFm
    have ZII:= L4 F 159 191 193 255 ZGm
    have ZJI:= L4 F 63 159 191 193 ZHm
    have ZKI:= L4 F 63 191 193 255 ZIm
    have ZLI:= L4 F 175 187 191 255 ZJm
    have ZMI:= L7 F 62 158 174 182 186 191 254 ZKm
    have ZNI:= L4 F 191 193 255 257 ZLm
    have ZOI:= L7 F 64 160 176 184 188 193 256 ZMm
    have ZPI:= L7 F 64 160 176 184 190 193 256 ZNm
    have ZQI:= L7 F 64 160 176 188 190 193 256 ZOm
    have ZRI:= L7 F 64 160 184 188 190 193 256 ZPm
    have ZSI:= L7 F 64 176 184 188 190 193 256 ZQm
    have ZTI:= L7 F 64 160 176 184 188 190 193 ZRm
    have ZUI:= L7 F 160 176 184 188 190 193 256 ZSm
    have ZVI:= L4 F 143 207 223 239 ZYm
    have ZWI:= L5 F 78 142 207 222 238 (fun u0 u1 u2 u3 u4 => ZZm u0 u1 h99 h101 u2 u3 u4)
    have ZXI:= L5 F 78 142 207 208 238 (fun u0 u1 u2 u3 u4 => Zan u0 u1 h99 h101 u2 u3 u4)
    have ZYI:= L5 F 78 142 207 208 222 (fun u0 u1 u2 u3 u4 => Zbn u0 u1 h99 h101 u2 u3 u4)
    have ZZI:= L5 F 78 207 208 222 238 (fun u0 u1 u2 u3 u4 => Zcn u0 h99 h101 u1 u2 u3 u4)
    have ZaJ:= L5 F 142 207 208 222 238 (fun u0 u1 u2 u3 u4 => Zdn u0 h99 h101 u1 u2 u3 u4)
    have ZbJ:= L4 F 207 223 239 255 Zen
    have ZcJ:= L3 F 205 207 209 Zfn
    have ZdJ:= L3 F 207 209 225 Zgn
    have ZeJ:= L3 F 207 209 241 Zhn
    have ZfJ:= L3 F 205 209 225 Zin
    have ZgJ:= L3 F 205 209 241 Zjn
    have ZhJ:= L3 F 209 225 241 Zkn
    have ZiJ:= L3 F 217 221 245 (fun u0 u1 u2 => Zln h106 u0 u1 u2)
    have ZjJ:= L3 F 149 217 245 (fun u0 u1 u2 => Zmn u0 h106 u1 u2)
    have ZkJ:= L3 F 149 221 245 (fun u0 u1 u2 => Znn u0 h106 u1 u2)
    have ZlJ:= L3 F 148 220 244 (fun u0 u1 u2 => Zon h42 u0 h98 h105 h106 u1 u2)
    have ZmJ:= L3 F 148 216 244 (fun u0 u1 u2 => Zpn h42 u0 h98 h105 h106 u1 u2)
    have ZnJ:= L3 F 148 216 220 (fun u0 u1 u2 => Zqn h42 u0 h98 h105 h106 u1 u2)
    have ZoJ:= L3 F 216 220 244 (fun u0 u1 u2 => Zrn h42 h98 h105 h106 u0 u1 u2)
    have ZpJ:= L3 F 217 221 225 (fun u0 u1 u2 => Zsn h106 u0 u1 u2)
    have ZqJ:= L3 F 217 245 249 (fun u0 u1 u2 => Ztn h106 u0 u1 u2)
    have ZrJ:= L3 F 221 245 253 (fun u0 u1 u2 => Zun h106 u0 u1 u2)
    have ZsJ:= L4 F 215 217 223 247 Zvn
    have ZtJ:= L4 F 151 215 217 223 Zwn
    have ZuJ:= L4 F 87 215 217 223 Zxn
    have ZvJ:= L4 F 151 215 217 247 Zyn
    have ZwJ:= L4 F 87 215 217 247 Zzn
    have ZxJ:= L4 F 151 215 223 247 ZAn
    have ZyJ:= L4 F 87 215 223 247 ZBn
    have ZzJ:= L4 F 87 151 215 223 ZCn
    have ZAJ:= L4 F 87 151 215 247 ZDn
    have ZBJ:= L5 F 86 150 215 222 246 (fun u0 u1 u2 u3 u4 => ZEn u0 u1 h99 h105 u2 u3 u4)
    have ZCJ:= L5 F 86 150 215 216 246 (fun u0 u1 u2 u3 u4 => ZFn u0 u1 h99 h105 u2 u3 u4)
    have ZDJ:= L5 F 86 150 215 216 222 (fun u0 u1 u2 u3 u4 => ZGn u0 u1 h99 h105 u2 u3 u4)
    have ZEJ:= L5 F 86 215 216 222 246 (fun u0 u1 u2 u3 u4 => ZHn u0 h99 h105 u1 u2 u3 u4)
    have ZFJ:= L5 F 150 215 216 222 246 (fun u0 u1 u2 u3 u4 => ZIn u0 h99 h105 u1 u2 u3 u4)
    have ZGJ:= L4 F 215 223 247 255 ZJn
    have ZHJ:= L3 F 215 217 225 (fun u0 u1 u2 => ZKn h106 u0 u1 u2)
    have ZIJ:= L3 F 215 217 249 (fun u0 u1 u2 => ZLn h106 u0 u1 u2)
    have ZJJ:= L3 F 153 215 217 (fun u0 u1 u2 => ZMn u0 h106 u1 u2)
    have ZKJ:= L4 F 153 215 217 249 ZNn
    have ZLJ:= L3 F 217 225 249 (fun u0 u1 u2 => ZOn h106 u0 u1 u2)
    have ZMJ:= L3 F 153 217 225 (fun u0 u1 u2 => ZPn u0 h106 u1 u2)
    have ZNJ:= L3 F 153 217 249 (fun u0 u1 u2 => ZQn u0 h106 u1 u2)
    have ZOJ:= L5 F 152 214 217 224 248 (fun u0 u1 u2 u3 u4 => ZRn h44 u0 h100 u1 u2 u3 u4)
    have ZPJ:= L3 F 219 221 223 ZSn
    have ZQJ:= L3 F 219 221 251 ZTn
    have ZRJ:= L3 F 219 223 251 ZUn
    have ZSJ:= L5 F 90 219 220 222 250 (fun u0 u1 u2 u3 u4 => ZVn u0 h101 h105 u1 u2 u3 u4)
    have ZTJ:= L3 F 219 221 225 (fun u0 u1 u2 => ZWn h106 u0 u1 u2)
    have ZUJ:= L3 F 205 219 221 (fun u0 u1 u2 => ZXn u0 h106 u1 u2)
    have ZVJ:= L3 F 219 221 253 (fun u0 u1 u2 => ZYn h106 u0 u1 u2)
    have ZWJ:= L3 F 205 221 225 (fun u0 u1 u2 => ZZn u0 h106 u1 u2)
    have ZXJ:= L3 F 221 225 253 (fun u0 u1 u2 => Zao h106 u0 u1 u2)
    have ZYJ:= L3 F 157 221 225 (fun u0 u1 u2 => Zbo u0 h106 u1 u2)
    have ZZJ:= L3 F 93 221 225 (fun u0 u1 u2 => Zco u0 h106 u1 u2)
    have ZaK:= L3 F 205 221 253 (fun u0 u1 u2 => Zdo u0 h106 u1 u2)
    have ZbK:= L3 F 157 205 221 (fun u0 u1 u2 => Zeo u0 u1 h106 u2)
    have ZcK:= L3 F 157 221 253 (fun u0 u1 u2 => Zfo u0 h106 u1 u2)
    have ZdK:= L3 F 93 221 253 (fun u0 u1 u2 => Zgo u0 h106 u1 u2)
    have ZeK:= L7 F 92 156 204 218 221 224 252 Zho
    have ZfK:= L4 F 215 219 223 225 Zio
    have ZgK:= L4 F 207 219 223 225 Zjo
    have ZhK:= L4 F 219 223 225 255 Zko
    have ZiK:= L4 F 207 215 223 225 Zlo
    have ZjK:= L4 F 215 223 225 255 Zmo
    have ZkK:= L4 F 159 215 223 225 Zno
    have ZlK:= L4 F 95 215 223 225 Zoo
    have ZmK:= L4 F 207 223 225 255 Zpo
    have ZnK:= L4 F 159 207 223 225 Zqo
    have ZoK:= L4 F 95 207 223 225 Zro
    have ZpK:= L4 F 159 223 225 255 Zso
    have ZqK:= L4 F 207 215 219 223 Zto
    have ZrK:= L4 F 215 219 223 255 Zuo
    have ZsK:= L4 F 95 215 219 223 Zvo
    have ZtK:= L4 F 207 219 223 255 Zwo
    have ZuK:= L4 F 207 215 223 255 Zxo
    have ZvK:= L4 F 159 207 215 223 Zyo
    have ZwK:= L4 F 159 215 223 255 Zzo
    have ZxK:= L4 F 95 215 223 255 ZAo
    have ZyK:= L4 F 159 207 223 255 ZBo
    have ZzK:= L4 F 95 207 223 255 ZCo
    have ZAK:= L7 F 94 158 206 218 223 224 254 ZDo
    have ZBK:= L7 F 94 158 214 218 223 224 254 ZEo
    have ZCK:= L4 F 209 221 223 225 ZFo
    have ZDK:= L4 F 221 223 225 257 ZGo
    have ZEK:= L4 F 161 221 223 225 ZHo
    have ZFK:= L4 F 97 221 223 225 ZIo
    have ZGK:= L4 F 217 223 225 257 ZJo
    have ZHK:= L4 F 161 217 223 225 ZKo
    have ZIK:= L4 F 97 217 223 225 ZLo
    have ZJK:= L4 F 97 209 221 225 ZMo
    have ZKK:= L4 F 161 221 225 257 ZNo
    have ZLK:= L4 F 97 221 225 257 ZOo
    have ZMK:= L4 F 97 161 221 225 ZPo
    have ZNK:= L7 F 96 160 208 216 220 225 256 ZQo
    have ZOK:= L7 F 96 160 208 216 222 225 256 ZRo
    have ZPK:= L7 F 96 160 208 220 222 225 256 ZSo
    have ZQK:= L7 F 96 160 216 220 222 225 256 ZTo
    have ZRK:= L7 F 96 160 208 216 220 222 225 ZUo
    have ZSK:= L7 F 96 208 216 220 222 225 256 ZVo
    have ZTK:= L7 F 160 208 216 220 222 225 256 ZWo
    have ZUK:= L4 F 169 233 241 249 Zbp
    have ZVK:= L3 F 168 233 248 (fun u0 u1 u2 => Zcp h52 u0 h100 h114 h115 u1 u2)
    have ZWK:= L3 F 168 233 240 (fun u0 u1 u2 => Zdp h52 u0 h100 h114 h115 u1 u2)
    have ZXK:= L3 F 233 240 248 (fun u0 u1 u2 => Zep h52 h100 h114 h115 u0 u1 u2)
    have ZYK:= L4 F 205 237 241 253 Zfp
    have ZZK:= L4 F 173 237 241 253 Zgp
    have ZaL:= L4 F 109 237 241 253 Zhp
    have ZbL:= L4 F 109 205 237 241 Zip
    have ZcL:= L4 F 109 173 237 241 Zjp
    have ZdL:= L4 F 109 173 237 253 Zkp
    have ZeL:= L5 F 108 172 204 237 252 (fun u0 u1 u2 u3 u4 => Zlp u0 u1 u2 h114 h117 u3 u4)
    have ZfL:= L5 F 108 204 237 240 252 (fun u0 u1 u2 u3 u4 => Zmp u0 u1 h114 h117 u2 u3 u4)
    have ZgL:= L4 F 237 241 253 257 Znp
    have ZhL:= L4 F 207 239 241 255 Zop
    have ZiL:= L4 F 175 239 241 255 Zpp
    have ZjL:= L4 F 111 239 241 255 Zqp
    have ZkL:= L4 F 175 207 239 241 Zrp
    have ZlL:= L4 F 111 207 239 241 Zsp
    have ZmL:= L4 F 111 175 239 241 Ztp
    have ZnL:= L4 F 175 207 239 255 Zup
    have ZoL:= L4 F 111 207 239 255 Zvp
    have ZpL:= L4 F 111 175 239 255 Zwp
    have ZqL:= L4 F 111 175 207 239 Zxp
    have ZrL:= L5 F 110 174 206 239 254 (fun u0 u1 u2 u3 u4 => Zyp u0 u1 u2 h115 h117 u3 u4)
    have ZsL:= L5 F 110 174 239 240 254 (fun u0 u1 u2 u3 u4 => Zzp u0 u1 h115 h117 u2 u3 u4)
    have ZtL:= L5 F 110 206 239 240 254 (fun u0 u1 u2 u3 u4 => ZAp u0 u1 h115 h117 u2 u3 u4)
    have ZuL:= L4 F 239 241 255 257 ZBp
    have ZvL:= L4 F 233 237 239 241 ZCp
    have ZwL:= L4 F 233 239 241 257 ZDp
    have ZxL:= L4 F 209 233 239 241 ZEp
    have ZyL:= L4 F 113 233 239 241 ZFp
    have ZzL:= L7 F 112 176 208 232 236 241 256 ZGp
    have ZAL:= L7 F 112 176 208 232 238 241 256 ZHp
    have ZBL:= L7 F 112 176 208 236 238 241 256 ZIp
    have ZCL:= L7 F 112 176 208 232 236 238 241 ZJp
    have ZDL:= L7 F 112 176 232 236 238 241 256 ZKp
    have ZEL:= L7 F 176 208 232 236 238 241 256 ZLp
    have ZFL:= L3 F 245 249 253 (fun u0 u1 u2 => ZMp h106 u0 u1 u2)
    have ZGL:= L3 F 181 245 249 (fun u0 u1 u2 => ZNp u0 h106 u1 u2)
    have ZHL:= L3 F 117 245 249 (fun u0 u1 u2 => ZOp u0 h106 u1 u2)
    have ZIL:= L3 F 181 245 253 (fun u0 u1 u2 => ZPp u0 h106 u1 u2)
    have ZJL:= L3 F 117 245 253 (fun u0 u1 u2 => ZQp u0 h106 u1 u2)
    have ZKL:= L3 F 117 181 245 (fun u0 u1 u2 => ZRp u0 u1 h106 u2)
    have ZLL:= L5 F 116 180 245 248 252 (fun u0 u1 u2 u3 u4 => ZSp u0 u1 h114 h121 u2 u3 u4)
    have ZML:= L4 F 215 247 249 255 ZTp
    have ZNL:= L4 F 183 215 247 249 ZUp
    have ZOL:= L4 F 119 215 247 249 ZVp
    have ZPL:= L4 F 183 215 247 255 ZWp
    have ZQL:= L4 F 119 215 247 255 ZXp
    have ZRL:= L5 F 118 182 214 247 254 (fun u0 u1 u2 u3 u4 => ZYp u0 u1 u2 h115 h121 u3 u4)
    have ZSL:= L5 F 118 182 214 247 248 (fun u0 u1 u2 u3 u4 => ZZp u0 u1 u2 h115 h121 u3 u4)
    have ZTL:= L5 F 118 182 247 248 254 (fun u0 u1 u2 u3 u4 => Zaq u0 u1 h115 h121 u2 u3 u4)
    have ZUL:= L4 F 245 247 249 257 Zbq
    have ZVL:= L4 F 233 245 247 249 Zcq
    have ZWL:= L4 F 185 245 247 249 Zdq
    have ZXL:= L4 F 121 245 247 249 Zeq
    have ZYL:= L4 F 233 247 249 257 Zfq
    have ZZL:= L4 F 121 247 249 257 Zgq
    have ZaM:= L4 F 121 233 247 249 Zhq
    have ZbM:= L4 F 121 185 247 249 Ziq
    have ZcM:= L4 F 233 245 249 257 Zjq
    have ZdM:= L4 F 121 245 249 257 Zkq
    have ZeM:= L4 F 185 233 245 249 Zlq
    have ZfM:= L4 F 121 233 245 249 Zmq
    have ZgM:= L4 F 121 185 245 249 Znq
    have ZhM:= L4 F 185 217 233 249 Zoq
    have ZiM:= L7 F 120 184 216 232 244 249 256 Zpq
    have ZjM:= L7 F 120 184 216 232 246 249 256 Zqq
    have ZkM:= L7 F 120 184 216 244 246 249 256 Zrq
    have ZlM:= L7 F 120 184 232 244 246 249 256 Zsq
    have ZmM:= L7 F 120 216 232 244 246 249 256 Ztq
    have ZnM:= L7 F 184 216 232 244 246 249 256 Zuq
    have ZoM:= L4 F 219 251 253 255 Zvq
    have ZpM:= L4 F 187 251 253 255 Zwq
    have ZqM:= L4 F 123 219 251 253 Zxq
    have ZrM:= L4 F 123 187 251 255 Zyq
    have ZsM:= L5 F 122 186 218 251 254 (fun u0 u1 u2 u3 u4 => Zzq u0 u1 u2 h117 h121 u3 u4)
    have ZtM:= L5 F 122 186 218 251 252 (fun u0 u1 u2 u3 u4 => ZAq u0 u1 u2 h117 h121 u3 u4)
    have ZuM:= L4 F 245 251 253 257 ZBq
    have ZvM:= L4 F 189 245 251 253 ZCq
    have ZwM:= L4 F 189 237 251 253 ZDq
    have ZxM:= L4 F 189 221 251 253 ZEq
    have ZyM:= L4 F 189 237 245 253 ZFq
    have ZzM:= L4 F 125 237 245 253 ZGq
    have ZAM:= L4 F 125 221 245 253 ZHq
    have ZBM:= L4 F 125 189 245 253 ZIq
    have ZCM:= L4 F 189 221 237 253 ZJq
    have ZDM:= L7 F 124 188 220 236 244 253 256 ZKq
    have ZEM:= L7 F 124 188 220 236 250 253 256 ZLq
    have ZFM:= L7 F 124 188 220 244 250 253 256 ZMq
    have ZGM:= L7 F 124 188 236 244 250 253 256 ZNq
    have ZHM:= L4 F 239 247 251 255 ZOq
    have ZIM:= L4 F 223 247 251 255 ZPq
    have ZJM:= L4 F 191 247 251 255 ZQq
    have ZKM:= L4 F 127 247 251 255 ZRq
    have ZLM:= L4 F 191 239 251 255 ZSq
    have ZMM:= L4 F 191 223 251 255 ZTq
    have ZNM:= L4 F 191 239 247 255 ZUq
    have ZOM:= L4 F 127 239 247 255 ZVq
    have ZPM:= L4 F 191 223 247 255 ZWq
    have ZQM:= L4 F 191 223 239 255 ZXq
    have ZRM:= L4 F 127 223 239 255 ZYq
    have ZSM:= L7 F 126 190 222 238 246 255 256 ZZq
    have ZTM:= L7 F 126 190 222 238 250 255 256 Zar
    have ZUM:= L7 F 126 190 222 246 250 255 256 Zbr
    have ZVM:= L7 F 126 190 238 246 250 255 256 Zcr
    have ZWM:= L7 F 126 222 238 246 250 255 256 Zdr
    have ZXM:= L4 F 249 253 255 257 Zer
    have ZYM:= L4 F 241 253 255 257 Zfr
    have ZZM:= L4 F 225 253 255 257 Zgr
    have ZaN:= L4 F 193 253 255 257 Zhr
    have ZbN:= L4 F 241 249 255 257 Zir
    have ZcN:= L4 F 225 249 255 257 Zjr
    have ZdN:= L4 F 193 249 255 257 Zkr
    have ZeN:= L4 F 225 241 255 257 Zlr
    have ZfN:= L4 F 193 241 255 257 Zmr
    have ZgN:= L4 F 193 225 255 257 Znr
    have ZhN:= L4 F 241 249 253 257 Zor
    have ZiN:= L4 F 193 249 253 257 Zpr
    have ZjN:= L4 F 129 249 253 257 Zqr
    have ZkN:= L4 F 225 241 253 257 Zrr
    have ZlN:= L4 F 193 241 253 257 Zsr
    have ZmN:= L4 F 129 241 253 257 Ztr
    have ZnN:= L4 F 193 225 253 257 Zur
    have ZoN:= L4 F 225 241 249 257 Zvr
    have ZpN:= L4 F 193 241 249 257 Zwr
    have ZqN:= L4 F 129 241 249 257 Zxr
    have ZrN:= L4 F 193 225 249 257 Zyr
    have ZsN:= L4 F 129 225 249 257 Zzr
    have ZtN:= L4 F 129 193 249 257 ZAr
    have ZuN:= L4 F 193 225 241 257 ZBr
    have ZvN:= L4 F 129 193 241 257 ZCr
    have ZwN:= L7 F 128 224 240 248 252 254 257 ZDr
    have ZxN:= (show Holds F (2^404 ||| (2^406 ||| (2^408 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^460 ||| (2^462 ||| (2^470 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 408 (fun u2 => grow (f:=F) 422 (fun u3 => grow (f:=F) 424 (fun u4 => grow (f:=F) 426 (fun u5 => grow (f:=F) 428 (fun u6 => grow (f:=F) 430 (fun u7 => grow (f:=F) 434 (fun u8 => grow (f:=F) 436 (fun u9 => grow (f:=F) 438 (fun u10 => grow (f:=F) 440 (fun u11 => grow (f:=F) 444 (fun u12 => grow (f:=F) 446 (fun u13 => grow (f:=F) 448 (fun u14 => grow (f:=F) 460 (fun u15 => grow (f:=F) 462 (fun u16 => grow (f:=F) 470 (fun u17 => grow (f:=F) 476 (fun u18 => grow (f:=F) 478 (fun u19 => grow (f:=F) 480 (fun u20 => grow (f:=F) 492 (fun u21 => grow (f:=F) 494 (fun u22 => grow (f:=F) 496 (fun u23 => grow (f:=F) 500 (fun u24 => grow (f:=F) 502 (fun u25 => grow (f:=F) 504 (fun u26 => grow (f:=F) 506 (fun u27 => grow (f:=F) 508 (fun u28 => grow (f:=F) 510 (fun u29 => grow (f:=F) 512 (fun u30 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 => ZEr u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 h226 h227 h228 h229 u15 u16 h233 h234 u17 h236 u18 u19 u20 h244 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30)))))))))))))))))))))))))))))))))
    have ZyN:= (show Holds F (2^404 ||| (2^406 ||| (2^408 ||| (2^420 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^460 ||| (2^462 ||| (2^470 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 408 (fun u2 => grow (f:=F) 420 (fun u3 => grow (f:=F) 424 (fun u4 => grow (f:=F) 426 (fun u5 => grow (f:=F) 428 (fun u6 => grow (f:=F) 430 (fun u7 => grow (f:=F) 434 (fun u8 => grow (f:=F) 436 (fun u9 => grow (f:=F) 438 (fun u10 => grow (f:=F) 440 (fun u11 => grow (f:=F) 444 (fun u12 => grow (f:=F) 446 (fun u13 => grow (f:=F) 448 (fun u14 => grow (f:=F) 460 (fun u15 => grow (f:=F) 462 (fun u16 => grow (f:=F) 470 (fun u17 => grow (f:=F) 476 (fun u18 => grow (f:=F) 478 (fun u19 => grow (f:=F) 480 (fun u20 => grow (f:=F) 492 (fun u21 => grow (f:=F) 494 (fun u22 => grow (f:=F) 496 (fun u23 => grow (f:=F) 500 (fun u24 => grow (f:=F) 502 (fun u25 => grow (f:=F) 504 (fun u26 => grow (f:=F) 506 (fun u27 => grow (f:=F) 508 (fun u28 => grow (f:=F) 510 (fun u29 => grow (f:=F) 512 (fun u30 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 => ZFr u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 h226 h227 h228 h229 u15 u16 h233 h234 u17 h236 u18 u19 u20 h244 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30)))))))))))))))))))))))))))))))))
    have ZzN:= (show Holds F (2^404 ||| (2^406 ||| (2^408 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^460 ||| (2^462 ||| (2^470 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 408 (fun u2 => grow (f:=F) 420 (fun u3 => grow (f:=F) 422 (fun u4 => grow (f:=F) 424 (fun u5 => grow (f:=F) 426 (fun u6 => grow (f:=F) 430 (fun u7 => grow (f:=F) 434 (fun u8 => grow (f:=F) 436 (fun u9 => grow (f:=F) 438 (fun u10 => grow (f:=F) 440 (fun u11 => grow (f:=F) 444 (fun u12 => grow (f:=F) 446 (fun u13 => grow (f:=F) 448 (fun u14 => grow (f:=F) 460 (fun u15 => grow (f:=F) 462 (fun u16 => grow (f:=F) 470 (fun u17 => grow (f:=F) 476 (fun u18 => grow (f:=F) 478 (fun u19 => grow (f:=F) 480 (fun u20 => grow (f:=F) 492 (fun u21 => grow (f:=F) 494 (fun u22 => grow (f:=F) 496 (fun u23 => grow (f:=F) 500 (fun u24 => grow (f:=F) 502 (fun u25 => grow (f:=F) 504 (fun u26 => grow (f:=F) 506 (fun u27 => grow (f:=F) 508 (fun u28 => grow (f:=F) 510 (fun u29 => grow (f:=F) 512 (fun u30 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 => ZGr u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 h226 h227 h228 h229 u15 u16 h233 h234 u17 h236 u18 u19 u20 h244 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30)))))))))))))))))))))))))))))))))
    have ZAN:= (show Holds F (2^404 ||| (2^406 ||| (2^408 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^460 ||| (2^462 ||| (2^470 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0))))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 408 (fun u2 => grow (f:=F) 420 (fun u3 => grow (f:=F) 422 (fun u4 => grow (f:=F) 424 (fun u5 => grow (f:=F) 426 (fun u6 => grow (f:=F) 428 (fun u7 => grow (f:=F) 430 (fun u8 => grow (f:=F) 434 (fun u9 => grow (f:=F) 436 (fun u10 => grow (f:=F) 438 (fun u11 => grow (f:=F) 440 (fun u12 => grow (f:=F) 444 (fun u13 => grow (f:=F) 446 (fun u14 => grow (f:=F) 448 (fun u15 => grow (f:=F) 460 (fun u16 => grow (f:=F) 462 (fun u17 => grow (f:=F) 470 (fun u18 => grow (f:=F) 476 (fun u19 => grow (f:=F) 478 (fun u20 => grow (f:=F) 480 (fun u21 => grow (f:=F) 492 (fun u22 => grow (f:=F) 494 (fun u23 => grow (f:=F) 496 (fun u24 => grow (f:=F) 500 (fun u25 => grow (f:=F) 502 (fun u26 => grow (f:=F) 504 (fun u27 => grow (f:=F) 506 (fun u28 => grow (f:=F) 508 (fun u29 => grow (f:=F) 510 (fun u30 => grow (f:=F) 512 (fun u31 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 => ZHr u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 h226 h227 h229 u16 u17 h233 h234 u18 h236 u19 u20 u21 h244 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31))))))))))))))))))))))))))))))))))
    have ZBN:= (show Holds F (2^404 ||| (2^406 ||| (2^408 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^460 ||| (2^470 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 408 (fun u2 => grow (f:=F) 420 (fun u3 => grow (f:=F) 422 (fun u4 => grow (f:=F) 424 (fun u5 => grow (f:=F) 426 (fun u6 => grow (f:=F) 428 (fun u7 => grow (f:=F) 430 (fun u8 => grow (f:=F) 434 (fun u9 => grow (f:=F) 436 (fun u10 => grow (f:=F) 438 (fun u11 => grow (f:=F) 440 (fun u12 => grow (f:=F) 444 (fun u13 => grow (f:=F) 446 (fun u14 => grow (f:=F) 448 (fun u15 => grow (f:=F) 460 (fun u16 => grow (f:=F) 470 (fun u17 => grow (f:=F) 476 (fun u18 => grow (f:=F) 478 (fun u19 => grow (f:=F) 480 (fun u20 => grow (f:=F) 492 (fun u21 => grow (f:=F) 494 (fun u22 => grow (f:=F) 496 (fun u23 => grow (f:=F) 500 (fun u24 => grow (f:=F) 502 (fun u25 => grow (f:=F) 504 (fun u26 => grow (f:=F) 506 (fun u27 => grow (f:=F) 508 (fun u28 => grow (f:=F) 510 (fun u29 => grow (f:=F) 512 (fun u30 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 => ZIr u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 h226 h227 h228 h229 u16 h233 h234 u17 h236 u18 u19 u20 h244 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30)))))))))))))))))))))))))))))))))
    have ZCN:= (show Holds F (2^404 ||| (2^406 ||| (2^408 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^460 ||| (2^462 ||| (2^470 ||| (2^478 ||| (2^480 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 408 (fun u2 => grow (f:=F) 420 (fun u3 => grow (f:=F) 422 (fun u4 => grow (f:=F) 424 (fun u5 => grow (f:=F) 426 (fun u6 => grow (f:=F) 428 (fun u7 => grow (f:=F) 430 (fun u8 => grow (f:=F) 434 (fun u9 => grow (f:=F) 436 (fun u10 => grow (f:=F) 438 (fun u11 => grow (f:=F) 440 (fun u12 => grow (f:=F) 444 (fun u13 => grow (f:=F) 446 (fun u14 => grow (f:=F) 448 (fun u15 => grow (f:=F) 460 (fun u16 => grow (f:=F) 462 (fun u17 => grow (f:=F) 470 (fun u18 => grow (f:=F) 478 (fun u19 => grow (f:=F) 480 (fun u20 => grow (f:=F) 492 (fun u21 => grow (f:=F) 494 (fun u22 => grow (f:=F) 496 (fun u23 => grow (f:=F) 500 (fun u24 => grow (f:=F) 502 (fun u25 => grow (f:=F) 504 (fun u26 => grow (f:=F) 506 (fun u27 => grow (f:=F) 508 (fun u28 => grow (f:=F) 510 (fun u29 => grow (f:=F) 512 (fun u30 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 => ZJr u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 h226 h227 h228 h229 u16 u17 h233 h234 u18 h236 u19 u20 h244 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30)))))))))))))))))))))))))))))))))
    have ZDN:= (show Holds F (2^404 ||| (2^406 ||| (2^408 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^460 ||| (2^462 ||| (2^470 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0))))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 408 (fun u2 => grow (f:=F) 420 (fun u3 => grow (f:=F) 422 (fun u4 => grow (f:=F) 424 (fun u5 => grow (f:=F) 426 (fun u6 => grow (f:=F) 428 (fun u7 => grow (f:=F) 430 (fun u8 => grow (f:=F) 434 (fun u9 => grow (f:=F) 436 (fun u10 => grow (f:=F) 438 (fun u11 => grow (f:=F) 440 (fun u12 => grow (f:=F) 444 (fun u13 => grow (f:=F) 446 (fun u14 => grow (f:=F) 448 (fun u15 => grow (f:=F) 460 (fun u16 => grow (f:=F) 462 (fun u17 => grow (f:=F) 470 (fun u18 => grow (f:=F) 476 (fun u19 => grow (f:=F) 478 (fun u20 => grow (f:=F) 480 (fun u21 => grow (f:=F) 492 (fun u22 => grow (f:=F) 494 (fun u23 => grow (f:=F) 496 (fun u24 => grow (f:=F) 500 (fun u25 => grow (f:=F) 502 (fun u26 => grow (f:=F) 504 (fun u27 => grow (f:=F) 506 (fun u28 => grow (f:=F) 508 (fun u29 => grow (f:=F) 510 (fun u30 => grow (f:=F) 512 (fun u31 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 => ZKr u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 h226 h227 h228 h229 u16 u17 h233 h234 u18 h236 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31))))))))))))))))))))))))))))))))))
    have ZEN:= (show Holds F (2^404 ||| (2^406 ||| (2^408 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^460 ||| (2^462 ||| (2^470 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^492 ||| (2^496 ||| (2^500 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 408 (fun u2 => grow (f:=F) 420 (fun u3 => grow (f:=F) 422 (fun u4 => grow (f:=F) 424 (fun u5 => grow (f:=F) 426 (fun u6 => grow (f:=F) 428 (fun u7 => grow (f:=F) 430 (fun u8 => grow (f:=F) 434 (fun u9 => grow (f:=F) 436 (fun u10 => grow (f:=F) 438 (fun u11 => grow (f:=F) 440 (fun u12 => grow (f:=F) 444 (fun u13 => grow (f:=F) 446 (fun u14 => grow (f:=F) 448 (fun u15 => grow (f:=F) 460 (fun u16 => grow (f:=F) 462 (fun u17 => grow (f:=F) 470 (fun u18 => grow (f:=F) 476 (fun u19 => grow (f:=F) 478 (fun u20 => grow (f:=F) 480 (fun u21 => grow (f:=F) 492 (fun u22 => grow (f:=F) 496 (fun u23 => grow (f:=F) 500 (fun u24 => grow (f:=F) 502 (fun u25 => grow (f:=F) 504 (fun u26 => grow (f:=F) 506 (fun u27 => grow (f:=F) 508 (fun u28 => grow (f:=F) 510 (fun u29 => grow (f:=F) 512 (fun u30 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 => ZLr u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 h226 h227 h228 h229 u16 u17 h233 h234 u18 h236 u19 u20 u21 h244 u22 u23 u24 u25 u26 u27 u28 u29 u30) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30)))))))))))))))))))))))))))))))))
    have ZFN:= (show Holds F (2^404 ||| (2^406 ||| (2^408 ||| (2^420 ||| (2^422 ||| (2^424 ||| (2^426 ||| (2^428 ||| (2^430 ||| (2^434 ||| (2^436 ||| (2^438 ||| (2^440 ||| (2^444 ||| (2^446 ||| (2^448 ||| (2^460 ||| (2^462 ||| (2^470 ||| (2^476 ||| (2^478 ||| (2^480 ||| (2^492 ||| (2^494 ||| (2^496 ||| (2^502 ||| (2^504 ||| (2^506 ||| (2^508 ||| (2^510 ||| (2^512 ||| (0)))))))))))))))))))))))))))))))) from grow (f:=F) 404 (fun u0 => grow (f:=F) 406 (fun u1 => grow (f:=F) 408 (fun u2 => grow (f:=F) 420 (fun u3 => grow (f:=F) 422 (fun u4 => grow (f:=F) 424 (fun u5 => grow (f:=F) 426 (fun u6 => grow (f:=F) 428 (fun u7 => grow (f:=F) 430 (fun u8 => grow (f:=F) 434 (fun u9 => grow (f:=F) 436 (fun u10 => grow (f:=F) 438 (fun u11 => grow (f:=F) 440 (fun u12 => grow (f:=F) 444 (fun u13 => grow (f:=F) 446 (fun u14 => grow (f:=F) 448 (fun u15 => grow (f:=F) 460 (fun u16 => grow (f:=F) 462 (fun u17 => grow (f:=F) 470 (fun u18 => grow (f:=F) 476 (fun u19 => grow (f:=F) 478 (fun u20 => grow (f:=F) 480 (fun u21 => grow (f:=F) 492 (fun u22 => grow (f:=F) 494 (fun u23 => grow (f:=F) 496 (fun u24 => grow (f:=F) 502 (fun u25 => grow (f:=F) 504 (fun u26 => grow (f:=F) 506 (fun u27 => grow (f:=F) 508 (fun u28 => grow (f:=F) 510 (fun u29 => grow (f:=F) 512 (fun u30 => False.elim ((fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 => ZMr u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 h226 h227 h228 h229 u16 u17 h233 h234 u18 h236 u19 u20 u21 h244 u22 u23 u24 u25 u26 u27 u28 u29 u30) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30)))))))))))))))))))))))))))))))))
    have ZGN:= L2 F 20 405 ZNr
    have ZHN:= L2 F 148 405 ZOr
    have ZIN:= L2 F 22 407 ZPr
    have ZJN:= L2 F 150 407 ZQr
    have ZKN:= L2 F 24 409 ZRr
    have ZLN:= L2 F 152 409 ZSr
    have ZMN:= L2 F 36 421 ZTr
    have ZNN:= L2 F 164 421 ZUr
    have ZON:= L2 F 38 423 ZVr
    have ZPN:= L2 F 166 423 ZWr
    have ZQN:= L2 F 40 425 ZXr
    have ZRN:= L2 F 168 425 ZYr
    have ZSN:= L2 F 42 427 ZZr
    have ZTN:= L2 F 170 427 Zas
    have ZUN:= L2 F 44 429 Zbs
    have ZVN:= L2 F 172 429 Zcs
    have ZWN:= L2 F 46 431 Zds
    have ZXN:= L2 F 174 431 Zes
    have ZYN:= L2 F 50 435 Zfs
    have ZZN:= L2 F 178 435 Zgs
    have ZaO:= L2 F 180 437 Zhs
    have ZbO:= L2 F 182 439 Zis
    have ZcO:= L2 F 56 441 Zjs
    have ZdO:= L2 F 184 441 Zks
    have ZeO:= L2 F 60 445 Zls
    have ZfO:= L2 F 188 445 Zms
    have ZgO:= L2 F 62 447 Zns
    have ZhO:= L2 F 190 447 Zos
    have ZiO:= L2 F 64 449 Zps
    have ZjO:= L2 F 204 461 Zus
    have ZkO:= L2 F 78 463 Zvs
    have ZlO:= L2 F 206 463 Zws
    have ZmO:= L2 F 86 471 Zzs
    have ZnO:= L2 F 214 471 ZAs
    have ZoO:= L2 F 92 477 ZCs
    have ZpO:= L2 F 220 477 ZDs
    have ZqO:= L2 F 94 479 ZEs
    have ZrO:= L2 F 222 479 ZFs
    have ZsO:= L2 F 96 481 ZGs
    have ZtO:= L2 F 224 481 ZHs
    have ZuO:= L2 F 108 493 ZJs
    have ZvO:= L2 F 236 493 ZKs
    have ZwO:= L2 F 110 495 ZLs
    have ZxO:= L2 F 238 495 ZMs
    have ZyO:= L2 F 112 497 ZNs
    have ZzO:= L2 F 240 497 ZOs
    have ZAO:= L2 F 116 501 ZPs
    have ZBO:= L2 F 244 501 ZQs
    have ZCO:= L2 F 118 503 ZRs
    have ZDO:= L2 F 246 503 ZSs
    have ZEO:= L2 F 120 505 ZTs
    have ZFO:= L2 F 248 505 ZUs
    have ZGO:= L2 F 122 507 ZVs
    have ZHO:= L2 F 250 507 ZWs
    have ZIO:= L2 F 124 509 ZXs
    have ZJO:= L2 F 252 509 ZYs
    have ZKO:= L2 F 126 511 ZZs
    have ZLO:= L2 F 254 511 Zat
    have ZMO:= L2 F 128 513 Zbt
    have ZNO:= L2 F 256 513 Zct
    have ZOO:= L6 F 23 87 121 151 215 249 Zdt
    have ZPO:= L6 F 25 37 65 153 165 193 Zet
    have ZQO:= L6 F 25 39 65 153 167 193 Zft
    have ZRO:= L5 F 25 41 153 169 183 (fun u0 u1 u2 u3 u4 => Zgt u0 u1 h27 u2 u3 u4)
    have ZSO:= L6 F 25 41 97 153 169 225 Zht
    have ZTO:= L6 F 25 41 121 153 169 249 Zit
    have ZUO:= L6 F 25 41 125 153 169 253 Zjt
    have ZVO:= L6 F 25 51 87 153 179 215 Zkt
    have ZWO:= L5 F 25 87 153 183 215 (fun u0 u1 u2 u3 u4 => Zlt u0 h27 u1 u2 u3 u4)
    have ZXO:= L5 F 25 97 153 183 225 (fun u0 u1 u2 u3 u4 => Zmt u0 h27 u1 u2 u3 u4)
    have ZYO:= L5 F 25 121 153 183 249 (fun u0 u1 u2 u3 u4 => Znt u0 h27 u1 u2 u3 u4)
    have ZZO:= L6 F 25 61 65 153 189 193 Zot
    have ZaP:= L6 F 25 61 87 153 189 215 Zpt
    have ZbP:= L6 F 25 65 87 153 193 215 Zqt
    have ZcP:= L6 F 25 65 97 153 193 225 Zrt
    have ZdP:= L6 F 25 65 111 153 193 239 Zst
    have ZeP:= L6 F 25 65 121 153 193 249 Ztt
    have ZfP:= L5 F 25 121 153 205 249 (fun u0 u1 u2 u3 u4 => Zut u0 h38 u1 u2 u3 u4)
    have ZgP:= L6 F 25 79 87 153 207 215 Zvt
    have ZhP:= L6 F 25 79 121 153 207 249 Zwt
    have ZiP:= L6 F 25 87 95 153 215 223 Zxt
    have ZjP:= L6 F 25 87 97 153 215 225 Zyt
    have ZkP:= L6 F 25 87 111 153 215 239 Zzt
    have ZlP:= L6 F 25 87 113 153 215 241 ZAt
    have ZmP:= L6 F 25 87 121 153 215 249 ZBt
    have ZnP:= L6 F 25 87 123 153 215 251 ZCt
    have ZoP:= L6 F 25 95 121 153 223 249 ZDt
    have ZpP:= L6 F 25 97 109 153 225 237 ZEt
    have ZqP:= L6 F 25 97 113 153 225 241 ZFt
    have ZrP:= L6 F 25 97 121 153 225 249 ZGt
    have ZsP:= L6 F 25 97 123 153 225 251 ZHt
    have ZtP:= L6 F 25 97 125 153 225 253 ZIt
    have ZuP:= L6 F 25 97 127 153 225 255 ZJt
    have ZvP:= L6 F 25 109 121 153 237 249 ZKt
    have ZwP:= L6 F 25 111 121 153 239 249 ZLt
    have ZxP:= L6 F 25 113 121 153 241 249 ZMt
    have ZyP:= L6 F 37 65 97 165 193 225 ZNt
    have ZzP:= L6 F 39 65 113 167 193 241 ZOt
    have ZAP:= L6 F 41 65 97 169 193 225 ZPt
    have ZBP:= L6 F 41 65 121 169 193 249 ZQt
    have ZCP:= L6 F 41 87 121 169 215 249 ZRt
    have ZDP:= L6 F 43 65 123 171 193 251 ZSt
    have ZEP:= L5 F 65 87 183 193 215 (fun u0 u1 u2 u3 u4 => ZTt h27 u0 u1 u2 u3 u4)
    have ZFP:= L5 F 65 97 183 193 225 (fun u0 u1 u2 u3 u4 => ZUt h27 u0 u1 u2 u3 u4)
    have ZGP:= L5 F 65 113 183 193 241 (fun u0 u1 u2 u3 u4 => ZVt h27 u0 u1 u2 u3 u4)
    have ZHP:= L5 F 65 121 183 193 249 (fun u0 u1 u2 u3 u4 => ZWt h27 u0 u1 u2 u3 u4)
    have ZIP:= L5 F 87 97 183 215 225 (fun u0 u1 u2 u3 u4 => ZXt h27 u0 u1 u2 u3 u4)
    have ZJP:= L5 F 87 121 183 215 249 (fun u0 u1 u2 u3 u4 => ZYt h27 u0 u1 u2 u3 u4)
    have ZKP:= L5 F 97 113 183 225 241 (fun u0 u1 u2 u3 u4 => ZZt h27 u0 u1 u2 u3 u4)
    have ZLP:= L5 F 97 121 183 225 249 (fun u0 u1 u2 u3 u4 => Zau h27 u0 u1 u2 u3 u4)
    have ZMP:= L6 F 63 97 113 191 225 241 Zbu
    have ZNP:= L5 F 65 97 193 205 225 (fun u0 u1 u2 u3 u4 => Zcu u0 h38 u1 u2 u3 u4)
    have ZOP:= L6 F 65 87 97 193 215 225 Zdu
    have ZPP:= L6 F 65 87 121 193 215 249 Zeu
    have ZQP:= L6 F 65 97 113 193 225 241 Zfu
    have ZRP:= L6 F 65 97 121 193 225 249 Zgu
    have ZSP:= L6 F 65 97 123 193 225 251 Zhu
    have ZTP:= L6 F 65 97 127 193 225 255 Ziu
    have ZUP:= L6 F 65 111 113 193 239 241 Zju
    have ZVP:= L6 F 65 111 121 193 239 249 Zku
    have ZWP:= L6 F 65 113 121 193 241 249 Zlu
    have ZXP:= L6 F 65 119 121 193 247 249 Zmu
    have ZYP:= L5 F 97 113 205 225 241 (fun u0 u1 u2 u3 u4 => Znu h38 u0 u1 u2 u3 u4)
    have ZZP:= L6 F 79 109 113 207 237 241 Zou
    have ZaQ:= L6 F 87 97 121 215 225 249 Zpu
    have ZbQ:= L6 F 87 97 123 215 225 251 Zqu
    have ZcQ:= L6 F 87 121 123 215 249 251 Zru
    have ZdQ:= L6 F 97 113 119 225 241 247 Zsu
    have ZeQ:= L6 F 97 113 121 225 241 249 Ztu
    have ZfQ:= L2 F 24 152 (fun u0 u1 => Zyu u0 u1 h97)
    have ZgQ:= L2 F 40 168 (fun u0 u1 => ZBu u0 u1 h97)
    have ZhQ:= L2 F 44 172 (fun u0 u1 => ZCu u0 u1 h97)
    have ZiQ:= L4 F 44 112 172 240 ZDu
    have ZjQ:= L2 F 46 174 (fun u0 u1 => ZEu u0 u1 h97)
    have ZkQ:= L2 F 52 180 (fun u0 u1 => ZFu u0 u1 h97)
    have ZlQ:= L2 F 64 192 (fun u0 u1 => ZGu u0 u1 h97)
    have ZmQ:= L2 F 78 206 (fun u0 u1 => ZIu u0 h97 u1)
    have ZnQ:= L2 F 86 214 (fun u0 u1 => ZKu u0 h97 u1)
    have ZoQ:= L2 F 96 224 (fun u0 u1 => ZLu u0 h97 u1)
    have ZpQ:= L2 F 112 240 (fun u0 u1 => ZMu u0 h97 u1)
    have ZqQ:= L2 F 120 248 (fun u0 u1 => ZNu u0 h97 u1)
    have ZrQ:= L2 F 124 252 (fun u0 u1 => ZOu u0 h97 u1)
    have Zaa:= L2 F 126 254 (fun u0 u1 => ZPu u0 h97 u1)
    have ZsQ:= L2 F 6 518 (fun u0 u1 => ZSu u0 h67 u1)
    have ZtQ:= L2 F 519 1344 (fun u0 u1 => ZTu u0 h661 u1)
    have ZuQ:= L2 F 1345 1366 (fun u0 u1 => ZVu h261 u0 u1)
    have ZvQ:= L2 F 1367 1386 ZWu
    have ZwQ:= L2 F 1387 1408 (fun u0 u1 => ZYu h265 u0 u1)
    have ZxQ:= L2 F 1409 1428 ZZu
    have ZyQ:= L3 F 28 156 540 Zav
    have ZzQ:= L2 F 1429 1448 Zbv
    have ZAQ:= L3 F 541 1429 1450 Zcv
    have ZBQ:= L3 F 30 158 542 Zdv
    have ZCQ:= L2 F 1451 1470 Zev
    have ZDQ:= L3 F 543 1449 1470 Zfv
    have ZEQ:= L3 F 543 1451 1472 Zgv
    have ZFQ:= L2 F 1471 1492 (fun u0 u1 => Ziv h273 u0 u1)
    have ZGQ:= L2 F 1473 1494 (fun u0 u1 => Zjv h273 u0 u1)
    have ZHQ:= L2 F 1493 1512 Zkv
    have ZIQ:= L2 F 1495 1514 Zlv
    have ZJQ:= L2 F 1513 1532 Zmv
    have ZKQ:= L2 F 1515 1534 Znv
    have ZLQ:= L2 F 1533 1552 Zov
    have ZMQ:= L2 F 1535 1554 Zpv
    have ZNQ:= L2 F 1553 1572 Zqv
    have ZOQ:= L2 F 1555 1574 Zrv
    have ZPQ:= L2 F 1573 1592 Zsv
    have ZQQ:= L2 F 1575 1594 Ztv
    have ZRQ:= L3 F 58 186 570 Zuv
    have ZSQ:= L2 F 1593 1612 Zvv
    have ZTQ:= L2 F 1595 1614 Zwv
    have ZUQ:= L3 F 571 1593 1614 Zxv
    have ZVQ:= L2 F 1613 1632 Zyv
    have ZWQ:= L2 F 1615 1634 Zzv
    have ZXQ:= L2 F 1633 1652 ZAv
    have ZYQ:= L2 F 1635 1654 ZBv
    have ZZQ:= L2 F 1653 1672 ZCv
    have ZaR:= L2 F 1655 1674 ZDv
    have ZbR:= L2 F 1673 1692 ZEv
    have ZcR:= L2 F 1675 1694 ZFv
    have ZdR:= L2 F 1693 1712 ZGv
    have ZeR:= L2 F 1695 1714 ZHv
    have ZfR:= L2 F 1713 1732 ZIv
    have ZgR:= L2 F 1715 1734 ZJv
    have ZhR:= L2 F 1733 1752 ZKv
    have ZiR:= L2 F 1735 1754 ZLv
    have ZjR:= L3 F 90 218 602 ZMv
    have ZkR:= L2 F 1755 1774 ZNv
    have ZlR:= L3 F 603 1753 1774 ZOv
    have ZmR:= L2 F 1775 1794 ZPv
    have ZnR:= L2 F 1795 1814 ZRv
    have ZoR:= L2 F 1795 1816 (fun u0 u1 => ZSv h306 u0 u1)
    have ZpR:= L2 F 102 614 (fun u0 u1 => ZTv u0 h115 u1)
    have ZqR:= L2 F 1817 1836 ZUv
    have ZrR:= L3 F 615 1815 1836 ZVv
    have ZsR:= L3 F 615 1817 1838 ZWv
    have ZtR:= L2 F 106 618 (fun u0 u1 => ZXv u0 h117 u1)
    have ZuR:= L2 F 1839 1858 ZYv
    have ZvR:= L3 F 619 1837 1858 ZZv
    have ZwR:= L2 F 619 1839 (fun u0 u1 => Zaw u0 u1 h930)
    have ZxR:= L2 F 1859 1878 Zbw
    have ZyR:= L2 F 114 626 (fun u0 u1 => Zdw u0 h121 u1)
    have ZzR:= L2 F 627 1879 (fun u0 u1 => Zfw u0 u1 h950)
    have ZAR:= R ZfB Zlx 16
    have ZBR:= R ZTC ZCC 58
    have ZCR:= R ZBR Ziz 28
    have ZDR:= R Zlw ZzB 129
    have ZER:= R ZCx ZUK 84
    have ZFR:= R (R ZFx Znx 18) Zsx 19
    have ZGR:= R ZZC ZCC 58
    have ZHR:= R ZGR ZKC 59
    have ZIR:= R ZQD ZaE 191
    have ZJR:= R ZhB ZIR 176
    have ZKR:= R ZjC ZTB 55
    have ZLR:= R ZJF ZkK 79
    have ZMR:= R (R ZAL ZUK 116) ZoN 128
    have ZNR:= R (R (R ZzF ZLH 92) ZDE 68) ZiF 75
    have ZOR:= R ZNK ZXJ 110
    have ZPR:= R ZCx Zsx 19
    have ZQR:= R ZnJ (R ZoJ ZgF 122) 74
    have ZRR:= R Zww Zmw 6
    have ZSR:= R ZyD ZKA 46
    have ZTR:= R ZyB ZzB 177
    have ZUR:= R ZAL (R ZCL ZgL 118) 128
    have ZVR:= R ZiI ZWw 29
    have ZWR:= R (R ZyF ZPH 92) ZaF 74
    have ZXR:= R (R ZrG ZUK 116) ZhH 88
    have ZYR:= R (R ZnQ ZHw 43) ZjF 107
    have ZZR:= R (R ZOI ZnN 128) ZeG 80
    have ZaS:= R (R ZOI ZlN 128) ZiH 88
    have ZbS:= R (R ZvG ZfG 82) ZdH 88
    have ZcS:= R (R ZjQ ZjG 87) Zwx 23
    have ZdS:= R ZUC ZkD 188
    have ZeS:= R (R ZzL ZvE 56) ZmN 128
    have ZfS:= R ZQD ZbE 191
    have ZgS:= R ZOR ZnN 128
    have ZhS:= R (R (R ZBF (R ZzF ZfF 108) 74) ZcG 80) ZUH 92
    have ZiS:= R ZZR ZpI 94
    have ZjS:= R ZeB ZkD 176
    have ZkS:= R ZOI (R ZTI ZNI 95) 128
    have ZlS:= R (R (R ZJF ZRJ 109) ZgI 93) ZWF 79
    have ZmS:= R ZJF ZII 79
    have ZnS:= R ZmS ZBI 93
    have ZoS:= R ZUI ZnS 95
    have ZpS:= R ZoS ZpI 94
    have ZqS:= R (R ZOR ZkN 128) ZhJ 104
    have ZrS:= R ZdS ZMC 59
    have ZsS:= R ZOI (R ZPI (R ZmS ZlI 93) 95) 94
    have ZtS:= R ZUC ZMC 59
    have ZuS:= R ZtS Zcz 28
    have ZvS:= R (R (R ZiQ ZRB 22) ZOB 56) ZdL 86
    have ZwS:= R ZCJ (R ZDJ ZGJ 111) 123
    have ZxS:= R ZSJ ZXw 45
    have ZyS:= R ZPI (R ZOI ZbI 94) 95
    have ZzS:= R (R ZPI ZWH 92) ZcG 80
    have ZAS:= R (R ZkM ZGL 122) ZQH 92
    have ZBS:= R (R ZkB ZSA 47) ZjE 64
    have ZCS:= R (R ZyD Zsz 30) ZPB 54
    have ZDS:= R (R (R (R (R ZyD ZFC 58) ZAM 126) ZNA 46) ZLB 54) Zqz 30
    have ZES:= R ZeB ZKA 46
    have ZFS:= R (R ZPI ZfN 128) ZiH 88
    have ZGS:= R (R (R ZPw Zdz 28) ZFw 11) Zlx 16
    have ZHS:= R (R ZJF ZuI 78) ZlI 93
    have ZIS:= R ZfB ZlB 176
    have ZJS:= R (R (R ZLw ZIS 140) ZPA 47) ZFw 11
    have ZKS:= R ZiC ZmD 184
    have ZLS:= R (R ZtS (R ZLw ZbD 140) 188) ZFw 11
    have ZMS:= R ZLS Zlx 16
    have ZNS:= R (R ZUC ZQL 59) ZML 124
    have ZOS:= R ZBx Zcy 24
    have ZPS:= R (R ZJF ZaG 78) ZYF 79
    have ZQS:= R ZhQ (R ZkQ (R ZiG Zpx 18) 26) 22
    have ZRS:= R (R ZhQ Zpx 22) ZgG 86
    have ZSS:= R (R (R (R ZlQ (R ZhQ (R (R ZMz Zsz 30) Zkx 16) 22) 32) ZZG 86) ZbH 96) Zyw 24
    have ZTS:= R (R (R ZOK ZjK 111) ZeN 128) ZhJ 104
    have ZUS:= R (R (R ZpQ (R Zaa ZTS 127) 120) ZeE 63) ZoE 56
    have ZVS:= R (R ZQD ZmL 55) ZRM 127
    have ZWS:= R ZUI ZsI 94
    have ZXS:= R (R ZWS ZnN 128) ZeH 88
    have ZYS:= R (R ZJF ZoI 78) ZjI 93
    have ZZS:= R (R ZNK ZWJ 110) ZMJ 108
    have ZaT:= R ZOz (R ZPz Zvw 24) 16
    have ZbT:= R (R ZAL ZbN 128) ZUK 116
    have ZcT:= R ZeB ZID 176
    have ZdT:= R (R (R ZyD ZcT 190) Zmx 16) Zqz 30
    have ZeT:= R (R ZRR ZUx 24) Zqw 7
    have ZfT:= R (R ZAL ZuN 128) ZhJ 104
    have ZgT:= R ZyB (R ZTw ZAB 141) 177
    have ZhT:= R (R (R (R ZgT ZrD 29) ZqD 45) ZpD 53) ZoD 57
    have ZiT:= R ZTw (R Zlw ZYw 129) 141
    have ZjT:= R (R ZmA (R ZiT ZJA 45) 37) Ztw 6
    have ZkT:= R (R ZzF ZKJ 108) ZjF 75
    have ZlT:= R ZiC (R ZlC ZfC 55) 64
    have ZmT:= R (R ZRz ZmE 64) Zdy 24
    have ZnT:= R (R ZSK ZmK 111) ZdJ 104
    have ZoT:= R (R ZkC ZfE 64) ZUB 55
    have ZpT:= R (R ZLw ZFw 11) Zlx 16
    have ZqT:= R ZJG (R ZHG ZcI 94) 85
    have ZrT:= R (R ZzL ZoN 128) ZUK 116
    have ZsT:= R (R ZfB ZlE 64) ZQA 47
    have ZtT:= R (R ZDJ ZWF 111) ZSF 75
    have ZuT:= R ZvG (R ZkG ZcS 19) 83
    have ZvT:= R ZAS (R Zaa ZML 127) 123
    have ZwT:= R ZqQ (R (R (R ZvT ZgE 63) ZtN 128) ZIJ 108) 124
    have ZxT:= R ZqQ (R (R ZlQ (R (R (R (R (R (R ZoQ (R (R (R (R (R (R ZPI (R ZOI (R ZrQ (R ZiM (R ZJF (R (R (R (R (R Zaa (R ZjQ (R ZhQ (R ZpQ (R (R ZoT ZNB 54) ZUx 24) 56) 22) 23) 63) ZUK 120) ZnI 86) ZFI 87) ZII 127) 79) 116) 62) 94) 95) ZyS 93) ZTJ 109) ZrN 128) ZiS 126) ZeG 80) 112) (R ZqQ (R ZlQ (R (R (R (R (R (R ZoQ (R (R ZqQ (R (R ZeB (R ZiB (R (R ZvT ZaB 63) ZtN 128) 47) 64) ZIJ 108) 124) ZMA 46) 48) (R (R (R (R (R (R (R ZPI (R ZrQ (R ZJF (R (R (R (R Zaa (R ZDJ (R ZkB ZQA 47) 43) 63) ZwT 64) ZSF 75) ZII 127) 79) 62) 95) ZyS 93) ZFK 111) ZTJ 109) ZrN 128) ZiS 126) ZeG 80) 112) ZMA 46) Zlx 16) ZIJ 108) ZgH 88) 96) 124) 48) ZoC 184) ZlB 176) ZIJ 108) ZgH 88) 96) ZGL 122) 124
    have ZyT:= R (R (R (R (R (R (R ZqQ (R ZlQ (R ZgQ (R ZkQ (R (R (R ZQR (R (R ZmJ (R (R (R (R (R ZNw (R (R (R (R (R ZgQ (R ZlQ (R (R ZqQ (R (R (R (R ZoQ (R (R (R ZAS (R (R ZPI (R ZOI (R (R ZJF (R (R ZuT ZFI 87) ZpH 82) 79) ZNL 91) 94) 95) ZyS 93) 123) ZTJ 109) ZrN 128) 112) Zlx 48) Zxw 80) ZIJ 108) 124) ZgH 88) 96) 84) ZcF 78) (R ZoQ (R (R (R (R ZOK (R ZLR ZyS 93) 111) ZTJ 109) ZrN 128) ZUE 104) 112) 68) Zlx 48) Zxw 80) 16) ZxT 140) ZaF 76) ZcF 78) ZdF 10) 74) ZGL 122) 110) ZgH 88) ZIJ 108) 90) 84) 96) 124) ZIw 11) ZYy 26) Zdz 20) Zgz 92) Zbz 32) Zfz 60
    have ZzT:= R ZqQ (R (R (R ZCJ (R (R ZDJ (R (R Zaa (R (R (R (R (R (R ZiM (R ZmQ (R (R ZpQ (R (R (R (R ZiC ZfS 184) ZTB 55) Zdy 24) ZLB 54) 56) ZUK 120) 39) 116) ZhE 64) ZDz 31) ZlK 47) ZiK 103) ZDK 128) 63) ZOL 59) 111) ZwS 127) 123) ZGw 75) ZFw 43) 124
    have ZAT:= R (R ZNz ZDz 31) Zdy 24
    have ZBT:= R (R ZQR (R (R ZrQ (R (R ZqQ (R (R (R ZmJ (R (R (R (R ZlQ (R (R (R ZOw (R (R (R ZlQ (R ZqQ (R ZkM (R ZiM (R (R (R Zaa (R ZpQ (R (R (R ZNz Zdy 24) ZhE 64) ZDz 31) 56) 63) ZUK 120) ZML 127) 116) 123) 124) 32) (R (R (R (R ZpQ (R Zaa ZAT 63) 56) ZcN 127) ZsN 64) ZoN 120) 128) ZSz 160) 140) ZzT 11) Zkx 16) 32) (R ZqQ (R (R (R (R (R ZrQ (R (R (R (R (R (R (R ZAS (R ZiM (R (R (R Zaa (R ZpQ (R (R (R (R (R (R ZqQ (R (R (R (R ZPI (R ZMw (R ZJF (R (R (R ZDJ ZFw 43) ZWF 111) ZSF 75) 79) 11) 95) ZyS 93) ZxT 140) ZSH 92) 124) ZgH 88) (R (R (R (R ZiC (R (R (R ZmT (R ZOw (R (R (R (R (R ZUI (R ZhQ (R ZDJ (R (R (R ZKG (R ZJF ZfI 93) 85) ZkK 79) ZfG 82) 111) 86) 95) ZGw 75) ZFw 43) Zsz 22) Zzz 94) 11) 30) ZoC 140) ZuC 160) 184) Zdy 24) ZDz 31) Zkx 16) 32) ZfL 118) ZfE 64) ZLB 54) 56) 63) ZUK 120) ZML 127) 116) 123) ZrN 128) ZeG 80) ZgH 88) ZHJ 108) ZYJ 78) ZTJ 109) 62) ZXJ 126) ZWJ 102) ZGL 122) ZSH 92) 124) 96) ZaF 76) ZdF 10) 74) ZSH 92) ZGL 122) 124) ZyT 28) 62) ZXJ 126) 110) ZHJ 108
    have ZCT:= R ZEJ ZjK 111
    have ZDT:= R ZCT ZML 123
    have ZET:= R ZlF ZGw 11
    have ZFT:= R ZEJ (R ZCJ (R ZET ZkK 79) 75) 111
    have ZGT:= R ZpQ ZMR 120
    have ZHT:= R (R (R ZOK ZhJ 104) ZuN 128) ZeG 80
    have ZIT:= R (R (R ZPI ZgN 128) ZnS 95) ZeG 80
    have ZJT:= R (R (R (R ZPI (R ZJF (R (R (R (R ZFJ ZTL 123) ZSF 75) ZkK 111) ZDI 91) 79) 95) ZyS 93) ZeG 80) ZIT 127
    have ZKT:= R ZTL ZmF 91
    have ZLT:= R ZUC ZKS 188
    have ZMT:= R ZpQ (R (R ZLT Zdy 24) ZLB 54) 56
    have ZNT:= R ZoQ (R (R (R ZMT (R (R (R ZHT (R Zaa (R (R (R (R (R ZmQ (R ZJF (R (R ZUI (R (R ZjQ (R (R ZQD (R ZUC ZcE 188) 191) ZcC 55) 23) ZAI 87) 95) ZYS 94) 93) 39) ZDz 31) ZkK 79) ZlK 47) ZiK 103) 63) 111) ZTS 127) ZuN 128) 120) ZUS 64) ZeG 80) 112
    have ZOT:= R (R (R (R Zaa ZCT 127) ZNC 123) ZMC 43) ZKC 63
    have ZPT:= R ZoQ (R (R (R (R (R (R (R (R (R (R Zaa (R (R ZJT (R (R (R ZpQ (R (R (R ZDJ (R ZEJ ZKT 123) 75) (R ZpQ (R (R ZUC (R (R ZiC (R (R (R (R ZLS (R ZhQ (R (R (R ZqG ZXK 116) ZfG 82) ZDE 68) 86) 76) Zcy 20) Zay 22) Zvw 16) 24) ZmD 184) 188) ZMC 59) 56) 43) ZLB 54) 56) ZDK 111) ZuN 120) 128) ZKC 59) 63) ZIT 127) ZgH 88) ZOH 92) ZNT 32) ZUS 64) ZOH 92) ZeG 80) ZgH 88) ZOT 59) 112
    have ZQT:= R ZhT ZaC 51
    have ZRT:= R ZUC (R (R (R ZDJ (R ZLw ZGw 11) 75) ZbD 140) ZLS 43) 188
    have ZST:= R ZoQ (R (R (R ZQR (R (R (R (R ZrQ (R ZBT (R (R (R (R ZoQ (R (R ZrQ (R (R (R (R (R ZlQ (R (R (R ZMT (R (R (R (R ZrQ (R (R (R (R ZlQ (R Zaa (R (R (R (R ZUC (R (R (R ZNz (R ZaT (R (R (R (R ZhQ (R (R (R ZsH (R ZtH ZgF 74) 122) (R (R ZEJ (R ZFJ (R (R ZLS (R (R ZRy ZVO 25) ZxH 91) 76) ZFw 11) 75) 43) (R ZTL ZyH 91) 123) 89) ZfG 82) 86) Zqz 26) Zuz 94) ZZx 22) 30) 24) ZfD 155) ZgD 160) 188) Zkx 16) ZqE 64) ZDz 31) 63) 32) (R ZlQ (R Zaa (R (R ZrQ (R (R (R (R (R (R ZmQ (R (R ZrQ (R ZlQ (R (R (R ZUC (R Zaa (R ZlQ (R (R (R (R ZNz (R ZaT (R ZQD (R ZSD (R (R (R (R ZhT Zdx 15) ZaC 51) Ztz 14) Zsw 7) 61) 55) 30) 24) ZcD 143) ZcE 191) ZgD 160) 32) 63) 188) Zkx 16) ZqE 64) 32) 62) (R (R ZUC (R (R (R ZaT (R ZQD (R ZSD (R ZQT Ztz 14) 61) 55) 30) ZcE 191) ZgD 160) 188) ZDw 15) 11) 39) ZkK 79) ZlK 47) ZiK 103) ZOT 59) ZqE 64) 62) ZDz 31) 63) 32) 111) ZOT 59) ZHJ 108) 62) ZXJ 126) (R (R ZTS (R ZRT ZdG 76) 80) ZjK 111) 127) Zkx 16) 120) ZOT 59) ZqE 64) 32) ZPT 96) ZTJ 109) ZYJ 78) ZHJ 108) 62) ZXJ 126) 112) (R (R (R ZoQ (R ZlQ (R (R (R (R (R (R ZFT ZLS 43) ZTL 123) (R ZoQ (R (R ZRT ZjK 111) ZOT 59) 112) 127) ZOT 59) Zkx 16) ZqE 64) 32) 112) ZFH 91) ZRH 76) 92) ZPT 96) (R ZoQ (R ZBT (R (R ZQR (R (R ZrQ (R (R (R (R (R (R ZmJ (R (R (R (R ZrQ (R ZlQ (R (R (R ZKw (R (R (R (R (R ZlQ (R (R ZNz (R ZaT (R (R (R (R (R (R (R ZhQ (R ZpQ (R ZjQ (R (R (R (R ZAL (R ZuG (R ZqG (R (R ZLG ZPE 70) ZMG 85) 68) 83) 119) ZhJ 104) ZUK 116) ZfG 82) 87) 120) 86) Zuz 94) ZWx 23) Zdy 56) Zby 20) ZZx 22) Zyw 88) 30) 24) ZSH 92) 32) (R (R (R Zaa (R (R (R ZEJ (R ZFJ (R ZUM (R (R (R ZlF (R (R ZtM ZGF 93) ZcQ 61) 79) ZJP 91) ZOO 11) 125) 75) 43) ZjK 111) ZML 123) 127) ZEz 95) ZDz 63) 31) (R (R (R ZpQ (R Zaa (R (R ZlT Zdy 24) ZLB 54) 63) 56) ZcN 127) ZoN 120) 128) ZoC 184) ZSz 160) 140) ZqE 64) Zkx 16) 32) 62) (R (R (R (R (R (R (R ZPI (R ZOI (R ZJF (R (R (R (R ZFJ (R ZOK (R ZDJ (R (R (R ZqG ZCP 20) ZUE 68) ZaM 116) 43) 104) 123) ZkK 111) ZpH 82) ZSF 75) 79) 94) 95) ZyS 93) (R ZoQ (R (R (R (R (R (R (R (R (R ZKw (R (R (R Zaa (R (R (R ZFT (R (R (R ZOK (R ZDJ (R (R (R ZlF (R (R ZqG (R ZUI ZpH 94) 82) ZSF 95) 79) ZGw 11) ZUE 68) 75) 104) (R Zaa (R (R (R (R (R ZmQ (R ZQD (R (R ZGT ZVP 119) ZTB 56) 55) 39) ZCK 104) ZlK 47) ZiK 103) ZgH 88) 63) 111) ZaM 116) 123) ZDz 31) ZKC 59) 63) ZDT 127) ZVD 191) 140) ZPP 43) ZHP 91) ZBP 20) Zkx 16) ZSH 92) ZgH 88) ZeG 80) ZrN 128) 112) 32) ZUS 64) ZrN 128) ZeG 80) ZgH 88) 96) ZaF 76) ZdF 10) 74) ZSH 92) ZGL 122) ZyT 28) ZYJ 78) ZTJ 109) 62) ZXJ 126) 110) ZHJ 108) 60) 112) 124) 60) 62) ZTJ 109) ZXJ 126) ZYJ 78) 110) ZyT 28) ZHJ 108) 112
    have ZTT:= R ZnJ (R ZmJ (R ZLL ZXJ 126) 122) 110
    have ZUT:= R ZpQ ZKR 56
    have ZVT:= R ZwS ZFw 43
    have ZWT:= R (R ZKw ZdG 76) Zxw 16
    have ZXT:= R ZCJ ZpF 75
    have ZYT:= R (R ZkQ (R ZoQ (R (R (R (R ZkQ (R ZoQ (R (R (R (R ZrQ (R (R ZoJ (R ZnJ (R (R (R ZVC (R (R (R ZXK ZqS 120) ZWT 80) ZbD 140) 188) ZAw 10) ZEC 58) 74) 122) ZXJ 110) 126) (R (R ZkQ (R ZoQ (R (R (R (R ZVC (R (R (R (R (R ZTT (R (R (R Zaa (R (R ZkQ (R (R ZoQ (R (R Zaa (R (R ZkQ (R (R ZKw (R ZPw (R (R (R (R ZCJ (R ZTL (R (R (R Zvy (R (R ZDJ (R Zaa (R (R (R ZmQ (R ZQD (R ZSD ZQT 61) 55) 39) ZlK 47) ZiK 103) 63) 111) Zwz 14) 30) ZLy 31) ZGy 25) 91) 123) ZDw 15) ZFw 43) ZpF 75) 11) 76) ZAw 10) 26) (R (R (R (R ZlQ (R (R (R ZoQ (R ZXK ZHT 120) 112) (R (R (R ZmQ (R ZUT (R (R (R ZNK (R (R ZeF (R ZJT ZvF 92) 76) ZYJ 78) 110) ZhJ 104) ZuN 128) 120) 39) ZfK 109) ZiK 103) 111) ZgH 88) 96) Zkx 32) Zvw 24) Zxw 80) 16) 63) ZHJ 108) 112) ZAw 10) 26) ZeE 64) 63) (R (R ZKw (R ZPw (R ZVT ZpF 75) 11) 76) (R ZoQ (R (R ZXK ZTS 120) Zxw 80) 112) 16) 127) ZAw 10) 74) ZmD 184) ZeD 154) ZbD 140) ZcE 191) 188) ZCC 58) ZyT 28) ZHJ 108) 112) 26) ZST 90) 62) ZyT 28) ZHJ 108) 112) 26) ZST 90) (R (R (R ZmJ (R ZoJ (R (R (R ZeF (R ZXT ZmP 43) 76) ZYJ 78) ZAw 10) 110) 74) ZaM 123) ZfM 122) 124) ZHJ 108) 112) 26) ZST 90
    have ZZT:= R ZpQ (R (R (R ZZC (R ZmC ZmD 184) 188) ZTB 55) ZLB 54) 56
    have ZaU:= R (R ZeF ZdG 76) ZbG 78
    have ZbU:= R ZkQ (R ZoQ (R (R ZoJ (R (R ZLL (R (R ZpQ (R ZVC (R (R (R (R (R ZNK (R (R ZRK (R ZlQ (R (R (R (R Zaa (R ZmQ ZUT 39) 63) Zdy 24) ZiK 103) ZZM 127) 32) 111) (R (R ZNK ZvE 48) ZxE 128) 64) 128) ZgS 96) (R ZoQ (R (R (R (R ZmQ (R (R (R ZQK (R ZEJ (R ZDJ (R ZKT ZZM 127) 75) 123) 128) (R ZmQ (R ZpQ (R ZoQ (R (R (R (R Zaa (R (R (R ZUT (R ZmC (R (R ZtA ZiA 37) Zsw 7) 54) 24) ZTB 55) (R ZoQ (R (R (R ZpQ (R ZlQ (R ZqS ZeG 80) 96) 120) ZkE 32) ZiE 56) 112) 64) 63) ZlK 47) ZjK 127) ZHJ 108) 112) 56) 39) 111) ZXz 43) 39) ZdJ 103) ZqS 120) ZHJ 108) 112) 104) ZmD 184) ZiD 167) 188) 56) ZqS 120) 126) ZEC 58) 122) ZHJ 108) 112) 26
    have ZcU:= R ZlQ ZJT 96
    have ZdU:= R ZlQ (R (R (R (R ZPI (R ZJF (R (R ZFJ ZSF 75) ZkK 111) 79) 95) ZyS 93) ZeG 80) ZgH 88) 96
    have ZeU:= R (R ZCJ (R ZFJ (R (R (R (R (R ZLw (R Zaa (R (R ZaT ZDz 31) ZSz 160) 63) 140) ZjK 127) ZmP 76) ZPP 96) ZFw 11) 111) 43) Zkx 16
    have ZfU:= R (R ZkQ (R ZoQ (R (R (R (R (R ZnJ (R ZmJ (R (R (R (R (R (R ZrQ (R ZTT (R (R (R (R ZdU (R (R (R (R ZeU (R (R (R ZEJ (R (R (R ZLw (R ZlF (R (R (R (R ZOK (R ZpQ ZhJ 120) 104) ZDS 56) ZZF 80) ZCD 190) 79) 140) ZmP 76) ZJP 91) 43) (R (R ZrQ (R (R (R ZeU (R (R (R (R (R (R (R ZmQ (R Zaa (R ZZT (R (R (R (R ZaT (R (R ZFT ZHP 91) ZeP 76) 96) (R (R (R (R (R (R (R (R ZLw (R (R ZyD (R ZzL ZvP 118) 54) ZDS 56) 76) ZGD 190) ZSz 140) ZEC 58) ZdM 128) Zkx 16) ZqE 64) Zqz 30) 160) ZhH 88) ZDz 31) 120) 63) 39) ZzJ 43) ZCK 104) ZjK 127) ZiK 103) ZEC 58) ZGw 11) 75) Zqz 30) ZqE 64) 62) ZXL 123) 111) ZGw 11) 75) Zqz 30) ZqE 64) Zkx 16) 32) ZXL 123) ZgM 92) ZdM 128) 124) 62) ZEC 58) ZTJ 109) ZXJ 126) ZYJ 78) ZZJ 46) 122) 110) (R (R (R ZkQ (R ZoQ (R (R (R (R (R (R ZbU (R (R (R (R ZeF (R ZrQ (R (R (R (R (R ZWC (R (R (R (R ZOK (R (R (R ZcU ZMT 32) ZhJ 120) ZXE 88) 104) (R (R ZWC (R (R (R (R (R (R ZmQ (R Zaa (R ZZT (R (R ZcU (R (R (R (R ZaT (R ZQD (R (R ZfT ZdP 119) ZmT 56) 55) 96) ZDz 31) Zqz 30) Zkx 16) 32) ZhH 88) 120) 63) 39) ZlK 47) ZjK 127) ZiK 103) ZgD 160) ZcE 191) 188) ZCC 58) 111) (R (R ZFJ (R ZDJ (R (R (R ZPw (R ZTL (R (R ZlQ ZgN 96) Zkx 32) 127) 16) ZWO 91) ZFw 11) 43) 123) ZDK 111) 128) ZbD 140) 188) ZUS 64) ZCC 58) ZpF 75) ZvF 92) 62) 76) ZTJ 109) ZXJ 126) ZYJ 78) 110) (R ZoQ (R ZkQ (R (R (R (R (R ZoJ (R (R (R (R ZrQ (R (R ZNK (R ZQK (R (R (R (R ZmQ (R Zaa ZZT 63) 39) ZjK 127) ZhJ 120) ZdJ 103) 111) 104) ZUS 64) 62) ZHL 58) ZdM 128) ZFL 126) 122) (R ZkQ (R (R ZoQ (R (R (R (R ZeF (R ZrQ (R (R (R (R (R (R (R (R (R (R (R ZDJ (R Zaa (R (R (R (R ZmQ (R ZZT (R (R (R ZXR (R ZqG (R ZMR (R ZzL (R (R ZQS (R (R ZkG (R ZYE ZQG 71) 87) ZGG 70) 86) ZcS 19) 118) 119) 82) 83) ZxP 56) ZhH 88) 120) 39) ZDK 128) ZCK 104) ZiK 103) 63) 111) ZDT 127) ZUS 64) ZCC 58) ZpF 75) ZmP 43) ZdG 80) ZDE 68) ZvF 92) ZYO 91) ZTO 20) 62) 76) ZXJ 126) ZYJ 78) ZHJ 108) 112) ZAw 10) 26) 110) ZHJ 108) ZaU 80) ZAw 10) 26) 112) 124) ZaU 80) ZAw 10) ZyT 28) ZHJ 108) 112) 26) ZST 90) ZYT 116) 74) ZYT 116) ZyT 28) ZHJ 108) 112) 26) ZST 90
    have ZgU:= R ZpQ (R (R (R (R ZDS (R ZiC ZJD 184) 190) ZLB 54) Zdy 24) ZsE 64) 56
    have ZhU:= R ZkQ (R (R ZeF ZpF 76) ZAw 10) 26
    have ZiU:= R ZrQ (R (R (R ZyD (R ZpQ (R (R (R ZrT ZhJ 104) ZhH 88) ZQB 118) 120) 54) ZDS 56) Zqz 30) 62
    have ZjU:= R ZqQ (R (R ZrQ (R (R ZoQ (R (R (R (R ZrQ (R (R ZqQ (R ZoQ (R ZLw (R (R ZiU (R (R (R Zaa (R ZpQ (R ZTS (R (R (R ZjM (R ZlF ZMH 91) 92) ZZF 79) ZUK 116) 80) 120) 127) ZsE 56) ZhE 63) 64) ZCD 190) 140) 112) 124) Zkx 16) 62) (R (R ZjM (R ZgU ZUK 120) 116) ZsF 92) 76) ZZJ 46) ZHJ 108) 112) ZHL 58) 62) ZFL 126) 124
    have ZkU:= R ZSK (R ZQK ZWE 80) 104
    have ZlU:= R (R ZrQ (R (R (R (R (R (R ZpQ (R (R ZMz (R (R (R ZPw (R (R ZnJ ZDS 110) ZAw 74) 10) ZGD 190) ZSz 140) 160) Zdy 24) 56) ZsN 64) ZoN 120) ZrN 96) Zkx 16) Zqz 30) 62) ZFL 126
    have ZmU:= R ZmJ (R ZoJ (R ZhU ZYJ 78) 110) 74
    have ZnU:= R (R ZqQ (R (R ZkQ (R ZoQ (R (R (R (R ZmU (R (R (R (R (R (R (R ZqQ (R (R ZkQ (R ZoQ (R (R (R (R ZrQ (R (R (R (R (R ZoQ (R (R ZkU ZjU 110) ZHJ 108) 112) (R ZnJ (R (R (R (R (R ZhU (R Zaa (R ZlF (R (R ZPw (R (R (R (R (R (R ZNK (R (R (R ZaT ZUI 96) ZXE 88) ZSz 160) 104) ZzH 95) ZvH 92) ZhE 64) ZDz 31) ZMF 94) 140) ZaU 80) 91) 63) 78) ZpF 76) ZAw 10) ZkK 79) ZjK 127) 74) 111) ZjU 110) ZlU 128) Zqz 30) 62) ZFL 126) ZyT 28) ZHJ 108) 112) 26) ZST 90) 124) Zkx 16) ZGw 11) (R ZrQ (R (R (R (R Zaa (R ZkU (R (R (R (R ZiU (R (R ZaT (R (R ZpQ ZHT 120) ZmT 56) 96) ZGD 160) 190) ZZJ 46) ZhE 64) ZDz 31) 110) 63) Zqz 30) ZxJ 111) ZML 127) 62) 123) ZlU 128) ZHL 58) ZFL 126) 122) ZGw 11) ZyT 28) ZHJ 108) 112) 26) ZST 90) 124) Zkx 16
    have ZoU:= R ZoQ (R (R ZnJ (R ZkU (R (R ZLR ZfK 109) ZMF 78) 111) 74) ZHJ 108) 112
    have ZpU:= R (R ZqQ (R (R ZoQ (R (R ZlQ (R (R (R (R (R (R ZPI (R ZOI (R ZoU (R (R (R (R ZJF (R (R ZrQ (R (R (R (R (R Zaa (R ZDJ (R (R ZOK (R ZjQ (R ZpQ (R (R (R (R (R (R ZmQ (R ZoT (R ZfS ZWA 47) 184) 39) ZLB 54) ZfE 64) ZUB 55) ZXx 24) ZdJ 103) 56) 23) 104) ZHT 120) 43) 63) ZJI 31) ZFI 87) ZSF 75) ZkK 111) 62) ZIT 127) 79) ZTJ 109) ZXJ 126) ZYJ 78) 110) 94) 95) ZyS 93) ZrN 128) ZeG 80) ZVH 92) ZgH 88) 96) ZHJ 108) 112) (R (R ZqQ (R (R ZkQ (R ZoQ (R (R (R (R (R (R ZoJ (R ZnJ (R (R (R ZrQ (R (R (R (R ZCJ (R ZFJ (R (R (R (R ZPw (R Zaa (R ZNK (R (R (R (R ZpQ ZmT 56) ZhJ 120) ZDz 31) ZSz 160) 104) 63) 140) ZlU 128) ZjK 127) ZFw 11) 111) 43) (R ZoQ (R (R (R Zaa (R ZkU (R ZNK (R (R (R (R (R (R ZmQ (R ZpQ (R (R ZmT (R ZQD ZZD 191) 160) ZTB 55) 56) 39) ZhJ 120) ZlK 47) ZiK 103) ZhE 64) ZDz 31) 104) 111) 63) ZUL 128) ZML 127) 112) 123) Zqz 30) ZaU 80) 62) ZAw 10) ZFL 126) 74) 122) (R (R (R (R ZqQ (R (R ZkQ (R ZoQ (R (R (R (R (R ZrQ (R (R (R ZmJ (R (R ZeF (R (R (R ZPw (R (R (R ZqQ (R ZFJ (R ZkM ZDK 128) 111) 124) (R (R Zaa (R (R (R ZaT (R (R (R ZpQ (R ZiM ZUK 116) 120) ZrN 128) ZmT 56) 96) ZhE 64) ZDz 31) 63) ZML 127) 123) ZSz 160) 140) ZzT 11) ZvF 92) 76) ZAw 10) 74) (R ZoQ (R (R ZrQ (R (R (R (R (R (R (R ZCJ (R ZFJ (R (R (R Zaa (R (R (R ZiU (R (R (R ZaT (R ZLw ZbP 76) 96) ZCD 140) ZGD 160) 190) ZhE 64) ZDz 31) 63) ZjK 127) ZFw 11) 111) 43) (R ZrQ (R (R ZoQ (R (R (R Zaa (R (R (R ZiU (R (R (R ZaT (R (R ZRz (R (R ZpQ (R (R ZHT (R ZfT (R ZjQ (R ZVS ZlK 47) 87) 119) 111) ZWx 23) 120) ZgH 88) 24) ZmT 56) 96) ZdE 191) ZGD 160) 190) ZhE 64) ZDz 31) 63) ZML 127) ZVL 116) 112) Zqz 30) 62) 123) ZHL 58) ZHJ 108) Zkx 16) ZZJ 46) Zqz 30) 62) ZXJ 126) 112) 122) Zqz 30) 62) ZXJ 126) ZYJ 78) ZyT 28) ZHJ 108) 112) 26) ZST 90) 124) Zkx 16) ZnU 75) ZfU 60) 110) ZnU 75) Zkx 16) ZyT 28) ZHJ 108) 112) 26) ZST 90) 124) ZfU 60) 32) 124) ZfU 60
    have ZqU:= R ZoQ (R (R ZpU (R (R ZqQ (R (R (R ZlQ (R (R (R (R (R (R ZOI (R ZoU (R (R ZdU ZTJ 109) ZYJ 78) 110) 94) ZyS 93) ZrN 128) ZeG 80) ZVH 92) ZgH 88) 96) (R ZpU (R ZoQ (R (R (R ZqQ (R (R (R ZkQ (R (R Zaa (R (R (R ZCJ (R ZrQ (R ZmU ZFL 122) 126) 75) (R (R (R (R (R ZqQ (R (R (R (R (R (R ZCJ (R ZEJ (R (R (R ZmQ (R (R (R ZjM (R (R (R (R (R (R ZaT (R ZnJ (R (R ZOw ZAw 10) ZSz 140) 74) 160) ZDK 110) ZrN 96) Zkx 16) (R ZnJ ZpF 74) 76) ZDK 110) 128) (R (R ZpQ (R (R ZmT (R ZKR ZuC 184) 160) Zdy 24) 56) ZUK 120) 116) (R (R ZqQ (R (R (R ZFT ZMH 91) ZYH 76) ZOL 123) 124) ZOT 60) 92) 39) ZiK 103) ZGw 11) 111) 75) ZhE 64) ZQC 43) ZTy 31) ZyT 28) ZOL 123) 124) ZOT 60) ZHJ 108) Zkx 16) Zqz 30) 62) ZQC 43) 63) (R ZpU (R ZoQ (R (R (R ZqQ (R (R (R ZFJ ZnU 75) ZjK 111) ZOL 123) 124) ZOT 60) ZHJ 108) 112) 59) 127) 26) ZST 90) ZOL 123) 124) ZOT 60) ZHJ 108) 112) 59) 32) ZOL 123) 124) ZOT 60) 59) ZHJ 108) 112
    have ZrU:= R ZCJ (R ZFT ZvH 91) 75
    have ZsU:= R (R ZkQ ZAw 26) ZdF 90
    have ZtU:= R ZlQ (R ZPI ZuN 128) 96
    have ZuU:= R ZrQ (R ZqQ (R ZoJ (R (R ZLL ZDC 58) ZQR 90) 122) 60) 62
    have ZvU:= R ZNz (R ZRz (R ZUI ZmI 94) 30) 96
    have ZwU:= R ZkQ ZaF 90
    have ZxU:= R (R (R (R ZKw (R ZwU ZHR 26) 76) ZgD 188) ZSz 140) ZsU 10
    have ZyU:= R ZlQ (R ZyS (R ZgQ (R ZBx (R ZCx (R (R ZjQ (R (R ZQI (R (R (R ZhQ (R ZkQ Znx 26) 22) ZuH 90) ZkI 86) 94) ZAI 95) 87) Zsx 23) 19) 18) 20) 92) 96
    have ZzU:= R ZlQ (R (R (R ZhQ (R ZjQ (R (R ZQI ZAI 95) ZkI 94) 87) 86) ZVx 23) ZYx 22) 96
    have ZAU:= R (R (R ZFT ZPP 43) ZHP 91) ZeP 76
    have ZBU:= R ZoQ (R (R (R Zaa (R (R ZrQ (R (R ZgQ (R (R (R (R (R (R ZoQ (R (R (R ZrQ (R (R ZgQ (R (R (R Zaa (R (R ZlQ (R (R (R ZHT (R ZNK (R (R (R (R ZJF (R ZyS (R (R ZyU (R (R ZUC (R (R ZkQ ZQH 90) ZHR 26) 124) ZdD 188) 148) ZzU 24) 92) 93) ZYJ 78) ZkK 79) ZfK 109) 110) 111) ZiH 88) ZuN 128) 96) ZhJ 104) 63) ZTS 127) ZOT 59) 20) ZUS 64) 62) ZqS 126) ZHJ 108) 112) (R (R (R (R (R ZNz (R (R (R (R ZkQ (R ZUC (R ZmJ ZGL 122) 124) 90) ZxU 74) ZgD 188) (R (R (R ZZC (R ZPz ZgD 160) 188) Zqz 30) ZCC 58) 26) 160) Zkx 16) ZDz 31) (R (R ZoQ (R (R (R Zaa (R (R ZgQ (R (R (R (R ZrQ (R (R (R (R (R ZHT (R ZNK (R (R (R (R (R ZJF (R (R ZCx (R (R (R ZjQ (R (R (R ZUC (R (R (R ZRz (R (R (R ZWG (R ZhQ ZxG 86) 85) Zsz 22) ZVS 119) 30) ZcE 191) ZgD 160) 188) ZAU 124) ZAI 95) 87) Zvx 83) Zsx 23) 19) (R (R (R (R ZRz (R ZSD (R ZZC ZxD 58) 61) 30) ZdD 188) ZWD 191) ZTz 160) 148) 93) ZYJ 78) ZkK 79) ZfK 109) ZlK 47) 110) 111) ZuN 128) ZhJ 104) ZOT 59) ZUS 64) 62) ZqS 126) Zkx 16) Zby 24) 20) ZDz 31) 63) ZTS 127) ZHJ 108) 112) ZiH 88) 96) Zby 24) 32) (R ZoQ (R (R (R (R (R (R ZlQ (R (R (R ZHT (R ZNK (R (R (R (R ZJF (R ZyS (R (R ZTL ZwH 91) ZbM 124) 92) 93) ZYJ 78) ZkK 79) ZfK 109) 110) 111) ZiH 88) ZuN 128) 96) (R ZoQ (R (R (R ZrQ (R (R (R ZgQ (R (R Zaa (R (R (R (R (R (R ZoQ (R (R (R Zaa (R (R (R ZgQ (R (R (R (R ZrQ (R (R (R (R (R (R ZTL (R (R (R (R (R ZOK (R ZNK (R ZmJ (R (R (R (R (R ZJF (R (R ZNz (R ZvU (R (R (R ZAL (R ZjQ (R ZrL ZeC 55) 23) 119) ZAI 87) ZWP 56) 95) 96) ZxU 160) 93) ZYJ 78) ZkK 79) ZfK 109) ZiK 103) 74) 110) 111) ZXL 122) ZbM 92) ZaM 116) ZoN 128) 124) (R (R (R ZoQ (R (R (R ZrQ (R (R (R (R ZuU (R ZUC (R ZkQ (R (R (R (R ZNz ZNT 96) ZgD 160) ZTJ 109) ZYJ 78) 90) 188) 110) (R (R (R ZqQ (R (R ZCR (R ZRz ZgD 160) 188) Zqz 30) 60) Zkx 16) Zby 24) 26) ZNL 124) ZwH 92) 62) ZOT 59) ZHJ 108) 112) Zkx 16) Zby 24) 91) ZyT 28) ZhJ 104) ZOT 59) ZUS 64) 62) ZqS 126) Zkx 16) Zby 24) 20) ZqU 84) ZDz 31) 63) ZTS 127) ZHJ 108) 112) (R (R (R ZNz (R ZjQ (R ZPR ZTz 148) 23) 160) ZcH 87) ZiH 96) 88) ZDz 31) Zby 24) Zkx 16) ZyT 28) 63) ZTS 127) 20) ZqU 84) ZUS 64) 62) ZqS 126) ZHJ 108) 112) 32) ZhJ 104) ZTS 127) ZOT 59) ZHJ 108) 112) 123) ZUS 64) ZOT 59) ZyT 28) 20) ZqU 84) 62) ZqS 126) 63) ZTS 127) ZHJ 108) 112
    have ZCU:= R ZCx (R ZQx ZTx 151) 148
    have ZDU:= R (R ZgQ (R (R ZjQ (R (R (R ZCU Zqw 7) ZcC 55) Zsx 19) 23) Zby 24) 20) ZDz 31
    have ZEU:= R ZeF ZsU 10
    have ZFU:= R ZoQ (R (R (R (R ZqQ (R (R ZOK (R ZNK (R (R (R (R (R ZmQ (R ZJF (R (R ZlQ (R (R ZyS (R (R (R (R ZmJ (R (R ZrU ZXz 43) ZWL 123) 122) ZEU 74) ZWH 76) ZQH 90) 92) ZiH 88) 96) (R ZoQ (R (R (R ZrQ (R (R Zaa (R (R (R (R ZgQ (R (R (R (R (R ZqQ (R (R ZNK (R ZOK (R (R (R (R ZJF (R (R ZmQ (R (R (R ZDU (R (R (R (R (R ZoQ (R (R (R Zaa (R (R (R ZqQ (R (R ZOK (R (R ZmQ (R (R ZrQ (R (R (R ZgQ (R (R (R ZNK (R (R (R (R ZJF (R (R (R ZkQ (R (R ZmJ (R (R (R ZKw (R Zaa (R (R (R ZRz (R ZQD (R ZNz (R (R (R (R (R ZUI (R ZjQ ZAI 87) 95) ZQH 92) ZiH 88) ZcC 23) ZmI 94) 96) 55) 30) ZVD 191) ZSz 160) 63) 140) ZaF 76) ZsU 10) 74) ZGL 122) 90) (R Zaa (R (R (R ZgQ (R (R (R ZRz (R (R (R ZCx (R ZQD (R ZSD (R (R (R Zlw (R (R ZTR ZoD 57) ZYB 53) 129) Ztx 3) Zux 51) 61) 55) 19) ZZD 191) ZTz 148) 160) Zqz 30) Zby 24) 20) ZDz 31) ZhE 64) 63) 26) ZlK 47) 93) ZkK 79) ZYJ 78) ZfK 109) 110) Zkx 16) Zby 24) 20) ZDz 31) ZhE 64) 62) ZqS 126) 39) ZiK 103) 111) ZoN 128) 124) ZBU 60) ZhJ 104) 63) ZTS 127) ZHJ 108) 112) ZqU 84) ZyT 28) (R (R (R (R (R ZRz (R (R ZkQ Zqz 26) (R ZNz (R (R ZvU ZAI 95) ZQH 92) 96) 90) 30) (R (R ZqQ (R (R ZCJ (R ZgQ (R (R ZrQ (R (R (R ZCx (R (R (R ZFT (R (R ZkM (R (R (R ZkQ (R (R ZyD (R Zlw (R ZTR ZKB 53) 129) 54) Zqz 30) 26) ZHL 58) ZGL 90) 122) ZsF 92) 76) Ztx 3) ZOy 91) 19) ZGD 190) ZTz 148) 62) Zby 24) 20) 75) ZOL 123) 124) ZHJ 108) 160) ZPC 51) ZQC 43) ZOC 57) 59) ZcH 88) 87) ZyT 28) ZZJ 46) 39) ZiK 103) 93) ZkK 79) ZYJ 78) ZfK 109) 111) 110) ZoN 128) 124) ZBU 60) ZhJ 104) Zkx 16) Zby 24) 20) ZqU 84) ZDz 31) ZhE 64) 63) ZTS 127) 62) ZqS 126) ZHJ 108) 112) 32) 93) 39) ZYJ 78) ZkK 79) ZfK 109) ZiK 103) 110) 111) ZoN 128) 124) ZBU 60) ZhJ 104) ZHJ 108) 112
    have ZGU:= R ZmQ ZXz 39
    have ZHU:= R ZGU ZdJ 103
    have ZIU:= R (R ZJF ZFI 79) ZAI 93
    have ZJU:= R ZgQ (R ZpQ (R (R (R ZlT (R (R (R ZCx (R (R ZjQ (R (R (R ZPI (R ZUI (R (R (R ZmT Zuz 30) ZDz 31) Zkx 16) 94) 32) ZIU 95) ZSS 88) 87) Zsx 23) 19) ZpC 148) ZuC 160) 184) ZfE 64) Zcy 24) 56) 20
    have ZKU:= R (R (R Zlw (R ZTR Zfy 57) 129) Ztx 3) Zux 51
    have ZLU:= R ZlQ (R (R ZgQ (R ZpQ (R (R ZoJ (R (R ZnJ (R (R (R ZkQ (R (R ZrQ (R (R (R ZMz (R (R (R (R ZCx (R Zvy (R ZKU (R ZiC (R ZjC ZFB 55) 54) 53) 25) 19) ZuC 184) ZVz 154) ZTz 148) 160) ZsE 64) Zqz 30) 62) ZsU 10) 26) ZHL 58) ZFL 126) 74) ZQR 90) 122) Zcy 24) 56) 20) Zkx 16) 32
    have ZMU:= R ZBw (R Zlw ZCw 129) 138
    have ZNU:= R ZrQ ZLB 62
    have ZOU:= R ZNU ZXJ 126
    have ZPU:= R (R ZgQ (R ZoQ (R (R (R (R ZpQ (R (R (R ZqQ (R (R (R ZqQ (R ZoQ (R (R ZbU ZQR 90) ZHJ 108) 112) 60) (R (R (R ZrQ (R ZLT ZUS 64) 62) ZOU 54) ZXJ 126) 110) ZOT 59) 60) (R (R ZgQ (R (R ZpQ (R (R ZoQ (R (R (R (R ZlQ (R (R ZLU (R (R (R ZrQ (R (R (R (R ZiC (R (R (R ZNz (R ZMz (R ZBx (R (R (R (R (R (R Zaa (R ZjQ (R ZkQ (R ZhQ (R (R (R (R (R ZHG (R ZOK ZRE 104) 70) ZhG 82) ZSS 88) ZcN 128) ZjK 111) 86) 90) 87) 127) Zuz 94) Zsz 22) Zqz 26) ZBz 23) ZDz 63) 18) 30) 31) ZpC 148) ZuC 160) 184) ZfL 118) ZLB 54) ZsE 64) 62) ZWJ 102) ZXJ 126) 110) Zkx 16) 32) (R (R ZgQ (R (R ZpQ (R (R ZoQ (R (R (R (R (R ZoQ (R (R (R (R ZpQ (R (R (R (R ZoJ (R (R ZnJ (R ZkU (R (R ZEU (R (R (R ZrQ (R (R Zaa (R ZJU ZLB 54) 63) ZWH 92) 62) ZfK 109) ZjK 127) 76) ZFL 126) 111) 74) ZQR 90) 122) (R ZoQ (R (R (R (R ZpQ (R (R (R (R (R ZrQ (R (R (R (R Zaa (R (R (R ZoQ (R (R ZIT (R ZOK ZXE 104) 88) ZjK 111) 112) (R (R ZjM ZWK 116) ZAU 60) 32) ZML 123) 127) ZJU 63) (R ZoQ (R (R ZrQ (R (R ZpQ (R (R (R (R (R ZgQ (R (R (R (R (R ZkQ (R (R ZmJ (R (R (R ZrU (R (R (R Zaa (R (R ZOK ZHU 104) ZjK 111) 127) (R (R (R ZlT (R (R (R (R ZyD (R ZMw (R ZBx Zmy 18) 10) 30) ZpC 148) ZoC 140) ZJD 190) 184) ZfE 64) Zcy 24) 63) ZFw 11) 43) ZWL 123) ZHL 58) 122) ZEU 74) 26) ZWH 76) ZQH 90) ZyT 28) ZHJ 108) 20) ZqU 84) ZrN 128) ZZJ 46) ZLB 54) 56) ZFU 120) 62) ZXJ 126) 112) 92) ZLB 54) 62) ZTJ 109) ZXJ 126) ZyT 28) ZHJ 108) 56) ZFU 120) ZqU 84) ZrN 128) 112) 110) ZyT 28) ZHJ 108) 56) ZFU 120) ZqU 84) ZrN 128) 112) (R (R (R (R ZoJ (R (R ZnJ (R ZkU (R ZNK (R (R ZkQ (R (R (R (R (R (R ZrQ (R ZmQ (R Zaa (R (R (R (R ZjC (R (R (R ZBx (R (R (R ZhQ ZHG 86) Zox 82) Znx 22) 18) ZpC 148) ZfL 118) 184) ZLB 54) ZfE 64) ZTB 55) 63) 39) 62) ZfJ 102) ZXE 88) ZjK 127) ZiK 103) ZLF 70) 26) ZFL 126) 104) 111) 74) ZQR 90) 122) ZoU 94) ZYJ 110) ZEF 93) 78) ZrN 128) ZyT 28) ZHJ 108) 112) Zcy 24) 56) ZFU 120) 20) ZqU 84) 96) ZyT 28) ZHJ 108) 112) Zcy 24) 56) ZFU 120) 20) ZqU 84) 124) Zcy 24) 56) ZFU 120) ZyT 28) ZHJ 108) 112) 20) ZqU 84
    have ZQU:= R (R ZnJ ZEU 74) ZQR 90
    have ZRU:= R ZoQ (R (R ZPU (R (R (R ZQU (R (R ZrQ (R (R (R ZlQ (R (R (R (R ZqQ (R (R ZRT ZqE 64) ZOT 59) 60) (R ZoQ (R (R ZPU (R (R (R ZQU (R (R ZrQ (R (R (R (R ZgQ (R (R ZlQ (R (R (R (R (R (R ZoQ (R ZPU (R (R (R (R (R ZQU (R (R ZJF (R (R ZrQ (R (R (R (R ZgQ (R (R ZlQ (R (R (R (R (R (R ZkQ (R (R (R ZmJ (R (R (R ZlQ (R ZrQ (R (R ZgQ (R (R ZMz (R (R (R ZBx (R ZyD (R (R (R (R ZhQ ZqT 86) ZQB 118) Zox 82) ZCS 22) 54) 18) ZGD 190) ZTz 148) 160) Zby 24) 20) Zqz 30) 62) 32) (R (R Zaa (R (R ZDT (R ZFJ (R (R ZlF (R ZLw (R (R (R ZQz (R ZCx ZJy 19) 31) ZHx 148) ZSz 160) 140) 91) ZFw 11) 75) 43) ZML 123) 127) ZhE 63) 64) ZHL 58) 122) Zqz 30) ZEU 74) 26) ZyT 28) Zxw 16) ZQE 70) ZVE 88) Zby 24) 32) ZeG 96) 20) ZqU 84) ZZJ 46) ZEK 111) 62) ZXJ 126) 93) ZTJ 109) 110) ZdG 76) ZHJ 108) ZbG 78) ZZF 79) 80) 112) (R (R ZmJ (R (R (R (R Zaa (R (R ZNz (R ZWT ZSz 140) 160) ZDz 31) 63) (R (R ZDT (R ZFJ (R (R ZlF (R (R ZkM ZvH 92) ZJP 60) 91) ZFw 11) 75) 43) ZML 123) 127) (R (R (R Zaa (R (R ZDT (R ZFJ (R ZkM (R (R ZlF ZHH 91) ZFw 11) 92) 75) 43) ZML 123) 127) ZqE 60) ZhE 63) 64) ZsU 10) 74) ZGL 122) 90) ZyT 28) Zxw 16) ZZF 79) Zby 24) 32) ZeG 96) 20) ZqU 84) ZEK 111) ZKK 128) 62) ZXJ 126) 110) ZdG 76) ZbG 78) 80) ZHJ 108) 112) 124) ZyT 28) Zxw 16) 32) ZeG 96) ZEK 111) 62) ZXJ 126) 110) ZdG 76) ZbG 78) 80) ZHJ 108) 112
    have ZSU:= R ZrQ (R ZlQ (R (R (R ZkQ (R (R ZMz (R ZyD ZGD 190) 160) Zqz 30) 26) ZHL 58) ZGL 90) 32) 62
    have ZTU:= R ZPR ZVx 24
    have ZUU:= R ZgQ ZTU 20
    have ZVU:= R Zaa (R (R (R ZEJ (R ZFJ (R ZpT (R (R (R (R (R ZlF (R (R (R (R ZUM (R ZSM (R ZtM (R (R (R ZmQ (R ZiB ZPA 47) 39) ZbQ 112) ZhL 103) 61) 119) 125) ZSF 95) ZHF 109) ZGF 93) 79) (R Zaa (R (R (R ZSM (R ZjM (R (R (R ZjQ ZUU 23) ZUK 84) ZiL 87) 116) 119) ZKH 92) ZzH 95) 127) 91) ZlB 176) ZHx 148) ZFw 11) 140) 75) 43) Zlx 16) ZML 123) 127
    have ZWU:= R ZgQ (R ZhQ (R (R (R ZiB (R ZBx ZoB 148) 176) Znx 18) ZYx 24) 22) 20
    have ZXU:= R ZEJ ZxK 111
    have ZYU:= R (R (R (R (R (R Zaa (R ZrQ (R (R (R ZKw (R (R ZiB (R ZXU ZyA 43) 47) ZlB 176) 140) ZXJ 112) ZML 123) 126) 127) ZtE 62) ZnE 63) Zlx 16) ZIJ 108) ZMA 46
    have ZZU:= R (R ZRU (R (R (R (R ZRU (R (R ZkQ (R (R (R ZrQ (R (R (R (R (R (R (R Zaa (R ZpQ (R ZlQ (R (R (R (R ZlQ (R Zaa (R (R ZVU (R (R (R (R (R (R ZwS (R ZpT (R ZiB ZlB 176) 140) 43) (R ZlQ (R (R (R (R (R ZlF (R (R (R ZjM (R ZPI (R ZSI (R (R ZPS (R ZWU ZkI 86) 93) ZUK 84) 94) 80) 116) ZKH 92) ZzH 95) 91) ZGw 11) Zlx 16) ZML 123) ZiH 88) 96) 75) ZxK 47) ZwK 79) ZrK 109) ZjK 112) 111) Zlx 16) 127) 96) (R (R ZzS (R ZjM (R (R (R (R (R ZjQ (R ZgQ (R (R (R ZCx (R (R (R (R (R ZEJ (R ZiB ZxK 47) 111) ZDT 112) (R (R ZQy ZzA 59) ZAA 11) 43) ZoB 176) ZVy 155) 148) Zsx 19) ZVx 24) 20) 23) ZUK 84) ZEI 91) ZKI 31) ZGI 87) 116) 95) ZWH 92) 76) ZiH 88) ZML 123) 96) 120) 127) ZtE 32) ZpE 60) ZrE 56) ZgE 63) ZuE 128) ZOA 46) 62) Zlx 16) (R (R (R ZmJ (R ZoJ (R (R (R (R ZEU (R (R (R (R (R ZkM (R (R (R ZlQ (R Zaa ZnE 63) 32) ZML 127) (R (R (R ZkM (R ZiM (R (R Zaa (R (R (R (R ZpQ (R ZaS (R (R ZWU ZsI 86) ZUK 84) 94) 120) ZlE 56) ZaB 47) ZnE 32) 63) ZML 127) 116) 123) Zlx 16) ZjN 128) 96) 123) (R (R (R Zaa ZwS 127) ZmP 43) ZjE 63) 60) ZtF 80) ZvF 92) ZhU 75) 76) ZMA 46) ZNF 78) ZXJ 112) 110) 74) ZjN 128) ZFL 122) 126) 26) ZyT 28) 48) ZIJ 108) (R ZQR (R (R ZmJ (R (R (R (R (R ZlQ (R (R (R (R (R ZlQ (R (R (R (R (R ZAS (R (R (R ZrQ (R Zaa (R (R (R ZiB (R ZKw ZlB 140) 176) ZaB 47) ZXJ 112) 63) 126) ZML 127) ZwT 62) 123) Zlx 16) ZIJ 108) ZMA 46) ZtN 128) 96) ZYU 32) (R (R (R (R ZrQ (R ZpQ (R Zaa (R (R (R (R ZSI ZnS 95) ZiH 88) ZVJ 109) ZpI 94) 127) 120) 126) ZjE 63) ZvE 56) ZpE 62) 60) ZQH 92) ZtN 128) 96) ZYU 32) ZcF 78) ZaF 76) ZsU 10) 74) ZGL 122) 110) 90) ZyT 28) 48) ZIJ 108
    have ZaV:= R (R ZeB ZXJ 112) ZMA 46
    have ZbV:= R ZCJ ZGw 75
    have ZcV:= R (R ZLw (R ZbV ZpT 43) 11) Zlx 16
    have ZdV:= R ZrQ ZES 62
    have ZeV:= R ZmQ (R (R ZYI (R ZlF ZRF 79) 71) ZGw 11) 103
    have ZfV:= R (R (R (R (R (R ZeB (R (R ZoJ (R ZdV ZFL 126) 122) ZMA 110) 46) Zlx 16) ZIJ 108) (R (R (R (R (R ZFT (R Zaa (R (R ZoJ (R (R (R (R (R ZDJ ZeV 75) ZBS 39) ZJK 104) ZFK 111) ZMA 46) 110) ZXL 122) 63) 123) (R ZDT ZaQ 43) 127) ZLP 91) ZaQ 43) ZrP 76) 112) Zlx 16) ZIJ 108
    have ZgV:= R ZRI (R ZOI (R (R (R (R (R ZjQ (R ZgQ (R ZhQ ZFR 22) 20) 23) ZeH 86) ZgH 84) Zyw 24) ZYG 87) 88) 95
    have ZhV:= R ZCJ (R ZEJ (R (R ZJF ZPJ 109) ZhF 79) 111) 75
    have ZiV:= R ZJF ZWF 79
    have ZjV:= R (R (R ZRU (R (R ZfV (R (R (R (R (R (R (R (R (R ZmJ (R ZoJ (R (R (R ZKw (R (R (R (R (R (R (R ZCJ (R ZDJ (R (R (R (R (R Zaa (R (R (R ZmQ (R (R ZJF (R ZyS (R (R (R (R ZXI (R ZsL ZwP 55) 119) ZbH 87) ZiH 120) ZNE 71) 88) 93) ZvK 79) 103) ZeP 32) (R (R ZAK (R (R ZzS (R (R ZUT ZiH 120) Zyw 24) 88) ZWF 95) 79) ZhP 103) 39) 63) ZoP 47) ZPJ 109) ZZL 128) ZwS 127) 111) 123) ZeP 32) ZmP 43) ZtF 80) ZpF 75) ZvF 92) ZrP 112) 76) ZNF 78) ZsU 10) 110) 74) Zlx 16) ZIJ 108) (R (R (R (R (R (R ZkQ (R ZcV (R (R (R (R (R ZCJ (R ZEJ (R (R ZnJ (R (R (R ZgV (R (R ZeK ZfP 102) ZOF 78) 94) ZPJ 109) ZMA 46) 110) ZpF 74) 111) 75) ZeP 32) ZmP 43) ZcG 80) ZrP 112) 76) 26) ZXL 123) ZgM 92) ZdM 128) ZFL 126) ZGL 90) 122) ZyT 28) ZIJ 108) ZlB 140) ZoB 148) ZxC 184) 176) ZZU 64) 48) (R (R (R (R ZRU (R (R ZfV (R (R (R (R (R ZKw (R ZcV (R (R ZmJ ZXL 122) ZsU 74) 123) 10) ZyT 28) Zlx 16) ZIJ 108) ZlB 140) 176) ZZU 64) 48) (R (R (R ZoJ (R ZnJ (R ZXT ZXL 123) 74) 122) (R (R (R (R ZOI (R (R (R (R (R (R ZzS (R (R ZhV (R (R ZmJ (R (R ZDJ (R ZiV ZPJ 109) 111) ZpF 75) 74) ZXL 122) 123) ZyS 93) 95) ZIJ 108) ZWH 92) ZmP 43) ZeP 32) ZOF 78) 94) (R (R (R (R (R ZCJ (R ZmJ ZpF 74) 75) ZdM 122) ZZL 123) ZIJ 108) ZmP 43) 128) ZeP 32) ZWH 92) 110) ZmP 43) 76) ZXE 88) ZWE 80) 104) ZIJ 108
    have ZkV:= R ZPw ZIS 140
    have ZlV:= R (R ZCJ (R ZFJ (R (R (R ZkV ZiP 47) ZFw 11) ZjP 112) 111) 43) Zlx 16
    have ZmV:= R (R (R (R ZkV ZQA 47) ZFw 11) ZjP 112) Zlx 16
    have ZnV:= R ZiC ZMB 54
    have ZoV:= R ZkB ZKA 46
    have ZpV:= R (R (R Zaa (R (R (R ZDJ ZQA 43) ZVA 111) ZET 75) 63) ZNL 91) ZML 127
    have ZqV:= R (R Zaa ZxK 127) ZVA 63
    have ZrV:= R (R (R ZEJ (R ZFJ (R (R ZET (R Zaa (R (R (R (R ZRI ZdN 128) ZEP 32) ZKH 92) ZzH 95) 127) 91) ZQA 63) 75) 43) ZpV 123) ZqV 111
    have ZsV:= R ZoV ZlB 176
    have ZtV:= R ZET ZzH 91
    have ZuV:= R ZRU (R (R (R (R ZoJ (R (R ZnJ (R (R (R ZrQ (R (R ZQU (R (R (R (R (R (R ZKw ZsV 140) Zlx 16) ZrV 47) ZMF 94) ZaG 80) ZDF 79) 78) (R (R ZrQ (R (R (R (R (R (R (R (R ZlV (R (R (R (R (R Zaa (R (R ZDJ (R (R ZoV (R ZrQ (R (R (R Zaa (R (R ZrQ (R ZkQ (R (R (R (R (R (R (R Zaa (R (R (R (R ZrQ (R ZkQ (R ZzS (R (R ZOI (R (R (R (R ZQD (R ZJF (R ZxI (R (R ZmQ (R (R (R ZpQ (R ZDL (R ZSR ZcL 54) 118) 120) ZdC 119) ZTB 56) 39) ZqK 103) 86) 109) 55) Zxz 30) ZWF 79) ZHz 31) 94) ZyS 93) 95) 26) 62) ZWH 92) ZcG 80) ZVA 47) 63) ZID 190) ZaE 191) (R (R (R Zty (R ZRz (R (R (R ZgQ ZqG 84) Zby 20) ZPO 82) 24) 18) Zqz 30) ZDz 31) 32) ZqB 154) ZsB 160) Zlx 16) 26) 62) ZWH 92) 63) (R (R (R (R ZpQ (R ZhQ ZnV 22) 56) ZeH 86) ZiH 120) Zyw 24) 88) ZxC 184) 62) 176) ZVA 47) 111) ZmV 43) 63) ZUL 128) ZVL 116) ZOL 59) ZML 127) 123) ZuF 68) ZpF 75) ZZE 78) Zlx 16) ZIJ 108) ZHL 58) ZsU 10) 62) ZFL 126) 76) 62) ZsU 10) ZFL 126) 74) ZQR 90) 122) ZyT 28) ZZU 64) ZIJ 108) 48
    have ZvV:= R ZEU ZNF 78
    have ZwV:= R ZRU (R ZuV (R (R (R (R (R (R (R (R (R (R ZeB (R (R (R (R ZKw (R ZLw (R (R ZcV (R (R (R (R (R (R (R (R ZmJ (R ZDJ (R Zaa (R (R (R (R (R (R (R ZkQ (R ZrQ (R ZPS (R (R (R Zlw (R (R ZTw (R (R ZAD (R ZSD (R (R (R ZSI ZHz 95) ZmI 94) Zqz 32) 31) 30) ZqD 61) 45) ZYw 141) 129) ZWw 29) Zzw 14) 93) 62) 26) ZPJ 109) ZUL 128) ZWL 92) ZHL 58) ZFL 126) ZGL 90) 63) 111) 122) ZpV 47) ZOL 59) ZML 127) ZEw 3) ZDw 15) ZGw 75) ZsU 74) 123) ZpT 43) 11) 10) ZlB 140) ZaE 191) ZID 190) 176) ZYF 79) ZcG 76) ZMK 112) ZVE 88) ZyT 28) Zlx 16) ZZU 64) ZIJ 108) ZMA 46) 110) 48
    have ZxV:= R ZgQ ZrG 84
    have ZyV:= R (R (R (R (R (R ZgQ (R ZpQ (R ZhQ (R ZjQ (R (R (R (R ZiC (R ZDx ZpC 148) 184) Zsx 19) Znx 18) ZMB 54) 23) 22) 56) 20) ZbH 87) ZeH 86) ZiH 120) ZgH 84) Zyw 24
    have ZzV:= R (R ZrQ (R (R ZkQ (R (R (R (R (R ZjM (R (R ZUI (R ZOI (R (R (R (R ZRz (R (R ZgQ (R (R ZpQ Zdy 56) ZUK 120) 84) Zby 20) 24) (R (R (R (R ZcV (R ZeB ZcP 112) 76) ZsB 176) ZSz 140) Zlx 16) 160) Zqz 30) ZIz 31) 32) 95) ZyV 88) 116) (R (R ZrQ (R (R ZkQ (R (R (R (R (R (R (R (R (R Zaa (R (R (R Zaa (R ZDJ (R (R ZOI (R ZRI (R (R (R (R (R (R (R ZpQ (R ZhQ (R ZMI (R (R (R ZJU ZIF 109) ZEF 78) ZMB 54) 93) 22) 56) ZtT 79) ZHz 31) ZbH 87) ZeH 86) ZiH 120) ZgH 84) 95) 88) (R (R (R (R (R (R ZUI (R (R ZtV (R (R (R ZeB (R (R (R ZRz (R ZQy (R (R ZxV ZQO 83) Zby 20) 19) 24) ZrB 155) ZsB 160) 176) ZcP 112) ZrF 68) 76) ZtT 79) 95) (R (R (R (R ZRz (R ZpQ (R ZjQ (R (R (R ZjC ZmE 64) ZUB 55) ZuC 184) 23) 56) 160) ZbH 87) ZiH 120) Zyw 24) 88) Zqz 30) ZDz 31) Zlx 16) ZGw 11) 32) 75) 63) (R (R (R ZkB (R (R ZpT (R ZCF (R (R ZOI ZTE 88) ZbP 32) 68) 76) ZlB 140) 176) ZQA 47) ZAJ 75) 43) (R Zaa (R ZrQ (R (R (R ZeB (R (R (R Zaa (R (R (R (R (R ZAK (R (R (R ZOI (R ZRI (R (R ZMI ZHz 31) ZbH 87) 95) 88) (R ZeB (R (R (R ZrQ (R (R ZdT (R (R (R (R ZRz (R ZpQ (R (R ZzL ZeJ 104) Zyw 88) 120) 24) ZQB 118) ZDS 56) Zqz 30) 54) ZDz 31) 62) ZsB 160) ZID 190) 176) 32) (R (R ZeB (R (R (R Zaa (R (R (R ZrQ (R (R ZeK (R (R (R Zaa (R ZyS (R ZRI (R (R (R (R ZpQ (R ZjQ (R ZQD ZUB 55) 23) 56) ZCI 31) ZbH 87) ZiH 120) 95) 88) 63) (R (R ZdT (R (R (R ZRz (R ZpQ (R (R ZzL ZbL 118) Zyw 88) 120) 24) ZmT 56) Zqz 30) 54) ZDz 31) 32) ZcJ 104) 102) ZEF 78) 62) ZPJ 109) ZVA 47) 63) ZsB 160) ZaE 191) 176) ZFK 112) 93) 103) ZMA 46) ZFK 112) ZPJ 109) ZVA 47) 63) (R (R ZRI (R ZUI (R (R (R ZRz Zyw 24) Zqz 30) ZDz 31) 88) 32) ZWF 95) 79) ZsB 160) 176) ZFK 112) ZMA 46) 62) 63) 111) 63) ZVL 116) ZNL 91) ZOL 59) ZML 127) Zlx 16) ZIJ 108) ZMA 46) ZHL 58) 26) ZGL 90) 62) ZFL 126) 123) Zlx 16) ZIJ 108) ZMA 46) 26) ZGL 90) 62) ZFL 126
    have ZAV:= R ZmQ ZYI 103
    have ZBV:= R ZAV ZRF 71
    have ZCV:= R (R (R (R (R ZcV (R (R ZkB (R ZeB (R ZrV (R (R (R ZFT (R ZFJ (R ZBV ZPA 39) 75) 43) ZJK 104) ZFK 111) 79) 112) 47) ZlB 176) 140) ZWL 123) ZWH 76) ZKH 91) Zlx 16
    have ZDV:= R (R ZYI (R ZZI (R (R ZsL ZkP 55) ZJE 87) 119) 71) ZgP 39
    have ZEV:= R ZyD ZLB 54
    have ZFV:= R (R (R ZgQ (R ZhQ (R ZOS Znx 18) 22) 20) ZeH 86) ZgH 84
    have ZGV:= R (R ZmT Zqz 30) ZDz 31
    have ZHV:= R Zaa (R (R (R ZJR (R ZjQ ZUB 23) 55) ZIU 87) ZHz 31) 63
    have ZIV:= R (R ZDJ ZmV 43) ZpF 75
    have ZJV:= R (R (R ZKw (R (R ZkB (R ZeB (R ZrV (R (R (R ZmQ (R ZYI ZIE 71) 103) ZJK 104) ZSA 39) 79) 112) 47) ZlB 176) 140) ZIV 76) Zlx 16
    have ZKV:= R (R (R (R ZkM (R ZmM (R (R (R (R ZmJ ZvV 74) ZeM 122) ZWH 76) ZQH 90) 116) 92) ZdN 128) ZML 123) ZIJ 108
    have ZLV:= R (R ZRU (R ZuV (R (R (R (R (R (R (R (R (R ZRU (R ZuV (R (R (R (R (R (R (R ZmJ (R (R (R (R ZkQ (R ZrQ (R (R ZzV (R (R (R (R (R ZeB (R Zaa (R ZpQ (R (R (R (R (R (R (R ZcV (R (R (R ZRU (R (R ZmJ (R (R (R ZuV (R (R (R (R ZzV (R (R (R (R ZeB (R (R ZcV (R (R (R (R Zaa (R ZEJ (R (R ZGU (R (R Zaa (R (R (R ZDV (R (R (R ZWI (R ZTI (R (R ZQD ZHz 31) ZkP 55) 95) 119) ZXE 88) ZOE 71) 104) ZgP 39) ZQC 59) 63) ZbP 32) 103) ZQA 47) 43) 63) ZdN 127) ZpN 120) ZaE 191) 76) ZlB 140) 176) ZrN 112) Zlx 16) ZUL 123) 128) ZCV 92) ZMA 46) ZwV 80) 110) ZjV 60) ZZU 64) 122) ZIJ 108) 48) ZyT 28) (R (R ZCJ (R (R (R ZPw (R (R (R ZTI (R (R Zaa (R ZrQ (R (R (R ZRy (R ZEV Zhy 30) 25) ZHz 31) ZMA 46) 62) 63) (R (R ZBD (R ZmC ZLD 55) 61) ZLB 54) 59) 95) ZGV 32) ZFV 88) 10) ZiF 91) ZGw 11) 75) (R (R (R (R (R (R ZmV (R ZCF (R (R (R ZTI (R ZgQ (R ZOS (R (R ZRy Zjy 25) ZHz 31) 18) 20) 95) ZDE 84) ZTE 88) 68) 10) ZbP 32) ZQC 59) ZzJ 75) ZWO 91) ZFw 11) 43) 111) 76) ZxC 184) ZoB 148) ZrB 155) ZlB 140) ZID 190) ZsB 160) 56) 63) 176) ZpN 120) ZUL 123) ZdN 127) ZrN 112) 128) ZCV 92) 62) 26) ZHL 58) ZFL 126) ZGL 90) 122) ZyT 28) Zlx 16) ZZU 64) ZIJ 108) ZjV 60) ZMA 46) 110) 48) ZwV 80) (R (R (R (R (R Zaa (R (R ZJV (R ZpQ (R (R (R (R (R ZeB (R (R (R ZKw (R (R ZiM (R ZOI (R ZUI (R (R (R ZgQ (R ZjQ (R (R ZER Zsx 19) Zby 24) 23) 20) ZIU 87) ZUK 84) 95) 32) 116) ZWH 92) 76) ZoB 148) ZlB 140) 176) ZpN 128) ZiH 88) ZPJ 109) ZFK 112) 120) 111) (R (R (R (R (R (R (R Zaa (R ZJV (R (R (R (R (R ZeB (R ZrQ (R (R (R (R ZKw (R (R (R ZkM (R ZkQ (R (R (R ZUI ZFV 88) ZHV 95) ZOL 59) 26) 123) ZaF 90) ZWH 92) 76) ZiN 128) ZoB 148) ZlB 140) 126) 176) (R Zaa (R (R (R (R (R (R (R (R (R ZeB (R (R (R (R ZKw (R (R (R (R ZkQ (R ZlV (R (R (R (R ZTI ZFV 88) ZHV 95) ZOL 59) ZGV 32) 123) 26) ZpF 75) ZaF 90) ZWH 92) 76) ZoB 148) ZlB 140) ZsB 160) 176) ZVA 47) ZPJ 109) ZFK 112) Zlx 16) ZIJ 108) ZMA 46) ZsU 10) ZNF 78) 63) 62) ZVA 47) ZPJ 109) ZFK 112) 111) 63) Zlx 16) ZIJ 108) ZMA 46) ZkJ 122) ZsU 10) ZNF 78) 56) 63) ZKV 127) ZNF 78) ZsU 10) ZkJ 122) 74) ZyT 28) Zlx 16) ZZU 64) ZIJ 108) ZjV 60) ZMA 46) 110) 48) ZwV 80
    have ZMV:= R ZiV ZbI 93
    have ZNV:= R (R (R (R (R (R (R (R (R (R ZkM (R ZiM (R (R ZgQ (R (R (R ZKw (R (R ZkB (R ZeB (R (R (R ZpV (R (R ZDJ ZBV 75) ZJK 104) 79) ZSA 39) ZyA 43) 112) 47) ZlB 176) 140) ZIV 76) (R (R (R (R (R ZeB (R (R (R ZKw (R (R ZPI (R (R (R ZRz Zby 24) ZDz 31) ZZO 30) 32) ZMV 95) 76) ZlB 140) ZsB 160) 176) ZPJ 109) ZFK 112) Zlx 16) ZOF 78) 111) 20) ZUK 84) 116) 123) Zlx 16) ZiH 88) ZpN 128) (R (R ZEU ZWH 76) ZQH 90) 92) ZsU 10) ZkJ 122) ZIJ 108) ZMA 46) ZOF 78
    have ZOV:= R (R ZkB (R ZeB (R (R (R (R (R ZmQ (R ZYI (R ZEJ (R ZpV ZIE 79) 123) 71) 103) ZJK 104) ZQA 43) ZVA 111) ZSA 39) 112) 47) Zlx 16
    have ZPV:= R ZrQ (R (R ZOV (R (R (R ZAD (R ZKw (R ZLw (R (R (R (R (R ZiT ZEw 3) ZDw 15) Zzw 14) ZqD 45) ZrD 29) 11) 10) 61) ZlB 140) ZID 190) 176) Zlx 16) 62
    have ZQV:= R ZhT ZcA 51
    have ZRV:= R ZTw (R (R Zlw ZQV 3) ZYw 129) 141
    have ZSV:= R (R ZRV ZrD 29) ZqD 45
    have ZTV:= R ZzL ZUE 104
    have ZUV:= R (R (R ZkB (R ZeB (R (R (R (R (R ZDJ (R (R ZJF ZhF 79) ZyS 93) 75) ZcP 32) ZTJ 109) ZQA 43) ZVA 111) 112) 47) Zlx 16) ZMA 46
    have ZVV:= R ZBx Znx 18
    have ZWV:= R ZgQ (R ZyS (R (R (R ZhQ ZVV 22) Zby 24) ZkI 86) 32) 20
    have ZXV:= R ZLV (R (R ZRU (R ZuV (R (R (R (R (R (R (R ZpQ (R (R (R Zaa (R (R ZKV (R (R (R (R ZkQ (R (R ZkB (R ZeB (R (R ZDT (R ZVU ZjP 76) 43) ZxK 111) 112) 47) (R ZrQ (R (R Zaa (R (R (R (R (R (R (R (R ZAD (R ZcV (R (R ZjM (R (R (R ZhV (R (R ZmQ (R (R (R ZWM ZuK 111) ZnP 125) ZhL 119) 103) ZXz 39) 43) ZWV 93) ZUK 84) 116) ZWH 92) 76) 61) ZoB 148) ZlB 140) ZID 190) ZOF 78) ZiH 88) ZpN 128) ZML 123) 127) Zxz 30) 62) 176) 26) ZHL 58) ZFL 126) ZAS 90) 122) ZML 123) 127) (R ZpQ (R (R (R ZuV (R ZLV (R (R (R ZRU (R (R (R (R (R (R (R ZmJ (R (R (R (R ZkQ (R ZrQ (R (R (R ZPV (R ZUV (R (R ZrQ (R ZpQ (R (R (R (R ZyD (R ZAD (R (R (R ZPw (R (R ZlV (R ZCF (R ZTV ZVL 116) 68) 123) ZGw 75) 11) (R ZpQ (R (R (R (R (R ZSV (R (R (R (R Zdx (R (R (R ZmQ (R ZjQ (R (R ZBL ZkL 119) ZeJ 104) 87) 103) Zow 23) Zpw 39) 7) ZGz 31) ZUA 47) ZVw 79) 15) Zzw 14) ZJw 11) Zlx 16) ZQB 118) 120) 10) ZQB 118) 61) 54) ZnB 143) ZID 190) Zlx 16) 120) 62) ZlB 140) 176) 76) (R (R (R (R ZcV (R (R ZkB (R ZeB (R ZrU ZQA 43) 112) 47) ZlB 176) 140) ZWL 123) ZWH 76) Zlx 16) 92) Zxz 30) 62) 26) ZHL 58) ZFL 126) ZGL 90) 122) ZNV 74) ZyT 28) ZZU 64) ZIJ 108) ZjV 60) ZMA 46) 48) ZwV 80) ZOF 78) 94) 110) ZiH 88) ZpN 128) 120) 63) ZpN 128) 120) ZyT 28) Zlx 16) ZZU 64) ZIJ 108) ZjV 60) ZMA 46) 110) 48) ZwV 80) 94
    have ZYV:= R (R (R (R (R ZFJ ZeV 75) ZIP 91) ZjP 76) ZJK 104) ZPA 39
    have ZZV:= R ZXV (R (R ZRU (R ZuV (R (R (R (R (R (R (R (R ZRU (R ZuV (R (R (R (R (R (R ZkB (R ZeB (R ZYV ZCA 111) 112) 47) (R (R ZXV (R ZuV (R ZLV (R ZRU (R (R (R (R (R (R (R (R ZcV (R ZPw (R (R (R ZmJ (R (R (R ZrQ ZEV 62) ZHL 58) ZFL 126) 122) ZsU 74) ZaP 30) 10) 76) ZlB 140) ZID 190) ZyT 28) Zlx 16) ZIJ 108) ZZU 64) ZMA 46) 48) 94) 110) 56) ZFw 11) 176) Zlx 16) ZZU 64) ZIJ 108) ZMA 46) 110) 48) (R (R (R (R Zaa (R (R ZkB (R (R (R ZLw (R ZPw (R (R (R (R ZCF (R (R (R (R ZgQ (R ZmQ (R ZUT Zcy 24) 39) 20) ZDV 103) ZDE 84) ZUE 104) 68) ZsU 74) ZlP 120) ZWH 92) 10) 76) ZxC 184) ZlB 140) 176) ZQA 47) 63) ZAJ 75) ZyJ 111) ZML 127) 123) ZFw 11) ZyT 28) Zlx 16) ZZU 64) ZIJ 108) ZMA 46) 110) 48) ZwV 80) 56
    have ZaW:= R ZXI ZJE 71
    have ZbW:= R ZRU (R (R (R (R ZuV (R (R ZLV (R (R ZXV (R (R (R ZEJ (R ZCJ (R (R (R (R ZeB (R ZJF (R (R (R (R (R (R (R ZrQ (R ZhQ (R ZmJ (R (R ZyD ZHL 58) ZMB 54) 122) 22) 62) ZhU 74) ZmI 30) ZkI 86) ZlI 126) ZID 190) ZYS 90) 93) 176) ZTF 79) ZPJ 109) ZFK 112) 75) 111) (R ZuV (R ZLV (R (R (R ZRU (R (R (R (R (R (R Zaa (R (R ZkB (R ZeB (R ZOV (R (R (R (R (R (R ZmQ (R ZYI (R ZUV ZNE 88) 71) 103) ZWH 92) ZJK 104) ZrN 128) ZVA 111) ZSA 39) 76) 112) 47) (R (R Zaa (R ZLV (R ZRU (R ZuV (R (R (R (R (R (R (R (R ZKw (R (R ZmJ (R (R (R (R ZkQ (R ZrQ (R ZPV Zxz 30) 62) 26) ZHL 58) ZFL 126) ZGL 90) 122) ZsU 74) 10) (R (R ZXV (R ZuV (R ZLV (R ZRU (R (R (R (R (R (R (R (R (R (R (R Zaa (R (R (R (R ZXV (R ZuV (R ZLV (R (R (R ZRU (R (R (R (R (R (R (R ZDJ (R (R (R (R (R (R ZRU (R (R Zaa (R (R ZuV (R (R (R (R (R (R (R ZXV (R ZLV (R (R (R (R (R (R (R (R (R (R (R (R Zaa (R ZmQ (R ZAK (R (R (R (R ZQD (R (R (R ZjQ (R (R ZzS (R (R (R ZrQ (R ZeK (R ZmJ (R (R (R ZkQ (R ZYE (R (R ZxI ZFE 86) Zxz 30) 70) 26) ZuF 68) ZaF 90) 74) 102) 62) ZUL 122) ZiN 126) 128) ZbH 88) 87) ZFz 23) ZDz 32) 31) ZVF 71) ZGF 93) ZTB 55) 79) 39) 63) ZMV 95) ZPJ 109) ZOF 78) (R (R (R ZJF (R ZkQ (R (R (R (R ZrQ (R ZhQ (R (R (R ZyD (R (R ZmJ (R (R ZkC (R (R (R (R ZjQ ZaW 87) ZVB 119) ZTB 39) ZoT 23) 55) ZNV 120) 74) ZFC 122) 58) Zay 24) ZLB 54) 22) 62) ZmI 30) ZkI 86) ZlI 126) 26) 93) ZYS 90) ZvK 79) 103) ZyT 28) ZZU 64) ZIJ 108) ZjV 60) ZMA 46) ZwV 80) ZOF 78) 94) 56) ZOL 59) ZID 190) ZaE 191) ZxC 184) ZFK 112) ZPJ 109) 110) ZVA 47) 63) ZML 127) 48) (R (R (R (R ZCF (R (R (R (R ZPw (R ZkQ (R (R ZmQ (R ZAK (R (R (R ZUD (R ZQD (R (R (R (R (R (R ZzS (R ZjQ (R (R (R ZUG (R ZTG (R ZrQ (R ZlG (R (R ZxI (R Zvy (R (R (R ZqG (R ZkC Zcy 24) 20) ZvD 54) ZCG 82) 58) 86) Zxz 30) 84) 62) 83) 85) ZYL 116) ZiN 126) 87) 128) ZCy 25) ZHy 19) ZFz 23) ZDz 32) ZtL 119) 31) 61) ZGF 93) ZTB 55) 79) 39) (R (R (R (R (R ZeK (R ZJF ZlI 93) 126) ZvK 79) ZcJ 102) ZOF 78) ZPJ 109) 103) 26) 11) ZaF 90) ZNV 120) ZsU 10) 74) ZXE 88) ZUE 68) ZOE 71) 104) ZMV 95) ZVA 47) ZPJ 109) ZFK 112) 111) ZyT 28) Zlx 16) ZZU 64) ZIJ 108) ZjV 60) ZMA 46) 48) ZwV 80) ZOF 78) 94) 110) 56) ZZV 43) ZOL 59) ZNL 91) 63) ZML 127) ZaE 191) ZlB 140) ZqB 154) ZxC 184) ZWH 92) (R (R ZmJ (R (R (R (R ZkQ (R ZrQ (R ZEV Zxz 30) 62) 26) ZHL 58) ZFL 126) ZGL 90) 122) ZpF 74) 75) ZIJ 108) ZZU 64) ZMA 46) 48) 94) 110) 56) ZID 190) 76) ZlB 140) ZyT 28) Zlx 16) ZIJ 108) ZZU 64) ZMA 46) 110) 48) 94) 63) ZML 127) 176) 63) ZML 127) Zlx 16) ZZU 64) ZIJ 108) ZMA 46) 48) ZwV 80) ZOF 78) 94) 110) 123) ZZV 43) 56) ZOF 78) 94) ZMA 46) 110) Zlx 16) ZZU 64) ZIJ 108) 48
    have ZcW:= R (R ZlV ZpF 75) ZsU 10
    have ZdW:= R (R (R ZlQ (R (R (R (R ZkQ (R ZrQ (R (R ZMz (R ZaT (R (R (R (R (R (R ZpQ (R ZgQ (R ZjQ (R Zaa (R (R (R ZyD (R (R ZDL ZbN 128) ZQB 118) 54) ZiL 119) ZUK 116) 127) 87) 84) 120) ZDz 63) ZWx 23) Zby 20) Zdy 56) Zyw 88) 31) 24) Zqz 30) 62) 26) ZHL 58) ZFL 126) ZGL 90) 32) ZsB 160) ZID 190
    have ZeW:= R (R (R (R (R ZOw ZbV 11) ZpT 43) ZcW 76) ZsU 10) Zlx 16
    have ZfW:= R (R ZgB ZqV 47) ZFK 112
    have ZgW:= R (R (R (R ZEJ (R ZkB (R ZeB ZYV 112) 47) 43) ZfW 111) ZMA 46) Zlx 16
    have ZhW:= R (R ZlQ (R ZRU (R (R (R (R (R (R (R ZoJ (R (R ZnJ (R (R (R ZkQ (R (R (R ZeW (R ZrQ (R (R ZQU (R (R (R (R ZMz (R ZaT (R Zvy (R (R (R (R (R (R (R ZpQ (R ZgQ (R ZjQ (R Zaa (R (R (R (R ZCJ (R ZFJ (R (R ZfB ZCA 47) (R (R ZAL ZeN 128) ZhJ 104) 112) 111) 43) ZiL 119) ZUK 116) ZET 75) 127) 87) 84) 120) ZEy 91) ZDz 63) ZWx 23) Zby 20) Zdy 56) Zyw 88) 25) 31) 24) ZDF 79) Zyy 154) ZSz 160) 78) Zqz 30) 62) 140) ZcW 76) ZsU 10) 26) ZHL 58) ZFL 126) 74) ZQR 90) 122) ZgW 110) (R (R ZRU (R (R (R (R (R (R (R ZnJ (R ZmJ (R ZdW ZMA 46) 122) 110) ZeW 74) ZlB 140) ZyT 28) Zlx 16) ZZU 64) ZIJ 108) 48) ZbW 96) 176) ZyT 28) Zlx 16) ZZU 64) ZIJ 108) 48) 32) ZbW 96
    have ZiW:= R ZDL ZZK 118
    have ZjW:= R ZRU (R (R (R (R (R (R ZlQ (R ZhW (R (R Zaa (R (R (R ZnJ (R ZmJ (R (R (R (R (R (R (R (R ZkQ (R ZrQ (R (R ZaT (R ZOV (R ZeB (R ZkB (R (R (R (R ZyD (R ZmQ (R ZYI (R (R (R ZpQ (R (R (R (R (R ZEJ (R ZzL ZVL 116) 123) ZpP 118) ZJK 104) ZFK 111) ZjP 43) 120) ZNE 88) ZOU 56) 71) 103) 54) ZSA 39) ZJK 104) ZGD 190) 47) 112) 76) 160) Zqz 30) 62) 26) ZfW 111) ZdW 176) ZUL 128) ZHL 58) ZFL 126) ZGL 90) ZMA 46) 122) 110) (R (R ZlQ (R ZhW (R (R Zaa (R (R (R ZRU (R (R (R (R (R (R (R (R ZhW (R (R Zaa (R ZRU (R (R (R (R (R (R (R (R ZlQ (R ZhW (R (R Zaa (R (R ZRU (R (R (R (R (R ZoJ (R (R (R ZkQ (R ZrQ (R (R ZaT (R (R ZKw (R ZIV (R ZoV ZVA 47) 111) 76) ZSz 140) 160) Zqz 30) 62) 26) ZFL 126) ZQR 90) 122) ZyT 28) Zlx 16) ZZU 64) ZIJ 108) 48) ZDz 31) 63) ZML 127) 123) 32) ZbW 96) ZsU 10) (R (R (R ZOV ZIV 76) ZfW 111) ZMA 46) 110) ZyT 28) Zlx 16) ZZU 64) ZIJ 108) 48) 63) ZML 127) 123) ZsU 10) (R (R (R (R ZaT (R ZNz (R (R (R (R (R (R ZpQ (R ZgQ (R ZjQ (R ZhQ (R (R ZKw (R (R ZIV (R ZkQ (R (R (R (R ZrQ (R ZiW ZhN 128) 126) Zqz 62) ZVS 119) ZVA 47) 26) 111) ZaF 90) 76) ZUK 116) 86) 87) 84) 120) ZZx 22) ZWx 23) Zby 20) Zdy 56) Zyw 88) 24) 30) ZlB 140) ZaE 191) ZsB 160) 176) ZsU 10) ZyT 28) Zlx 16) ZZU 64) ZIJ 108) 48) ZOL 59) ZDz 31) 63) ZML 127) 123) 32) ZbW 96) 74) ZDz 31) 63) ZML 127) 123) 32) ZbW 96) ZZU 64) ZIJ 108) ZyT 28) Zlx 16) 48
    have ZkW:= R (R ZqQ (R (R (R ZWC (R (R ZgW (R ZeB (R (R ZTL ZXO 91) ZuP 127) 112) 123) ZkD 176) 188) ZKC 59) Zlx 16) 60) ZMA 46
    have ZlW:= R (R ZNz ZBz 31) ZWx 24
    have ZmW:= R (R ZMz ZZx 24) Zsz 30
    have ZnW:= R (R ZLw (R ZwS ZGw 75) 11) ZpT 43
    have ZoW:= R (R ZnW (R ZqQ (R (R (R ZgW (R ZWC ZQL 59) 123) ZbD 188) ZlB 176) 60) 140) Zlx 16
    have ZpW:= R ZRU (R (R ZqQ (R (R (R ZnJ (R ZmJ (R (R (R ZrQ (R (R (R (R Zaa (R (R ZWC (R (R (R (R ZcV (R (R ZDJ ZKT 75) ZfW 111) 123) ZpT 43) ZkD 176) ZbD 140) 188) ZKC 59) 63) ZoW 127) (R (R ZqQ (R ZrQ (R (R ZLL (R (R (R Zaa (R (R (R ZgW (R ZeB (R (R (R (R (R (R (R (R ZwS (R (R (R (R ZqQ (R ZWC (R (R (R ZrQ (R (R ZlQ (R ZMT (R (R (R ZhQ (R (R ZAL (R (R ZjQ ZlW 23) ZiL 87) 119) ZfH 88) 86) ZqP 56) ZCS 22) 120) 32) Zlx 16) 62) ZgD 160) ZKD 190) 188) 60) (R (R (R ZRI ZYS 94) ZnS 95) ZcP 32) 96) ZsF 92) ZhF 79) 75) ZjP 43) ZYJ 78) ZJK 104) ZTJ 109) ZMK 80) ZLK 128) ZQL 59) 112) 123) Zlx 16) ZMA 46) 127) ZkW 63) (R ZTC ZkD 188) 176) 90) ZDC 58) 62) 60) ZrJ 126) 76) ZDC 58) 62) ZrJ 126) ZMA 46) 122) 110) ZyT 28) Zlx 16) 60) ZjW 124) 48
    have ZqW:= R ZoJ (R ZuU ZJL 126) 122
    have ZrW:= R ZlQ ZlW 32
    have ZsW:= R (R (R ZUC (R (R (R (R (R ZAR (R Zaa ZXU 127) 47) ZNC 123) ZMC 43) ZKC 63) ZOT 112) 59) ZbD 188) ZlB 176
    have ZtW:= R ZTL (R (R ZfB ZXO 112) ZVA 47) 91
    have ZuW:= R ZRU (R (R ZqQ (R (R (R ZpW (R (R (R ZpW (R (R ZRU (R (R ZqQ (R (R (R ZKw ZsW 140) ZyT 28) Zlx 16) 60) ZjW 124) 48) ZsU 10) 74) (R ZcW (R (R (R (R ZkQ (R (R (R (R ZWC (R (R ZPw (R (R (R ZDJ (R Zaa ZtW 63) 111) ZwS 127) ZFw 43) 11) ZbD 140) 188) ZqW 58) (R ZqQ (R (R (R ZqQ (R (R ZWC (R (R (R Zaa (R ZPw ZVT 11) 127) ZbD 140) ZkW 63) 188) Zlx 16) 60) (R (R ZrQ ZCC 62) ZaV 126) 58) Zlx 16) 60) 110) (R ZqQ (R ZdS ZNC 59) 60) 176) 26) ZNC 59) ZpF 75) ZaF 90) 123) 76) ZsU 10) 74) ZyT 28) Zlx 16) 60) ZjW 124) 48
    have ZvW:= R (R (R (R ZSJ ZoM 125) ZVJ 110) ZrK 111) ZXw 45
    have ZwW:= R (R ZFS ZvF 92) ZtF 80
    have ZxW:= R ZRU (R (R ZqQ (R (R (R ZuW (R (R (R (R (R (R ZrQ (R ZpQ (R ZlQ (R Zaa (R (R (R (R ZRU (R (R ZqQ (R ZuW (R (R ZrQ (R (R Zaa (R (R (R ZlQ (R (R ZpQ (R (R (R (R (R (R ZnJ (R (R (R ZnJ (R ZlQ (R (R ZnJ (R ZlQ (R ZQU (R ZsS ZtF 80) 76) 96) 74) (R (R ZkS ZMF 94) ZKF 80) 78) 96) 74) (R (R ZKw (R ZQU (R (R (R (R (R ZQI (R (R (R (R (R ZjQ (R ZwS (R (R (R ZaI (R (R ZQy (R (R (R ZgQ (R ZpQ (R ZUR (R ZDL (R (R (R ZtG ZQS 82) ZZK 86) ZUE 68) 118) 104) 120) 84) ZcS 83) Zsx 20) 19) ZMC 59) 84) (R (R ZFJ ZNM 123) ZQM 111) 119) ZFw 11) 43) 23) ZtV 75) ZKI 31) ZGI 87) ZDH 91) 95) ZMF 94) ZKF 80) ZDF 79) ZUy 155) 78) 140) ZvF 76) 92) ZsU 10) 74) ZQR 90) ZyT 28) Zlx 16) ZzE 128) ZiH 88) 120) ZvE 56) 96) ZyE 32) ZvW 109) 127) ZjE 63) 126) ZpE 62) 64) 60) ZjW 124) 48) (R (R (R (R (R ZmJ (R (R (R (R ZKw (R ZEU (R (R (R ZiB (R ZQI (R ZSI (R (R (R (R ZUR (R (R (R ZwS (R ZmQ ZPA 39) 43) ZhL 103) ZET 75) 119) ZEH 91) ZYF 79) ZWE 104) 92) 80) 47) ZpI 94) ZlB 176) 90) 140) ZwW 76) ZsU 10) ZnS 95) 74) ZXJ 112) ZcK 78) ZrJ 122) ZMA 46) 110) ZvW 109) ZiH 88) 127) 96) 120) 126) ZzE 128) ZjE 63) ZyE 32) ZvE 56) ZpE 62) 64) ZyT 28) Zlx 16) 60) ZjW 124) 48
    have ZyW:= R ZnW Zlx 16
    have ZzW:= R ZeB ZlB 176
    have ZAW:= R (R (R ZPI (R ZUI (R (R (R (R (R (R (R ZhQ (R (R ZRz (R (R (R ZjQ (R (R (R ZJF (R (R (R ZTM (R ZUG (R ZtM (R ZAG ZDP 21) 61) 85) 125) ZHE 71) ZwK 111) 79) (R (R ZTM ZrK 111) ZQJ 125) 109) ZiL 119) 87) ZBz 23) ZDz 63) 31) ZZx 24) 22) ZpI 126) ZjI 93) ZnI 86) Zzz 30) ZOF 78) ZyE 64) 94) 32) ZiH 88) ZfN 128
    have ZBW:= R (R (R ZQR (R ZRU (R (R ZqQ (R (R (R (R (R (R (R ZqQ (R (R ZyW (R (R (R ZAW (R (R (R ZQI (R (R (R (R ZwS (R ZEJ (R ZET ZTF 79) 111) 75) ZNS 123) ZMS 43) ZyE 64) 32) ZuH 94) ZEH 91) 92) ZbD 188) ZSz 160) 140) Zlx 16) 60) ZiH 88) ZfN 128) (R (R (R ZmJ (R ZPI (R ZAW (R (R (R ZTC ZgD 188) ZyE 64) ZKL 58) 160) 32) 122) ZPH 92) ZaF 74) 76) (R (R (R ZRU (R ZQR (R (R ZxW (R (R ZqQ (R (R (R (R (R (R (R ZSI (R (R ZyW ZzW 140) ZyE 64) 32) (R (R ZRU (R ZQR (R (R (R ZqQ (R (R (R (R ZrQ (R (R ZES (R ZoW (R (R (R ZKw (R ZmJ ZsU 74) 10) ZKL 122) ZlB 140) 58) 176) ZpE 64) 62) ZpI 126) ZyT 28) Zlx 16) 60) ZjW 124) ZMK 112) 110) 48) ZcG 76) 94) (R ZVK ZOH 84) 92) ZcG 76) ZMK 112) ZyT 28) Zlx 16) 60) ZjW 124) 116) ZMA 46) 110) 48) ZiH 88) ZfN 128) 80) ZyT 28) Zlx 16) 60) ZjW 124) 48) 110) ZiH 88) ZfN 128
    have ZCW:= R ZTC ZjS 188
    have ZDW:= R ZPw ZsU 10
    have ZEW:= R ZwS (R ZCF (R ZDW ZFw 11) 74) 43
    have ZFW:= R ZkQ (R ZqQ (R ZnJ (R ZmJ (R (R ZLL ZEC 58) ZrJ 126) 122) 110) 60) 26
    have ZGW:= R (R ZRU (R ZqQ (R (R (R ZFW (R (R ZEU (R ZyW (R (R (R (R (R (R ZuU (R (R ZTC (R ZVC (R (R (R (R ZpQ (R ZwS (R ZaS (R ZET ZvH 91) 92) 75) 120) ZMC 43) ZyE 32) ZvE 56) 59) 64) ZqW 58) 126) ZbD 188) ZMF 94) ZKF 80) ZNF 110) ZDF 79) 140) 78) (R ZqQ (R (R (R (R (R (R (R ZwS (R ZEW (R (R (R (R ZVC (R ZtS (R (R (R ZrQ (R ZpQ (R (R ZFS ZnS 95) ZvW 109) 120) 126) ZvE 56) ZHC 62) 64) 58) ZbD 188) ZbP 32) ZMC 59) 140) 43) ZZE 78) ZvF 92) ZuF 68) ZpF 75) ZcG 80) Zlx 16) 60) 76) 74) (R ZxW (R (R ZXK (R ZQR (R (R ZqQ (R ZRU (R ZBW (R (R (R (R (R ZBW (R (R (R (R (R ZQR (R ZRU (R ZqQ (R (R (R (R ZqQ (R (R ZwS ZMS 43) ZtV 75) 60) (R (R (R (R ZmJ (R ZOI (R (R (R ZYS (R ZrQ (R ZTC (R (R ZES ZkD 176) ZTJ 112) 188) 62) 109) ZKL 58) ZIL 126) 94) 122) ZPH 92) ZcG 80) ZaF 74) 76) ZyT 28) Zlx 16) 60) 48) 110) ZiH 88) ZfN 128) ZII 79) (R (R (R ZqQ (R ZRU (R (R (R (R (R (R ZwS ZLS 43) ZtV 75) (R ZqQ (R (R ZQR (R (R (R (R (R ZmJ (R ZCW ZKL 58) 122) ZcP 112) ZaF 74) Zlx 16) ZMA 46) 110) ZyE 64) 60) 76) ZyE 64) ZyT 28) Zlx 16) 48) 60) ZjW 124) ZII 79) 32) 95) ZjW 124) (R (R ZrQ (R (R ZJF ZcK 78) ZvW 109) 126) ZpE 62) 64) ZII 79) ZBI 93) 95) 48) 60) ZjW 124) 110) 120) ZjW 124) 116) 90) ZyT 28) 60) 48) ZjW 124
    have ZHW:= R ZPw (R (R ZnJ (R ZeB ZMA 46) 110) ZsU 74) 10
    have ZIW:= R (R ZHW ZjP 112) ZFw 11
    have ZJW:= R ZmJ (R ZFW ZKL 90) 122
    have ZKW:= R ZRU (R (R ZqQ (R (R (R (R Zaa (R (R (R ZUC (R (R (R (R ZnJ (R (R (R (R ZRT (R (R ZjB ZFK 112) ZVA 47) 111) ZkW 76) ZMA 46) ZJW 58) 110) (R ZqQ (R Zaa (R (R (R (R (R ZPw (R ZKw (R (R (R ZCJ (R ZDJ ZtW 111) 123) ZGw 75) ZFw 43) 76) 11) ZsU 10) Zlx 16) ZjE 64) ZKC 59) 63) 60) 74) ZkD 176) ZbD 140) 188) ZKC 59) ZjE 64) 63) (R (R ZRU (R ZqQ (R (R (R ZlQ (R (R (R (R ZqQ (R ZRU (R (R ZlQ (R (R (R (R ZTC (R (R (R (R ZyW (R (R (R ZRU (R (R (R ZqQ (R (R ZlQ (R (R ZTC (R (R ZyW (R (R (R ZwS ZIW 43) (R (R ZRU (R (R (R ZqQ (R (R ZlQ (R (R ZTC (R (R (R ZjQ (R ZpQ (R (R (R (R ZyW (R (R (R (R (R ZnJ (R (R (R ZrQ (R (R (R (R ZeB (R (R (R (R ZBL (R ZJF (R (R (R ZBD (R ZTM ZsP 125) 61) ZLI 95) ZpP 54) 93) 118) ZYJ 78) ZJK 104) ZLK 128) 112) ZkW 63) (R (R ZqQ (R (R (R (R (R ZeB (R (R (R ZyW (R (R ZhV ZNS 123) ZtS 43) 76) ZkD 188) ZlB 140) 176) ZTJ 112) ZFF 78) ZIF 93) Zlx 16) 60) ZMA 46) 109) ZfW 111) 62) ZaV 126) ZMA 46) 110) ZhF 79) ZpF 74) ZKD 190) ZkD 176) 76) ZbD 140) ZcH 88) ZiL 119) 120) 87) ZrW 23) ZgD 160) 188) ZyE 64) 32) ZGW 96) 60) ZjW 124) Zlx 16) 48) ZyT 28) 75) ZkD 176) 76) ZbD 140) 188) ZyE 64) 32) ZGW 96) 60) ZjW 124) Zlx 16) 48) ZyT 28) (R (R (R ZwS (R (R ZnJ (R (R ZeB (R (R ZiC ZqP 120) ZOU 54) 112) ZMA 46) 110) ZpF 74) 75) (R ZRU (R (R ZIW ZyT 28) Zlx 16) 48) 43) Zdy 24) 56) 76) ZmD 184) ZkD 176) ZbD 140) 188) ZyT 28) Zlx 16) ZyE 64) 32) ZGW 96) 48) 60) ZjW 124) (R ZJW (R (R (R ZyW (R (R (R (R ZEW ZvF 92) ZtF 80) ZuF 68) ZpF 75) 76) Zlx 16) ZsW 140) 74) 58) ZyE 64) 32) ZGW 96) ZyT 28) 60) 48) ZjW 124) 127) ZyT 28) Zlx 16) 60) ZjW 124) 48
    have ZLW:= R (R ZkQ ZEC 26) ZKL 90
    have ZMW:= R (R (R (R ZrQ (R ZyR (R (R (R (R ZtQ (R ZyQ (R (R ZuQ (R (R ZvQ (R (R ZwQ (R (R ZxQ (R (R ZAQ (R (R ZCQ (R (R ZFQ (R (R ZHQ (R (R ZJQ (R (R ZLQ (R (R ZNQ (R (R ZPQ (R (R ZSQ (R (R (R ZVQ (R (R ZXQ (R (R ZZQ (R (R ZbR (R (R ZdR (R (R ZfR (R (R ZhR (R (R (R ZBQ (R ZjR (R (R ZRQ ZSw 29) ZGF 93) 45) 79) ZlR 301) ZEQ 271) 876) ZGQ 736) 866) ZIQ 747) 856) ZKQ 757) 846) ZMQ 767) 836) ZOQ 777) 826) ZQQ 787) 816) ZTQ 797) ZUQ 285) 806) ZWQ 807) 796) ZYQ 817) 786) ZaR 827) 776) ZcR 837) 766) ZeR 847) 756) ZgR 857) 746) ZiR 867) 735) ZkR 877) 725) ZmR 887) 714) ZoR 897) 704) ZsR 908) 693) ZuR 919) 683) ZxR 929) 270) 672) ZzR 939) ZVJ 109) ZcK 78) 313) 126) ZAC 57) ZCC 62) Zzw 14
    have ZNW:= R ZmQ (R ZaW ZeJ 104) 103
    have ZOW:= R (R ZqQ (R Zaa (R (R (R ZRU (R (R ZKW (R (R (R ZUC (R ZqQ (R Zaa (R (R (R (R (R (R (R (R ZKw (R ZLw (R ZeB (R ZAR (R (R (R (R (R (R (R (R (R ZBJ (R ZTL (R (R ZsQ (R Zaa (R Zlw (R (R (R ZtQ (R ZTw (R ZdA (R ZuQ (R (R (R (R ZvQ (R ZtR (R ZyR (R ZTD (R ZwQ (R (R (R ZxQ (R (R (R ZzQ (R (R ZjR (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZBQ (R ZyQ ZDF 78) 79) ZAQ 270) ZDQ 271) ZCQ 725) ZFQ 735) ZHQ 746) ZJQ 756) ZLQ 766) ZNQ 776) ZPQ 786) ZSQ 796) ZVQ 806) ZXQ 816) ZZQ 826) ZbR 836) ZdR 846) ZfR 856) ZhR 866) ZlR 876) ZmR 887) ZoR 897) ZqR 908) 301) ZvR 918) 724) ZxS 109) ZxR 929) 714) ZuD 125) ZzR 939) 704) 61) 313) 309) 693) ZCB 55) ZwB 57) ZvB 53) 683) 51) 29) 672) ZeA 163) ZYw 141) 129) 63) 259) ZLy 31) 91) 123) ZVA 111) ZSA 39) ZGA 45) Zbx 14) ZMA 110) ZEw 3) ZDw 15) ZGw 75) 47) 46) 11) 10) ZpT 43) ZkD 176) ZbD 140) ZcE 191) Zlx 16) ZjE 64) ZKC 59) 63) 60) 188) ZJJ 76) ZHJ 112) 108) ZjE 64) 48) ZyT 28) ZKC 59) 63) 60) ZjW 124
    have ZPW:= R (R ZZI ZeJ 104) ZhL 119
    have ZQW:= R ZmQ (R ZPW ZuK 111) 103
    have ZRW:= R ZZI (R ZWI ZOE 71) 104
    have ZSW:= R ZOW (R ZRU (R ZKW (R (R (R (R ZqQ (R (R (R (R ZUC (R (R (R ZLw (R ZAR (R (R (R (R ZBJ (R ZmQ (R ZRW ZOM 119) 103) 123) ZSA 39) ZxK 111) ZGw 75) 47) 11) ZkD 176) ZbD 140) 188) ZLS 43) ZyT 28) Zlx 16) 60) ZjW 124) ZHJ 112) ZJJ 76) 108) 48) 127
    have ZTW:= R (R ZlJ ZLW 122) ZsU 74
    have ZUW:= R ZmC ZjA 54
    have ZVW:= R ZQI ZsI 94
    have ZWW:= R ZuR (R (R ZxR (R ZtR (R (R ZyR ZxB 57) ZzR 313) 53) 939) ZwR 309) 929
    have ZXW:= R ZsQ (R ZMU (R (R ZtQ (R ZjR (R ZuQ (R (R ZvQ (R (R ZwQ (R (R ZxQ (R (R ZzQ (R (R ZDQ (R (R ZFQ (R (R ZHQ (R (R ZJQ (R (R ZLQ (R ZNQ ZPQ 786) 776) ZSQ 796) 766) ZVQ 806) 756) ZXQ 816) 746) ZZQ 826) 735) ZbR 836) 724) ZdR 846) 714) ZfR 856) 704) ZhR 866) 693) ZlR 876) 683) 301) 672) ZRw 45) 14) 259
    have ZYW:= R ZOW (R ZRU (R ZKW (R (R (R ZqQ (R (R (R (R ZOW (R (R ZRU (R (R ZKW (R (R (R (R (R (R ZOW (R ZRU (R ZKW (R (R (R (R ZqQ (R (R (R (R ZmQ (R (R ZUC (R (R (R (R ZKw (R ZLw (R (R ZeB (R ZAR (R (R (R (R (R (R (R (R (R Zlw (R ZlJ (R ZMU (R (R (R ZTw (R (R (R (R ZpQ ZUW 56) (R ZqQ (R (R ZUC (R (R Zlw (R (R (R (R ZeB (R (R (R (R (R (R ZdV (R (R (R (R (R ZhQ (R (R ZhQ (R (R (R (R Zww (R (R ZgQ (R (R ZDL Zcy 56) ZVK 116) 20) (R (R Zwy (R (R (R (R ZyB ZJB 53) ZzC 57) Zlz 61) Zkz 21) 30) (R (R Zqx ZRS 82) ZAx 20) 18) 84) 24) ZkA 6) ZjA 54) ZfH 88) 86) ZZK 118) 86) (R (R (R (R (R Zwy (R (R ZgQ (R ZRR (R (R (R (R ZjQ (R ZlQ (R (R (R ZTM (R ZQI ZvM 94) 125) ZPS 80) ZGI 95) 96) 87) ZZx 32) ZhH 88) ZeT 23) 24) 84) Znx 20) 18) Znz 30) ZWw 93) ZYM 128) ZIL 90) 22) ZIL 90) ZYM 128) ZvW 109) 126) ZaD 136) ZeD 154) ZlD 181) ZnD 185) ZYz 51) 46) ZkD 176) ZzB 177) Zrx 146) 129) ZZz 3) 188) ZLW 58) 60) 120) Zey 25) ZwA 41) 29) ZxA 169) ZYw 141) 26) 122) 129) ZpA 55) ZoA 37) Zbx 14) ZGA 45) ZMA 110) ZqA 7) ZDw 15) ZsU 74) 47) 46) ZZz 3) 11) 10) ZmD 184) ZkD 176) ZbD 140) 188) ZJS 43) 39) (R ZqQ (R ZRW (R ZUC (R (R ZAR ZrA 47) ZkD 176) 188) 39) 60) 103) ZyT 28) Zlx 16) 60) ZjW 124) ZHJ 112) ZJJ 76) 108) 48) 127) ZSW 63) (R (R ZqQ (R (R ZpQ (R (R ZUC (R (R (R (R ZLw (R ZeB (R ZAR (R (R (R (R Zlw (R (R ZZA (R ZUW ZXB 55) 39) ZcB 175) 129) ZGA 45) ZEw 3) ZDw 15) 47) 46) 11) ZmD 184) ZkD 176) ZbD 140) 188) ZLS 43) 56) Zlx 16) 60) (R ZQW (R (R ZjQ (R (R (R ZqQ (R (R (R ZUC (R (R (R (R (R ZrW (R ZKw (R ZLw (R (R ZeB (R ZAR (R (R (R (R Zlw (R (R (R (R ZBJ (R (R (R (R ZTw (R (R (R ZdV (R (R (R (R Zww (R ZhQ (R ZVW ZWx 32) 86) 24) ZPS 80) ZeT 22) ZkA 6) 126) ZWw 93) ZxS 109) 29) ZHM 125) ZNM 95) ZYw 141) 123) Zbx 14) ZGA 45) ZMA 110) 129) ZDw 15) ZGw 75) ZiH 88) 47) 46) ZZz 3) 11) 10) 96) ZkD 176) ZaD 136) ZbD 140) ZgD 160) 188) ZuL 128) ZJS 43) 60) Zlx 16) Zqw 7) 23) ZiL 87) 39) 120) 119) ZSW 63) ZJJ 76) ZHJ 112) 108) ZjW 124) 48) ZyT 28) 127) (R (R ZfB ZdS 176) ZxK 47) 111) ZyT 28) Zlx 16) 60) ZjW 124) ZHJ 112) 108) 48) 127
    have ZZW:= R ZtV ZSF 79
    have ZaX:= R (R ZsQ (R ZqQ (R ZTC (R (R ZlJ (R ZXW ZMW 26) 110) ZLW 122) 58) 60) 259) ZsU 74
    have ZbX:= R (R (R ZlJ (R ZrQ (R ZEU (R ZpS ZnH 92) 90) 126) 74) ZCC 62) ZLW 122
    have ZcX:= R ZOW (R ZQW (R (R ZqQ (R ZYW (R (R (R (R ZRU (R ZKW (R (R (R (R (R (R (R (R ZqQ (R ZYW (R (R ZpR (R (R (R (R (R ZOW (R ZRU (R ZKW (R (R (R (R (R (R (R ZBJ (R ZSM ZZW 95) 75) (R (R (R (R ZfB (R (R (R ZKw (R ZLw (R (R (R (R ZTC (R ZBQ (R ZsQ (R (R ZlJ (R (R (R ZXW ZmR 887) ZMW 26) ZoR 897) 110) ZLW 122) 259) 271) 58) ZEw 3) ZDw 15) ZsU 74) 11) 10) ZkD 188) ZlB 140) 176) ZwK 79) ZxK 47) ZrK 109) 111) (R ZOW (R ZQW (R ZYW (R ZRU (R ZKW (R (R (R (R (R (R (R ZrQ (R ZqQ (R (R ZES (R (R (R ZKw (R ZTC (R (R (R ZlQ (R (R (R ZLw (R (R (R ZaT (R ZMU Zax 14) 30) ZKy 31) ZZz 3) 11) ZlB 140) ZsB 160) 32) ZsU 74) ZCC 26) 58) 10) ZkD 188) ZlB 140) 176) Zlx 16) 60) 62) ZfN 96) ZYM 126) ZyT 28) ZjW 124) ZHJ 112) ZJJ 76) 108) 48) 59) 39) 127) 128) ZyT 28) Zlx 16) ZHJ 112) ZJJ 76) 108) 48) 127) ZKC 63) ZMC 43) ZNC 123) ZsR 908) 307) ZLC 51) 59) 60) ZjW 124) ZWW 919) (R (R (R (R ZjQ (R (R (R (R ZRU (R (R (R ZqQ (R ZKW (R (R ZOW (R ZQW (R (R ZjQ (R (R (R (R (R ZYW (R (R ZyR (R (R (R (R ZpR (R (R (R (R ZfB (R (R (R (R (R ZKw (R ZLw (R ZtA (R (R (R (R (R ZBJ (R ZPx (R (R (R (R ZBQ (R ZtR (R (R (R (R ZaX ZmR 887) ZnR 897) ZrR 907) ZvR 918) 309) 271) ZIB 53) ZwK 79) ZrK 109) 21) 111) ZNy 19) ZKy 31) ZDw 15) ZGw 75) 37) 11) 10) ZpB 151) ZtB 167) ZkD 188) ZlB 140) 176) ZHJ 112) ZMC 43) ZNC 123) 307) ZLC 51) ZxR 929) ZzR 939) 313) ZJC 57) 59) ZjL 55) ZhL 103) Zqw 7) ZZz 3) 23) ZiL 87) 39) 127) ZJJ 76) 108) 60) ZjW 124) Zlx 16) 48) ZyT 28) (R (R ZBJ (R (R (R ZLw (R ZUM (R (R (R (R (R (R ZrW (R ZeB (R (R (R ZET (R (R (R (R (R (R ZkQ (R (R ZrQ (R ZtM (R ZTC ZwD 58) 61) 62) (R (R (R (R ZhQ (R ZrQ (R (R ZDM ZsI 94) ZZK 118) 126) 86) ZES 62) ZeT 22) ZIL 122) 126) 90) (R (R ZqQ (R ZTC ZbX 58) 60) ZiH 88) 26) ZQF 80) ZHF 109) ZDF 78) ZGF 93) 79) (R (R ZjQ (R ZqQ (R (R (R (R ZQx (R (R (R ZhQ (R ZSI (R (R (R ZkQ (R ZrQ ZBR 62) 26) ZsI 126) ZnI 90) 94) 86) ZWx 32) ZUx 22) 24) ZOy 19) ZMy 31) ZvH 92) 60) 23) ZiH 88) 91) ZMA 110) 46) 96) ZbD 188) ZlB 176) ZSx 151) ZQw 136) ZSz 160) 125) 140) ZZW 95) ZGw 11) 75) ZxK 111) 47) Zqw 7) 23) ZjL 55) ZiL 87) ZuL 128) 119) ZyT 28) Zlx 16) ZHJ 112) ZJJ 76) 108) 48) ZKC 63) ZMC 43) ZNC 123) 59) 60) ZjW 124) 39) 127
    have ZdX:= R (R (R (R ZLw (R ZAR (R (R ZBJ ZxK 111) ZGw 75) 47) 11) ZxC 176) ZoC 140) Zlx 16
    have ZeX:= R ZjQ ZXx 23
    have ZfX:= R ZOW (R ZRU (R ZKW (R (R (R (R ZqQ (R (R ZYW (R (R (R (R ZpQ (R (R (R ZmQ (R (R ZRW (R (R (R ZjC ZeX 24) ZnL 87) ZoL 55) 119) ZuK 111) 103) (R (R ZRU (R (R ZqQ (R ZKW (R (R (R ZOW (R ZYW (R (R (R (R (R ZpQ (R (R (R ZBJ (R (R ZLw (R (R ZeB (R ZAR (R ZUW ZpA 55) 47) 46) ZlB 176) 140) ZGw 11) 75) (R ZKW (R (R ZqQ (R (R ZYW (R (R ZpR (R (R ZOW (R ZRU (R (R (R (R (R (R (R (R ZfB (R (R (R ZKw (R ZLw (R (R (R ZBQ (R ZaX (R ZmR ZoR 897) 887) 271) ZDw 15) ZZz 3) 11) 10) ZkD 188) ZlB 140) 176) ZwK 79) ZxK 47) ZrK 109) ZyT 28) Zlx 16) ZHJ 112) ZJJ 76) 48) 127) ZsR 908) 307) ZLC 51) 59) ZWW 919) 60) ZjW 124) 108) 111) Zlx 16) 56) ZcX 120) ZdX 184) ZNC 123) ZMC 43) 59) 127) ZJJ 76) ZHJ 112) 108) 60) ZjW 124) 48) ZyT 28) 39) ZdX 184) 56) ZcX 120) ZNC 123) ZMC 43) 59) ZyT 28) 60) ZjW 124) ZHJ 112) ZJJ 76) 108) 48) 127
    have ZgX:= R ZeT (R ZVC ZaD 188) 136
    have ZhX:= R ZjQ (R ZkG Zwx 19) 23
    have ZiX:= R (R ZkQ (R (R ZpQ (R (R ZlQ (R (R (R ZrQ (R ZeS (R (R ZhQ (R (R ZeT (R (R ZtG (R ZFR ZGx 148) 20) ZUx 24) 136) ZQS 82) 22) ZZK 86) 118) 126) ZpE 62) ZiH 88) 96) ZyE 32) 120) ZvE 56) 26) (R (R ZEM (R ZGM ZiJ 122) 110) ZvL 118) 116
    have ZjX:= R ZlQ (R ZSI (R ZOI (R ZnS ZaG 78) 80) 95) 96
    have ZkX:= R (R (R ZUR (R ZQI ZWE 80) 104) ZGI 95) ZiL 119
    have ZlX:= R ZlQ (R (R (R (R ZVM (R (R (R ZJF (R ZQI ZuI 94) 78) ZPS 80) ZpM 93) 125) ZGI 95) ZiL 119) ZiH 88) 96
    have ZmX:= R (R (R ZRU (R (R (R (R ZqQ (R ZKW (R (R (R (R (R ZOW (R ZfX (R (R (R (R (R (R (R ZrQ (R (R ZpQ (R (R ZlQ (R (R (R (R ZQW (R (R (R ZRU (R (R ZqQ (R ZfX (R (R ZpQ (R (R ZlQ (R (R ZOW (R ZQW (R (R ZrQ (R (R (R ZKW (R (R (R (R (R (R (R ZRU (R (R ZqQ (R ZfX (R (R ZpQ (R (R ZOW (R ZQW (R (R ZrQ (R (R (R (R ZKW (R (R (R ZlQ (R (R ZUM (R (R (R ZFS (R ZQI (R (R (R (R (R ZlJ ZEU 74) ZvM 122) ZxM 110) ZuI 78) ZuH 90) 94) 92) ZPS 80) ZpM 93) 125) ZiH 88) 96) (R (R ZBJ ZXz 43) ZZW 75) 95) ZJJ 76) 108) ZjE 63) ZzE 128) ZvW 109) 126) ZpE 62) 39) 127) ZyE 32) 120) ZvE 56) 64) 60) ZjW 124) 48) (R (R (R (R (R (R (R ZqQ (R (R ZpQ (R (R ZlQ (R (R (R ZrQ (R (R (R (R (R (R (R ZqQ (R (R (R (R ZpQ (R (R ZlQ (R (R (R ZrQ (R (R (R (R (R ZsS (R ZQI (R ZaI (R (R (R (R ZJF (R (R (R ZXF (R (R (R (R (R (R ZjQ (R (R (R ZqQ (R (R ZrQ (R (R ZlQ (R (R (R ZpQ (R (R (R ZQI (R (R (R (R (R (R (R (R (R (R ZsS (R ZkQ (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZhQ (R ZqQ (R (R ZgX ZbX 58) Zlx 16) 60) 22) ZsI 86) (R (R (R (R (R (R (R (R ZeS (R ZBL (R (R (R (R (R (R (R ZFN ZwO 247) ZQN 212) ZPN 211) ZjL 55) ZoG 20) ZmG 83) ZHO 253) 119) 116) ZvO 246) ZjO 230) ZoO 238) ZxM 125) ZCM 118) ZaK 102) ZMA 46) 110) ZcO 220) ZFO 252) ZLN 204) ZIO 254) ZyO 248) ZiO 224) ZKO 255) ZjE 63) ZNO 256) ZCO 251) ZaO 218) 26) 92) ZhO 223) ZHN 202) ZEU 74) ZVN 214) ZeO 222) ZvI 30) ZNN 210) ZQS 82) ZsI 86) 94) ZnS 95) ZiH 88) 120) ZvE 56) ZzE 128) 96) ZyE 32) 126) ZpE 62) 60) ZTN 213) ZBG 85) 23) ZXN 215) ZlO 231) ZHE 87) ZIE 103) ZOE 104) 71) ZVw 15) ZZN 217) 79) ZlH 89) ZsI 86) ZlI 93) 84) 94) 92) ZnS 95) (R ZpQ (R ZlQ (R (R ZrQ (R ZqQ (R (R (R ZQI (R (R (R ZFM (R ZEM (R ZjQ (R (R (R ZhQ ZgX 22) ZZK 86) ZLW 58) 23) 118) 122) ZGI 87) ZJM 125) 95) ZuI 94) ZcK 110) 60) 126) ZiH 88) 96) 120) 78) Zlx 16) ZzE 128) 126) ZpE 62) ZiH 88) 96) ZyE 32) 120) ZvE 56) ZrO 239) ZNC 59) 60) ZJN 203) ZbO 219) (R (R (R (R ZPS (R (R (R (R ZTM (R ZSI (R (R ZaI (R ZjQ (R ZiX ZhX 83) 23) 84) ZiL 87) 92) 119) ZlI 94) ZpM 125) ZnS 95) 93) ZaG 78) ZWE 104) ZSE 68) 80) Zlx 16) ZjE 63) ZzE 128) 126) ZpE 62) ZiH 88) 96) ZyE 32) 120) ZvE 56) 60) (R (R ZjX (R (R (R (R ZjQ ZkX 87) (R ZqQ (R ZgQ (R (R (R (R (R ZCx (R (R (R (R ZKw (R ZVC (R Zww (R (R (R ZMU ZZw 14) Zsy 26) ZsU 74) 6) 58) 10) ZGx 136) ZdD 188) ZHx 140) 148) Zsx 19) ZVx 24) ZZz 3) Zqw 7) 20) 60) 23) ZVK 116) ZOH 84) 92) ZpI 94) 90) ZmO 235) ZPL 91) ZNC 59) ZwJ 43) ZvJ 75) 123) ZyT 28) Zlx 16) ZJJ 76) ZtO 240) ZHJ 112) 108) ZzE 128) ZvW 109) 126) ZpE 62) 39) 127) ZiH 88) 96) ZyE 32) 120) ZvE 56) 64) 60) ZjW 124) 48) (R (R (R (R (R (R (R (R (R (R (R (R (R ZpQ (R ZlQ (R (R (R (R ZjQ (R (R (R (R ZkX ZiH 88) (R ZVM (R ZDL ZwM 118) 125) 94) ZGI 95) ZiL 119) 87) (R ZgQ (R (R (R (R ZCx (R (R (R ZiB (R Zww ZkA 6) 46) ZGx 136) ZoB 176) 148) Zsx 19) ZVx 24) Zqw 7) 20) 23) ZVK 116) ZiH 88) 96) 120) (R (R (R (R (R ZjX (R (R (R (R (R (R (R (R (R (R (R (R ZrQ (R (R ZpQ (R (R ZlQ (R (R (R ZjX (R (R (R (R ZjQ (R (R ZJF (R ZQI (R (R (R (R ZVM ZiX 119) ZWE 104) ZSE 68) ZpM 125) 80) 93) ZnS 95) 23) ZOH 90) ZhX 83) ZIH 91) 92) ZHS 94) ZiH 88) 96) ZlX 87) 120) ZvE 56) 126) ZpE 62) ZzE 128) ZjE 63) ZyE 32) (R (R (R (R (R (R (R ZQI (R (R (R (R (R (R ZFM (R ZEM (R (R (R (R (R (R (R (R (R ZPF (R (R (R (R (R (R (R (R (R (R ZUR (R ZDN (R ZQN ZoG 20) 212) 116) ZTN 213) ZNN 210) ZRE 104) ZuO 246) ZBG 85) ZQS 82) ZVN 214) ZjO 230) ZAO 250) 70) ZHN 202) ZaL 54) ZZK 86) ZYK 102) ZLW 58) ZjJ 74) ZgO 223) ZxO 247) 118) 122) ZHO 253) ZKI 31) ZQM 119) ZMM 125) ZZN 217) 95) ZpO 238) ZlH 89) ZaG 80) ZcK 110) ZUw 14) ZEF 93) 78) ZPN 211) ZhX 83) ZbO 219) ZaO 218) ZIH 91) ZOH 90) 92) ZfO 222) ZHS 94) ZXN 215) ZlX 87) 84) ZlO 231) ZqO 239) ZDO 251) ZmO 235) ZJN 203) ZwK 79) ZuK 103) ZxK 47) ZsJ 123) ZuJ 43) ZtJ 75) 111) ZiH 88) 39) ZvW 109) ZNO 256) ZKO 255) 96) ZiO 224) 120) ZyO 248) 126) ZIO 254) ZzE 128) ZjE 63) ZyE 32) ZvE 56) ZpE 62) 64) 127) ZLN 204) ZtO 240) ZJJ 76) ZHJ 112) 108) 60) ZFO 252) ZjW 124) Zlx 16) 48) ZcO 220) ZyT 28
    have ZnX:= R ZPI ZMV 95
    have ZoX:= R ZOI ZnX 94
    have ZpX:= R ZUC (R ZVC ZHC 58) 64
    have ZqX:= R ZoQ (R (R (R (R (R (R ZPw (R ZkQ (R (R ZlQ (R (R ZHT (R ZgV ZnX 94) 111) ZuN 128) 96) Zkx 32) 26) 16) ZaF 90) ZsU 10) Zfz 28) ZMJ 108) ZdG 80) 112
    have ZrX:= R (R ZqQ (R (R (R ZnQ (R (R ZpX (R (R (R ZoQ (R (R (R (R (R (R (R ZuU (R (R (R (R ZmQ (R (R ZCF (R ZkF (R (R ZYI ZTF 111) ZRF 71) 79) 75) ZqX 74) 103) ZXz 39) ZYJ 78) ZTJ 109) 110) ZUO 126) ZRO 91) ZdG 80) ZMJ 108) ZFw 11) ZhJ 104) 112) ZbD 140) ZdD 148) 188) ZMC 59) 43) ZmX 107) Zfz 28) 60) ZhH 88
    have ZsX:= R ZmJ (R ZFW ZrH 90) 122
    have ZtX:= R ZoQ (R (R (R (R ZLw (R (R (R ZPK (R ZlQ (R ZtU (R ZZR (R (R (R ZHS (R ZmQ ZgK 103) 109) ZXz 39) ZWF 79) 94) 95) 96) 111) Zkx 32) Zxw 80) 16) ZbD 140) ZhJ 104) ZkN 128) 112
    have ZuX:= R ZmQ ZmK 103
    have ZvX:= R ZuX ZXz 39
    have ZwX:= R Zaa ZvX 127
    have ZxX:= R ZwX ZkE 63
    have ZyX:= R ZAV ZXz 39
    have ZzX:= R ZqS (R ZnJ (R (R (R ZEU ZdG 76) ZKF 78) ZQR 90) 74) 80
    have ZAX:= R (R ZnQ (R ZqQ (R (R (R ZoQ (R (R (R ZrQ (R (R ZzX (R ZoQ (R (R (R (R ZqQ (R ZnQ (R (R ZVK (R (R (R (R ZUC (R ZVC (R (R ZlJ (R (R ZPK (R ZyX ZME 71) 80) (R ZnQ (R (R ZlQ ZxX 32) (R ZnQ (R (R ZZR (R (R ZEU ZMF 78) ZiS 90) 94) ZxX 32) 43) 96) 43) 111) 74) ZLW 122) 58) 64) ZtX 188) ZhH 88) ZoG 92) 84) ZMJ 76) 43) 60) ZhJ 104) ZXJ 110) ZkN 128) 112) 108) ZXJ 110) 126) (R ZqQ (R (R ZnQ (R (R (R ZoQ (R (R ZpX (R (R ZVK (R (R (R (R (R ZLw (R ZMw (R (R (R (R (R ZlQ (R (R (R ZMU (R ZOI (R (R ZsX (R (R ZlJ (R (R ZLL ZBM 126) ZrH 90) 122) ZpJ 110) 108) ZCC 58) 94) 26) ZuN 128) ZbA 3) 96) ZsU 74) Zhx 14) Zkx 32) Zxw 80) 10) 16) ZrX 76) ZpG 68) ZhH 88) ZoG 92) 84) ZbD 140) 188) ZFw 11) 112) Zfz 28) ZMC 59) 43) ZmX 107) 60) 62) ZFw 11) 112) Zfz 28) ZMC 59) 60) 43) ZmX 107
    have ZBX:= R ZoQ (R ZuU ZzX 126) 112
    have ZCX:= R ZqQ (R (R (R ZnQ (R ZoQ (R (R ZLw (R ZMw (R (R (R (R (R ZlQ (R ZMU (R ZmJ (R ZFW (R (R (R ZgV ZsX 94) ZoH 92) ZuN 128) 90) 122) 26) 96) ZsU 74) Zhx 14) Zkx 32) Zxw 80) 10) 16) ZFw 11) 112) 43) ZmX 107) Zfz 28) 60
    have ZDX:= R (R ZgQ (R (R ZqQ (R (R ZnQ (R (R (R ZoQ (R (R ZBX (R (R (R (R (R ZrQ (R ZpX (R (R (R (R (R (R ZmQ (R ZCX (R (R (R ZmQ (R ZoQ (R (R ZOK (R ZRW ZwL 119) 128) ZhJ 104) 112) 103) (R (R ZFW (R ZqX ZvF 92) 74) (R ZgQ (R (R (R ZqQ (R (R ZnQ (R (R (R (R (R ZCF (R ZrQ (R ZgQ (R (R (R (R ZkF (R Zaa (R (R (R (R ZtU (R (R ZhQ ZCS 22) ZbS 86) 32) ZeE 64) ZBH 83) ZzH 95) 63) 91) ZmK 127) ZnK 79) ZhH 88) 84) 62) 75) ZJW 58) ZRH 92) ZaF 74) ZFw 11) 43) ZmX 107) 60) ZdG 80) ZDE 68) 84) 90) 111) ZdG 80) 76) 103) ZXz 39) ZbA 3) ZdD 148) ZbD 140) ZKD 190) 188) 62) ZYJ 78) ZTJ 109) ZXJ 126) ZZJ 46) 110) ZFw 11) 112) Zfz 28) ZMC 59) 43) ZmX 107) 60) ZhH 88) 84) ZAX 20
    have ZEX:= R ZkQ (R ZqQ (R ZrQ (R ZpX (R (R (R (R ZMw (R ZlJ ZsU 74) 10) ZLL 122) ZbD 140) ZCC 58) 188) 62) 60) 26
    have ZFX:= R ZEX (R ZkQ (R ZqQ (R ZVC (R (R (R (R ZlJ (R ZEU (R (R (R (R ZFM (R (R (R (R Zlw (R ZmQ (R (R (R ZyB (R Zaa (R ZsM ZtD 61) 63) 53) ZmK 127) ZzB 177) 103) 129) ZXz 39) ZaA 51) ZbA 3) 125) ZMF 94) ZFF 109) ZEF 93) 78) 74) ZAC 57) ZLW 122) ZpX 62) 58) 60) 26) 126
    have ZGX:= R ZoQ (R (R ZqQ (R (R (R ZPK (R ZlJ (R (R (R ZMw (R (R (R (R ZVC (R (R (R ZnQ (R (R (R Zlw (R ZmQ (R (R (R ZGC (R ZBA ZyC 41) 57) ZoK 47) ZIC 186) 103) 129) ZXz 39) ZbA 3) 43) (R (R (R (R (R (R ZFM (R ZDM (R (R (R (R ZtU (R ZhQ (R (R ZLx Zmw 6) ZZx 24) 22) 32) ZaL 54) ZZK 86) ZlS 95) 118) 125) Zpy 30) Zry 18) ZqH 94) ZnH 92) ZkN 128) 26) ZpX 62) 58) ZbD 188) ZDA 171) ZNx 150) 140) ZcF 78) ZsU 10) 74) 111) ZIL 122) ZkN 128) 60) ZhJ 104) 112
    have ZHX:= R (R ZyX ZHK 111) ZME 71
    have ZIX:= R ZqQ (R ZoQ (R ZuU (R ZnJ (R (R (R (R ZVC (R (R (R (R ZPw (R ZlQ Zkx 32) 16) ZgS 96) ZbD 140) ZaU 80) 188) ZsU 10) ZqW 58) ZQR 90) 74) 126) 112) 60
    have ZJX:= R ZXK (R (R ZnQ (R ZoQ (R (R ZDX (R (R ZoQ (R ZDX (R (R (R (R ZgQ (R (R ZqQ (R (R ZnQ (R (R (R (R (R ZoQ (R ZDX (R (R (R (R ZgQ (R (R (R ZqQ (R (R ZnQ (R (R (R (R ZkQ (R ZEX (R (R ZPK (R ZFX (R (R (R (R (R ZtX (R ZLw (R (R (R ZlQ (R (R (R (R (R Zlw (R ZmQ (R (R (R (R (R (R (R (R (R Zaa (R ZBA (R ZQI (R (R ZQy (R ZRy (R Zyx (R (R ZvA (R (R ZPD (R ZyB ZZB 53) 55) ZIA 61) 45) Zfy 57) 23) 25) 19) ZHz 31) 95) 41) 63) ZHS 94) ZoK 47) ZmK 127) ZnK 79) ZgK 109) Zzx 147) ZxA 169) ZzB 177) 103) 129) ZIH 91) ZXz 39) ZaA 51) ZbA 3) 96) Zkx 32) ZmG 83) 16) 92) ZjD 171) ZfD 155) ZbD 140) ZcE 191) 188) 111) ZkN 128) 126) 26) ZFw 11) Zfz 28) ZMC 59) 43) ZmX 107) 60) ZhJ 104) ZhH 88) 84) ZAX 20) ZMJ 76) ZpJ 110) 108) 112) (R (R ZrQ (R ZpX (R (R ZLw (R ZMw (R (R (R (R ZlQ (R ZlJ (R (R (R (R ZMU (R ZOI ZrH 94) 26) ZOH 92) ZuN 128) ZbA 3) 122) 96) ZsU 74) Zhx 14) Zkx 32) 10) 16) ZbD 140) 188) 62) ZGX 126) 90) ZFw 11) Zfz 28) ZMC 59) 43) ZmX 107) 60) ZhH 88) 84) ZAX 20) ZMJ 76) ZpJ 110) 108) 112) ZHX 80) 108) ZhJ 104) 112) 43) ZmX 107) 120
    have ZKX:= R ZgQ (R ZyU ZzU 24) 20
    have ZLX:= R ZNW ZkL 119
    have ZMX:= R ZJF ZnK 79
    have ZNX:= R ZlQ (R ZoQ (R (R (R ZHT (R ZMX ZKX 93) 111) ZuN 128) ZiH 88) 112) 96
    have ZOX:= R ZmQ (R (R (R ZrQ (R ZpQ (R (R (R ZiC (R ZmC (R (R ZjQ (R ZaW ZqL 119) 87) ZXx 23) 55) 24) ZoE 64) ZOU 54) 56) 62) ZXJ 126) ZdJ 104) 103
    have ZPX:= R (R ZLw ZdG 76) Zxw 16
    have ZQX:= R (R ZoQ (R ZlQ (R (R ZHT (R ZoX ZUH 92) 111) ZuN 128) 96) 112) ZhH 88
    have ZRX:= R ZJW (R ZwU ZCC 26) 74
    have ZSX:= R (R ZnQ (R ZqQ (R (R (R ZoQ (R (R ZrQ (R (R ZoQ (R (R ZrQ (R (R (R ZnQ (R ZqQ (R (R (R ZpX (R (R (R (R (R ZOX (R ZCX (R (R (R ZnQ (R ZqQ (R (R ZoQ (R (R ZrQ (R (R ZpX (R (R (R (R (R (R ZOX (R ZCX (R ZmQ (R (R (R (R (R (R (R (R ZmQ (R ZoQ (R (R ZrQ (R ZqQ (R ZpX (R (R (R (R (R (R ZgQ (R (R (R ZpQ (R (R (R ZiC Zcy 24) ZoE 64) ZOU 54) 56) ZNX 120) (R ZgQ (R ZmQ (R ZqQ (R ZpX (R (R (R (R ZCx (R ZMT (R (R ZjQ ZLX 87) Zsx 23) 120) 19) ZqE 64) Zby 24) ZdD 148) 188) 60) 103) 20) 32) 20) ZpJ 108) ZTJ 109) ZYJ 78) ZdD 148) ZmD 184) 188) 60) 62) ZXJ 126) 112) 103) (R (R (R ZoQ (R ZlQ (R (R (R ZHT (R (R ZMX ZyS 93) ZUH 92) 111) ZuN 128) ZgH 88) 96) 112) (R (R (R (R ZPw (R (R ZFW (R (R (R (R (R ZqG (R ZhQ ZfG 86) 82) ZrX 20) ZCS 22) ZRH 92) ZJW 58) 90) ZsU 74) 10) ZqE 64) Zkx 16) ZhH 88) 32) ZDE 68) 84) ZFw 11) ZJX 116) ZZJ 46) ZTJ 109) ZYJ 78) ZKD 190) 103) 76) 120) ZXz 39) ZmD 184) ZbA 3) ZdD 148) ZpJ 108) 188) ZMC 59) 62) ZXJ 126) 112) Zfz 28) 60) 43) ZmX 107) ZdG 80) 76) 120) ZXz 39) ZbA 3) ZmD 184) ZdD 148) 188) Zfz 28) ZMC 59) 60) 43) ZmX 107) ZpJ 108) 62) ZXJ 126) 112) (R ZpX ZbD 188) 140) 62) ZXJ 126) 112) ZMC 59) Zfz 28) 60) 43) ZmX 107
    have ZTX:= R (R ZoQ (R (R ZBX (R (R (R (R ZnQ (R ZqQ (R (R (R (R (R ZLw (R (R (R ZoQ (R (R ZBX (R (R (R ZnQ (R (R ZqQ (R (R (R ZLw (R (R (R ZrQ ZpX 62) ZMC 59) ZbD 188) 140) Zkx 16) Zfz 28) 60) ZFw 11) 43) ZmX 107) ZMJ 76) 108) ZSX 110) 112) (R (R (R ZPK (R ZFX (R ZoQ (R (R ZBX (R (R (R ZnQ (R (R ZqQ (R (R ZGX ZMC 59) Zfz 28) 60) ZFw 11) 43) ZmX 107) ZMJ 76) 108) ZSX 110) 112) 90) 111) (R (R ZnQ ZHX 43) ZhJ 104) 80) ZkN 128) 126) ZbD 188) 140) Zkx 16) ZFw 11) Zfz 28) ZMC 59) 60) 43) ZmX 107) ZhJ 104) ZMJ 76) 108) ZSX 110) 112) ZhH 88
    have ZUX:= R Zaa (R ZqQ (R ZQD (R (R (R ZMw (R ZWC ZTW 58) 10) ZcE 188) ZVD 140) 191) 60) 63
    have ZVX:= R ZnQ ZGU 43
    have ZWX:= R ZNW ZXz 39
    have ZXX:= R (R ZaJ ZJE 71) ZkL 119
    have ZYX:= R (R (R ZPK ZmK 111) ZgN 128) ZdJ 104
    have ZZX:= R (R ZnQ (R ZoQ (R (R (R ZnQ (R (R ZqQ (R (R (R (R (R ZpQ (R (R ZjQ (R ZoQ (R ZIX (R (R (R ZmQ (R (R ZYI (R ZXI (R (R (R Zaa (R (R ZLS (R ZUC (R (R ZjC ZmD 184) Zvw 24) 188) 16) ZiE 64) 63) ZqL 55) ZmK 127) 119) 111) ZJE 71) 103) ZXz 39) ZMJ 76) 108) 112) 87) (R ZoQ (R (R ZpQ (R ZqQ (R ZoQ (R (R ZUC (R (R (R ZlQ (R Zaa (R (R ZGU ZYX 103) ZeG 80) 127) 96) ZiE 63) ZwE 32) 64) (R ZpQ (R (R ZoQ (R (R (R (R ZLw (R (R (R ZlQ (R ZmQ (R (R Zaa (R (R ZjC ZUB 55) ZiE 64) 63) ZYX 127) 103) 96) ZXz 39) Zkx 32) 16) ZPX 80) ZmD 184) ZbD 140) 112) ZXx 24) 56) 188) 112) 60) 56) (R (R ZIX ZHU 104) ZMJ 108) 76) 112) 23) 56) (R (R (R (R ZnQ (R ZqQ (R (R (R ZoQ (R (R ZBX (R (R (R ZgQ (R (R ZjQ (R (R (R ZCx (R (R (R ZMw (R ZVC ZTW 58) 10) ZdD 188) ZHx 140) 148) Zsx 19) ZVx 24) 23) (R ZoQ (R (R ZnQ (R (R ZGU ZXX 103) (R (R ZqQ (R (R (R ZVX (R (R (R Zaa (R ZEL (R ZAL (R ZNW (R (R (R (R (R ZUC (R ZnC ZmD 184) 188) Zcy 24) ZiE 64) ZZP 54) ZTB 55) 39) 56) 118) 63) ZkL 119) ZmK 127) 103) ZGK 128) ZhJ 104) 60) ZcH 88) 111) 43) ZhJ 104) 112) 87) 20) (R (R ZnQ (R (R ZjQ (R ZVX (R ZWX ZkL 119) 103) 87) (R (R ZnQ (R (R ZoQ (R (R (R ZlQ (R (R (R (R ZPK (R ZBX (R (R (R ZnQ (R ZqQ (R (R (R (R (R ZmQ (R (R (R Zaa (R (R (R ZoQ (R (R (R ZlQ (R (R (R (R ZPK (R (R Zaa (R (R (R (R (R (R ZBX (R (R (R (R ZnQ (R ZqQ (R (R (R (R (R ZAL (R ZzL (R (R (R (R (R ZUX (R (R ZrQ (R (R (R (R (R (R ZoQ (R (R ZlQ (R (R (R (R (R (R (R ZBX (R (R (R (R (R ZnQ (R ZqQ (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZaS (R ZQI (R (R (R (R (R (R (R (R (R (R ZMI (R (R (R (R (R (R (R (R (R (R (R (R (R ZlJ (R ZYE (R (R (R (R (R (R ZCN ZQN 212) ZIO 254) ZAO 250) ZnG 20) ZzM 62) ZLW 58) 68) 122) ZHN 202) ZTN 213) ZZN 217) ZHO 253) ZGE 70) ZEU 74) ZfI 85) ZeI 89) ZgI 125) ZEF 78) ZPN 211) ZNN 210) 93) ZhX 83) ZbO 219) ZQS 82) ZaO 218) ZIH 91) ZOH 90) ZuO 246) ZVN 214) ZjO 230) 95) 92) ZfO 222) ZaL 54) ZZK 86) ZYK 102) ZHS 94) ZnO 235) ZIN 203) ZFw 11) ZsO 240) ZFO 252) ZcO 220) Zfz 28) ZCO 251) ZMC 59) 60) 43) ZmX 107) ZhJ 104) ZLN 204) ZMJ 76) 108) ZSX 110) ZhH 88) ZiO 224) ZeG 80) ZNO 256) ZuN 128) 96) ZTX 32) 112) ZLO 255) ZgO 223) ZXN 215) (R ZhQ Zmw 22) 6) ZZK 86) 126) ZeE 62) 64) ZwO 247) ZkL 87) ZlL 55) ZVI 71) 118) 119) ZyO 248) ZFw 11) Zfz 28) ZMC 59) 60) 43) ZmX 107) ZJX 116) ZMJ 76) 108) ZhH 88) ZgK 109) ZnK 79) ZqO 239) ZoK 47) 63) ZmK 127) 111) ZeG 80) ZSX 110) ZuN 128) 96) ZTX 32) ZhJ 104) 112) (R (R ZUX ZUB 55) ZiE 64) 56) ZFz 31) 63) ZmK 127) ZoK 47) 103) ZkO 231) ZFw 11) Zfz 28) ZMC 59) 60) 43) ZmX 107) ZMJ 76) 108) 111) ZeG 80) ZSX 110) ZuN 128) 96) ZTX 32) ZhJ 104) 112) ZXz 39) 43) ZmX 107) 23) 43) ZmX 107) 84) ZMJ 76) 108) ZFw 11) 112) Zfz 28) ZMC 59) 60) 43) ZmX 107) ZJX 116) ZSX 110) 120) ZSX 110) ZMC 59) Zfz 28) 60) ZFw 11) 43) ZmX 107) ZHU 104) 112) 43) ZmX 107
    have ZaY:= R ZoQ (R ZZX (R (R (R ZnQ (R (R ZnJ (R (R (R (R (R ZNK ZHU 104) (R (R (R ZkQ (R ZoJ (R (R ZlQ ZlU 32) ZrN 96) 122) 26) ZQR 90) ZLJ 108) 128) ZaU 80) ZsU 10) ZQR 90) 74) ZFw 11) 43) ZmX 107) ZLJ 108) 124) 112
    have ZbY:= R ZnQ ZXz 43
    have ZcY:= R ZoQ (R (R ZnQ ZHU 43) ZmX 107) 112
    have ZdY:= R ZgQ (R (R ZrQ (R (R (R (R ZpQ (R ZjQ (R (R (R ZCx (R (R (R ZlC (R Zaa (R ZuX ZWB 39) 127) 55) ZoT 63) ZpC 184) 148) Zsx 19) ZOU 54) 23) 56) ZbH 87) ZiH 120) Zyw 24) 62) ZXJ 126) 20
    have ZeY:= R ZoQ (R (R ZZX (R (R (R (R ZOK (R ZaY (R (R (R (R (R (R (R ZrQ (R (R (R (R (R (R ZnQ (R (R (R (R ZmQ (R (R (R (R Zaa (R ZJF (R (R (R (R ZnQ (R (R ZoX (R ZKX (R (R (R (R (R (R ZkQ (R ZMw (R ZLw (R ZBA (R (R (R (R Zlw (R (R (R ZTw (R (R (R ZmA (R ZyB ZKB 53) 54) ZuA 57) ZHA 37) 45) ZYw 141) ZzB 177) 129) Zex 15) Ztw 6) Zzw 14) 41) 16) 10) 26) ZEA 171) ZnA 166) ZHx 140) ZWH 76) ZQH 90) 148) 92) ZFw 11) 43) ZWw 29) (R (R (R (R ZXI (R ZjQ (R ZsL ZeC 55) 23) 119) ZbH 87) ZiH 120) ZNE 71) 88) ZQC 59) 93) 63) ZnK 79) ZoK 47) ZmK 127) 103) ZXz 39) ZaA 51) ZbA 3) 43) ZeG 80) ZrN 128) ZZJ 46) ZTJ 109) ZYJ 78) 62) ZXJ 126) ZWJ 102) (R (R ZoX ZVH 92) ZgH 88) 84) ZmX 107) ZTJ 109) ZYJ 78) 110) 111) ZrN 128) ZcY 104) ZLJ 108) 124) ZeG 80) 112
    have ZfY:= R (R ZGT ZUB 56) ZeC 119
    have ZgY:= R ZCF ZsU 74
    have ZhY:= R ZbY ZmX 107
    have ZiY:= R ZoQ (R (R ZZX (R (R (R (R ZOK (R (R (R ZZX (R (R (R ZoQ (R (R ZeY (R (R (R (R ZOK (R ZaY (R (R ZrQ (R (R (R (R (R ZnQ (R (R ZJF (R (R ZUI (R (R (R ZkQ (R ZhQ (R ZwX (R (R (R (R (R (R (R ZvU (R (R (R (R ZPw (R ZCS (R (R ZLx Zoy 30) Zqy 18) 58) 10) ZGD 190) ZUz 150) ZSz 140) 160) ZhE 64) ZDz 31) Zkx 16) ZZx 24) Zmw 6) ZPB 54) 63) 22) 26) ZkI 86) ZjI 90) 94) (R ZJF (R (R (R (R (R (R ZnQ (R (R (R (R (R (R (R Zaa (R ZjQ (R (R (R (R (R ZQD (R (R ZLw (R ZPw (R ZgY ZDE 68) 10) 76) ZVD 140) 191) ZfY 55) ZhE 64) ZXA 47) ZQC 59) 23) 63) ZkF 75) ZIU 87) ZnS 127) ZzI 91) ZIz 31) ZFw 11) 43) ZLJ 108) ZeG 80) Zkx 16) ZgH 88) ZVH 92) 93) 95) 93) ZFw 11) 43) ZmX 107) ZZJ 46) ZTJ 109) ZYJ 78) 62) ZXJ 126) 110) 111) ZrN 128) ZcY 104) ZLJ 108) 32) ZeG 80) 112) ZgH 88) ZVH 92) 124) (R ZnQ (R ZGU ZnK 103) 43) 79) ZmX 107) 111) ZrN 128) ZcY 104) ZLJ 108) 124) ZeG 80) 112
    have ZjY:= R ZwX ZDz 63
    have ZkY:= R ZeY (R ZoQ (R (R ZZX (R (R (R (R ZOK (R (R ZnQ ZjY 43) ZmX 107) 111) ZrN 128) ZcY 104) ZLJ 108) 124) ZeG 80) 112) 32
    have ZlY:= R (R ZoQ (R ZaY (R ZZX (R (R (R (R ZOK (R (R (R ZeY (R (R ZgQ (R (R (R ZoQ (R (R ZZX (R (R (R (R ZOK (R ZaY (R (R ZrQ (R (R ZnQ (R (R (R (R ZmQ (R (R (R Zaa (R (R (R (R ZkQ (R (R ZRz (R (R (R ZBA (R ZSD (R (R (R (R ZvA (R Zlw ZxA 129) 169) ZqD 45) ZoD 57) ZbA 3) 61) 41) ZZD 191) ZFA 171) 160) Zqz 30) 26) (R (R ZnQ (R ZoQ (R (R ZZX (R (R (R (R ZOK (R (R ZmQ (R (R Zaa (R (R ZaY (R (R (R (R ZJF (R (R ZeY (R (R ZgQ (R (R (R (R (R (R (R ZmJ (R ZUI (R (R (R (R ZPw (R ZjQ (R (R ZQy Zsx 19) ZUy 155) 23) 140) ZIU 87) ZzI 91) ZsU 10) 95) 74) ZYS 94) ZGL 122) Zkx 16) (R (R (R ZrQ (R (R (R ZkQ (R ZLw (R (R (R ZRz (R ZwX ZhE 63) 64) ZSz 160) Zqz 30) 140) 26) ZWH 76) ZQH 90) 62) ZXJ 126) Zkx 16) 92) ZkY 31) Zby 24) 20) ZiY 84) 32) ZFw 11) 93) ZnK 79) ZYJ 78) ZTJ 109) 110) ZQC 59) 63) ZmK 127) 103) ZhY 39) 111) ZrN 128) ZcY 104) ZLJ 108) 124) ZeG 80) 112) 43) ZmX 107) 90) ZhE 64) ZQC 59) 63) ZoK 47) ZmK 127) 103) ZhY 39) ZkY 31) ZFw 11) 43) ZmX 107) 62) ZXJ 126) 110) 111) ZrN 128) ZcY 104) ZLJ 108) 124) ZeG 80) 112) Zkx 16) Zby 24) 20) ZiY 84) 32) ZdY 88) ZiY 84) 111) ZrN 128) ZeG 80) ZLJ 108) 124) 110) 112) ZcY 104
    have ZmY:= R ZQz (R ZNz Zyz 64) 30
    have ZnY:= R (R (R (R ZlQ (R ZoQ (R ZaY (R (R ZrQ (R ZZX (R (R ZnQ (R (R (R (R ZlQ (R (R (R ZrQ (R (R (R ZkQ (R (R ZmJ (R (R ZPw (R ZmY ZSz 160) 140) ZsU 10) 74) ZGL 122) 90) (R ZgQ (R (R ZlQ (R (R (R ZrQ (R (R ZQz (R (R (R ZPw (R ZBx (R (R (R ZmJ (R ZhQ (R ZgU ZfH 120) 86) 122) Znx 22) ZsU 74) 18) 10) ZTz 148) ZSz 140) 160) Zqz 30) 62) ZXJ 126) Zkx 16) 32) Zyw 24) 20) 26) ZLJ 108) 62) ZXJ 126) Zkx 16) 32) Zyw 24) (R (R ZjQ (R (R ZpQ (R (R (R ZiC (R ZSS ZuC 160) 184) ZsE 64) ZOU 54) 56) ZcH 120) 87) ZBz 23) 31) ZFw 11) 43) ZmX 107) 124) 62) ZXJ 126) 110) 112) 32) ZlY 96) Zyw 24) (R (R (R ZlQ (R (R ZoQ (R ZaY (R (R ZrQ (R (R ZZX (R (R (R ZnQ (R (R (R (R ZpQ (R ZjQ (R (R (R (R ZNz (R (R (R ZmJ ZDW 74) ZSz 140) ZSU 122) 160) ZBz 31) ZsE 64) ZOU 54) 23) 56) ZaH 87) ZhH 120) ZFw 11) 43) ZmX 107) ZLJ 108) 124) ZZJ 46) 62) ZXJ 126) 110) 112) Zkx 16) 32) ZlY 96) Zyw 24) 84
    have ZoY:= R ZlQ (R (R ZoQ (R ZOK (R (R (R ZPX (R ZJF (R (R ZmY (R (R (R (R Zaa (R ZjQ (R (R ZUG (R ZTM ZhI 125) 85) ZiL 119) 87) 127) ZBz 23) ZEz 95) ZDz 63) 31) ZSz 160) 93) 140) ZZF 79) ZME 71) 80) 112) Zkx 16) 32
    have ZpY:= R ZpQ (R (R (R (R ZiC (R ZmJ (R ZDW ZoC 140) 74) 184) ZSU 122) ZsE 64) ZOU 54) 56
    have ZqY:= R (R ZlQ (R (R ZoQ (R ZaY (R (R ZrQ (R (R ZZX (R (R (R ZnQ (R (R ZgQ (R (R ZpY (R (R ZnQ (R (R ZoQ (R ZZX (R (R ZaY (R (R (R (R ZrQ (R (R (R (R ZlQ (R ZgQ (R (R (R ZoY (R (R (R ZmY (R (R (R (R ZjQ ZPR 23) (R ZnQ (R (R Zaa (R (R (R (R ZWX ZVS 119) ZhE 64) ZXA 47) ZQC 59) 63) ZvX 127) 43) 87) ZZD 191) ZTz 148) 160) ZjY 31) Zkx 16) 111) ZoN 128) Zby 24) 20) 32) ZnY 88) ZlY 96) ZcY 104) 62) ZXJ 126) ZYJ 78) ZTJ 109) 110) ZLJ 108) 124) 112) ZFw 11) 43) ZmX 107) 120) Zby 24) 20) ZFw 11) 43) ZmX 107) ZLJ 108) 124) ZZJ 46) 62) ZXJ 126) 110) 112) Zkx 16) 32) ZlY 96
    have ZrY:= R (R ZlQ (R (R ZoQ (R ZaY (R (R ZrQ (R (R ZZX (R (R (R ZnQ (R ZpY ZFw 11) 43) ZmX 107) ZLJ 108) 124) ZZJ 46) 62) ZXJ 126) 110) 112) Zkx 16) 32) ZlY 96
    have ZsY:= R (R (R Zaa (R ZjQ ZiL 87) 127) ZBz 23) ZDz 63
    have ZtY:= R (R (R (R (R ZRL ZnS 127) ZAH 91) ZYJ 78) ZTJ 109) ZSC 59
    have ZuY:= R (R ZnQ (R ZoQ (R ZZX (R (R (R ZZX (R (R ZnQ (R ZoQ (R (R (R ZlQ (R (R ZqY (R (R ZqY (R (R (R ZlQ (R (R (R ZoQ (R ZaY (R (R ZrQ (R (R (R ZZX (R (R (R ZnQ (R (R ZrY (R (R (R ZoY (R (R (R ZMR (R (R ZmY (R (R ZLw (R ZPw (R (R (R (R ZCF (R (R ZkF (R (R ZjM ZCH 123) ZYO 60) 91) ZTF 79) 75) ZsU 74) ZDE 68) ZYH 92) 10) 76) ZSz 140) 160) ZsY 31) 119) (R (R ZnQ (R (R ZoQ (R ZZX (R (R ZaY (R (R (R (R ZrQ (R (R (R (R ZrY (R (R ZoY (R ZqY (R ZlQ (R (R (R (R (R (R ZmJ (R (R ZPw (R (R ZmY (R ZMz (R (R (R (R (R (R (R ZhQ (R ZjQ (R Zaa (R ZkQ (R (R (R (R (R ZLG (R ZUG ZKE 71) 70) (R ZJF ZxG 93) 85) ZpK 79) ZiL 119) ZfG 82) 90) 127) 87) 86) Zuz 94) Zqz 26) ZEz 95) ZDz 63) ZrW 23) ZmW 22) 30) 31) ZSz 160) 140) ZsU 10) 74) ZSU 122) ZsE 64) ZOU 54) ZZJ 46) Zkx 16) 32) 84) 111) ZoN 128) 120) ZnY 88) ZlY 96) ZcY 104) 62) ZXJ 126) ZYJ 78) ZTJ 109) 110) ZLJ 108) 124) 112) ZFw 11) 43) ZmX 107) 56) ZEK 80) 111) ZoN 128) ZUK 116) 120) ZFw 11) 43) ZmX 107) ZLJ 108) 124) ZTJ 109) ZYJ 78) 62) ZXJ 126) 110) 112) ZcY 104) Zkx 16) 32) ZlY 96) ZnY 88) 84) (R (R (R ZpQ (R ZMR (R ZjQ (R ZGU ZkL 103) 87) 119) 120) ZWx 23) Zdy 56) 24) 84) ZnY 88) 32) ZlY 96) ZcY 104) 112) 43) ZmX 107) 124) (R (R (R (R (R (R ZlQ (R ZgQ (R ZkQ (R (R (R ZAS (R (R ZQR (R ZPI ZtY 95) 110) ZgH 88) 123) ZrN 128) ZeG 80) 90) 84) 96) ZYy 26) Zdz 20) Zgz 92) Zbz 32) Zfz 60) 28) ZLJ 108) 124) 112) 43) ZmX 107
    have ZvY:= R ZqQ (R (R ZlQ (R ZnQ (R (R (R (R ZQR (R ZPI (R ZkM ZtY 123) 95) 110) ZrN 128) ZeG 80) ZLJ 108) 43) 96) ZGL 122) 124
    have ZwY:= R (R ZNw ZaF 76) ZsU 10
    have ZxY:= R ZlQ (R ZPI (R ZSI (R ZPS ZjI 93) 94) 80) 96
    have ZyY:= R ZmC ZVB 55
    have ZzY:= R ZuY (R (R (R (R (R (R (R ZkQ (R ZlQ (R (R ZgQ (R (R (R ZqQ (R (R ZnQ (R (R Zaa (R (R (R ZiB (R (R (R ZmQ (R (R (R (R ZnQ (R (R ZuY (R (R ZkQ (R (R (R (R ZlQ (R (R ZgQ (R (R (R (R ZqQ (R Zaa (R (R ZiB (R (R (R (R (R ZmJ (R (R ZNw (R (R (R (R ZlQ (R (R (R (R ZkQ (R (R ZgQ (R (R (R ZnQ (R ZuY (R Zaa (R (R ZqQ (R (R (R (R (R ZiB (R (R (R (R (R (R (R ZBA (R (R (R ZmQ (R ZlQ (R ZxY (R (R ZOI (R (R ZJF (R (R (R ZeK (R ZAV ZcJ 104) 102) ZUF 71) ZpI 126) 79) ZoX 111) 94) ZyS 93) 95) 96) 103) (R (R (R (R ZrQ (R ZpQ (R (R (R ZTI (R (R ZyD (R ZzD (R (R (R ZyB (R (R ZGC (R Zlw ZIC 129) 186) ZpD 62) 53) ZDR 177) ZyC 57) 61) 58) ZqI 30) 94) ZLB 54) ZHV 95) 56) 62) ZpN 120) ZtN 64) ZiN 126) 128) ZID 190) 41) ZaA 51) ZGL 122) ZbA 3) (R (R (R (R ZAV ZBK 111) ZYF 79) ZWE 104) ZME 71) 80) ZXz 39) ZuB 171) 176) Zlx 16) ZMA 46) ZQC 59) ZFw 11) 124) ZQA 47) 63) 48) 43) ZvY 112) ZgH 88) 84) Zdz 20) 90) ZYy 26) Zgz 92) Zfz 60) 96) Zbz 32) ZmX 107) (R ZMU ZUw 14) 78) 10) ZNJ 76) 108) ZGL 122) ZbA 3) ZwY 74) ZlB 140) 176) ZQA 47) 63) 124) ZMA 46) ZvY 112) ZgH 88) 84) Zdz 20) 96) Zgz 92) Zbz 32) Zfz 60) 90) Zlx 16) 48) ZFw 11) 43) ZmX 107) ZYy 26) (R (R (R ZrQ (R ZRW (R (R (R ZpQ (R ZyY ZLB 54) 56) (R (R (R (R ZlM (R ZJR (R ZRL ZAy 91) 31) 123) ZlL 55) ZpN 128) ZUK 116) 120) ZgE 64) 119) 62) ZPJ 111) ZVJ 126) 109) 103) ZXz 39) ZxC 184) 176) ZQA 47) ZQC 59) 63) Zlx 16) 43) ZGL 122) 124) ZvY 112) ZgH 88) 84) Zdz 20) 96) 90) ZYy 26) Zgz 92) Zbz 32) Zfz 60) ZmX 107) ZMA 46) 48
    have ZAY:= R ZmQ (R ZRW (R (R (R (R ZpQ (R ZjQ (R (R (R ZkC ZXx 24) ZrE 64) ZLB 54) 23) 56) ZnL 87) ZhL 120) ZoL 55) 119) 103
    have ZBY:= R ZAY ZXz 39
    have ZCY:= R ZnV ZrE 64
    have ZDY:= R (R ZnQ (R ZuY (R (R (R (R (R (R (R (R ZqQ (R ZlQ (R ZgQ (R ZkQ (R (R (R (R (R ZlJ (R ZwY (R (R (R (R (R (R Zaa (R (R (R (R ZfB (R ZpQ (R (R (R (R ZrQ (R (R ZlM (R ZjM ZjJ 108) 122) (R (R ZRL (R ZSI ZAH 95) 91) ZpI 94) 123) 126) ZUK 116) ZgE 62) ZvN 128) 120) 64) ZsT 56) ZQA 47) ZQC 59) 63) (R ZlQ (R ZgQ (R (R (R (R ZPI (R ZSI (R (R (R (R (R ZqG (R ZrQ (R ZhQ (R (R ZpQ (R ZCY Zay 24) 56) ZUK 120) 22) 62) 116) ZpH 82) ZnI 86) ZpI 126) ZSE 68) 94) 80) (R ZlQ (R (R ZgQ (R (R (R (R (R (R ZjQ (R (R ZOI (R (R (R (R (R (R ZpQ (R ZhQ (R (R ZmQ (R ZAV (R ZXI ZbJ 119) 111) 103) (R (R (R (R Zww (R ZRx (R ZlC ZKx 54) 21) 6) ZWB 55) Zqw 7) ZXx 24) 39) 22) 56) ZbS 86) ZXR 120) ZWE 104) ZSE 68) ZME 71) 80) (R ZgQ (R (R (R (R (R ZrQ (R ZhQ (R ZuG (R (R (R ZpQ ZCY 56) ZUK 120) ZUx 24) 116) 22) 62) ZpH 82) ZnI 86) ZpI 126) ZgH 88) 84) 94) 23) ZhX 83) ZGI 87) ZEI 91) ZKI 31) ZgH 88) 84) ZdN 128) 96) 95) ZdN 128) ZgH 88) 84) 96) 127) ZoC 184) ZlB 176) ZSx 151) ZQw 136) 140) 74) (R (R ZlQ (R (R ZgQ (R (R (R ZkQ (R (R ZqQ (R (R ZzY (R (R (R ZjX (R ZxY (R ZnS ZoI 78) 95) 94) (R ZzY (R ZuY (R (R (R (R (R (R (R ZkQ (R ZlQ (R (R ZgQ (R (R (R ZnQ (R (R (R (R ZrQ (R (R (R ZrQ (R (R (R (R ZlQ (R ZzY (R ZuY (R (R (R (R (R ZkQ (R (R ZgQ (R (R (R ZnQ (R (R ZiB (R ZBY ZxC 184) 176) Zlx 16) 43) ZvY 112) ZgH 88) 84) Zdz 20) 90) ZYy 26) Zgz 92) ZmX 107) ZMA 46) 48) 127) 96) Zbz 32) Zfz 60) ZPJ 111) 62) ZVJ 126) (R (R ZmQ (R ZRW (R ZAY (R (R (R ZpQ (R ZeB ZrE 64) 56) ZxC 176) ZhL 120) 184) 119) 103) ZPA 39) 47) 62) ZPJ 111) ZVJ 126) Zlx 16) 43) ZvY 112) ZgH 88) 84) Zdz 20) 96) 90) ZYy 26) Zgz 92) Zbz 32) Zfz 60) ZmX 107) ZMA 46) 48) 127) 109) ZdN 128) 127) Zgz 92) 124) Zfz 60) 90) ZYy 26) ZgH 88) 84) Zdz 20) 96) Zbz 32) 110) ZvY 112) ZGL 122) ZgH 88) 90) 84) 96) 124) ZYy 26) Zdz 20) Zgz 92) Zbz 32) Zfz 60) ZFw 11) Zlx 16) 48) 43) ZmX 107
    have ZEY:= R ZnQ (R (R (R ZRL ZNM 127) ZAH 91) ZSC 59) 43
    have ZFY:= R ZAY ZRA 111
    have ZGY:= R (R ZnQ (R ZuY (R (R (R ZiB (R ZkB (R ZvY ZjE 60) 64) 112) ZQA 47) Zlx 16) 48) 43) ZmX 107
    have ZHY:= R (R (R (R (R (R ZiB (R ZrQ (R ZAY ZPA 39) 62) 47) ZPJ 111) ZVJ 126) ZMA 46) ZlB 176) ZoC 184
    have ZIY:= R (R (R (R (R ZiB (R ZfB (R (R ZrQ (R (R ZFM ZoM 125) ZpI 94) 126) ZOA 62) 64) 46) (R (R (R ZxS (R (R ZrQ ZoM 126) ZAY 62) 125) ZRA 111) ZPA 39) 47) ZHY 110) ZlB 176) ZoC 184
    have ZJY:= R (R (R (R ZlQ (R ZxY ZnS 95) 96) (R ZIY (R (R ZQR ZTJ 110) ZLJ 108) 112) 109) ZdN 128) ZGL 122
    have ZKY:= R (R ZuY (R (R (R ZnQ (R (R (R (R ZlJ (R ZmJ (R (R (R (R ZLw (R (R (R ZeB (R Zaa (R (R ZJY (R (R ZjX ZOF 94) ZHY 109) 78) ZtN 128) 127) 64) ZGY 63) ZlB 176) 140) ZNJ 76) ZLJ 112) ZMA 46) 108) 110) (R (R ZuY (R (R ZnQ (R (R (R (R ZwY (R (R (R Zaa (R (R ZGY (R (R ZoJ (R (R (R ZfB (R ZpQ (R (R (R (R ZrQ (R ZmQ (R (R ZFM (R ZaS (R (R ZSI (R (R ZYI ZME 71) ZlS 111) 95) ZeJ 104) 80) 125) ZpI 94) 103) 126) ZXz 39) ZOA 62) ZvN 128) 120) 64) ZsT 56) ZLJ 112) 108) ZMA 110) 46) ZQA 47) 63) ZJY 127) ZlB 176) 140) ZcF 78) ZFw 11) Zlx 16) 43) ZmX 107) 48) ZGL 122) 74) ZFw 11) Zlx 16) 43) ZmX 107) ZDY 28) 48) ZGL 122
    have ZLY:= R (R (R ZmJ ZaF 74) ZNJ 108) ZGL 122
    have ZMY:= R ZmQ ZLX 103
    have ZNY:= R Zaa (R ZmQ ZPW 103) 127
    have ZOY:= R ZNY ZRA 111
    have ZPY:= R ZeB (R ZiB (R (R ZOY ZPA 39) ZnE 63) 47) 64
    have ZQY:= R (R ZpS ZPS 80) ZpM 93
    have ZRY:= R ZgQ (R (R ZgQ (R ZuY (R (R (R ZnQ (R (R (R (R ZLw (R (R (R (R ZCx (R (R ZjQ (R (R ZKY (R (R ZlJ (R ZmJ (R (R (R ZeB (R ZiB (R (R (R (R ZpQ (R Zaa (R ZNW ZiL 119) 127) 120) ZPA 39) ZnE 63) ZAE 56) 47) 64) ZLJ 112) ZMA 46) 108) 110) (R (R (R ZQR (R (R (R ZpQ (R ZMY (R (R ZiB (R ZkB (R (R ZrQ ZtE 62) ZXJ 126) 64) 112) ZPA 47) 39) 120) (R (R (R ZLw (R (R (R (R ZeB (R ZrQ (R (R (R (R (R ZOw (R ZiC ZoC 184) 140) ZsE 64) Zkx 16) ZOU 54) ZQP 120) 62) 112) ZaV 126) ZAE 64) ZlB 176) 140) Zlx 16) ZMA 46) 56) ZMA 46) 110) (R (R (R (R (R (R ZpQ (R (R ZeB (R ZiC ZjA 54) 46) ZAE 64) 56) ZMY 120) ZXz 39) ZLJ 112) ZlB 176) ZoC 184) 108) ZsU 10) 74) 32) ZbH 88) 87) Zsx 23) 19) ZGL 122) ZHx 148) ZlB 176) 140) ZLY 76) ZDY 28) ZFw 11) 43) ZmX 107) Zlx 16) 48) 20) (R (R ZKY Zby 32) Zyw 88) 24) 20
    have ZSY:= R ZuY (R (R (R ZnQ (R (R (R (R ZLw (R (R (R ZRY (R (R ZKY (R (R ZRY (R (R ZKY (R ZuY (R (R (R ZnQ (R (R (R (R ZLw (R (R ZpQ (R (R (R (R ZuY (R ZRY (R (R ZKY (R (R (R (R ZnQ (R (R (R (R ZLw (R (R (R (R (R ZeB (R Zaa (R (R (R (R (R ZlJ (R ZrQ (R (R (R ZFM ZQY 125) ZpI 94) ZcF 78) 126) 74) (R (R (R ZfB ZFY 47) ZJS 39) Zlx 16) 62) ZIY 109) ZdN 128) ZMA 110) 127) 46) ZsT 63) ZGL 122) ZlB 176) ZoC 184) 140) ZLY 76) ZDY 28) ZFw 11) 43) ZmX 107) Zlx 16) ZAE 64) 32) ZgH 88) 84) 48) (R (R ZQR (R ZiC ZOU 54) 110) ZLJ 108) 112) ZAE 64) Zdy 24) 56) ZoC 184) 140) ZLY 76) ZDY 28) ZFw 11) 43) ZmX 107) Zlx 16) 48) 32) ZgH 88) 84) (R (R (R (R (R ZQR (R ZiM (R (R (R ZeB ZyE 64) ZRP 112) ZMA 46) 60) 110) ZGL 122) (R (R ZPY (R (R ZlJ (R (R (R ZfB (R (R ZOY ZQA 63) ZJS 39) 47) (R (R (R ZrQ (R Zaa (R (R ZFM (R ZQY ZIY 109) 125) ZpI 94) 127) 126) ZnE 63) ZtE 62) 64) ZcF 78) 74) ZMA 110) 46) ZLJ 112) 108) ZpN 128) ZUK 116) 120) 32) ZgH 88) 84) ZGL 122) ZlB 176) 140) ZLY 76) ZDY 28) ZFw 11) 43) ZmX 107) Zlx 16) 48
    have ZTY:= R ZjQ ZMY 87
    have ZUY:= R (R (R ZLw (R (R (R ZTY ZJS 39) ZrW 23) ZSz 160) 140) ZFw 11) Zlx 16
    have ZVY:= R (R ZrQ (R ZlQ (R ZmQ (R (R (R (R ZjQ (R ZXI (R ZRW (R (R (R (R (R ZQz (R ZJF (R (R ZFM ZpM 125) ZwI 94) 93) 30) ZtK 109) ZIE 79) ZWx 24) ZBz 31) 111) 71) 23) ZhL 119) ZeJ 104) ZMY 87) 103) 32) 126) ZXz 39
    have ZWY:= R ZjQ (R ZMY ZPA 39) 87
    have ZXY:= R ZkB ZWY 47
    have ZYY:= R ZmQ (R (R (R ZWI (R (R ZfB ZmK 112) ZzK 47) 111) ZnL 119) ZJE 71) 103
    have ZZY:= R ZuY (R (R (R ZnQ (R (R (R (R ZLw (R (R (R (R ZlQ (R (R ZpQ (R (R (R ZNz (R (R (R ZjQ (R Zaa (R ZYY (R (R ZJS (R ZkB (R (R ZQR ZMA 110) ZLJ 108) 46) 112) ZPA 47) 39) 127) 87) ZDz 63) ZrW 23) 31) ZAE 64) Zdy 24) 56) (R (R ZlQ (R ZuY (R (R (R ZnQ (R (R (R (R ZLw (R (R (R (R ZQR (R (R ZPY (R (R ZrQ (R (R ZXY ZrW 23) ZtE 64) 62) ZXJ 126) 112) ZMA 46) 110) (R (R ZlQ (R ZuY (R (R (R ZnQ (R (R (R (R ZLw (R (R (R (R (R ZPY (R (R ZlJ (R (R ZUY (R (R (R (R Zaa ZVY 127) ZnE 63) ZCE 128) ZtE 62) 64) ZcF 78) 74) ZMA 110) 46) ZLJ 112) ZGL 122) ZSz 160) ZlB 176) 140) ZLY 76) ZDY 28) ZFw 11) 43) ZmX 107) Zlx 16) 48) 32) ZSY 96) 108) ZSz 160) ZlB 176) 140) ZLY 76) ZDY 28) ZFw 11) 43) ZmX 107) Zlx 16) 48) 32) ZSY 96) 120) 32) ZSY 96) ZlB 176) ZSz 160) 140) ZLY 76) ZFw 11) Zlx 16) 43) ZmX 107) ZDY 28) 48
    have ZaZ:= R (R ZmJ (R ZoJ (R (R (R ZPw ZzW 140) ZMA 46) ZsU 10) 110) 74) Zlx 16
    have ZbZ:= R (R (R ZHW ZkD 176) ZbD 140) Zlx 16
    have ZcZ:= R ZMY ZXz 39
    have ZdZ:= R (R ZuY (R (R (R ZnQ (R (R (R (R ZaZ (R (R ZZC ZbZ 188) ZHL 58) 122) ZrP 112) ZMC 59) ZFw 11) 43) ZmX 107) ZDY 28) 48) ZNJ 108
    have ZeZ:= R ZfB (R (R (R Zaa ZYY 127) ZPA 39) ZsT 63) 47
    have ZfZ:= R ZiC ZLB 54
    have ZgZ:= R ZpQ (R ZfZ ZxC 184) 56
    have ZhZ:= R ZjQ ZcZ 87
    have ZiZ:= R ZhZ ZTU 23
    have ZjZ:= R (R ZgQ (R (R ZgQ (R ZpQ (R ZgZ Zcy 24) 56) 20) ZiZ 120) 20) ZoB 148
    have ZkZ:= R (R ZuY (R (R (R ZnQ (R (R (R (R ZaZ (R (R ZrQ (R ZES ZjZ 176) 62) ZFL 126) 122) (R ZgQ (R (R (R ZjQ (R (R (R ZgQ (R ZuY (R (R (R ZnQ (R (R ZCx (R (R (R (R ZGS (R (R (R ZmJ (R ZnJ (R (R (R (R ZrQ (R ZkB (R (R Zaa ZQA 63) ZAY 127) 47) 62) ZFK 111) ZMA 46) ZFL 126) 110) 122) ZXz 39) ZsU 74) 10) ZpC 184) ZoB 176) ZHx 140) 148) Zlx 16) 43) ZmX 107) ZDY 28) 48) 20) Zsx 19) ZVx 24) 23) (R (R ZnQ (R (R ZuY (R (R (R (R ZgQ (R (R (R (R (R ZpQ (R (R (R (R ZnQ (R ZlQ (R (R (R ZPI (R ZjM (R (R ZRL ZSC 59) ZGI 127) 123) 95) ZrN 128) ZbH 88) 96) 43) (R (R ZLU (R (R (R (R (R ZiM ZSU 122) ZOU 54) ZXJ 126) ZLK 128) ZMA 46) 110) ZcP 96) 32) ZWK 116) Zcy 24) 56) ZmX 107) Zlx 16) ZDY 28) ZdZ 60) 20) ZXO 91) ZdG 80) ZNJ 108) 48) ZcZ 120) 43) ZmX 107) 87) ZNJ 108) 20) 112) ZFw 11) Zlx 16) 43) ZmX 107) ZDY 28) 48) ZNJ 108
    have ZlZ:= R (R ZoJ ZXJ 110) ZFL 122
    have ZmZ:= R (R ZBK ZWF 79) ZPJ 109
    have ZnZ:= R (R (R ZuY (R (R (R ZnQ (R (R (R (R ZkZ (R (R (R ZaZ (R (R (R ZrQ (R ZES (R (R (R ZPw (R (R ZnJ (R (R ZdW (R (R ZCF (R (R (R ZkQ (R ZpQ (R ZrQ (R ZgZ (R ZeX (R ZpQ (R (R (R ZrQ (R ZnQ (R ZgZ (R (R (R ZmQ (R (R (R ZmC (R ZyD (R (R (R ZWI (R (R ZTI (R ZmZ ZRA 47) 95) ZkS 127) 111) Zxz 94) ZqL 119) 30) 55) ZLB 54) ZJE 71) 103) Zdy 32) ZXz 39) 24) 43) 62) ZID 190) ZxC 184) 56) 87) 24) 62) 56) 26) ZgH 88) (R (R (R ZjM (R (R (R ZRL (R (R ZkF (R ZAY ZTF 111) 79) ZXz 39) 127) ZCH 91) ZSC 59) 123) ZpN 128) ZUK 116) 120) 75) ZcG 80) 96) ZMA 46) 110) ZsU 74) 10) ZxC 184) ZlB 140) 176) 62) ZHL 58) ZFL 126) 122) (R ZkZ (R (R (R (R ZuY (R (R ZnQ (R (R (R (R (R (R ZrQ (R ZuY (R ZkZ (R (R (R (R ZpQ (R (R (R (R (R (R ZkQ (R ZnQ (R (R (R (R ZlQ (R (R (R (R ZOI (R ZjQ (R (R (R ZvG (R ZQS (R (R ZGU (R ZpQ (R (R (R (R ZYE (R ZiC (R (R (R (R ZPw ZgY 10) ZkF 75) ZoC 140) ZIE 79) 184) 71) ZLB 54) ZdJ 104) ZdG 80) 56) 103) ZEG 70) 86) 82) ZXx 24) ZhX 83) 23) 94) ZgH 88) (R ZlQ (R (R (R (R (R (R ZnQ (R (R (R (R ZzS (R (R (R Zaa (R (R (R ZCF (R (R ZPw ZsV 140) ZsU 10) 74) ZQA 47) ZkF 75) 63) ZFI 79) ZGI 127) 95) ZaH 88) ZFw 11) Zlx 16) 43) ZDE 68) ZXO 91) ZdG 80) ZNJ 108) ZrN 128) 96) 87) ZrN 128) 96) (R (R (R ZpQ (R (R (R ZMz (R ZfZ ZuC 184) 160) Zqz 30) Zdy 24) 56) ZcP 96) Zlx 16) 32) ZFw 11) Zlx 16) 43) 26) ZDE 68) ZXO 91) ZdG 80) ZNJ 108) ZSO 20) 56) ZmX 107) ZDY 28) ZZY 90) 84) 48) 62) ZlZ 126) ZNJ 108) (R (R (R (R (R (R ZXR (R ZMR (R ZjM (R ZhX (R (R ZRL ZiL 127) ZSC 59) 87) 123) 119) 83) ZhJ 104) ZoN 128) ZqP 56) ZUK 116) ZhH 88) 120) ZSO 20) ZXO 91) 43) ZmX 107) 48) ZNJ 108) ZdZ 60) ZDE 68) 84) 112) ZDE 68) 84) ZdZ 60) ZFw 11) Zlx 16) 43) ZmX 107) ZDY 28) 48) ZZY 90) ZNJ 108
    have ZoZ:= R ZFY ZPA 39
    have ZpZ:= R (R (R (R (R (R ZlQ (R ZrQ (R Zaa (R (R (R (R (R (R ZPI ZdN 128) ZVH 92) (R ZOI (R ZoJ (R (R ZHS ZVJ 109) ZII 79) 110) 94) 95) ZFL 122) ZgH 88) ZcG 80) 127) 126) 96) ZBE 128) ZlE 63) ZrE 62) ZAE 32) ZNJ 108
    have ZqZ:= R ZpQ (R (R (R (R (R (R (R (R (R ZlQ (R ZzS (R Zaa (R ZiM (R ZjM (R (R (R (R (R ZkS (R (R (R (R ZrQ (R ZpQ (R ZDL (R ZAL (R (R ZeL ZgJ 102) ZQB 54) 104) 118) 120) 62) (R ZDL (R ZwG ZFG 82) 118) 86) ZhX 83) ZFL 126) 94) ZEY 119) ZGI 87) ZEI 91) ZcG 80) 123) 122) 127) 95) 96) ZpE 60) ZgE 63) ZtE 32) ZNJ 108) ZDE 68) ZhH 88) ZqN 128) ZUK 116) 120
    have ZrZ:= R ZuY (R (R ZnQ (R (R ZnZ (R (R ZgQ (R (R ZpQ (R (R ZnZ (R (R (R ZkQ (R ZuY (R (R (R ZnQ (R (R (R ZrQ (R (R ZmJ (R ZoJ (R (R (R ZGS (R (R (R (R ZiB ZWY 47) ZTU 23) ZlB 176) ZHx 148) 140) ZMA 46) ZsU 10) 110) 74) ZFL 122) 126) (R ZgQ (R (R (R (R ZlQ (R Zaa (R (R ZFS (R (R (R (R ZjQ (R (R (R ZTU (R (R (R (R ZiB (R (R (R (R ZPw (R ZEx (R ZSy Zjy 25) 18) 10) ZrB 155) ZoB 148) ZlB 140) 176) ZFw 11) Zlx 16) (R ZoZ ZpC 184) 47) 148) Zsx 19) ZVx 24) 23) ZKI 31) ZGI 87) ZEI 91) 95) ZcG 80) 127) 96) ZgE 63) ZtE 32) ZOA 46) 20) 62) Zlx 16) 43) ZmX 107) ZDY 28) 48) 26) ZZY 90) ZNJ 108) 64) (R ZnZ (R (R ZuY (R (R (R ZnQ (R (R (R (R ZrQ (R (R (R (R ZlQ (R Zaa (R ZpQ (R ZFS (R (R ZjQ (R (R (R ZgQ (R ZTU (R (R (R ZmQ (R ZAY ZmK 111) 103) ZXz 39) ZpC 184) 148) 20) (R (R ZXR ZSO 20) ZDE 68) 84) ZhX 83) 23) ZGI 87) 95) 120) 127) 96) ZrE 56) ZgE 63) ZtE 32) 62) ZlZ 126) ZdG 80) ZXO 91) 43) ZmX 107) ZDY 28) 48) ZNJ 108) 64) 112) 120) (R ZnZ (R (R (R ZkQ (R (R (R ZnQ (R ZuY (R (R (R (R (R ZlQ (R ZrQ (R Zaa (R (R (R ZmJ (R ZoJ (R (R (R (R ZGS (R ZsS (R ZFV ZHx 148) 88) 140) ZVJ 109) ZZE 78) ZsU 10) 110) 74) ZFL 122) ZcG 80) 127) 126) 96) ZBE 128) ZlE 63) ZrE 62) ZAE 32) 48) 43) ZmX 107) ZDY 28) 26) ZZY 90) ZNJ 108) 64) 56) 20) (R (R ZpQ (R (R (R (R (R ZrQ (R (R ZmJ (R ZoJ (R ZiM (R ZnM (R (R (R (R (R (R (R ZRL (R ZlQ ZsS 96) 127) ZyE 32) ZYO 91) ZMC 59) ZVJ 109) ZtF 80) ZZE 78) 123) 60) 110) 74) ZFL 122) 126) ZqZ 62) ZUK 116) ZqN 128) ZhH 88) 120) ZpZ 56) 84) 64) ZNJ 108) 43) ZmX 107) 48
    have ZsZ:= R ZgQ (R ZuY (R (R (R ZnQ (R (R (R ZLw (R (R (R ZpQ (R (R ZgQ (R ZpQ (R (R ZuY (R (R (R ZnQ (R (R (R ZLw (R (R (R (R (R ZiC (R ZjQ (R ZeZ (R ZNU ZlZ 126) 112) 87) 54) ZTU 23) ZHx 148) ZlB 176) ZoC 184) 140) ZDY 28) ZFw 11) 43) ZmX 107) Zlx 16) 48) Zcy 24) 56) 20) (R (R (R ZjQ ZTU 23) ZeZ 87) ZLJ 112) 108) 56) ZHx 148) ZlB 176) 140) ZDY 28) ZFw 11) 43) ZmX 107) Zlx 16) 48) 20
    have ZtZ:= R ZgQ (R ZiZ ZHx 148) 20
    have ZuZ:= R (R ZsZ (R ZuY (R (R (R ZnQ (R (R (R ZLw (R ZnQ ZtZ 43) 140) ZDY 28) ZFw 11) 43) ZmX 107) Zlx 16) 48) 120) ZrZ 76
    have ZvZ:= R ZuY (R (R (R ZnQ (R (R (R (R ZLw (R (R (R (R ZpQ (R (R ZuY (R (R (R ZnQ (R (R (R (R ZLw (R (R (R ZrQ (R (R ZoJ ZaV 110) ZFL 122) 126) (R ZuY (R (R (R ZnQ (R (R (R (R ZLw (R (R ZES (R ZpQ (R (R (R (R (R ZjQ (R ZiC ZXx 24) 23) ZLB 54) (R ZpQ (R (R (R ZmQ (R (R (R (R (R Zaa (R ZXI ZyY 119) 63) ZLB 54) ZdJ 104) ZJE 71) ZYY 127) 103) ZlB 176) ZoC 184) 56) 87) ZXz 39) ZoC 184) 56) 112) ZlB 176) 140) ZrZ 76) ZDY 28) ZFw 11) 43) ZmX 107) Zlx 16) 48) 62) ZlB 176) 140) ZrZ 76) ZDY 28) ZFw 11) 43) ZmX 107) Zlx 16) 48) (R (R (R (R ZeB (R ZfB (R (R (R (R ZmQ (R (R (R ZrQ (R Zaa (R ZjQ (R ZlJ (R ZRW (R (R (R (R ZEU (R (R ZkC (R ZDM ZvS 118) 54) ZMF 94) 78) ZXx 24) ZoL 55) ZXM 128) 119) 74) 23) 127) 126) ZRA 111) ZMA 110) 103) ZeZ 87) ZsT 63) ZES 62) 47) 46) ZJS 39) ZqJ 122) ZLJ 112) 108) 56) ZZY 90) ZlB 176) ZoC 184) 140) ZrZ 76) ZDY 28) ZFw 11) 43) ZmX 107) Zlx 16) 48
    have ZwZ:= R ZQD ZFz 31
    have ZxZ:= R ZmJ (R ZoJ ZvV 110) 74
    have ZyZ:= R (R ZnS ZcK 78) ZVJ 109
    have ZzZ:= R ZuY (R (R (R ZnQ (R (R (R (R (R ZLw (R (R (R (R (R ZuY (R (R (R ZnQ (R (R (R (R ZLw (R (R (R ZuZ (R ZvZ (R (R (R ZrQ (R (R (R (R ZoJ (R ZlJ (R (R ZEU (R (R ZfB (R ZUY (R (R (R ZmQ (R (R (R ZUI (R ZFM (R Zaa (R ZRW ZLM 119) 127) 125) 95) ZRA 111) ZQA 63) 103) ZuI 94) ZaG 80) 96) 47) ZJS 39) 78) ZLJ 112) 74) 108) ZaV 110) ZhN 128) ZFL 122) 126) (R ZuZ (R ZvZ (R (R (R ZuY (R (R (R ZnQ (R (R (R (R ZLw (R (R (R (R (R ZES (R (R (R (R ZmQ (R (R ZjQ (R ZrW (R (R ZMR (R (R (R Zaa (R (R ZwZ ZQA 47) ZQC 59) 63) ZhL 127) ZlL 55) 119) (R (R (R ZnQ (R (R (R (R ZjM (R ZtU (R (R ZRL (R ZAY ZPM 111) 127) ZSC 59) 95) 123) ZQP 32) ZeQ 60) ZKP 91) 43) ZoN 128) ZeG 80) 56) 96) 23) ZMY 87) 103) ZhY 39) ZhJ 104) ZLJ 108) 112) ZSz 160) ZVD 191) ZlB 176) ZoC 184) 140) ZrZ 76) ZDY 28) ZFw 11) 43) ZmX 107) Zlx 16) 48) ZhH 88) ZUK 116) 120) 84) 62) ZhH 88) 120) 84) ZZY 90) ZlB 176) 140) ZrZ 76) ZDY 28) ZFw 11) 43) ZmX 107) Zlx 16) 48) (R (R ZpQ (R (R ZrQ (R (R ZxZ (R (R (R Zaa (R (R ZmQ (R (R (R (R ZXI (R ZjQ (R (R ZUU ZbT 84) ZNE 88) 23) 71) ZhL 119) ZeJ 104) ZMY 87) 103) ZbY 39) 127) (R (R (R (R ZiB (R ZlQ (R (R ZlJ (R ZEU (R (R ZaS ZuI 94) ZaG 80) 78) 74) ZMA 110) 96) 46) ZnE 32) ZQA 47) Zlx 16) 63) ZLJ 112) 108) ZFL 122) 126) (R ZpQ (R (R ZnQ (R (R (R (R (R Zaa (R (R ZjQ (R (R ZiB (R (R ZpQ (R ZlQ (R (R (R (R ZFS (R ZUU (R (R ZbT (R ZjM ZEY 123) 119) ZUK 116) 84) 95) ZeG 80) ZhJ 104) ZiH 88) 96) 120) ZLJ 108) 112) ZoZ 47) 23) (R ZlQ (R ZMY (R (R (R ZFS (R ZiB ZeG 112) 80) ZPA 47) ZGI 95) 39) 96) 87) 127) ZpE 60) ZgE 63) ZtE 32) ZOA 46) 43) ZqN 128) 120) 62) 120) (R ZkQ (R (R (R (R (R ZlQ (R ZrQ (R Zaa (R (R (R (R ZlQ (R ZPI (R ZSI (R (R (R (R ZHS (R ZlJ ZVJ 110) 109) ZEU 74) ZYF 79) ZaG 78) 94) 80) 96) (R (R ZlJ (R ZEU (R (R ZjX ZuI 94) ZFF 109) 78) 74) ZyZ 110) 95) ZFV 88) ZFL 122) 127) 126) 96) ZBE 128) ZlE 63) ZrE 62) ZAE 32) 26) 56) 64) ZoC 184) ZlB 176) ZHx 148) 140) ZrZ 76) ZZY 90) ZFw 11) Zlx 16) 43) ZmX 107) ZDY 28) 48
    have ZAZ:= R (R (R ZlQ (R ZkQ (R (R ZMz Zqz 30) Zdy 24) 26) 32) ZSH 90) ZVH 96
    have ZBZ:= R ZnQ (R Zaa (R (R (R (R ZmQ (R (R (R ZjQ ZwZ 23) ZlL 55) ZMY 87) 103) ZXz 39) ZQA 47) ZQC 59) 63) 43
    have ZCZ:= R ZjQ ZrW 23
    have ZDZ:= R (R ZCZ ZcH 87) ZiH 96
    have ZEZ:= R ZzZ (R ZuY (R (R (R ZnQ (R (R (R (R ZrQ (R (R (R ZaZ ZlZ 112) ZFL 122) (R (R (R (R ZLw (R ZmQ (R (R (R ZfB (R (R (R Zaa (R ZRW (R (R (R ZjQ (R ZsZ (R ZrW ZVH 96) 84) 23) ZhL 120) ZYY 87) 119) 127) ZRA 111) ZQA 63) 47) ZlB 176) ZSz 160) 103) 140) ZJS 39) ZNJ 76) ZLJ 112) 108) 126) (R ZuY (R (R (R ZnQ (R (R (R (R (R ZzZ (R (R ZpQ (R ZzZ (R (R (R ZnQ (R ZuY (R (R (R ZLw (R ZsZ (R ZAZ ZSz 160) 84) 140) ZFw 11) Zlx 16) 48) 43) ZmX 107) ZDY 28) 92) 56) (R (R (R (R (R ZlQ (R ZmJ (R ZnJ (R ZkQ ZgU 26) 110) 122) 32) ZTH 90) ZvF 74) ZWH 96) ZNJ 108) 76) 92) (R ZzZ (R ZuY (R (R (R ZnQ (R (R (R (R ZLw (R (R (R (R (R ZES (R (R (R (R (R ZxZ (R (R (R ZAL (R ZnQ (R ZBZ (R ZoV ZoZ 47) 127) 43) 119) ZDZ 88) ZeM 116) 122) (R ZzZ (R ZuY (R (R (R ZnQ (R (R (R ZQR (R (R ZXY ZMA 46) ZrW 23) 110) ZQH 96) Zlx 16) 43) ZmX 107) ZDY 28) 48) 92) 90) (R (R ZtZ ZAZ 84) ZSz 160) 56) ZhJ 104) ZoN 128) 112) ZoC 184) ZlB 176) ZVD 191) ZSz 160) 140) (R ZzZ (R ZuY (R (R (R ZnQ (R (R (R (R (R (R ZgQ (R ZlQ (R ZmJ (R ZnJ (R ZkQ (R (R (R (R ZMz (R (R (R ZkB (R (R Zaa ZoZ 127) ZQA 63) 47) ZuC 184) ZdW 176) 160) ZMA 46) Zqz 30) Zby 24) 26) 110) 122) 32) 20) ZTH 90) ZvF 74) ZWH 96) ZYH 84) Zlx 16) 43) ZmX 107) ZDY 28) 48) 92) 76) ZFw 11) Zlx 16) 43) ZmX 107) ZDY 28) 48) 92) 120) (R (R (R ZES (R ZLw ZlB 140) 176) ZNJ 76) ZLJ 112) 108) ZFw 11) Zlx 16) 43) ZmX 107) ZDY 28) 48) 62) ZFw 11) Zlx 16) 43) ZmX 107) ZDY 28) 48) 92
    have ZFZ:= R (R (R (R (R (R (R ZlQ (R Zaa (R ZpQ (R (R (R (R ZLw (R (R (R (R ZiB (R (R (R ZxZ (R (R ZAL (R ZGU ZhL 103) 119) ZeM 116) 122) ZhJ 104) ZLJ 108) 112) ZoZ 47) ZoC 184) ZlB 176) 140) ZWH 76) ZQH 90) ZiH 88) 120) 127) 96) ZrE 56) ZgE 63) ZtE 32) ZuE 128) ZOA 46) Zlx 16
    have ZGZ:= R (R ZrQ (R (R (R (R ZmJ (R ZoJ (R (R (R (R (R ZPw (R ZEU (R (R (R ZlQ (R (R ZpQ ZPY 120) ZAE 56) 32) ZQH 96) ZlB 176) 90) 140) ZMA 46) ZvF 76) ZNF 78) ZsU 10) 110) 74) ZlZ 112) Zlx 16) ZFL 122) 126) ZFZ 62
    have ZHZ:= R (R (R ZLw (R (R (R (R ZlQ (R Zaa (R (R (R ZgQ (R ZkQ (R (R (R (R (R ZpT (R ZCx ZHx 148) 140) Zdz 28) (R (R (R (R ZjQ (R ZmQ (R (R (R ZTG ZnL 119) ZJE 71) ZGI 95) 103) 87) Zvx 83) ZXz 39) ZTU 23) 19) ZFV 88) Zcy 24) 26) 20) ZQH 90) ZVH 84) 127) 96) ZlE 63) ZAE 32) ZHx 148) 140) ZFw 11) Zlx 16
    have ZIZ:= R ZzZ (R (R ZnQ (R ZuY (R (R ZEZ (R (R ZGZ (R (R (R ZpQ ZcZ 120) ZHZ 56) ZNJ 76) 108) ZFw 11) 64) ZDY 28) 48) 43) ZmX 107) 92
    have ZJZ:= R (R (R ZnQ (R ZuY (R (R (R ZzZ (R ZEZ (R (R ZrQ (R (R (R ZGZ (R (R (R ZLw (R (R (R (R ZpQ (R (R ZlQ (R (R ZPY (R Zaa (R (R ZlJ (R (R ZjQ (R (R (R ZQz (R (R ZkQ (R (R (R ZhQ (R ZDM ZZK 118) 86) Zrz 94) Zpz 22) 26) (R ZrQ (R (R ZVY ZcF 78) ZFL 122) 126) 90) 30) ZBz 31) ZWx 24) 23) ZIZ 87) 74) ZMA 110) 127) 46) ZnE 63) 32) (R (R ZnQ (R ZuY (R (R ZzZ (R ZEZ (R (R ZGZ (R (R (R ZpQ (R (R ZLw (R (R (R (R ZrQ (R (R (R (R (R ZgQ (R ZkQ (R (R ZjQ (R (R (R ZEx (R (R (R ZhQ (R (R (R ZzL (R ZHG ZRE 70) 104) ZZK 118) ZsI 94) 86) Zox 82) Znx 22) 18) Zsx 19) ZVx 24) 23) ZIZ 87) 26) 20) ZQH 90) ZVH 84) ZiH 88) ZjN 128) 126) ZFZ 62) ZhM 116) ZHx 148) 140) Zlx 16) 120) ZHZ 56) ZNJ 76) 108) ZFw 11) 64) 92) ZDY 28) 48) 43) ZmX 107) 96) 120) ZHZ 56) ZlB 176) ZSz 160) 140) ZNJ 76) ZLJ 112) 108) ZjN 128) ZFL 122) 126) ZFZ 62) 64) 92) ZFw 11) Zlx 16) 48) 43) ZmX 107) ZDY 28
    have ZKZ:= R ZqQ (R (R (R ZES ZrS 176) ZMJ 112) ZvE 64) 60
    have ZLZ:= R ZqQ (R ZpQ (R (R (R ZtS (R (R (R (R ZfB (R (R (R ZmQ (R (R Zaa (R ZjQ (R ZRW (R (R ZjC ZXx 24) ZoL 55) 119) 23) 127) ZRA 111) 103) ZeZ 87) (R (R ZfB ZQA 47) ZjE 64) 63) 47) ZXz 39) ZmD 184) ZkD 176) 188) ZMJ 112) ZvE 64) 56) 60
    have ZMZ:= R (R ZqQ (R (R (R ZnQ (R ZuY (R (R ZpQ (R (R (R ZuY (R (R ZqQ (R ZpQ (R (R (R ZnQ (R (R (R (R (R (R ZqQ (R (R ZaZ (R (R ZWC ZLW 58) ZbZ 188) 122) ZvE 64) 60) (R ZMS (R ZtS (R (R (R ZrQ (R ZPw (R (R ZnJ ZsU 74) ZXJ 110) 10) 126) ZbD 140) (R ZqQ (R (R ZuU (R ZpX (R (R ZOX ZXz 39) ZmD 184) 188) 110) ZtP 126) 60) 62) 188) 76) 112) ZFw 11) Zlx 16) ZDY 28) ZMC 59) 43) ZmX 107) ZvE 64) 56) 60) ZJZ 124) 48) (R ZLS ZLZ 76) 108) ZvE 64) 56) Zlx 16) 48) 43) ZmX 107) ZDY 28) 60) ZJZ 124
    have ZNZ:= R (R ZNY ZPA 39) ZQA 63
    have ZOZ:= R (R (R ZkB ZNZ 47) ZFK 111) ZMA 46
    have ZPZ:= R ZNZ ZRA 111
    have ZQZ:= R (R (R (R ZqQ (R (R ZnJ (R ZWC (R (R ZPw ZbD 140) ZsU 10) 188) 74) ZqW 58) 60) (R ZkB ZMA 46) 110) (R ZqQ (R (R (R ZPw (R ZWC (R ZJW ZsU 74) 58) 10) ZkD 188) ZlB 140) 60) 176) Zlx 16
    have ZRZ:= R (R ZqQ (R ZuY (R (R ZnQ (R (R (R (R (R (R ZnJ (R (R ZPw (R ZVC ZbD 188) 140) ZsU 10) 74) ZqW 58) Zlx 16) ZMC 59) ZDY 28) ZFw 11) 43) ZmX 107) 48) 60) ZJZ 124
    have ZSZ:= R (R ZnQ (R ZuY (R ZMZ (R (R (R ZqQ (R (R (R (R (R (R (R ZLw (R (R ZRZ (R ZiB ZMA 46) 110) ZlB 176) 140) (R ZuY (R (R ZqQ (R (R ZnQ (R (R (R (R ZMZ (R (R ZQZ (R (R ZrQ (R (R ZlQ (R (R Zaa (R ZRZ (R (R (R ZmJ ZwW 74) ZyZ 95) ZrJ 122) 110) 127) ZjE 63) 96) ZyE 32) 126) ZpE 62) 64) ZPZ 47) 120) ZMC 59) ZDY 28) ZFw 11) 43) ZmX 107) 60) ZJZ 124) 48) 76) (R ZqQ (R ZnQ (R (R ZQZ (R (R ZrQ (R (R ZlQ (R (R Zaa (R (R (R (R (R ZTK ZvX 111) ZeG 80) ZXJ 110) ZhJ 104) ZzE 128) 127) ZjE 63) 96) ZyE 32) 126) ZpE 62) 64) ZPZ 47) 43) 60) 112) ZFw 11) Zlx 16) ZDY 28) ZMC 59) 60) ZJZ 124) ZPZ 47) 120) 48) 43) ZmX 107
    have ZTZ:= R ZnQ (R (R (R (R (R ZLw (R (R (R ZmQ (R ZRW (R (R Zaa (R ZBZ ZjE 64) 63) ZhL 127) 119) 103) ZXz 39) ZVD 191) 140) ZIK 111) ZMJ 76) ZFw 11) Zlx 16) 43
    have ZUZ:= R ZGU ZtK 103
    have ZVZ:= R (R (R ZqQ (R ZuY (R ZMZ (R (R ZSZ (R (R (R ZuY (R (R (R ZqQ (R ZMZ (R ZSZ (R (R ZnQ (R (R (R ZfB ZrS 176) Zlx 16) ZPZ 47) 43) ZTZ 112) 108) 120) 60) ZJZ 124) ZDY 28) 48) ZmX 107) (R (R (R (R Zaa (R (R ZrQ (R (R ZOJ ZTZ 112) (R ZlQ (R (R ZnQ (R (R (R ZPI (R ZOI (R (R (R ZHS (R (R ZxS ZUZ 111) ZoM 125) 109) ZyZ 110) ZII 79) 94) 95) ZwF 80) ZxF 92) 43) ZiH 88) 96) 76) 126) ZpE 62) 127) ZjE 63) ZyE 32) ZzE 128) 64) 108) ZDY 28) 120) 48) 60) ZJZ 124) ZmX 107
    have ZWZ:= R ZlQ ZAT 32
    have ZXZ:= R ZqQ (R ZoQ (R ZmQ (R (R (R ZuU ZgS 126) ZdJ 104) ZOX 110) 103) 112) 60
    have ZYZ:= R ZoQ (R (R (R ZXZ ZXz 39) ZdG 80) ZMJ 108) 112
    have ZZZ:= R ZnQ ZYZ 43
    have Zaab:= R (R ZnQ ZMC 43) ZOT 107
    have Zbab:= R ZpQ (R (R (R (R ZmQ (R ZjQ (R ZaW ZdJ 104) 87) 103) ZVB 119) ZUB 23) ZKR 39) 56
    have Zcab:= R (R (R (R ZkQ (R ZlQ (R ZgQ (R ZWR ZDE 68) 84) 96) 90) Zez 20) Zcz 32) ZZy 26
    have Zdab:= R (R ZfQ (R ZoQ (R (R (R ZpQ (R ZqQ (R (R (R ZoQ (R (R ZfQ (R (R ZqQ (R (R ZpQ (R ZUC (R (R (R (R ZfQ (R ZoQ (R (R ZpQ (R ZqQ (R (R (R (R ZfQ (R ZoQ (R (R ZpQ (R ZqQ (R ZnQ (R (R ZUC (R (R (R Zaa (R (R ZlQ (R (R ZiC (R (R ZuU (R (R ZGU ZnT 103) ZZM 128) 126) ZOU 110) 54) Zdy 24) 32) ZZZ 96) 127) (R (R ZfQ (R ZpQ (R ZqQ (R ZnQ (R (R ZUC (R (R (R ZWZ ZZZ 96) ZgD 160) ZmD 184) 188) ZMC 59) 43) 60) 56) 76) ZVZ 12) 63) ZmD 184) 188) ZMC 59) 43) 60) 56) ZMJ 108) 112) 76) ZVZ 12) (R (R ZUC (R (R (R (R (R ZfQ (R ZoQ (R (R ZpQ (R ZlQ (R (R (R Zaa (R ZiC (R (R (R ZuU (R ZkU ZZM 128) 126) ZOU 110) ZjK 111) 54) 127) Zdy 24) ZWZ 63) 32) 56) ZMJ 108) 112) 76) ZVZ 12) (R ZXZ (R (R (R Zaa (R ZwS (R (R (R ZkU (R ZOK (R (R (R (R (R (R ZiC (R (R (R (R ZPI (R ZFW ZoF 74) 92) Zdy 32) ZWR 90) ZnS 95) 24) ZXE 88) ZUE 68) ZTJ 109) ZYJ 78) ZOU 54) 104) 110) ZgN 128) ZjK 111) 75) 127) (R (R ZpQ (R ZKR (R (R (R (R (R (R ZmC (R ZgQ (R ZhQ (R (R (R ZuU (R ZZR ZsI 94) 126) ZUH 92) ZOU 110) 86) 84) 54) Zay 22) Zdy 32) Zcy 20) Zyw 88) ZTB 55) 24) 56) ZMJ 108) 63) (R ZqQ (R ZUC (R (R ZfQ ZYZ 76) ZmD 184) 188) 60) 43) 39) 96) ZmD 184) ZgD 160) 188) ZOT 59) 107) ZdG 80) 60) 56) ZMJ 108) 112) 76) ZVZ 12) (R (R ZiC (R ZjC (R (R ZuU (R (R Zaa (R (R (R ZkU (R ZmQ (R (R ZnQ ZjK 107) ZXz 43) 39) 111) ZnT 103) ZZM 128) 127) Zbab 63) 126) ZOU 110) 55) 54) Zvw 24) 16) ZmD 184) 188) 56) Zaab 59) 60) ZMJ 108) 76) ZVZ 12) 112) Zcab 28) (R ZoQ (R (R (R (R (R (R (R ZlQ (R ZrQ (R Zaa (R ZgS (R (R (R ZnJ (R ZkU (R (R (R (R (R ZQI ZHS 94) ZnS 95) ZpK 79) ZhK 109) ZZE 78) 111) 74) ZXE 88) ZXJ 110) 104) 127) 126) 96) ZxE 128) ZiE 63) ZoE 62) ZwE 32) ZMJ 108) ZdG 80) 112) 64) 60) 56) ZMJ 108) ZdG 80) 112) 76) ZVZ 12
    have Zeab:= R ZnQ ZDT 107
    have Zfab:= R (R ZoX Zdy 32) Zyw 88
    have Zgab:= R ZjC Zbab 55
    have Zhab:= R ZoQ (R (R Zeab (R (R (R (R ZOK ZvX 111) ZHU 104) ZdG 80) ZcN 128) 43) ZMJ 108) 112
    have Ziab:= R (R ZfQ (R Zdab (R (R Zaa Zhab 127) (R ZpQ (R ZoQ (R (R ZlQ (R ZWZ (R (R Zgab ZuC 184) Zdy 24) 160) 32) (R ZoQ (R (R ZfQ (R (R Zdab (R (R ZrQ (R (R ZkQ (R ZpQ (R (R (R (R (R ZoQ (R ZpQ (R ZOK (R ZNK (R (R (R (R (R ZiC (R (R (R ZoX (R ZdY ZgH 84) 88) ZGV 32) ZuC 160) 184) Zfab 24) ZYJ 78) ZOU 54) ZPJ 109) 110) 111) 56) 112) (R (R (R (R ZyF (R ZzF (R ZmQ (R (R (R (R ZmC (R (R (R (R ZzS (R (R ZOI (R ZnQ (R (R ZoU (R ZJF ZTJ 109) 110) ZSF 79) 107) 94) ZyS 93) 95) ZHU 43) ZGV 32) ZuC 160) 184) ZTB 55) ZLB 54) ZZE 78) 39) 75) 74) ZdJ 103) ZXE 88) ZUE 68) 104) ZWH 92) ZrN 128) ZdG 80) 56) 26) ZLY 90) 62) ZlZ 126) 124) ZMJ 108) 76) ZVZ 12) 112) 96) 112) 56) 63) 124) 76) ZVZ 12
    have Zjab:= R ZmQ ZRW 103
    have Zkab:= R (R Zjab ZVB 119) ZTB 39
    have Zlab:= R ZpQ Zgab 56
    have Zmab:= R (R ZfQ (R ZoQ (R (R (R Zdab (R (R ZkQ (R (R ZoQ (R (R ZfQ (R (R Zdab (R (R ZrQ (R ZpQ (R (R (R (R ZfQ (R Zdab (R (R Zaa (R Ziab (R (R ZoQ (R (R ZfQ (R (R Zdab (R (R ZrQ (R (R ZkQ (R Zlab (R (R (R ZlQ (R (R ZPz ZDz 31) Zqz 30) 32) (R ZoQ (R (R ZfQ (R (R Zdab (R (R ZkQ (R (R ZrQ (R ZpQ (R Ziab (R (R Zaa (R Zlab (R (R (R (R (R (R (R (R (R (R ZnJ (R ZkU (R ZNK (R (R (R (R (R (R ZzF (R ZmQ (R ZnQ (R (R (R (R (R (R ZJF (R Zlw (R ZtA (R ZoX (R (R (R (R (R ZTw Zix 14) Zfx 15) ZfA 45) ZYw 141) ZWw 29) 32) 37) 129) 93) ZfK 109) ZYA 47) ZTB 55) ZZz 3) ZhF 79) 107) 39) 75) ZHU 43) ZdJ 103) ZUE 68) ZZE 78) ZFV 88) 104) 111) 74) (R ZfQ (R (R ZoQ (R (R ZpQ (R (R (R Zaa (R Zlab (R (R (R (R (R ZrQ (R (R (R (R ZmA (R (R ZoQ (R (R (R ZfQ (R (R (R Zaa (R (R (R (R ZyF (R ZzF (R (R ZkM (R (R (R (R ZRL (R ZzS (R (R (R (R ZMI ZIU 87) ZHz 31) ZhF 79) ZyS 93) 95) 107) ZCH 91) ZRC 59) ZyV 88) 123) ZkJ 122) 75) 74) (R ZoQ (R (R (R ZOK ZoX 111) ZTE 88) ZUE 104) 112) 68) ZMJ 108) ZdG 80) 63) ZrN 128) ZWH 92) 76) ZYJ 78) ZTJ 109) 112) (R (R (R (R (R (R ZzD (R ZkM (R (R (R (R (R ZTw (R ZhT (R (R (R ZgA (R ZQD ZoA 47) 39) ZSB 55) ZhA 165) 51) 141) ZRC 59) ZpD 53) ZrD 29) ZqD 45) 123) 61) ZgU 122) Zix 14) ZLz 30) ZKz 31) Zfx 15) 32) 37) ZWJ 102) ZOU 54) ZZJ 46) 62) Ztw 6) ZJD 190) ZbE 191) ZvC 166) 184) 63) Zvw 24) ZMJ 108) 56) ZrN 128) 112) ZWH 92) 76) 110) ZWH 92) ZrN 128) ZdG 80) Zrw 7) ZwC 167) ZpC 148) (R ZGR Zaab 59) 60) ZmD 188) 184) 63) Zvw 24) 16) 56) 62) ZlZ 126) 26) ZLY 90) 124) ZMJ 108) 76) ZVZ 12) 112) 96) ZuC 160) 184) 26) ZLY 90) 62) ZlZ 126) 124) ZMJ 108) 76) ZVZ 12) 112) Zvw 24) 16) 63) Zhab 127) 124) 76) ZVZ 12) (R (R (R (R Zaa (R ZlQ (R (R (R ZlQ (R ZoQ (R (R (R ZnJ (R ZkU (R ZNK (R (R (R ZoX ZXE 88) ZhK 109) ZZE 78) 104) 111) 74) ZMJ 108) ZdG 80) 112) 96) (R ZlQ (R ZoQ (R (R (R ZIT (R (R (R ZOK ZdY 111) ZgH 84) ZXE 104) 88) ZTJ 109) ZYJ 78) 112) 96) 110) ZWH 92) 96) 127) ZsE 32) ZsN 128) ZfE 63) 64) ZdG 80) 56) 62) ZlZ 126) 124) ZMJ 108) 76) ZVZ 12) 112) (R (R (R (R ZgQ (R ZlQ (R (R (R (R ZyF (R ZzF (R ZzS (R (R ZOI (R (R (R (R (R ZJF (R ZkF (R ZoU ZTJ 110) 107) 109) ZSF 79) ZzH 91) ZYR 11) ZZE 78) 94) ZyS 93) 95) 75) 74) ZrN 128) ZgH 88) ZDE 68) 96) 84) Zaz 92) ZWy 32) ZXy 20) 28) 26) ZLY 90) 124) ZMJ 108) ZdG 80) 112) 76) ZVZ 12
    have Znab:= R ZqQ ZRX 60
    have Zoab:= R (R (R (R ZOI (R ZhQ ZeH 86) 88) Zvz 22) Zxz 94) Zqz 32
    have Zpab:= R (R (R (R (R (R ZoX (R ZzS (R (R ZkF ZzH 91) ZfK 107) 95) 109) ZdG 80) ZrN 128) ZWH 92) ZYR 11) ZTF 79
    have Zqab:= R ZfQ Zcab 76
    have Zrab:= R ZpQ (R (R (R ZiC (R (R (R ZRz (R ZkB (R (R (R ZjQ ZYY 87) ZPA 39) ZBz 23) 47) 31) ZxC 176) ZuC 160) 184) Zdy 24) Zmx 16) 56
    have Zsab:= R ZpQ (R ZrQ (R (R ZSR ZJD 190) ZLB 54) 62) 56
    have Ztab:= R (R (R ZzS (R ZjQ ZGI 87) 95) ZXx 23) Zyw 88
    have Zuab:= R ZSU ZKA 46
    have Zvab:= R ZlQ (R (R Zuab Zdy 24) Zmx 16) 32
    have Zwab:= R (R ZrQ (R (R (R (R ZzD (R ZkB (R (R (R (R ZjT ZbA 3) Zjx 14) Zgx 15) ZrD 29) 16) 61) ZxC 176) ZvC 166) ZJD 190) 62) ZQA 47
    have Zxab:= R ZpQ (R ZfQ (R ZiC (R ZmC (R (R (R Zkab (R ZgQ (R (R ZhS ZDE 68) Zpab 75) 84) 111) Zcy 20) Zyw 88) 55) 24) 76) 56
    have Zyab:= R (R ZfQ (R (R ZpQ (R Zmab (R (R (R ZkQ (R ZrQ (R (R Zaa (R (R ZoJ (R ZnJ (R (R (R (R ZlQ (R (R (R ZGV (R ZSU (R (R ZoV ZdB 47) ZsB 176) 46) 160) Zdy 24) Zmx 16) 32) (R ZfQ (R ZpQ (R ZrQ (R ZkQ (R (R (R (R (R (R (R ZfQ (R (R Zaa (R Zxab (R ZpQ (R ZiC Zdy 24) 56) 32) 63) ZZE 78) 76) Zsab 184) Zoab 30) ZWH 92) ZrN 128) ZdG 80) ZLB 54) 26) 62) 56) 76) 96) ZHL 58) ZLB 54) 74) 122) (R Zaa (R ZrQ (R ZpQ (R (R (R (R (R ZlQ (R (R (R ZGV (R ZkC ZuC 184) 160) Zdy 24) Zmx 16) 32) (R ZpQ (R Zaa (R (R (R (R (R (R (R (R (R ZrQ (R ZfQ (R (R (R (R (R (R (R ZpQ ZmC 56) (R (R ZnQ (R ZDJ (R (R ZJF (R ZyS ZyV 88) 93) ZhF 79) 75) 107) Zwab 43) 184) (R (R (R ZGV (R (R (R (R ZkB (R ZkC (R ZzD ZND 61) 55) 47) ZGD 190) ZuC 184) ZsB 176) 160) Zdy 24) Zmx 16) 32) Zoab 30) ZWH 92) ZdG 80) ZMJ 108) 76) 62) ZMA 46) ZOU 54) ZLK 128) ZYJ 78) ZWJ 102) ZTJ 109) Zkab 55) ZFK 111) 63) 56) 96) Zkab 55) ZFK 111) ZOU 54) 56) 62) 63) 110) 63) (R (R ZfQ (R (R (R ZrQ (R (R ZkQ (R ZpQ (R Zmab (R (R ZoJ (R (R (R Zvab (R ZpQ (R ZrQ (R (R ZfQ (R Zeab (R (R ZkQ (R (R (R (R (R (R ZiC Ztab 24) Zsab 184) (R ZpQ (R (R ZiC (R (R (R (R ZRz (R (R ZjQ (R ZYY ZXz 39) 87) ZBz 23) 31) ZxC 176) ZuC 160) Zmx 16) 184) Zdy 24) 56) 32) Zoab 30) ZWH 92) ZdG 80) 26) ZcN 128) 43) 76) ZLB 54) 62) 56) 96) ZLB 54) ZHL 58) 122) (R ZfQ (R (R Zeab (R ZpQ (R (R (R ZlQ (R (R (R (R ZMz (R (R (R ZkB ZoZ 47) ZuC 184) ZsB 176) 160) Zqz 30) Zdy 24) Zmx 16) 32) (R ZfQ (R (R (R (R (R (R Zeab (R ZpQ (R (R (R (R (R (R (R (R ZIT (R ZyX ZNE 71) 88) Zrab 32) ZJK 104) ZTJ 109) ZFK 111) ZYJ 78) ZOU 54) ZMA 46) 56) 43) ZMJ 108) Zoab 30) ZWH 92) ZcN 128) ZdG 80) 76) 96) ZMA 46) 56) 43) ZMJ 108) 76) 110) 48) 56) 26) ZLY 90) 62) ZlZ 126) ZMJ 108) 76) ZVZ 12) 127) 62) 26) ZlZ 126) ZLY 90) 48) 56) ZMJ 108) 76) ZVZ 12
    have Zzab:= R ZpQ (R Zmab (R (R ZfQ (R (R (R (R (R ZfQ (R (R (R ZpQ (R (R ZqQ (R (R ZUC (R (R (R (R (R Zaa (R (R Zlab (R ZuU (R (R (R (R (R (R ZkQ (R ZWZ (R ZgQ (R ZhQ (R (R (R ZgV ZsI 94) ZUH 92) ZnN 128) 86) 84) 96) 26) Zay 22) Zdy 32) Zcy 20) Zvw 16) ZQR 90) 126) 24) (R (R ZqQ (R (R (R ZpQ (R (R ZOX (R ZmC ZTB 55) 39) ZOU 54) 56) (R ZrQ (R (R ZWC ZRX 58) ZmD 188) 62) 184) ZXJ 126) 60) ZMJ 108) 110) 63) (R (R ZfQ (R (R Zmab (R (R ZqQ (R (R ZpQ (R ZUC (R (R (R (R (R ZuU (R ZoJ (R (R ZnJ (R (R ZkQ (R (R (R (R ZlQ (R (R (R ZNz (R (R ZMz (R (R ZiC (R ZjC (R (R (R (R (R ZjQ (R (R ZhQ (R ZEM (R (R (R (R (R ZJF (R (R (R ZSM (R ZTG (R ZXF (R (R ZSL ZhF 107) ZBH 91) 75) 83) 123) ZHE 71) ZpK 111) 79) ZpM 93) ZoM 109) ZZG 88) ZpL 119) 125) 86) ZvS 118) 87) Zrz 94) Zpz 22) ZCz 15) ZEz 95) 55) 54) ZrW 23) 30) ZWZ 63) 31) Zdy 24) Zmx 16) 32) (R (R (R ZpQ (R (R ZiC (R (R (R ZhQ (R (R ZEM (R (R (R (R ZJF (R ZXS (R (R (R (R ZTK (R ZXF ZOE 71) 104) ZoF 75) ZpK 111) ZVw 15) 92) 79) ZnS 95) ZpM 93) ZoM 109) 125) ZsI 94) 86) ZNB 22) ZvS 118) 54) (R (R (R (R (R ZgQ (R ZhQ (R ZjQ (R (R ZXS ZGI 95) ZUH 92) 87) 86) 84) ZXx 23) Zay 22) Zcy 20) ZdG 80) 24) 56) ZdG 80) ZZM 128) 96) (R (R ZpQ (R (R (R ZiC (R (R (R (R ZgQ (R ZlQ (R ZOI ZUH 92) 96) 84) Zdy 32) Zcy 20) Zyw 88) 24) ZLB 54) ZBM 94) 56) ZdG 80) 62) ZZE 78) 26) ZZM 128) 74) ZQR 90) 122) 126) (R (R ZpQ (R ZqQ (R (R (R (R (R ZrQ (R (R ZXC (R (R ZiC (R (R (R (R ZgQ (R ZlQ (R ZIT ZUH 92) 96) 84) Zdy 32) Zcy 20) Zyw 88) 24) ZmD 184) 188) Znab 58) 62) ZTJ 109) ZYJ 78) ZXJ 126) ZOU 54) 60) 56) ZMJ 108) 110) ZdG 80) ZgD 160) ZmD 184) 188) 56) Zaab 59) 60) Zyab 124) 48) ZMJ 108) 76) ZVZ 12) 127) ZmD 184) ZdD 148) ZgD 160) 188) Zaab 59) 60) Zyab 124) 56) ZdG 80) ZMJ 108) 76) ZVZ 12) (R (R ZqQ (R (R (R (R ZkQ (R ZrQ (R (R (R (R ZgQ (R ZlQ (R (R (R (R (R ZyF (R ZzF (R ZzS (R ZOI (R (R (R (R (R (R ZxI (R ZJF (R (R ZoJ (R (R (R (R ZyD (R (R (R Zuy (R (R ZvG (R ZhX (R (R Zaa ZGI 127) Zxab 63) 87) 83) ZgG 82) 18) ZJD 184) ZED 154) 190) ZKA 46) ZHL 58) ZLB 54) 122) ZTJ 110) 109) 86) ZSF 79) ZzH 91) ZZE 78) ZbF 10) ZyS 93) 94) 95) 75) 74) Zoab 30) ZrN 128) ZgH 88) ZDE 68) 96) 84) Zgy 25) ZWy 32) ZXy 20) 62) 26) ZZH 92) ZlZ 126) ZLY 90) 124) Zqab 60) 28) ZdG 80) ZMJ 108) 76) ZVZ 12) 48) 56
    have ZAab:= R (R Ztab Zdy 32) ZdN 128
    have ZBab:= R ZeB ZsB 176
    have ZCab:= R ZMz ZBab 160
    have ZDab:= R ZlG Zvx 19
    have ZEab:= R ZnQ (R ZwS ZhF 75) 107
    have ZFab:= R ZGU ZyK 103
    have ZGab:= R ZfQ (R ZEab ZFab 43) 76
    have ZHab:= R ZJF (R ZfQ (R ZEab (R (R ZSM (R (R Zjab ZXz 39) ZIM 111) 123) ZGab 111) 43) 76) 79
    have ZIab:= R ZnQ (R (R (R ZJF (R ZEJ ZrK 111) 109) ZML 123) ZEab 79) 107
    have ZJab:= R (R ZfQ (R (R ZkQ (R (R ZpQ (R (R (R ZfQ (R (R (R ZpQ (R Zmab (R (R ZoJ (R (R (R ZrQ (R (R Zvab (R ZpQ (R ZrQ (R (R ZkQ (R ZfQ (R (R (R (R (R (R ZiC Zsab 184) Zoab 30) ZAab 24) ZdN 128) ZWH 92) ZcG 80) 76) 26) ZLB 54) 62) 56) 96) ZLB 54) 62) ZHL 58) ZFL 126) 122) (R (R ZfQ (R (R ZkQ (R ZpQ (R Zmab (R (R Zmab (R (R (R ZfQ (R (R ZkQ (R (R ZpQ (R ZrQ (R (R ZlQ (R (R (R ZCab Zqz 30) Zdy 24) Zmx 16) 32) (R ZrQ (R (R ZfQ (R ZpQ (R (R ZfZ ZAab 24) (R ZrQ (R ZpQ (R (R (R (R (R ZfQ (R (R (R ZkQ (R ZrQ (R (R (R (R Zmab (R (R (R (R ZyD (R (R (R ZkM (R (R (R ZnQ (R ZjB (R (R (R ZzS Zrab 32) (R ZmQ (R (R ZRW ZPM 111) ZEY 119) 103) 95) ZPA 39) 47) 43) ZML 107) ZyV 88) 123) ZCC 60) ZHL 122) 58) Zzab 112) ZNJ 108) ZMA 46) 48) Zoab 30) ZdN 128) ZWH 92) 62) 26) ZLY 90) ZcG 80) 76) ZVZ 12) ZJD 190) ZxC 176) ZLB 54) 56) 62) 184) 56) 76) ZVZ 12) 62) 96) 62) 56) Zzab 112) 26) ZLY 90) 76) ZVZ 12) ZMA 46) 48) (R (R ZlQ (R (R (R ZaV (R (R (R ZNz (R (R ZMz (R (R (R (R (R ZjQ (R (R (R (R (R ZfQ (R (R ZpQ (R ZiC (R ZjC (R (R (R ZGM (R ZHab ZpM 93) 125) ZpL 119) ZvS 118) 55) 54) 56) ZNJ 108) 76) ZFL 122) ZXM 128) ZVJ 109) ZcK 78) 87) Zrz 94) Zqz 62) ZEz 95) ZrW 23) 30) ZWZ 63) 31) ZxC 184) ZsB 160) 176) Zdy 24) Zmx 16) 32) (R (R ZfQ (R ZpQ (R (R (R (R (R (R ZiC (R (R ZhQ (R (R ZUI ZeH 88) ZsI 94) 86) ZNB 22) 54) (R (R (R (R (R (R ZaV (R (R ZsS ZFV 88) Zmx 32) 16) ZpC 148) ZxC 176) ZXM 128) ZVJ 109) ZcK 78) 184) ZyZ 95) ZAab 24) ZWH 92) ZcG 80) 56) 76) ZXM 128) 96) 126) 48) 56) 26) ZLY 90) 76) ZVZ 12) 110) 48) 56) ZNJ 108) ZLY 90) 76) ZVZ 12) (R (R (R (R (R (R ZgQ (R ZlQ (R (R (R (R (R (R ZyF (R ZPI (R ZzF (R (R (R (R (R (R ZnS (R (R ZkF (R (R (R (R ZvG (R ZrQ (R ZkM (R ZQS (R (R (R (R Zuy (R (R ZiC ZsC 184) ZLB 54) 154) ZHL 58) Zoab 30) ZgG 18) 86) 122) 62) 82) ZML 123) ZvW 126) ZhX 83) 107) ZYR 11) 109) ZGI 87) ZSF 79) ZEI 91) ZZE 78) ZbF 10) 75) 95) 74) ZAab 24) ZdN 128) ZcG 80) ZgH 88) ZDE 68) 96) 84) Zgy 25) ZWy 32) ZXy 20) ZZy 60) ZZH 92) 28) 56) ZNJ 108) 26) ZLY 90) 76) ZVZ 12
    have ZKab:= R (R ZmT ZDz 31) Zmx 16
    have ZLab:= R (R ZfQ (R (R (R (R Zaa (R ZpQ (R (R ZiC (R ZmC (R (R (R (R Zkab (R ZPI (R ZOI (R ZjQ (R (R ZIU ZOF 78) ZPJ 109) 87) 94) 95) 111) ZXx 23) Zdy 32) Zyw 88) 55) 24) (R (R ZpQ (R ZfQ (R (R (R (R ZkQ (R ZrQ (R (R Zmab (R (R (R Zaa (R (R (R (R (R (R (R (R ZyD (R ZzD (R (R (R ZkM (R (R (R (R ZPI (R (R (R ZRL (R (R Zaa (R (R (R ZfQ (R (R (R ZmJ (R (R ZrQ (R (R Zmab (R (R ZpQ (R (R Zmab (R (R ZeB Zzab 112) ZMA 46) 48) (R (R (R ZhT (R (R ZQD (R (R (R ZDJ (R (R (R ZJF (R ZQy (R (R ZjT Zxx 3) ZUJ 102) 19) 109) ZYR 11) ZtT 79) 75) ZVA 111) ZQA 43) 47) ZSB 55) 51) Zjx 14) Zgx 15) 16) 56) ZMA 46) 48) ZrD 29) 62) ZZE 78) 74) ZHL 122) ZNJ 108) 76) ZVZ 12) ZHz 31) 63) ZJab 127) 107) ZAH 91) ZyS 93) 95) ZKab 32) ZRC 59) ZyV 88) 123) ZCC 60) ZHL 122) 61) 58) ZxC 176) ZtC 155) ZvC 166) ZbE 191) ZJD 190) ZuC 160) ZNJ 108) 63) ZJab 127) ZMA 46) 48) Zoab 30) 62) 26) ZLY 90) ZcG 80) ZWH 92) 76) 56) ZVZ 12) 184) 56) 63) ZJab 127) ZcG 80) ZWH 92) 76) ZVZ 12
    have ZMab:= R ZgQ (R ZrG ZcS 83) 84
    have ZNab:= R ZjB ZQA 47
    have ZOab:= R (R Zkab (R ZjQ (R ZIU ZPJ 109) 87) 111) ZUB 23
    have ZPab:= R (R ZfQ (R (R ZkQ (R ZpQ (R (R (R (R Zaa (R ZrQ (R (R Zmab (R (R (R ZfQ (R (R ZkQ (R (R Zmab (R (R (R (R Zaa (R ZrQ (R (R ZzD (R (R (R (R ZeB ZxC 176) (R (R ZRV Zjx 14) Zgx 15) 16) ZqD 45) ZrD 29) 61) ZJD 190) 62) 63) Zzab 112) ZJab 127) ZMA 46) 48) (R (R ZBD (R (R (R (R (R ZpQ (R (R (R (R ZTI (R (R (R (R (R (R ZLab (R (R (R (R ZnQ (R ZhQ (R (R Zaa (R (R ZgB (R (R (R (R ZEJ (R ZmQ (R (R ZRW (R ZmJ (R ZsL (R (R (R (R ZIU (R ZAV (R (R (R ZIG ZfL 118) ZRE 70) ZUJ 102) 104) 109) ZZE 78) ZRG 71) ZNG 85) 87) 74) 119) ZUL 122) 103) 123) ZSA 39) ZND 55) ZfW 111) 47) ZNJ 108) 63) ZMA 46) 86) 107) (R (R ZTw (R (R (R (R (R Zmab (R ZpQ (R (R (R Zaa (R (R (R (R ZnQ (R (R ZfQ (R (R (R (R ZnQ (R Zaa (R (R (R (R ZQD (R (R ZhV (R (R (R ZjQ (R ZRx ZIx 21) 23) ZfI 85) ZAI 87) 93) ZRC 123) 59) ZbE 191) ZrC 151) ZHz 31) 63) 107) (R (R (R ZEJ (R ZmJ ZUL 122) 123) (R (R ZnQ (R Zaa (R (R (R (R (R (R (R (R (R (R (R ZmQ (R ZDJ (R ZEJ (R ZRW (R (R (R (R (R ZsL (R ZQy (R ZMab (R ZIU (R (R ZjT ZUJ 102) Ztx 3) 109) 20) 19) 87) ZYL 116) ZnF 68) ZCH 91) ZYR 11) 119) 123) 75) 103) ZVA 111) ZSA 39) ZMD 59) ZND 55) ZNJ 108) ZMA 46) ZWH 92) ZvC 166) ZtC 155) ZHz 31) 63) 107) Zgx 15) 74) ZVA 111) 47) ZOab 55) ZNJ 108) 76) ZVZ 12) 107) ZNab 43) ZxC 176) ZMA 46) 63) ZJab 127) Zzab 112) 56) 48) Zrw 7) Zvw 24) (R (R ZjT ZQV 3) ZbK 102) 78) ZJx 149) 141) Zgx 15) 16) ZNab 43) Zzab 112) 128) ZvC 166) ZxC 176) Zoz 29) Zvz 22) Zwz 14) 95) Zxz 94) (R ZGV Zmx 16) 32) ZuC 160) 56) ZWH 92) ZcG 80) ZqD 45) ZpD 53) 61) Zxy 58) 30) 26) ZLY 90) 76) ZVZ 12) ZMA 46) 48) ZJD 190) 62) 63) ZJab 127) ZFV 88) ZpC 148) 56) 26) ZLY 90) 76) ZVZ 12
    have ZQab:= R ZpQ ZlT 56
    have ZRab:= R ZBA (R (R ZvA (R ZyB ZBB 177) 169) ZaA 51) 41
    have ZSab:= R ZmC Zkab 55
    have ZTab:= R ZgB ZND 47
    have ZUab:= R Zty ZED 154
    have ZVab:= R ZmC ZOab 55
    have ZWab:= R ZpQ (R ZlT Zcy 24) 56
    have ZXab:= R ZQab Zvw 24
    have ZYab:= R ZrQ (R Zmab (R (R (R Zaa (R (R ZfQ (R (R ZkQ (R (R ZpQ (R (R ZlQ (R (R (R ZGV (R (R (R ZgB (R (R (R ZkC ZLB 54) Zkab 55) ZVA 111) 47) ZuC 184) ZsB 176) 160) Zdy 24) Zmx 16) 32) (R ZrQ (R ZpQ (R (R (R Zaa (R (R (R ZgQ (R (R (R ZfQ (R (R (R (R ZpQ (R (R Zaa (R (R (R ZgQ (R (R ZyF (R (R ZrQ (R (R ZkQ (R (R (R (R (R Zaa (R ZpQ (R (R ZrQ (R Zmab (R (R (R (R ZzD ZcT 190) (R Zmab (R (R (R (R ZnQ (R (R (R (R ZLab (R (R (R ZfQ (R (R (R (R ZrQ (R (R (R Zaa (R (R (R ZkQ (R (R (R (R (R ZpQ (R (R (R (R (R (R ZTI (R ZQab (R (R (R (R (R ZgQ (R (R ZhQ (R (R (R (R (R ZzF (R (R (R (R ZhV (R (R (R (R (R (R (R ZJF (R ZqG (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZyF (R ZyD (R ZUab ZbF 10) 190) 74) (R ZrQ (R (R ZfQ (R (R ZkQ (R (R (R (R (R (R (R ZmJ (R (R (R ZBN ZGN 202) ZbF 10) ZEO 252) 74) ZBO 250) ZCC 60) ZHL 122) ZKN 204) ZNJ 108) ZaO 218) 26) ZLY 90) 76) ZJO 254) 62) 58) ZMN 210) ZTN 213) ZjO 230) ZwO 247) ZON 211) ZRS 18) ZCG 85) ZUJ 102) Zkab 55) ZrO 239) ZCO 251) ZMab 19) 82) 109) ZxJ 111) ZRC 59) ZYL 116) ZZN 217) ZIN 203) ZhF 79) 123) ZlH 89) ZbO 219) ZkT 11) 75) ZkI 93) ZNR 91) ZDE 68) ZWN 215) 86) ZUN 214) 84) ZQN 212) ZXx 23) Zay 22) Zcy 20) 24) 94) ZiO 224) (R (R ZGV (R ZkC (R ZTab ZsB 176) 55) 160) Zdy 24) 32) ZHO 253) ZsD 125) ZzO 248) 56) ZMO 256) ZtO 240) Zzab 112) ZNJ 108) 26) ZLY 90) ZLO 255) 63) ZJab 127) ZoO 238) 62) ZcO 220) ZcG 80) ZWH 92) 76) ZVZ 12) ZuO 246) 128) ZeO 222) ZhO 223) ZmO 235) 107) (R (R ZfQ (R (R (R ZrQ (R (R Zaa (R (R ZkQ (R (R (R ZpQ (R Zmab (R (R (R ZNab (R (R (R ZyD (R ZzD (R (R (R (R ZQab (R (R ZgQ (R (R ZzF (R (R ZRab (R ZSab ZzJ 111) 107) ZYR 11) 75) ZDE 68) 84) Zcy 20) 24) ZpD 53) ZqD 45) ZBC 57) 61) 58) ZuB 171) ZID 190) 176) ZQC 59) ZQA 47) 48) 56) Zzab 112) ZNJ 108) 26) ZLY 90) 63) ZJab 127) 62) ZcG 80) ZWH 92) 76) ZVZ 12) 43) ZPab 184) ZMA 46) 48) 61) Zzab 112) ZMA 46) 48) 62) ZVab 95) 56) 63) ZJab 127) ZPab 184) (R (R (R ZTI ZVab 95) Zxz 94) Zqz 32) 30) ZXab 16) 26) ZLY 90) 62) ZZE 78) 74) ZDE 68) 84) ZWab 20) ZPab 184) 63) ZJab 127) 56) ZcG 80) ZNJ 108) ZWH 92) 76) ZVZ 12) ZgH 88) 84) ZWab 20) ZPab 184) 63) ZJab 127) ZLB 54) 56) 62) 96) 56) Zzab 112) 26) ZLY 90) 76) ZVZ 12) 63) ZJab 127) ZMA 46) 48) 62
    have ZZab:= R ZrQ (R ZzD ZhT 61) 62
    have Zabb:= R (R ZfQ (R (R ZkQ (R ZYab (R (R ZlQ (R (R (R (R (R ZgQ (R (R ZyF (R (R (R (R (R ZzF (R (R (R (R (R (R (R ZrQ (R Zmab (R (R (R Zaa (R (R (R (R (R (R (R (R ZnQ (R (R (R (R ZpQ (R Zaa (R (R ZnQ (R (R (R (R ZlQ (R (R ZgQ (R (R (R (R (R (R (R ZrQ (R (R (R (R (R (R (R ZgB (R (R (R (R (R ZEJ (R (R ZmQ (R (R (R ZRW (R (R ZsL (R (R ZAV (R (R (R ZeK (R (R (R (R (R ZlQ (R (R ZgQ (R (R (R ZrQ (R ZzS (R ZTI (R (R (R (R ZzD (R ZPy ZOD 31) 61) ZMab 19) Zxz 30) ZYL 116) 94) 128) 62) ZDE 68) ZgH 88) 84) ZcG 80) 96) ZRC 59) (R (R (R (R (R (R (R ZrG (R ZvG (R (R (R (R (R (R (R ZzN ZeO 222) ZMN 210) Zoab 30) ZRS 18) ZYL 128) ZWN 215) ZTN 213) 82) 116) ZPN 211) ZgO 223) ZSG 23) ZNG 85) ZPG 83) ZHz 31) 95) ZHO 253) ZQJ 125) 109) ZjO 230) ZcJ 102) 104) ZJE 71) 87) ZCO 251) 119) ZRC 59) ZwO 247) 103) ZkO 231) 123) Zkab 55) ZrO 239) ZSA 39) ZfW 111) 47) ZzO 248) ZMO 256) ZtO 240) ZLO 255) ZoO 238) ZJO 254) 62) ZdO 220) ZQN 212) ZiO 224) ZYN 217) ZDE 68) ZgH 88) 84) ZcG 80) 96) ZIN 203) ZuO 246) ZmO 235) 107) ZNab 43) 63) 56) ZbO 219) (R (R (R (R ZTI (R (R (R ZZab (R (R ZBD ZhT 61) Zly 58) 30) (R Zaa (R (R ZPy ZEB 19) ZPC 59) 63) 51) ZHz 31) 95) (R ZrQ (R (R ZzD ZSV 61) Zxz 30) 62) 94) Zjx 14) Zgx 15) 16) ZiF 91) 107) ZNab 43) ZxC 176) ZtC 155) ZJD 190) ZKN 204) Zzab 112) ZaO 218) 63) ZJab 127) ZMA 46) 48) 62) Zgy 25) ZEO 252) ZZy 60) ZgH 88) ZZE 78) ZYR 11) 75) ZGN 202) ZbF 10) ZBO 250) ZkJ 122) 74) ZDE 68) 84) ZXy 20) ZZH 92) ZNJ 108) ZcG 80) 96) ZWy 32) 28) 26) ZLY 90) 76) ZVZ 12
    have Zbbb:= R ZfQ (R (R (R (R (R (R (R (R (R (R (R (R (R (R Zaa (R ZpQ (R (R (R (R ZnQ (R (R (R (R ZzS (R ZUI (R ZKab Zzz 30) 94) 32) ZcG 80) ZWH 92) (R (R (R (R (R (R ZOI (R (R ZgB (R (R Zjab ZSA 39) ZfW 111) 47) Zmx 16) 32) ZHS 94) ZsL 119) ZtT 79) ZIU 87) ZOab 55) 95) 107) ZNab 43) ZxC 176) ZuC 160) 56) 63) ZcG 80) ZWH 92) ZiN 128) ZNJ 108) ZMA 46) ZVJ 109) ZcK 78) (R (R (R ZgQ (R ZPI (R ZOI (R (R ZHS (R ZzF ZSF 75) 79) ZDE 68) 94) 95) 84) ZWy 32) ZXy 20) 28) ZNJ 108) ZVJ 109) ZiN 128) ZcG 80) ZWH 92) 76
    have Zcbb:= R ZaV ZsB 176
    have Zdbb:= R (R Zaa (R (R ZfQ (R (R ZkQ (R (R ZpQ (R Zmab (R (R ZpQ (R ZrQ (R (R (R ZfQ (R ZYab (R (R (R (R ZkQ (R (R ZlQ (R (R (R ZgQ (R (R ZyF (R (R (R Zaa (R ZpQ (R (R (R (R ZfQ (R Zmab (R (R (R (R Zaa (R ZrQ (R ZkQ (R ZYab (R (R ZlQ (R (R (R ZgQ (R (R (R ZyF (R (R (R (R ZzF (R (R (R ZpQ (R ZTI (R (R ZQab (R (R ZhQ (R (R (R (R ZfQ (R (R ZkQ (R ZYab (R (R ZlQ (R (R (R ZgQ (R (R (R ZTI (R ZpQ (R Zmab (R (R (R Zaa (R ZrQ (R (R ZQab (R (R ZhQ (R (R (R (R (R (R (R ZzS (R (R (R ZyF (R (R (R (R ZzF (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R (R ZgB (R (R ZnQ (R ZhV (R (R (R (R (R (R (R (R (R (R (R ZJF (R (R ZqG (R (R (R (R (R (R (R (R (R (R (R ZAN ZMN 210) ZTN 213) ZjO 230) ZHO 253) ZON 211) ZRS 18) ZCG 85) ZUJ 102) ZQJ 125) ZwO 247) ZMab 19) 82) ZCO 251) 109) ZbO 219) Zkab 55) ZrO 239) ZkO 231) ZYL 116) ZRC 59) ZhF 79) ZiF 91) ZVA 111) ZSA 39) 123) 107) ZmO 235) 47) ZNab 43) ZKN 204) ZzO 248) ZMO 256) ZtO 240) Zzab 112) ZaO 218) ZLO 255) ZoO 238) ZMA 46) ZJO 254) ZdO 220) ZEO 252) ZZy 60) ZQN 212) ZiO 224) ZYN 217) Zgy 25) ZGN 202) ZbF 10) ZBO 250) ZkJ 122) ZIN 203) ZYR 11) 75) ZuO 246) ZXab 16) ZZE 78) 74) ZDE 68) ZhO 223) 128) ZeO 222) Zxz 30) ZUN 214) ZWN 215) ZXx 23) ZkI 93) 86) Zay 22) 24) Zabb 184) 62) 63) ZJab 127) ZNJ 108) 48) 56) 94) ZZH 92) ZgH 88) 84) ZXy 20) ZcG 80) 96) ZWy 32) 28) 26) ZLY 90) 76) ZVZ 12) (R (R (R ZyD (R ZzD (R (R (R (R (R ZnQ (R (R ZRab ZQC 59) ZQA 47) 43) (R (R ZJF (R ZSab ZPJ 111) 109) ZhF 79) 107) ZpD 53) ZqD 45) ZBC 57) 61) 58) ZuB 171) ZID 190) 176) ZkI 93) 86) Zay 22) 24) Zxz 30) 94) 56) ZMA 46) ZYR 11) 75) Zabb 184) ZgH 88) ZZE 78) 74) ZDE 68) ZcG 80) 84) ZXy 20) ZZH 92) 96) ZWy 32) 28) 26) 62) 63) ZJab 127) ZLY 90) ZNJ 108) 48) 76) ZVZ 12) ZVab 95) Zabb 184) 56) 63) ZJab 127) ZZE 78) 74) ZDE 68) 84) ZXy 20) ZcG 80) 96) ZWy 32) 26) ZLY 90) ZNJ 108) ZZH 92) 28) 76) ZVZ 12) ZLB 54) 62) 56) (R (R ZlQ (R (R (R (R (R ZNz Zcbb 160) ZDz 31) Zdy 24) Zmx 16) ZWy 28) 32) (R ZpQ (R (R (R Zaa (R ZpQ (R (R ZlQ (R (R (R (R (R ZNz (R (R (R ZgB (R ZkC (R Zkab ZVA 111) 55) 47) ZuC 184) ZsB 176) 160) ZDz 31) Zdy 24) Zmx 16) ZWy 28) 32) (R (R (R Zaa (R ZfQ (R (R (R (R (R ZpQ (R ZmC (R ZiC (R Zkab Zfab 111) 24) 55) 56) (R (R Zbbb (R (R (R ZgQ (R ZjQ (R ZTU ZXy 28) 23) 20) ZbH 87) ZgH 84) 88) ZpC 148) 184) ZiN 128) ZWH 92) ZcG 80) 76) 63) ZVJ 109) ZcK 78) 96) 56) 63) ZMA 46) (R (R ZhQ (R (R Zaa (R ZfQ (R (R (R (R (R (R ZUI (R ZOI (R (R (R ZjC Zdy 24) ZOab 55) Zbbb 184) 32) 95) ZeH 88) ZsI 94) ZiN 128) ZWH 92) ZcG 80) 76) 63) ZcK 78) 86) ZNB 22) 54) 56) 96) 126) 48) 56) Zzab 112) 26) ZLY 90) 76) ZVZ 12) 63) ZJab 127
    have Zebb:= R ZEJ (R ZjB ZVA 47) 111
    have Zfbb:= R ZyD ZUab 190
    have Zgbb:= R ZHO (R ZGO ZsD 61) 125
    have Zhbb:= R ZpQ (R Zmab (R (R ZfQ (R (R (R ZkQ (R (R Zaa (R (R ZoJ (R (R ZrQ (R (R (R ZlQ (R (R (R (R (R ZNz (R ZlT ZuC 184) 160) ZDz 31) Zdy 24) Zmx 16) ZWy 28) 32) (R (R Zaa (R (R ZfQ (R (R (R ZoJ (R (R ZrQ (R ZpQ (R (R ZnJ (R (R (R (R (R Zmab (R (R (R (R (R ZgQ (R (R ZzF (R (R ZpQ (R Zaa (R ZrQ (R (R (R (R ZpQ (R ZrQ (R (R ZmC (R ZgQ (R (R (R Zkab (R (R (R ZjQ (R (R ZmQ (R (R ZUG (R ZTG (R (R ZkF (R (R ZJF (R (R (R ZUI (R (R (R ZgQ (R ZsG (R ZqG (R (R ZhX ZaH 87) ZBH 91) 88) 83) 84) ZcM 116) ZQS 82) 128) ZxG 86) ZcI 94) 93) ZqK 109) 107) ZBH 91) 83) 85) ZJE 71) 103) ZTF 79) 87) ZVB 119) ZTB 39) 111) ZUB 23) ZgH 88) 84) 55) ZLB 54) 62) 56) (R (R (R ZkF (R ZmC (R (R Zkab (R (R ZjQ (R ZmQ (R ZIU ZqK 109) 103) 87) ZTB 39) 111) ZUB 23) 55) 107) ZSF 79) ZzH 91) 95) ZWab 20) ZLB 54) 62) 63) 56) ZYR 11) 75) ZDE 68) 84) ZWab 20) (R ZpQ (R ZrQ (R ZfQ (R (R (R Zaa (R (R (R (R (R ZrQ (R ZkQ (R ZyD (R (R Zoab (R ZnQ (R Zebb ZUL 123) 107) 128) ZNab 43) 30) 26) 62) ZcG 80) ZWH 92) ZJD 190) ZxC 176) 63) ZKA 46) ZLB 54) 76) 62) 56) 184) ZWH 92) ZcG 80) 48) Zzab 112) ZLY 90) ZZE 78) ZHL 58) 74) ZLB 54) 56) 62) ZFL 126) 122) Zdbb 110) ZNJ 108) 76) ZVZ 12) 63) ZJab 127) 96) ZLB 54) 62) ZFL 126) 122) Zdbb 110) 63) ZJab 127) 26) ZLY 90) ZNJ 108) 76) ZVZ 12) 48) 56
    have Zibb:= R ZTC Zqab 28
    have Zjbb:= R ZfQ (R (R ZqQ (R (R (R ZtS (R ZjB (R (R (R (R ZgQ (R ZmQ (R (R (R ZrG (R ZRW (R ZBF (R (R ZhX ZnL 87) ZBH 91) 75) 119) 83) ZgH 88) ZDE 68) 103) 84) ZPA 39) ZRA 111) Zez 20) 47) 28) ZxC 176) ZmD 188) 60) ZcG 80) 76
    have Zkbb:= R ZqQ (R (R ZfQ (R Zibb Znab 58) 76) ZVZ 12) 60
    have Zlbb:= R (R ZqQ (R (R ZpQ (R Zmab (R (R ZfQ (R ZrQ (R (R ZuU (R (R (R (R ZnQ (R ZlJ (R (R (R ZYC (R (R (R ZES (R ZiC Zvw 24) 16) ZmD 184) ZkD 176) 188) ZLW 58) ZMC 59) 122) 43) ZfF 74) ZJJ 107) ZLB 54) 108) (R ZrQ (R ZpQ (R (R Zmab (R (R ZrQ (R (R ZqQ (R ZpQ (R (R ZfQ (R (R ZlQ (R (R (R (R (R ZqQ (R ZlQ (R (R ZpQ (R (R Zmab (R (R (R (R ZfQ (R (R ZiC (R (R (R (R (R (R ZXC (R ZgB (R Zaa (R ZnQ (R ZXU ZNC 123) 107) 127) 47) 59) ZtS 43) ZWZ 63) ZxC 176) ZmD 188) ZuC 160) 184) Znab 58) 76) ZVZ 12) Zzab 112) Zmx 16) 48) Zdy 24) 56) Zcz 28) 32) 60) Zhbb 124) (R (R ZnQ ZKZ 43) ZJJ 107) 108) Zcz 28) Zmx 16) 32) (R ZrQ (R (R ZqQ (R ZpQ (R (R ZfQ (R (R (R ZfQ (R (R Zmab (R (R ZrQ (R (R ZqQ (R (R ZpQ (R (R (R ZfQ (R (R Zmab (R (R ZrQ (R (R ZqQ (R (R ZpQ (R (R (R (R Zaa (R (R ZXC (R (R (R (R ZBD (R ZiC (R ZmC (R ZTab Zvw 16) 55) 24) 61) ZmD 184) ZkD 176) ZKD 190) 188) ZKC 59) 63) (R ZpQ (R ZfQ (R (R (R ZrQ (R (R ZqQ Zibb 60) (R (R (R ZyD (R ZiC (R (R (R (R ZkS (R ZhQ ZtI 86) 94) Zay 22) Zdy 32) Zyw 88) 24) 30) ZmD 184) ZKD 190) 188) 62) ZMA 46) ZcG 80) 76) 56) 127) Zqab 28) Znab 58) 56) Zzab 112) 60) Zhbb 124) 62) ZMA 46) 48) ZcG 80) 76) ZVZ 12) (R (R ZnQ (R (R Zaa (R (R (R ZNab (R (R (R (R ZiC (R ZmC (R (R Zkab (R ZPI ZmZ 95) 111) Zyw 88) 55) 24) ZuS 32) ZxC 184) ZkD 188) 176) ZQA 47) ZwN 128) 63) (R ZfQ (R ZpQ (R ZqQ (R (R (R ZnQ (R (R (R (R ZiC (R (R (R (R (R ZKZ (R ZkS (R ZhQ (R (R ZkQ ZnI 90) ZZy 26) 86) 94) 28) Zay 22) Zdy 32) Zyw 88) Zvw 16) 24) Zjbb 184) ZcG 80) ZfF 74) 43) ZJJ 107) ZXK 116) 60) 56) 76) 127) 43) ZJJ 107) 108) 56) Zzab 112) 60) Zhbb 124) 62) ZMA 46) 48) ZcG 80) 76) ZVZ 12) (R (R (R (R ZkQ (R ZgQ (R (R (R ZTC ZKS 188) Zcy 24) ZCC 58) 20) 26) ZUH 84) ZPH 90) ZXH 28) 92) 76) ZVZ 12) 56) 60) Zhbb 124) 62) 96) 76) ZVZ 12) 56) 60) Zhbb 124) 62) ZMA 46) 48) ZLB 54) 56) 62) 110) 62) 76) ZVZ 12) 48) 56) Zzab 112) 60) Zhbb 124
    have Zmbb:= R ZsS ZaN 128
    have Znbb:= R (R ZUI ZaN 128) ZyZ 95
    have Zobb:= R (R (R (R (R (R ZgQ (R ZlQ (R ZhQ (R ZjQ (R (R (R (R ZTI ZIU 95) ZsI 94) ZcG 80) ZUH 92) 87) 86) 96) 84) ZXx 23) Zay 22) Zdy 32) Zcy 20) Zyw 88
    have Zpbb:= R ZLZ Zmx 16
    have Zqbb:= R Zlbb (R (R ZqQ (R (R Zmab (R (R ZfQ (R (R (R ZfQ (R ZpQ (R Zlbb (R (R (R (R (R Zmab (R (R (R ZqQ (R (R ZmJ (R (R ZkQ (R (R (R ZiC (R ZjC (R (R (R (R ZhQ (R (R ZlQ (R (R (R Zaa (R ZWZ (R Zkab (R (R ZgB ZVA 47) ZsB 176) 111) 160) 63) (R ZhQ (R (R (R (R ZlQ (R (R ZqQ (R ZkQ (R (R (R (R ZaV (R (R (R ZNz (R (R ZMz (R (R ZUC (R (R ZjQ (R (R (R (R (R ZJF (R (R (R ZVR ZxG 85) ZpM 125) ZkH 89) 93) ZMy 91) ZDy 25) ZEab 79) Zrz 94) 87) ZEz 95) 59) ZtS 43) 30) ZrW 23) 31) ZkD 188) ZsB 160) 176) ZVJ 109) ZcK 78) ZZy 28) 26) 60) Zmx 16) 32) Zobb 24) ZcK 78) ZVJ 109) 86) 127) Zmx 16) 32) (R ZpQ (R (R ZqQ (R ZfQ (R (R (R (R Zaa (R (R Zkab (R ZUC (R (R ZjB ZkD 176) ZVA 47) 188) 111) ZKC 59) 63) (R (R (R (R (R ZqQ (R (R (R ZQI (R ZGM (R (R (R ZaV (R ZJF (R (R ZEab ZtS 43) ZkD 188) 79) 176) ZpM 93) Zmx 16) 125) 32) ZaN 128) ZyZ 95) 60) ZrJ 122) ZVJ 109) ZcK 78) ZcG 80) 127) ZeH 88) ZsI 94) 76) 60) ZMA 46) 56) 96) 86) ZNB 22) ZLB 62) ZvS 118) 55) 54) (R ZqQ (R ZfQ (R (R ZkQ (R (R (R (R (R (R (R (R (R ZnQ (R (R ZlQ (R (R (R ZNz (R (R (R (R ZMz (R (R ZjQ (R Zaa (R ZEJ (R (R (R (R (R (R ZhQ (R ZJF (R ZXC (R (R (R (R ZVR ZkH 89) Ziy 25) ZpM 125) ZxG 85) 58) 93) 86) ZPL 91) ZQL 59) ZEab 79) Zrz 94) Zpz 22) 123) 127) 87) ZEz 95) 30) ZfW 111) ZWZ 63) ZrW 23) 31) Zdy 24) Zmx 16) 32) (R ZqQ (R ZfQ (R (R ZkQ (R (R (R (R ZnQ (R (R ZfQ (R (R (R (R (R ZqQ (R (R (R (R ZaV (R ZUC (R (R (R (R Zaa Zmbb 127) ZFV 88) ZKC 63) Zmx 32) 59) 16) ZVJ 109) ZcK 78) ZZy 28) 60) ZmD 188) ZxC 176) ZpC 148) ZcG 80) 76) (R (R (R ZDJ (R ZCJ (R (R ZTL ZGJ 127) ZNC 59) 123) 111) ZoF 75) ZJH 91) 92) 107) ZtS 43) ZmD 188) ZZy 28) 26) ZaF 90) 76) 60) 96) 107) ZtS 43) ZxC 176) ZmD 188) ZuC 160) ZMA 46) ZVJ 109) ZcK 78) ZZy 28) 26) ZaF 90) 76) 60) 184) ZZy 28) 26) ZaF 90) 74) Zzab 112) 60) Zhbb 124) ZMA 46) 48) ZrJ 122) Zobb 24) ZcK 78) ZVJ 109) 126) 56) 76) ZVZ 12) (R (R ZnQ (R (R ZlQ (R (R ZLZ Zcz 28) Zmx 16) 32) (R ZfQ (R ZpQ (R ZqQ (R (R (R ZnQ (R (R (R (R (R (R (R (R ZiC (R ZjC (R (R ZhQ (R (R (R (R Zaa (R (R ZNab (R (R ZtS (R (R ZTI Zhz 92) ZuS 32) 28) ZkD 188) 176) ZOab 95) 63) (R (R (R ZnQ (R (R (R Znbb (R ZQI (R Zpbb ZXH 28) 32) 92) ZaN 128) ZyZ 95) 43) ZJJ 107) ZcG 80) 127) ZeH 88) ZsI 94) 86) ZNB 22) 55) 54) (R ZqQ (R (R (R ZtS (R (R (R Zaa Zjbb 127) Zhz 92) ZNab 63) 28) ZxC 176) ZmD 188) 60) 184) ZcG 80) ZMA 46) Zobb 24) ZcK 78) ZVJ 109) ZfF 74) 43) ZJJ 107) ZXK 116) 60) 56) 76) 96) 43) ZJJ 107) 108) 76) ZVZ 12) 48) Zzab 112) 60) Zhbb 124) 126
    have Zrbb:= R ZqQ ZTC 60
    have Zsbb:= R ZpQ (R ZjC (R Zkab (R (R ZjB ZjA 46) ZVA 47) 111) 55) 56
    have Ztbb:= R (R ZnQ (R ZLZ Zvw 16) 43) ZJJ 107
    have Zubb:= R (R ZfQ (R ZpQ (R Zmab (R (R ZpQ (R Zmab (R (R ZfQ (R (R (R ZqQ (R Zlbb (R (R (R (R Zlbb (R (R ZqQ (R (R ZpQ (R Zmab (R (R ZfQ (R ZoJ (R (R (R ZnJ (R ZkQ (R (R (R ZlQ (R (R (R (R ZiC (R ZjC (R (R Zaa (R (R ZWZ (R ZXC ZgD 188) 160) ZKC 59) 63) (R ZpQ (R ZlQ (R (R (R ZqQ (R (R Zrbb (R (R (R (R (R ZjQ (R (R ZfB (R ZYY (R ZeB (R (R Zww ZlA 6) ZsA 7) 46) 39) 47) Zmx 16) 87) ZrW 23) ZkD 176) ZaD 136) ZgD 160) 188) ZZy 28) 60) Zmx 16) Zdy 24) 32) 56) 127) 55) 54) (R ZqQ (R ZkQ (R (R ZTC ZmD 188) ZZy 28) 26) 60) 184) Zdy 24) Zmx 16) 32) (R ZqQ (R (R (R ZpQ (R (R Zrbb (R (R (R (R (R (R Zaa (R (R (R ZpQ (R ZiC (R ZmC (R (R Zkab (R ZfB ZVA 47) 111) Zvw 16) 55) 24) 56) (R (R ZhQ (R (R (R Zsbb (R (R (R (R Zobb (R ZgQ (R (R Zaa (R ZOI (R ZTI (R (R (R ZxS (R ZQD ZVA 47) 111) ZHz 31) ZuM 125) 95) 128) 63) ZUH 92) 84) 109) ZhC 55) Zdy 32) Zcy 20) 24) ZeH 88) ZsI 94) 86) ZNB 22) 54) ZKC 59) 63) (R (R ZqQ (R (R ZpQ (R (R ZpQ (R (R ZiC (R (R (R (R ZkS (R ZhQ ZsI 86) 94) Zay 22) Zdy 32) Zyw 88) 24) (R (R ZpQ (R (R (R (R ZhQ (R (R ZEM (R (R ZoS ZeH 88) ZoM 109) 125) ZsI 94) 86) ZNB 22) ZLB 62) ZvS 118) 56) ZaN 128) 54) 56) (R (R ZgQ (R (R ZiC (R ZjC (R (R (R ZBx (R (R (R ZCx (R ZTC ZdD 188) 148) (R (R (R ZjQ (R (R ZhQ (R (R (R ZTG (R (R ZHG ZKE 70) ZsI 94) 71) ZGI 95) ZpL 119) 86) Zvx 83) 87) Znx 22) Zox 82) 19) ZTU 23) 18) ZFV 88) ZvS 118) 55) 54) Zcy 24) 20) ZUH 84) 92) 56) ZZy 28) 60) ZcG 80) 127) ZmD 184) ZkD 176) ZdD 148) ZcE 191) 188) ZcG 80) 56) ZZE 78) ZZy 28) 60) 96) ZZy 28) 26) 74) ZqW 58) ZQR 90) 122) 76) ZVZ 12) 48) 56) Zzab 112) 60) Zhbb 124) 126) Zqbb 110) (R (R (R ZnQ (R ZlJ (R (R (R (R ZYC (R ZkQ (R (R (R (R (R (R ZiC (R (R Zaa (R (R ZlQ (R (R ZCZ ZeZ 87) Zmx 16) 32) (R ZpQ (R (R ZiC (R (R ZhQ (R (R (R (R ZpQ (R (R ZiC (R (R (R (R (R ZhQ (R (R ZEM (R (R (R (R (R ZnQ (R (R ZQI Zpbb 32) ZnS 95) 43) ZJJ 107) ZcG 80) ZeH 88) ZoM 109) 125) ZsI 94) 86) ZNB 22) ZaN 128) ZLB 62) ZvS 118) 54) Ztbb 24) 56) (R (R (R ZPF ZrI 94) ZEE 70) ZUw 14) 78) ZcG 80) ZfF 74) 86) ZNB 22) 54) Ztbb 24) 56) 96) 127) Zsbb 63) 54) Ztbb 24) ZZy 28) ZmD 184) ZkD 176) ZgD 160) 26) 188) ZIL 90) ZLW 58) ZMC 59) 122) 43) ZfF 74) ZJJ 107) 108) Zqbb 110) 126) 60) Zhbb 124) Zzab 112) 76) ZVZ 12) 48) 56) (R (R (R (R (R (R ZqQ (R ZlQ (R ZrQ (R Zaa (R (R (R (R (R (R (R ZkQ (R (R ZoJ (R ZgQ (R (R (R (R (R Zmbb (R ZRI (R (R (R (R ZhQ (R ZjQ (R (R (R (R ZFR (R ZLx ZOx 150) 148) Zmw 6) Znx 18) ZNB 54) 23) 22) ZvI 30) ZbH 87) ZeH 86) 94) 88) ZXy 28) ZyZ 95) ZcK 78) ZVJ 109) 20) 110) ZpZ 84) 26) ZAab 24) ZFL 122) ZWH 92) ZcG 80) ZLY 90) ZNJ 108) 127) 126) 96) 124) ZBE 128) ZlE 63) ZrE 62) ZAE 32) ZvE 60) 64) 48) 56) 76) ZVZ 12
    have Zvbb:= R ZrQ (R (R ZhQ (R (R (R ZLx (R (R (R ZgQ ZrT 84) Znx 20) ZeL 118) 18) Zmw 6) ZPB 54) 22) ZhJ 104) 62
    have Zwbb:= R (R (R (R ZjQ (R ZhQ (R ZgQ (R (R (R (R ZrT (R ZUI (R ZqG ZFG 82) 94) 118) ZUK 116) ZDE 68) ZIU 95) 84) 86) 87) Zby 20) ZZx 22) ZWx 23
    have Zxbb:= R Zaa (R (R ZTY ZUB 23) ZTB 39) 63
    have Zybb:= R ZfQ (R (R (R ZoQ (R (R (R (R (R ZNK (R (R ZOK (R (R ZrQ (R (R (R ZlQ (R (R (R (R ZnC (R Zxbb (R (R ZoQ (R (R ZfQ (R (R (R ZNK (R ZOK (R (R (R (R (R ZmQ (R ZJF (R (R ZjQ (R (R (R (R ZWG (R (R ZjQ (R ZfQ (R ZUG (R ZWG (R (R ZzF (R (R ZkF ZBH 91) ZYR 11) 75) ZLE 68) 83) 71) 76) 87) (R (R (R ZgQ ZDab 20) ZYH 84) ZNH 91) 92) 83) (R (R (R (R ZhQ (R (R (R ZEL (R ZMx (R (R (R ZgQ ZVV 20) ZOx 148) ZUK 84) 150) 116) Zmw 6) ZeL 118) 22) ZzG 21) ZxG 86) ZcH 88) 85) ZLI 95) ZcH 88) 87) ZWB 23) 93) 39) ZpK 79) ZmK 103) ZTS 107) ZPJ 109) 111) 110) ZhJ 104) ZdG 80) 76) ZoN 128) 112) ZgC 119) 127) 55) Zqz 30) ZWy 28) Zdy 24) 32) (R (R (R (R (R ZoX (R (R (R ZnC (R Zxbb (R (R (R ZoX (R (R (R (R (R (R ZmQ (R ZJF (R ZUI (R (R (R (R ZjQ (R (R ZWG (R ZEL (R (R ZlG ZUK 84) ZzP 19) 116) 83) ZeL 118) 87) ZcI 85) ZkI 86) ZWB 23) 94) 93) 39) ZnS 95) ZpK 79) ZmK 103) ZhJ 104) ZUP 119) 32) ZiH 88) ZoN 128) 127) 55) ZGP 91) Zfab 24) 32) ZWH 92) ZiH 88) ZdG 80) ZoN 128) 96) ZLB 54) 62) ZPJ 109) 111) ZYJ 78) 110) ZZS 102) ZhJ 104) ZoN 128) ZdG 80) 112) ZNJ 108) (R ZoQ (R (R (R (R (R ZNK (R (R (R ZOK (R (R ZrQ (R (R (R (R (R (R ZlQ (R (R (R ZaT (R (R (R (R (R Zaa (R ZjQ (R (R (R ZJF (R ZAL (R (R ZBL (R ZgQ (R (R (R ZeL (R (R ZER (R ZWG Zvx 83) 19) ZxG 85) 86) Zby 24) ZQB 54) 20) 118) ZMR 84) 116) 93) ZcH 88) ZpK 79) 87) 127) ZsY 119) ZBz 23) ZEz 95) ZDz 63) 31) Zqz 30) ZWy 28) 32) (R (R (R (R (R (R (R ZoX (R (R (R (R ZoX (R (R ZrQ (R (R (R (R (R (R (R Zvbb (R (R (R (R ZoX (R (R ZrQ (R (R (R (R ZyD (R ZzD (R (R (R (R ZiM (R (R ZgQ (R (R ZER (R ZjQ (R (R (R (R Zlw (R ZUI (R (R (R ZyB (R ZJF (R (R Zaa ZpK 127) ZpD 63) 79) 53) ZkI 93) ZzB 177) 94) 129) ZIU 95) Zux 51) Ztx 3) 87) 19) ZTU 23) 20) ZUK 84) 116) ZBC 57) ZCC 60) ZHL 122) 61) 58) ZJD 190) ZpC 148) Zoab 30) 62) ZWy 28) 32) ZiH 88) ZoN 128) (R (R (R ZzL (R ZBL (R ZgQ (R (R ZRz (R (R ZER (R (R (R ZjQ (R (R ZMY (R (R (R Zaa (R (R ZRD ZhT 61) ZYA 47) 63) ZmL 55) ZiL 127) 39) Zux 51) 87) Zix 14) Zfx 15) 19) ZTU 23) 16) ZsY 31) 20) 119) 116) ZrT 84) ZQB 118) 54) 86) ZhJ 104) ZuC 160) ZbE 191) ZpC 148) ZqC 150) Zoab 30) 62) ZWy 28) 32) ZiH 88) ZoN 128) Zwbb 24) 32) ZWH 92) ZiH 88) ZhJ 104) ZdG 80) ZoN 128) ZNJ 108) 96) (R (R (R (R (R ZoQ (R (R (R (R (R ZNK (R (R (R ZrQ (R ZOK (R (R (R ZlQ (R (R (R (R ZMz (R ZaT (R ZyD (R ZzD (R (R (R (R (R (R ZmA (R ZjT (R (R (R ZgT ZcA 51) ZHB 53) ZJA 45) 3) 37) ZBC 57) ZAz 29) Zix 14) Zfx 15) Ztw 6) 61) 58) 31) 16) Zqz 30) ZWy 28) Zdy 24) 32) (R (R (R (R (R (R ZoX (R (R (R (R (R ZiM (R (R (R ZgQ (R (R ZCx (R ZjQ (R (R (R ZWG (R ZTG (R ZUI (R (R ZJF ZHE 79) ZcI 93) 94) 71) 85) ZIU 95) ZzP 83) 87) 19) ZTU 23) 20) ZyL 119) ZUK 84) 116) ZWy 28) ZDS 122) ZWP 60) Zfab 24) 32) ZWH 92) ZiH 88) ZPJ 109) ZJD 190) ZpC 148) 96) ZLB 54) 111) 62) ZZJ 46) ZYJ 78) 110) ZZS 102) ZhJ 104) ZoN 128) ZdG 80) 112) ZNJ 108) ZuC 160) ZJD 190) ZvC 166) 56) ZpC 148) ZuC 160) ZZS 102) 62) ZPJ 109) 111) ZZJ 46) ZYJ 78) 110) ZhJ 104) ZNJ 108) ZdG 80) ZoN 128) 112) 184) 76
    have Zzbb:= R Zvbb (R (R (R ZWV ZrT 84) ZOx 148) ZeL 118) 150
    have ZAbb:= R ZrQ (R (R (R (R (R (R (R ZJF (R ZUI (R Zzbb ZkI 86) 94) 93) ZnS 95) ZpK 79) ZhJ 104) ZiH 88) Zoab 30) ZoN 128) 62
    have ZBbb:= R ZbY ZkK 107
    have ZCbb:= R (R ZfQ (R (R (R ZUI (R ZMY (R (R ZJF ZBbb 79) ZkI 93) 39) 94) ZIU 95) ZdG 80) 76) ZiH 88
    have ZDbb:= R ZjQ (R ZoQ (R (R ZfQ (R (R (R (R ZNK (R (R (R ZOK (R (R (R ZoX (R Zaa (R (R (R ZgQ (R (R ZTU (R (R (R ZRz (R ZQx Zrw 7) 16) ZTx 151) ZTz 160) 148) Zsx 19) 20) (R ZoQ (R (R ZfQ (R (R (R (R ZNK (R (R (R ZOK (R (R (R ZoX (R (R (R ZMR (R ZzF (R ZyF (R ZrL (R (R (R (R (R ZkF (R ZiM ZHP 60) 91) ZiK 107) ZkJ 122) ZTF 79) ZYR 11) 103) 74) 75) 119) ZUK 116) ZDE 68) 32) ZiH 88) ZPJ 109) 111) ZWH 92) ZYJ 78) 110) ZhJ 104) ZNJ 108) ZdG 80) 76) ZoN 128) 112) 84) ZDz 31) 63) 32) ZiH 88) ZPJ 109) 111) ZWH 92) ZYJ 78) 110) ZhJ 104) ZNJ 108) ZdG 80) 76) ZoN 128) 112) 23
    have ZEbb:= R (R (R ZOK (R Zeab ZvX 43) 111) ZhJ 104) ZdG 80
    have ZFbb:= R (R ZgQ (R ZER (R (R (R ZyB ZDR 177) Zux 51) Ztx 3) 19) 20) ZUK 84
    have ZGbb:= R (R (R ZJF (R ZUI ZkI 94) 93) ZnS 95) ZpK 79
    have ZHbb:= R (R ZjQ (R ZAD (R (R Zaa ZoD 63) ZiL 127) 61) 87) ZBC 58
    have ZIbb:= R (R (R ZfQ (R (R (R ZoX (R (R (R ZjQ (R ZhQ ZCbb 86) 87) ZZx 22) ZWx 23) 32) ZWH 92) ZdG 80) 76) ZoN 128) Zyw 88
    have ZJbb:= R ZrT (R ZMR (R ZXR (R ZqG (R (R ZYE ZGG 70) ZQG 71) 82) 83) 119) 118
    have ZKbb:= R (R ZiM ZCC 60) ZHL 122
    have ZLbb:= R ZrQ (R ZyD (R (R (R ZhQ (R ZzL ZfH 88) 86) ZQB 118) ZCS 22) 54) 62
    have ZMbb:= R (R ZfQ (R (R (R Zubb (R ZoQ (R (R ZfQ (R (R ZoQ (R (R (R (R ZNK (R (R ZOK (R (R ZkQ (R (R (R ZkQ (R (R ZfQ (R ZoQ (R (R (R (R (R ZNK (R (R ZrQ (R (R ZkQ (R (R ZoQ (R (R ZfQ (R (R (R (R ZNK (R (R ZrQ (R ZOK (R (R ZlQ (R (R (R (R Zaa (R (R ZPz (R (R (R (R ZyD (R ZzD (R (R (R (R (R (R ZiM (R ZmM (R (R (R ZRL (R (R (R ZQD (R ZmQ (R (R (R ZjQ (R ZAL ZcH 88) 87) ZdC 119) ZcC 23) 39) 55) ZiK 103) ZlK 47) 107) ZRC 59) ZNH 91) 123) 92) ZFbb 116) ZpD 53) ZBC 57) ZCC 60) ZHL 122) 61) 58) ZZD 191) ZGD 190) ZTz 148) 160) ZDz 31) 63) (R ZfQ (R ZoQ (R ZEbb ZoN 128) 112) 76) 127) Zqz 30) ZWy 28) 32) (R ZkQ (R (R ZoQ (R (R ZfQ (R (R (R (R ZNK (R (R (R ZOK (R (R ZrQ (R (R (R (R ZoX (R (R (R (R Zaa (R (R (R ZjQ (R ZDbb (R (R (R ZgQ (R ZTU (R (R (R ZRz (R ZzD (R (R ZhT Zix 14) Zfx 15) 61) 16) ZDD 190) ZTz 160) 148) 20) ZbC 51) ZfY 84) 55) 23) (R (R ZfQ (R (R (R (R ZoX (R ZkQ (R (R ZrQ (R (R (R (R ZUI (R (R ZxI Zzbb 93) ZCbb 86) 94) ZIU 95) ZhJ 104) Zoab 30) 62) ZWy 28) 26) 32) ZiH 88) ZdG 80) ZWH 92) 76) ZoN 128) 87) ZDz 31) 63) ZAbb 127) ZWy 28) Zoab 30) 32) ZWH 92) ZiH 88) ZZS 102) 62) ZPJ 109) 111) ZZJ 46) ZYJ 78) 110) ZhJ 104) ZNJ 108) ZdG 80) 76) ZoN 128) 112) Zybb 56) 26) 96) 111) 62) ZZJ 46) 110) ZhJ 104) ZNJ 108) ZdG 80) 76) ZoN 128) 112) Zybb 56) 26) (R (R (R (R ZhQ (R (R ZBL (R ZzL (R (R ZgQ (R (R (R ZlQ (R (R (R ZPz (R (R (R ZFbb (R ZHbb ZTU 23) 57) ZGD 190) ZTz 148) 160) ZsY 31) Zqz 30) 32) (R (R ZfQ (R (R ZoQ (R (R (R (R ZNK (R (R ZOK (R (R (R (R (R Zaa (R (R ZjQ (R ZDbb ZeC 55) 23) ZCbb 87) 63) ZGbb 127) Zoab 30) ZWH 92) ZPJ 109) 111) ZYJ 78) 110) ZhJ 104) ZoN 128) ZdG 80) 112) ZNJ 108) 76) ZfH 88) 96) ZXy 28) 20) ZrT 84) 116) 119) ZfH 88) 86) ZPB 22) ZKB 53) ZQB 118) 54) 62) ZZJ 46) 110) ZNJ 108) ZhJ 104) ZoN 128) ZdG 80) 112) 76) Zybb 56) 26) (R (R (R ZlQ (R (R (R (R ZjQ (R ZhQ (R ZgQ (R (R (R ZJbb ZYH 92) ZUK 116) ZDE 68) 84) 86) 87) Zby 20) ZZx 22) ZWx 23) 32) ZIbb 96) Zyw 88) 24) Zybb 56) 26) ZPJ 109) 111) ZYJ 78) 110) ZhJ 104) ZoN 128) ZdG 80) 112) ZNJ 108) 76) ZlZ 126) 112) 120) ZNJ 108) ZLY 90) 76) ZVZ 12
    have ZNbb:= R Zaa (R Zeab ZOZ 43) 127
    have ZObb:= R (R ZfQ (R (R (R ZrQ (R Zubb (R ZMbb (R (R ZkQ (R (R (R ZlQ (R (R (R (R (R ZMz (R (R (R ZnC (R (R ZoJ Zuab 122) (R (R ZNbb Zkab 63) ZFK 111) 110) 55) ZuC 184) ZsB 176) 160) Zdy 24) Zqz 30) ZWy 28) Zmx 16) 32) (R (R ZfQ (R (R (R ZkQ (R (R (R ZrQ (R Zubb (R (R (R (R (R ZMbb (R (R (R ZtU (R (R (R ZTK (R ZnJ (R (R (R (R ZJF (R ZzF (R (R (R (R (R Zaa (R ZnQ (R ZmQ (R ZgQ (R (R (R (R (R ZnC Zwab 184) Zcy 24) ZKA 46) ZYP 102) ZTB 55) 20) 39) 43) 63) ZDE 84) ZgK 103) ZfK 107) ZhK 127) 68) 109) Zpab 75) ZZE 78) ZWF 79) 74) 111) (R ZfQ (R (R (R (R (R ZtU (R (R (R (R (R (R (R (R (R (R ZJF (R (R (R (R (R Zaa (R ZjQ (R ZAF (R ZAV (R (R (R (R (R ZnC (R ZkM (R (R ZQD ZdQ 59) ZbE 191) 123) 184) ZkJ 122) ZXx 24) ZSA 47) Zkab 55) 39) 74) 23) 63) ZUF 71) ZSF 75) ZIU 87) ZIT 127) 79) ZTJ 109) ZFK 111) ZYJ 78) ZNJ 108) ZhJ 104) ZeQ 60) ZyS 93) ZoN 128) ZMP 31) 95) ZQP 32) ZWH 92) ZiH 88) ZdG 80) 76) 110) ZhJ 104) 95) ZyS 93) ZQP 32) 48) ZiH 88) Zoab 30) ZWH 92) ZoN 128) 120) 62) ZlZ 126) ZNJ 108) 26) ZLY 90) ZdG 80) 76) ZVZ 12) 96) ZLB 54) 26) ZLY 90) 48) 120) 62) ZlZ 126) ZNJ 108) 76) ZVZ 12
    have ZPbb:= R ZrQ (R (R (R (R ZRz (R (R (R ZyD (R ZzD (R (R ZKbb (R ZFbb ZpD 53) 116) ZBC 57) 61) 58) ZGD 190) ZTz 148) 160) ZDz 31) ZWy 28) Zmx 16) 62
    have ZQbb:= R (R (R (R (R Zwbb ZhJ 104) ZdG 80) ZoN 128) ZiH 88) ZWH 92
    have ZRbb:= R ZfQ (R (R (R (R (R (R (R (R (R (R (R (R (R ZfQ (R (R ZrQ (R (R (R (R (R (R (R (R Zaa (R (R ZtU (R (R (R (R ZJF (R ZjQ (R (R (R ZzF (R ZAV (R (R (R (R ZgQ (R (R ZCU Zsx 19) ZXy 28) 20) Zqw 7) ZcC 55) ZDE 84) 39) 68) ZUF 71) ZSF 75) 23) 79) ZIU 87) ZHz 31) ZyS 93) 95) ZPbb 32) 63) (R (R ZrQ (R (R Zeab (R (R ZIT (R (R (R (R (R ZkB (R (R (R ZRz (R ZzD (R (R ZTM ZSP 125) ZsY 119) 61) 31) ZID 190) ZsB 160) 176) ZWy 28) ZTP 63) Zmx 16) ZPZ 47) 32) ZnS 95) 43) ZoN 128) 62) ZiH 88) 127) ZhJ 104) ZNJ 108) ZiH 88) Zoab 30) ZWH 92) ZoN 128) 62) ZdG 80) 76) ZMA 46) ZYJ 78) ZFK 111) ZTJ 109) (R (R ZtU (R (R (R ZJF (R ZjQ (R (R (R ZzF (R ZgQ ZDE 84) 68) ZVx 20) ZSF 75) 23) 79) ZIU 87) ZyS 93) 95) ZQbb 32) 24) ZTJ 109) ZYJ 78) ZNJ 108) ZdG 80) ZoN 128) ZiH 88) ZWH 92) 76
    have ZSbb:= R ZoX (R (R ZVX ZgK 103) ZfK 107) 109
    have ZTbb:= R ZgQ (R (R (R ZyF (R (R ZqG (R (R Zfbb ZRS 18) ZbF 10) 82) ZKbb 58) 74) ZUK 116) ZDE 68) 84
    have ZUbb:= R (R (R ZfQ (R (R (R ZrQ (R Zubb (R ZMbb (R (R ZkQ (R (R ZlQ (R (R (R (R ZoJ (R (R ZlQ (R ZfQ (R (R (R (R ZkQ (R ZrQ (R ZlQ (R (R Zuab Zmx 16) ZWy 28) 32) 62) 26) (R (R (R (R (R ZjQ (R ZhQ (R ZgQ (R (R ZJbb ZUK 116) ZDE 68) 84) 86) 87) Zby 20) ZZx 22) ZWx 23) Zyw 88) 24) ZhJ 104) ZdG 80) 76) 32) (R (R ZgQ (R Zuab Zby 24) 20) ZYH 84) 92) 122) (R ZkQ (R ZrQ (R ZlQ (R (R (R (R ZfQ (R (R (R (R (R ZkQ (R ZrQ (R ZlQ (R (R (R ZfQ (R (R (R (R (R (R ZrQ (R ZlQ (R (R (R (R (R ZMz (R (R ZNbb ZsB 176) ZPbb 63) 160) ZoN 128) Zmx 16) ZWy 28) Zqz 30) 32) 62) ZMA 46) (R (R ZTbb Zby 20) Zyw 88) 24) ZdG 80) ZoN 128) ZNJ 108) 76) ZWy 28) Zqz 30) 32) 62) 26) ZMA 46) (R (R ZgQ (R (R ZMz (R (R (R (R ZCx (R ZyD (R ZzD (R (R (R (R Zlw (R (R ZyB (R ZNbb ZpD 63) 53) ZzB 177) 129) ZBC 57) Zux 51) Ztx 3) 61) 58) 19) ZGD 190) ZsB 176) ZTz 148) 160) Zby 24) 20) ZYH 84) 92) ZMA 46) ZNJ 108) 76) Zmx 16) ZWy 28) Zqz 30) 32) 62) 26) 110) ZWy 28) Zmx 16) 32) (R (R (R ZfQ (R (R (R Zubb (R (R (R (R ZMbb (R (R ZkQ (R (R (R ZTK (R ZnJ (R (R (R ZfQ (R (R ZSbb ZdG 80) ZWH 92) 76) (R (R (R (R (R ZfQ (R (R (R ZkQ (R (R ZTK (R ZrQ (R (R (R (R Zaa (R (R (R (R (R ZfQ (R (R ZTK (R (R ZAbb ZNP 102) ZWH 92) 111) ZdG 80) 76) ZhJ 104) ZoN 128) ZWy 28) ZhK 109) 127) (R ZkQ (R ZrQ (R ZfQ (R (R (R ZPbb ZKA 46) ZoN 128) ZNJ 108) 76) 62) 26) 63) Zoab 30) ZWH 92) 62) 111) ZRbb 110) 26) ZdG 80) ZNJ 108) 76) ZhJ 104) ZoN 128) (R ZIbb (R (R (R (R ZgQ (R (R ZhS (R ZkF ZYR 11) 75) ZDE 68) 84) ZfK 107) ZHF 79) Zby 20) 109) 24) ZFP 91) 32) ZZE 78) 74) 111) ZRbb 110) ZiH 88) 26) ZLY 90) 48) ZhJ 104) ZdG 80) ZoN 128) 120) ZlZ 126) ZNJ 108) 76) ZVZ 12) ZObb 56) 96) 26) ZLY 90) 48) 120) 62) ZlZ 126) ZNJ 108) 76) ZVZ 12) ZObb 56
    have ZVbb:= R ZgQ (R (R ZrQ (R (R (R (R ZFbb ZHbb 57) ZUU 23) ZGD 190) ZTz 148) 62) ZXy 28) 20
    have ZWbb:= R (R ZRz ZsY 31) Zmx 16
    have ZXbb:= R (R ZfQ (R (R (R ZrQ (R Zubb (R (R (R ZMbb (R (R ZkQ (R (R ZUbb (R (R (R ZlQ (R (R (R (R (R (R ZhQ (R (R ZzL (R (R ZBL (R ZgQ (R (R (R ZaT ZVbb 160) Zby 24) ZsY 31) 20) 119) ZrT 84) 116) ZfH 88) 86) ZPB 22) ZKB 53) ZKA 46) Zqz 30) ZWy 28) 32) (R Zubb (R (R ZfQ (R (R (R ZrQ (R ZUbb (R (R (R (R (R (R ZMbb (R (R ZkQ (R (R (R ZzL (R (R ZBL (R (R ZgQ (R (R (R ZTK (R ZnJ (R (R (R (R (R ZSbb ZiH 88) (R (R ZWbb ZVbb 160) Zby 24) 32) ZKB 53) ZKA 46) ZZE 78) 74) 111) (R (R ZrQ (R (R (R (R ZgQ (R (R ZBL (R ZzL (R (R (R (R (R (R (R (R (R ZgQ (R (R ZrQ (R (R (R (R (R (R (R ZtU (R (R (R (R ZJF (R Zaa (R ZjQ (R (R (R ZUU (R (R (R ZAV (R (R ZQx Zqw 7) ZTx 151) 39) ZeC 55) Zsx 19) 148) ZJI 31) ZUF 71) 23) 63) 79) ZIU 87) ZIT 127) ZyS 93) 95) ZWbb 32) ZVbb 160) ZhJ 104) ZiH 88) Zoab 30) ZoN 128) 62) ZXy 28) 20) (R (R (R ZtU (R ZjQ ZIU 87) 95) ZVx 23) ZQbb 32) 24) ZKB 53) ZTJ 109) ZFK 111) ZYJ 78) ZMA 46) ZdG 80) ZWH 92) 116) 119) ZoN 128) 20) ZrT 84) ZiH 88) ZQB 118) 62) ZhJ 104) 110) ZXy 28) 20) Zoab 30) 119) ZrT 84) 116) ZWH 92) ZiH 88) 26) ZLY 90) 48) ZhJ 104) ZdG 80) ZoN 128) ZObb 56) ZQB 118) 54) 62) ZlZ 126) ZNJ 108) 76) ZVZ 12) 120) 96) ZQB 118) 54) ZObb 56) 26) ZLY 90) 48) ZhJ 104) ZoN 128) 120) 62) ZlZ 126) ZNJ 108) 76) ZVZ 12
    have ZYbb:= R ZWbb ZWy 28
    have ZZbb:= R ZeB ZjZ 176
    have Zacb:= R (R ZZbb Zmx 16) ZWy 28
    have Zbcb:= R ZIab (R ZVM ZdI 125) 93
    have Zccb:= R Zaa (R ZnQ (R (R (R (R (R (R (R (R (R ZRz (R (R ZUI (R Zbcb ZOF 78) 94) ZEz 95) 31) ZYbb 119) ZiH 88) ZpN 128) ZcG 80) ZWH 92) Zmx 16) ZWy 28) ZML 123) 107) 127
    have Zdcb:= R ZfQ (R (R ZkQ (R (R (R ZrQ (R (R (R ZTbb ZNJ 108) ZiH 88) Zoab 30) 62) ZpN 128) ZWH 92) 26) ZcG 80) 76
    have Zecb:= R ZgB (R (R ZjQ (R ZEJ (R ZMY (R (R Zaa ZSA 63) ZML 127) 39) 123) 87) ZfW 111) 47
    have Zfcb:= R (R (R (R (R (R (R (R (R ZnQ (R (R (R (R ZRz (R Zccb ZDz 63) 31) Zmx 16) ZWy 28) (R (R (R Zecb ZUU 23) ZsB 176) ZTz 148) 160) 107) Zacb 43) ZUK 84) Zmx 16) ZWy 28) Zoab 30) ZpN 128) ZWH 92) ZcG 80
    have Zgcb:= R (R ZDL ZLB 56) ZQB 118
    have Zhcb:= R (R (R (R ZfQ (R (R (R (R (R (R (R ZRz (R (R (R Zaa (R ZUI (R (R ZHS (R ZTM ZGab 111) 79) ZxM 125) 94) 127) ZEz 95) ZDz 63) 31) ZYbb 119) ZNJ 108) ZiH 88) ZpN 128) ZcG 80) ZWH 92) 76) Zmx 16) ZWy 28) ZVJ 109
    have Zicb:= R ZWS ZIU 95
    have Zjcb:= R (R ZfQ (R Zubb (R (R ZMbb (R (R ZkQ (R (R (R (R ZoJ (R ZnJ (R (R (R (R (R (R ZfQ (R (R ZrQ (R (R (R (R (R (R (R ZfQ (R (R ZkQ (R (R (R ZrQ (R (R (R (R ZdT Zgcb 54) ZYbb 119) ZiH 88) Zoab 30) 62) ZpN 128) ZWH 92) 26) ZcG 80) 76) ZBab 160) Zmx 16) ZKA 46) (R ZkQ (R (R (R (R (R (R (R (R (R (R (R ZnQ (R ZEJ (R (R (R (R (R (R (R (R ZRz (R (R (R (R Zaa (R ZUI Zbcb 94) 127) ZEz 95) ZDz 63) ZYbb 119) 31) ZiH 88) ZpN 128) ZcG 80) ZWH 92) Zmx 16) ZWy 28) (R (R (R (R ZgB (R ZjQ (R ZMY ZTA 39) 87) 47) ZUU 23) ZsB 176) ZTz 148) 160) 111) 107) Zacb 43) Zmx 16) ZWy 28) Zoab 30) ZpN 128) ZWH 92) ZcG 80) ZKA 46) ZVL 123) ZUK 84) 26) 116) ZNJ 108) ZHL 58) 62) ZFL 126) 76) (R ZfQ (R (R ZkQ (R (R (R ZrQ (R (R (R (R (R (R ZjQ (R ZgQ (R (R (R ZqG (R (R Zty (R (R (R ZgQ (R (R ZMY (R ZrQ (R (R (R Zdcb (R ZgB (R Zgcb (R (R Zaa ZiL 127) ZSA 63) 119) 47) 54) ZiH 88) ZpN 128) 62) 39) ZUK 116) 84) ZKA 46) ZqB 176) 154) ZRS 18) 82) ZUK 116) ZDE 68) 84) 87) Zby 20) ZWx 23) ZiH 88) Zmx 16) Zoab 30) 62) ZpN 128) ZWH 92) 26) ZcG 80) 76) 24) ZZE 78) ZbF 10) ZHL 58) ZFL 126) 74) 122) (R ZfQ (R (R (R (R (R ZkQ (R (R ZkQ (R (R ZrQ (R (R ZfQ (R ZkQ (R (R (R Zdcb (R (R (R (R ZrQ (R (R (R (R ZdT ZKbb 58) (R (R (R (R ZrQ (R (R (R (R (R (R (R Zaa (R (R ZnQ (R (R ZEJ (R Zccb (R ZfW ZsB 176) 160) 111) ZML 123) 107) Zacb 43) 127) ZPbb 63) ZUK 84) ZNJ 108) Zmx 16) ZMA 46) Zoab 30) 62) ZpN 128) ZWH 92) ZcG 80) 116) ZNJ 108) ZMA 46) 62) ZpN 128) ZWH 92) Zby 24) 20) ZWy 28) ZMA 46) 26) 76) (R (R ZfQ (R (R (R (R (R (R (R (R (R (R Zgcb (R ZYbb ZBab 160) 119) Zfcb 116) ZNJ 108) ZiH 88) Zmx 16) ZMA 46) Zoab 30) ZpN 128) ZWH 92) ZcG 80) 76) (R ZfQ (R (R ZkQ (R (R (R (R (R (R (R (R (R (R ZjQ (R ZgQ (R ZMY (R (R (R ZqG (R ZyF (R (R Zgcb (R (R (R (R (R Zty (R ZiM (R Zaa (R ZBS ZqB 176) 63) 60) 154) ZiL 127) ZkJ 122) ZbF 10) ZRS 18) 119) ZKbb 58) 74) 82) ZUK 116) ZDE 68) 39) 84) 87) Zby 20) ZWx 23) ZNJ 108) ZiH 88) Zmx 16) ZMA 46) Zoab 30) ZpN 128) ZWH 92) 26) ZcG 80) 76) 24) 54) 62) ZWy 28) 26) (R (R (R (R (R (R (R ZfQ (R (R (R (R (R (R (R ZiM (R ZnM (R (R (R (R ZaV (R (R (R (R Zhcb (R ZZC (R (R (R (R (R (R ZhQ (R ZRy (R ZRL (R (R ZkT ZTV 68) ZZK 118) 107) 11) 86) Znbb 127) Ziy 25) ZJz 31) Zpz 22) ZvI 94) 58) 30) ZrB 155) ZkD 188) ZsB 160) 176) ZXP 59) ZHP 91) ZWP 56) 123) 60) (R (R (R (R (R (R (R ZfQ (R (R (R (R (R (R (R (R (R Zhcb (R (R (R (R ZUI (R ZhQ (R Zaa (R (R (R (R ZGM (R ZmQ (R (R (R (R ZJF (R ZAV ZUF 71) 79) ZeJ 104) ZlS 111) ZgI 93) 103) 125) ZDU 39) ZZK 118) ZIU 87) 63) 86) 95) Znbb 127) Zpz 22) ZvI 94) 30) Zcbb 160) Zfcb 62) ZUK 84) ZNJ 108) ZiH 88) ZpN 128) ZcG 80) ZWH 92) 76) Zmx 16) ZWy 28) ZMA 46) ZFL 122) ZVJ 109) ZcK 78) 116) ZNJ 108) ZiH 88) ZpN 128) ZcG 80) ZWH 92) 76) Zmx 16) ZWy 28) ZFL 122) (R (R (R ZjQ (R ZhQ Zicb 86) 87) ZZx 22) ZWx 23) 24) ZcK 78) ZVJ 109) 126) 26) ZiH 88) ZpN 128) ZcG 80) ZWH 92) 76) 110) ZWy 28) ZNJ 108) 26) ZLY 90) 48) ZXbb 112) 120) 76) ZVZ 12
    have Zkcb:= R (R ZgQ (R (R (R ZjB ZjZ 176) ZPZ 47) ZXy 28) 20) ZUK 84
    have Zlcb:= R (R (R (R (R (R (R (R (R (R (R ZJG (R ZyN (R ZSN ZyG 21) 213) 85) ZNN 210) ZUN 214) Zox 82) Znx 22) ZxO 247) ZlO 231) ZxL 119) ZeJ 103) ZRE 70) ZvO 246
    have Zmcb:= R ZjB ZPZ 47
    have Zncb:= R ZIab (R (R Zmcb (R ZjM (R (R ZZC ZMC 59) ZkD 188) 60) 176) ZNM 123) 43
    have Zocb:= R (R ZjQ ZeC 23) ZmL 87
    have Zpcb:= R Zaa (R (R ZNab (R ZIR ZQC 59) 176) ZPZ 47) 63
    have Zqcb:= R (R ZfQ (R (R ZkQ (R (R ZrQ (R (R (R (R (R (R (R (R ZfQ (R (R ZkQ (R (R ZrQ (R (R (R (R (R (R Zdcb (R ZyD (R (R (R (R (R (R ZnQ (R (R ZhV (R (R (R (R Zaa (R ZJF (R (R (R (R ZMI (R ZDJ (R ZMY (R (R (R ZQy (R ZRy (R ZgB (R ZSD (R (R (R (R ZjT Zjx 14) Zgx 15) Zey 29) Ztx 3) 61) 16) 25) 19) ZSA 47) ZYR 11) 39) 75) 87) ZPJ 111) ZUJ 102) ZHz 31) 109) 63) ZtT 79) ZNL 91) ZOL 59) 123) ZIab 127) 107) Zmcb 43) ZdE 191) ZID 176) ZHD 166) ZFD 155) 190) 20) ZMA 46) Zoab 30) ZcG 80) ZKbb 58) ZWH 92) 62) ZpN 128) 26) ZNJ 108) 76) (R (R Zgcb (R (R Zaa (R (R (R (R ZnQ (R ZhV (R (R (R (R ZMI (R ZJF (R ZMY (R (R (R ZDJ (R ZQD (R (R (R (R (R (R ZzL (R ZQy (R ZAD (R ZgB (R (R ZMab (R (R (R ZhT Zjx 14) Zgx 15) Zux 51) 20) ZUE 68) 16) 61) 19) 104) ZaE 176) ZYD 155) ZdE 190) ZYR 11) ZLB 56) 191) 75) ZSA 47) ZPJ 111) 39) 109) 87) ZtT 79) ZNL 91) ZOL 59) 123) 107) Zpcb 43) Zocb 55) ZHz 31) 63) Zncb 127) 119) ZQB 118) 54) ZiH 88) ZMA 46) Zoab 30) ZcG 80) ZKbb 58) ZWH 92) 62) ZpN 128) 26) ZNJ 108) 76) (R (R (R ZgQ (R ZiM (R (R ZyF ZkJ 74) ZDE 68) 122) 84) ZXy 20) ZZy 60) 28
    have Zrcb:= R (R (R (R ZBL (R (R Zlcb ZjO 230) ZgJ 102) 104) (R (R (R (R (R (R ZYE (R (R (R (R (R ZxN ZjO 230) ZFE 102) ZTN 213) ZPN 211) ZwO 247) 70) ZRG 71) ZNG 85) ZPG 83) Zocb 55) ZxL 104) 119) ZvO 246) ZyO 248
    have Zscb:= R Zaa (R (R (R (R ZMI (R ZMY (R (R ZgB (R ZQD (R ZSD (R (R ZQT Zjx 14) Zgx 15) 61) 55) 16) ZSA 47) 39) 87) ZRC 59) ZAH 91) ZHz 31) 63
    have Ztcb:= R (R ZfQ (R (R (R ZoJ (R (R ZrQ (R ZMbb (R Zubb (R (R (R (R (R (R (R (R ZOI (R ZnJ (R (R ZkQ (R (R ZxI (R (R (R (R ZzS (R (R (R (R (R ZrQ (R (R ZfQ (R (R ZkQ (R (R (R (R (R (R (R ZfQ (R (R (R ZkQ (R (R (R ZrQ (R (R ZyD (R (R (R (R ZnQ (R (R (R Zaa (R Zebb Zscb 123) 63) ZtT 79) ZIab 127) 107) Zmcb 43) ZdE 191) ZID 176) 190) Zoab 30) 62) ZpN 128) ZWH 92) 26) ZcG 80) ZNJ 108) 76) (R (R (R Zgcb (R (R ZzL (R (R (R (R (R Zaa (R ZzF (R ZmQ (R (R (R (R (R ZrL (R (R (R ZJG (R ZxV (R (R Zty (R (R (R (R ZQD (R ZjM ZKC 60) 59) Zscb 123) ZqB 176) ZXD 191) 154) Zox 18) 20) 82) ZNG 85) ZPG 83) 87) ZSA 47) ZSF 79) Zocb 55) ZHz 31) 39) 75) 63) ZeJ 103) ZUE 68) ZRE 70) Zncb 127) 104) ZPB 22) 119) ZLB 56) ZQB 118) 54) ZNJ 108) ZiH 88) Zoab 30) ZpN 128) ZWH 92) 26) ZcG 80) 76) ZKA 46) 62) (R (R (R (R ZjM (R ZgQ (R (R (R ZqG (R (R ZXR (R (R ZyD (R Zuy ZED 154) 190) (R ZhX (R Zgcb ZPG 119) 87) 54) 83) ZRS 18) 82) ZDE 68) ZAH 91) 84) 123) Zgy 25) ZXy 20) ZZy 60) 28) (R ZrQ (R (R (R (R (R ZkQ (R (R ZgQ (R (R (R (R (R (R (R (R (R ZOI (R ZrQ (R (R ZxI (R (R (R (R (R (R ZzS (R (R (R (R (R (R (R (R ZnQ (R (R ZEJ (R ZCJ (R (R (R Zaa (R (R ZoX (R (R (R (R (R (R (R (R (R (R (R (R ZMI (R (R (R (R Zaa (R (R (R (R ZrQ (R (R (R (R ZgQ (R ZkQ (R (R (R (R (R (R (R (R (R (R (R (R Zaa (R (R ZgQ (R ZkQ (R (R ZrQ (R ZyD (R (R (R (R (R ZER (R Zvy (R ZgB (R (R (R (R (R ZSD ZhT 61) Zjx 14) Zgx 15) ZFy 59) Zux 51) 16) 25) 19) ZdE 191) ZID 176) ZED 154) ZDD 148) 190) 62) ZXy 28) 26) 20) ZUK 84) 63) (R (R (R (R (R (R Zty (R ZBx Zzy 148) 154) (R (R Zrcb (R ZWN (R (R (R ZJG (R ZBL ZRE 104) 70) ZSG 119) ZOG 85) 23) 215) Zox 82) 18) ZUN 214) ZPB 22) ZLB 56) ZQB 118) 54) ZMO 256) ZaO 218) ZtO 240) ZpO 238) ZJO 254) ZAO 250) ZGN 202) ZeO 222) ZRN 212) ZXy 28) 26) 20) ZUK 84) ZLO 255) Zgbb 253) 62) ZqO 239) ZgO 223) ZHz 31) 63) (R (R (R (R (R ZgB (R (R (R (R (R ZyD (R Zty (R Zrcb ZQB 118) 18) 54) ZqB 154) ZID 190) ZWN 215) ZUN 214) 176) Zcy 56) ZVx 23) ZYx 22) Zvw 16) 24) ZZN 217) ZlO 231) 87) ZgO 223) ZlH 89) ZbO 219) ZIN 203) ZqK 103) ZqO 239) ZHz 31) Zgbb 253) ZnF 68) ZzH 91) ZYR 11) 109) ZVA 47) 63) ZLO 255) ZtT 79) 75) 111) ZIab 127) 107) ZmO 235) Zkcb 43) ZMO 256) ZaO 218) ZtO 240) ZdO 220) ZiO 224) 95) ZpO 238) ZJO 254) ZAO 250) ZGN 202) ZeO 222) 86) Zoab 30) 62) 94) ZyS 93) ZiH 88) ZcG 80) ZWH 92) ZpN 128) ZRN 212) ZDO 251) ZXy 28) 20) ZUK 84) 26) ZEO 252) ZfM 60) ZVL 123) ZKA 46) 62) 116) ZKN 204) ZXbb 112) 95) ZHL 58) ZbF 10) ZKA 46) 86) Zoab 30) 26) ZZE 78) 74) 94) ZyS 93) Zjcb 32) ZiH 88) ZcG 80) ZWH 92) ZpN 128) ZLY 90) 120) 48) 62) ZFL 126) 122) (R Zubb (R (R (R (R ZfQ (R (R (R (R ZOI (R ZzS (R (R ZMbb (R (R (R (R (R Zubb (R (R (R (R ZfQ (R (R (R (R ZOI (R (R (R ZzS (R (R ZMbb (R (R ZkQ (R (R Zqcb (R (R Zubb (R ZfQ (R (R ZMbb (R (R (R (R (R ZzS (R (R (R (R ZOI (R (R (R Zubb (R (R (R (R ZfQ (R (R (R (R ZOI (R (R (R ZzS (R (R ZMbb (R (R ZkQ (R (R Zqcb (R (R ZfQ (R (R Zubb (R (R (R (R (R (R (R ZOI (R (R ZkQ (R ZrQ (R (R ZxI (R (R (R ZMbb (R (R (R ZzS (R (R (R (R (R (R (R (R (R (R (R ZgQ (R (R (R (R ZnQ (R (R ZhV (R (R (R (R (R Zaa (R (R (R (R (R (R ZJF (R (R (R (R ZmJ (R (R (R (R (R (R ZMI (R (R (R ZDJ (R ZMY (R (R (R (R (R (R (R (R ZrQ (R (R (R Zaa (R ZnQ (R (R ZhV (R (R (R ZMI (R ZMY (R (R ZJF (R (R ZDJ (R (R (R (R ZgQ (R (R (R (R ZgQ (R (R ZrQ (R (R ZnQ (R (R ZhV (R (R (R (R Zaa (R ZJF (R (R (R ZMI (R ZDJ (R ZMY (R (R (R ZgB (R (R (R (R ZyD (R ZRy (R ZBx Zky 18) 25) 58) ZoB 148) ZrB 155) ZID 190) 176) ZSA 47) ZYR 11) 39) 75) 87) ZPJ 111) ZHz 31) 109) 63) ZtT 79) ZNL 91) ZOL 59) 123) ZIab 127) 107) (R ZgQ (R ZZbb ZXy 28) 20) 43) 62) ZXy 28) 20) ZUK 84) (R (R (R (R ZER (R (R ZZab (R (R ZSD ZdE 191) ZhT 61) 190) Zux 51) 19) (R Zaa (R (R (R (R ZZab (R ZQD (R ZQy ZDB 19) 55) 51) ZVy 155) ZWD 191) ZDD 190) 63) 148) Zjx 14) Zgx 15) 16) ZXy 28) 20) ZUK 84) ZOL 59) ZYR 11) 75) ZPJ 111) 109) ZSA 47) 39) 87) ZHz 31) ZNL 91) 123) ZtT 79) 107) 63) ZIab 127) Zkcb 43) 62) (R (R (R (R (R (R ZBx (R (R (R ZSD (R Zty ZvD 58) 61) Zzy 154) ZWD 191) 148) (R (R (R (R (R (R (R ZBL (R (R (R (R (R (R ZEN ZTN 213) ZPN 211) ZlO 231) ZNG 85) ZPG 83) ZXX 103) 119) Zlcb 104) ZNN 210) Zox 82) ZrO 239) ZvO 246) ZyO 248) 18) ZUN 214) ZLB 56) ZQB 118) ZPB 22) 54) ZWN 215) (R (R (R (R ZQy (R ZQD ZYD 191) 155) ZcC 55) ZFz 31) Zsx 19) 23) ZIN 203) ZSA 47) ZYR 11) ZGN 202) 39) 75) ZjO 230) ZbF 10) 87) ZgO 223) ZPJ 111) ZUJ 102) ZZN 217) ZEO 252) 74) ZBO 250) ZHz 31) Zgbb 253) 109) ZlH 89) ZbO 219) ZCO 251) ZaM 60) ZVL 122) 63) ZLO 255) ZtT 79) ZNL 91) ZOL 59) 123) ZIab 127) 107) ZmO 235) Zkcb 43) ZXy 28) 20) ZRN 212) ZUK 84) ZKN 204) ZMO 256) ZNJ 108) ZaO 218) ZtO 240) ZXbb 112) ZdO 220) ZiO 224) 95) ZoO 238) ZMA 46) 48) ZJO 254) ZeO 222) 86) Zoab 30) 62) 26) ZOF 78) 94) ZyS 93) Zjcb 32) ZiH 88) ZcG 80) ZWH 92) ZpN 128) 120) ZLY 90) 76) ZVZ 12) 116) ZNJ 108) 26) ZLY 90) 48) ZXbb 112) 95) ZyS 93) ZOF 78) 94) Zjcb 32) ZcG 80) ZWH 92) 76) ZVZ 12) ZpN 128) ZiH 88) 120) (R (R (R ZkQ (R ZrQ (R (R (R (R (R (R ZgQ (R ZnQ (R (R (R (R ZhV (R (R (R (R Zaa (R ZjQ (R (R ZJF (R (R ZMY (R ZmJ (R (R (R (R ZDJ (R ZgB (R (R (R (R (R ZQy (R (R ZSD (R (R ZhT Zcx 14) Zux 51) 61) (R (R (R (R Zdx (R ZgB ZnB 176) 143) ZUA 47) Zvw 16) Zsw 7) 15) 19) ZmB 142) ZrB 155) ZaE 191) ZYR 11) 176) 75) ZbF 10) ZSA 47) ZPJ 111) 74) 39) ZHz 31) 109) ZVL 122) 87) 63) ZtT 79) ZNL 91) ZOL 59) 123) ZVx 23) ZXy 28) ZIab 127) 107) 20) Zkcb 43) ZUK 84) ZNJ 108) ZMA 46) Zoab 30) 62) 26) Zuw 6) Zvw 16) 24) ZOF 78) 94) ZyS 93) ZcG 80) ZWH 92) 95) Zjcb 32) ZiH 88) ZpN 128) ZXbb 112) 48) ZLY 90) 76) 120) ZVZ 12) 116) ZNJ 108) 26) ZLY 90) 48) ZXbb 112) 95) ZyS 93) ZOF 78) 94) Zjcb 32) ZcG 80) ZWH 92) 76) ZVZ 12) ZpN 128) ZiH 88) 120) (R (R (R ZHS (R (R (R Zaa (R (R (R (R ZjQ (R ZzF (R (R ZAV (R (R (R ZnQ ZtT 107) Zpcb 43) ZcC 55) 39) ZUE 104) 68) 23) ZJI 31) ZUF 71) ZSF 75) 63) ZIU 87) ZoX 111) 79) Zmbb 127) ZVJ 109) 126) ZOF 78) ZMA 46) ZNJ 108) 48) ZXbb 112) 95) 94) Zjcb 32) ZcG 80) ZWH 92) 76) ZVZ 12) ZpN 128) ZiH 88) 120) 110) ZNJ 108) 76) ZVZ 12
    have Zucb:= R ZlQ (R (R (R (R (R (R ZgQ (R ZnQ (R (R ZMz (R (R (R Zecb ZTU 23) ZsB 176) ZTz 148) 160) Zby 24) 107) 20) Zkcb 43) ZUK 84) Zmx 16) ZWy 28) Zqz 30) 32
    have Zvcb:= R (R (R Zty (R ZeB ZqB 176) 154) ZbF 10) ZMA 46
    have Zwcb:= R (R ZfQ (R (R ZMbb (R (R (R ZkQ (R (R ZlQ (R (R (R (R ZgQ (R (R ZqG (R (R (R ZmJ (R ZeB ZdW 176) 122) Zvcb 74) ZRS 18) 82) ZDE 68) 84) ZXbb 112) Zmx 16) ZWy 28) 32) Ztcb 96) 26) ZLY 90) ZMA 46) 48) ZNJ 108) 76) ZVZ 12
    have Zxcb:= R (R ZfQ (R (R ZkQ (R (R ZlQ (R (R ZMbb (R (R (R (R Zubb (R ZrQ (R (R (R ZoJ (R ZnJ (R (R (R (R (R (R ZkQ (R ZlQ (R ZrQ (R (R (R ZgQ (R (R (R (R ZqG (R (R Zty (R (R (R (R ZyD (R ZaT (R (R (R Zaa (R Zgcb ZbN 128) 127) ZsY 119) ZDz 63) 31) 54) ZED 190) ZVz 160) ZKA 46) 154) ZRS 18) 82) ZYH 92) ZhH 88) ZDE 68) 84) ZWy 28) Zqz 30) 62) 32) 26) (R (R ZMz (R (R (R (R Zty (R (R (R ZhQ (R (R (R (R ZgB (R ZyD (R ZnQ (R (R (R (R ZHG (R ZyI ZqT 93) 94) (R (R (R ZLbb (R Zaa (R (R ZEJ ZVA 111) ZUL 123) 63) 128) (R ZCL (R ZzL ZuL 128) 119) 127) ZRE 104) 70) ZLB 56) ZQB 118) 107) 54) 47) Zmcb 43) ZKA 46) ZfH 88) 86) Zox 82) Znx 22) 18) ZGD 190) ZsB 176) ZVz 154) 160) Zby 24) 20) (R (R ZkQ (R ZlQ (R ZrQ (R (R (R (R (R ZgQ (R (R ZMz (R (R (R Zvy (R (R ZFbb (R (R ZSU ZKB 54) ZKA 46) 53) Zfy 57) 25) ZVz 154) ZTz 148) 160) Zby 24) 20) ZUK 84) Zmx 16) ZWy 28) Zqz 30) 62) 32) 26) ZHL 58) 116) ZZE 78) ZbF 10) ZHL 58) 74) 122) (R (R ZfQ (R (R ZkQ (R (R ZlQ (R ZrQ (R (R (R ZMbb (R (R (R (R Zubb (R (R (R ZgQ (R (R ZMz (R (R (R (R ZgB (R ZnQ (R (R ZEJ (R ZDJ (R (R (R (R (R Zaa (R (R ZQy (R (R ZTY Zsx 23) ZSA 39) 19) ZDz 31) 63) ZYR 11) ZML 127) ZOL 59) ZNL 91) 75) 123) ZfW 111) 107) 47) Zmcb 43) ZsB 176) ZWz 155) 160) Zby 24) 20) (R (R ZfQ (R (R Zubb (R (R ZkQ (R ZMbb (R (R (R ZrQ (R (R (R ZlQ (R (R (R (R (R (R (R (R (R ZfQ (R (R Zubb (R (R ZkQ (R ZMbb (R (R (R ZrQ (R (R (R ZlQ (R (R (R (R (R (R (R ZfQ (R (R (R ZkQ (R Zubb (R ZMbb (R (R (R ZrQ (R (R (R (R ZlQ (R (R (R (R Zwcb (R ZCab Zby 24) 20) Zmx 16) ZWy 28) Zqz 30) 32) ZKbb 58) Zucb 116) ZMA 46) 62) Ztcb 96) ZXbb 112) 48) 120) 26) ZLY 90) ZNJ 108) 76) ZVZ 12) (R (R (R (R (R ZyF (R ZgQ (R ZhQ (R Zvcb Znx 18) 22) 20) 74) ZfH 86) ZhH 84) ZTE 68) ZVE 80) 88) ZKbb 58) Zmx 16) ZWy 28) Zqz 30) 32) Zucb 116) ZMA 46) 62) Ztcb 96) ZXbb 112) 48) 26) ZLY 90) 120) ZNJ 108) 76) ZVZ 12) (R (R Zaa (R (R ZaT (R (R (R (R ZgB (R ZnQ (R (R (R (R ZEJ (R ZDJ (R ZjQ (R (R (R (R (R ZQy (R ZxV Zsx 20) 19) ZhX 83) ZYR 11) ZOL 59) ZNL 91) 23) 75) 123) ZMY 87) ZVA 111) ZSA 39) 107) 47) Zmcb 43) ZsB 176) ZWz 155) 160) ZDz 31) 63) ZbN 127) 128) ZYH 92) ZhH 88) ZDE 68) Zmx 16) ZWy 28) Zqz 30) 32) Zucb 116) ZMA 46) 62) Ztcb 96) ZXbb 112) 48) 26) ZLY 90) 120) ZNJ 108) 76) ZVZ 12) 84) ZMA 46) 120) ZNJ 108) ZXbb 112) Zmx 16) 48) ZWy 28) Zqz 30) 62) 32) Ztcb 96) 26) ZLY 90) 76) ZVZ 12) 110) Zqz 30) 62) 120) ZNJ 108) ZXbb 112) Zmx 16) 48) ZWy 28) 32) Ztcb 96) 26) ZLY 90) 76) ZVZ 12
    have Zycb:= R (R (R (R (R ZlQ (R (R (R (R (R (R (R ZgQ (R (R (R ZjQ (R ZMz (R ZNz (R ZMY (R (R (R (R ZhQ (R Zaa (R (R ZGM (R (R ZIab ZXz 43) ZpM 93) 125) ZZK 118) 127) 86) ZDz 63) Zrz 94) Zpz 22) 39) 31) 30) 87) Zby 24) ZrW 23) 20) Zucb 62) Zcbb 160) ZUK 84) ZNJ 108) Zmx 16) ZWy 28) 32) ZFL 122) ZhN 128) ZMA 46) ZcK 78
    have Zzcb:= R Zubb (R (R ZfQ (R (R (R ZkQ (R ZMbb (R (R (R ZlQ (R (R (R Zxcb (R (R (R ZoJ (R (R ZaV (R (R (R (R (R (R (R ZlQ (R ZaT (R ZMz (R (R (R (R (R Zaa (R ZhQ (R ZiW ZYM 128) 86) 127) ZZx 22) Zdy 56) ZsY 119) ZDz 63) 24) 31) 32) ZDZ 88) (R (R (R ZhQ (R (R ZGM (R (R ZlQ (R (R (R ZjQ (R ZMY (R (R ZfQ (R (R (R (R (R ZnM (R ZiM (R (R (R Zaa (R (R (R (R ZJR (R ZDL ZmL 119) 55) ZWZ 56) ZSA 47) ZDz 31) 63) (R ZfQ (R (R (R (R ZnM (R (R (R (R (R (R ZHab ZJM 95) ZKM 63) ZpM 93) ZiL 119) ZVJ 109) ZcK 78) 123) ZhN 128) ZFL 122) ZNJ 108) 76) 127) ZNC 59) 60) 123) ZFL 122) ZhN 128) ZMA 46) ZNJ 108) 76) ZDZ 88) 39) 87) ZrW 23) Zmx 16) 32) (R (R ZgQ (R (R ZNz (R (R ZEL (R ZDL (R (R ZOS (R ZHG Zox 82) 18) ZRE 70) 56) 104) ZsY 119) 31) Zby 24) 20) ZYH 84) 92) 125) ZZK 118) 86) Zrz 94) Zpz 22) 30) (R (R ZfQ (R ZMbb (R (R ZlQ (R (R Zxcb (R (R (R ZoJ (R (R ZkQ (R ZaV (R (R (R (R (R (R ZfQ (R (R ZkQ (R (R ZlQ (R (R Zubb (R ZMbb (R (R Zxcb (R (R (R ZoJ (R (R (R ZgQ (R (R (R Zwcb ZKbb 58) ZYH 92) ZhH 88) 84) ZhN 128) Zycb 116) 110) ZFL 122) ZNJ 108) 126) ZXbb 112) 48) 120) Zqz 30) 32) Ztcb 96) 26) ZLY 90) 76) ZVZ 12) (R ZMz Zby 24) 20) Zqz 30) ZWy 28) ZsB 160) 176) 26) ZLY 90) 110) ZFL 122) ZNJ 108) 126) Zmx 16) 32) Ztcb 96) 48) 76) ZVZ 12) 62) ZDZ 88) ZoB 148) ZsB 160) 176) Zycb 116) 110) ZhN 128) ZFL 122) 126) ZWy 28) Zmx 16) 32) Ztcb 96) ZXbb 112) 48) 26) ZLY 90) ZNJ 108) 76) ZVZ 12) 120
    have ZAcb:= R ZrQ (R (R ZfQ (R (R (R (R ZqQ (R (R ZoQ (R (R ZXC (R (R (R ZhQ (R (R (R (R Zubb (R (R (R ZHT (R (R (R ZyD (R (R (R (R ZBL (R (R (R (R ZfQ (R (R (R (R Zaa (R (R (R ZrL (R ZQD ZoK 47) 103) Zocb 55) ZCbb 87) 63) ZGbb 127) ZiH 88) ZcG 80) 76) ZuN 128) (R (R (R ZFW (R ZgQ (R (R (R ZCx (R Zvy ZKU 25) 19) Zby 24) ZbF 10) 20) 74) ZUH 84) ZPH 90) 92) ZsY 31) 119) ZKB 53) ZLB 56) ZQB 118) 54) Zqz 30) ZiH 88) 111) ZhJ 104) ZuN 128) 120) ZcE 191) ZdD 148) ZeD 154) 86) ZCS 22) ZKD 190) 188) Zaab 59) 112) Zqab 28) 60) ZcG 80) Znab 58) Zzcb 124) 76) ZVZ 12) 62
    have ZBcb:= R ZVK ZDE 84
    have ZCcb:= R (R Zkbb ZjS 188) Zzcb 124
    have ZDcb:= R ZfQ (R (R (R (R ZhS (R ZtU (R (R ZJF ZSF 79) ZyS 93) 95) 75) ZUH 92) ZiH 88) ZcG 80) 76
    have ZEcb:= R ZgQ (R (R (R ZjQ (R ZJF (R (R (R (R ZtU (R ZXF ZoF 75) 92) ZHE 71) ZVw 15) ZIU 95) 79) 87) ZKX 93) ZTU 23) 20
    have ZFcb:= R ZnQ (R ZqQ (R Zaa (R (R (R ZEJ ZTL 123) ZKC 59) ZVA 111) 63) 60) 107
    have ZGcb:= R (R ZfQ (R Zubb (R ZrQ (R (R (R (R ZqQ (R (R (R (R (R ZkQ (R ZFW (R (R (R (R ZfQ (R (R (R (R (R ZFW (R (R Zubb (R ZrQ (R (R ZqQ (R (R (R ZoQ (R ZHT (R (R (R (R (R (R (R (R ZXC (R ZoX (R ZgQ (R (R (R (R (R ZjQ (R ZJF (R (R (R (R (R (R ZYE ZHE 71) ZYF 80) ZbH 88) (R ZQI (R (R ZGE (R (R ZXG ZDab 83) ZDG 85) 86) Znw 6) 94) 70) ZHE 71) ZIU 95) 79) 87) ZKX 93) ZTU 23) ZJH 91) ZdD 148) 20) 92) 188) ZQX 84) ZuN 128) ZTJ 109) ZWJ 102) Zaab 59) ZhJ 104) (R (R ZfQ (R (R (R (R (R ZFW (R (R ZkQ (R ZoQ (R (R ZAcb ZTJ 109) ZZJ 46) 112) 26) ZZE 78) 74) ZWR 90) ZBcb 68) ZcG 80) Zzcb 124) 76) ZVZ 12) 32) 111) 112) ZiH 88) Zqab 28) 60) Znab 58) 62) 120) ZZE 78) 74) ZWR 90) ZBcb 68) ZcG 80) Zzcb 124) 76) ZVZ 12) (R (R Zkbb (R (R (R (R (R (R ZCcb (R ZjB (R (R (R ZnQ (R (R ZFcb (R (R (R ZwS (R ZEJ (R (R (R (R ZFS (R (R (R (R Zty (R ZjQ (R (R ZQy (R ZUU (R (R ZvG ZRS 82) Zsx 20) 84) 19) ZhX 83) 23) 18) ZKI 31) ZGI 87) Zoab 30) 95) ZNC 59) ZoF 92) ZYR 11) 123) 75) ZxK 111) ZfN 128) 127) (R (R ZzF ZiF 75) ZJH 92) 91) 107) Zmx 32) Zmcb 43) 47) 16) (R ZfQ (R (R (R (R (R (R ZqQ (R (R (R (R (R (R (R ZEcb ZDcb 84) (R (R (R (R ZrQ (R ZkQ (R (R (R ZqQ (R (R (R (R (R (R (R ZXC (R ZVK (R (R (R (R (R (R ZyD (R Zty (R (R (R (R ZnQ (R ZEJ (R ZBL (R ZvG (R ZTL (R ZhX ZiL 87) 127) 83) 119) 123) 107) ZyP 82) ZQB 118) ZOZ 43) 18) 54) ZAP 20) ZUH 92) ZkD 176) ZeD 154) ZKD 190) 84) 188) ZFP 91) ZQP 56) ZFK 111) ZLK 128) Zaab 59) ZhJ 104) 60) ZiH 88) Zqz 30) 26) 62) ZMA 46) Zmx 16) ZBcb 68) 32) ZTJ 109) ZFK 111) ZLK 128) ZiH 88) Zqab 28) 60) ZWR 90) ZBcb 68) ZcG 80) ZbF 10) ZZE 78) 76) 112) ZkD 176) ZfD 155) ZeD 154) ZdD 148) 188) ZMA 46) 48) ZbF 10) 74) 26) ZWR 90) ZBcb 68) ZiH 88) Zqab 28) 60) ZcG 80) Znab 58) Zzcb 124) 62) 120) 76) ZVZ 12
    have ZHcb:= R (R ZfQ (R Zubb (R ZrQ (R (R (R (R ZqQ (R (R (R ZoQ (R ZHT (R (R (R (R (R (R ZXC (R (R (R (R (R (R ZJF (R ZmQ ZBbb 39) 79) ZNX 103) ZKX 93) ZQX 84) (R (R ZqQ (R ZoQ (R (R (R ZfQ (R ZrQ (R (R (R (R ZXC (R (R (R Zubb (R (R ZHT (R (R (R ZkQ (R (R ZWR (R (R (R ZhQ (R (R ZAF (R (R (R (R ZUI (R ZjQ (R ZJF ZAI 93) 87) 95) ZTF 79) ZUU 23) ZnI 94) 75) ZDE 84) 86) ZPH 92) ZaF 74) 68) ZCS 22) 90) ZAcb 26) ZiH 88) 111) ZuN 128) 120) ZKD 190) ZdD 148) 188) Zqab 28) ZcG 80) Znab 58) 62) 76) ZVZ 12) Zaab 59) 112) 60) Zzcb 124) 32) ZdD 148) 188) ZuN 128) ZTJ 109) ZYJ 78) ZZJ 46) Zaab 59) 111) 112) ZiH 88) Zqab 28) 60) ZcG 80) Znab 58) Zzcb 124) 62) 120) 76) ZVZ 12
    have ZIcb:= R ZfQ (R ZDcb ZDE 68) 76
    have ZJcb:= R (R ZfQ (R Zubb (R (R ZqQ (R ZHcb (R (R ZrQ (R (R (R (R (R (R (R (R (R (R ZWC (R (R (R (R (R ZfQ (R Zubb (R (R ZqQ (R (R (R ZFW (R ZEcb ZIcb 84) 74) ZiH 88) Zqab 28) 60) ZcG 80) 120) 76) ZVZ 12) (R (R (R ZAF (R ZxY (R ZOI (R ZYS ZSF 79) 94) 95) 75) ZPH 92) ZaF 74) 90) (R ZfQ (R ZqQ (R (R (R (R ZWC (R (R (R (R (R (R (R ZrQ (R (R (R (R (R (R ZkB (R ZAL (R ZLbb (R ZnQ (R ZEJ (R ZFcb (R (R (R (R ZDJ (R ZkQ (R ZUI (R ZWR ZqF 68) 92) 90) 75) Zzz 94) Zqz 26) ZNM 95) 127) 123) 107) 30) 119) 47) ZOZ 43) ZFP 91) ZQP 56) Zmx 16) ZiH 88) 62) ZMA 46) ZhJ 104) ZLK 128) ZFK 111) ZKD 190) ZkD 176) 188) Zaab 59) Zqab 28) ZcG 80) 60) 76) 32) ZdD 148) 188) ZTJ 109) ZFK 111) ZYJ 78) ZLK 128) Zaab 59) ZiH 88) Zqab 28) ZcG 80) Znab 58) 62) ZGcb 116) 48) 60) Zzcb 124) 120) 76) ZVZ 12
    have ZKcb:= R (R ZfQ (R (R ZCcb ZcG 80) ZMA 46) 76) ZVZ 12
    have ZLcb:= R ZnQ ZwS 107
    have ZMcb:= R (R ZkF ZSF 79) ZzH 91
    have ZNcb:= R (R ZfQ (R (R Zubb (R (R (R ZqQ (R ZrQ (R (R ZrQ (R (R ZfQ (R (R (R ZqQ (R Zubb (R (R (R ZHcb (R (R (R (R ZHcb (R ZrQ (R (R ZKcb (R (R (R ZfQ (R Zubb (R (R (R (R (R (R (R ZHcb (R ZrQ (R (R (R ZKcb (R (R (R ZfQ (R Zubb (R (R ZqQ (R (R (R (R (R ZkQ (R ZFW (R (R (R (R ZkQ (R ZfQ (R ZqQ (R ZrQ (R (R (R (R ZPI (R (R (R ZfQ (R (R ZkQ (R ZrQ (R (R (R ZgQ (R (R ZhS (R ZrG (R ZqG (R (R (R (R Zfbb Zgcb 54) ZRS 18) (R ZhX ZPG 87) 119) ZzH 91) 82) 83) 75) ZDE 68) 84) ZiH 88) Zoab 30) 62) 26) ZcG 80) 76) (R ZCR (R (R (R (R ZyD (R (R Zgcb (R ZnQ (R ZhV (R (R Zscb ZNM 127) ZtT 79) 123) 107) 119) Zmcb 43) 54) ZkD 176) ZcE 191) ZKD 190) 188) 20) Zoab 30) 95) ZyS 93) ZiH 88) ZcG 80) 62) 60) 76) 26) (R (R (R (R ZgQ (R ZCR (R (R ZjB (R (R ZFcb ZLcb 127) Zmcb 43) 47) ZkD 176) 188) 20) ZoF 75) ZUH 84) ZJH 91) 92) ZZE 78) ZbF 10) 74) 26) Zqab 28) ZcG 80) Znab 58) ZMA 46) 60) Zzcb 124) 120) 76) ZVZ 12) Zmx 32) 16) ZJcb 112) ZGcb 116) 62) 48) (R (R ZOI (R (R (R ZhQ (R Zkbb (R (R ZyD ZPB 54) ZKD 190) 188) 22) ZnI 86) ZqI 30) 94) ZPH 92) 90) ZiH 88) ZcG 80) Znab 58) ZMA 46) Zzcb 124) 120) 76) ZVZ 12) Zmx 32) 16) ZJcb 112) 62) 48) (R (R Zaa (R (R ZWC (R (R ZjB (R (R ZFcb (R (R ZnQ (R ZDJ ZiF 75) 107) ZVA 111) 91) Zmcb 43) 47) ZkD 176) 188) ZKC 59) 63) ZfN 127) 128) ZJcb 112) ZMA 46) 48) Znab 58) Zqab 28) 120) 60) Zzcb 124) ZcG 80) 76) ZVZ 12) 62) (R (R (R (R ZnQ (R ZoQ (R (R (R (R ZjB (R (R (R ZpX (R (R (R (R (R ZkQ (R ZgQ (R (R ZBF (R (R (R (R ZmQ (R (R ZTI (R (R (R ZXI (R ZRW (R (R ZYS ZPJ 109) ZVF 79) 111) 71) ZBZ 119) ZeJ 104) 94) ZFS 127) 103) ZMcb 95) ZXz 39) ZYR 11) 75) ZDE 68) 84) 90) Zhz 92) Zez 20) ZZy 26) ZuS 32) 28) ZkD 188) ZaE 191) 176) ZMA 46) ZMC 59) ZPZ 47) 48) 43) ZfF 74) ZMJ 112) ZJJ 107) 108) 62) 60) Zzcb 124) ZiH 88) 120) ZcG 80) 76) ZVZ 12
    have ZOcb:= R (R ZqQ (R Zubb (R (R ZfQ (R (R ZNcb (R (R (R ZoQ (R (R ZNcb (R (R ZoQ (R Zubb (R (R (R (R (R (R (R ZfQ (R (R (R (R ZqQ (R (R ZmJ (R (R (R (R ZfQ (R ZoQ (R (R (R (R ZqQ (R ZaS (R (R ZPI (R (R (R ZHS (R Zaa (R (R (R (R (R ZzF (R (R (R (R (R ZzL (R ZEL (R ZnQ (R Zpcb ZgC 55) 43) 119) 56) ZFJ 107) ZBcb 116) ZUE 104) ZTL 123) 68) ZKC 59) ZJI 31) ZDI 91) ZSF 75) 63) 79) ZCM 118) Zmbb 127) 95) ZoX 111) 94) 60) ZiH 88) ZcG 80) ZlN 128) 48) 76) (R (R (R (R (R ZqQ (R ZUC (R (R (R ZnQ ZCJ 107) ZNC 123) ZtS 43) 59) 60) (R (R (R (R ZjB (R (R ZJF (R ZFcb ZEab 127) 79) Zmcb 43) 47) ZKX 93) ZkD 176) ZdD 148) 188) ZoF 75) ZUH 84) ZJH 91) 92) (R ZkQ (R (R ZoQ (R ZqQ (R ZfQ (R (R (R (R (R ZeB (R (R (R (R (R (R ZoQ (R ZqQ (R (R (R ZeB (R (R ZfQ (R (R (R (R (R ZUC (R ZnQ (R (R (R Zaa (R ZhV (R Znbb ZlI 94) 93) 127) ZNC 123) ZKC 63) 107) 59) ZuS 43) ZcK 78) Zqab 28) ZcG 80) 76) ZkD 188) 176) Zmx 16) ZdK 46) 60) 48) ZXJ 112) (R (R ZgQ (R (R ZCx (R ZBx (R ZUC (R ZTC (R (R (R (R (R (R ZRz Zjz 28) Zby 24) Zmx 16) ZyE 64) Zny 30) ZIy 31) 58) 59) 18) 19) Zby 24) 20) ZUH 84) 92) ZoB 148) ZkD 188) ZsB 160) 176) Zmx 16) ZdK 46) Zqab 28) ZcG 80) 76) 60) 48) ZXJ 112) 26) 32) ZaF 90) 74) Zqab 28) 60) Zzcb 124) ZiH 88) ZcG 80) 76) ZVZ 12) ZrJ 122) ZdK 46) ZVJ 109) ZcK 78) ZlN 128) 120) 48) ZXJ 112) 126) (R (R ZnQ (R Zmcb (R (R (R ZtS (R (R (R ZkQ (R ZaS ZpI 94) 90) Zhz 92) ZZy 26) 28) ZuS 32) ZkD 188) 176) 43) ZJJ 107) 108) 48) ZdK 46) ZXJ 112) 126) ZcG 80) 76) ZVZ 12) 120) 60) Zzcb 124
    have ZPcb:= R ZnQ ZEJ 107
    have ZQcb:= R ZhQ ZZK 86
    have ZRcb:= R (R ZqQ (R Zubb (R (R ZfQ (R (R ZlQ (R (R (R ZqQ (R (R ZlQ (R (R Zubb (R (R ZfQ (R (R (R ZfQ (R Zubb (R (R ZqQ (R (R ZlQ (R (R ZrQ (R (R (R (R ZfQ (R (R ZrQ (R (R Zubb (R ZqQ (R (R ZlQ (R (R ZoQ (R (R (R (R (R (R (R (R (R ZqQ (R ZoQ (R (R (R ZrQ (R ZlQ (R (R ZWC (R (R (R ZaT (R (R ZyD (R (R (R ZhQ (R (R Zaa (R (R (R ZBL ZfH 88) ZeN 128) ZLB 56) 127) ZQB 118) 86) ZsY 119) ZDz 63) 54) ZCS 22) 31) ZKD 190) ZgD 160) 188) Zcz 28) 32) 62) ZhJ 104) Zaab 59) 112) 60) (R (R (R (R (R (R ZkQ (R (R ZmJ (R (R ZhQ (R (R ZkQ (R ZrQ (R ZfQ (R ZqQ (R ZlQ (R (R ZyF (R ZAF (R (R (R ZgQ (R (R ZXC (R (R (R (R (R ZBx (R ZCx (R (R (R (R ZjQ (R ZtH (R ZLG (R ZHG (R (R (R (R ZJF (R ZjH (R ZBD (R (R (R ZNz ZjT 16) ZBy 31) ZVw 15) 61) 25) 79) ZQB 54) ZxG 93) ZxH 91) 118) 85) 89) 87) Ztx 3) ZhG 82) ZUU 23) 19) 18) ZhD 166) ZdD 148) ZKD 190) ZgD 160) 188) Zby 24) 20) ZDE 84) ZPE 70) 75) 68) Zcz 28) 32) 60) 76) 62) 90) ZfH 88) 86) (R (R (R (R ZgQ (R (R ZXC (R (R (R ZCx (R (R (R ZjQ (R ZMY (R (R ZOK (R (R (R ZPcb ZXz 43) ZTL 123) ZeN 127) 128) (R ZjQ (R ZMY (R ZoQ (R (R ZfQ (R (R ZbY (R ZjQ (R ZhQ (R (R ZoQ (R (R (R (R Zaa (R ZJF (R (R (R (R ZLG (R ZVG ZKE 71) 70) ZVS 119) ZxG 85) ZDz 31) 93) 63) ZkK 79) ZlK 47) ZTS 127) 112) ZfH 88) 86) 87) 107) ZdG 80) 76) Zaab 59) 112) 39) 87) 111) 39) 87) Zvx 83) ZUU 23) 19) ZdD 148) ZcE 191) 188) Zby 24) 20) ZRH 84) ZmH 82) ZGH 91) 92) 122) ZaF 74) 90) Zuz 94) Zsz 22) Ztz 14) Zmz 29) Zqz 26) 30) ZTJ 109) ZWJ 102) ZYJ 78) ZZJ 46) Zaab 59) ZdG 80) ZhJ 104) 112) Zcz 28) 32) ZOcb 96) 60) 120) Znab 58) 62) Zzcb 124) 76) ZVZ 12) (R (R (R ZCW (R ZqQ (R ZlQ (R (R (R ZrQ (R (R (R (R (R (R (R ZWC (R (R (R (R (R (R (R (R ZjQ (R ZhQ (R ZnQ (R ZPcb (R ZMY (R ZDJ (R (R (R ZTL (R (R ZJF (R (R (R (R ZTM (R ZUG (R (R (R (R ZBD (R ZIG ZQB 118) 54) ZKE 70) ZrM 61) ZdI 94) 71) 125) ZLI 95) ZxG 85) ZiL 119) 93) ZBS 63) 127) ZhF 79) ZiF 91) 75) 39) 123) 107) 86) 87) ZOZ 43) ZDZ 88) ZmW 22) ZrW 23) ZkD 176) ZKD 190) ZgD 160) 188) ZTJ 109) ZFK 111) ZYJ 78) ZLK 128) Zaab 59) Zcz 28) 62) ZMA 46) Zmx 16) 32) 60) 112) Zmx 16) ZMA 46) 48) Znab 58) 62) Zcz 28) 32) ZOcb 96) 60) Zzcb 124) 120) 76) ZVZ 12) (R (R (R ZoQ (R (R ZaV (R (R (R (R ZqQ (R ZlQ (R (R (R ZjQ (R ZqQ (R (R ZUC (R (R (R (R ZnQ (R Zaa (R ZhV (R (R (R ZVM ZLI 95) ZpM 125) ZiL 119) 93) 127) 107) ZNC 123) ZKC 63) ZuS 43) 59) Zcz 28) 60) 87) ZrW 23) Zcz 28) 32) 60) (R (R Zaa (R ZUC ZKC 59) 63) ZYM 127) 128) ZkD 188) ZsB 160) 176) Zmx 16) 48) ZcK 78) ZXJ 112) 126) 76) ZVZ 12) 120) Zcz 28) 32) ZOcb 96) 60) Zzcb 124) (R (R (R ZnQ (R ZoQ (R (R (R ZjB (R ZuS ZkD 188) 176) ZMA 46) ZPZ 47) 48) 43) ZMJ 112) ZJJ 107) 108) 32) ZOcb 96) 76) ZVZ 12) 120) 60) Zzcb 124
    have ZScb:= R ZoQ ZqS 112
    have ZTcb:= R (R ZkF ZTF 79) ZYR 11
    have ZUcb:= R (R ZTY ZUU 23) ZXz 39
    have ZVcb:= R ZoQ (R ZScb ZdG 80) 112
    have ZWcb:= R (R (R ZqQ (R Zubb (R (R ZfQ (R (R (R (R ZuU (R (R ZnJ (R (R ZkQ (R (R ZVcb (R (R (R Zrbb (R (R (R (R ZfB (R ZjQ (R (R ZMY (R ZnQ (R (R (R ZDJ (R Zaa (R (R (R (R (R ZJF (R (R ZTM ZLI 95) ZpM 125) 93) ZiL 119) ZvW 109) ZYM 128) ZhF 79) 127) 75) ZSA 63) ZTA 111) 107) 39) ZPZ 43) 87) 47) ZrW 23) ZkD 176) ZgD 160) 188) (R ZfQ (R ZqQ (R (R (R (R (R (R (R ZTK (R ZWC (R (R (R (R (R Zaa (R (R ZnQ (R ZqQ (R (R (R ZhZ ZrW 23) Zmx 16) Zcz 28) 60) 43) ZjK 107) 127) (R (R ZjQ (R (R (R (R (R ZaT (R ZBL (R ZQcb Zpz 22) 118) 30) ZVS 119) ZWZ 56) ZDz 31) ZDZ 88) 87) ZrW 23) 63) ZcE 191) ZgD 160) ZbB 47) 188) 111) ZkN 128) Zaab 59) ZdG 80) ZhJ 104) Zcz 28) Zmx 16) 60) 76) 112) Zmx 16) 48) ZZE 78) 26) (R (R ZfQ (R (R Zubb (R (R ZqQ (R (R (R (R ZuU (R (R ZnJ (R ZkQ (R (R ZScb (R (R (R Zrbb (R (R (R ZfB (R (R (R ZfQ (R (R ZScb (R (R (R (R ZqQ (R (R (R ZgQ (R (R ZBx (R (R (R ZjQ (R ZhQ (R ZMY (R (R (R Zaa (R (R ZUI ZGI 95) ZfN 128) 127) ZSA 63) ZsI 94) 39) 86) 87) Znx 22) ZUU 23) 18) Zby 24) 20) (R ZnQ (R ZfQ (R (R (R (R ZzF (R ZFcb (R (R (R ZoS ZHS 94) ZvW 109) ZhF 79) 127) 75) ZNR 91) ZDE 68) ZcG 80) 76) 107) 84) Zcz 28) 60) ZiH 88) ZlN 128) ZPZ 43) 48) ZcG 80) 76) (R ZnQ (R (R (R ZFcb ZwS 127) ZoF 75) ZJH 91) 107) 92) ZPZ 43) 47) ZkD 176) ZdD 148) 188) (R ZfQ (R ZqQ (R (R ZkQ (R (R (R (R (R ZTK (R ZWC (R (R (R ZfQ (R (R ZqQ (R (R (R (R (R (R (R (R (R ZfQ (R (R (R (R ZnQ (R (R (R (R (R Zaa (R ZmQ (R (R ZJF (R (R ZUI (R ZQD (R (R ZjQ ZcC 23) ZAI 87) 55) 95) ZDz 31) 93) ZHS 94) 39) 63) ZfK 109) ZkK 79) ZiK 103) ZjK 127) 107) (R ZfQ (R (R (R (R (R ZzF (R ZUcb ZDE 84) 68) ZTcb 75) ZOP 107) ZcG 80) ZFP 91) 76) 43) ZiH 88) ZcG 80) 76) ZlN 128) ZbB 47) (R (R ZgQ (R (R (R ZBx (R ZzL (R ZQcb Znx 22) 118) 18) Zby 24) ZVK 116) 20) ZUH 84) 92) Zcz 28) ZiH 88) ZlN 128) ZhJ 104) Zaab 59) 60) ZQP 56) 76) ZdD 148) ZcE 191) 188) 111) Zaab 59) ZhJ 104) Zcz 28) ZcG 80) 26) ZlN 128) 60) 76) 112) Zmx 16) 48) ZZE 78) 26) 74) ZqW 58) 126) ZQR 90) ZRcb 110) Zcz 28) 60) Zzcb 124) 120) ZcG 80) 76) ZVZ 12) 96) 74) ZqW 58) 126) ZQR 90) (R (R ZqQ (R (R (R Zubb (R (R ZfQ (R (R (R (R ZnQ (R ZoQ (R ZlJ (R (R (R (R (R ZfB (R ZWC ZkD 188) 176) ZLW 58) Zmx 16) ZMC 59) ZPZ 47) 122) 48) 43) ZfF 74) ZMJ 112) ZJJ 107) 76) ZVZ 12) 120) ZRcb 110) Zcz 28) 60) Zzcb 124) 108) Zcz 28) 76) ZVZ 12) 120) 60) Zzcb 124) ZRcb 110
    have ZXcb:= R (R ZBx ZYx 24) Znx 18
    have ZYcb:= R ZlQ (R (R ZkQ (R ZfQ (R (R (R ZaS (R (R ZPI (R (R (R (R Zty (R ZhQ (R (R (R (R ZJF (R (R ZfQ (R (R ZgQ (R (R ZhS (R ZrG (R ZqG (R (R ZhX (R ZQS Zicb 86) 87) ZBH 91) 82) 83) 75) ZDE 68) 84) ZcG 80) 76) (R (R ZgQ (R (R ZuT ZBcb 68) ZDI 91) 84) ZIU 87) 116) 79) Znx 20) ZxS 109) ZQS 82) 22) 18) ZvM 125) ZsI 86) ZvI 30) 95) ZyS 93) 94) ZiH 88) ZcG 80) 76) 26) ZlN 128) 96
    have ZZcb:= R Zubb (R (R ZfQ (R (R ZqQ (R (R (R ZlQ (R (R (R (R (R ZfQ (R (R ZlQ (R (R Zubb (R (R (R (R ZqQ (R (R (R ZuU (R ZoJ (R (R ZnJ (R (R ZVcb (R (R (R Zrbb (R (R (R (R (R (R (R ZnQ (R (R ZnQ (R ZfQ (R ZYcb (R ZDJ ZoF 75) 92) 76) 107) (R (R ZnQ (R ZVcb (R (R (R ZlQ (R (R (R ZlQ (R (R ZkQ (R (R ZaS (R ZPI (R ZoX (R (R (R (R (R (R Zvy (R Zaa (R ZfB (R ZjB (R ZmQ (R (R (R (R (R (R ZTw (R ZSD (R ZQD (R (R (R ZyB ZaC 51) ZGB 53) ZAB 177) 55) 61) 141) Zgx 15) ZHz 31) ZLA 14) Zfy 57) Zey 29) 39) 46) 16) 63) 25) ZqK 103) ZsK 47) ZvW 127) ZXw 45) ZvI 30) 109) 95) 94) ZiH 88) 26) ZlN 128) 96) (R (R (R ZCJ (R ZTL ZwS 127) 123) ZoF 75) ZJH 91) 92) ZcG 80) 96) ZbF 10) ZZE 78) 48) 107) (R (R (R Zaa (R ZCJ (R (R ZoX ZoF 92) ZvW 109) 75) 127) ZNC 123) ZKC 63) 59) 111) 107) (R ZfQ (R ZqQ (R ZkQ (R ZlQ (R (R (R (R Zmcb (R (R ZlQ (R (R (R ZgQ (R (R (R ZjQ (R ZhQ (R (R (R ZQI (R (R (R ZIU (R (R ZEM (R Zaa (R ZSD ZqM 61) 63) 125) ZHI 31) 109) ZGI 127) ZKA 62) 95) ZsI 94) ZZK 118) 86) 87) ZXcb 22) ZUU 23) 20) ZiH 88) ZlN 128) 96) (R ZlQ (R (R ZfQ (R (R (R (R (R ZzF (R ZPI (R ZYcb (R (R ZTcb ZzH 91) ZzJ 107) 111) 95) 75) ZUH 92) ZDE 68) ZiH 88) ZcG 80) 76) ZlN 128) 96) 84) 46) ZMC 59) ZPZ 47) ZcG 80) 96) 26) 60) 76) 43) (R ZfQ (R ZqQ (R (R ZlQ (R (R (R (R (R (R ZTK (R (R ZnQ (R (R (R (R ZJF ZKX 93) ZIcb 84) ZfK 109) ZkK 79) 107) (R ZlQ (R (R ZfQ (R (R (R ZTK (R (R (R ZfQ (R ZlQ (R (R ZoX (R ZGU ZgK 103) 109) ZcG 80) 96) 76) (R ZUcb ZUH 84) 92) ZiH 88) 111) ZhJ 104) ZcG 80) 76) ZlN 128) 96) 43) 111) ZhJ 104) ZiH 88) Zqab 28) ZcG 80) ZlN 128) 96) ZZE 78) 60) 76) 112) ZkD 176) ZeD 154) ZdD 148) ZcE 191) 188) ZZE 78) ZbF 10) 48) ZlN 128) 74) ZqW 58) 122) 126) Zqab 28) ZQR 90) 60) Zzcb 124) ZRcb 110) ZiH 88) 120) ZcG 80) 96) ZWcb 32) 76) ZVZ 12) (R (R (R (R ZnQ (R ZlJ (R (R (R (R ZoQ (R ZnQ (R (R ZrQ (R (R ZqQ (R ZnQ (R ZYC ZMC 59) 43) 60) (R (R ZjB ZKA 46) ZkD 176) 188) 62) ZPZ 47) 43) 48) (R (R (R ZkQ (R (R ZWC (R (R (R (R ZjQ (R ZUU (R (R (R ZBF (R ZPI (R ZMcb ZYR 11) 95) 75) ZUH 92) ZDE 68) 84) 23) ZMY 87) ZXz 39) ZdD 148) 188) ZZy 28) 26) ZIL 90) ZlN 128) 126) ZLW 58) ZMC 59) 122) 43) ZfF 74) ZMJ 112) ZJJ 107) 108) ZcG 80) ZiH 88) 96) ZWcb 32) ZRcb 110) 60) Zzcb 124) 76) ZVZ 12) 120
    have Zadb:= R ZPY (R ZUcb ZoB 148) 176
    have Zbdb:= R ZlQ (R (R ZOI (R (R (R (R (R Zaa (R ZHT ZgE 48) 63) ZoX 111) ZIT 127) ZTJ 109) ZOF 78) 94) ZiH 88) 96
    have Zcdb:= R (R (R (R ZfQ (R (R (R ZqZ (R ZzF (R ZjM ZAJ 123) 75) 107) ZUK 116) ZDE 68) 76) ZqN 128) ZrE 56) ZpE 60
    have Zddb:= R ZUU (R ZBY ZpC 184) 148
    have Zedb:= R (R (R ZrQ ZVcb 126) ZyE 48) ZqE 62
    exact finish (R (R ZfQ (R Zubb (R ZZcb (R (R ZZcb (R Zubb (R (R ZfQ (R (R (R ZoJ (R ZnJ (R ZkQ (R (R (R ZqQ (R ZuU (R (R (R (R (R ZVcb (R ZlQ (R (R (R (R (R Zaa (R (R ZfQ (R ZlQ (R (R (R ZOI (R ZPI (R Zmbb (R (R (R (R (R ZxS (R (R (R ZDL (R ZzF ZBcb 68) 116) ZTcb 75) ZQM 119) 111) ZvW 107) ZEI 91) ZvM 125) ZyM 118) 109) 95) 94) ZiH 88) ZcG 80) 96) 76) (R (R (R ZgQ (R ZLcb (R (R ZVC (R (R (R (R ZjQ (R ZhQ (R ZVW ZGI 95) 86) 87) ZXcb 22) ZUU 23) ZdD 148) 188) ZMC 59) 43) 20) ZoF 75) ZUH 84) 92) 127) ZcG 80) ZiH 88) ZjE 63) ZvE 56) 96) 48) ZmN 128) ZZy 28) Zedb 32) ZqW 58) 126) 60) (R ZfQ (R (R (R ZrQ (R (R ZoQ (R (R ZNK ZdG 80) ZhJ 104) 112) (R (R (R ZlQ (R Zaa (R (R (R (R ZzS (R (R (R ZnS (R ZIab (R ZjQ (R (R ZgQ (R (R Zddb ZUZ 111) ZXy 28) 20) Zcdb 84) 23) 43) 109) ZGI 87) ZyS 93) 95) ZWH 92) ZcG 80) ZiH 88) 127) 96) ZgE 63) ZtE 32) 48) 62) ZFL 126) ZqN 128) 76) 124) ZZE 78) 26) 74) 122) ZQR 90) (R (R ZfQ (R Zubb (R ZZcb (R (R ZqQ (R (R ZlQ (R (R (R (R (R (R ZrQ (R (R (R (R ZVcb (R ZmJ (R (R Zaa (R Zmbb (R (R (R (R ZQI (R ZLcb (R (R ZHS (R (R (R Zaa (R ZUM (R ZSL (R ZQW ZXz 39) 107) 123) 127) ZFab 111) ZMC 59) 79) ZxM 125) 43) 94) ZoF 75) ZJH 91) ZyZ 95) 92) 127) ZjE 63) 74) 48) ZcK 78) ZVJ 109) ZrJ 122) 126) (R (R ZlQ (R (R (R (R (R (R ZoQ (R ZHT (R Zaa (R (R (R Zbdb (R (R (R (R (R ZJF (R ZQI (R ZkQ (R (R ZgQ (R ZKX (R (R (R (R ZhQ (R (R (R ZLx Znx 18) ZPB 54) Zmw 6) 22) ZOx 150) ZkI 86) ZzU 24) 148) 20) Zxz 30) 26) 94) 93) ZPH 90) ZnS 95) ZQX 84) ZpK 79) 92) ZTJ 109) ZYJ 78) 127) 111) 112) ZeE 63) ZpE 48) ZiH 88) ZcG 80) ZvN 128) 96) Zedb 32) 62) Zqab 28) ZvN 128) ZcG 80) ZiH 88) 96) Zedb 32) 60) (R (R ZfQ (R Zubb (R ZZcb (R (R (R ZkQ (R (R ZlQ (R (R (R (R ZzS (R ZOI (R (R (R ZrQ (R (R (R ZVcb (R (R ZHS (R (R Zaa (R (R (R (R (R ZzF (R ZkM (R (R (R ZAV (R ZRL (R ZDJ ZXz 43) 107) 39) ZRC 59) ZUE 104) 123) 68) ZjE 60) ZUF 71) ZDI 91) ZSF 75) 63) ZoX 111) 79) ZyZ 127) 48) ZVJ 109) ZFL 122) 126) (R ZlQ (R (R (R ZfQ (R (R (R ZOI (R (R (R ZzS (R (R ZoQ (R (R Zaa (R (R ZnS (R ZIab (R ZjQ (R (R (R ZgQ (R Zddb ZXy 28) 20) Zcdb 84) ZPJ 111) 23) 43) 109) ZGI 87) 127) ZgE 63) 48) Zbdb 112) 95) ZyS 93) ZOF 78) 94) ZWH 92) ZcG 80) 76) ZqN 128) ZiH 88) 96) 62) ZOF 78) 94) 95) ZWH 92) ZcG 80) ZiH 88) 96) (R (R ZfQ (R (R ZkQ (R ZZcb (R Zubb (R (R (R (R (R ZfQ (R Zubb (R ZZcb (R (R ZrQ (R (R (R Zaa (R ZoQ ZEbb 112) 127) ZhE 63) ZtE 48) 62) ZqN 128) 64) 120) 76) ZVZ 12) (R (R (R (R ZVcb (R ZmJ (R (R (R Zaa (R (R (R ZiM (R ZkM (R (R (R ZnQ Zadb 43) ZML 107) ZUK 84) 123) 116) Zmx 16) (R (R (R ZLcb (R (R Zadb ZWy 28) Zmx 16) 43) ZoF 75) ZYH 84) 92) 127) ZnE 63) ZyE 60) 74) 48) ZdK 46) ZlZ 112) ZFL 122) 126) ZWy 28) ZqN 128) 120) 64) 26) ZLY 90) 76) ZVZ 12) 32) 26) ZqN 128) ZLY 90) 64) 120) 76) ZVZ 12) 124) 64) 120) 76) ZVZ 12) 110) 76) ZVZ 12) 120) 64) (R (R (R (R (R ZqQ (R ZnQ (R ZoQ (R (R (R (R (R (R (R ZlQ (R ZrQ (R Zaa (R (R (R ZlJ (R (R (R ZkQ (R (R (R ZfQ (R ZlQ (R (R (R ZOI (R ZPI (R (R (R (R ZnS (R (R ZxS (R (R (R ZDL (R ZBF ZBcb 68) 116) ZTcb 75) ZQM 119) 111) ZEI 91) 109) ZvM 125) ZyM 118) ZuI 78) 95) 94) ZiH 88) ZcG 80) 96) 76) (R (R ZVC (R ZUcb ZdD 148) 188) ZUH 84) 92) ZZy 28) 26) ZIL 90) ZLW 58) 122) (R ZlQ (R (R Zaa (R ZnQ (R (R (R (R Zmbb (R ZQI (R (R (R ZHS (R (R ZUM ZFab 111) ZSL 123) 79) ZxM 125) ZJH 91) 94) 92) ZyZ 95) ZcK 78) ZVJ 109) 43) 127) ZcG 80) 96) 110) ZiH 88) 127) 126) 96) ZzE 128) ZjE 63) ZvE 56) ZpE 62) ZyE 32) ZMC 59) 48) 43) 60) ZfF 74) ZMJ 112) ZJJ 107) ZNJ 124) 108) 64) 120) 76) ZVZ 12)
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  · exact Zkw
