import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib


namespace Wedge
def adjacent (p x: Nat): Bool:= [1,2,4,8,16,32].contains (p ^^^ x)
def odd6 (x: Nat): Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)

abbrev Word (n : Nat) := Fin n → Bool
def FlipAt {n : Nat} (x y : Word n) (i : Fin n) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def wordAdj {n : Nat} (x y : Word n) : Prop := ∃ i, FlipAt x y i
def singleFlip (n x y : Nat) := (List.range n).any (fun i => x ^^^ (1 <<< i) == y)

def pack {n : Nat} (w : Word n) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt {n : Nat} (w : Word n) : pack w < 2^n := by
  simpa only [pack,List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_bit {n : Nat} (w : Word n) (i : Fin n) : (pack w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getD_getElem?]
  rw [dif_pos (by simp [i.isLt]),List.getElem_ofFn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective {n : Nat} : Function.Injective (@pack n) := by
  intro a b he
  funext i
  rw [←pack_bit a i,←pack_bit b i,he]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip_pack {n : Nat} {a b : Word n} {i : Fin n} :
    FlipAt a b i ↔ pack a ^^^ 2^i.val = pack b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases hk : k < n
    · let j : Fin n := ⟨k,hk⟩
      change ((pack a).testBit j.val ^^ decide (i.val=j.val)) = (pack b).testBit j.val
      rw [pack_bit a j,pack_bit b j]
      by_cases eq : i.val=j.val
      · have eql : i=j := Fin.ext eq
        subst j
        have ne := h.1
        cases ha : a i <;> cases hb : b i <;> simp_all
      · have ne : j≠i := fun e => eq (congrArg Fin.val e).symm
        simp [eq,h.2 j ne]
    · have le : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have ha := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt a) le)
      have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt b) le)
      have ne : i.val ≠ k := by have h := i.isLt; omega
      simp [ha,hb,ne]
  · intro he
    constructor
    · have e := congrArg (fun v : Nat => v.testBit i.val) he
      simp only [Nat.testBit_xor,Nat.testBit_two_pow,decide_true,pack_bit] at e
      intro same
      rw [same] at e
      cases b i <;> simp_all
    · intro j neq
      have ne : i.val≠j.val := fun h => neq (Fin.ext h.symm)
      have e := congrArg (fun v : Nat => v.testBit j.val) he
      simpa only [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false ne,Bool.xor_false,pack_bit] using e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem packAdj {n : Nat} (a b : Word n) :
    singleFlip n (pack a) (pack b) = true ↔ wordAdj a b := by
  rw [singleFlip,List.any_eq_true]
  constructor
  · rintro ⟨j,mem,e⟩
    have h := List.mem_range.mp mem
    refine ⟨⟨j,h⟩,flip_pack.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp e
  · rintro ⟨i,h⟩
    refine ⟨i.val,List.mem_range.mpr i.isLt,beq_iff_eq.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using flip_pack.mp h



abbrev Path := Fin 52 → Bool × Word 6
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧
  ∀ i j, (((p i).1 = (p j).1 ∧ wordAdj (p i).2 (p j).2) ∨
    ((p i).1 ≠ (p j).1 ∧ (p i).2 = (p j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Word 6) : adjacent (pack x) (pack y) ↔ wordAdj x y := by
  rw [← packAdj, adjacent, List.contains_iff_mem, singleFlip, List.any_eq_true]
  have h : [1,2,4,8,16,32] = (List.range 6).map (fun i => 1 <<< i : Nat → Nat) := by decide
  rw [h,List.mem_map]
  apply exists_congr
  intro i
  rw [beq_iff_eq]
  constructor
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [← e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩


def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1


def changes : Bool → List Bool → Nat
  | _, [] => 0
  | s, t :: xs => (if s = t then 0 else 1) + changes t xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

def bit (x : Nat) := if odd6 x then 1 else 0
def tailSides (p : Path) (i : Fin 52) (n : Nat) (h : i.val+n=51) :=
  List.ofFn fun j : Fin n => (p ⟨i.val+j.val+1,by omega⟩).1
def Starts (p : Path) (x : Nat) (u : Nat) :=
  ∃ i j : Fin 52, u ≤ i.val ∧ i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases h : (p i).1 = (p j).1
  · exact .inl (g.1 (Prod.ext h (pack_injective eq)))
  exact .inr ((g.2 i j).mp (.inr ⟨h,pack_injective eq⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projectAux (p : Path) (g : Good p) (n : Nat) (i : Fin 52) (h : i.val+n=51) :
    ∃ w d : List Nat, w.Nodup ∧ d.Nodup ∧
      (∀ x, x ∈ w ↔ ∃ j : Fin 52, i.val ≤ j.val ∧ col p j = x) ∧
      (∀ x, x ∈ d ↔ Starts p x i.val) ∧
      d.length = changes (p i).1 (tailSides p i n h) ∧
      w.length + d.length = n+1 ∧
      2*w.countP odd6 + 1 = w.length + bit (col p i) + bit (col p 51) := by
  induction n generalizing i with
  | zero =>
    have e : i=51 := Fin.ext (by omega)
    subst i
    refine ⟨[col p 51],[],by simp,by simp,?_,?_,by simp [tailSides,changes],rfl,?_⟩
    · intro x
      simp only [List.mem_singleton]
      exact ⟨fun eq => ⟨51,Nat.le_refl _,eq.symm⟩,fun ⟨j,hj,c⟩ => c.symm.trans (congrArg (col p) (Fin.ext (by omega)))⟩
    · intro x
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨a,b,ha,hb,_⟩
      omega
    · simp [bit]; split <;> omega
  | succ n ih =>
    let j : Fin 52 := ⟨i.val+1,by omega⟩
    have ij : i.val+1=j.val := rfl
    have hj : j.val+n=51 := by omega
    obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := ih j hj
    have ts : tailSides p i (n+1) h = (p j).1 :: tailSides p j n hj := by
      unfold tailSides
      rw [List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext a
      exact congrArg (fun l => (p l).1) (Fin.ext (by simp; omega))
    rw [ts, changes]
    have sm (x) : Starts p x i.val ↔
        (col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1) ∨ Starts p x j.val := by
      constructor
      · rintro ⟨a,b,ha,hb,r⟩
        by_cases e : i=a
        · have f : j=b := Fin.ext (by omega)
          exact .inl (e.symm ▸ f.symm ▸ r)
        exact .inr ⟨a,b,by omega,hb,r⟩
      · rintro (r|⟨a,b,ha,hb,r⟩)
        · exact ⟨i,j,Nat.le_refl _,ij,r⟩
        exact ⟨a,b,by omega,hb,r⟩
    have wm (x) : (∃ a : Fin 52, i.val ≤ a.val ∧ col p a=x) ↔ x=col p i ∨ x ∈ w := by
      rw [mw]
      constructor
      · rintro ⟨a,ha,rfl⟩
        by_cases e : a=i
        · exact .inl (congrArg _ e)
        exact .inr ⟨a,by omega,rfl⟩
      · rintro (rfl|⟨a,ha,rfl⟩)
        · exact ⟨i,Nat.le_refl _,rfl⟩
        exact ⟨a,by omega,rfl⟩
    rcases (g.2 i j).mpr (.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have f := flip (col p i) (col p j) (pack_lt (p i).2) ((adj_pack _ _).mpr a)
      have ne : col p i ≠ col p j := by intro e; rw [e] at f; simp at f
      refine ⟨col p i :: w,d,List.nodup_cons.mpr ⟨?_,nw⟩,nd,fun x => List.mem_cons.trans (wm x).symm,?_,by simp [s,sz],by simp; omega,?_⟩
      · rw [mw]
        rintro ⟨b,hb,e⟩
        have := close g e
        exact ne (e.symm.trans (congrArg _ (Fin.ext (by omega))))
      · intro x
        simp [sm,s,md]
      · simp only [List.countP_cons,List.length_cons,bit] at bal ⊢
        cases u : odd6 (col p i) <;> cases v : odd6 (col p j) <;> simp [u,v] at f bal ⊢ <;> omega
    · have eq : col p i = col p j := congrArg pack a
      refine ⟨w,col p i :: d,nw,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,by simp [s,sz,Nat.add_comm],by simp; omega,by rwa [eq]⟩
      · rw [md]
        rintro ⟨a,b,ha,hb,_,e,_⟩
        have := close g e
        omega
      · intro x
        rw [wm]
        exact ⟨Or.inr,fun z => z.elim (fun ex => (mw x).mpr ⟨j,Nat.le_refl _,eq.symm.trans ex.symm⟩) id⟩
      · intro x
        simp [sm,eq,s,md,eq_comm]

structure Sheet (p : Path) (k : Nat) (w d : List Nat) : Prop where
  good : Good p
  nd : w.Nodup
  distinct : d.Nodup
  seen : ∀ x, x ∈ w ↔ ∃ j, col p j = x
  ports : ∀ x, x ∈ d ↔ Double p x
  size : d.length = k
  area : w.length + k = 52
  balance : 2*w.countP odd6 + 1 = w.length + bit (col p 0) + bit (col p 51)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projection (p : Path) (ord : Good p) :
    ∃ w d, Sheet p (changes (p 0).1 (tailSides p 0 51 rfl)) w d := by
  obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := projectAux p ord 51 0 rfl
  refine ⟨w,d,ord,nw,nd,?_,?_,sz,by omega,bal⟩
  · simp [mw]
  · simp [md,Starts,Double]

variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.bound (h : Sheet p k w d) : ∀ x ∈ w, x < 64 := by
  intro x hx
  obtain ⟨i,rfl⟩ := (h.seen x).mp hx
  exact pack_lt _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.degree (h : Sheet p k w d) (x : Nat) (hx : x ∈ d) :
    w.countP (adjacent x) ≤ 2 := by
  have dbl := (h.ports x).mp hx
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : w.filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.seen y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.good.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]


def cube := List.range 64
def emptyCols (w : List Nat) := cube.filter fun x => !w.contains x
def shade (b : Bool) (x : Nat) := odd6 x == b
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (subsetCount cube w f List.nodup_range)
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset (h.nd.sublist List.filter_sublist)
    intro x hx
    simp only [cube,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
    exact ⟨⟨h.bound x hx.1,hx.1⟩,hx.2⟩
  rwa [eq] at a

def cap (k : Nat) := (13+k)/2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.capacity (h : Sheet p k w d) :
    (emptyCols w).length = 12+k ∧
    ∀ b, (12+k)/2 ≤ (emptyCols w).countP (shade b) ∧
         (emptyCols w).countP (shade b) ≤ cap k := by
  have ar := h.area
  have a := h.split (fun _ => true)
  have t (l : List Nat) : l.countP (fun _ => true) = l.length := by
    induction l <;> simp_all only [List.countP_cons, List.length_cons, ↓reduceIte, List.countP_nil,List.length_nil]
  rw [t,t,t,show cube.length = 64 by rfl] at a
  have b := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at b
  have c := h.balance
  have e (x) : bit x ≤ 1 := by unfold bit; split <;> decide
  have e0 := e (col p 0)
  have e1 := e (col p 51)
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  refine ⟨by omega,?_⟩
  intro z
  have := comp (emptyCols w)
  unfold cap
  cases z
  · omega
  · rw [show shade true = odd6 by funext x; simp [shade]]
    omega

def near (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.union (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (near s) ≤ 2*s.length := by
  induction s with
  | nil => simp [near]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (near (y::s)) ≤ l.countP (adjacent y) + l.countP (near s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show near (y::s) x = (adjacent y x || near s x) by simp [near]]
        cases adjacent y x <;> cases near s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d)
    (b : Bool) (mono : ∀ y ∈ s, odd6 y = b) :
    cube.countP (near s) ≤ 2*s.length + cap k := by
  have a := h.split (near s)
  have c := (h.capacity.2 (!b)).2
  have u := h.union s sub
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP (shade (!b)) := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by cases b <;> cases z : odd6 x <;> simp [shade,z] at *⟩
  omega

end Wedge

namespace Wedge

set_option maxHeartbeats 1000000 in
theorem six (a : Nat) (ha : a < 64) : cube.countP (adjacent a) = 6 := by
  have uniform : ∀ x : Fin 64, cube.countP (adjacent x.val) = 6 := by decide
  exact uniform ⟨a,ha⟩

-- Translate by a. Only the nonzero displacement of the two centers matters.
theorem two (a b : Nat) (ha : a < 64) (hb : b < 64) (ab : a ≠ b) :
    cube.countP (fun x => adjacent a x && adjacent b x) ≤ 2 := by
  let axes : List Nat := [1,2,4,8,16,32]
  have small : ∀ d : Fin 64, d.val ≠ 0 → (axes.filter (adjacent d.val)).length ≤ 2 := by
    decide
  have nz : b ^^^ a ≠ 0 := by
    intro h
    apply ab
    have t := congrArg (fun z => b ^^^ z) h
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using t
  have lt : b ^^^ a < 64 := Nat.xor_lt_two_pow (n := 6) hb ha
  rw [List.countP_eq_length_filter]
  let candidates := (axes.filter (adjacent (b ^^^ a))).map (fun i => a ^^^ i)
  have bound : candidates.length ≤ 2 := by
    unfold candidates
    rw [List.length_map]
    exact small ⟨_,lt⟩ nz
  refine Nat.le_trans ((List.nodup_range.sublist List.filter_sublist).length_le_of_subset ?_) bound
  intro x h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  refine List.mem_map.mpr ⟨a ^^^ x,List.mem_filter.mpr ⟨List.contains_iff_mem.mp h₁,?_⟩,?_⟩
  · rw [adjacent,Nat.xor_assoc,← Nat.xor_assoc a,Nat.xor_self,Nat.zero_xor]
    exact h₂
  · rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem triple (d : List Nat) (nd : d.Nodup) (sz : 5 ≤ d.length) (c : Nat → Bool) :
    ∃ a b z, a ∈ d ∧ b ∈ d ∧ z ∈ d ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ c a = c b ∧ c a = c z := by
  have split (xs : List Nat) :
      (xs.filter c).length + (xs.filter (fun x => !c x)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : c x <;> simp [h] <;> omega
  have large : ∃ t : Bool, 3 ≤ (d.filter (fun x => c x == t)).length := by
    by_cases h : 3 ≤ (d.filter c).length
    · exact ⟨true, by simpa using h⟩
    · have h' : 3 ≤ (d.filter (fun x => !c x)).length := by
        have := split d
        omega
      exact ⟨false, by simpa using h'⟩
  obtain ⟨t,ht⟩ := large
  have hn : (d.filter (fun x => c x == t)).Nodup := nd.filter (fun x => c x == t)
  have hm (a : Nat) (h : a ∈ d.filter (fun x => c x == t)) : a ∈ d ∧ c a = t :=
    ⟨(List.mem_filter.mp h).1, eq_of_beq (List.mem_filter.mp h).2⟩
  generalize d.filter (fun x => c x == t) = xs at ht hn hm
  revert ht hn hm
  match xs with
  | a :: b :: z :: _ =>
    intro _ hn hm
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have hz := hm z (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact ⟨a, b, z, ha.1, hb.1, hz.1, hn.1.1, hn.1.2.1, hn.2.1.1,
      ha.2.trans hb.2.symm, ha.2.trans hz.2.symm⟩
  | [] | [_] | [_, _] => simp


def overlap (a b : Nat) := cube.countP (fun x => adjacent a x && adjacent b x)

-- The first two terms of inclusion-exclusion suffice, even if a column
-- neighbors all three ports.
theorem coverBound (a b c : Nat) :
    cube.countP (adjacent a) + cube.countP (adjacent b) + cube.countP (adjacent c) ≤
    cube.countP (near [a,b,c]) + overlap a b + overlap a c + overlap b c := by
  unfold overlap
  generalize cube = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    have eq : near [a,b,c] x = (adjacent a x || adjacent b x || adjacent c x) := by
      simp [near,Bool.or_assoc]
    simp only [List.countP_cons,eq]
    cases adjacent a x <;> cases adjacent b x <;> cases adjacent c x <;> simp <;> omega

theorem recover (x : Nat) (hx : x < 64) : ∃ u : Word 6, pack u = x := by
  have all : ∀ y : Fin 64, pack (fun i : Fin 6 => y.val.testBit i.val) = y.val := by decide
  exact ⟨_,all ⟨x,hx⟩⟩

def Port (p : Path) (u : Word 6) : Prop :=
  ∃ i j, (p i).1 ≠ (p j).1 ∧ (p i).2 = u ∧ (p j).2 = u
def Near (u v : Word 6) : Prop := u ≠ v ∧ ∃ x, wordAdj u x ∧ wordAdj v x
def Fork (p : Path) : Prop :=
  ∃ u v w, Port p u ∧ Port p v ∧ Port p w ∧ Near u v ∧ Near u w ∧ v ≠ w

theorem liftNear (u v : Word 6) (a b : Nat) (hu : pack u = a) (hv : pack v = b)
    (ab : a ≠ b) (pos : 0 < overlap a b) : Near u v := by
  refine ⟨fun e => ab (hu.symm.trans ((congrArg pack e).trans hv)), ?_⟩
  rw [overlap,List.countP_eq_length_filter] at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨mem,ex⟩ := List.mem_filter.mp hx
  obtain ⟨z,ez⟩ := recover x (List.mem_range.mp mem)
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ex
  exact ⟨z,(adj_pack _ _).mp (by rw [hu,ez]; exact ha),
           (adj_pack _ _).mp (by rw [hv,ez]; exact hb)⟩

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.port (h : Sheet p k w d) (a : Nat) (ha : a ∈ d) :
    ∃ u, Port p u ∧ pack u = a := by
  obtain ⟨i,j,_,u,v,neq⟩ := (h.ports a).mp ha
  exact ⟨(p i).2,⟨i,j,neq,rfl,pack_injective (v.trans u.symm)⟩,u⟩

theorem Near.symm {u v} (h : Near u v) : Near v u := by
  obtain ⟨ne,x,hx,hy⟩ := h
  exact ⟨ne.symm,x,hy,hx⟩


end Wedge
namespace Wedge

def jumps : List Bool → Nat
  | [] => 0
  | x :: xs => changes x xs

theorem skipRun (b : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate n b ++ xs) = changes b xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,changes,ih]

theorem stepRun (b t : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate (n+1) t ++ xs) =
    (if b = t then 0 else 1) + changes t xs := by
  rw [List.replicate_succ,List.cons_append,changes,skipRun]

theorem lastRun (b t : Bool) (n : Nat) :
    changes b (List.replicate (n+1) t) = (if b = t then 0 else 1) := by
  simpa only [List.append_nil,changes,Nat.add_zero] using stepRun b t n []

theorem jumpsRun (b : Bool) (n : Nat) (xs : List Bool) :
    jumps (List.replicate (n+1) b ++ xs) = changes b xs := by
  rw [List.replicate_succ,List.cons_append,jumps,skipRun]


end Wedge
namespace Wedge

def Carries (s : Fin 52 → Bool) (q : Fin 52 → Word 6) (n : Nat) :=
  ∃ i j, s i ≠ s j ∧ q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)

theorem Carries.port {s : Fin 52 → Bool} {q : Fin 52 → Word 6} {k n : Nat}
    {w d : List Nat} (h : Carries s q n) (lt : n < 64)
    (sh : Sheet (fun i => (s i,q i)) k w d) : n ∈ d := by
  obtain ⟨i,j,ne,u,v⟩ := h
  have tab : ∀ x : Fin 64, pack (fun h : Fin 6 => x.val.testBit h.val) = x.val := by decide
  have eq := tab ⟨n,lt⟩
  have a : pack (q i) = n := (congrArg pack u).trans eq
  have b : pack (q j) = n := (congrArg pack v).trans eq
  apply (sh.ports n).mpr
  rcases (sh.good.2 i j).mp (Or.inr ⟨ne,u.trans v.symm⟩) with e|e
  · exact ⟨i,j,e,a,b,ne⟩
  · exact ⟨j,i,e,b,a,Ne.symm ne⟩


end Wedge
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Replay.Compact

def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)

def revLow : Nat → Nat → Nat → Nat
 | 0,_,acc => acc
 | n+1,v,acc => revLow n (v/2) (2*acc+v%2)
def heapKey (i : Nat) : Nat := 2^(i.log2) + revLow (i.log2) i 0

def runHeap : Nat → Replay.Store → Nat → Nat → Replay.Store
 | 0,s,_,_ => s
 | n+1,s,i,c =>
   let w := word i c
   let a := Replay.get s (heapKey (w%32768))
   let b := Replay.get s (heapKey ((w/32768)%32768))
   runHeap n (Replay.put 15 s (heapKey i) (Replay.combine a b)) (i+1) (tailCode c)

theorem runHeap_sound {f : Nat → Bool} (n : Nat) {s : Replay.Store} (h : Replay.Good f s) (i c : Nat) :
    Replay.Good f (runHeap n s i c) := by
  induction n generalizing s i c with
  | zero => exact h
  | succ n ih => exact ih (Replay.insert 15 h (heapKey i) (Replay.sound (h _) (h _))) _ _

def run (s : Replay.Store) (i c n k : Nat) : Nat := Replay.get (runHeap n s i c) (heapKey k)
theorem run_sound (f : Nat → Bool) (s : Replay.Store) (i c n k : Nat) (h : Replay.Claims f s) :
    Replay.Sat f (run s i c n k) :=
  (runHeap_sound n (Replay.init h) i c) (heapKey k)
end Replay.Compact

namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


namespace CertH5
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end CertH5
namespace Q7.OrbitH5
open Wedge
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 12 z).toNat + (adjacent 48 z).toNat + (adjacent 60 z).toNat
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def allowance : Nat := 1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) +
      (l.filter w.contains).countP (adjacent 60) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 12 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      rcases Bool.eq_false_or_eq_true (adjacent 60 z) with e|e <;>

      simp only [a,b,c,e,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 5 w d)
    (sub : [0, 12, 48, 60] ⊆ d) (b : Bool) : PoolCut w b := by
  have nine : missing w (columns true) ≤ 9 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 17 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0, 12, 48, 60]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 12 (by decide)
  have h2 := bound 48 (by decide)
  have h3 := bound 60 (by decide)

  unfold PoolCut
  omega
end Q7.OrbitH5

namespace CertH5
open Wedge Q7.OrbitH5
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 12, 31, 48, 60]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (f (endpoint x s) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x s i, x < 64 → s < 2 → i < 6 → f (endpoint x s) = true → f (digit x s i) = true
  conflict : ∀ k, k < 12 → f (257+2*k) = true → f (258+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| pos (endpoint x s) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with b|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
theorem bitC (x s i : Nat) (h : x < 64 ∧ s < 2 ∧ i < 6) : Valid f (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : f (endpoint x s)
  · exact right (posOk (m.bit x s i h.1 h.2.1 h.2.2 a))
  exact left (negOk a)
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : f (257+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end CertH5
open Wedge
namespace Q7.OrbitH5
open Wedge CertH5
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
structure Physical (t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t ports
  ne : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))

  have a : i.val+1=j.val ∨ j.val+1=i.val := (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩)
  apply (h.sh.ports _).mpr
  rcases a with a|a
  · exact ⟨i,j,a,rfl,eq.symm,dif⟩
  · exact ⟨j,i,a,eq.symm,rfl,Ne.symm dif⟩


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by
  unfold layer; exact if_neg (Ne.symm h.ne)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (257+2*k) = true) (b : assign p (258+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨s,i,hs,hi,dx⟩ := a
  obtain ⟨u,j,hu,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : s = u ∧ i = j := by
    cases bx : (endCol p s).testBit i <;> cases byy : (endCol p u).testBit j <;>
      simp only [bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> omega
  rw [eq.1,eq.2] at dx
  omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 1000000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 1000000 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 1000000 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    assign p (endpoint x s) = true ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li]; simpa [layer,endCol] using ci))
  by_cases hi : i = 51
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li,h.endLayer]; simpa [endCol] using ci))
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := Wedge.close h.ord eq
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold CertH5.near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 1000000 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad t x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 1000000 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut t b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : t.contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly t x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad t) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.OrbitH5


namespace C5Format
theorem layer0_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 0 ↔ (s i == s 0) = true := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
theorem layer1_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 1 ↔ (s i == s 0) = false := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
end C5Format

namespace C5SharedInput
def rootMap (g : Nat → Nat) : Replay.Store → Replay.Store
  | .tip i => .tip (g i)
  | .fork l r => .fork (rootMap g l) (rootMap g r)

theorem rootMap_claims {f : Nat → Bool} {bank : Replay.Store}
    (h : Replay.Good f bank) (s : Replay.Store) :
    Replay.Claims f (rootMap (Replay.get bank) s) := by
  induction s with
  | tip i => exact h i
  | fork a b ha hb => exact ⟨ha, hb⟩

def unpackIndex : Nat → Nat → Replay.Store × Nat
  | 0, _ => (.tip 0, 0)
  | d+1, x =>
    if x % 2 = 0 then (.tip ((x >>> 1) &&& 32767), x >>> 16)
    else
      let a := unpackIndex d (x >>> 1)
      let b := unpackIndex d a.2
      (.fork a.1 b.1, b.2)
end C5SharedInput


namespace Packed313Bank.R0

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(12,false,true),(13,false,false),(59,false,true),(59,true,false),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(12,false,false),(13,false,false),(59,false,true),(59,true,false),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (12 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R0


namespace Packed313Bank.R1

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(60,false,true),(12,false,true),(13,false,false),(59,false,true),(59,true,false),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(60,false,false),(12,false,true),(13,false,false),(59,false,true),(59,true,false),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed313Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (60 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R1


namespace Packed313Bank.R2

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(14,false,true),(60,false,true),(12,false,true),(13,false,false),(59,false,true),(59,true,false),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(14,false,false),(60,false,true),(12,false,true),(13,false,false),(59,false,true),(59,true,false),(37,true,true),(1,false,false),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed313Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (14 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R2

namespace Packed313Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348867587) (leaf 4496351235)))) (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531))))) (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 20342374440963) (leaf 78582687194285503361908741))) (.fork (leaf 1105927) (.fork (leaf 21441483431939) (leaf 39033669476355)))))) (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (leaf 110512261177481) (.fork (leaf 118482109704489460334379140) (leaf 118482109776547054372307076))))) (.fork (.fork (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604806)) (.fork (leaf 118482109776551452888604804) (.fork (leaf 1138699) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 42333143932933))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))))) (.fork (.fork (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370723245044590043146))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198828687)))) (.fork (.fork (leaf 120295719893919480815894662) (.fork (leaf 79724190736521) (leaf 114908697059469))) (.fork (leaf 114908697059465) (.fork (leaf 114910844559503) (leaf 114908697043081)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114910844559497) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801122309)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 117110136316053)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 30238650327047)) (.fork (leaf 47832446984199) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 118209782145159) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 48929945346069) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 123317222723171364021371016)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 3959676955) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 10671579283) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677861009) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))))) (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 125905692598437) (leaf 125906229469349)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540137479)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127550160291368085293949090)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 128105521160329) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 1400875)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229))) (.fork (leaf 59926403964965) (.fork (leaf 33538124849165) (leaf 59927477723173))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059277) (leaf 130304812884139))) (.fork (leaf 130303739125901) (.fork (leaf 103915460010125) (leaf 130304812884133)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (.fork (leaf 131403384971407) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121)))))) (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 29140480991253) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 134702859460787))) (.fork (leaf 99517816152213) (.fork (leaf 134702859460757) (leaf 134702322458773))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 1499191)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 35737953443865) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 35738221912093) (leaf 68723839311917)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 106115557138605)) (.fork (leaf 139101174472885) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 64) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))))) (.fork (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362477601)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734412128261))))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 136617030250594996665729156)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 56629748359175) (.fork (leaf 56630687883271) (leaf 98531217821735768159698950)))))) (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 118211393151111) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 40136939708425))) (.fork (leaf 57730333745223) (.fork (leaf 57730333745221) (leaf 57729259970569))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 44535388921925) (.fork (leaf 51132458688581) (leaf 42336231399437))) (.fork (leaf 59928820162629) (.fork (leaf 44535388872717) (leaf 59929625468997))))) (.fork (.fork (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 1695823))) (.fork (leaf 43435743043599) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)))))) (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 44535523156041))))) (.fork (.fork (.fork (leaf 101553901350691461298454544) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 64327672045651)) (.fork (leaf 51132995624981) (.fork (leaf 64327135158341) (leaf 46734814781461)))) (.fork (.fork (leaf 64327135158293) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 134705007206611) (leaf 121510330785941)) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 65427317923927) (leaf 52232775720983)))))) (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)))) (.fork (.fork (leaf 122610110881991) (.fork (leaf 119311441649815) (leaf 135804653068499))) (.fork (leaf 135804116164807) (.fork (leaf 135804116164759) (leaf 135804653068487))))) (.fork (.fork (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106603545))) (.fork (leaf 48934106505241) (.fork (leaf 48933972287513) (leaf 103972048137830297584173128))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103972048137830297584173080) (leaf 123709622509781)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 138003542139035)))))) (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749)))) (.fork (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))) (.fork (leaf 139103322218709) (.fork (leaf 143870437670901272314216604) (leaf 143871470688569400049107100))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664186958) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 123710025097375))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 123710025212113) (leaf 123710025113761)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635)))))) (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 57731273269289) (leaf 57731139051561))))) (.fork (.fork (.fork (leaf 108807751488355205487820872) (leaf 108807751488355205487820840)) (.fork (leaf 108807751488355205487591464) (.fork (leaf 108807751488355205353373736) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 147497805479605312215908520))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 139104396091621) (leaf 132507057823917)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 61029808201775) (leaf 69826438094895)))) (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 132507191861423) (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442230446))) (.fork (leaf 149311194236051052899713198) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132507191877809))) (.fork (leaf 132507057856721) (.fork (leaf 132507057660081) (leaf 132506789224625))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 2007157) (.fork (leaf 68727329300533) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664330421))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69826975031351)))))) (.fork (.fork (.fork (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519461942) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 140204310192311) (leaf 136905775554793))))) (.fork (.fork (.fork (leaf 136905775554745) (leaf 136905775456473)) (.fork (leaf 136905775456441) (.fork (leaf 136905641238713) (leaf 136904835801273)))) (.fork (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8389615723) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599019) (.fork (leaf 17114816755) (leaf 16846315755))))) (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 70926889607285) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825015))) (.fork (leaf 70927023825007) (.fork (leaf 69827243729007) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 154147487882384119948886206) (leaf 141304358904001))) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4276485)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349)))))) (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4309323) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4227409) (leaf 4292945)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4227417) (leaf 4260185))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4211067) (leaf 4292987))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4211071)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4456839) (leaf 4424073)) (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399))))) (.fork (.fork (.fork (leaf 4538783) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4424129) (leaf 4456897)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))))) (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))) (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473319) (leaf 4424169)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249))))) (.fork (.fork (.fork (leaf 4440565) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 4522495) (.fork (leaf 4555263) (leaf 9663807499))) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10201686040) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 1138755)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13825564750)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 1990667)) (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776)))))) (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296)))) (.fork (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336))) (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880))))) (.fork (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (.fork (leaf 131951059927056) (leaf 9664618512)))) (.fork (.fork (leaf 16308633616) (.fork (leaf 10201751576) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275493416) (leaf 12080021523)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 12550602776) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 12080930868))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083)))))) (.fork (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 113260972589096) (leaf 116559507521576))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 16308830248) (leaf 95669054717996)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 13087637548) (leaf 113261241024556))) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 16308863020)) (.fork (leaf 13087653934) (.fork (leaf 113261375242286) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 131953073193006))) (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12550832180)))))) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 12080341044) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 113261912113206))))) (.fork (.fork (.fork (leaf 12214558774) (.fork (leaf 123157516910646) (leaf 12214689846))) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13423304776) (.fork (leaf 13825065019) (leaf 13825957966))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13423370312) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 15772221512)))) (.fork (.fork (leaf 131954818023496) (.fork (leaf 16309092424) (leaf 13825171534))) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772270670) (leaf 131955220676686)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 14227824724)))) (.fork (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))))) (.fork (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))))) (.fork (.fork (.fork (.fork (leaf 1990875) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))))) (.fork (.fork (.fork (leaf 16309420144) (leaf 113)) (.fork (leaf 97) (.fork (leaf 17) (leaf 20341837570051)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 41233498071043) (.fork (leaf 81605370723237347941498886) (leaf 120295719893927177397289094)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114909770817673) (leaf 122712686017380005652349062)) (.fork (leaf 18143619768341) (.fork (leaf 48930482233365) (leaf 6107160603)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 123708011454617) (leaf 96218744414351))) (.fork (leaf 131404458746027) (.fork (leaf 105015105872015) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 64324987412517) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 65424633258023) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 134804600693310393056346270) (leaf 8657575985))) (.fork (leaf 17248559265) (.fork (leaf 55530505150469) (leaf 56630151012359)))))) (.fork (.fork (.fork (.fork (leaf 44535523139655) (leaf 44535523139599)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 122609439662223) (leaf 131406606491791)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974726246480931749908) (leaf 121510330671253))) (.fork (leaf 140202833862863) (.fork (leaf 123709622460577) (leaf 110016824881924623630630956))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005018599603)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582389300) (leaf 69826975162455))) (.fork (leaf 69826975162423) (.fork (leaf 16980598971) (leaf 17114816699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084797) (leaf 69827243663455)) (.fork (leaf 140204578889951) (.fork (leaf 140204578693311) (leaf 4260199)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243829) (leaf 4260223))) (.fork (leaf 4456847) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4407743) (leaf 4473301))) (.fork (leaf 4456935) (.fork (leaf 4555259) (leaf 4489725)))))) (.fork (.fork (.fork (.fork (leaf 548875) (leaf 13422362635)) (.fork (leaf 13825064971) (.fork (leaf 14227767307) (leaf 942091)))) (.fork (.fork (leaf 1138803) (.fork (leaf 11543928876) (leaf 12080799796))) (.fork (leaf 548883) (.fork (leaf 10201096216) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 109962437656616) (.fork (leaf 11275231272) (leaf 12550766636))) (.fork (leaf 12550783022) (.fork (leaf 16308879406) (leaf 14698332214)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 14228611156) (leaf 13422362691))) (.fork (leaf 13422714952) (.fork (leaf 250) (leaf 154))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩, ⟨(m.upC 0 1 [8, 16] (by decide)), ⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 6, 10] (by decide)), ⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 11, 35] (by decide)), ⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩⟩, ⟨(m.upC 3 0 [1, 11, 35] (by decide)), ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 35] (by decide)), ⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 19, 35] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 1 [6, 0, 12] (by decide)), ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩⟩, ⟨(m.upC 5 0 [1, 21, 37] (by decide)), ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 22] (by decide)), ⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 2, 14] (by decide)), ⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 22, 38] (by decide)), ⟨(m.upC 6 1 [2, 14, 38] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), ⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩⟩, ⟨(m.upC 7 1 [6, 3, 39] (by decide)), ⟨(m.upC 7 1 [6, 23, 39] (by decide)), (m.upC 7 1 [5, 3, 39] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 7 1 [3, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), ⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 0 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.sepC 9 (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 1] (by decide)), ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩, ⟨(m.upC 9 0 [13, 1, 25] (by decide)), ⟨(m.upC 9 0 [13, 1, 41] (by decide)), (m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [14, 2, 26] (by decide))⟩, ⟨(m.upC 10 0 [2, 26, 42] (by decide)), ⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 2] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 2, 42] (by decide)), ⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [14, 2, 26] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 10 1 [14, 2, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [2, 26, 42] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 12 0 (by decide)), ⟨(m.upC 12 0 [13, 14] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [13, 44] (by decide)), ⟨(m.upC 12 0 [14, 28] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [14, 8] (by decide)), (m.upC 12 1 [14, 28] (by decide))⟩, ⟨(m.upC 12 1 [14, 44] (by decide)), ⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [4, 28] (by decide)), ⟨(m.upC 12 1 [4, 44] (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩⟩, ⟨(m.upC 13 0 [12, 9, 29] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 14 (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 30] (by decide)), ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), ⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩, ⟨(m.upC 14 1 [12, 10, 46] (by decide)), ⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 17 (by decide)), ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 22, 26] (by decide)), ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.upC 18 0 [22, 26, 2] (by decide)), (m.upC 18 0 [26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [22, 26, 50] (by decide)), ⟨(m.upC 18 1 [22, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨(m.sepC 19 (by decide)), ⟨(m.upC 19 0 [17, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)), ⟨(m.upC 19 1 [27, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.sepC 20 (by decide))⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [20, 29, 5] (by decide)), (m.upC 21 1 [20, 29, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [20, 5, 53] (by decide)), ⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩, ⟨(m.sepC 23 (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩, ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩, ⟨(m.upC 25 0 [24, 17, 9] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.upC 25 1 [24, 29, 9] (by decide)), (m.upC 25 1 [24, 29, 57] (by decide))⟩⟩, ⟨(m.upC 25 1 [24, 17, 9] (by decide)), ⟨(m.upC 25 1 [29, 9, 57] (by decide)), (m.upC 25 1 [17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 0 [24, 18, 10] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩, ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 26 1 [18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)), ⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩, ⟨(m.upC 28 0 [29, 12, 60] (by decide)), ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [30, 12, 60] (by decide)), ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 26, 62] (by decide)), ⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 62] (by decide)), ⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)), ⟨(m.pinC 31 0 (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 27] (by decide)), ⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩, ⟨(m.upC 31 0 [29, 63] (by decide)), ⟨(m.upC 31 0 [27, 23] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [30, 23] (by decide)), (m.upC 31 1 [30, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 63] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 63] (by decide)), ⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [33, 48, 0] (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 50, 2] (by decide)), ⟨(m.upC 34 0 [42, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [35, 42, 2] (by decide))⟩, ⟨(m.upC 34 1 [38, 42, 2] (by decide)), ⟨(m.upC 34 1 [42, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [34, 33, 51] (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩⟩, ⟨(m.upC 35 0 [34, 43, 51] (by decide)), ⟨(m.upC 35 0 [33, 43, 51] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.upC 35 1 [34, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)), ⟨(m.upC 37 0 [36, 33, 45] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩, ⟨(m.upC 37 0 [39, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [33, 45, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩, ⟨(m.upC 38 0 [36, 34, 6] (by decide)), ⟨(m.upC 38 0 [46, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), ⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩⟩, ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), ⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 45, 57] (by decide))⟩, ⟨(m.upC 41 0 [40, 45, 9] (by decide)), ⟨(m.upC 41 0 [40, 33, 57] (by decide)), (m.upC 41 0 [40, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [40, 57, 9] (by decide)), ⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [40, 45, 57] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩, ⟨(m.upC 41 1 [45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩, ⟨(m.sepC 42 (by decide)), ⟨(m.upC 42 0 [43, 46, 58] (by decide)), (m.upC 42 0 [43, 46, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)), ⟨(m.upC 42 1 [43, 34, 10] (by decide)), (m.upC 42 1 [40, 46, 58] (by decide))⟩⟩, ⟨(m.upC 42 1 [40, 34, 58] (by decide)), ⟨(m.upC 42 1 [40, 58, 10] (by decide)), (m.upC 42 1 [46, 34, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [46, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩⟩, ⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)), (m.upC 43 1 [42, 41, 47] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 35] (by decide)), ⟨(m.upC 43 1 [42, 41, 59] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 47, 35] (by decide)), ⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 35, 59] (by decide)), ⟨(m.upC 43 1 [42, 35, 11] (by decide)), (m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 0 [46, 60, 12] (by decide)), ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [36, 60, 12] (by decide)), ⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)), ⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), ⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 14] (by decide)), ⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)), ⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [42, 38, 14] (by decide))⟩, ⟨(m.upC 46 1 [42, 62, 14] (by decide)), ⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.upC 47 1 [46, 39, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩, ⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [56, 16] (by decide)), ⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [49, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩, ⟨(m.upC 48 1 [50, 32] (by decide)), ⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [52, 32] (by decide)), ⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩⟩, ⟨(m.upC 48 1 [56, 16] (by decide)), ⟨(m.upC 48 1 [32, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 57] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 33] (by decide)), ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), ⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 33] (by decide)), ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 57, 17] (by decide)), ⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 34] (by decide)), ⟨(m.upC 50 0 [48, 54, 18] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 58, 18] (by decide)), ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 58, 18] (by decide)), ⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))⟩⟩, ⟨(m.sepC 51 (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))⟩, ⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), ⟨(m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 35] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 59, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 59, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.upC 51 1 [59, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩, ⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [48, 60, 36] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩, ⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩⟩, ⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [54, 39, 23] (by decide))⟩⟩, ⟨(m.upC 55 1 [53, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 39, 23] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [57, 60, 48] (by decide)), ⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩⟩, ⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), (m.upC 57 1 [59, 61, 49] (by decide))⟩, ⟨(m.upC 57 1 [59, 61, 41] (by decide)), ⟨(m.upC 57 1 [59, 61, 25] (by decide)), (m.upC 57 1 [59, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 49, 25] (by decide)), ⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩⟩, ⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [62, 42, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))⟩, ⟨(m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 62, 26] (by decide)), ⟨(m.upC 58 1 [59, 50, 42] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩⟩, ⟨(m.upC 58 1 [59, 42, 26] (by decide)), ⟨(m.upC 58 1 [62, 42, 26] (by decide)), (m.upC 59 1 [58, 57, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [58, 57, 27] (by decide)), (m.upC 59 1 [58, 51, 43] (by decide))⟩, ⟨(m.upC 59 1 [58, 51, 27] (by decide)), ⟨(m.upC 59 1 [57, 51, 27] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 28] (by decide)), ⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 52] (by decide)), ⟨(m.upC 60 1 [62, 56] (by decide)), (m.upC 60 1 [56, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩, ⟨(m.upC 60 1 [52, 44] (by decide)), ⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 61 (by decide)), ⟨(m.upC 61 0 [60, 63, 57] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 45] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩⟩, ⟨(m.upC 62 0 [63, 60, 54] (by decide)), ⟨(m.upC 62 0 [60, 58, 54] (by decide)), (m.upC 62 0 [60, 58, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [60, 58, 30] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 1 (by decide)), ⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩⟩, ⟨(m.conC 2 (by decide)), ⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 0 4 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 1 0 0 (by decide)), ⟨(m.bitC 1 0 1 (by decide)), (m.bitC 1 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 2 0 0 (by decide)), ⟨(m.bitC 2 0 1 (by decide)), (m.bitC 5 0 1 (by decide))⟩⟩, ⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 6 0 1 (by decide)), (m.bitC 9 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 9 0 1 (by decide)), (m.bitC 10 0 1 (by decide))⟩, ⟨(m.bitC 11 0 0 (by decide)), ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 3 (by decide)), ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩, ⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 3 (by decide)), (m.bitC 12 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩, ⟨(m.bitC 13 0 2 (by decide)), ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 0 0 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩, ⟨(m.bitC 18 0 1 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 0 3 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩, ⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 22 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 3 (by decide))⟩, ⟨(m.bitC 25 0 0 (by decide)), ⟨(m.bitC 25 0 1 (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 26 0 2 (by decide)), (m.bitC 31 0 0 (by decide))⟩⟩, ⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 1 (by decide))⟩, ⟨(m.bitC 35 0 2 (by decide)), ⟨(m.bitC 35 0 3 (by decide)), (m.bitC 35 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 0 0 (by decide)), ⟨(m.bitC 36 0 3 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩, ⟨(m.bitC 37 0 1 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 39 0 0 (by decide)), (m.bitC 39 0 2 (by decide))⟩, ⟨(m.bitC 40 0 0 (by decide)), ⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩, ⟨(m.bitC 42 0 1 (by decide)), ⟨(m.bitC 43 0 0 (by decide)), (m.bitC 43 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 43 0 3 (by decide)), (m.bitC 45 0 0 (by decide))⟩, ⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 46 0 0 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩, ⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 50 0 0 (by decide)), (m.bitC 51 0 0 (by decide))⟩, ⟨(m.bitC 54 0 0 (by decide)), ⟨(m.bitC 57 0 0 (by decide)), (m.bitC 58 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 0 1 (by decide)), ⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩, ⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 62 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.bitC 0 1 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 2 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 2 1 1 (by decide)), (m.bitC 3 1 0 (by decide))⟩, ⟨(m.bitC 3 1 2 (by decide)), ⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 1 0 (by decide)), ⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩⟩, ⟨(m.bitC 7 1 2 (by decide)), ⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩, ⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 3 (by decide)), ⟨(m.bitC 11 1 4 (by decide)), (m.bitC 14 1 0 (by decide))⟩⟩, ⟨(m.bitC 14 1 1 (by decide)), ⟨(m.bitC 14 1 2 (by decide)), (m.bitC 14 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 14 1 4 (by decide)), (m.bitC 17 1 0 (by decide))⟩, ⟨(m.bitC 17 1 1 (by decide)), ⟨(m.bitC 18 1 0 (by decide)), (m.bitC 18 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 0 (by decide)), ⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩⟩, ⟨(m.bitC 19 1 3 (by decide)), ⟨(m.bitC 19 1 4 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 20 1 1 (by decide)), (m.bitC 20 1 2 (by decide))⟩, ⟨(m.bitC 20 1 3 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 2 (by decide)), ⟨(m.bitC 21 1 3 (by decide)), (m.bitC 22 1 0 (by decide))⟩⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 22 1 2 (by decide)), (m.bitC 22 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩, ⟨(m.bitC 24 1 3 (by decide)), ⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩, ⟨(m.bitC 29 1 1 (by decide)), ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩, ⟨(m.bitC 31 1 4 (by decide)), ⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 1 0 (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 34 1 2 (by decide))⟩⟩, ⟨(m.bitC 35 1 0 (by decide)), ⟨(m.bitC 35 1 1 (by decide)), (m.bitC 35 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 35 1 4 (by decide)), (m.bitC 36 1 0 (by decide))⟩, ⟨(m.bitC 36 1 1 (by decide)), ⟨(m.bitC 36 1 2 (by decide)), (m.bitC 36 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 3 (by decide))⟩⟩, ⟨(m.bitC 40 1 0 (by decide)), ⟨(m.bitC 40 1 2 (by decide)), (m.bitC 40 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩, ⟨(m.bitC 42 1 0 (by decide)), ⟨(m.bitC 42 1 1 (by decide)), (m.bitC 42 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 1 0 (by decide)), ⟨(m.bitC 45 1 1 (by decide)), (m.bitC 45 1 2 (by decide))⟩⟩, ⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩, ⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 3 (by decide)), ⟨(m.bitC 48 1 4 (by decide)), (m.bitC 49 1 0 (by decide))⟩⟩, ⟨(m.bitC 49 1 1 (by decide)), ⟨(m.bitC 49 1 2 (by decide)), (m.bitC 50 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 50 1 2 (by decide)), (m.bitC 51 1 0 (by decide))⟩, ⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩, ⟨(m.bitC 55 1 2 (by decide)), ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 1 1 (by decide)), (m.bitC 59 1 0 (by decide))⟩, ⟨(m.bitC 59 1 1 (by decide)), ⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 4 (by decide)), ⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩⟩, ⟨(m.bitC 60 1 2 (by decide)), ⟨(m.bitC 60 1 3 (by decide)), (m.bitC 61 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 61 1 1 (by decide)), (m.bitC 61 1 3 (by decide))⟩, ⟨(m.bitC 62 1 0 (by decide)), ⟨(m.bitC 62 1 1 (by decide)), (m.bitC 62 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 1 3 (by decide)), ⟨(m.bitC 62 1 4 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 7 0 (by decide)), ⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 1 8 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 11 0 (by decide)), ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 16 1 (by decide)), ⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 21 0 (by decide)), ⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 1 28 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 28 1 (by decide)), ⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩, ⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 1 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 47 0 (by decide)), ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 52 0 (by decide)), ⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩, ⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩, ⟨(m.pairC 7 0 28 0 (by decide)), ⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 32 1 (by decide)), ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 41 0 (by decide)), ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩, ⟨(m.pairC 7 0 52 1 (by decide)), ⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 16 0 (by decide)), ⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩, ⟨(m.pairC 8 0 26 0 (by decide)), ⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 32 0 (by decide)), ⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩, ⟨(m.pairC 8 0 41 0 (by decide)), ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩, ⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 56 1 (by decide)), ⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 16 1 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩, ⟨(m.pairC 11 0 26 0 (by decide)), ⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 44 0 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩, ⟨(m.pairC 11 0 56 1 (by decide)), ⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 21 0 (by decide)), ⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 26 0 (by decide)), ⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩, ⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 41 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩, ⟨(m.pairC 16 0 47 0 (by decide)), ⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 52 0 (by decide)), ⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩, ⟨(m.pairC 19 0 28 0 (by decide)), ⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 32 1 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 44 0 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩, ⟨(m.pairC 19 0 55 0 (by decide)), ⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 26 0 (by decide)), ⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 44 1 (by decide)), ⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩, ⟨(m.pairC 22 0 32 1 (by decide)), ⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 44 1 (by decide)), ⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 56 0 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 32 0 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩, ⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 55 0 (by decide)), ⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 26 0 32 0 (by decide)), ⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 44 0 (by decide)), ⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 55 0 (by decide)), ⟨(m.pairC 26 0 56 0 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩, ⟨(m.pairC 28 1 35 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩, ⟨(m.pairC 28 0 47 0 (by decide)), ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 52 1 (by decide)), ⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 38 0 (by decide)), ⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 1 52 1 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩, ⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 38 0 44 1 (by decide)), ⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩, ⟨(m.pairC 38 0 56 0 (by decide)), ⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 41 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 44 1 (by decide)), ⟨(m.pairC 41 0 47 0 (by decide)), (m.pairC 41 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 41 0 55 0 (by decide)), ⟨(m.pairC 41 0 56 0 (by decide)), (m.pairC 41 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩, ⟨(m.pairC 44 0 52 0 (by decide)), ⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 44 0 56 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 56 1 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩, ⟨(m.pairC 47 0 52 1 (by decide)), ⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 55 0 56 1 (by decide)), extraU0⟩, ⟨extraU1, ⟨extraU3, (m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)), ⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩, ⟨(m.upC 4 0 [0, 12, 36] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 7 1 [3, 15, 39] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 15] (by decide)), ⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 12 0 [14, 44] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩⟩, ⟨(m.upC 22 1 [20, 30, 54] (by decide)), ⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [24, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), ⟨(m.upC 26 0 [24, 18, 58] (by decide)), (m.upC 28 1 [24, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩, ⟨(m.upC 31 1 [15, 63] (by decide)), ⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.upC 34 0 [38, 50, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)), (m.upC 38 0 [39, 36, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 46, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 38, 62] (by decide)), ⟨(m.upC 47 1 [43, 39, 15] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩, ⟨(m.upC 56 0 [58, 60, 48] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [61, 41, 25] (by decide)), ⟨(m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)), (m.upC 58 0 [62, 50, 42] (by decide))⟩⟩, ⟨(m.upC 58 0 [62, 50, 26] (by decide)), ⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 28] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 61 0 [60, 57, 29] (by decide)), (m.upC 62 0 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 46] (by decide)), ⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.bitC 50 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 0 0 (by decide)), ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩, ⟨(m.bitC 6 1 1 (by decide)), ⟨(m.bitC 10 1 0 (by decide)), (m.bitC 10 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩, ⟨(m.bitC 12 1 2 (by decide)), ⟨(m.bitC 12 1 3 (by decide)), (m.bitC 12 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 1 2 (by decide)), ⟨(m.bitC 30 1 0 (by decide)), (m.bitC 41 1 2 (by decide))⟩⟩, ⟨(m.bitC 50 1 1 (by decide)), ⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩, ⟨(m.pairC 4 0 38 0 (by decide)), ⟨(m.pairC 4 0 41 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 56 0 (by decide)), ⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 21 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 22 0 28 1 (by decide)), ⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 26 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 56 1 (by decide)), ⟨(m.pairC 28 1 41 0 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 56 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.pinC 12 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed313Bank.Shared0


namespace Packed313Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xddc05dd04ee807707b741dbb036e0d6e82b7405b839bb83370137411ba00dc1f5d83d701d7436ba0b5c035de1d5c0d5d02ae8257005743cbb072e032e8697414b804bb87170317408ba085c005d87e703e740f3a1b9c0b9df01ce0ece836740b38133a019d87a703a740d3a1a9c0a9dc0538393a0c9d024e044ec01383e3a0f1d038e0d8ef058e018e874741a380a3b048e008e878741c380c3b868702874043a1c1c0c1d810702074003a1fec0fedf81fb06fb417da03ec1ded06f6c0bd833da09ed00f60f76e0eec06ed0d7682bb00bb61cec0ced0276823b003b787db03db40eda1b6c0b6d80db075b41ada056c096dc02d83cda0e6d03360d36c14d804da1c6d06360236f821b001b43f5a0fac07ad0dd6c1758075a1dad06d602d6e09ac01ad0f5683ab01ab61aac0aad0156872b032b7812b022b4015a1f2c0f2d81cb06cb4165a032c1d2dc1a580a5a092d00960f16c1c580c5a1a2d05160116fe1c2c0c2d0216820b000b43f9b07e603e686f341798079b8773037340b9a09cc01cd87b303b340d9a1acc0acde02cc1ccd0666813302334019b0fa607a681d343698169b80d3075341a9a054c094d8053079341c9a064c1a4df05260126871341898089a084d801307e341f1a078c1b8dc1718071a1d8d06c602c6c1318031a1e8d07460346f0d46054680a343918191b02460446802343e181e1b81c306c34161a030c1d0d834301434121a010c1e0df838301834341a0a0c020d0e06c1818081a080d00060ffae0ff407f50dfa82fd00fd61df40df502fa867d027d7807d07bd41dea06f41af582bd00bd439ea0cf404f5c11e801ea1f7507ba03bac36e816ea03750eba06baf815d025d402ea1e740e75033ac34e814ea02750e3a063ae04740875003a87ed03ed607b41bb505da80ed076d7836d016d4136a01b41eb583ad01ad4356a0ab402b5c3968196a04b5045a005ac3e681e6a07350d9a059aff019a0e9a834d40a68126a0135878d038d40c6a1a340a35c0468386a0c35021a041ac00683faa0fd503ea0deaf05ea01ea877541ba80baa09d5807507b541daa06d41ad5c15a805aa1cd5066a026ac11a801aa1f5507aa03aaf86d502d5406aa1d540d5502aac12a802aa1e55072a032ae1a540a55012a87150315604540855002a87e503e5781e506e54172a03941d95836501654132a01941e95c1d280d2a1a95054a014ac3928192a0495044a004afc3e281e2a07150d8a058a80c561d140d15028a8245004570f0a070a818543428142b010a0e0a830540828102bc00283fca0fe503f20df2c17c807ca1de506f202f2e09e401e50f7283b901b961ae40ae50172873903397c09c811ca00e50fb207b281d961b640b6501b287590359702b204b2805943cc81ccb03320d328299404c838cbc18c808ca086500320fd2c1f480f4a1ba505d201d2e1da40da502d28269006961ea40ea5035286a902a97f01520e52832940948114a00a587c903c940e4a1b240b25c06483a4a0d2502920492c02483c4a0e2503120d12f05120112870941848084b0412001287f141f880f8b86f102f14078a1dc40dc5817102714038a1ec40ec5f03620d6282b140588398a0cc5813102314018a1f440f45c0e88368a0b4501a20ea2c1a880a8a094500a20f22f07220322869141488048b0e220622811141088008b87e103e140f0a1b840b8580e1076141b0a05840985f806107a141d0a06841a850542c0508390a0c8502420442e00841f05078281c106c160b0403050e828341014178241004143c0a0e040605868102814040a1c040c05c0808100a00050ffc07fcc0ff037f20bf901fc0efcf837e017e433f209f801f90f7cc1df00df21af9057c017ce1cf80cf9027c823e003e61f780f7903bc86de02de780de075e41af205780979805e079e41cf206781a79c14f004f21c79063c023cc10f000f21fb907dc03dcff86ee02ee407721db80db902dcc137003721eb9075c035ce1ab80ab9015c872e032e604b808b9005c87ce03ce781ce06ce4167203381d39069cc0a70127201390f1c071ce06381a39051c808e070e60c380439041c800e07f67c1fb00fb21bd905ec01ec877660dd805d904ec807607b67076c036c86b6415b005b30e6c066c8136411b001b3c3eb01eb207590dac05acc06b03ab20d5902ac04ace01581e59072c8196069660a5802590e2c831601167e085800590fcc83e601e64373305cc01cc876641b300b338266006643d320e98069986a602a6405321c980c99e04980899004c87c603c6607181b19058c80c607467068c028c8246402303c33070c030c8686414300433e1c180c19020c8206000643fd307f403f486fa417d007d3877a037a40bd219e809e9807a07ba41dd206e81ae9e0ae802e90e74833a013a608e800e90fb483da01da70db405b480da43ad01ad302b404b4805a43cd01cd3f819a069a414d202681c690634c08d010d200690fd407d4e07a81ba905d480ea076a60da805a904d4806a07aa783aa01aa435520aa802a90e54c1950095208a900540f94e0f2807290d9482ca00ca61d280d290294824a004a7c3c501c5206290d140514808a61c280c290214820a000a70fe407e481f243790179301e40ee4837240b901393c03903d920ec903640d64c159005921cc906640264e08c800c90fa483d201d261b480b4901a4875203527e0548094900a48792039240c930d240524809243890189381120212400921f880f8981e206e24171203881d89e0d88058904c4806207a260e8806890d4482a200a270e44064481224111001130f84078481c2436101613e03081d09068481420242402130f0407048182434101413808207024181204080809800207fc41fe207f01bf1e0bf003f10ef8837c017c619f009f100f887bc03bc703780d7882bc405e039e306780278823c401e03ee3fc1ee00ee21b7105b801b8875c60d70057104b8805c079c707380338869c414e004e30e380638811c410e000e3c3f601f6207b10dd805d880ec61db00db102d8826c006c70f58075881ac43560156301580e58832c409601163e00b01f31079881cc06cc4166301980e98834c40a601263804c078c41c6206301a31828c008c438620c300431e083000310fe883f401f461bd00bd101e887740374702e804e8807443da01da303680d6882b4405a039a3f066802688234401a03ea20f5181d406d4416a203501d51c1aa00aa2095100a80f28c1ca00ca21a5105280128f0e2806288114410a000a30fc807c881e443720172380e4076441b2205900991806407a441d2206901a91f0548014887244192009220891802407c441e2207101b11c162006221d1106880288c122002221e1107080308f0d080508808443820182302080408800443fc01fc381f806f8417c203e01de183780178413c201e01ee1fc1dc00dc21ae105700170873860ce004e10470803807d8707b003b086d8416c006c30eb006b08158412c002c3c3cc01cc206610d300530c04c038c20c6102300430e00601fa107d081e806e860ba003a10ed0836801687c134003421ea10750035086a860aa002a10e508328012870450005087c841e400e430d90059080c843a401a43c0a40124201210f100710c0c4034420a2101100e10e0c2004210410800807f060fc007c10de082f000f07e1dc00dc102e08270007043d830760036086b0415800583873003304098208c000c187d003d040e821b400b41e03401d4106a081500250601401e4107208190069070520012087104188008830420002087e041f000f03e1b800b8101c08760036040b0304c000c087a041d000d0386a002a0405021c800c8181200220401021f000f01e07001b01058080c0074060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d89e94cbe8419952d298b7085a226a531e8b05d987e2c3c9637a09894c306c2d0d21298bc0823a45c53228905b94d8a61802091d1b8485a1a5453096d18604c8a63bc20bed044885a2417360c1b0fad4e0a6101608f09414c32247e8230c104488328c3da6085b1cd08347257931e8704c38361c2c36091b058d85dec3df615c716908335243931e7d04514fb261836081a9764c7ffc170a178504cf8265c199e0c850f328b32614f637910f3d49326165208f89c64c271c4d8215e89864ca6845f1120c986008206c2fc20d809ba4c29ec110e168712848799266931e290418825027a930c8515184b52610020b1d0fb4835a42f820c210b6482c044a621e730fca825cc142a35309924c28b42ffe1e2d05ef4b12668c20d9d05e582ecc2cd528498505823c260930bb30405481262f16097306154be262e3a0ca3045182b0c3d8636a099c4c308415920b510bc04b6263e7a08dc9ac4c5c7453420ca3045182b0c11ba16430f1e8254c3bd216271544c306c17b53289846588a263f66098a9e44caa8419462ea10451492263f363f09048d834c41ab616709f84c300417363709860d8206c1b013b098b6a856d25613093110844cc2610ea0c150fca4f4262e3a0ca31f388228a4a131ed5048e8bd443c3931098ae982db242130bff0bff898246ea21f7e9304cb024136620509504c31a42db132098f6a85e6c76a2085a9604c30042ffe1ed50bbf89bc418361e9b05cd8296c3cb60a7b04488324418e216710b70822241b0209610f0d8246c124e31010f32825143f9a0ad09378c30041036089b0fad8576c2f0e0cc70b138c40472c2179b0fcd8216c18b6161b048d82c6c3e36165b06ad825ec3b8e0c710b3889ec4194608a310388c58454e13e7184e98254c2e8a0cc31d38c790c11b92a71860085c742d121fc504a98590c11ba097d0f3e827041b0120718544834cc3cca37b184e98254a4f631fcd12d882074151209530f328351415a135b18b6c87f0a4b630c0106c085c742dc216890ae287f14178a2cb104e08225418fa08dd0fe18ea425963171d053e87ea249631ed504b08ecc42d121e6505a287e6412a60d330f914ecc6154a1fc504a98250c3ba53d318b8e831f41529353185b5836724a63080105e5830ac1766097306d985e2c160217c11d18c28a43ed12a3185ff85ffc53a2177f0fbf89744112216e11fe88306c103639609fe8c3004542229a113e8c291c1b021f1b0b8d4cf462c4e0927060d8246c67222a1092e8c2e6c4b223f9094e8c7b546ea20b090b8487c2411220b9b0bcd8216c1836161b058d8589c190e097b06c38c4043c3a091d0f328bd462ba62a209ba8cb544183628509da8c586c16360c8706c382db43c392d51860087b543d360b9b052d8796c14f608910648831c42ce216e1044485cb412c20d8105688786c128a091b10b04a1462c4e31011028c28b473213f9185cd87e6c6f230c1b048d85e1c3fb62b1099c8c211c534123918ae9878727b230c0116c8c224411820d8092c8cff04620139918b388ce841ab53191852387c6c2e3628409748c79942d120d4518604ea462fba1f229548c29b411e13291860087b542bd21de906518228c1a860b9906c08799419821ec10b5487f0c151215b49588ca6842bd223810ef44f446454209869688c2e6c3f360c1b048d8206c3fb621118600857a45c231ea906c04d8463f221fb09308c2f0474230bd10bd84a8463daa1e9b05cd82f6c14f608910648857a43bd208891dc08786c12c2091b06cc8858277c33b810af44af8612361e1b06c048f8618361e5a9ef0c5c742dd209c1061e831f411b929e18b8e87b5417da1de1044882e6c2f36085b060d8586c163615fb0ffd8331c2c4e0c8704bd8361c2daa3101048e856d4176a1e1d0b96879f416da0d930ae982f0c4ac30bc50f324e5861802296184488c5862dc20d8090b0c249c62021e649730c246c3f35366185ff8c9843c720d3904174c98617fe1fff06ab824e43e2d3461840082c743f2a0855057e830842f82342097d0c2ecc3d1537a18bf4835624f4308ad0baa87bec6743091b0fcd8261c4a812da184488247410b639a1858d8361a5343171d0bfe8580c11b93ea1851e823725d4338a10b8e4da8612a626a18b218237275430c7306a54aa864642171c9950c78a4128122a1848d8356a79430cd3051e8350a69430b1b1250c20ec2bd138a19b90823742cfa0cc304898334c12a537218b8e828f42c8609131990c78cc12a523218601877f411b92d218b8e87b543fca39218b1e820f419453121866a823542c7a1e7d046e4d886104e2621848d8261a7443091b0f7d4a8862e5a0b6c9910c5f04160122218f918228c2fba0d429a10c2c041b3a1e7304b982daa60431fe9058c4808642822dc09fe0c306c2c4d2fc18f6a8364c16d927c1869482c0277830cc70af087f0a6783171d06c182e0c3e452dc18f6a8221c16d925c18600858841b0129c1868e8328c11463ec18f69834cc12a536c1866485c624d83091b0fed4eb0612e20d0f05c7823c245830bb305e54f306510216269660c7b4c12a534c18f3982c0249830b6b0580825cc3ce530c18b13883062fda09529fa0c771c3e360c5b064482242768309710fff87a5c18ae08f09ea0c5e1c18360b9b12a0c224472830c89048e4a50613ca0a151320485061836162704a94b9062d6a09d50f5a4990612e20b1d1620823c4177e167f06ce4b106163a0d1f054f83672708309ed048e4a1066f0208909820c5c7414060bfd046e4be0610ea0c549bc0c300413c20d809dc0c30041122338186608360247030c01040d85e1c1b020c010b8e833041b520891046e8316c3c7a1f1b0ee38328a55030c010b8e87aa413520d81046e892062e361f1b05234a20618360b9a9840c224441031ee106c04fc061002097105ff8227c19be0c7f1980c2c0411e208731680c31cc1415350184b885ffc3c3e15bf04784c40617fe17ff1e0085dfc3efe0cff048f876fc3e660cb304a94f00617fe08b30559826cc3bfe0c9f053f85bfc12a5) (ReplayFast.packedGroup 6 0xc1b0f8d82e6c2e3625c117124a0d618020d81040d8786c1836091b0b638249c62022aa113fc48f5610020825058e85ffc7d2a0c450428826243f621df305f987fcc17661fb30b39836cc1696166b05b98232c1716082b14ca82cbc54aa285518aa82c043f02399510a2836743e7a3c4504d78570c6c4a163f1a0282f7a62ab0b1d05648af1418c209b906ce877742f012a55840085ffc3f6a1e7505ba858fc4c320bde9c2aca8643ca92855840082c744f2a276505808af141b392795858e87e04732a36e506ce85b242ed216b90f1485ce2732b27d106004a656104a1fd90fa4823a27d2b0801060082c742ffe210512228ab14165e3ea511328c3943f020a011f8a836744fa236e49f8ac2004104a0b1d0f8982ffc2ffe1fff0b64823a42ed21f250b12824943c5208410520879042f621df305f985fcc3fe60bb30fd9831cc2ce6080b0b8582d2c2bd60cf30465824ac18d61f2b04158d4041a1217390f3087ae4174609dd0eee8368c14aa09930f3682bb418ea0d349b72c30042e3a1f3d046e8790c6e122ce49e72c7c6c18b52ce5860085b1c3e4631011472caf84124d30e5840082c744eca0d9d15e28ff124ecb08250bff85b2411d217690bec820a4135e36650b598aa84114616c7060d822ec54c936658fc38586c19762a6585e2857842bb12265860082094163a17ff14528ea941b3a16c910a2823a42f0e17d9060d826bc173615c30b1f836242bc208911fdc82f7c1b0208750fc08f2127d4b09710412825ac4a8a38c49d52c25c4163a171b0f8d8291c428a0c0906ce8bba411e128a58bff87cf4788a2bc504d78570c2c7e20250fc08f494628a0bde9e92cd8942f0e0a47060d87c6c1736171b1fdc836245c4b15e104484d8961802171d046e8c1043c860d81040d8786c1836091b0b638249c62020ca29012c20047f8b0b010439831cc14163bc586048d402578b082505648294411d217690f928249412521fb10ef982fcc7d8b0bb30fd982d2c11963ac58b9c85ae2558b08250f4582e2c520a0bb30b39829447ef138c58400820942cd6096b05b582ecc18e609730ef98282c3ce63501058087a2414a21fb092a2cc61418e61e8914244c51610ea358490a2c20942e3a17ff066e85b2411ba08e90b61889162fb209ae9e22c20942fb216290fb449116100217ff0fda879d416ea163f05ef8d61479f22b849dc2caa8411452b859e4282c04142a0db31160859526b0b0825145482f2c640a082a98c2c59ac12d60bb30639877cc141617b10f688d402650b0ac90b648d082790b0801058e8f3e416020db30f3982ecc12e60bcb05b58c8626e0b0b1d0bff834a414520d9d04d7859ac2b860bb30b1f82f2c6809290584008b1e410492105841287f643e923805047487a2c1716320585d9859cc10161ff31ddc4d01610ea28a89202c7e041b0138058412821143fb21f491dbc4ffe610020bc1041082c024ff3346904e18254a57f331210b8e4cfe618020b03054289ae411460ca312e8822441b020cc10af482f6c10760c1b058d85e1c2c4e0c2717504f3e6104a0a510af2879541796082b05d9859cc7ef3080b0ff98d4044ef31e890fd84ede610020825047487a2c13160b8b05d987ecc2ce60db3040582d2c11961ff305808d40414a21e890b5c826c413a21738963cc7a2c17160bb30b39836cc10161ff313dc4fee61802092106c04dee61a820d8093dcc2c047773350115dcc7b4467731e890bd848ee62e260b1318dc8d6e62dc6095292dcc26e417e61fb304654c6e62e3a1fa304f1823725d730c010f10836024d73081b0f0d85c6c1836091b0f8d85f1c124e0a471e444e2e63e1a0cbe945cc7b0c2e660c4d04da4fce63ea21e70979cc30042d0e09871dcc8361a56732c99048e834746a7225c11fcc4d4e610361e1b060d8246c14f616c704938cf042fda0a8904a98a8e62ba61e64991cc30045bb2099106c887bc413e215b70b42829c43cb60d5b0bad8306c12361f1b0bc38589c138e0a271e444b76661b225c1040d8786c2e360c1b048d87c6c14f616870b6385f1c124e0a47048e8cf04175a16851e448e366170a17850f324c3666cb20b850bc287c7c2d0a1e65053d879ec1af60c1b048d87c6c2f0e0d5b041382e1c5542167105898793412393659860085a147f320dad068e85a1c130e0d87060d8246c1636081b06ad8216c4b313f999ea48ac225f33096d10604de663e422ec893ccca70412393b99860d8246c1636081b06ad8216c4b82259996c8859c27333171d0f6a8e4842fc921998b8e87b541a3a1e870b0d85dec1a0e0b0d0686824f42fc92c998b438306c103625c11cf44a2662bda0952984cc300416420d809f8cc24742d0e0c1b0fad85a22763308fd06514ac66142a3ee8998cc21143fb21f49047487a2c13160bb30fd987e2c2c961fe90b8c4b8662e3a0a7d0634498663caa28a9150cc5794160132198f2a827941b393c19846a8e8843f3534198698897a24833171d0f218328c60330c3d062c48066163a0db30f3982ecc12e61e8b05b5835a447d316c906ce4f7a62d0e0c1b1af4c206c4bd30d8106004e7a61b0e0b1b042d8fea411213ee9849485ef25dd32d0104b54dba659820ca29374c23d42fe93ae98400820943fb21f4906b4823a43c520c21058089da41b660c4305ee82ecc2ed53769848a836724ed30801058e878a41252342091b4c2ecc1b653d698f458262c17661fb30fc58592c60413169858487c245b413e699b3482c025cd30c610bc04d9a612e20ac913d48308418c2176904788c1243d1534698b8e8228c194616c313504c1a64f520b009034c25b412a53fa9864485b846c5137a98f8a836024f530ac90af2830842ed223a9971485e027b531fb305b94b6a662c20c009ad4c5c747a6221c9054a4a6a662c2168898d4c36cc2f66087305d987ecc18e61e8b04a58212c1ad20d590fa485fa269530b011254c579418421e549454c5f04615316150b2a482a6123608469f94c228c1946372984a18790c765309531594c330c11b93329861488ca6118a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23030b898211c3f46091b04938254a52c7322304a982d1412862863155085e1c148e0c1b0f8d8796c14f6171b0f328970470c717090b384a18e1802171d1f518306c1036178712e0823741b0216310b388356c2eb6091b0f8d8271c144e17230b3e82c4a7d470a5b0f2d87b6c1a7616c70be385f24194617130f2c8218c122238a38568879c25147163106c04c28e2ffe1ecd1b91832fa5e4717c70b894dc8e5e86322304a982d14128608631f618aa842f0e0847060d8246c3db60d3b053d878ec3cca0bc5060c85f2418b132238b8e8589c124e0c1b048d85f1c108e2aa1046e8808e13c60b129fe1c20942ffe0b4504318fb0c55421787060d829ec3cca15c505e282bbc135e31c38bec830a43ed13ec38b8e85c4c2f8e0827060d8246c160e17870f3d8271c11ba1e650b918278c3cfa0a890b8487d325e87171d05ce8790c18060a630b8985f1c104e0c1b048d8331c2c4e09c704a98328c2e4626430f3a87f0a4c870b450fd185c4c104e091b0f3d8958258870801060082c742ffe1e8b0bc582ecc12e60db30b35823ac18560d9d050a831542bca1ee50580832fc3f020d290bde82d8c55420a631b41c784c6e1217c69d41c2094163a08450fec87d24532a37bd1eb485e2c14c2083504b988af418560d9d050a8be0276070ac90af285e026607091b049348c0e554216850b8987e8c12a60927048d8786c420725c11f01c24c42ce12e038400825c4104a0b1d0bff87b34197e2aa1053185c4c3c260b0505b182bbc71fa0bb306b9877cc3d160bcb197e8367412d60b6b0639825cc14161e730604823c410a2098904d88774416023afd8564857945cd132fd850a824a418aa17690b7285d242e7938fd858e859ac11d62b1906ce4fdf610020c01058e85d241592173d0b7283604457a1f8106ce82c04142a0db311608315242fb0825058e823a42ed2092513b4824a414a20d9d0b3582ecc3e9616eb0bd1826e250fb17ff0fc18def4165e0d8913de4def66632082493dec790c12863ebd0fc38211c2c36091b06538249c12a60bc504e185b8c70793ebd8b8e823743e7a16c31bce857847e7932bd91b482c02457b08010b3582dac1766097305e5879cc5f02161505804fcf62ffe283d04fb8e4f412a6162704938306c12360b9b0f0d897041621393d8b8e85f14447a0c1b05cd82c444b820a1b0b0d832ec194e343c911ec5c74117608a71a1ec576416fa383d840e85cca507b16cd15508278c6bba09531e6e85f141b4a1e990589827642f8e0c1b045d4d776180216270f138249c1836161b048d85f1c19761e1b058985a942bb217a906c04f37612a60bd30be2885742ffe081d0b998229c2d4e1ea7060d82c6c3e360a7b0b5d85b6c3cca15d90b4482c14105216d1192e82bba42bb1e8b04c582ecc3f66166b0af587dac4199325d841282c742ed21f690b64858941b3a1e6b0fd982b2c13d608e3047c4de76180209990af082f1413b20cbb055d8586c12360a1b0f1382d1c1b0209530bd48aa8415c60c950fbe4ea762f8a0952954ec20742d11329d8bff88f5413ee178916c687ed43cea0b750b1f82f7c4f1a299505978f13454aa0bcb0be582ecc3f66080b05a5859ac2bd60b73046587dac6d5a09af13b682184142232ed0b428ffb418360a7b0b6385acc603a1f9912b04c0764fda2bad1df64ffb610020c01040d893b24fdb0a7b12b04efb610020c01055282d142d3209530f138249c2c36091b065d8786c2db20d81041487e042ed20ac905804cbb610020c01052387c6c2e3624ed86c0830243f023501058082b242bca09510bc049db6675a3c6d12e085acc6ada1787060d8c9b26adb3cad05a28c9b41836162704a98578413860b11062d87c6c3b8e214c9936c2e6c2bc20b109e36c206c3c36171b060d8246c3e3616c704938291c62023cad05a28254c575b09c310a64ceb6655a0c1b05cd85784162225c10f0d85c6c12361f1b04938291c419936ad841285f6411d20ac912984cab62f0e162710664f2b6100217ff1ee688cb41a760b3b060d8586c1036179b0588857845c9a09af1f1a82c02465b0801041282c742ffe1e590b2c85d2411d217690bec82494105209af13e68306c11761787060482f142bc235010aec885146e0a0d9d0580824a412a23ac493e6c2e6c2d8e0b11056c8d99442993dcd858e85ffc4b82081b0f0d8306c12361edb069d829ec3c761e590b2c85d242f920c190bb483374178a0d9d0f32824a47c9930cd848d879ea419b0b1d0b8e87c4c3f061e4304a18237412a61f3d05e983674132616c904f28368c17b9314d920282c02429b2aa10b914f9361a0a0aee9726c3004104a17ff05648360411d21ee111224f136163a0db30f3982ecc12e60bcb05b5879542caa09e51bc6c28541b39278d8f4585e2c1766097306d9830ac54a92d8d9406820042ffe1ed510068eed44b8208a1040d8786c2e360bdf060d8246c3e361e9b05cd834ec10f616c70f1d8249c148e31011f0682cbc12c229950f8887a2c2f161de105d9825cc2c7e0db30615821d470a9210d8af2879527c1b260d0f88857846419260d95508328c541b09991e064c83618322aa11e06c5c747a120ca3120c8250c7651280d8fc08d7d4401b3bb512e0892044b82081b0f0d8306c123616c704938c404770935f585a1820942ffe30b50f458262c2f160bb30fd9825cc10161f8b0f25859ac2c960c2b15da82cbc108a1fd90fa48add4148e1f1b0b8d897042d0a2b0895bac25c4104a0b1d0b8e85ffc58ea0d9d066e8310c11ba1719054c82b0c3fd216610b1f828a43ec208d90b62823c258eb17ff1dda89704114229b505ef87e0c122a0a550b2a85f5415313bb58b428fe62576b171d050c8e6542fd22ab5046e8790c4bd229b5840d8786c1836091b0b638249c62022aa106514aad6104a17ff0b6182b0c135e163f0bec828a43ec21758985ac2c742ffe299505978d8d4732a214506ce859ac17660bcb1f1a826bc2d8615c30b1f8d0147a4a0bde9f1ac20942fb23a309b1ac5ffc788a09af141a85e1c148e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb050f718c6cc2cd6096b06b582dac16261f8505d9831cc2ce609730be38289c149616ab0505877ac15561e73060d87c6c13262c6b040d87aec2f76175b137d8fe6c128a0b9d0597830243fb20a431a808598415321e69170d8840c13ed26fb860087ce413f21ef905608360279f717ff107d85fe43c0a0d051fb98288413ed20fb8bff8a5ec2b820a211635827dc1b661e7305d9825cc17960b6b18258842c5c95297b840082094163a1f130bff8f13454d62a5505e585f2c17661fb3040587e2c3c96166b0af58592c13261ee318d987e14128a0b2f0fec8290c181235010b3082a6411320cc9046487fa41b3a0b011298858a42e861f61051282362657717ff058287b8c613638bb05108816a717708250bff8fcec2c0a205a9f9dc20943e2617ff1aad8a9ac4f1a3c4d152a82f2c2f960bb30fd9822ac2cd615eb0f558264c57b60a23155085e1c3f0e0847060d8586c12360a7b065d8329c3c761e650b9982514165e0819064487f644ad52bdb858e85ffc69b60d9d04f288b6c165e09450f32879ec1236082704898268c3cc60cbf0636822344dd122db841287f64199208e89a6dc5c742ffe1ed50f9e8f11411ba09af0bc38270c18360a7b0fa385b1c3cca172304a28350a6ab70b1d0f8985ffc11fa0afd067e836742cd6096b06b582ecc18e616730ef985aac3bd60aab04c98fe6c2cde30ab102dc24b413ed3f9b8b8e8a66c122617c704138306c123617870f3d823743cca0cc304a28ca6a533717ff04d18798c197e1ee50636891ac2fea0c15047a4ca6e3daa1fc704138586c123608c704e38350c2e45309b841282c742e3a17ff05ce833741806092d04fb8581414422e1b0b378fdcc19fa0d9d0b358c2ac17661df2970dc2094163a17ff0b318244c2f8e0827060d8246c2bb60a3b045d85eec3cf61e650fc282514165e0819060487f6453d60d9d067e89e344ad63c450af0826ba53d70801041287c4c2cd6096b05b582ecc18e609730ef98292c1416084b0ef5879cc6a02099304c485984148617b10fd8822642da21f910ff4877e4160209590fc0821a24ad717ff13c68f1343ed208e9152a820a4119216d91298826ba54d708250bff859bc180a3f729635c2004184232209235cb1241639386b841282c742ffe1ff919e5823f415fa0cfd06ce859ac12d60b6b05d9831cc12e61df30505879cc5d5609f704968dcaa5d570971041282884455608f104e88cee2455708010412826242f621fb10ee887e44160130ab84128fa94131208510fd84dcae2d0a222b1f158306c1036178712e08f80c6a57171d0bad8fc4c3e360a3d1095c289c2e253e2b8b8e85b1c2f8e0b130b89878cc147a17229115c7f14685625c117e54d0ae2e3a081b0b8d8306c3e3617c7052389e4a5f97320b060d85f1c779716e305894af2e3eea098c99e5c2004104a17ff16b9827dc4be615c1061085f0416020db30bd9821cc14e61e7305d987ecc18e6167304b987a2c1796094b05658212c2e960b6b0b42824b45d16166f18258b92c3e8a17c504d785f6418520d69100c87d242e863e4b8bf482d625c97320b060d82e6c3cb6087b053d859c43cca1745058489b8c16221f9913294c12e18020b1d0bff8337418060d9d050a87e543dca0cbf053185c4c2f8e0a27060d87c6c1036218b8bad8fa2e514616709745c2c742ffe0cb9059c8dc2c19ba16630601836742e260a15051387e543e361ee50bad8fce4197d370b8bff8842c3e8a17c504d7830a41af216d10b388796c70a6290b860d85e1c5541210b8f6a8cecc64160c1b0fa38b02c1a8626529905c5c742f0e2b291bf94b02e18021ed50f4d82e6c3cb6167104b08360411820b109bf9c5c742f0e08a715508237470a60ae30b3887c242e6525f38bff89e34476627b30597826bc2f8a09c30b428fdcc128a1e65053d825ec18360b1b0bc38571c554217230f218ddca7ee717ff194e859ba6ee70c010b8e825143cca0a7b060d8206c6d652d73860085c742ffe0a2113c688ecc165e3bb30442825144f6609af0be28270c3cca0a7b04bd8306c1636081b045d85e1c2b8e2aa10b918790c756527b398e182092776717ff11ea859ba67670945111948ece104a1fd9047487da4199208c913b44a6ce11ea1ff498d9c7994619a28929f59c5d843fa230d29b59c22ec2f0e3ab3846e836043dc217a90aec4f2ce480a0c009659c20942fb20c29046287da43d160bb3040587e2c3c9635010bf48acce11c20d589999cd4cc183616870bf6824726a67171d0bc38229c618208dd066182b8c2e652e33853d835ec18361f1b186082e1c123922338b8e822143cca0a7b0f3d8306c12361787144982b8c11b92fd3841285ffc1972329d1b298db8c160a09af057785f6410020c29156987da43d160bb306d98202c160209511de24ab4e100208250bec830a43ed227a9195e87a2a71a70a4d0b864a34e114e383c9869c20041b661f73058085854654127538fc38291c2c361f1b046d85c6c6aa52d538639821ca6aa7215306004954e14c608dc9ca9c300410361f5b10a9c3604103a1f3116944d94e57263ae29329c206c2e360c1b0f8d85b1c2f8e0a4715f14d14e2e4609c3060c4e14e2e3a1e5b0bad8306c3e361787051389e4e11ba0ae305894ae4e2dc62893048d8336c138e0aa70fe2820742e663a9316494864e183617c69f49ce24c5d2716890fa685b847a613a93840d89ae418360a230be382c4a59270c011a49ca6a449270c011c49c7cc41b01289384238209c55420b129f89c356c2eb6091b0f8d8271c144e2be29989c24c4103a29a89e89c5c743cb616c71f01897042c420a1b0f0d85c6c2c36091b0f8d8236c11f6170704938291c3f8a28130f218b6247bc528138498820742d121de10b0887c8c6b521e330fa64af8e55420b1311f1c78cc2e453de3840082094163a17ff10ae8db8c135e17d91f1a8ca1411d136e384ac8a1f24dc728a306004eb8e2ffe30a304fb8a58c18062b63060d8206c2c4e25c104a9824c43f4616710b8985d6c3e360a2695b1c796c2f8e) (ReplayFast.packedGroup 6 0x3f910448832441ac20861065a8265414692bef8b8e85df416fa26569ef7c77b4145a09310b388f444123929ef847487b241b3921ef84a2879927ddf15e50410879526ddf08011ffc8c2a416012aef94548b15a65df3c4d0f2a8579440dd2cef8615894c412e60c210bc587da261df0c010efc827e43e722e9106a28330412a6222f04e1820427adf1dc91da34b5be142a16151517495be18e60caa9cb7c586c1975296f8b8e878cc2cfa1fc29f37c5c74455e1fc30b3e8995a74df0c0106c0829a4544e0a1a9e37ce24c2d112c6f9b8485b1a68df080105008232458ae20490474481be10022531145482c026f5f0c010b638771c18361f1b040d88bda7b5f08010b3582dac1766097305e5879cc160228a90b0a8843c2ced26af91c887992755f1e650f0e8d23c123922af8f198995a795f080316fb85e1c3f0e084706238291c1836161b048d82c6c3e361e9b05cd82f6c14f61687046d8776c3f760ac706538249c2b76171b0b748da3c2f86242f16174a8be4aae0d9c9917c2d14788d222f84a98c3042e652c2f9ec783002685f17ed1ee7490be161216e104448322414d21e651ee78254c2ba60d450b0e87ce4102609f89ee7c7b8c2e652dcf8bc38a204632125cf8b638771c18361f1b040d8316c50812ecf8f6a8274c1a8526cf85e282762759f33c10f638571c7e82161b058d8321c1b0e288f048e4a33e17fe17ff11478b7dc2f0e1f8704238291c1836161b048d87c6c3d360b9b05ed834ec14f61687046d878ec124e171b0b748c40471b22c4f0edf85dd414fd2c4f85ff8ea3c2eea16ff1b4783064671e0aa5054487f1412a63c4714c783162671f0c0112c78f63e1b023c4705608863a4b1f338106004e63e1b660b0094c7c7b4c185a161c90c7c79942d120b4510604da3e651e0c009347c2db42c393a8f85ff85ffc72ed328f8b5483602451f2c8f16fb4f23e64ae171c9647cf83c1801348f8ae98c23a491f3ff918548b15a511f1e1d1847c773416d9208f860085e1c148e0c1b0f8d82e6c2e3630809987c5e1c108e0c1b048d85a1c124e31011ea04a43e5cc21fda9887cfa1c1049210f9ffc859527c1f178705238306c3e360b9b05ed85c6c5c2e08909e07c36b4175a1e1c9a07c2ffc2eea0d750fef4a03e2e920ce91bfb4803e2d16094b0454823626fef3cf7060d85e1c5bed2bf785ff85ffc2efe29a10fbf4b7de2e3a0bff058185bfc64ad29f78ef68247263ef0c010b8e82ffc170616ff0bba87c8c3b8e1f1b117bc316c52c13cf785ff85ffc3d360b9b0f2d82f6c14f616870b638cddc2dfe177f04d985dd46781337785ff85ffc15e216f118bb8cedc72ef0b030fbf4a5de66ae244698bbc5c743daa15c904b08f11c16220a1b0f0d85c6c11120c890b0d8246c3e360ca704938291c620208dd0f3287ef410fa0d4515dbc5ccc12a533b78616820041802171d05ff8c75c4bae0861101b879943f8a1709044482a242ce208910b0e87ed42eea0d75040b876dc3c9e0cdf04b7877dc3fbe0803046e87e1c108e0a470b0d8246c3e360c9b049385c6c12a60d8104b687e04138216bf040a87b343dca1e510fca82f2c2f960bb30fd9836cc16e63ff90bc082c02406f0c0118808789c124e161b048d8326c3c36084706c085b8449263de092ebc2c4411121eb30f324c75e1802171d0bd282a9466ae0b110b70832242c3a15d306c08286c3c36171b0b0d8246c3e360ca704938291c12a608dd0fde821f42e6533578f6a8366412c13d5784318254a5aaf0c2d06894d55e18c6095292abc59ac16d60bb304b982f2c3ce62c56972bc586c3c4d3657848d87c1a4caf1f4d04668773419e9325784018237244af09531e2bc57b42e652c57840082c047ff2210c9c2bc5c742ffe0a85188b859bc512e2a4719e3858445d721e21040d8286c3c363bc7060d8586c12360b9d05e482f6c11b61ddb065d8329c3c761ee9040c8b45c13860d3305348e25e11621688944bca6842f0e0a47060d87c6c3d360b9b053d85c6c3cca2eb904a28f11a5a2f09d905348aa743e120af90b994c45e1972261713a98a6825c2f33810b744d85e4fce3826930bc5c7465ce2b2713f38bae41436171b0b0d87c6c194e0a47046e8330c15c6383c97f3c7fcc2ce6082a93f3c5c74594e1e6513d382f6c3fb60c1b048d85e1c114e1f9b04e38237419860ae30b9185ccc3f320c8905884cb9e704e29670f328e39c5d723c67040d4e39e2e3a2b67060d82f6c2d8e17c70ef4878f41a7a226695b3c206c3eb63fa7060085c743bd215e90f1e8d19a52cf171d0f3d825ec508e091b058d878f41a7a08270ae38899e47c609129e33c306c58cf087b0ba24d19e1b0230a7066082b042e460d330b444fe9e2fb6161b063d85d124f4f0c010b8e877a42bd22aa706cc8aa0413860cc31da38237418361f8705cd8586c16221ddb0660829a2554f2c2705cc8306c2d8e17229653c29ec3cf60c1b19134e29e176638289453c59cc3fe530a78f638571c2c360b1b063d825ec2e8a1e649593c77243c8625270ef482f6c183639529293c24445d72081b0f0d8306c12360d3b0b63878ec68a60a589513c586c3bb53227848d87f6c768e15e89613c2e642e463b471c644e09e6a8e3bc7175c877a42bd227c7060d8ed1a4f8f1edb0fe44ef1e2e3a1ed519c34cf1e6d8e0bc90ef482f6c2fb61fdb060d8586c1236081b04cd87e6c788d36c7860085c743daa35470af48ed1c18361e9b05cd87d1c2d8e0d430b918258419860b11046e833044fa13b47860085c741036178706c0836a411b935478b8e87b5417b617db0fed8306c2c36091b0bc38231c138e29869523c25142b9228470f324f11e18021ed504b08911e1b0216e105884a11e14f61e7b060d8246c10361fdb175c877a2770f26c10f3d4ae1e2da21df899c3c206c2e360c1b0f8d87d1c2d8e0a4714c3c350c11ba0cc30b914fa1e15320c9905ec87fa24d0f0b1d05ff836743dfa22878b3582ecc19d52c87841282c742e3a1f130bff859a470d60aef0ee28caec79f608fd057e833f41b3a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb30f5d8589c1776098705d9822e412a6161d0f45825b415a60d690b5f85d243dca087916a4825ba8e2309033d88ca03c519d5b118f60829a2d6230bff3688877dc9782082f04818a03c12063caeb688c24c49a230c010b388796c1836081b0fad8a6a2b223171d0fde85f0a9223090316fb5c44617fe1ea51b3092f043bee76113708c306c9c231e5b1f015d8463eb66a10ab08c59c42d120d5b0f088246c46bd6a119ef7824c43c221688a908c20ec422162118b708578457de0a68ae08c2ffc3daa4c610efb92f046cc2082f3ab09bb8411121fc52cf08254c87c217c70fe38209c184e0c1b0b0d8246c1636099b0fcd820ec16221de90af48ed1c3b920960a1f0c2c4c2e260ad30b0e85a1c130e0c1b048d85e1c3fb67b00acf0c589c124e0c1b048d82f6c2f8e084705899ec042e256ee18600933842f8e1fc704138309c1836161b048d82c6c1036099b0fcd879ec10761e6514bb877a299c3171d0f6a82c4c2e26746123b08306c2f0e16273d808254c2fb61fdb05718586c123608dd06438261c14c6268ea3b0c5c743d360b9b05ed829ec3bd27b010f328cd5c1a7a698105888d0ac5b517561864485fb43e120a8920b082c4c2e26526134c08c30455127b00a0b0c7b542f8e1fc704138306c2c36091b0fad8589c13361f9b0f3d82c44431e0960a930c2c4c2e2669810b699ec04770e1e64a630c77b4a0c17461856985b4c2c3a1e6505c387c6c1af568618be38306c10367bc0a830d92841626171325d082b4c18c608630b0e87a1c130e161b048d8596c1ab638a2a5d0d8e84183616271adc58e863daa1e5b044385a1c3ce25a210b0e5d6863ffe1ed504d997c846cc20d39062b830b497820d172c50877b4d5420c1b0f2d8221c2d0e17c70f38858742e260ad32d105aa861802081b0bc38589cb94209532de08ef2ab943171d3250932862e2620230fd182372c9430a270f8d85d6c7c0558a186918aa842f0e0c1b2850c796c2d0e16710f8482472be430c010fff8c67c77fe4e410f8b830b497820d1736908aa842f0e0a47060d87c6c3cb6171b1f455b486d40279213a90c5c24ca82167111f08589af2436a2130908306c2f7617870b139fb02c2431ed50f2d829ec110e16870be3879c43cca161d0b8985b4cb4431e0d05b65a8863daa6421060d829ec110e16870be3879942c3a17130b698298c16d964218b8e87b54103617870b139ef042e261fa30531828f412a62be30f638571c2c360b1b06438361c4d1d7bc1860096f06144e1f1b10c552f06100209710412828842c0a3c4d157782f2c2f96082b061582ecc3f66167304b98202c1916092b0ff985e2c597e08f0bf60c25c4104a171d0fff82374de820d17051085814789a2aef05e585f2c10560c2b05d987ecc2ce609730405859ac1916092b0ff985e2c11e237ff1d5f826242d2e0bc50bd882ea42bc62b86b7a0d95046416095339a099d06104e091b3da0c79ec130e1e650ae985872e683171d058985c4c2cfa16d30669879942e46097b2aa0c2c6c2b8d65418b8487f142ce2095306ad85d6c12361f1b04c38289c2c3a5e41856985c4adc830c510fd85390616060c2d33205590618c20808b320dce042f8e082706138306c12360b1b040d87d6c198e1e7b04e3820ec3bd215e937c08ed1c88830c010b8e82e743c7a0d810b91833042d520ac10fe187f142d116f81860085c742fda0a8918608799413a6172304be8ca3c3f857381858985c4cdd0217ed05449a604f6020bdb0fed8306c123630c10f3d85b4c3cc969818bc38211c1836091b053d8249c3cca16d304a95ba062e3a7881060d82f6c14f616870fa385b1c3bd27b010b0e834f4108e0ad3048d8249c12a61fc50f1987994554e2ecf0b915e2063daa17870b139ec042fb61fdb0b0d8246c190e09870b0e82b4c12a60b6d0fe28298c6a657b018b8e877a4b20215e8a580c5c743cb60b5b0bad8306c16361f1b0bc3820ec144e1de90af482c4c2e26590185be834f411b949018b8e8796c2eb60c1b0f8d85e1c144e08dd053185c4aec0317b3053987ecc2ce60dab05558af2ad4031f090544859c43cb60d5b0bad8306c12361f1b1860879ec144e1e650b6985c4af003168704c38361c90030c1b048d82c6c2f0e162704138571c791137ff84128201445553bff841285dd47f323a5f0ef68b4fc63fe16771bef820147f3d31ff8400825c4104a0b1d0f898d8fc179617cb0415830ac17661fb30b39825cc1b66080b0fc58792c2cd615eb05b98322c12561ff30bc58b1ac11e23abf0b92828942c0a1ff904bb82ddc2b8a25bf05808579418c233bf06ce87b242f021ff106a8834d415ee0843062182cb4132617e918b48fc643e860d610fac4cefe2e86162905ac82da4119217e892dfc2c7414521f6105b48356411b217e90ba1833241b393abf8400825c4104a373f04bb8b2fe131217b10fd887e4410a21ff105f882c041482339e9b9fc2004104a0b1d1f1a8f1142fb229ef05804b4fe411e15e1129fc224417361f9b062d8306c12361f1b1a8f4d8fe10020b1d0b8e892a451523daf05808f13414423fdf04f287b941b3a24df057b4ff7e163a2ddf0b8e4df7e163a171d0b3b8f57c7dde3daf156f8b77e3f2a0a1506ce830b43bda0cdd19878247411ba098704f18246c51252adf858e85c7413ca1ee506ce8273c49bf1f3d05968cc3c554208dd053185c4c2f8e0827060d8246c5052235f84c3824727abf097105e5820ac1766167306d98202c3fe63ff9047888aac7f3d265f85e882c0274bf0b0319e88a84418361787158887f6c1076091b058d8271c184e3c889fcfc7d3c5f3f0c2d0ef689e7e3bc6091d13108a24a673f0825058e87da42ed21fd904e4827942bba0d3498cfc25c43e261fff0b5687ab4135a1771062b85dd47f3216f7130f82f2c2f960bb30fd98202c1a56166b04958a47c4e3f0b9b0fcd8316c1836091b0f8d85e1c6a3f162704138771c7911291f8448832441ac20861065a8a5041469261f9f778dbbc1b6617b31e2682ecc3f660a210f1582cac2b9e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed50f4d829ec110e09610f329b6a6168a0b6ca6d4c209c2e2575a984b88209417fe1fff059a821d4789a75891b308923c1796082b05d9859cc10161ff304788dffc131243290bfc828143d6667290b7f8355c105e096f0f77878845d7215c5040d8786cd6620c1b048d82e6c14f608870b438249c3e221e65064483514123a1e1d04a982cb45f816729b1949aca45d721fcf1fcf5aca610360c1b0b638cf044d7163298fff944a2865308010fff85ec43f6216d10428831443f220b010fc087acc9c5241293d14944a612ae2f9f0b4b504a6bc520b050fa7578a6120a17050bd7538a617fe1fff06ab820bc150a7a2985ff9c8a43f9e3f9f04175c8a65d72081b050d8786c1a36171b060d8586c12360b1b0f8d829ec2d8e17c7047d85c1c158e09270f038291cb79233c11ad48a68411460ca313fc8a5bc40e22656ade4c2ffc12de1eef0b5f8778c3cc62d56a1e4c2ffc3ffe1ed52ce485bfc2f26095704d985dd41a723aceace4d22242ff21fa5063285a94f19274c93d649db24eb120a853e645db2617fe4e890bba85a143bed7ac985ff87ffca5920d57053a87e5aa5930bff0bba859d41a7d7cc985ff87ffc3e2e177504175d32617fe1fff063f85dd418ad78c98ef687ffc93127d49062b830fc10ea0b05054285a1419de15cf0b7b82884789a2aef0615830b412e631691f8c85e2c2bc227b30b575f526fc9251492ac482a1417fe76490417595261b660a7305d9859cc2d560aab14d95c526150a1ecea8a4c7ffceb126f890fcb5f92617fe16852744877dcec930c2d048e8c5a4661e3f190b438361c554216e10af08306c16361f7b050382c1c198e15c71ad48f9bc1145444984b8820941b66087305d9831cc3be60a0b04788262410a20db0b7c4c2ffceb120d3f0582823bcaba20aaf0af08224417360c5b060d87c6c2f0e16270ee38aa844ff208a2bac4c21d4978155898fff87e5c10ea0a850f8b92f049d11498985ff87ffce9120c5706ab95224ad124e88b744c7b54b9114e898fff85a141a2d56898fff96a24160a1696bd44c306c41915a898fff87b54aba20c970616824742d0e0c1b2e44c57ec3ff616d52a585d2263bc277d0aa44c7ffc150a1f16a244c5e047b520bf2ac44c5a1ceee20d86a444c2ffc3ffe435122588315c1aae1f9704d982fb414ea7309041287ffc7bde0d1704029b8242d2d73098fff9c8243d4a3661061c8325c9c120c1b040d87d6c7bde0d172ae8972c2b2130b1d06d9879cc176609730f4582dac788a22db06ce5b826185a279ea704c5a1cbe617609840082c741b66166b1bb482c02b4131651053082324425172098fff93024c4133def068b5082610022c6b05808579414a94c09860087ffc3daa41f1044482f143f8a15c5064b85a5caba21f1721f88306c2bb615fb0ffd85e1c2daa0bb514d08d6242b6a0ac304e38246c3fb65b110af450fc618021ed50b638d6243f0e084705238586c12361f1b040382fec2e3616d50ada987c6112a0d80a0f8c30043ffe71713fb887c5c144246b1060d829ec3e8e16c70f3283514128a70f10ae187b0c192e095324e88789c124e16970b0d8246c11b61e1b06c085f849da170f18b8e8228c3e4617dd17675fdc6b6e21e65053d825eceee30c1b058d85e1c2c4e15c7186456dc61a8a09453ab88306c3e8e16c729d887b0c11461f230b018bb3aeae31ed50afd87fec2c4e16d504a987b0c41920bb4b8b8c7ffc83621f172a388306c2f0e162714d08be243d8e09c70ae38586c12360b1b063d87f6c12f60d870af4877a43cca1e1d0ae98f5bc2e895471860082f6c10f60a7b0b4385b1c3cca1e1d0ae985d148b6253b10f618228c3e467db114d082e642fc21f870b748586c3d8208070bda54ec612a6358921d8c82a4124d7db1845187c8c2ffa160305cc85ba455023a6ea2d8c7f842b8608a30f918a6843d321f871cb789b3a83631ed5051091ac4dd630c1b2758c29ec110e16871d5759ac616e63b02a358c7ffc3daa081b0fad857ec3ff616d52a588325c93a25cb18b4b9b2c618020d81106493b42a9631fe13258c570c176944b1bb68914c413661775069c877b4fe6150b184e189b3ac1630b2d2058de00412397f31bc0097cc6185a091cb798c5c742bb61ebb0bdd87ce42df209f905be821a2d6630c010f6a8360410360c1b0f4d829ec43de0960b698c216c64120b1b04bd8361c4d5d453185ff831fc1a7e16750ef082fb4bc62166518808f30411215e318b8e87b54d862366104489df4417360bc50fe28306c2bf61ffb0663988c62daa0bb50ada879f417856c3185ff87b54c7a277d1051c820e41b5e6031060d87a6c173609610b88580c617fe1f5b0b449a844116275d10efb5df463daa0891191482e6c62d20c1b0afd87fece7a316d50fc6856d2c7a30bff0f5282f142b8a4b5106d79d7463dde55d1851092742cba30a2124e887bbc185a08b11f8c527464f6671d18f4582e2c1766167306d98202c3fe62eaaa768c5cc42d1176d1841282ffc81a20d3f0b3a8778417da1eb32a6887a946cc216050ffc877dc3dde0cad0f188fc62a9a3082505ff92d445b9e08910b0282014105e1eef24888b44281a3082504d985dd41a723f993da885814b6a23a5f0f675ed4619ee5b518ef08b73c4a7d4b5185ff834fc3bee167514f050d4617fe1fff059a821d4eb420c7f06ab97e44134a166518808589c3c4e0927060d8586c12361e5b05ed8236c3bb617070f0d8581ca8a20c010b8e82ffcff221df725e0820bcf6221ded061e85ba45c22249320285514618020bff3fc8877dc9782082f1088857a43bda38932028d88442d117f9185168f80abf230c2d3ac85be463bd215e905e48aa02af230a7b0b3d8306c2c36081b04cd8f11a9723162704938306c12360bdb0f0d88442bb231e65060d829ea9b230a2d0efb5d646b8221ded2cc8596462e3a1fdd0bee8774ab323082505ff9c444d6220aa505e285c243f8a15c506d787bbc8e22082f25e087fe42fb20c290efb8b3bc2ce232ef0f2d8256c1ab62c6b060d8586c1236) (ReplayFast.packedGroup 6 0x1fff317c8570414420c211635836cc10e60bb3063987a2c1496084b29c2828b43dee17770afb877dc1a2e0a770fbb91a12a70b7d852ac29761414ed7d858fbb976162d0a3deeb6c2c31fc18ae32390b7b556163ffe7985274498822f30b0bff3b429461414fe32390f7b5461617fe5e85064f8eed43bed5e85991c85ddc2bee4684bb42c2ffc176e32390fab51a16185a323925429e00453ed4a85841282c14110a0b7706bb87d24108a0d69061489da43fd20c430b8c5121610020971041282c7417fe17ff0fff93fe4d40a1e2f04078259c165e08970f97822bc125e1f89069c826cc10ea3c4d307c82f2c10560c2b05d9859cc12e6080b0545834ac2cd61ff30bc58dcfcdcf22eab3ac487a242f621fb10f688782414120b0105c085da419520bbd04de85ad2d40b082505ff85ffc3ffe1fd9317c82b9c126e168f0bcf85cfc147e0c1f0b1f824fc3f2e0d3f0fc4834e4136643f906d29dbe2fff30a6104648f5a411d14ff9841285ffcb7f21fd9317c9eb242c7d5bf985ff85ffc3ffe0b2f044b85dd43e5d43f9aefc8259cbef15df9841282ffc2ffe1fff0fec98be415ce168f0bcf85cfc147e0c1f0b1f824fc3f2e0d3f297c9cbe4cdf208eebb7cc3024df7244b0b37cc2c14b5f27af98ae287992b5f30a7b0f3d9200412f572f9b8e888ecaa5f36a79067b58be610020b1d043a8f134c1f20bcb061582ecc12e6166b0bc5963e645b61f69047483674119227c0b07cc2004680a34a8bfbcc778c63655f7985ff85ffc3ffe1e2f040782cbc112e1f2f0457824bc2e5e08751e269b9e455de0bcb0415830ac1766167304b98202c2cd61ff30bc58baac6e7e162f051782c143bc60c2d04e28c6cadcf36a790f3b539e66f7a0c431d41559e6181243c8b33cc26246c21467992e08206c11125d90b53cc28b464714a7999e09c9e62e3a1ed51110589e6f0020c2d068e5f1e614162d53363cc202c14160bb3063987a2c12d6373ebc3cc20943d1215d10bd8521e63be61ff305d9859cc1b66166b05c58dcfadf7371d9385c53ee61802081b1bdc9d1a2cf73171d0656824742d0e1e8704c38361c1836161b048d82c6c2f0e0cc70b138231c104e28930ae38aa842e265eb905918a5bc2cfa1ec3046e9fae63f460952af5cc5c743daa3ca0a75cc2ffc3ffe72b904ab8355cf5731ded3c9c56ae6123a3d11053852ae6ba720c00b95cc9704d472081b05448306c2d0e0cad048e532e617fe1fff1880826cc124e0d570efb8246c3c3625c0b85cdff64fa720bc50544857149e72533912e053ce618021fff0fcb8325c2d2e08753cec87c5c1a420d81299cc28b410363129048e5f4e63bda6d38ae9cc34841b016d3986008dd241836081b0fad824c4cbb179398656902c2b27308010fff87b5415361e5b053d8221c14e21e650bc88574c2d420b6d0fc087d4416023afd054b5a8e617fe1ed512e08206c14361e1b060d8586c12361e9b05cd829ec2d8e3749046d8249c19121f090f8882584431e33c10b7f5ff6617fe1fff0afb877dc1a2e0cf7043a9aca45d72167736ec98f645f3e0b76a9ecc25843e2163d9bcec825dc2bc21ded21345b766178a15c504bb9e76416ed65d99bdc85a228bb31ed527585e766104a17d906148b3bc65dd71d985ff87ffc156275a927cc9ce642ff21fa50b5290564127e1f97069f9a5643bda0c012c3493d643c42174105a09d1a43d9e1689060d8236c15b616c70b0d82c6c3f0e1e270b5d82c1411de49d10557857642c2627f8a7acdf26418021ed5054d87a6c17360d3b043d85b1c3e22096106c087a843c36171b057485c1412361f1b04518328c124e0a4715065a5662bc20aaf38a495744160a08eea0acc2ffc3ffe0bed2b2c85bfccd320956ab2cc2ffc3ffe4a590ef08355cad125488a52cd8964b0b25868a92cc306c15356259860087b5416821f410b448236c15b6161b058d877ec180e3b08ac2cc30043daa0d81050d8786c2c36091b046d8201c17f65368a7ccc2ffc3ffe310104d985bfc1aae0d3f05f687784d9d17399b7b4877b4104a1fff2f4c87a946cc20d39061c824e42c0a1f97064b957442d2e51993c4c975a2a3330c0106a082684f5120a9aaf4cc7ffca232469904ab824fccd331de1340c51a661802529906a092a62d5331f390b7c52a663daa6eb11af454a663ffe5c99213487e5af9330c1b3a3457266104a1fff268c902643e2e1605344c9e26618360a9b06d05a2663ffe5d69374485a5c93a20c96a04cd61a4ee321e1d0b438306ccdd177198f6a96da43daa1e9b05cd829ec2d8e1f110f32825843f3215d3367487c8c3d860952a68cd6224123a45190f0e59466148e2f88a28cc7b54cdd20c1b053d8221c691e1e64a88cc20943ffe088905e287f142b8a68192c0c87e5c2d2e0c970402957443e2e58890f0e99ba418360a9b0b6383004d9d20aa104a987d043da641e914d08328ab0336be9240c5a066f5d2093ea40cd0fa411de0aaf2ae887b3c5d727f69040d8786c1836091b0b4385b1c124e36e90f0e5afa6104a08050b0287d3cd6522eb8a1f4c3004d9d2095333748306c153616870b6385f1c3c3a1ed306519fda43d421f411e44907a63daa1f8704238586c1236080705fd8ec22cdd30c010f6a90ba2f5d3171d05c185e0c67820bb50b638306c3ff542e9840d857ec3ff650e8b674c30043daa1e2704938349c2c36091b058d8201c3c3617fb2874c36042daa1f410ada5fda65d72248114d05bda617fe1fff0b7f8355c1a7e0bed0ef09b5a2b6d30c1b0fad857ec3ff65369b9e885a22c6d30b1b0b5d50da61766166b06ce575a63eb63896b6b4c209417fe69690f528d9841072160532e8836bad2d308250b8e82ffc3daa60690f778201484d20bc50fe2836bcaba2082f175c8286c3c36161b048d8201c158e0bfb3118509a6b0d20b2d369887c448f52746986008206c3eb60d8105a085a22b0d30c01048e8fc642d0e0b411b84581a62b8a77a90596824742d0e0c1b35d45dea6da621f1135d491ea61836168739d487872d753081b0fad9b2c2e753))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69f584009c3d417660db3040582c04c5ea1ff30b3982e2c10561f6914ca829543c521e6f0f7285bbc3c0a6565055f58bd61002097104129389411e21661052282624113217b10b25829043f66098b0fb45c3d63de61df3052582f2c2caa0a550bea87b94ffaa0898abbac25c4163a1f1306c28260cdb296b758400825c4104a0b1d0f8982ef43c827e4505808367458820db30bd9821cc1506098305d987ecc18e61df305258772c14160b153c3c823c42cc26b44ab3ac2c743e261fff0f4e8324c152609ff05ab95ad4c8ea0bb30f458a6541ade08853c00830b4af2964758400836cc10160b0124da90ed43ed229951f1a820a43c520d6f05d7827bc3c0a15c305f0827142bb208bb060d829ec3e8e16c731dadc3c43cc943b585c585e2c2ce609730ff9830ac5d560a5504f787b94160a65650f5f526d6100209710412859043c821f6905c5859cc3fe64e25269a55ad62bca08c92d04823a43d7e1e8b05c582ecc2ce60db3040587fcc5d5609ef058299592e96b0b1d0f89938d42d3a1e9d064982a4c2f6e09ff059f821d49e6a24a91a3788da417954f358400825c4104a55350b2a82f2c10560c2b05d9859cc12e60db3040587fcc2f1677450580534d611e209890bd8554d6100216150580836cc17661e8b05e58a6543caa0d6f0f72822143d7e1ded3058538d610020b1d312a94f54afaa1e8b04c582e2c2f160bb30fd9859cc12e60db304f98592c3fe60c2b3bea821d4c1f21e551254831242c921ee53fea85c64106a0b18bfeac20941a4a0845052297652efab0a8f38aa55f5610020b1d0fb4823a4532a22db05248232485a953d58400825c4104a0b1d06b282d942eca15ef062f82e7c14aa087505e585f2c10560bb30fd9859cc10160d2b049587fccb5aa08f10b3082624146a1ff10fd856b5612e208250f4485ec414121e09065a50b5610020825058e87c4ce2aa0875317c8f6bc150616830f418260c2d2608933aaa8790416020db3043982ecc18e61ef30ef98292c1796086b0505879543dca43550b309ed1452814355841285ffc82aa08990522879b2eaab08010b2a82f2c17660db3069582c0410820ab4b8aac207c3c7e0c3f35025055610020b1d0f8982ef43c820b013f22836cc1b3a0bb3054187a0c3c7e1e2b043a878d2c4ab080104b882c7412020d010b4887a442d6e1e3705d8821d43be61ff305d9859cc2cd60b8b041587da445b6165505de83672ef2b0c150b2a55e5617da091cb3cac209413160b8b0fd9859cc13e6164b0ff9822641a4a08452ecac5d443f616d95840099114d18a41e527b2828042bca0c2105308232414aa08e9040a87a2c13160b8b05d987ecc2ce6080b0f258572c145615eb0ff582dcc12560c6b0fb587fcc2f0217913a4a830b4b229749585ff968243f220a513b8a82ab4171e161f0b2f85efc18fe0c3f053787cfc13da088530585dc5612e20825058e87c4c15aa4de5047882c543d120bbd0f5e856f42f620a090f048582411b23d690592859142c660992ac8ac3004104a0b1d0fff87b54a58a40e5350282b549bca0b1504f682ef43d7a091d0b4387a1c130e0d87060d8586c12360b1b040d857ec3ff617870b138266c1ab6085b0ae39ef941302178f0b2785c5c14ee16d50b42856d4b5720d6105f082cc4181e23290b075ef963ffe4be52a1282e5a97cb0bff25e2977943dee15f72ee2877dabbcb0d310b42829c29bcb0971058e87c4c2ffe1e1525a28367418860bdd049a87fc43ea61e6ca0f2c2004104a166b0f35825acfc8a0bb30fd9831cc3f0217c10ef987a2c14960acb042587da47c6a1e41052087fa414aa16550f7282f542faa0899069285ec4df4a40e53b129a81281cb0bff0fff82e3c2cbe6d84a7b2c2ffc8aca0aad05c78587c2cbe17bf063f830fce6cb0c2d04f6824742d0e0d87060d82c6c2f0e16270ae397712cacb0bed305851596c4ca6a453b3285704bb0a5164b8b2cc5a4732151658fff829dc3eee0d170fab833dc185a5264bb32c2c743caa165504f283674ec120bbd05d987a2c3ed15265a4328e102c4cb5fa50ae082884185a52c52ec287bdc14ee1f770fab959e2f0cb3ae906b482e8c4ed148658b438361c18360b1b040d8216c50815fa5bbd29a812df4b0cad059682bdaef4b080136e287a2c17160bb30b39836cc10160ccb0ff982c043f020c2d0400825c4104a0b1d3b1282ac4e5f24e250478826242f621fb10b68859042f220c510428829542dca09e506ce87cf4b24a5aa4bd52dc76487915aa5860085c7413da091d0b4387a1c130e0d8705c38306c2c36091b058d87c6c10360b070bc38589c1a0e169b042d8571c1af65525369295c9411ca0ae506a655c96f64a792504d090f22f64b0c010b8e82ffc172215b705db82cdc2e1a08dd0fee8be22da4b1faf1c6c8781416dd552586d685eb41a1a08bebc92dc764508159258fff85c5c13da091d0f438361c2c360b1b04cd8216ca8494e2595dc82092ec4b1fff04f6824742d0e1e8706c38306c2c360b1b040d87fec160e099b042d9e094978a17172a12c7b5412c21de10f885e096180208250b8e87ffc11ca0ce5057282e5c3eee15b504a683534e98a0be105b185b443c520caf0462823e2978b0c01256283602a78b0bff0fff829fc64720a56aee2caa845f116dc58400825c4104a0b1d116d87da41b3a162905de834a414aa0b0105ea85f541b66087305d9831cc14960a0b042587fa411320a453562c302411e14ac58fff9da14122d52c585ff87ffc161e17ef064f8265c64721776ba62c30042e3a08e5057287dbc16620d4cb462c2004163a0bcb061582ecc12e60db30b3585e2c58d658f8bba2c7da4148217b123a2c7a24b6897b458ba889de2b68b098904785ad16148a0898a5a2c2c7418420a6104648295411d21e150f458262c1b3a0bb30fd98310c14560b73049587dac17ba0ad50bc082fd412697e458400859ac16d60bb304b987a2c3ce62c6b05808232411d16a45840082c7414421e550b2a82794ec120bb30f4587da4177a1e4115175911617fe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xafd06ce598f61002166b04b582dac17660c7304b9877cc14161e7338b697f32b87b16873ad68261a987b543d381e5d0f62bd60992aa1ec20042cd64b5d05d98590417960a54a41ec5e1cf7b9703d8b35879ac16d60bb30fd9825cc3d160bcb0ee5879cc788a0b1521045ef762c4e2f88adeec254c876208dca5eec59ac12d60bb30639877cc1416716d26365b776165a1e633058834742e26096d0be38306c618169dd859c835e293bb0d810f5094964103561dd9bff9e5b283bb0a6d04045fb763daa0960af6ec2c74115609ab0b35836743eea7b5ca36ec5984f5bb082504c483144e9b94add8b8e82e6c18b60c1b0f8d96372f9bb080104b8829842cc23300ba6ec29b43f62080905f987ecc1a1558dd8bc38589c3b8e3f28b86ec792c12960bb30fd9877cc18166f5db8b687ec29ebb08c9053082c62aebb0d33101059d761156535d06555ed76163a0cbd055e8263296bb166b04b594d7617660c730ef98282ce2da17b0b6aec25c4163a1f1305ff85ffc3ffe545d0b7a877d413ea0bb10ef982fcc2fe60bb30fd9831cc10160a2b04d5859ac2bd6092b0f95823c41b3a0cbd055e8363411da0ced063a82b5413261753061a5517610020825058e87c4c17fe17ff0fff952742f620bb13c3c822943c4a0d250f929c5b43ca216510f7a857d410160c0b05058582c3c160bb30fd9831cc2ce60973044587a2c3c56172b067585fac11e616f304a5836ac10e6096b0b1582fac16020d9d068a832f4117a16bd06c6825042bfa096904e49d27413261f6d063a82b5415c20c350f0c82d62e93b0a4304695527610020971058e87c4c3be60bf305d987ecc1b661f730405826ac2cd615eb0f55823c41b3a0cbd0b5e82af41b1a090906768250413260b010636859443bca0c0cb68ec200412e20b1d0f89917b4197a6c1d0ef982fcc17661fb306d98202c2e1609ab0b35857ac3d56716d0478836742dba0add0bfa985b418da0b0104c9828cc18660d09062085a32d83b0801041282c743e260bff0bd882ec43e4a716d0b288202c18160a0b0f0582ecc3f660c7304b987a2c2d560ceb06d5821cc12d60beb0580836742dba1edd056e85fd418da0993061985a3413fa1e4104b4517b610020825058e82ffc99da17b105d887c94e2da165104058302c14160bb30fd9831cc3d160ceb06d5821cc12d6098d058082af43c820d9d0f6e825a413f94ced84b882c743e261df305f982ecc3f66080b04d5859ac2bd61eab0478826343d1a0abd067683674132616dd056e831b42fe95b6d840d9adb618361ded0b4382472a6db1fc10ee082c0286db16852eb65f5b63e423d48aeb6c32b456716d6d8493994629adb097138b687ec42f6208513cb6c274411e1596d98249c5b2d2db1dd10f1487de2e2db097123a282092c2db1651040687aac3f660bf327e69d9b612e208250b2887ec4101a1e891c5385aaa94db0a8536d69aca45d7233f8a136c20041b66080b0580931b612e24e250fd88214411e1446d844882e6c10b60c1b058d8589c1b0e310114fb501b6182a7fad8be885a3411da4448a7d6c209417b2200eabd6c5ffca95a0ab6a3d6c328c2d8e09c70ee38306c12361f1b040d87f6c18b62eb91df05b6b62d8e09c73ad6c306c1236081b0bc387f6c5d722b10b4d6c2ffc3ffe0da70bba8305ac35b17ff0fff8779c156e084f06af8595c135e0aef0554827143bf217bb0fdd8306c2c360bdb050d9f2b65d7215e8ae56c30042e3a1e4904a487ba2a95b0c0105c882cdc3b9a174cac56c20942ffe0b730b25824ac18d617811887834d42ca216450f365dcb610020825058e87c4c148a552d054c8326417b209830ff487e2c10960bb30639877cc10e6712caa96c20041496164b05d987ecc1b660bf33896d3f341601512d8fc8912249f99412d84b89a8b411e21fb3040585f2c1766462cb316c21843e21462d8f15821542e6a1634b516c200412e21f130bd98302c2c96092b058087c642bca0d85069a85ab411e1442d8bf483362f05b08250b35825ac17660c730ef98282c3f621e891da057f363f626fcd8b2882c029f9b667904125df3610020b1d04058282c17660c730f45821cc12d61f69116d94732879b089104168e502bb9b787904785b736110a0b050bd75d73610020b1d0ef987fcc1766167306d9859ac171658f8a8e6c9f041b3961cd84168afe2839b16953d6698b342e6e0d8f050f8297c3f7e097f36ca5eb363d0a0bd7048782fbc2e3e1e9f36ca58b3610020971058e9d2d4166a434d0480834042d221e910b5b87adc2f6e0bb10ef987fcc176616730b3582e2c10561f6914ca88b6c13ae0d9d049482ef42bae0a550f0287b94caca0d36a1a6c2004163a5c8d06b282d942eca099d0af78317c16be175f0b6f87804193a0a5505e585f2c3f96082b061582ecc3f660c730b39825cc10160a8b0fc58792c15d615eb0b25824ac13961ff30bc587da411d229950437981342c321e190ff4824d44f66086d21465813612e2082505ff94e34ad1a1661048c823c43d12698d0bd88230c141209d10b049da32a71b0971041287c4c14860d1904c99a63411e209890fd8831443f3e088532b25a63612e208250f8987a243d8a17b106528274414121fd33b46c7d641951568d84b8820941132093506928291410da17b1047882744851b176f0f02989e2b91b080104b882c74acea550d0624859243c1e098f0b0082a7411d21e8b04c582e2c2f160bb30fd9859cc12e6080b0ae58592c3fe60c2b3686823c4f0f20b150b2a8295417aa17d50f8c5b436104a1661052282c62aa1b0971058e87c4caeea560d3d0682984119208e904c587ecc2c961f19058c82a0c130a6d94ab06c7c4c3d260bbf36ca5e836100209710f8992fd4130a0d1f05b887dc4d18a6a452ffa8295413ca1ee505ea85f54e1ea679505d987da41b66080b0b3582c041a522640affaddfd43ed222db35ba5dfd63d16098b05d987eccec12164b06218db0297eb0801058e87c4cdb2a0c83054182274d3ea6b750fb487a2c17660db30405926d41601) (ReplayFast.packedGroup 6 0x1fff05bf85dfc3efe08ff0af38779c196e0ab70fc78787c12be15bf0b2b83624b4256613a9b6820028c2717870b139478ab42717ff3109929b4179d72138bff96c0c17bd6213860085ffc2cd27d230fc09e68c2b8216210490835043e8270430ba082d0413ee0bdf20f1822342ffe0c0933f1858fca7c60ccd23f159f8e3fda4abca3f1c2cd410ea17ff29f187b34e5c60cbea9f1dd6249c7a166b0f35825ac16d64b5d05d987ecc18e609730ef9857cc14161e731755828c2a3c70ca335be8228a83c71ed50be387f1c104e0c1b0b0d8246c2f0e162704cd87e6c138e5bfd0f885cb8e2ffe5fa3256e87c4410c26f6306519138c2cde54e384428798c2e2544e384009c3f45fa64e3d0b3582dac1766097306b9879ccbec73b0305805bd8e2e3a16c70f638306c2c360a3b045d82c1c2f0e0d4706638589c2cb60b3b06838791cf4c665630fbe8954c3c2565638b8e85b8c13c60953046e8218c12860b4517a185a94110a4fb90aec82344109a0c190b8682cf418b17a638b8e85ffc16866b7d2ad18a5bc3c66167d04a98237419ba26430442859bc5c064e3d0b35825ac16d60bb30639825cc1ae60a0b0f398ffb2bf471ed539d18306c97461ec70ee38586c3e36099b062d94f62974743a304515ce8e3daa1e9b05cd94f6287470b070bc38331c2c4e27f914b79568e3e9a1e1306998f55af34708250bff9da0c181216e12d9182cbcc70608910b1f87f64f9ba0ca3045182e6c2f361f9b0fc182d0c1836161b048d85e1c198e162704638209ca24627f92f5c826bc52de472305589428c1442738305ef5428e2ffe578305ef821d4b84669c32d11823242bca772d209651c8e2ffe3bb504fb56c8e3bc249bcb591c2004b21277cd3ae682c04e2da3a10be91c300482462c6f04515348e2e3a0d7d054a5548e2bd61deb05d9831cc3d16087304b59c48e9c7a373ea891c20942ffe5e22a091c300458de6622af11c5fe42c0a70431fcc827daac471e7d054a5988e1946454336119720ab44708010bff82f7c10ea4e3534e1938f43ec224c0ae11c33343c256c238bff87b549b8609f712e08206c14361e1b068d85c6cf8fa0c1b0b0d8246c16361f1b0f4d82e6c2e0e0ac704938781c148e093113fc9adf452de09610f88832243e9a08cd0fe6833d29b870ab132a199d0c2bc20c89044482c24a98569c384b885ffc97824e3d0b35879ac12d60bb30fd9831cc3be6094b05058c2acef06716d0478859bc15de6dcd0fd885fc417e27add0ef18244c3cc60cbeaa61c30041b024fb9050d8346c1836161b058d82a6c2e0e0ac70f0387a8452de1f4d046682f3419e967438f6a9d50c7f72081b0f0d85c6c1836091b0f8d87a6c17360927052392ff43e217543a4ee83002aa8717ff37c15950ea2860c00a2a1c30042e3a1e7d2e419910cc2865143be3e83602c2876c4304aa8fee410360a1b0f0d85c6c1836161b048d87c6c3e8e17c705638249c148e27f935be9f10e52de5eb90f095b10e152a1f7b060d82a6c3d41644384508970414367c7d0b0d823ec15297043841285ffc2ff2160504fb97e0ed65225c0b7c1c33343d9a38b8bbc1ccca410495783b1c18228cb9061f152afe85b84179a5382b9c1c58b4bd055383a2c182242c70716c70f638771c1836161b0f8d8206c13360c5b1e235160e2e3a1ed50bcd87e6c2c36091b0bbd87bec3eaa163d0ff257a0e180263fd2afe83602ed074add04488debc194608a30b709720ad50708250fa48211413715283840082c74199208c91a105720e18021ed506c08206c3c36171b060d8246c3e361e9b05cd8249c148e4bfd06485020e2ffe177f19e087e242b8e1dc7058d87c6c1b0e0c5b21e656c0e2e3a17ff0fff85c0cb2060d5d06c1856dc2efe095719e087e24194216c7060d8206c63ed59038bff87ffcd0066ffd0feb82c3c123e09970fc48328418021ed5041698ff41b021f15046a85bec3df609fb0b0d8246c3e36099b0fcd8271c18760c9104488328c12c20cc10bcc827a2d00717ff0fff85e3c3b7e0a570fc48328496fa3c0eb7fec5ffc3ffe79fd055b8213c2cae0d89253656ff6194608a325fedadf412c173fd846a8dea4180163fd840d85c6c18361f1b057d85b1c148e5f7caafec5b843e2a3c1904485e7f61802171d0fff99bf43c9209490b8b87e24194209e90fed8246c3f36098721e659bf619e20b890f6a9e3f48afa081b0f0d8306c123608870b4385b1c124e0ca32c7e820b41a3a1ed305b65e3f696fa7f7cac7ec34b41a3a2f99048e5c3f61002097104288294466017f7d84168a7dabefb0ca315fc8228a9efb080106d98332c49920b00a3bec3474123a1ed32bae5adf66e52171ca5bec5a1c130e0d87060d8246c163617870f7d8571c194661cd0451595f6754216caa2bec30042e420d80acbec2ecc18e61df30505935b2a2fb0d2d068e8a8a412397e7d8bd890cf44cbd6e7d8400859ac12d60b6b25ae82ecc18e6097305e8877cc14161e73219e82c0284fb1ed104785f1f610361e1b0b8d8306c12361f1b0b639b5b288fb1f4b046582ecc3f66080b05f99bd72a0fb0c010bd087e843e217fbd8af182372bf7b16c704e38306c1236162704139790412a57bbd8412829148db96bbd8412859ac12d60b6b32de82ecc18e6097304c4877cc14161e73259e596f612e2096b25ae831cc2ba22848a4dec973cb57a0890a8dedcd943f2d61bd8b3495222837b0a610bc0835cc16e60bb30fd98202c17e6433ca35ec2ecc3be67878ad5ec2e6c1836483ca55ec30043e8266e93674907a4183616c717c45b2f61416256f047a5d2f6e6ca0936aa5ec3024f54964bd85ff85ffc3ffe1f7f069c8595a917b0bff0fff8253c1a721716a05ec2ffc3ffe0da7069c8305a9e7b0be132585dcf65d722840ab9ec241c1a0e0c1b0b0d8589c3d0e413ca59ec2004867a2611058058cf65d722cc8a19ec25c49f9a5dccae9ec25cc2bca34c0a69ec27943dca26872f6e87dd417667b5d0ef9836ac4c221fb306059c5b2827b1dcd068e8247412da2898a71ec2c7419fa))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91b0f8d85a1c124e171b2c7e8fee42d7e330f3505877641072622b0fb4828a41b5d712b8b8e9e8ac2e260b1304318298c3dc615e32dee5d8aef45654e2ab15c23e42c4a1f68a315da60411b97a2b8be38209c1836091b04c3945f2a4570c0936c9588ae17fe1dd9051c820e411d21f690f97836bc2c525282a215ca7dc2d0e0c1b040d8fee4fa65702b85ff85a5414425f4b0eec87e9414720839069c857fc3bfe1db70f278227c19be0c7f057f85bfc3e5e0daf2ae5952f411fa4e3d06169e02aab970bff066687b342d7e29f70b438261c1836091b0b138209cad9608fd058985c4c2dc63d56ab65d6424d8f25ef30400825c4104a0b013f228579414c208c91b9f87a2c13160bb30fd982d2c19960b730bc087ac43f220a51047896f24167216c50614835e2be970bff33a58313c3c9e0d4f35a559d2e9696664aa3a5c21d4ef297b4b841287f64d1896b4b86169392a96970c2d31a55cd2e1b6646bd36c958d2e82964e4b0b8e85a8c3d464d4b8ef6824742d0e0c1b058382d3462d217090584961a2e297082728a5c246c130e29f6a0a5ccf04fc9715c7058d8361c53ed4e4bb5599d92e5542564bb5b685e1acc970bff0aff877fc3b6e089f066f831fc15fe16ff06169362c11fa54bd0f6685afc53ee16870f438306c2c36081b050382c1c2f0e16270b939be2aff1715ed0ee285ccadf170c0106c0830042e3a1ded0b7087cc488da58690fa082a943f8a265704a9821f412da6591046e5362e8516658b3a855562e18c2512cb2c5c2ffc3d9a16bf14fb85a1c130e0d87060d8246c1636081b058385e1c1a8e162704138216cb0e654e30f77825bca516487327b954a2e159216c913b450a2e10020bff22859d42c3d9a16bf14fb85a1c130e0c1b048d8206c104e58732a7187bbc12de0ac924f98f2cc16024a7306d9821cc17660c730ef987a2c141627b338b6836bc136216d10ef685784178a3f18ba85d52f4f0164e3cb285dc5b4f465450b85ff9a42ce41616beb485c20943d9a6a0b04b485da43e4a4e3d0b35825ac16d60bb30639825cc3be60a0b0f399e8cad4171e8b2cb6978cae4170bff3df99e02c9c7a17690f4582e2c1766167306d98202c3fe66ff2bc05c2ffc2cd6096b05b582ecc18e609730ef98282c3ce66ff394fb8baac130e1eef048d8209cb0e57bf385ff8a7dc130e091b04139538cb0e6096f0f779d7cce9e60b9537795d7ce10020a5124f985da43d160bb306d99fbca93e70801271e82dac12e61e733f79c2c04bde71f811ef45bbce100209713a79938f42cd6096b05b59514c17660c7304b98774413a20d730505879cc16022e6904785d3ce100209710bb487a2c17160bb30b39836cc10161ff338b691a4c13620d710ee88f9a29ee70bff0414824a43c520c2906d790dccbae60d3f2432827b417c266e8a1b9c27942bca2768aeb9c3004163a171d31398be04102a4a733b3982ecc2cd60d9d066e8360411ba1ee104f1911b43efa0b412ad15d9ce104a1df30f4587d2c11d21f2504929c9ca94e70c09387e5c9ce136209790b5c589ce18020afd271e89da42cd60a5105d9836041ae61ee1331685e02b0e70b050ef182c4a90e70801060082094179617cb0415830ac17661fb30b39825cc1b66080b05a5859ac11961ff30bc59c5b49c7a08e90bb482494eb660a5118a65d6ce2d7209b104bc85ce28b670ca323be8228ab3670875060a8215293671ee50bfa5c6ce145a0d16a8d9c7ffc3ea20a97060492a4abd67171d0f6a858f42fc976b384b69b77461820a89060d8b19c3cc96ab3861699cca95671f090b385cace18362f22a959c25ac96ba0c7335295f2ce2d8e15c7060d82c6c1b0e517caa59c20042cd6096b05b582ecc18e609730f458292c10961e7304b4830a43c521fe927ae82c02ae6708b1187759cce17124e52a399c5a1c130e0d87060d8246c163617870f7d8571cbef97d3394fb8261c12361efb39fe5d4ce104a1f130f6285b1413261fe9052185c62926716610b3682022a2670825066285de282670825052282022bc671e8b05c582ecc2ce60db3040587fccf4671fb106289864ad4670801058e836cc2cd651ccb119c290c1325423384128a6543e9208450f458fb141315543392dc826c2c8670b1d05ff83674450e16fcb419d474cae7a413d0b138789c1836161b05bd85b1c11f617071ccc8d6a42e1a57ad053187f8c64454bd3841287f64532a1f4904228f5a2fba777cd23495774e104a716d23498311483b955d3856485e02cba71ed506518228c3da6795305b69764c2c4d51d38b8e82cdcae7a413d0b138789c124e0c1b0b0d8246c2d8e170704238328c85a608dd051e82f942e1942d38b8a8278caf595cd384128288410ea75532da982cdceea61dd737a992d749c7a3c4d25e08abbc3d12082b145385ec2dea709d10ee894f8aeea70b050ef19e00451263303209e56d4e3dca7d53067e82bf49c7a246b0b0a998f2faa73c4d25e0879545fce4992baa9db9f4d2a60c15271e85952f2a70d1d1f6082472d2a70bcb041582ecc2ce60db3040587fcce2da6692b729d494c10014e53b9b28a7dcaca70d87058d8571c1946705304515a94e14166d12a529c7b54191253d8a929d38f415fa0b6b2e9e891aab8a71e8b05d99314e3f161e4b1f255514e2cd6096b05d9831cc3be60a0b38b6826c2e0a7168720298306c8c2540538b4387a1c130e0c1b0b0d8246c2f0e0cc70b138231c104e27f93e2152e4e3daa0d1d048e87b4c16da30c12ec9c306c110d6d9384b8836cc10e60bb30639877cc1416716d3720823c293270801041287a24dd2561938400825c4e2da08f13749c7ec49c4a6fccbb49c270c2d865bdcb349df9f41001469384b89c5b411e209d104d852a4e12e208250fa482114532a37bd0f458262cb2126c7905d987ecc11e21f8b0b2585984621d48938fa482114ce264d6d04058582c176616730f458292c18964312b389c77cc17e61ff305d987ecc2ce61f8b0b2582e2c8627171904b4830a43fd16d1384b89eef484fa663caa89c2ffc2ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eef066e85f74187a16270f138249c1a4e717b060d8586c12360b1b069d821ec14f608db0eed832ec158e1e1b049d8770ccd0e0a39041c9ca1aad0f435b06d759a1e17fe551b294382a94178a1e593943dd96c1b5d52878f329e5ec2e8a7c87860c82962b90f082523839221c17660d7304858ec0c7e020989062282022910f0b1d0bff87ffc15e60d2b0535859ac71fa0ce10f76836742b7a16b4a383c2004104a0b1d0f4482744136254530ef9836741766092906d98c1a29a0f1ea50fd2820e41a2617c7060d8331c2c4e08a72c888aedaa20f171d046e8220c2f0e0c1b0ba35b81e17fe625b34ed821b4183a096d211d87bbcd2760bff06049aaec12de64fb04d18298c141a58070fd299aec8cb60bd33c03c85042f8d580784b89401c11e2085132fd5401e2e3a0bff04058282c17660c730f45821cc12d6373f06d782f14a3f609e30b7187f8c8c5553fb8b8e82c1c2f0e162704538253411ba09530f3e85ccacbf7082504c4831149df609530b7187f14a3f72493060082d343e0e091b066d8a6a29df70b1d0b8e8589c3c4e0927060d8586c123617c70b838211c8cb608dd0ff187cf4169a16d12a2988fa4a86564fb858e85c7417fe5a7b04a98589c3c4e0927060d8586c123617c7046d8776c19760ac704239196c3c261fa50b5282d8c13c608dd0ee183374f2f60daf13d987a2c1766166b1c7e85d0c1b39797b8af085a242bb21f3106345c5ee12e20825042887ac414a208f113b48202c18160bb30fd987a2c1596562aad3dc5c742dc61fc50f0985f1c18361f5b0fbd82c1c2c4e08a711178924c2d121f4d0b709588ab0f7080b060582ecc3f661e8b056587da42ed21625055c835e29f770971041290eec11e23f010405878a417661df30f45826c43e4a1f68a1ddc2004104a17ff04c48311413621df305f987fcc17661fb30b39836cc1a560a6b0685820ac16021eed04048585418aa1dd5045a59aee3e260bff051c820e496b56abb860082214a9c61e630be387f1c104e0c1b0b0d8246c3eb61ebb0b1382eec3cf608b904a982f4c3f8a7f3b0f328784478dd7f3b84b8820943e260bff0fc2825143e5e1fd911d987a2c13160bb30fd98202c2bd60d0b0b259c5b411e209930b30924cc14861791054c85d2414f1693b867e938f42cd61e6b04b5835ac16d60bb30fd9831cc2ce609730ef98242c159609eb0505877ac2e961e7338b695f6a8477171d0582961cc3bc617c7060d87d6c2bb617bb05838589c114e09530458857147b9e16890fa6877e42dc215e10f3e821a2afb7080104b8820943e266b9b175585f1c1836162704a98302417a6521b04788264c11c60b390f229a5b416021f912b205a76e83b60827048d8261c853561db8582857e283b70bff2a71961cc12de1eef35cd9196c3f4a16a506d29396c9eb61e1304f185b8c12a6429b0b8e85a1c3d0e0c1b0b0d87d6c147608bb0bc38331c1a0e6a9b046e8770c2c2209110ef685a24149a5d5aa7adc218c12a615ed0b0e85a1c18366a9b0b089d1a296b70daf0f979548cc4664a92a1adc7d24185274f2aeadc30042e3a0bff0586824342f22163d3aa18774c2e821f270aec82c6c1b5e0c190f9d830a42cb2565aa72dd4a6c2c4d765b86149596e3e5e1f493a795196e2e3a0b130b898278c2dc60863053196f72c4b7081b050d8786c2e360c1b0b0d8246c3e3616870be385c1c194e092705239416ae0b71ecd2da95416e8536605b8b8e8307412da09530b7187f142e661e1305318283411ba1e7d04a65ae6e1002097105ff82bf49c7a166b0f35825ac16d60bb30fd9831cc12e61df304798282c3ce62eab0f66836542d7e54e304b797a6ea4360d7104e891a4c14a22769058085d8412815a9b8b669d54ad537088d3e4d8206ca5370c1b0b4390a6e3bda161cbe4dd7c6cffd55c9b8bbc823e416720a5113b45526e12e208250bd9821cc3f660c730f858282ce2da08f10662827441a115f1b860082ffc18121ded0b0e85a1c130e0d87060d8246c16361f5b04138216cb0e654e30f77825bca43624472a8dc200412e208612d0d87a2c13160b8b05d987ecc2ce60db3040582dcc3fe6716d04788214413623b030ee882c02b4370bff13d9836bc178a2c92a90dc200412e24e3d05ca859ac12d60b6b05d9831cc12e60d730505879cc11e208512a298774416020c612ae95ffae17fe0c092ce4877b4a7c64e3d0b0e92f74130e096f048d8209ca9c573eb8f5985c7417fe702b2575973ac199a59eb055185a8c3bfe083f069c99aaab3d70bff2b7587f7c2fbe0d3935a5587ae2e3a087d046e996442fba09530f1987c8aadd70bff2d7585bfc1a06456aad75df5ac88556aeb8ef0856d295d70bff06278793c1a9e088f069c972aab9d7171d05ff9e5ac2b8248eb055185a8c3bfe083f069c9eaaa91d70c2d05ff93dac8ad6442b0fef5fdae2e3a0afb0be3951aa9ed70bff2db587f7c2fbe0d3919878aa82b6d70bff3ab585bfcfad5736b841285b142ba208e106845f5aeac965d6b8b8e87ff43c0608dcbab5c34e4661e40833755515ae1a726baabcb5c2ffcc75608fd2435834e43fbe082d2215505ae10026a0b3dde9cd2cf4d60b010b2887794119241bcbd35c2c7417a20a293fd5529ae2e3a168704c38306c1236081b0bc387bec104e3fb92a35c235419aa17130589824f41afa08dca435c2ffcaf561fdf0f96910aa80d70ad305b65feaeda3a09690f6e9b5729f570b9b0b4389502af57171d35d582a8c2d4666ab041f5aeaed56617df20419a6ac7f7163abbc55834e4cb5642aaaed5d21e4f8f2433ca6d5c29ec3cca094539d1596ae9d5669ab1fdc9020cbd5569ab840d85c6c18361f1b0b638291c67826eaaaf55d12acdd573041355953aae2e3a0aa30b5199aaee55609213d55c340c3e5a1e1319d08209ae5570c01068187cb46d0542ab841f85f7cd6955cabb5598c104148e1f1b0b8d8fee48957082d19875e2ae17fe15ff0eff876dc113e0cdf063f82bfc2dfe1fdf0b8e82ffc3e5a442b0ffe8780c11ba178704238291c1836) (ReplayFast.packedGroup 6 0x1ebb0bdd85e1c2c4e08a705dd85c9c3cf65d77065c8798c167268373c7b8278c2dc608dd04a98590c8e6d78f78fff9cddc192e77770552857143ffe16973fbbc22e4185208790ba4825a2eeef1fff18d98351412a60bd32b998238c976e1696b9bbc2f1463660d4504a98270cbcad5d77841287c4c3ffe0a970f9c821143e9209692a59820a42d2e17390ef187be43d727e778fa285e8c16a60ca4a73bc7ffcd566714b0fd2858e48cb60897042b87b34a5657277841285c743ffe097535599592c3bb21fa5061c858e4192e08973aab8be7c10ae169706149aedc13c608dd38a585c4c13461663054b821143e921e5104b48ca2413716bb7a8a58a24a976f08250462830a416f163b78fff9b35cd5661dd90fd2830e42c720c97044b9a6dc2d9a6bbd271e5a6de104a1fff0bcb9cadc10ae44d738959e8ac152e1697058987d24118a0c290be882d8c12d23d29047c5cade159a416aa95bc7ffcf1ae0a97061687ffcd7ae1fb504ba9eb2414ea1797382d8215c110a1e63341b9ecdc55420c030f1185e1c183617c705939a19cbd2e473786a296f5af66f54e30be38209c1836091b06cd87d6c3d7617bb0b138229c3cf609872ef3820943ffe0953272b85b8c10da0c090fe29d6243cca5e570fc28251413860897064b96424d8f2716d1da085984ae6616970462830a44f661e8b04c582ecc3f660b4b06658342c167208090f58835e2d06f1ea505d28348c2c4609232a7185f1c3f8e0c1b0b0d8589c2e4e5bd704a985b8cbcad5bd784b68774ad7af0801041287ffc110a6b4b061c858e4192e08972c849b1e4e2da2f9f0b4b82314185227b30f458262c17661fb30fc582d2c19960b7306858592c16720d7904e88774476820b013e6e829143f2208c9188785e043faa4132b66bc7ffc3f6a09753d6496a6c2f2d44d786819d8aaf1af1fff065c9555c2f2e09750fff820b4ac963041375587e9418721639064b8225c90f229952c848262cd8f21fb306859f55ceaae0856beabc7944846646930b309774aeaaf7a2b232d5555e3ffe169538f39a79c166a0875382d8215c185a6b4b280b83024d4ad5e578b138229c44ad4e578be38209c1836091b0b138261c5132161cb52bdd624af4e56972dfc9115c10c6096d05a28250c3ba617270b0d87a1c85354457a42b96a5c19ba0c033dcb5215ecf2e0c0315508288cbd2e1f8704238586c12360ca704938895acf2f4997066e9ee5e14c61e433b0b82d8c2dc609530b138306c2c8e16c70b9182d0c71fa0bb30f4582f2c65fa70673b399d3ca932f5e970ef699a5ced2e0c1b0b4385872bd2f171d04f185b8cb7b97697bd4b9d85aad2f435b273c59a5e2c4e353304a95ea5e141a7296ad4bc5a943f8a322304a95ca5e18021fff29fd8306c1a7616c70be382c4c1b4a6d1706119f11c129a0b4d0b6085b4416124f17064b921e44f6609b12cb687a2a9e2f171d298b8586c3f0e1e27046e9816c2efa16a731b485762a62f171d065d823ec2bb2177d054a5b45e2e3a1fff0b9182d0cf22e7693064b5e45e104a17d90462830a44f6674f30f4585d2417660c590f2582fa416b17617841287ffc3c2617c70fe38306c2c3616270f238254c3f8a353314698308c13860c970bec830a4e9e62cef0ba49c19c2e7a0a150b7283152a02f1fff0b4b8778c160a2893048d8261c124e0aa736f3961cc2f8e0c1b0f5d85eec3e725de704a987714116209f8aef3c25b485356de795508288c2f0e0c1b0be38344c10c67f8b04a95a79e3ffe7ac928de5c79e100208250f8985ffc3ffe1dd9061c858e4192e08972a91921e4108a29950fa4964243d16098b06c59b1e417661fb306399c5b43ee6170b0fc58792c14d6164b04e594d9c8466085105288ed0484da0b013a9985b343d620a2905b082504194a08d90684858543fa616eca9b3c2004104a1f130bff82314185255d106529d3cc2d9a0a510f5895e9c16024f7d05b08facc2fa616ed06845f99e17fe73eb0fda835d4681e74c90b3a9eb242eea0a210aff877fc3b6e1e4f044f8337c15fe16ff061687accb536705b0b5f9b81c11fa1ded35d35a19e110a1e6306895c19e10020b1d0b6482b241b3a0b6b2a29825cc3ba234c0abd3c7ac4e1fa1e293fa35ee9e2f921e58add3c2c143df16ba78b8e82ffca94e0d930431825b42c3a16870f438261c1836161b048d8206c3eb615db045d87dec160e0cc7068385c9c104e6ca704f18778ca20e1dc30f7799644107a0ba5055282d141a8a1f0d3cbd87cbc12de17912b435b29e18020d130b528fa4aa94f0bff3913825bc110a1e63060085c74fa4e09e30b718778ca20e0953061e8589c3c4e0927060d8586c12361dbb046d8786c137608b9043c82a9469257d278b8e8344c9a0e17c704138306c12361f5b0aed828ec11761f7b05838331c2c4e1e7b04a987f1451a61e65174987ef4b22209450f9882c241162081915045c89e2e3a0cb906049d624df0e644724a382e7419ba1fdd0bee830f4e04e16a50fe29e01c1a25702785ff91f1c3dde0b0504588344c2f8e0c1b0fad87dec160e2e92a3e3ded1c1686774705e99b71c1836081b0fad87dec160e249317495b71e17fe0d3b0b4385f1c2c3a0d13043683694858e161b050d858ecf58e0959061483064c18e0c590ee887ac43e5e7cdd15695eb1e18024e792dfc8796410c20d810fc09431a858f08db047d85c1c158e2e932c8885b4412b24e792dfc8796410c260c70f149431ee1fa5c86b063dfd1c6cd24fbabfa3c25c4104a08512c3d823c2ee8f09530ee199d1e3c4e161b05635ed1ef88e6d4704a98789c2c3608db047d8ba4c3e620a952b235b51e2e660aa70f538246c3e360cfb0b6d8ba4c3e624a46a4a3c5c74a20e0c7d0fde9591c2e121fc50fa68254c5cae1706ab23c3004f88e1f4d0f989291c51ca0952a523c30042e660ca70b0d8286c1b017c478b8387c1c2c36091b0f1382a9c576d6447858e82ffc14724d070f978298c532a4a93288387a2c18861f3d21b45be1e2e3a0bff05b18278c2dc61de306099441c12a6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1db4b99fc5ffca67f0a21319fc2f7c867f16b306819544aba7f0bff0fff9677c155a0dad05d685eb43f5a1737045b8363c2f1e0a1f052f8797c3f7e087f053f825fc1afe0a5704d985dd41a723c0f0b4387a1c130e0d87060d8586c12360b1b040d87fec2f0e165b0bbd8341c104e15c7301f828843bbe082d22ef580fe104a171d06169177c3bbe2aa104518328cebbe08bf0f669a27c147e4f3d056187abc11ba17d90f21834bc839a52b3271e5d77ea9c608d12f59834328bbf3fb9182091ccab3bf0c010b8e82ffc3ffe5f5f0fb28239415ca0adf044082e5c13661775069c830b4e1be62dead6fc27b4123a1687060d87fecd5d562df94fb85a1c130e0d87060d8246c16360b070b4d8216c3d4208910ef682c241a9970df86819037aa1bf0d4504b196f5a81bf0b5528a587beabebf0af123af5bd7e160a7f78a7afc3004192a174d056087df28ebf0c010b8e82ffc3ffe6c4f04248792412920d4905a48235c15ae0d0f0f8782e3c149e164f04a782d3c2e9e1f01042e859742e2e48bd04d985dd4af3e15c105109984c191e17b30fd98252c105a7c5f3e599097c1a0608a2a12fc2d0cb8bd7c5f86819be7ab8bf082514fb911b42d0e0d61060d85eec198e1de10af082c241112296f060782fe42fb277830b075be7e5792091d1fa0916caaf3f0c2d041282234e2964baf0f47957bcbbde080f0fec9427c953e459f060d8a7dce33e0d872aa09c3c28b3f16870b63834743e461ed3393c5c67e117629f70f438361c2c360b1b05dd8571c11461f23047e87e0cbd7275cd25f79d8ba953f1ed505a19827c1a860d930f69834742d0e1e8706c38306c2c360b1b04cd8216c913d689f843a9c16a913f1ed52c929efbaa13f65ef04635827ed63e491f055299c7c18361687068e8574c83dd671f845d8331cb24a3bc11ad85ac7e2bda09c30f6182474181e16870f438361c1836161b058d85eec198e099b042d8571c7632782ea48fd387c12a61627060d82a6c2d8e0ca335f793eaa9c3f08252c0f8306c14b61dbb0b4385b1c1a3a0ca30569823f419a216793ae68283c97de084525e987944fff216613ee9908cab03f1ed514fb87a1c1b0e161b058d8266c10b615c70651823f4eb9a4bef06078570cf7df09611de087c42d7df0d030f5052fbeb2126c7938b69e8cc3d9a0d030647577be1432796f2a779e7bc18b155ef859d997be2c361e8714fb5e7be1b4a0aa505a2907bc1836162727778254a83df1ed5044385a1c16da0d1ca777c57b43d861e33048e917641b0e0c1b058d87dec140e0b070ae3833d4169a0ca304a68c5a41aaa3d30aa77c208c12867b6f0fcc92e4c2d0e0d87060d82c6c140e0b070b138c30410b60cf504a987c443c660b0905a65edbe80de0c1b0b138254cf2a60b330f1987a1c170e161b0f8d82f1c1af61e6504428358c3c25796fa7378250cbcde0c0f20378306c117616271d4e87b62bcdf08250bec989ba9cdf1ed50f9187b1c2b8e161b058d82cec190e0d87062c9b6a41a39626f84a1921bc9726168706c38306c16361627042d8571c12a608a3047e992ba90df406f060d8589cff5e0952a037c5a1c97257faf8af6824742d0e0d8705c38306c16361f1b0ae3835ec995e08a2a5d7c209415ea29f70b4387a1c130e0d8705c38306c2c36091b058d87c6c117617bb0fbd82c1c198e162704cd82cec177608c70b9385a6c10b615c706bd9b73c11fa452f050c90cbc181e17d92f9787c8c128609533257932be3f8a1e6506098a34ac95f0825055287e6451a61f1105f1835842c1e08c506148d4a44f655f2f841282d0c10460c5906d282a94168a09530f1987be42c1e08c506149714c4f65432fba978208c13860c5905a28254aea5f1f230f6c8250c7539452f84128203c3fb24c2f253c87c8ce1e20d530fc197ae4b24a168f2d179d8be181e37bd0f6c8283c2d4a0878ad17c7c4cb85e160f11d9940bc3d161f4305d99d0f2b85f1de305828344a985f0b43041191f3c12b259253c17c7f0c52de0b33281796e9c2c1d502f841288ecc118a0c290f4582ecc3c9608d906b09fb743e2147cf86078570c1386168f04a98340c10c60c8f2deb939e41a8a0a0eb6e7c328c11461f8305a1820942ffe58732a718583c141e454f31a785a54139a4ecf040787f6491254ecf840082094163a094304a987b0c13860c090b478303c2fb208c506149ad3cde9e09690b6482b24c8660cbd3067929cc160270dd04399193c18e6084ab067c77443ec208f932be9de0ade9f1e8b05c582ecc2ce60db3040587fcc45563ac0b5a7c9ecc90f21e8b1824935b2c69f1ea106489fb74128609530b7187b0c62d235a92ad15153e104a0bab0bd587eac17661fb30b3987e2c3c96164b05c59193c101e1fd9042287d248625464f841282864128617e904a98270cafee0c0eb127c5c4c1626086319905713e6c421712b627c2ffc3ffe798f05488335c2fae0c370f9b826dc2b6e0bb7043b831dc122e09b30bba834e4d5660d031550858dc2f0e084705108306c1236168704939563ce6ca458f049b82cb410ea5b53059b5563e3d9a413d059b5163eb9a674bcbcc7c2ffc3ffe7e670f0b82c5c3d2e0d97062b8795c12ae0d5705ab85d5c1366508f0ae0828842f2e0975314752a3e2e3a0c630b3196f72c51f082d2b259c52c60826eab0fd285c74d76e17133fb58278c2dc60c1b046e8589cfd71508f841287ffca56e08fd061698edce4ee1797057e833f49c7a166b0f35825ac1ad60b6b05d987ecc18e6167304b9877cc3d161f4b0f6585bac11e6094b0565827ac1416084b0ba5879cce2da4e770fda9eb2414ea705b042b977dc112e17e90b1c9efdc8cb617c704138306c12360d9b0fad87aec2f7616270453879ec130e1ded0b0e825b412a616e30fe285ccc63660b4304e195ccc192e16972bfbc5f64118a0c2905ac5efde100209710fff82214160a0a970b4b8baac1b2a5e9aaefbc20943ffe1fd924fb82214160a0a970b4b821143e9254b2a4fbc5c748cb617c70fe38209c1836161b048d8366c3eb6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61eb0ba664a862ffe166f1fb98f44c75c582a1b9d19294c2bc208891749b10048cf1aca1955085a14bf062dcefa50c20942ffe1fff0558858155142c4a185c4a12861b121656fc50caa848cb5b8a18bff87ffc1b4e1f890ef36a28618020bff0bff87ffd6e420c810540857c43be20da70ef387f9c182e161734d6902f55e43507d04d99aacc52160b9adb90c2ffc2ffe1fff59908269c10ce0d670fb385b9c2bce0be7040b8285c1a728b2184d985dd4d695b321841287c4c17fe17ff0fff974fc16fe177f0fbf823fc19fe0cb7055b87e3c109e1e1f048f8257c1abe15bf0edf8595cc97ab4010fda82dd43cea0bdf0b1f82884d13e5a9b065f85acc2f9afcc1047e938f415fa0cfd0b35879ac12d60d6b05b582ecc3f660c730b39825cc3be61e8b0fa587b2c3c5616eb0f858252c159609eb05058212c3bd6174b0f399c5b597825bf90fecaa0856842166f1855a7b04108a1f49057785ce43d727e7737af6d0862ffe1e630442a98053d02a1810f3282f14135ee8210ae282bbbd0431e793fbb6a0863e2617ff06d282a948cb617c7060d87aec2f76162773e0859bc1a8a0953060482f4c6a022c8704c9859b42cc20b950521834d3cf8317ff065c8c2ad3d821f490f9c82bbc12d21de3041487be3978317ff050c85fa56b820da5055282d14128a465b0b378dc8c2f8e30ab4f6085b8c18360aef1469834cc8475b5c1841287c4c2ffea1c1065c8798c110a9e81059c879956d021f4504d785f642b8a0aef25db830a411c6083305ac687062ffe166f1855a7b0415dedac14d6067b0610020971041287c4ca4360d710662827448d265c9b05288238c18660b010bb083423b58309c537af66b06104a17ff04d785f65c5820aef05829bd7c3b8a3722f160c2094a43608c506148accbf9830c010bff87b553e02d5810b378fdcd9b020b2f1b2985a941b4a0b050577a2e04135ee541060d8296c3db60d3b05bd8241c2c8e16c70be3b3d043c462aa106018291cf74e1f1b043085c6c2fca0d810fc09fbfb9e839d410fc38211c148e161b048d87c6c11b609270b8d8db8c2e460b4304e18254c1aa608630f0982d8d86820cdd1fbe8e3f45f42217ce1a0c7b542fca08d11649821342e199d418b8ebd50411ba16c31b7185c8bea830cdd0f2185c8c16862e02f2a0c206c11361f5b0aed822ec2f0e1627155085c74181257a71b71abe05fc820a63043187f8c11ba09530b618a34bfc8308010600820942e3a1fff0f0982d8c13c616e3046e8254c19ba0d5352208218412220d810fc087cc4d1fe168938b68d4042eda164d062282704105274f31b349c19c16020a1506d985ecc17661fb3048582f2c2de60b2b04048be0419c215d5065a6910618028041048d8251d60820b430aec85c8c18d217410ee38f3941621b0419c7e8b10c1766217d05e58cbf4e0cd80418b9d8271c3cb217230ba482d0d9701af818b8e87f1c104e161b048d8791c138e172305a185b0c138608dd04a98337414c63f7d06a9b2e065886217cc5c0c200412e248793e3c8b2cc185227b338b6835c410a21e8b1b34826c417661dd11cc773606104a1fd9273c9f1e55101d5818f31822152d029e8105e287994128a0d4568c085f1c18360a3b045d8589c103250b104a974606a9c66867060197a5b43031ebb0add8306c163617c70623a68033d030a7b0f3d8306c123617870413a68036d030bc52ec8ad2032d0308250f8985ffc135e17d93e3c9548d51020b2f04a2ad20418360a7b0be387994a9c668672e1787d143c460c032f4b82bbc7f860d53061487a2c13260bb30fa19314b690317870b138aa848cb60827048d879ec3cca1fc504a98bd0c12863ec2d440c2004f69659095380823843ec235013e6e9f9141602373f0464857943f2223a8cf80c30041ac2cd0118b08206c2e360c1b0f8d85f1c148e9a00d380c200412e20b1d2c84ba80416027e450530823242bca373f17c087a2c13160a1505d987ecc1b3a1f8b05b9824ac18861781069a87fc4b159cd018400820942ffe166f1fb9a4404b7f21fd9273c96424f6962995042287d25d402098b05808ede43f660c610fc899ac3220317ff1b2982c1415de0801041285ffc181215e12bd3826bc2fb208c506148d9a463522cef750082c034c031dbb05dd8306c2c3617870fe3a6806554254e2f500c2c743e263e350514858543d160c5505d9827943ee60d2b0b35823ac3dd60d9d04a085d0c2f7a1dd11720830cc19c5b4018bff9fafca67e17ff420098cfb8803296f387861006180217ff0b4a909fcb8fe1ecd065f85accaa262aa1060185e1c3f0e084705238306c2c36091b0f8d87a6c17360a5b0f6d834ec14f60b7b048387d1c2d8e17c705938236c11f617070563878ec124e171b2fbf8256441020c010f888e6641b0208610fc09fbfc110a7cbebf7fc25c4104a17ff0b3792f4c165e365305828284c11a20aef2aa183024af4e086d347f9c5b411e20c4504048242c16160bb30639836cc2ee632ecb47fc200410160a0b05d9831cc1ae608732fb157dfe180217ff060c9e9fcd2fe1f1104488360410c21f8105a0935fc2cde17c939d18bf4c18b20da51b29535fe3cc66867044297a5c52de1f230f69892c2d2ff7e7f343382214bd2e0d45044487992fcff0c89044482c245d260c130b718a5bc6e4663b4bd3fca10494fe09e13aa1529fe18020d81044a87fb483d1427f847e85accaa255c7f841285ffc3daa2a6b0b5982214b5f26b292a898aa84180617870fc38211c1836161b048d85f1c100e0bfb0b6a9aefcd2a6474b335f858fad77f17ff32df832fcd4161ee5344f858fcae7e0c010ae182f84c3e21db4b2dfc5ffc3cc668672e1797a5c15de0d4524e887994178a09aebf5fc5ffc199a733f219f82f7c2f9a5cbeb35fd0afc135e17d92ae8976ac15de6b23059782514f5f142bf85f09f2fe178a4daaae5fc5ffc3daa0cbf350587b94d13e163f0b599544c11fa2aa10fc38211c2c36091b040382fec2daa088d3d9f95cfe135e4c3d29158dcfaf67f4f3d0ae182f842f1a) (ReplayFast.packedGroup 6 0x97d194b78344bcfa31ed50fe282224178a09530f8887f0c12c209430f916af461802171d0fff87b543bda091d0b4387a1c130e0d873c008306c2c36091b058d879241a921f010b2e85c5c3ef60a0705838589c13360b3b0fed8216c19ea91d170e882a943f8a088904a987c4412c20943062c6474616065cacf0e8c7fdde9420a7738b2822855da21de1058482a541a99aed184988fc639da31ed5188463b4617fe1fff04a782b7c1aaee2d1054483225e5a2cad1060d82e6c2d0e1f1139d48347395a3081b0bc3b4b43e5a3f0d15968f504587c1d2d1975ca2344eac1e2d185ffab34345a30bff0fff82bd55f22d0d104a78355c3bdaacd1848e85a1c130e0d87179c8306c12360b1b0efb8206c2f0e0827042dbc3445d72089104449338511a309031e477c34617fef4a10417743462e3a1fff5da885c5cf0025af93058834742fda096d5d088254c183609270b638246c108e289315509dacc11460ca30b3e8e9c376a30c01041285c743daaff910b34bd2843bda091d305885a1c3d0e098706c382e1dcb2208490f24825241a920b4904338343c149e165d053b8306c2c36091b058d87c6c11fa0d0338b287d6c117617bb0fbd857ec3ff60b070b138229c13360b3b063d85dec1a0e172704138216c2b8e0d7b1ccc857042daac25104b68254c3f8a1e65492882c243c6216d90f888583c181e09610fcc87fe42fb20a192f9787c8b24a35ab90f0685b8c1a25c251fc288254c3f8a1e6566288a2e4126216e31749731464332090d0fa8821c42fc617450b4485ccc18220823052c7e1463daa0d9304318344c121a1f0d043883135d422e0511d9882224a7b1e0518b4487994778209d30f917fe463bda091d3058b964416061ff6d7c8c30042e3a0bff0fff825943eca08e5067282b943eba1f67041b85c3c2cbe1f5f056f8277c11021f9d052e82e5d932216cf0581b96441a3a091d04b682a2419122e3318608799418360b9b0b639ce8c3e221f990651796462d0e098706c38306c12360b1b0b138209c2b8ee890d4c8c7c84e2c9c9918b34bd28587c29a1106cf8a7dc2d0e1e8704c38361c170e0c1b0b0d8246c16361f1b0aed828ec11761ffb0b138229c13b60b3b063d8341c118e0d5b04138571c1af6ea110bcf821d4e2ca15c17448823f589220d0d048687d4410e217e3043185f24618209530fe287994445e3f190ba28208c13860c113e43712477422096d04a987f152622a8910f327a246c49e08a2d448c5ffd02221e8b05c585e2c1766167304b9836cc3f560c2b307c85734182a0801058ea04443d16178b5e8882ecc12e60db30fb9859ac11d60c2b062a91d2c13ca15e50546832341b3a6a330580825043e6a17bcc988c2094180a1ff9063787dbc3dc66866de88c2004163a1e8b0bc582ecc12e60db30fb9822ac1356166b061587dd418aa09e50af283674160291112d5c8fc643ea20d610af09bcc466921f6ec888c5b443c620b8d0fb187dbb0223f611068985ccc3c1a09c30538832bc3c6227b30fb77d8463c661ee30f919c3c43ede0c690f4c89ecc3db20caedd08cc30415122a38cd08c22844f41ea1185f69abab5423171d05ff87ffda8220aa30b518585c18ee1dff0bab826cc145a2c99048e85a1598221f091cc8730464b82081b060d85f1c1a25d41185ff87ffd702215f10ef88369d5e420c16dc08c2ffc3ffe90110632826cc176e0c9f053f8355c99723f98c808c2ffc3ffebfe16ff08327cd4f20996dff0c28b4a789dfe185ff87ffd57c2091706aba9f84d565f7e1860082a6c3cb616a105a0829c34fc30cad0b428aa84f2721787060d8796c9d724ab2d5f0c2ffc145ab3e1191c82edb67c35b6d12e085a1449123d911cc870f8617fe1fff0efb87bdc2eee1f7705fba2c841a2dcde185ff87ffd0bc21df705fb823dc1a2e09b304ba972ab0bc30bff0fffbc7841aae17570bcb826cc12ea0d0335597c78617fe340f50f0877fdf3421fded0f0c26cc6492168538b2897041142083f35947bb8617fe17ff0fff82dfc3efe08ff067f8579c3bce0cb7055b87e3c3c3e091f04af8357c2b7e1dbf0b2b827dc2f12ece106328c4042c4e0927060d8246c3cb61e1b12e0824b47c05ece18bffbd68416ea1e7505efa9d8411fa16850496bfd844b82e8e0c270c796c1836178706638589d66c1e8e1f0b0b0384154ad0e11f0188f85e0c1d0e1a7088f80c183617874ab07038790c21fc50f327fd8610360a1b0f0d85c6c1836161b048d87c6c2d8e17c705638249c148eeba0d3b0c24b42d0a81610552a958516c1db61860d8246c3cb61e1b1a0c859c316c3cd610498b4d8366c3c06104a974d862ce21e5b04ad8356c1836161b048d8206c2c4e099b0fcd8c8bc12a5cd618600938441836081b0fad8cc4b2ac3320b72b0caa846a55a56192e08206c14361e1b0b8d8306c2c36091b0f8d85b1c2f8e0ac704938291c5542eba0f0b0c79ec12360d5b1f01605862e3a9a61643087f143cca31b3053d879ec12f61e33060d8246c163617871bf98209c2b8e2aa115f1828f42e259a61841285ffc2b8225c104888206c14361e1b0b8daee852f420c1b0b0d8246c3e360aef0f2d834ec14f61f470b6385f1c158e1e3b052387fe43cca83a1060c8aa8525421709042c85c4c3f720a70e430ebe841836f0618bc38331c2c4e2aa104a98f80d80c30d5b0bad8246c3e3609c70513b5e841625afa18f2d829ec2ce217090f326de8612a6d7a1d9d085c4b2f43081b060d89fb34f4317bb0b13827e43dc60952ddd0c206c18360a7b3d7c7ae861626171359d08254c7c56342ad9d0c5c7419a61fa30b91823742d86296ec1d0caa841626171314b797ae42e45eda1841287f64108a54b2c6d0c29846711f5a1aa89823f4a246a5a10ae08eed34b4317ff5cd082f7df34308a11dda6e6862d2aaca1049685a143daa3f9912e08588410360a1b0f0d8346c2e360c1b0b0d8246c16361f1b0f4d82e6c3cb608870fa385b1c164e08db047d85c1c158e09270f038291c6b5209310538a0a8525421f5104a2835b419ea)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8249040582ecc1796a649058087e042c2a08550f72abe2410ada649860082c742bca0855050a830b43bc6587306cebfd842f8e0cdd06c08306c55020cb10bdd857143bf182498400825c43ffe716d3d198215c165aff611e5982c049f9a6ac4ea24c77cc3fe60bb30b39836cc1016166b04158ffe5d0919849fa509f323d0930801060087ffc166a08751247823f49c7a36610f8b986f5261215e50f7282c0410ae1f8157c4c2cb59f13ff6106c063e2617fe17ff0fff85bfc2efef28904ab69e26163a0bff0bff87ffd13120c9f053f82bfc3efe0d57786887e242cd2def10fda9eb24491e08fd0f59ae625f16208554904828542d7e17cd06ce9196c19ba17c706138306c1636081b1da3820ecf959b9898400825c4104a0b1d0f8985ffdde1189898fffb8625e942c189794487c5bc31316694b44a0623831317ff7478606262d660b0377449eb253d130b896f787ba262ffe1fff048f876fc2cae55130f3a858fb2d1317ff059a821d4491e08fd0b59aaa25e512091f0edfb4a2355131fff04cb8295da511f2898fc485dd5bde1d2898400825c4104a0b1d0f8985ffc3ffed08905bf8595dde120b1d0bffbe2c410aa9209050a832fc2f9a0d9d7fb09196c19ba2eb90be38309c18360b1b1da389283111308010600857946299d08985c48200412e20825058e87c4c2ffedef160f8a4c25de1309e50af287a541b3a0b01045e832f42e521dd1269e87de411f20b39061282b14198a09930f76823c42cda08b5042887754101193098400825c4163a08550b0a8285416020d9d0f6e9562cd589ad098400830042e3a1fff1bff8f2cc160215e506c085d043e820b410f7485d2542120a9705e48237413c626570fbe83074184650df272b68426104a0a515f04834943f61be09858e829449ada447d3c168202c13720bb305e58795410aa0add1bc66982610020b1d0f72a02c5281292091bff9864c10160a0b05d9831cc17960cab4e046482610020b1d0ef987fcc176616730455820ad381308f50f2a821542c2a0a1505808367415ba616cca04c20941b666d9305d987a2413a21df30bd87602612e208250fff857047ff20bc106d985ecc10e60a7305d987ecc18e616730ef982f2c3e16168b05658282c2e96716d7cf887b954be2169741f8830b58fe393f10b588794418a20b390478944cc198a0b6306bc82c4c105234a1061364fc612e20db132a482744552183f184b882094163a33090be8836c43ca20c51059c823c4a26608ed0662832f57161a5f18616961cdfec299f0fcf8c7ffc10ae0b2d3320667c6184e0b1b29086a7c6a9c617c706138306c1636083b0ef4b02c42bd1a1f1b0ee825c383e317ff0fff82dfc2eea1e56ef78c2ffc2ffe1fff55788320c2fce09b7052785c7c3ebe1fbf057f87bfc16fe1e57069c826cc94daf4a10be76abc617fe17ff6878831942cca31010b138249c1836091b05cd82f6c3c3608474678a53c41abe09b3056f633c617fe17ff0eff826cc19fd94f18bff87ffd11e209b30ef382adc109e16575478ba3c7e9420bced478cbae457ee3be0c478c2ffc2ffeb0f18f5987dfba1e30bff0bff87ffd5ee21dff056f85bfc3efe0d577868878e59161af718bffb6dc5e9421dcf066787f3c2d9e366105e7830bc3fee73650616accc3b6e309390b8e87ffd74e2b57105ae85d74154616a305298585c18ee1757054282c0c122617c70413a89c41836091b040d87e6cee79b5718fffaa5c42ece1fd7058785fbc3e3e099705428e36414f63ec9319e6a5c62e3a1fff48b8825741aba1fe77fd8645c61802171d0bff87ffd9ce208e506728357c172ea271061696b7b9ce317ff4b388213c150a0b037958659c744e20b0339b29544b8ce30ccd05819394caa25ba718bff87ffc13ce08b70bc78797c3b7e087f06bf8295c781e0a852e1e689c618021fff46388320415020da70ff38585ca0fa0a85138f631c62e3a17ff0fffaf6c520e20b5d0bae82a8c2d460853063b85e7418ba0b930fc9833fc2eae09bf054282cb51a6190718b8e87ffddf62095d06aebfec62b6e0957054282c0d3161efb1858182a151f61cfb1b3ae934f31f6317ff4bd88357d0762085ecbd8c30042ffe8bb10b40826441b220b91055b85c04166e780105969a0cb176317ff0fffa8ec411fe084f2d098595b4763e5b10f47a0ec6165ae59114fb6f6c62ffe1fff057aaa6c42e2e0b970b2b8255c2eae0a854ad8c2c0dcb63171d06169aedcfc96564b38a58278c19463ea10b896a6c6180217ff575885a043d020ab70adb831dc150a0b033c00830b4c4f27f3132e9857b4bf79aeb18b8e87b54150a0b03755882d742eba0aa30b518214c2f3a0c5d05c987e4d3563d53104897aac62ffebcb104278593de5635cad05ed87f6c1836091b0b138261c138e0c2d13cc6f2c62ffe98b106af8237c185a714b058985c4c2dc67e4b06518334c12a61627060d907bbf16369532cd96e2c6e6d61f2906bc662c62e3a4a6d06c191eb391630bff0fff8305c176e094f06abbcb44185aa730e058c2f24768d80b18b35825ac16d60bb30639825cc3be60a0b0f399c5b47ff27a32eb98c2c7410ea2d6f0fca69cc6150a5b6d175cb6cc5766308fd238876cc653ee098706c38246c16361fdb042d8ef83666329f70b438a42caca5e3318b8e87ffd7c620b5d0bae85a8c3d464d4b0bab7b4c6185ead31fa50aa84587c18d318f6a82c0c1a26d5318be387f1c104e0c27060d8586c12360b1b040d857ec3ff60cc70463879ec138e083b175c85b546521e1318fff87c5de942b2d0c098c2244521e16e8df18c30042e3a1fff5168a3b4557a208e5067287d7411021f9d052e82e5c3bda091d0b4387a1c130e0d8705c38306c2c36091b058d87c6c2bb608bb0ffd8331c2c4e099b0b2d8231c178e0d5b04138216c2b8e0d7b7508b9f443ccab83105818228c16260ca30f198dec3706316cf7a5087ddd406215e10584829c415a209450bdc835152fa27278d018c7b543e223f1904b087e6466ae1e3105a285a64128a4e6f063485b641ac6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f8f04278787c12be0d5f0edf8595cfada09f75774b4863093317ff6b8cba26583129899f77082f3bd1331fff5f8c826cd41320ce7051b85fbc3cbeef1905cb682663ffead310f8b8799dee31bf1985ff877fc15bef2d0f78cfdc642d9ef4a1658c87ddbee33ad310617a2c63ae330bff0bff8299c15ae0b0f0bc78213c129e1ff704d9bd28414eecb198b42b8cc31633c3190f4285f5c1a1e0a1f2536ab4c4119dc319d68c830dc3e1e0bef052f929b55a620aced68cf9464152208d705eb85cdc94daad310b6b794661802171d7b0c821243c920949043382b5c161e0b8f0bc78293d82321ff77a50829ddc23316850656b8cc382338e19064287c842dd281310fed8246c130e0a2d1ca0638675ee20a76fb0cf1864174e0d670b73929b55a621666e30cea8655a6217cf0bfb8573cd4f2af7161f06a8662cd2a219066b8243c1b1e4a6ce90cee9c58ce2161f6f786886774e29c190feb8587c6f32def10bbb6706619e24a6cf60cc300417fe1fff0640857c43be20da70ff38305d7142271f283e610671f120c0105ff85ffc3ffec01977f487a04156e0bb7048b826cc2eea5b036d94858db80330bff0bff87ffc1b4e1de779448305bdfd3088d060085c7417fe17ff0fffa2fa43eca08e506af82b7c172e17750fc4826cd57d2a9c906cf6afa6105a1703206f62fa617fe17ff0fffb0fa4109e094f794485c5b87d30bff0fff82a150dd2aee97b74aa7a5abd2f9e9053f8295d0bd21ddeeaf4c2ffc3ffe0c9f04cb87fbd0bd3340f2d817e7a63ffed1e905ff87f7c3e5af1e8d4f4c2ffc16061f030fef7c7a63ffe81e968f4e87a42f2e09753cfe687a63f12340f2536607a617fe1fff06ab87f7c3f12340f22156bba617fe17ff0b59ac3c3edd30bff0bff87ffc3efe165705ef82dd4e42586e9860082c742e3a0bff0bff87ffdb6520b7f0fbf8247c3b7e16571d47a06242d665513059a821d554d2ff616c148bae415def76905e0bada413ca1ee50bca832fc4aae465b06ce85f1c104e0c270f9e8306c12360b1b058385e1c198e09c7041d823743bd215e90f1e836042e461ec1056085aa452de1fc3069987d33eed317ff5304832fc8cb6a9f10be38309c2cde0c1b058d820ed6f9215e8f5b4c25c4104a17ff1ffc836cc2f6608730539879cc17661fb30639859cc12e61df3048587d2c179616eb05658282c2e960b6b38b6a69a4197e465b54f885f1c184e166f060d82c6c2f0e083b0ef4857a42e9208296b3485ac413a208f10622826e51b920b1d0b8e836742f461f3d2499823743b925bf8eb34c2094163a44490662823e5b4d21f1d065eb5cc3b4d3cdc9058e669a612e2c7f104126a9a612e20825058e85ffda352c0690be6832fc3dcaa6091ffc82f041b6617b30439829cc17661fb30639859cc3be6168b0565827ac1416174b38b6a4fc43ca20c510b5882ce411e251330662835e43b7a1f2904718238415da549ae034c2004163a0c150be8b1ea5f1626bbd34a991d2c13ca15e50f72a06a41b3a0b010fb19d8038f530971058e87c4c7ff2082105e0836cc2f6608730539879cc17661fb30639859cc12e61ef30ef982f2c3c561f0b0b4582b2c1b560a0b0ef585d2c15560b6b38b6ad0a41b6276010fba87d8c2ec6406d06ce8264c2ea209e50b368210c17e20d34e8d4c5ffc15de98290be6bfaa383530d4504a9606a617a2cfb0ff54c20042ffe0cbf0f72a02c4111a1de304898268dc152f2a949049264dd5520b010b0a8215417960bb304059942bd553097127e69d9b4d97a08f0f954c25c4104a1f1306d985ecc10e60a7336c982ecc3f660c730b3987a243be60bcb0b5585a2c1296084b0ef582aac2f624e25042a823d42da20a090b0482854936661ad0454831b413261f4327d6910b3c1531f130bff857047ff24b9106d9821cc14e60bb30639859cc2d561deb0555823d49366080d0636879441326166f05e98d55bb6530bff0fffaa7243bfe0bb704a78327c15be0a7f057f8355de1a21f890f1c859a5bde21fb53d6482a143d66e4294a14857047ff20bc106d985ecc10e60a7305d987ecc18e616730ef982f2c3e16168b0565836ac1416174b05559c5b4185a0971041282ffcb3c2d4290f3cb70a5ec5216bf0f72b1fc3ec530bff232daa7c42f8e08270613825bc1836091b058d8206c3eb615db050382c1c2f0e0987041d857a5785216d16968901450453161d7e14c7f1440d1bc29860491123b8530bff060aad0a42d7e1f7554f89feb412ddb4298f72a0fc3a8530bff5c14650a6185a8428f214eecc511a22481175c610a617fed0295c14c7bbdb05358734c14c5f1c184e0c1b058d8206c10762eb91088740a617fe088d530485afc8cb617c706138306c1636081b041d8bae42bd2a9f104b7adf27cf920db32cbe821cbcf93f5c94444a0f243be60bf30ff982ecc3f661673040582d2c19960d2b0455829ac2bd60d0b04159c5b54f1183c9858e935b410160bb305e582154142acdc986cea372619ba3b46fae4c200412e2166b04b592d7497ba0bb306398274416021df3050593f3411e1a9c98fff826cde51209170b8b8265c172e0a570f2b85d5d7d9181c98fffbd2843e2dbec9cf4487ed4f5920a754c24859a4c37a09390581b51254d920b896c0469b27d592096b05b5831cc12e60a0b0f39a0923d5930c01586485ecc10e61fb30639857cc1416716d0bd887ec42f22ccc9766487e04185acf88f664c223418120a30e664c7ffc3cf24d6d4a0482a5c10ae1e6305969196d53e2a181530085f1c11720c79060d82e243bda0aa527dc6c3278192248f05e582ecc10168248e064c7ffd029216971bffabd24e2daa1f10bd86bd2610020c01058e85c743ffe080b060582ecc3f660bcb0565ba524160215e57c58821554c120815050a830b410ae0d9d7fb09196c19ba1edd06c085f1c3f8e0c2750848306c2c360b1b054b8281c160e178706a385c9c1076a9f1046eab424168209e3050e8995bd2930825058e858543ba208550bd8827943c4a0d9d065e85af411f181498400830043ffe) (ReplayFast.packedGroup 6 0xdff98fffa3fe41a72093940e48345b1ff3a2d953fca1fe41606d3594c24b0f834ff317ff34d68779b0ff308250fffb67e4e992177504ba829d43c2e0b170f4b8365c16ae09a70bcb8215c1a2e81c90f66859a5dfd20a05040282a5c2d2efa795cfc8351412a61ee3144982c4c12360a8767689395b73f395d96fec767e6104a17ff0fff823fc2bce0cb70fc78787c12be15bf0b2bb4d65edd20cbf04fb859a43d9aefe90502820142cde0aef4c1482c4c2e261ee30af192a3b4df308250bff87ffc154a1ea5516ca63e411fe15e70ef3832dc3f1e1e1f04af856fc2caed3597b748ea3c197e1e750b34bfd845d7259e125808e18c13ee1ecd77f482814100a166f05778771530520953063185c4b31f30c010fff87b54e99269ad0bba825d414ea1e17058b87a5c1b2e0b5704d385e5c10aece7946bc87f1590c2087145bcbfd841b020a890fa0bade4183608870b4385f1c2c3a406b0b897ade6140e0b07067a8353316f30c0105818aa842f0e1f8706238306c2c360b1b054d85c1c3c0e16a1067a87d0415120d4cc6bcc3004104a1fff068ba07243d9a16690581bbfa5fec20a05040282a5c2d2e1dc57d3c8254c18c60d810b8987aa42f8e0c27060d82c6c2f76083b0f74832c43bc60bb930ed739e6104a1fff4d3c8345d03921ecd0b34bbfa4100a15c50b4b7e9e62c4e0c1b0be3961cb34f30c014a3c824cd38f20c1b040d85e1c55420b13051387c6c2eb61e71053892ae4168281b8ce3cc30043cb617c70f38829c416260b410581a06e328f30c0150dc879c414e20b4106008dc241802f7e106c082c0dfec1c879841287ffc15eaf3b90ffc830142d2e0a970fa88798d3d02a6017bdc82a943b8a0c7950dc833e414e1f7b98f328351537721e31053879ee62f0e162715508254c12da08632e278587337731e5b50dc8306c2f0ee561334b7cee62ffe1fff04468573417561fab05d9859cc1b66166b05c58b1ac9c7a373f064ba26e412621ded05e2bdae42c3a1e5b04b6a16e61836171d0bc399a5c55420b9d049892405ed7189b98b438261c1836091b0bc38209df141a1b98f2d8a42d09c181b986008dc25efc1beb98f2d8356c1836091b0b138261c3bda8228fb5cc59c414e20c0127dc8306c153616870b50858741a821f410b0685a241a9a3657066d62ae614f61e7b060d8246c1ab609310ef693ee42ce182b98516a8764104a1fff0b42a74e411fa2aa1051185e1c3f0e0847060d8586c12360a7b0b438776c19760ca70493acce4154a0c092b3c8ed042b823c4d307c82f2c2f960c2b05d987ecc12e6166b05b985e2d2e721ff9060285a5c152e342f60d465ce618021fff22428dcfc168a0c9704a985fb4685e161d2c9c82d0416122e190aec6cce6104a1fff0f32b03842b8a0bc50ae085a5c192e1ff93cec674e7fec29dd94270830042e3a1fff0604a1f6584720aa57f1c85a5c3c6216710538a0f641b021741609c8306c14b617c7056882c4c2e2615e334c08954b82731ebb0bdd9aa63fc7308250fffba8e42f8e0827060d8246c2c4e095306a29ed04168a0a97350096fe42b821fd90fa498be5db424e3cf51cc5c4c2da609530b138306c110e1687491cc77b48cb6ced10b0e708e610020c010fffb21842b82dfd90fa285714178a1697064b830a4f3b24e3d067e836042cd61e6b06b582dac3f020bb30fd9859cc12e66e530f45857cc1596174b0f39830559db20b01061882b24d3b9dfd98f328c6cc14f61e7b04bd8306c12360b1b0bc38331c2c4e08270ae3ade830fb308250fff87fe4180a1697054b878c42b8a0a7141ec8799463661e7b0af18246c951e4da8c1ecc35142b7217b93959a9e833bb30d930fe285b8c162617c7060d8c3049f726860caecc799414f6167b0f3d825ec1836161b048d82c6c2f0e0cc70b138231c104e15c75b6c85c4cbd722be2d0ecc202c14160bb3063982f2c10e6096b271e983e35db31f1b109573b66104a17d90614825a36db3171d0f328c6cc3cf6097b048d82c6c104e15c70b89ace8412a60ae31d388af8b15b30bff0bff87ffc2dfe177f0bba8255b45b3171d05ff85ffc3ffed0d90f2e825741aba16530f2982f9c3fce1eb70adb8313c163e175f0bdf85bfc2efe095704d987e25e1b21fcf7a5090db42bedf0d9beb6bca242bedd0d98bff87ffd89428b996aacb4d651ab29d5941ac826cdd6b2b759058785fbd5a620ccedbacc7ffd8eb2bb59051ba2d64172dc7598fff82b5d16b21716ddaceb4c5c2621ed745ac7ad662f1e1e5f56988773b16b3e11951aca4d6587c1d359e0c4bb56326b3f4a10b67a2c6346b31ff77a50829db06b30c01064082a055a621e66ceacc2ffd9ab1ed598bff8213d3131cd5984a7afc631ab3171d05ae85d75da61d55985ff85ffc3ffe16694b2c825943ece0ce7041b828dc2e1e1def0b2f8357c15be09df0aef82e5c1366f6597f2c87c847bddfe59841287ddddfd208050fb782c0c185a714b2c397d9662ff20c85420c87ddb2cb30bff0bffb8964174217a7063382d9c11ce1ee70ef385f9c182e161704d9bb064190aaf710fd37896617fe1fff67ccbfe6508b21e17058b85c5c3d2e0d97062b8795c1aae175704d3a56c43ffe0c8557b88345b08b3171d05ffa01642eba0aa30b518314c18ee179d062e82e4c3f261dff0f6a82a1416069ab0c02ce2c659161ff998bff833fc109e091f0edf8ea3caa25cf998bff87ffc18ca310146788589c124e0c1b048d82e6c17b61e1b042387acc156e084f54788595b17330c0105ff87ffc199a8499714cbb66413020a6704a785d3c2e2e09b3458c7b66617feb5990eff82b7c3d66c8b0daccc26cdb33209650fb3820dc2e1e1def0b2f87d7db6e1d9998fffbba642be21df106d38585ca0fa0b9b042d8316c18360b1b0f8d85e1c2c4e0d870ee38a6844f31ee998fffaea643c2e0b170f4b8265c1b2e0a570bab8269da4320d1706429eae375338b19050b87edc1a9e169f0f6f879fc3dfe929957b882fdb25330c8554c878a6617fe17ff0fff87dfc19fe15e70ef3832dc156e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9cc506ab74d9617fe82c50aff8205c3b6e1e4f044f8337c18fe1df77868859a43c72a2d91a07b90a4b3c2082505ff9d584ddc215c50fe287bbc12a6080521f0a1064104e1ecd048d85afc130ec2c4c8b2c20942e3a0bff05028201412de1eef4c1485c4c162616633fde7399617fe0ab17762a0b142bfe1dff040b876dc3c9e094f044f8337c15be0aff1ef7835d4681e6e11041282ffc140e0b070bc3b1e9511a27cc9603287fe4180a1eef04b7878c5254a0cf50ef1877b41699d46585ff859a580ca1fdf78f08d03c114216650fd294284183617872eb5929ac1a3a091d25598c3042eb60ad3576c701962d2abda5047e87acc2d0ac7a512e08206c3c36171b060d8246c3e3617c704938291c4771c7a58498877b4ea421671455c8796c12b60d5b0bad8306c2c36091b0f8d87d6c190e098705139584524721e64ded2c2ffdc94a096f0f82bfb15254a89a50b108970414360d1b0b0d82c6c11f617070f03833d4b6da16750498877b50d8a0d4cc4d2cf80c2e3a1ed50f2d8256c1ab6175b060d8586c12361f1b0f5d8281c160e17870b1382eec190e09870513833d412621ded7d62bade4169a161d06be85b8c3bc60b6d046e92a3c1172f205061e821e3254b1f510f31a0a944b82a0a4c152c5c7410360c1b0f2d8241c2e8e17c705389538cd0ce087d0441820f471a5e4a5865c87acc2d0abf2550528970410360a1b0f0d96db41836161b048d858442d0e08db0493b4b13414b3e035f5c824c43bda4d10df92c2ffc2d7e1ee56212a8b64f5921675629287bbc18020b310ef1a0c942ce21e5b0bad8306c3e361ebb0bdd87dec140e0b07051387ce419ea587330ed85d343d823d30c192c58844b82081b050d8346c1836161b058d85f1c11f617070f03961cc19ea3d310ba671497c44a5bf978928970410360c1b052d8796c12620ad105387c496126216710f2d8256c1ab60c1b0b0d8246c14760a07058385e1c2c4e0b3b0643879ec130e0cf5431287994168aced11860858730c4b171d0552877b43f8a654105e2858741a9a0953060c831f43da63019046e78896104a1fd90fa4ab09458d60c2106d982ecc3d167864d612c2004f6964e792c84be71418520b01053082d444f51c42584008209417fe1dd90f52828e410721f2f06d787d24108a7b4b7ee285b45af8a0b310f77830a41ad21e8b04c582ecc3f660db305b98b1ad1b42f9c5058075f1617feeac5556282094185208c506b487a2c13160bb30fd98332c119608f905b196db4e29625c10689879c41346179104dc7f716100299c50614835a43d16098b05d987ecc1b660b731635a36841602f9c57562a6b142ce1f9c58fda9eb242c2a0c54cce2c2ffc3ddee1c50f2d8306c3d7617bb0f9c8778c13f1e1c58b38829c42b82179121197fb1662024cb90b13b6d84124deec585ff87ffc2e2e099705cb8295c12ae0d570bab826cc2d0a9cc4c362d348c1699fac5e768835144182161ccd62d6db44b81eac5a8a58356b558b0b310f7772b1617fe1fff05dba0b14122dd2c58ef6824c42c3afc290b4470b1612da161cc162c34e42eeaa2d8de62d02f4d35aa2d8ce62e5a155b0aa4455a62902f4d35aec18da62c7ffd7c8a1dd90f5282e946cc20d39061c858e412721e17058b87a5c1b2e0c570f2b82d5c134e089740e48345dae8a086304b685c4c3f8e08270b0d8246c2e4e09872deb8248c1a39d745f5a28206c3c360c1b048d85f1c124e171304a98298c6855eb45dea28254d668a09750af699ee3668b17ed42dc8796c2d0e17c70b0e85c4c3c1af104dea2c2094163a171d0fff8589c124e0c1b048d8796c2f8e084714499538c2e26ed85054b8298c2b823099060287d24108a08dd0bcb87cf42bc616972a59bc4149c7a0d9d0621946cb7c8b1fff516c87ed583e217753a649eb2414ea09750f0b82c5c3d2e0d9705ab8269c2f2eff614622bc91573f21fc50544ab115cf71f2458552bf1148cb6ec450be38307418364fb933207f116f992984961f0b21e5a109ec45a72b9196b588b0c1b0be39196b188b0d93043185c4c2f8e0c1b0ef6b9ee3488b171d0bff87ffc3bce1657325e9544c3cead3597fb08bae553e259e14dc28364c10c617130be387f1c104e0c27060d8586c12360b1b04cd87e6c138e083b0af4877a5b70a09d319ab85c8c1622097d1de076e1769023c46cdc2c254c8cb617c704138309c1836091b058d87d6c198e09c7041d857a43bd21fc5040e911046c2ded859f45830035b0b0b0315508300c1a06178704238306c123616870493ae614c97ad358dcc2e2615a1b20d1d0f52825b466660952c4c2c7ffc3f6ac1f153fca61241a467cc90bba9d324f5920a7561f0b37843c2e0b170f4b8365c16ae09a7643ca0ae32d0ba6f96ffca821545b2828505818aa8418060a2369ac87e1c108e161b048d8329c124ea2850ef69ed03450b09532f4b8f15b050b17ff0fffb32142caed3590f3a87c85d1c1cc85853aae7e5c90a16d30b89877b4ce81e485f44285b8c12a61627060d8221c2d0e17c7491c7a2163daa289305898246c9cae0a8705b674217c10a82b93e647821695726640d042c7ffc174a3661205e992f41a720c390b1c824e43c2e0b1706cb8795c16ae09a7064b8225d7ff2db05053a827b4cf71db058fffae0142c46092304ba85e5d060ac30506c985b8c162621932f2b70c17620a0952c182c20943ffe162719118306c3cb617c70b89961cc134616630b4b82a5c3ff2f1050bc89aa0c3e9608cb05d987ecc1b66166b04c58b1ace245f105fbf0879c3620b0c0159028306c10360d9b0fad8281c160e178706a3833d5e40a1fc705138586c3e3617270badbe814126216890b38835041021fa05860085c74183a1dd30fd1823741b0209e327af7c8169942171cd902c20943ffe1e5b0b4385f1c162617132c398278c13464a8f056985a5c152e161d0ffc87d243c9a16710538857042f22ced919449aa0b700b67b90af685c74d76e7e4b04f19427ce296564b046e85c4cbd721fa305918254cce8e1fc2dffcc348cec95) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x91b053d8249c71b2dfe54162823fc2bce0cb70fc78787c12be15bf0edf827dd08320a050402859bc15def3e50ae2aee841a8a385704a97f0575fcadfe5041285ffde7ca82c5047f8579c196e1f8f0f0f8257c2b7e3a8f04fba1064140a08050b3782bbc5a22982937c88571417b62a47060d95e442f761de304588799412261db904fc77f9617fe17ff061687dfb5fcb0bff0bffb5f943efe0cad45f275f962ffef3e541628247c3b7eaee90496a731377cbf0d16df2c32b587c19be585ff87ffc129e82c50b8b62f963d66a3e4f9f2c5ffd4dca0d5ee9f2c2e242ffe1fff425068f9617fe17ff4af285dfc3efe0cff055b8213c123e0d5f0edf992f5a6b20a854e626579617febcc56562b6d954dcabae50bfc87e9545b28ad978f2a0b1414fee1e4f8f2c7ffddd8a0d1730dea6123c3cb0bff41628d03c2bfe08170edb8793c129e089f064f8337c15fee6e50efb8321580ca082ef372c2a15e1a1a6e585ff87ffc15be82c505cb6eb9617fe1fff797285c5c132e0a5704abacd93e5cb0bff4162857fc102e1db70f278253c113e0c9f066f831fc14fe0aff0b7faed95a1ca1df77868859a43c722eb906508206c2e361fdf060d87c6c2f8e0a474468a459508321ecd232d85afba1cb082505ff82ac43e4208a112e0820bc10361e1b6a3287fe4180a0c1b048d87bbc12de08870b438249d254afb657d62aee83f6cb0d112db66ed979ccacb64edb2c2ffc3ffe1dff416285d5b96cb0bff0fffb4d9566cb) (ReplayFast.packedGroup 3 0xfffb825414ca16651b30992f547ca16697a509c6cc17fee0950532859946cc264bd51f2859a5e94282c526c878257122aa2d9456ca9fe53a2a17f904328319547ca0ccd7b8aad455a6b1f7158bffac4542cd20c85558a823fc2bce0cb70fc78787c12be15bf420c827db562b0bff3a64b4c55058ae6e50efb74c563ffeb1150f0b82c5c3d2e0d9705ab8269d08320d16ce8ac5ffc3ffed5150b2bb4f94185a8be4da8ae6125b7c9d515c48abe455a6b2d3e54162aef9517c9f915d88aa2455522a166969f2a4453522b17ff656282adb122b17ff4df28213b622b17ff6db2833fb222b08250bffbcf955dd2a3e50666bf0543e422eb9040d8786c1836))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 38 ||| pos 60 ||| pos 66 ||| neg 77 ||| pos 78 ||| neg 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| pos 60 ||| pos 66 ||| neg 77 ||| pos 78 ||| neg 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| pos 60 ||| pos 66 ||| neg 77 ||| pos 78 ||| neg 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125)) (b38 : f 38 = true) (b60 : f 60 = false) (b66 : f 66 = false) (b77 : f 77 = true) (b78 : f 78 = false) (b79 : f 79 = true) (b96 : f 96 = true) (b107 : f 107 = true) (b124 : f 124 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 120, 132, 155, 156, 159, 193, 215, 249, 251] := by
    by_contra hno
    have : (neg 38 ||| pos 60 ||| pos 66 ||| neg 77 ||| pos 78 ||| neg 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 77 : Nat) ||| 2 ^ 120 ||| 2 ^ 132 ||| 2 ^ 155 ||| 2 ^ 156 ||| 2 ^ 159 ||| 2 ^ 193 ||| 2 ^ 215 ||| 2 ^ 249 ||| 2 ^ 251).testBit k = false
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h132 : (2 ^ 132 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h156 : (2 ^ 156 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h159 : (2 ^ 159 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h251 : (2 ^ 251 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h77, h120, h132, h155, h156, h159, h193, h215, h249, h251]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 156/2=78 by decide, show 156%2=0 by decide] at ek; simp [b78] at ek
  · rw [show 159/2=79 by decide, show 159%2=1 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek

end Packed313Bank.L0Data

open Wedge in
theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L0Proof : Packed313Bank.R2.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [sh]
    simp only [List.append_assoc,jumpsRun,stepRun,lastRun]
    decide
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [←eq,cnt] at h
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed313Bank.L0Data.last (assign p) (Packed313Bank.L0Data.link m extraU0 extraU1 extraU2 extraU3)
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b78 : assign p 78 = false := by
    rw [show (78 : Nat) = CertH5.slot 13 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (13, false, false) (by decide)).mp ⟨i, (coord (q i) 13 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b79 : assign p 79 = true := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (14, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 14 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b125 : assign p 125 = true := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed313Bank.L0Data.block (assign p) result b38 b60 b66 b77 b78 b79 b96 b107 b124 b125


namespace Packed313Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1bb80bba09dd00ee0f6ec1db80dba1add056e016ee1cdc0cdd026e8237003761f5c0f5d03ae0daef05ae01ae875741ab80abb04ae00ae879703977032e052e8097438b818bb022e042e801707e77c1f380f3a1b9d05ce03fec07383b3a0d9c059dc1338033a1e9d034e0d4ec1538053a1c9c049de089c009d0f8e83c701c761b1c0b1d018e0e8ee0d1c1bfd028e8247004761e1c0e1d030e0d0efc1438043a1c1d060e020ec1038003a0bfd0ff607f6e07ec1bed05f680fb077b603fc0ded02f60cf6f04f60efe87bb41dd835db05760176873b033b702760476803b43ed81edb06fe03b686db02db7c06d80ada05fd04b600b6c3cd81cda066c1a6dc14d833fa026d0e360636c13f808da086c1fade0fac01fd01d6876b036b605ac01ad0f560756e06ac1aad055680ab072b60cac04ad04560056fe1f2c0f2d039686cb02cb6032c1d2d0696814b024b700960f16838b40c58345b05160116870b010b787bf020b4005a1fcc0fcd81f306f3417983b9b83bf037340b9a09cc1ecd83b301b343598159be02cc1ccd066681330233600cc1f4d07a603a6e1b4c0b4d01a6875303536094c014d0f260726f03260d2681bf41498049b0e260626811306bf70426057e801343f181f1b03c60dc682e300e37e1d8c0d8d02c68263006361e8c0e8d034686a302a3701460e46832340918111b00460f8683c301c3786c302c34061a1d0c0d0d814300bf4121839fb8043078341c1a1a0c0a0d808307034081819fbe080c04fd047e800307fd60ff400fd03fa05fae03f41df502fa867d027d601f40ef5037a0d7af067a027a87df401e83eeb07be03ba86dd02dd701ba0eba835d40ae812eb0f3a073a819d069d7f829d009d438ea0c740475821d01df43f6a1bb40bb5c3b681b6a05b504da00dac3d681d6a06b41ab5e0ab402b5065a812d06df608b400b5039a019ae093401350f1a838d018d60a3402350e1a061af810d020d4006a1fd40fd582df06f5406f817ab80f5037540daa1ad41cd58335013543ea81eabc0ea836aa03550eaa06aac12a83afa0d7c057dc12f802fa0a55012a0e2ac08a83cfa0e7c0855f801507e541f2a07941b9582e5019f4072a1d940d95c13281d2a06950d4a014ac3928192a04940895e00941a7d0f8a86c502c5603141d15053e068ae027c09150e3e80450785606141a15050a010af870503054082a081407e586f902f9407c83bcb8379017941dca06e41ae580b90739419c811cbc01c83eca0f6503b20db2c06c83aca0d640565c12c802ca0e6503320d32c14c838ca0c640465fc10c800ca1fa507d203d2c3748174a1da506d202d2e09a401a5035286a902a9602a40ca502520452f00520f9281c941648064b0e92069281490249700920f12838940c48344b05120112870903097c0848104a00250fe207e2c0f88378a0bc40c7dc07883b8a0dc5023e02e2c138810fa1ec406c5e1ac40ac5016287310331604c408c500620fa2e007c074505a280d1075160d44054504a200a2fc3c883f7a0e4507de0d22c1488048a1c4506220222e084400450fc283e101e161b840b8501c200c2f0f42034286a141508050b0e42064281210221700420f8281ef437781e0b0d82058280c107417c1a080a0a090505de0082c3c08077a0e040605c3b78340a0a05010206dec0b78137a01bc1c05e0c0404050402800107fe607f81bf905fc01fce1df80df902fc807e07be60ef806f90d7c057cff873e033e409f208f800f987de03de43d7a07781b79c16f006f20d7902bc04bcc02f03cf20e780679e1a780a79013c871e031e604780879003c0fdce0fb807b90ddc82ee00ee61db809b900dc0f5cf83ae01ae4357202b81cb9832e012e41170017387ce03ce40e721b380b3980ce074e41a700a73c127002721e39071c031cc3470147202381c39c187008720839001c0fecc1fb00fb21bd80bd9f80f6077641bb209d801d987b603b640db21ad80ad9c05b039b20cd9026c006cc1eb036b203581d59e0d58095900ac87960396606581a59052c012ce0ebc1c59062c81af01e661b980b9901cc0eccf8166006643d3206981a9982a600a643930193381260226401321f180b1980c6074641a300a33c123002321e19070c0d0cc143004320c180819c1fd00fd20be901f40ef4c1bd00bd219e809e9fc03d03dd21ae906740274c11d001d207690db405b4e03681d6906b486af005a61e680abd0734015ef03340d34829a400d03f5307d403d486ea02ea701d40ed4836a40b5013530f54075486aa00aa7c3978197a0ca90254025ec115001521f2808bdc017836520b2901940e94c0a5002521e280e29e06281a290114870a030a60428082900140fe4e0fc807c901e487720372605c809c900e40f64fc1d900d920ac901640e64c1990119200c90fa407a4e1f3c07490da482d200d261d480d4902a404a4f00a4079e879241c900c930d240524809207127062402248212400903f1307c403c481cf06e27c171007121d8906c400c4c1d100d121a880a89c36783912048904440044c3e101e121b080b09e0b3c1d0902848042078260e0806090d040504e02081c0906048102020261ff00ff103f80df8ff05f8019e874f407e03be306f802f8867c413e003e387bc03bc415e202f00cf1813c023c401e03ee3c1ee00ee21b7105b801b8c1ae03ce20e700671c34e014e20d3d01380e38c18e00762053c093df0ed806d8804f40b6013630758035886ac02ac701580e58832c40960116300580f9883cc01cc786cc02cc406621d301e3d838f034c40c78347b814c024c41c6206301a31828c008c418600863f0418001887f440fa037a305e801e8877441ba00ba382740074415a202d01cd183340134401a03ea3c1ea00ea21b510ea806a8c0aa002a21e500651c34a014a20c5104280028c3f201f2207901b91f05c801c8876441b200b2304c800c887a403a4703480d4880a443920192302480448802407c4783c401c4436220b1003118744034440a2012238044078441c2206101a11828f0284418200823f80f8037840bc209e01ee183b801b8435c2023c0ae1c05c039c20ce10fb00e1ec1ec00ec21b600b61e03601d6106b08158025861e600e6103300d30e0a600c3d01308718010f60c60083d07d003d0f87680268403421ea00ea181a806a8415400543872803284094208a000a186c802c8406403a43c1a400a42092100900f10c1c400c421a200a21c044038420c210410001ec3f8037820bc01fddf817007b041d820fdc0ac180b007304198009838230003041e8207401b4182d000d043a800fbbc37b817ba0d4100a00f20c0c8034820a400241c0880108200410fc007c0c0f0037020b800381f06c004c0806043d0007bb0740034086a002a0701400e4083204090011030040078081c006c0782c00777406021d000d0181400240402003c0383800180434020a00020183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86b04b585dac120e0a87047d8d54270530d4d0bd783ab41af20c01063d839ec6512097a9de4ca0245b8233c990a8833c24793091306c9828925b930c011c6483a4413220b710bb88275c19f20db1070d8246c1636086b04b585dac16f60887060387c1c6aa138c997248b7043f560e6b05b5821ac12d6176b04ed831ec3ff609070543823ec155a3fc105a6833e46aa2214984fc837e414492e4995c4827e41bf2081f067c8289413b60bdb0fed821ac12d6176b05bd8246c160e0d7b12d082ec412c61ff505564ae2618020cf910a8833c41a9a0ead063d839ec12f6086b04b5835ac3f56091b05f58a22275130ca117e84aa264b820aac9944c21ac12d60d6b0fd58246c17d62dc11444c88441761308986d683654764208649784c24b4122537098bee8210a4e13096515b84ec26108a0dad0fc18210c1406177d0f768afc42e9e29098402839641b120da906f982fcc18660e3306058242c1cd21f689e04c2c544e620da5058049026162a09a505364a0265e820e6a9804c24ec18f61ffb0f8a83ab41aea20a09df8c20c451e12bf186d687bf410860d1d060c4b7c610022ef10580830841aca09a905a08f9c41be52ef184d6820cc3e660c330459837cc1c560aa91678c212414d934f1863d821ac3f5628f185c08300261e30c010b8d8e44410d61eeb049d8fc842e212b7187648357266e3089b054d825ac2ed61f7b07438f1046582084298b8c3004106239209f38c30cc13652e71840087ec410c208270be383a941c6a3ec104ea4b1c62eca0a6c9a38c2004135a0ac907648a88260e30c330419481c61be60bf30619838cc1816090b16104aec647620b0099d8c2584108123b18fd887e246562092104b083aa41ae231b19fa8837ca43630dad0fc18210c140635a09358ccac416013ab1864a8aac62dca0b809958c7e241b4a092107548d2c67c6208409258c38cc156538b186d68de44406209e49058c362414d13f3185808bcc61b4a0921058a49cc618423b3186b2834525663096b0fbd4ccc63f0608431e98c27f43dfa353184898200c3dd939318fa48a4c6110a17189898c21041b523e3196a882aca5c630c0105568a54418f53a3184b9835c254630a7b073d825ec14d6096b06b5830ec16760a07179082a5240630add0fc14ff4610d61faa97e8c7ffc13f20df9058f82d9c131e1f7905128b74613b6211105ed497461b920ab89ce8cee844ea129d18b8d8226c10d6096b05cd839ac3ef63ba11af04ab463ef226909968c300417c239209e68c26342ffe0d8d066f4934668c20a6d0fc5830cc3f9520d185b9835c27ea30c3304b94bd46101608b3052549d461b5a08430fc18300c1c062da09ea8c322c5aa30e3305f94d5464b4208431ed087e0a52a3086b18a8c7eac17012151860085c6c10d61eeb070d85c4417620ac11c88489461c6a0e65060a4b1461b5a0843142887e0a70a30d9305e64a146132609130b828200c5f231efd0f764de461b5a1f5d04f24ee4610021f8b0525830cc11660833040582c04184229918464826a2632308fb05c085dac16d52e918f758b044522126919b888a2444982086b0ff58386c59c209b105d8821343ea1289185ff85ffc16fe177f1308833c26e230cf1060085c6c10d61eeb0b8882b044a212d118bb582a6c19e1251186788e44652420c009488c7bac1bd621118435825ac16f6179b19f04984611363ee104b587dec774122118b8882b0417012c1192108c40268230acd06b84904618020d950434831a410860dfd05f482e04144a0e29051487e1267c33ba104348be0418d12de194d0839ea6bc30c010434838a4170129e18bc883ac263c3082106e882ac27dc3171b044d821ac12d61eeb05cd839ac45c3304104344f3861a660c2a9670c30041b2a08eb0f7582e6c2e221f11067885d8411360e4904b582ea41cd63f8091b0c2ffc4ac21f59066c8293a4ac30bff0fff85f9c11b2086690b0c3004180e0e0704b585dac123617eb04d885c441d220a6116604d186100209ad060a82854107a092106108a8825f430a4d1bd0c7c544f4334c1049d4ee861b5a0d3d065e87bb247430b1d0f764f6866d420dac96d0c244c6b4316fd0f764968651420dac9cd0c2b24168129a184b58246a63430893058e837f27d430d6b1750c7e6c10d136a19e5087bb419ba0803053188a86112609129e50c36b4163a16fd05318e28612a609129450c7cf41c7a1eec9050c20ec5e413f2184e0832525e430dad06ca831947643171d048e8210a66430a95064a85c7415ba1eec9a90c2ab44a4334c1063d4e48619e2292185c08226c12d60e6a9f10c308416012e21853583aea6c4317830fc1828741bf92a218580829b444431f330459838aa58430e690bb44d086568227c09210c21ac110d382184e482c0250431fb10bf7836fc1ae13fc186d6835f416fa178293e0c36542f760bcc95e0c7ec417fe0c1f0fdf835c25b830c01059082e024b830ead042187e0c63830e9310e0c5d4c12253ec1872a82d2c1866094a9360c234c14493ac18bc487da255830c330fc54cb061d2609129160c82042e053cc18f9982c0259831ffb1a60c21ac4983171b06784e3063f621fff06b385b9c1ae13f418fbd8bd0612d63741844d833c24e8309a504b28b5025683086b04438244a46830dd505ca82f525a831fb104d6885041ae209bf063f829b2428309ad05f78387c14d9364184c6899061c5a0aac9d20c7ec4123e0a7f06b848906708217109e20c36b4117a093d0f76491061c6a0e149c20c30042fc20b809820c30042e223f81876082e025f030c010fd582dec17020c0106d683b041a5217110f7685fac3e3a176b07038210a43030c0106d6838a412520b810f7682dac2ed608fa9140c300413b617db0435835ac3f560beb1840c5c4441030be105c04fc0610021fb105ff8307c12be1fbf1980c2c041ae23d018499834cc16e535018fd885ffc13de0abf06b84c40617fe17ff1e0082dfc2efe08ff06f783afc15a609d304894f00617fe0ed306e987f4c1bfe0a1f043f82bfc1225) (ReplayFast.packedGroup 6 0x9071a6a8358c3ef60bc304b582a1c122536b59c9a8244c160a09fd1e1a8d3043fd60e1b074d8396c3ff6090705a48210c1ac60e190be183844766b1f510bd84acd62ffe1f0d0b9f8f4d6486a3935191a8244a4a6b0b49060c4e4d61b5a08870543821ac12d609070fbd896843dda2a3586d18258a646b17c313ea8f0d67e8225a0961ac29643e9209a8921ac7cf410460d630483821ac110e091305e189f561ac63bd59a608241a57ab0c6314a88241a47ab084504d6820141cb20d89185c8e85440e2080b06b082954116620150525829b412ca2440916ac7e241b4a0840966ac25ac150d34d592d0833e41ac60bc3186acede4122520d58bff87c342e7e25a104118358c18c60b79049187ebc70aa0c3306f9833c411360a9b04b585dac1cd60e871fca8244c1a262194992ac25941d920e15075482a9413120e9c9c2ac26b43f960d2b1384829b27f2b08010600826b413121f89074e82a94170220150620829b41602096504198ab041c2921958422826b41b520ea904a28d1c41d920c51053687f2c1866088b04558270c1471289586d685ffc2efa3a15056787bf413fa2a1505e2833c42e36089b054d821ac12d6176b048387dec1d0e25a104b187bb4154609129d0aca42410892a158f7e827f47e820dad0f7682674140626a519688f792602b307105804805610021fcb0715830cc11661f8b0f99891041aca0b009ef2c5ffc43ca0db71260821ac3dd634050688487962e1a25a106d18e394122635650bc28271413d209630bcc8241c10d60d5a9c72c3004110e0c870543821ac14d6096b048382d6c1cd60963056287e6416520b809ab2c2004135a17ff048985e4c2f0a3fa5067885c6c3e36086b05358276c16b60a250fcc82de42e921faf11d283aa413a22de89fd2c37cc17e60c33071987f2c1356092b154248e96108a09ad0754826a410920a450536820ac1c660e8b07558228c157126a586f48cb4419e21f1b054d829ac2ed60b5b074385e64514b178504894c2962ffe2d7906db82824780a0a35059a822d43fbe0cdf17028c2e4159e3305195c87e2c10960c33071987f2c1a5609ab049588114105e254505088fd0419f224c1043587fec17a63c451be288914598937c584d682d8c2ffe09db0ffd82894448a0d850fd7833c41536176b12d083a1c1706091305fe8ae641a260a6d0b718259416462b709662c200418020cc5058287ba412260c870543829ac12d60b5b07358366417021749062083aa43f120b0092a2cf11417a63f4113c282c1469821ffb067882a6c2ed60e8704898891612062b049e22c33c411360a9b04b585dac3ef60e87154248116108a0a5906d487e24772127859a028ce14570b34c1072d4ce16108a17ff070c8286413120da9052c820bc69821eeb0ffd8344415323f4115824ea1612d60bda9542c26b41b5a0b630bbe87bf413fa1eed0489826742f260a6d0b7182124134a0cc3060e4ec164ed20b009582c96841705330584d6820cc3e660c33045987e2c1c560b15068a826947c0b096505364b8161be6080b0619822cc10660a4b195c488163f320d689e02ce3e4700a340594048b702480b0da5058a4e0161b2a24c10435823ac3dd60e5b056d87fec3e2217111ba0825ac1cd61f7b13bc833c419360a9b06b585dac14b60e87147882f842ec20d6912d0836b458a2084315f8827f46a6138f99260821ac3ff6374104b587dec4432277998808ede619e20e870bb582a6a46f30845052c8a6425af308010422826b42ffe2f39060287e4418120eb10639829cc1ce60c33071985ccc10661fcb05598322c3fe60c4b185c82b3c65723d3910dc82c04188228b915cc829b4133a251904178340c40721fdf1bb48337a437309ad0fc48d36412c20a39053682074108132b9840085ffc146a0b35045a87f7c78120cde945ccc644180130b98422839641b120da8979cc5ffc45d231191aac82b3c7c7239391e9ccfd0417a625a1166087e0a727309ad1d1c829b47e822b989f1cc7ec4108a0c2b1fcc8b962747317ff04ce89464105e0d030fef8e764188230391dcc8337a60733f41101cc30041b5a1eed1e2087bf417021fab0735821ac12d61ffb05438c404108539d98bff8c66419be0cf10b8d8226c1536086b04b585dac3ff61f7b07438f1044f3134d9842287e2418a20da9075485d14128a0ec90758831cc14e62b598619838cc2e160c8b076c85f626ab3084506f987fcc55d20c330b99831447b512e598400821143f960c2b0715830cc1a6608b3063982dcc3e66350105808202418a20eb09fcccbfa41a660809106849e66620225689dccc38d450312b998422836b42ffe09ed042487bb41b520a03052c820ba63330801042285ffc6e320c330419825cc1602350106288fea410120e35075887f7c1ce60d030b99820bc3fe625189b8cc5ffc1be61f8b128c820bc1a061fdf071a825941a292519842282964199209a8988cc20042ffe0a35059a822d43fbe0cdf140c8fea47831221992d087e0a783325e905808259410662ac1068a4a066108a27310fc58c3a418952fe98fe5830ac18660d33063982dcc15620cd11a804b7a63f1208491510497a6100209ad1fd482c0410661f330619822cc3f160e2b12044aba610022f29042248ba6108a0e5906c48eda41b520df30ff98c3a61866173304b9839cc72513769871a89cc24ed30c4105c04eda6108a0805072c8362473513d698400820841c420b0092b4c86c41206091294b4ccc841b5931698600836f411f226290fc18210c5d22171105c083b0410d20b9b0fcd821ac1ad60b7b044385c1c7b413fa98422831441b4a0b150fc58312c186617331ed4c25cc1ce6350112d4c20241d6139a98400821141b520df305f987fcc18660e330b99820cc12e6170b0645839cc160235010628820242fb21f31056883b625e530df30ff9830cc2e66083304b9839cc4a513d299258821025a530c010f9082e024a530b011c94cd40452530cd11894c2024156121298539838cc19152e29860085c84170126298fd5839ac16d6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fc7072b837dc193e093f0bef833bc3fbe0c3f0673828fc12120cd90fe988e0c138a27031b818c20c175d31438b8d8226c1536086b04b585dac3ff609070fbd83a1c6aa13c4386b082e2440e20da89221c21142ffe2f83072c8ec0c487a1fde97c1c2ffc2ffe1fff05678319c196a09ce91c1cb60c3e8e220296c1c211417fe17ff0fff8396476061fc7072b837dc193e093f0bef833bc3fbe0c3f0673828fc4e06370305d782de461070e8d1041cdd0412d617a3123a4dc0e4b3a300c9381ca3f4196d3b038400826b41c6a33051d0187e2c14960c33045987f2c1016210398c6826a41b520a6d05c48e082740708011bb48fcc2640717a315fa4880e17fe17ff0fff87d3c14ee0acf06338273c1b9e08cf0767838d4660a3cfd1b5687e2c18960a4b061985ccc116609730fe5839cc10163a8d1d3682d3c1a9e0b790bd183a341b0a2bf49e7eca3f4126d2cfd9d0a823f447a924fd86048a78271fb09db05124a3f6131a2dc8987ec5f7c19de0cf09fbec36b41b2a36209bbec83b41d1a0eac9dbec2dcc62ea337d84b982dcc18660d3306f9830ac74d9397d8422820241da20ab090bec31cc1ce60c330b99820cc3f961ff31d364c9f61c6a33051b5687e2c18960a4b061985ccc116609730fe5839cc10163a8d1d36839bc1b0a0e2e91dec36b41c9a0aad063d829ec1cf6097b0435829ac12d60d6b05bd82fec110e0dfb0583891d4140e25a106b18dcf41b0632ad066e8380c3dda2f3d85e18244a6e7b0dad06ca8c682767b0aad16f0836c2667b1761058848cf610d61f6a9e9ec21ac18020d950fd587cec11760b8104ca8330410692e3d8fd5821ac3ff63fc113144a8f617fe0aaf063787cfc2f460a231666490f617fe1fff1fee85f9c126a0ce69feec2ffc196a0d35051f49f7617fe1fff0433832d4149d23dd85ff87ffc3f7e0cb50b734977610660b33061985ccc199608cb1dfa4bb763f6208450419824cc18660d33063982dcc1ae20c090fc8822c271bb08f9067c838da61bb0e35130e483763ffe3f5d867c82e9a5ebb1fff047c8219a4ebb08411258829ca56bb0c7b182e825ea46bb09ad041987ccc186608b306f9838ac4a32318d05364f976100209ad041987f2c58e20b00952ec29441ac20b8918984f1761b5a1f830bc1828746a59385d86588a1343fe5305d8435835ac16f6088705038e7424f3b2b3105434ee761a060c3495cec7e3441da0aac91cec83b41d1a0aac96cec3484501a259d86f987fcc186617330419825cc5d3b0e731d464da7610d60b9b0634821a41a922180914ec221c150e086b04b582e6c1cd635e0944ec21ac13b5309d84c685eda413b0dad070e828741725371d875e8a0b24e3b0a23047a4ec761b5a0b5d05814cc763f3635e0918ec221c150e2d1d8435825ac173609070fbd8258c6dda0d629f0ec358c546a0bc30f764987610021fb10422834841cf233051b5687e2c10960c4b0525830cc1c6617330459825cc2de60d4b07398202c4ada0d709ef6c324c1ac52ded842883ac26bdb0b7b0fbd821ac12d609db054382894152609129b76c36b418d2086906ee832743dd922ed851982ccc1c66173304e58232c441928ed85d88d3041c3520ed863d839ec12f6086b04b5835ac16f6088705838281c6aa12d6d8422821e46919256d860482ac41d6217910fc887bc415e20b0107208e1b274db08010422826b446f22519052c8c6b41601246d86e882c0270db084504d6826a41d520e590524826943fda0b549dd6c7bac1bd617eb0435825ac2ed60b7b044382c1c1c0e355098d6c36a418920a6c9f56c36941c420b149b56c9cc4449926ad84b2835945a592aad869987d2a655b0dad04a9833742e052cad8400828041712224d17a8836a2615b08010fe5838ac186608b30fc587ccc1602273106b28e8b41c6d2d2d9266829b26a5b0d9504c9837f2725b2cc11fe04a4b610660b009896c2ffc2ffe36cc9f16ce9341b592e2d9eb48ecc44499262d95c682112745b3d69068a4a8b61a9a0b4d0656488b617fe0cb50f9a83b7a685b09f3058587f242e31282d9ae6821ac16f63bcc9fe6c2ffc2ffe0b7f1dd085dfa779b0dad05ff836f415fe3a4c9ee6c284c1c260cf09ae6c2ffc2ffe1ffb1d6682bfc16fe1fd3065a8ff026d9b0dbd0bbf49b3619a609129d66c2ffc1b7a0a1f043f88532799b17c304894b3361d1a0e629a66c7f0c122524cd8fe5838ac186608b30fc587ccc44992f4d848683434111a09b49da6c21141aca0821068a87e2c18960c330b99825cc1ce6292915e0485361b5a0cf1044d825ac3ef63a4d8b9e87bb2549b091304968334a449b080105808f5a44809344d873985ccc1895384d86198e8c2509b173307394c13669820b9a9026c30041b5a1fab05bd82e041a521eec95c6c5ba415d20c5907344f636135a0bff0536828f43f960c330b954c636108a0e590bc4836a25d1b080104908f8824d1b24d104d64ea363f62084506908d2341ae20ad118944d23610020845060482ac41d6209d10bc882c025e1b08451f1c830243f220eb09586c36b43ff6090704b18358c12a60b1d05c14e4361b5a1fab05b5821ac2ed60907047d8c9d24c1b24c104358241c1d4609629106c2ad413e93c0d85a98b1d2581b086b05bd89682481b17ff1852822ba501b2c3504224c036108a0e5906d4826a42f120b891a384efd61d6a1fb495fac2894750a247491fac33842fa2237496fac9da4180135f58422829643e92088504d4837cc1866097306058342c6a020a69197ac3b841a3122f5998282c0279eb24c10435831ec155a0d53163a4a3d648ea0aa30f76483d61c6a0ce49fbac2004108a0a590fa4826a46562301506f948dd61002083304d982c041aca39a09cbac2c0413a20b4098bac34cc1265217586d68968417060c6304018208c3dd92a759e3a8aed264eb1eed05518258a78eb0ea3163acbd0448e9347584358241a48eb1f7b05838968412c53075870d8d01462e20bb097dac968412c6095305c14eed61232289495dac5ffc566a0db71b5a87cf46982) (ReplayFast.packedGroup 6 0xa4b179d838d474060b15179882c243e120ea5145d87da414aa1768945dc21141a8a080505028a46a5e7709f7162d4dcee100209ad04d4836a46172318d0b8482e2473b5353b840087ec4108a09ad049283494164a096f04cf8227c122a0e350fc58212c18960c33071985ccc12e60b4b06a5839cc67b60d7105b0830241caa1ef107584cf6e3f620845040482ac41be217f1056a4e76e1002084504d682d8c58b60e351d818c2b418fa0a7d073e825f419c61763172d83504160208330499830cc1a6617b306398382c3f160dcb05b982c541d4a395b05b08924c4e81395b842285ffc70b60ce90502827325cb70801068a87e2c1866083305a582c0414820ed4962dc23bc107e0bdf15614e16e100209ad05b1825741a820b011309820cc14da0c33063e839f4107e094b071a825524b3708010fd8826b412020d01064882a4419ae0a570658838d418e60e73061985ccc3f961ff30625826a4631a0d1504ae829b25e370e65068a4dc6e108a0bf30ff9838cc2e661fb30485839cc19d20d4504028a46e12a20eb0988dc20045bc629931e158e32c14020da50490835841712091506d4829941be60bf30ff9830cc1c66173304b98342c17160e4b04d582eac15660d4b05e5824ac1ce6084105c88fbac1d1a2a6a9f75c2ffc54ba179106288fdac129a080f0f7782e7c1b7e1fbf05ef87cbc1a7e0e2d0bbc8ae727ed71fb10422826b416c60e951c95835c419ca080904ae8217414ba0ab106f885fc417e21719103882d141c0a3a6b872985b8a54d70c010422826b43ffe0d9512298f32c55860e951c95833941c5a095d042e82ab418f60e7b04bd821ac12d60d6b0fd585c6c3e7608bb05bd8221c12360a07179583604181e0b0f0fd3828dc132a0cf9041a8ecf43ec21fe10618839dc52620d769795cecac10ae179f06784ecae17fe2a331a95826dc176e24330bdb4d4ae10620cf906d84e4ae3f6209ad05b185ffc16ca30930536823f4183a0d550f7885c4c13993c2b8400821143f96082b06158984c18660e3306998310418420c7306f98382c1d160a0b04d488de41a820e410734824541a2a0ea50fca8215419d20d4505588bfcc79962ab315614f32e17fe1fff040782e7c6cc538cb85ff8852c129a080f0f7782e7c1b7e1fbf05ef8ad2e1d1a0e2d0556831ec12f6086b06b582dec110e0a0712194852e3ffe358b14098fe2c3f822c4b1db183a3448a6350b1c854b12e3ffe0a37045b82e9c182e0cb707468b62a7f1709ad058a83454134a0a6d1f2e8257418660df304d44b62e681626409ac5c2ffc7fe61fc106908ba34106609330619834cc1be60e0b050583a3448a6208b04db828dc116e0bb70bdb8305c7545208b97858d42c6e152f0b8fff8b42a6e170bff0fff8b14c446623a305f38f42e732617e69685c245c66c5350b8fff8215c4ac5390b9629888cc64163641063d825ec10d60d6b0fd582fac7b25320b85ff87ffc19ce2dc9051f4d02e18f6097b0435835ac3f560beb11204ffce4fe62ac297f9c39343f1a0ab693f9c200470660df30ff9830cc2e66083304b982a2c1ce60b01062083a345de53ef384c68305a5de708010fd882114135a2ab31b818eacc1ae20c09055883ac411a2094105c8821443f22091505528269414da099d1f59830041b5a0e2d0556831ec14f6097b06bd821ac14d60d6b0bb585c6c1b760b7b044383aec140e1fdb14d98d6cc40e61f2506528303240e70cf10600836b417fe0d9104eb82f5c12ae08f50f76838744ea135b386978852412f209ae94d9c35342e9a1775059f4face122e08f7060789ace1c5a35209d59ca4a410892ab39229838b4155a0c7b043587eac2e3608bb06dd8dccc44a62a329f99c30c42f4609b89b99c3004108a0dad0fff87c94114a0ca50fb3822dc106a080d06068de4c3fc20923046882b242f9e0885055c4a8ce18022c5305c0488ce17fe1fff043f8b7243dcd243392d089d42706708010422826b416c630b918c6826a4601a0a6d06648257413920e5d062e8245416020ea50fca8215410660a330499830cc1c660d330bd9831cc1c1617ab0505836ac1cd20ce906a282d14188a0a050702825442dc60eb1072985f341d1a0aad063d821ac2e362453060087ffc44a6365304c08d14a6ca71fff067885e7c3dce382904db4894e122e0c0f06784b14e3ffe345392d18369a48a70bff0fff823dc2ede0a1f05b38b7242e6d37938600836b43e4a0ca506d7830c418193d9385ff87ffc4482246292c9c2e9c73270cf917914a64e100209ad0fc58292c186608b3041987f2c10162e8d108148a4e13520e4105588d24e101238929249c25444b5138938604835c251270a0506744c24e135a092106b082e24122a0da905b2837cc17e60a6d0619838cc11fa0e4b05598352c12560c1d074a82104176a0d549309c20043f960e2b0619822cc1be61f33174682c0417120da89409c2004135a0d21058a83454134a3e5d0619837cc1352095d06a08b4b25bc70bff0fff8ec0c3f820d2104908ba34106609330619834cc1be60e0b05058bd8c131a09b70b9b82edc2f6e0ba7060b828dc116e36a297b1c7ffc7ac62a631db1c245c11ee336386078a58c3f4d3d638fff8215c2ede25638bcf87d9c52c734c118b1c365411d61eeb0bb087c426cc71fbf0b738b7241d6d2a6385ff87ffc60c60da705b387b9c48c70be70bf3883745e45306385ff8968c4f46087f16e4826da4f470bff1ed18287c2f6e23a3867c8cf227b472dc90b9b82edc6d4525a385ff82f5c5b920c1698d1c2ab4125a0ead06e68c3526d470e8d16e48ea8e5e46084505bc85de4166e0d3706c48201415521f491a38839a411fa1f689791cc50c19e13723840087ec4108a09ad05ff85ffc3ffe2443156187d3c14ee1f4705678319c139e0dcf04678242419b21fd3071a8cc1474061f8b06258292c186617330459825cc3de60b4b0fe5839cc10163a6d1e7e8ea3461ba0809055883ac419a217f106f882c043f020ea904148257418ba0dd49561c211417fe17ff0fff839647606))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25af9bcb85d3a735f2e2916e84a6be2e8a0da898d7c7ec4552e2f169f57c7ec4715e2a971cbe835c412e60d7319be830cc1c660df304f989cba715f0c730739885f4186617330f7987fcc4e5f082907544ecbe134a0ea51ec68c53c156a0c331c47831cc139631e10719835cc436d3e2f844683ab4155a0dcd17844e8be135a1fdd041e829b2445f08010fe5830ac1c560c330699822cc18e60b730f99886dc632d37cf843588d3a4f9f0c7b1beb839ea579f0e351982838d46d5a30dd06258a134756539cf8400820cc12e6174b0580886dc1d6a0a51075889bdc3f6932cf85bd8221c4ea13ccf848989e743dd934cf8fe5830ac18660d33063982dcc436e333697a7c35ac12f60aac93a7c5d0417020da1119e87eaa469f1ffb16a74f53e5ada347696a7c2ff43f05354f84d6821b44a1d394f8566827c2529f0d950bb04c53e135a174b076587f2c14da0ab51c474e93e16c22a4f84228302410a22f8e9e27c36b43dd617eb043585dac671d284f840087ec41ac20b6119804be3e159a0eb104f8829cc1c661f7299c7c2dec110e0e0719984b63e436e0eb09ac7c2e241ac217689cc7c8a041b0a0a2498c7c5d4c6841218f8728832c4425208389b47c3614661d268f84fe8244a751f174b178787d2a651f0ccb0565830cc1c66097305398ac3a711f09ad05ce85e7413e9208f8fe5830ac5e1f0c330699831cc16e62b0f90db82ac2661f0a2504ed88a045a1f086b0fd58b4a24a1f09ad05b182ffc2ffe1fff06368310c14860e4304a187d8c11c608a70553820dc191e0d1f0baf839fc3dfe09ff0fbf87f9c3fa60909066c832d459ee2af704ef4f7de10021fb106e883b441ae2097305b9830cc1a660c7304998c65a4def0a73071982b2a55ef0a8d197bcf3dc45ef30f106784f3de50122d28967bcc3dc3f6e24f7867c8a3da71ef0ca115684a3de1c9a3bc8987bc21146eee0e79185b8393a6eef0801185b8393c1a422f2305bc85de414de0eaf17db891dc54ee0d7305b9838cc1a660e8b04998a6dc16012a778fd8886dc1d620ab10fc88d1de15a20d70923bc7e2418a20c3907588222c7f6f3f5110db4bede10020c730539830cc1c66083305458322c536e0b010fc483144187129b784e882b24197121b78fd88d24c10892eb78528831d415960e3305398aa5c456f1fb10422829441d620c7504048e134199530b7847c8ff5c5c7a2e2918b44dcde1002083304b982c04666f1fb11d5983ac43f220d709a9bc39944a6f0bd10b7a87f345db9313784228316468593e3786d685d0c46ae0cbe931bc5ffc76ae08d6951bc210c3ff60c070703821ac12d6176b0fd585e6c2fd62e2911704ff5e3ff60c071bebc21ac12d61fab05bd85e6c5c5233e09eebc2ffc3ffe0c47065a87c9a73af0a6b05dd4a75e2ffe1fff04938235c1c1e085f04f3820bc3f5e0c2906c2836e43eb608db0435829ac17360c6b106bcb8a410d13f578600836b411120c890bd44ed5e18020d9104ab88d5e111a0e0c9eabc21142ffe0ab304858352c17960841131682d5414a20e0504e64995e10021fb1042287e2c18960c330b99820cc12e60e730580835c43f0225a89fcbc5e444eba2a969bcbc21141cb236169dcbc29a43e312b97842287f2c18560c330699831cc16e60eb104048e302632f0eb110cbc294416013e9786d6823741dba1f82934bc5c6c10d63716954bc93f4108932978400826b412e60b730619834cc1be609330615826a4631a3e16978bce5f41ae13717863d87fec66e20eac958bc5de416f2092e918bc2004135a0c730739830cc2e6608330fe587fcc42053e179c10829b25c2f0a8d14b44d85e682e3fe706ab87fdc2dde0d9f05df839fc62353417857c83a5c2eee0b6f0ff78347c62353fe7840087ec4135a2afb0baa8e39c12020d0104488324415220cd7056b85f5c19620c730739830cc2e661fcb0ff9826a46172318d0f8b829b41d923747064b4e39e100209ad16b3824941a4a1f97062f82454149608b304058c2e440f60b2e96b3c20043f6209ad1a438a69c16121f0905bb85fdc1c021fad06d4837cc17e61ff30405830cc1c6617330459825cc1716090b07398292c6b4e0d711cbe833941a2a09150fca8215411d135a7842282d84140a176894d3c7ec4135a0b631a238a29c7e4e0d6105c4836a417e60e330485823a42ed20c7d0b7c8c46a514f0b630571826fc62353f27840087ec416c627c70b7c82fbc18e20e7114c98a04c584e091504d283a943f2a085517238dc6c186609a90419825cc3f960b0104e48b502584f382704d48c634408d382786f982fcc18660e331f2e8242c11fa3ac093e3c2004135a0b63188d821f418fa0ed70bd689b1c408e09a906f9830cc10660973100382c024d8f08011723830cc10660973058089d1c1ce617330ff9826a461720ac90657821bc6e8f0979179149d1e10021fb104228eacc1ae20b6105028302419d20ab10485839041c660bf304d44b91e2f660c73070587e2c1a2a0915042a83a9451760ce89a23c7ec4135a0b630f7c825f462352047840087ec4108a09ad05b1825741a8226130580829b4428208330519824cc18fa097d0619838cc1a660c73070585e2c16e60ce51cbe835c416c228929a43c26b416c61fff063687d8c11c608370f7f87f9c5bf6247b0400820cc12e60b011403826a4617223790ba482b241d5e0a2f0537825e41a061fe106c287e641ab6086b04ed827ec3ff63c5d05124a01e3fe61733177d4801e10021fb10422825041a8209a90ff985ccc1ce63ab3153d4b7ee17120da906f987fcc186617330419825cc5df70e731d46829bc16f22f22957dc26b416c63fbb0436831b43ec608e30beb820dc3dfe0e3f071a8adec5e622cad183887e2a56f708010fd88211444f60d150fc58312c14960c330b99822cc1066097307398202c45260b00953dc35c418120ab0913dc20041aca0b010419891ee18660df3185c83abc40f7177917914feee100209ad12cd8d4ec6e760df305f987fcc10160c33071985ccc116608330fd98242c1ce6) (ReplayFast.packedGroup 6 0xbcd32908221ae6c30dad04ab8febc7c5e0887064382a1c10d60a6b04b587fec17761f7b0421985843dda0b1d0fd2823d2c2c30ae506d1898dafcc308450690838d49f42786104ab93184152e5c6110478e8bc660a261d1b56820241896284d05585718615a209d126e05318616f217a31076891d459aa3e2ebc30c3a9480c21fdd041e8e8bc4d1a0d65111750186660a261d058a8d134bc414fa19c6f9da841cca3a2f068a51e86182e3ef316e456e8670be1eeb04f5837ac2fd62e5f1e27821ac14d6096b0bb582dec17f6088706fd82c1c1c0e08430fc18dcf44ad232ad2f50506861d5a31c1055657a861d1a0c62b750c210cb1421f82bb50c7e2c18960c330b99820cc12e60e7310db9a882e5432b4b18d198a8612f60d6b05038210cbe421f82a650cb304a94174a185b997082a94308430fc183a344a4258a198d18a8fad1431fcb0615830cc1a660c7305b9886dc3e615f21863d95c8410d66020bb90cede47c5d5721863d829ec1cf6086b0535825ac16f60bfb0443837ec160e25693660574861b2a0ead074982f3449826521843585eea8a431fb10419824cc18660d33063982dcc436e2ded06b85f8866e7a0d62af10c2004108a08093d105d88610021fb110db835c4f4430eb11d598865ad44334df0400528863f6221b706b882b443e61422184008d33c787d5c218fd88967c4abe222eba10c2ffc2ffe1fff05bf85dfc124e08d704f39bf04a0430bc517915808616f6088727605ff062ffe7701066f5bf06180225111fff85d0419e2171b35e0821ac8d816bc18b8d8226c1536086b04b585dac3ff61f7b074393b029b8330dd1d1787f2c10560c2b07158823c18660e330699822cc18e6087305b987ccc751a1fd0a760c210c587e1f82ab60c5de414460d62a360c365411d61eeb199e5ab0613560dab0619834cc1be60933061597306745e3a6cb660ccab46e7a0c62ba60ce4c4108954c1860085ffc7ffe09f906fc82fe42ff208c7074b85ddc16de0def0ff78347c2fc6098f31c09d5042f1a26ff05c085b94192a0b3b04b5837ac180e17110fc187d8417fa6140baa0dde043f060bfd2ca098a042e215941860087d84c2820b81054689bfac2830801060082114135a0c4104e085f8417c20ac107608d77c179e086b052c87d6c17f61703195682674177209af0fdc87d24110a1719068582c2c18660e3306f9828cc10560b0105368312419520a2106268914aef030c010ffd8381cd502086b0bb587eac2fd60b8104e085c42c7030c0106d68365410861ffb04038301c1c0e086b0535825ac2ed61fab06758256c18760b3b0bf582e043e22171104e085d84192a0895060c85e34153a0c64b540c36b41b2a080722408301ac5030c010f759320410d616e518a8532061b5a0d9504f5837ac89030a6b04b5830ec167608950b8e83192a103084506c48201414717f018400826b42f120b8915105dc06177a4b013380c275c7f821ffb043585c6c7b994b018bff87ffce402740106cb823dc1bde0b67048483a8418020d95054689bfc170216e5064a834ec1676173b0535825ac2ed60ceb06f58301c10b61f110b888210c2ec20ec10bf487ea2e40317ff0fff8303c1d7e1ee7048483a84687e2a2cba00c5ffc3ffe34ff046b8383c13ce0ea1185b82f1419e2171b1b3f8226a7fff0d95067885c6c11360a9b0435825ac2ed608eb0f7587fec3ef60e870f888210c3f062c3f0bb04bbfe192a2ab1060049bfe3f560b6b043585dac12761ffb047d8a4fa69ff0c0106d687ffc76fe088906448245c3f4e0ea1182687ea276ff0c010fff892fc2e020da7048483a84687e297e9cbfc2ad43de9297f8546889fc7c5e08871e9f82a1a6cff086b04b582e6c3ff61f7b145f489fe1b5a0d9505468a8c4675e0ead0556824b468420e9306c98210c3ff6080706038381c10d60a6b04b585dac15d60ceb04ad830ec2f360b3b0bf582a543e221711063285d8410220a9d0fd482264183124bf959f8a02475bd28bf95ef8210a617f09310698821447bed2f3f840087ec43f220c5119804acfe151a24c11ba08f4fe10d6096b049d87fec3ef6293f84218a5a43f05213f8400820cc151625d10580498fe16e63ce105364a8fe1d5a0aad07498c63a787f0c5105804b0fe7a620dac9a1fc31ec1cf6097b0435825ac1ad60b7b059d8281c10862e170fc14af7e1b5a086906348fa5c3e3a1eec9aefc36b41b2a083b049d87fec112a0c95042185c742f1a0c649d6fc300411420b80996fc30cc1a660c7305b98a9da69bf0ab118d7891b271bf08010fe5830ac1c56208f0619834cc11660dd1063982dcc3e6631af05804b57e1c5a0a8d05564957e19a20d709cafc31ec12f6086b06b58281c659d2e5f8f7585fac10d6176b07038cb3a64bf088b0645830cc1c66097305398b63a70bf0c010630829841621205f86e689c7a7f3f0ba30f764be7e3ff60c070435825ac110e0b071ef68244a7b3f1fff04738927c6235259f842282814749d299f842287f2c18560e2b1c4f830cc1a6608b30604831cc16e61f331ed74b27e745e34cf11174927e6a9e3a2e9c4fc7ec41856208f069983b4441a12f1f95a58339a6e3f08a917ae49c7e1a5a09129d8fc20cc5dba331f8619831cc72f93d1f87288f87c1866174b1ce783ad413a2328f0fda4f87e18e60ccb153b87ed4743f0b73155683ad2643f2b4b072b4887e7f820c3f050383a341c5a2f4e9c0fc2ffc1bfe1f2705eb87c3c143e0d5f043f82bfc1d1a3def1137828fa7bdf1fb1071a83594769a0d15043887e2c18960c330b99825cc1ce6236e9d77c2ffc2ffe1fff0bbf8336413cd2cef85ff87ffc143e0cd905b34a3be17fe1fff0f87833643f4d2f6f85ff87ffc188e0cd90f934adbe3fc23b9c99b7cb8a44481236f8fd882ffc436e2bc1075882bc42de22a4f067887cfc2e360a9b043585dac18f60e871f17489be1c5a2e309e37c2004108a094106a082ac42e8a21b718d8826a27f5f0abb075d821ac14d60887053d8f8ba675f0e2d15ae82ab27b5f080118d78c7841601)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d0118d752f26108a0bff05e887d24185e1fe128c485f34f3920c330639837cc535e0ab0bce4c7ec4108a1fff05d9825cc19e60de110db835c4190a1ff0b764c25847f2d4ec985ff8ef54819264c90619825ccb9920a3f071a8fab4189655f10b998ba7418dd5cc98600838b4155a518913a78d02ac993084505ff837cc3f160da91798829641c6a6989061750326135a08330519830cc1c661f8b0bc5824545e62095d107a56d26c09208010580820cc12660c330699831ccba930b7310db961241561754985ff9a522aa931f8904248d1c28a930bff3f4494524d2931f0d0f9f9c5264a4231a2a8a4c2ffc80920c330639837cca4923a2f0615838acbe120d33045987cfc16e61f333924c86dcd7a1524984008211413521745055883ac43f0260490580824cc1a660b732c24c2ffc46de48498568831bca0933bd52af8581261882381ea024c200417fe083304b987f2c436e3a2f21c487cfc63460e7b04b582c1cad820aaf0fc49682287130bff075293224d7a23a6d0739830bc2e660c4b058a838d4d3130a3f24c4c7f841c5a51898556831ec7a7a340abf44c2ffc9d1254890f9f53a26108a1f0d2644832a41d5217451d1787f2c18560e2b0619834cc11660c7305b987cccd7a14c8986f98fedc9fa1548985ff97424be123a2f0754837cc3fe60c330b99820cc12e60e73258457c2617fe1fcb0615838ac18660d330459831cc16e61f332584cc68c751a0e7b0637825ac160e55f0ae84c2ffc63460e7b04b582c1cad8255f10557831bca21250090ff292822a213080106289d8241d520df30619820ccb411760984008e8bc1c5608b30f999682616026a0986208d3c2941308010fd894024745e1fcb0615838acd1420c330699822cc13a20ad1065982dcc3e660b0119d8835c2a01308010fd883aa41be61ff3061985ccc106609730739886dc94421f31043882744576173f18422831cc1be6088b06d485d14128a1f31069c85f62abe30b790bd18258a8be31fff3378925c41a8e0e170bd3824241d1a673118d197bc64982086b0ffd8210c547e1f82b378c2004135a1fff049283494164a0ac704e382e5c3f2e096f04cf85d9c12122af70b8f955c491e20e8d33989cf4481e148f1842285ee41cf228f70f9b503c63f62697106908ad2c113e0e35050a87e2c10960c4b0619838cc2e66097305a58352c1ce621b719ed839541d620af106b8555c6161a673134b887c3463460a9eb4b8cb7243e6d4971840087ec43ffe4c7105d085e843f42084705238242455ee0bc7074699cc41d5a0aad046685f3463462b4b17388df3c49815c71871a8399414294c718fff93ec4154e17d7041b87f9c12122af704ef83a34df62354f0f869ca84117d5fb1875285ed2df632dc90fdb53ec63ffe663104d38369c1ace16e706f38311ca76217b9179154ec63ffe6db106339af0419e15db184c682e9adb63084505b483964f36155b186d6836542e3a0864bcd8c7ffc8a620ae70746940843ffe48b1355899cc4155a6cb11fae87ffc3e1a7cb1047351ac62e3a0c630bfa85c52d5631fff12c99e2c47b3e673105569f2c6125a269706785b2c64982086b04fd87fec120e7e2104215e2c61856208f06999d28291631fc137988acfc3ffe08e71ecf888845d196f318fff8acfc11ce1f0d12c959cc672be62a0a398c20043f960c2b0715830cc1a6608b306f98382c14161f33065487d2415920e691ac782c028a631f8d28109ca82b2630c7b073d825ec10d6096b06b582dec16760a07149f5b8c663464e31873d825ac16762efeb318c3004108a09092dd09328411220e9104c883644132e0b57076b85c048f420e7907469a742c863084505b1826141d0a16e30734833f43ed1503185b083b3413e1403184228321411715fd184228281413e14fd186f987fcc186617330419825cc1ce66bd1875882144ec4173d1846683ab2a7a30df306d458f46100209ad041987f2c7c2d6dd184228c2e41b12080506f98ad6417e579d1859890882b3a3086b06dd5a746edc278d106da8ad2cc54246d0a0e8c2004108a0b01179f828cc190a0e33057987fc28da373611fd78f8bc110e0c870435829ac10761ffb071d82eec611238b1047a898dc104608631c9a5e346135a0dad05ff8255c3e1a321f062b8ad2cc5420ead055682334aec217cd049687fec100e0c070703821ac14d6096b0bb582bac13360c5b06ad82dec17f6088706758256c16760b070bf58244c1a260d93064983a4c18c60d63049185fd42f460da3056285de4192a1715054b85ca43dda08970fe082a94153a09ed07289278417fa32ad048c98a44ad227e9139c8830cc18e6177304a587cac8bc26e11057e835cc16e60d550719834cc3eaa0b2b06158adc414d97391840082114135a0b63041987f2c1a5609ab05d5829b42dc60ec915b882a141ca61f650fa282c0413521f891a585fa46108a0e59185c83624100a2070ab48c21141cc20e190b8b83964462e2a5d05b094a46652e4a20b148c2114ae221717072c83624100a409106b082d8468e20ca906f987fcc1866173304b9839cc94414091a308881c418660ca906599984468e157118400826b417fe0b69070c839849fc246110619832cc18e6177304a585cac3e560c3d057e87e742f3a0d55046a99844dc220d7305b9838cc1a660db304998e5d2dc23084510db92884180a394eb308c7e2410814611840087ec4108a09ad05b1820cc12e60a8b0fe5826ac175621b7053685b8c3f3a0a85072982ae4168a0ad104e8835c41602394f0fc4823cc10820d33075953f86108a09ad05b187ffc8bc20c3305d982a2c16961fcb04d5829b42dc61f9d0bce82a141baa0ab905688274413c145e185ff8252c3e560afd05aa5278683c20e19060c83044440941e186ca85d8412d20b1105cc82042edc32b4b072b9f98418ae62a1075682ab4119a0af504969cd841b6a57610ffd8301c10d6096b044382cec160e091306498318c1ac617f50bd185de42e2a0c95054b8225c154a1fc11e8f55d861b2a08430fc183a4c8342) (ReplayFast.packedGroup 6 0x6a8584de8313445ed72858600826f4189a2bd4a142c377c15be7aa8ae42d17c4d90b3f411e205321617fe09ff06ff8375c183e095f0fdf833fc15fe0edf06d6831349e0a0b3d055e8fd043dd94f0584008211417fe4bd91c6f9d1e497f20ed105e8831bc16f244050f9f93224a1d230bf20028e9b4acb20b01061782e941b0a7779075682334a80a0aaf3b0283ac41a8a17451e2198be2ec0b09ad05b1831cc14e60c330719825cc3de60acb06558af0410520e7504b082eb41b861f1315275501669b21f891f57510161b5a3bd506b18258c2f86082304d182e8c799d4005840082114991250e904d483aa41602174504a285e04549e3df6b5fccef54ad814bf984008211417fe3a8f22bc831cc14e60e7310be830cc1c6617330617820cc12e61ef30b8582a2c1d960c8b0ff98256416027779055685f3485f26279273c826a4155e0c6f158b839641b0a62f9a21c8273a85f3084504d697de414da08290624836a4128a50f9062885f6414720b3907618e5faa1f30bff055782b642ef27378afbcc26b41cba095d06fa5dde618020c7b04bd821ac1ad61fab05f58b4a4610173798fd8826b41d920a6d0bd283124dd920d7120188248ccaf33bd504b1515e6100208450558832c472fa17450604886dc7e0209730fc0830cca7a14e798422831cc1ce60c330b9985c2c15161ff3056c826a4148a1738b13cc2004763e0b010fc48314470ba0ea8ba3cc200417fe0a0106e88ea3cd1721f3f055a8ef54ad820aaf1d8f99ee4185e0959275c96ae4f7720c6eb3dcc85f466fa2b0ebddcc26b4eb721f230536821241d520df30ff9830cc2e66097307398a9daeb73084530dc831cc1ce60c330b9982a2c3fe60ab90522826a2c3733c6f153b827d41ae60e3304e553ae61b5a0b7906c28358c12c60823225c56ae6135a0dad05ff82324159209c90617831bc14da0b7906c2827b41ac60963225cc268c174635ed0f765a2e6108a0bff264488de4185e0959319c82ac41962174510db8394413523297055782b24139e177904828da3c18dd633985ff831cc14e60c33071985c2c15160ecb0695826ac19167a39056498f4418de0ed918c682de41b0a09cf3c1c87fe4120a0aaf0728821242fb17a39842282ffc13520ea9072c82914128a09cf33ec831bc1db20b7906c2920e4155e443984829e0e6144a398f16878276a907309ad05b18863c10920ac3053685b8c11ca0d2306fa8294c1ab967d984d685ce415720ad90f918b3c297b3084504d682d8c17fe62590f9f9322485b2504906378274415923a8f10478ca3c13520ea9075a85d14148a0ab10639830cc2e160a8b04d582ae42e720ad905ec8394410920875053683334164616e2a16cc200418025f590639830cc10660b0105d28e73c119a0ead063d839ec10d6096b0fd582cec5a523ab0afacc2004108a0b633f2c825cc1ae60b730619838cc1a660ccb0455821cc12661f4b0580978841d6a0ba50528831d41d620cb10fda85d143fa2171306d4826a4aa920c4906e15f96617fe21b735e882ac490924520ab2cc2ffc10b20b5904ac836a4135209cf061783324fe01625998d1831ec10d61fab16949b8c298b3080105ff837941a427b19042c8371416b20959066c827fc1bfe0dd70b878307c12be1fbf067f82bfc139e0c2f38cc9966442fa235d16ce8cdf4436e6bd1075888dbc77aa3ab30580831445479659985ff85f74745e0e8d3c5897c243e7d719985ff82c343e1a1f3f18d1831ec1cf6086b04b58221c160e72990bee8258c1ac60ea31e665ca6646ba337d3504820043f62084505808984c1b4a0d6105c48e9b41be60bf30619838cc2e160a8b055982104166217910628835c4547a0ad9074287d242e717b1985ff94c64121e170f04479eaa2a6335aa92e8c8317c16be7aa8ae8cdd46418861eff3d545d4668a32087d0b7f9eaa28a334919056b87f5cf5516919871a8bc6a92330dad3a7485f74745e1fcb0615838ac18660d330459831cc3f160b730f999f064161a392d33188350c168642199dea8318af83308010fd8821141b5a63e9058083694552e6ce90738825c410125e2110478ea341d6252e904689e744562e0e35050a82994725a663106a182d0c14c63e372ce88241ac7d308010fd88211475666ce90638829c418122d6d199b8823cd7a20eb1158b82504172252e9071a82854154a76e91c96917c2edd30dad06a182d0c2e860cbf0fc68258c11ea2e21068354ba6443e6631065f824fc3f1a26b2b674ca08474826630ba74d63a42fde091f3d54513a6108a0e5914c9563a6e1d20dbf053f9eaa2e1d30e8d2074543a61066331f2290503a61002446905008e4b41b5a5cc93d548350c168617430fa1824fc1c6a49690f86832fc19e2171b043587fac10760abb0ffd8241c61120e63047a85de416a149698fd88211461ba327d1f568cc1410e208090fc58312c14962657061985ccc1166097307398202c751a0ab10754833c41cde08d10ba487c6c17720a6b046d511a6fd5209391c969eaa418020dad05a1966a43e1a25210556838b419e2171b0f8d821ac14d61eeb0ffd8286c1c760bbb26d4976a4158209c11f1b576a671620a311f1b536a6180217111c8887d0419823e36bcd4c219416e959a9a8d48b674127e49890717546a610020e3515e788bd2fd530dad1c969eaa41a860b43073782de48d533bd507315eaa6786a45f0ad54c2ffc13fe0dff06eb8307c12be1fbf067f82bfc1d1a71290bee9a52410020bff302499ca4160226b3051f942a61c6a3304b054c5c6c1536086b0bb5831ec1d0e0ead102f82ab2ce530da5042282ffc77aa5cc9051f838d461ba3ead20308cc1410121f8b0625830cc2e660973073983ac4751a0c51158b8a8f2e253080105ff91524ea9266291d178823cbe120e41111787cfacc5368292024830cc18e61f8b2e149812410020b010499834ccba915c298400826b41b4a1f810624824541d62095d131f886dad053080104d682ffcb6920a0106d293b24ed422251048a828fc12ba6ec925e48e2bc7d5e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae705119afe44b421f3d074182dec10d6090704c39ff94eb2a0d052e3ac373417256c759fa082004108a1fff3d54896841ab2175905338319c46ba337d10db9412412ce08850fa48a0341be60bf30619838cc1816170b054582acc3ee6090b056c85ce415a209d11c6082c04509e0a050bc882e244c5a0841062a97f42936b1fff325a8239c2e6a1fff05468fd047882768506e2835642eb20a670633885f46172235d05f98cdf41c661f73365a9c35415cd6cb587289b74494420b613708592d6108a1fff06f298654e32a0e352ae282b9c1d1a7aa93cca824e4a6aa080905689cf54fa6a1f3d04118ede419e209130b8d83a8c10d6090706315f4d6eb2a4bd5271a82cb476f20cf112608244c3e36089b0435829ac12d61ffb048387e1c3ef6217504418334a9c6b0c0106d687ffcefaa25a10f7682674fdca0a6705019c0d410d60c7b0456824b412260c870543829ac12d616fb073582e043dca0b2905ee5c0d6110e17871526580d6120e0b070435825ac110e0e7b35ea5df5616f61f7b0435825ac18f60a8735eacbc2411594bd5856294552e7ab17c306e697354cdaa6dd504e28b1d2dbab59d50631896841d060b7b05c9821ac130d59d586d687ffc120e0d070435829ac16f60d870f7682e4c133a09fd27728319acdab0dad06ca8368c3dda0b7b0435820ec15760c7b045682fd4f3515cd584f687cf42dfa48d505c98361c14d60d0706318248ca1a948d584e29c35677aa63c4a86ac361c170e0a6b04b5829ec100e09bb045682e0c17ea0bfd0fba8e15417220c33063987cc2a6ab30dd28f2916545f0679550be183734160a09fd05c98d304130d7955b0aa82b14a2aa09ed0f9e92952a2ab7595163a58556b4aa1f3d12d08320ceb2a177b0fbd829ac12d61f8705438a932b4ab605504f69295610461efd210c8248c1d4609130443821ac19f61ffb05c182ff470aa0c3306f987e2c64aa75e539f894022c0ab0c013aca9ce54165a42190678825d43e360a6b050d82eec101a0a0d05e0828c2e72b24c10678821ac15360c7b0bb5822b41d0e2f08bacac36b41b460ea31e6751656e78a2cfcbccac7ffc12ce17a305bc8b1d2e32b1fff121e8bc7ac32b0801042282d8c2ffe1fff042c835642eb20a6706339ab0442fa0805185c8362446ba0df305f985fcc66fa0c330719834cc436e09b306798302c1a1617cb04858362c862a6dd10fc883144718237370580990c42e1a0b31046482384168208c50b8c87fc41aca0853061650c561002084505b185ffc110a1f4916ce82314a012170d062882cc4a3ca0b01109f8238447ea1f93061687fc2dc2b0bff3da2828d43e6a222d11ee834d4487a0cb50690827fc1bfe0dd70b878307c12be0cff057f83a342fa676c52ae287cfcd24a17dd3a72824b4165a72e537f28c352ffcb177905118398adfcb0bff0be191f94155e1779235451f9613b234c106ca87fac10760abb04838261c1cc609c5104e8219416a20cf4baf2c2004135a08490fc4829b41c5668a1045982744798151e585988bcfc159260e4bf72c211414b2217d237253b96108a0e59118b8b3f48dcb1f310fa483b8418a22df0a572c2de41d7172e586d68368c3f460bf52e528247416ea34c1055d5d396c9ca0dcd25e25939617fe7765055785de414463b79048983a8c8d5160e58fd8821143f227c2506b85bd96190e0a6b0bfd5dd961b5a62a504f683874143a0d1d39b283a8c61a97365840083004108a0bff3b528930410d60e5b063d8241c115a0e63046682b14138a0b790678831bc3e36089b054d829ac12d6176b0bfd87e1c1cd60e87048985e4c19a60bfd1d8e8246459fa2f83070c8398417020c4137d2831445e7e0b011a388321415a208330519830cc1c660df30745960941d516fa584229e694e74a0c33065985dcc45aa3f0106048301413e173a584d685ffc3ffe0bb305a585f2c3f96385504f0828b414da0a5d06ea5e6961002084504d68202415a21f313450831cc14da0c330764820cc4d6176a587628371412b20e630483821ac17f608870bc38ec744d9962a586d6972942eba64a4ae52c36b43dda1fbd05bd821ac3df564a586d69ac944982086b063d87bec120e08ad0fde825d416ba0cf1073187c6c15360ac5053585dac3f0e0e8713665ac961b5a4d250435828ec1b760b7b040687bb43dca3790a692c36b43df61fbd0fae833c4101a39d70f8d5a4961b5a682505968373419e2171b0f8d8226c1536086b0535825ac2ed6090705dd87e1c3ef60e8731e28244c158a0ea332e25f09612e60d730619838cc1be60e8b04d483aa4148a582586ec85ce2d04b3bd52b608ede4f78a0c631290822b417ea0cf10b8d821ac3fd60abb05a887dd2f78b17c30489824b4978b252104565cf161b121f49280458f161b5a096306b18368c1d4617c304118f33aab8b1f0d3c305971619a60c630411825d43dda0add04065c716a98a087105689288418a23471058083384168176c58b8693e82ad8b08b9055c82b6418a23470ad62c7ec4108a0a330499838cc1a660af305b9886dc1ae20c85056887fc2a98b08010fd88e8bc3fca1fcb0615838ac18660d330459832cc16e61f3306b887e44d14209d1058082584cc217b458be9836b417fe4c592aa292514161a4e4506a182d0c1bfe0ddf066c9ea12aa8b0bff048785c3c111e16f7066c97212928b0bff282287f04dc8a0dff06ef83364d5096e4587469391617fe7245382283b7c970a0dc5197b569161b5a093b048395e12e48b0bff3e2283b7c15be3c34be22c2ffc908a0aff222253116108a0e85076883b843fe144459fa0836b4167a0abd0f765211619b24e84b822c3364c309504585ff906142fba558506e2833641dbe0a8d25c255e16192a0a9506b18258c113a09dd0f7652e1650122d29271882ab46e823bd504b58258c167617f5064a5561617fe5985076f8313465ed598586d6986141a860b433d428377ac30b670122f850616990a0cd9214295a149d0b67012e425da16788245f0ab42c36b41a860b433d42dca143e42) (ReplayFast.packedGroup 6 0x1ee70fe9832d419b22a2d063d829ec1cf6097b0435829ac12d60d6b0fd5822ec16f6081b061d83aec160e0a0735ee8348411be0a8d276e5af76108a0dad074693b7411be25a10fc18210cfdba0b3f0f869a5342fbe2b6f060187f3c3dda0a590f7e8333c6c2e78b11d175fb76ad820b512ad885dd29dbb2d291e20964c2adbb0c0106d682ffc3ffe655d071285c943e4a0ca50bcb8215c19ee0d6f0bb782e7c14be0e5f06af85d7c3ebe08810fb387f4c196a6d5d074698d743e3e7149074f9a534193e575d871682ab418f6086b060d836ec101a0c0d0bd1828c2c6bb09bd2eae50d761a0a0e232e3a575764f421714b6aec7f041a421f1f05468de82cabb0bff0fff9bb3415f209f906fc85fe41d2e0d970bbb823dc16de1eef0ff78207c143e0d1f058f8378c2fc60b67167787f4c196a0e8d31ce9563415de086b0fd58356c16f641cd0fb7834843e1a694d2644833bc8f3a21490bbc82de41a5e09af33ce82f3c593e280cb3cec340ccb59479d86ca8376c3fb60a6b0bb587eec1af6798cb1cec30041b5a45ad05fe95a743f820d210fb79530416ba3c4105bd85dec11f6086b053585dac3dd60c7b0bfd82dac2e222d5f116055a76be3a17dd0f8198a741a5e25a10bbc82dec513a2148b14ec2764137a25a10f9e87dbc16f6086b074d8396c13b6214905bc826bcf0da0bcf0681833bc59fa25350ba757c76edda536d06d69c874179e0d030501833bcd23a1f6f2a608b4a43f560b6b3bbc821ac2ed60aad049d87fec120e08fb042187bb4163a46b0b48ec20043f623a2f041e87f2c10560c2b0715956b418660e330699822cc135e0c7306d982dcc3e666af4b90ec211412320a592ff687dbc745e1fcb0415830acab5a0c330719834cc135e0df305858282c110a1f490654882c416315fed86d6953045a521f210fd5831ac16d6086b053585dac13b60c7b0ffd8241c14360bbb0bfd823ec42920ead05568210c16f20a3120f685c0c655a0add0631825d41c1941ed86d68300c3faa1eed0f7e91b02eddb08453bb6953045a521fab05b5821ac2ed60e5b04ed87fec11f6214905bc85de4135e0d2f27b682964501a08850fa4837cc18660c0b06859d30416321f61053482da48d814f6d9d8482f3aeedb1f6f2ad6826bcf0da0bcf06818280c19de6d6d29b6c34bcad82177905838ea1442916d6d8600836b413b22cfd0ba7999b43dda0b7b0bbd823ec10d60a6b0bb587bac16b60b6b05c082f841b3208c10b88599b61b5a1efd04118210c100e0c070503829ac12d60d6b040d8256c1d760b0704bd8306418c6462d05565e1b6108a0a591dbe8a034110a1f4910db837cc2fe60c330699820cc19e60c0b068585c2c151617cb06c582c6414d27dad04028362486297dad869782b642ef2657504918afd2ab5b0b791901596b63fc21798a2d6d30b4a35a09bd0fc1953045a1e1ffaa8d6c7dbc1a424b2d0bee830044b421f3d05bd85dec3ef608fb0435829ac12d6176b074d8396c13b60c7b05ad8226c16d62149055682de42ef217cd0716826bc1a5e30fd05c0831041692081907309dcb4179e0be10bcc5dcb6891a3f750b9883144166251e5077090742965b0dad0fc187fec100e0c070503821ac14d6096b06b587eac1b760b7b057d8206c12b60ebb0583825ec1d5a0aad2b609a8b43dda1efd04118306418c6462d854e82fd416a208f4b516c30041b460c6304ba82e0418021ee507068370417b94c2d842285d3c1cb25ecd043587eac2e360b7b20e687dbc1a4225a10fc18201c180e0a070703829ac12d60d6b0bb5833ac160e097b0bf582ab41c5a30fd2af895b04135e0d2f0402836248e623a2f12d78b3f48b2a528d0b9882cc4a3ca17fd3f72507365a523c412a6057b3613f6434cb766c30041b5a0bff0fff982341a120889064482a241d120a17048b87ddc15ee080f068782c3c3e1e0c8f0547825b416da1fa7147787f4c196a774d0fe0834843dee0a8d38a4826f454625ef0bba6c3a34108a714905fb8ae14bb1a0a77072c92534ea9a34c121a6c31ec3ff60ead0bc183a4c7ef9754d86ca82ff4e29a0dfd0749894841d59694d871a95712929b34c104fd5c5369c9a744d1260821ac18f60ead06c9956329c9b092d04818380c155a0e77063d829ec12f6086b0535835ac3eb60bfb067582fac140e37093d465d13661aa08451260821ac3fd6175b063d87fec1d5a0843064985f742ea20e39118b825dc971a08053f488394478860b6129489b742971b235d19be886dcd7a21f0d04de87bdabb1b598d060c82c14d31a558d86ca85eec18f6798d85e683ab2b31b25212e905a63610d608870489824b46a41618da74687c0c12060c1905828244a9d1b178305cc827f45149668d8bd182de41cc57a8d8b818cab43ea6528d2572835daa51b08451806822143e920df306198342c2e321f6114a782c42891b280d10be837cc7ea22a76a446c358c12c617c31c505823617fe1fff3b06822441c2e09970fcb82d5c1dae09d705eb820dc186e0da70fe9832d419b245f104de8968418ae0b7b0fbd8348410d6096b063d82a1cbc1a2b4b27068395c3f1a0e353c308255abc1b1f0d1f178255a9c1b7e61190f5d83617fe1fff370a8269c2f4e0d670bb385b9c1bce0be70bf387f9c102e1fd32dfa87f041a4208e70b9a9a032881b0dad0fe18308c799d680d85468fd0477aa3c413b42837141b5a657906b1969141b460ea3043587bb4110e2f3cadfac7ffcb2ea17dd07469e3d411ce083d1d1787f2c10560c2b0715830cc1c660d330459831cc1b660b730f9990bd4146a243d2ae282b9ce1aa08010fd887ffc2ef20b7907338259cd5eb3a8d0bf29c712e5eb1f0504e182c4c118942f58fff925c477aa0dc50bac98f1418ce0ae70f869e2c2f1eb084506d687ffc2e6a49711fa0821641b8a0d590bac8299c18ce70d5282482b9c12ce1f4932bc8368c3dda3bd506b18230c18460e670402836241ca20ca91ea8828e2caeb0845044287d243e7159758fff926d41cce0e8d0fff9b1d4146a1735121e8239cab8a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x657916608fd0477aa0da3042188e841ac54e93860085ffc99260e8104c08235c13ae0c37047c836f441da0e8d1bbe88e74aec2092d17cf5324e1b5a08f906de9fc4c19da0aed06a182d0c3fc60e6d04f182f8c812767e305315fc4e2ffe5313070782c3cee273f5705cd85e6c10d6096b0443839ec180e0e8d154454c4e2ffe4113042f8397c1d1a3bd504b18358c1d462cc104218224c12260887043595632e22776a12e385444e988a17c90b9c5044e1b5a30b706be8a8dadc270bff0fff87c9c17ae1f0f050f821fc2fce681334f15284e1a92204cb909c7f2c18560e2b0619834cc11660c7305b987ccc436e3d6935e85104e135a0e35135683052d02708f914048b8a46e3a3ee106785004e18f62c0d315057f8e129e6fe3b9219928cc84577e386de8398ccfc70907068382c1c2e0e086b0535825ac1ad61fab076d837ec17b60c070fcd8b8a4482155e38fff8219ce48651e2bcf1d908c1c6d59e386ca8e142d3c70bff05279078ca3c76b2332115878e1d7a3e2ca0f1c2ffce4860a4eaf71c31ec1cf6097b0435825ac1ad6088705838281c85c56ae3b9219908c95461f1f3171c9484f9c542e3a44687e0af9c70ead0556823342f9a0cf9287185f7477aa24c118d18358c10d60c932ac65438e1002084506ca8d904193e0e3534d1833c42e361f1b054d821ac14d6176b0f7587fac1c360e5b04ed85eec3ff6090706cd82d6c2ff60e87154482bd46346092d074f97484179a66a3075285e0c1a260c9306c9836bc2e520bfd0b818398c144a09230ffa87c14193274a31476836c48d820b110fe082e443ea20b6930c68398413b209892dd1830cc1066170b05459ea8c15b21f45045c87ce41b520e4105f98f4a416015ba38400826b419660df30fc58252c199645e1042083aa448820b5506a085fb416020a75365182ccad3470845063c87ee42e5e0daf067885c6c10d60abb048399a8c1aa2271cb351d56341926668cbd51c2d8c13560bab1d3552a8e15422fa0b951c5f743f06084304b18358c12a622a0b651c3ad42e6608caba51c7f5413321702b251c36b417fe1fff35918350c16860813060983a9c186e0dff040b87f4c131a0cf919e48b7043f56086b04838398ad6470bff0fff9e48c17421f7104788311c1a8e09c70f9382a9c70be1fd3228193ec2f2470bff3f118c4043fa60e8705eb8287c10fe2d10bf11c2ffc3ffe662323118287c51fa0b66b311c26344465462385ff87ffcf8460da71e855288e18021f6b070d826843e820db0be11c2ffc131a742316e482f5ae847280916e088e8ac8470bff0fff85edc136e1737045b821dc1c8e0c17230182e9aff8734c10f7557f0e3ffe0e09048482e9aef870bff0bff87ffc2efe08ff04938235c1bde085f075f8279c1b6e0a0913bc9990c166a7cc2bae1c33c4ab87171b0f8d8226c1536086b0535825ac2ed61ffb048385fec3ef6247507439650a9d871fab0635839ac16d6086b0535825ac2ed61ffb048385fec150e08fb24a15f30e171a0cf924619330e19e2171b044d821ac12d60e1b07358efc4176148c396e087eac18d60e6b05b5821ac14d6096b0bb587fec120e17fb0543823ec4b424942b5a1cd3043ff60907067887c6c11360a9b0535825ac2ed617fb0fbd891d41d0e25a12ca1c244cfc860d62a4a1c258c1ac67e4304898ac3472197e4386d68224c17860b830f768280c6559664385c6833e467922dc10fd5821ac60e97243842282ffc2ffe1fff0718839e4ee060c2505e287f14fe06718306bf82dfc2efe1f7f047f8389c3eae08d705078383c13de0def0fcf8217c157e0ebf04f3833c42e36089b0435825ac120e1f7b18a185ffc146a08b5059a8337c3fbe0d212ae285cfc4b420c8d31e25c60e17fe1fff04848269c1b4e17a70fd38359c16ce17670fb385b9c3dce0de705f385f9c3fce08170423833c42e36089b0435825ac120e1f7b18a1828d42e6a243d0f968239c1a4255c5057389684c7897f038bff87ffc188e090904935dc0e18020bff0bff87ffcf2060c81054087dc411e20c47049382c9c3e4e0ea71eeb8bdbc70be1fd322f89140e581a1eeabc81c2ffc2ffe1fff2d018211c148e0947046383b1c184e0e27069385c9c194e0cd92301c7f4c196a7aa8ad01c211416c60bff0bff87ffca27a0d7f05bf85dfc3efe08ff0fab8235c141e0e0f04f7837bc3f3e085f055f83afc13ce3aef249e828d4116a0b35066f87f7c1a42694d3b6285cfc17a60c8d28be85f74745e083d0fee87f2c10560c2b0515838ac18660e33069985ccc11660c7304458262c11560af3058583a2c1d560b73050587c2c3e6621b7327e8be0c1cb248d531de822bc5e1a7f7d0402836243f5e0ed90fec9cbd4ab5964fd85b4829a491aa63bd0bff822bc5e1a7f7d0fd790df4faf97f7d840087ec4108a0b632a62821c4190a0ad1251095b1418a208a3062982c0419c21ff0a1bec3614ab597d7d842285ffc105e0a592cbe87ebc16f255ad05c28f4d2b2fb08452a62822143e9232f4a8bec5ffce77a08af12069eef4159e2a7505bc87ebcb0fa082f1260821ac19f61ffb04838f0d47e820dad3a3e87bb414063bb505c15d1f613da1efd05c182ff4120620d4ac3ec20043f62217d1dbe8d7d43e92280d10db821c43f220df311d887cc4186609d114965eef6108a0e59167e8edf4c37973bd851185de4ab7963bd867885c6c1136086b04b58241c3ef6573caadedc6f410d609072b609ff943e7a32353aca5c6f616f625a113ea586f6100244e911ae9caf41dc20ae11a808a13c4c260b011d3682e241b4a17911a585caf610021fb104d688d74ce7a0b0113098358417120da51d36891041be60bf304b2830cc1c660a6d060582acc1a9608fd042082d543de23d56ab9ec9684ad81673d84d682d8c46f208c906b2837cc1c2a0c3304d2826cc16961fcb069582aac14da0b410bfe8357413a2234106298328a927b0bd31e1a9d082a27b0bff0fff95b74129a0d4d05a685d343e9a0d570bab87fdc181e16ef06cf85e7c177e17bf043f839fc12fe) (ReplayFast.packedGroup 6 0xdff05eb87c3c143e0d5f043f833fc2fce41e3048487d64115240b3051a890f411f217d31b8e9deac3f823d690410820cc146609330599830cc1c660d330b99831cc3f160af304f983a2c13960b730f858232c436e0e8d0fd88211417fe4fab24359c3543e7e0ea525d9521ae17fe0e6537d587cfc156a6cb3129b82abadf570ea538d953eae17fe47aabbd5c3a3417fe7dab23d5c31bcf75755f12dd5c241c2e0e086b06b587eac3f362e291af05f6ae17fe0af535b987cfcc78a09070b83821ac1ad61fab0fcd8b8a410d26cb30557906aedd560833196f824cadd5760ab2905952ac18e60a730739830cc1c66173304b985c2c15160b4b0ba585f2c13561f730625886dcff1554ab84d68a9dc12e60c330fc58285412ca70ab8536942ae13da204cb055c20043f621fcb06158823c699e0c33069982b4416020c7305b98aa5c1ae14b2b8fff87f4cc6160da70fd382d9c3ece1ee706f38205c8a55552b8fff9c90c10cd452ba8a5828d4487a093538a5822a46e3e08d906de96d2c84e61fff3915830ac1c56208f0699822cc16e61f333ba59bf2ae4571fff2c15824cc1a660b7326158c20c12cd4c2b8fff8a9dcf4e60e67057387e34c779582b8fff93f2c5c5a1f8b0619825cc436e774b05589bf2ed1660966a7e5c7ffc6106096716b69af2c436e68b305585af2e10020c0104d6836b43ffe097306b9830cc1c661f8b07459632c16020da5388982854d6e60a6504b283a3415ce0a6d276198f1413da0bed05c08241c1a0e17073479821ac14d60d6b0733832ec1b760b7b057d8361c3f366cb30f769bbcc3e820da30b968bd32b197084504d68359413a20a150558826941c8a0a6d05ce87e741571774b8fff886dcd7a20ae70fc68820ab6970c730539839cc18660e330b99820cc12e6170b054582d2c2e9617cb0fe5826ac3ee60c4b1eb4886dcfc95714bb92189f72a29740b305e287f145e457e4b8400830043ffe1755071a8b8b42fba3a2f11b08219c6e3e428b04b39512c1b4a0ea5058082b9c18821f8d276182e02a8971fff38899e5cc15ce0c8d10415a12e17fe17ff0fff82bfc16fe630b05f35fe2e135a0bff0bff87ffcd5160a1f043f833fc2efe17e720f182424115240b3051a890f45c5a17dd0be99da2ce2260a153cb9825943e7e0c8d053698f1413da09070b83821ac1ad61fab102687e6c41ad768b840087ec4108a09ad05b185ffcf7e56a8b8fff90a2ce4865c8b31858219a851708a92f859b22ab91717ff30995b22e3ffe0bd306de9a22c487a630b05b387b9c5e45688b8bff87ffc1bde0ebf04f39d084166a1fdeaf85c5ffc2eaa0e35171685f7417a64b0b3185837bc1d7e7d0aa585c7ffc16ce1ee73e8558c2e12120cb520595f42e10021fb10422826b416c617ff0fff9f02c1afe09e73df9826b42ffe7113050a9e5cc12ca173f0646829b49d8663c504f68b8a4120e17070435835ac409a2ea0a905c200418020da51d825f02e1b5a600b067885c6c113631430435825ac3e5a1f7b123a9570c15462b0d0f765802e10021fb10422826b416c617ff2059922cc196a41f33df9c26941b4a0be5053682c041b3a0b9d05e482744765e0cb9055c82b64188a0a85064285b8c145a0d710766833543f22179504f8507ce3ffe71133cb998acadde708010600836b43ffe2d6d16fa82c041b4a0b810460833043e8217a904c49a3cc1cce0d490f768368c5e9a0bdd05968220c86ba6034b479c211418a260f306a283ac2c1e709ad06288a9dc64be2b9704b9828e418661f8b058a828541bda3e04b5b9c2004135a0ea539099e9ccf2e62d6d3b10825cc16e60c33069987e2c3e967e72bcb9c2004135a0c730739830cc2e66174b06259f9ce1d6a0b15050a8359412ca0b010536837b45d6d7a738422820cc8a420c33040482b4418e60ab0a139c7ec4108a1fff0fe08f5a4104208330519824cc16660c330719834cc2e660c730fc582bcc13e60e8b05b987c2c436e52b307529aacc12ce71b3074692ecef3660d3107288214415b20d712018832141246173904b185d247d421706bcd9c7ec4116225dd05688d042e3671fb10422826b444a20bd104588394410a20ad906b8900c43f9a0c8505ce9444ad5670e8d2af893b0cf96552b38fff98ace15ce1f8d386a5f2ce2e0e0d6b198e5b2cead8209070b83821ac1ad61f9b06349284c10d168b39ea787ec2916717ff0fff835fc196a0de6a059c2ffc2ffe76330be282094620208870543821ac12d61eeb05cd839ac3ef65d332a998217c3fa60d5eae99c2ffc2ffe0dff0fe9823faaa6717ff0fff978cc3fa60927046b8383c13ce41333099dc90c109d413397148ff3445c15e3385ff85ffc9c6717d30bbf5d8ce17fe17ff0fff908cc1bfe0d5f057f85dfc2fce41e30fac9b84a846717ff37e99c90c3f1e098f058b85d1c189e0b8f11b08213c129e0c7715a583a347e822cc1200989684dd416fd3846c836b43ffe40d32ce9833b415da0d4305a18304c1d4e0c37040b823e41b7a0a63048382c1c96a6086b04b587eac1bd6336eace9c7ffcada60cc706cb823dc2ede081f05b3823e4429209db1fe88e6baada70dad0fff92b4c3eda08ed05939494a95a70c0106d685ffc89a61f2506528215c10be088125a983a34aeb964d38fea91b0289a717ff38698383c11f20dbd3b895c34e96a60dbd15a59d08281a717ff0fff8289c2eae0c0f0bcf83afc2f7e097f0f738a8b411f227cea5a9c30043ffe5553064082a04188e0b2707538e17c11f23bacaaa9c36b42ffe1fff31c99e94c19da0aed06a182d0c3fc60c3707368278c17c608ff040b832fc11f21f8d3bf15e94e1b5a1fff2e2987db411da525384eb82f9c11f20dbd20895714e1b7a08f93a295314e751e3b2eba29c5ffc90a60857042f83a7c3f1a5ee318d15214e180217ff23c983a041d22099106c88235c2e020957107687e348da147938bff87ffce7260e0f37e08279ae727699318268fd5ac72717ff0fff836d49d260da70fd387d9c13ce0be7040b823e4b3270dbd34c9c36b41d1a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x582705768350c16860c13061b839b413c60be306ff823e41b7a4092ac13dd51cdc2568278bff823fc1c1e0def075f8c4b4e8417fc78bff87ffc2f8a31012e998221c150e086b04b587bac17360e6b0fbd85f4c11ae0e0f20998279abb8f0c0105ff87ffc161a5e472aa39871c1b020b470f8782a3c3f4e1fd33aa35871e17fe6ec706ff8357cdc256ec78fe99b31c1b8e08570bb785e7c3ebe0cf10b8d82a6c10d6176b063d87fec1d0e0dbd15445b31e3ffe77470fb8823c4188e0ea71c2f87bac17d617eb0435835ac2ed60b7b0443825ec1c0e3ba115445dd1e3ffe4b4706d382d9c3dce08173cdd8964a968f754704098304c186e5d4726a3821daba8f1f7906508cf229a8f0e3121195d51ee90e4286aaa3c5ffc3ffe08ff04938235c1c1e0def042f83afc13ce38f73cdd836dabc8f7b873b239722cef8576478fff9711c3fa6524706e38215c2ede179f3a2387d9aa48f1fff37f18219c2e8e6786ae23c2ffc1bfe0d5f34f15d11e18020dad33c3838942e4a1f25065283b1c2f2e0cf706b782e7c14be175f0faf822041ada6ae305c759e1edfc6094f303d5ee1e18020dad05ff85ffc3ffe0d8104448322415120b47048b823dc181e0e0f0f8782a3c3e020b6d0fd3831dc3fa67487392187bdc146e0aa1067c833c42e36086b0f758386c18f631630b8885ec4155a5c070bea8c022850f77013f1d934ec18ae1ef7261d5d21e910e0af904cb87ddc2dde30b737f183a3a910f6f070fcb82bdc16de0d9f185b9bf8c1b1d6f07ad8382244142e0e9706ab8c2dcdfc60d16ad83c30041b5a707b06848222419120a8907448251c122e08f704078303c1a1e0c8f0f8082db4c7f60b0d13599f01ce7f60cf10b8d87c6c1536086b053585dac13b60c7b2f6691b042ff60e87075682ab42ea674a311e45f01ee7f65c07867885c6c3e360a9b0435829ac2ed61eeb072d8276c18f61ffb0b7582d6c2ff60e8705568aa24c31a0811058896fec2f0617530b8156fee13fa1fe913608244ae7f70cf93185828dac7f7447b063b9c90c146e417b0fe0833e41c9a46fb129082ab4c3f60cf10b8d821acc9a65eccb0fdc33c42e360a9b3054821ac2ed65d210ffd83a1cf9f546fb8422837dc1c6a6cfb0fdc835dc6e82096b066d8fccaf9f71783287d88702d9f76f7b075682ab459825f7b0bee8dc8c81f617830ba98c354a1f70b0515c28306281f70e931dbc8bc22bef73b7915445bdee18f60a7b073d825ec10d60a6b04b5835ac1ab6088704ad82c1c140e72a31b91942a474061f8b0525830cc11661fcb04058e9b41cee4e8d30c68240c4d1e0842a0bdcb3041c9a0cf10b8d87c6c1536086b053585dac3dd60e5b063d8c58c2dd60b5b074385c44155a2a8930c6820443faa60a92e9085e0a88f7487b0fbc83284609a0ba8a43dd08cc146d707bafdd981eaa0f70e31203d581ee51fa7fbaa03dce37451ed7fbba1199e78abf7708a9206991eec1b2e3a89205985cda8f7730b7060083a44132279bb060b87de41942216104d88386c1a36086b06b582dec3f363ba1145f5e6ee1c6240b2acddc300417fe1fff064087dc411e20c47059387c9cfe063bad1c2f5daeed0960c0105ff85ffc3ffe4cbb2c5d8260411ae0bd706d387f4c196a770123b58315a99770bff0bff87ffc188e0927318587c9ab1770af50600836b417fe17ff0fff9ccec2e4a1f250bb785e7c10be0d5f0fb3832d4d6764b2b0f8f5acee151a0bbd2eae5ccee17fe17ff0fff9d4ec1c1e1f0f318587e9a9a771fff309d5d4ee17fe1fff047c95f6c9076603b251d9f8eccc76087f309dc7b9cac7608debf1dc2ffc3ffe0a1f05b387dbcac77222d3b80598ee3ffe7c3b05ff83b7c189a623aa51dc2ffc1b7a17bd076f588ee3ffe543b3e1dd30ec11ce17351a7f530ee1212222d185b550ee17fe1fff0bf383b7c1212222d197b520ee17fe17ff05e9938cac0770bff0bff87ffc2efe09e7066f822d4ff8157db8600826b41b5a0bff0bff87ffc8ed60d7f0bbf837bc1d7e09e718969b22c17a674210baa838d497364ec33dd58b8a43f5e60db04109ad6c134a0ea5040a85cfc499a63c505368241c160e170704ce821ac12d60d6b06dd82dec17f60c070fcd87bb418d208690f8e82e04170617c106e0828a4655a17030ba982432c1b717ff35b985cfcc78a6cb3048385c1c115e086b06b587e6c83560868b5adc7ec4108a17ff1eb4820cc14660933059987ccc18660e33069985ccc11660c730bb98222c3f1608ab074582dcc3e160e2b10db96e6c2e7e63c536598241c2e0e08af0435835ac16f61f9b0634821a4131217493fcd834c415a20d710602828e4a15609ad06d6829b41386099d281887bb412922f82bfcdc2114135a2edd064282ae4f7360bad05ce9104af73770ab04d656e6e3f624bb3042252e6e3f62084504d685ffcf836749b064685cfc1d4a6b731eb48208410660a33049982ccc18660e33069985ccc18e609f3074583aac16e61f0b10db9e6cc1ca20851069882b641ae24031064285ce41cba17c9045183b84105a5ac4ba4dc2004135a0e6505e89dc6ce226299f3b509a464134a0da507529d06c14da0b010f9188bb2ee371fb104d682d8c7ad20e210410820cc14660933059987ccc18660e33069985ccc116617b3063987e2c12960af304f983a2c13960b7306d587c2c11960e2b10db9beac116222ed055a87c8c2e463537053685b8c12a209a5076687df415e20b54be0dc5ffc3f5e5bab06469506ae8370dd126295506e100217ff0b9f83a94e4260af50bd18298c11865ceb29f59e5ccbc425beb058083594142a1f8b0619825cce4915beb8fd88aa5c456e3a1f06b854fae3f62084505b1820cc1466093305999148418660e33069985ccc10120c730fc58332c13e60b0b0505836ac11960ab11d59828541d6a08d106f882fc412ca5fb114eb87f24199a16e30ffe8c4dc772d5ceb85b185ffc3f823d69114e820cc12660b330619834cc2e660ccb06d58232c1d6a5fb1063a833341ca216e3045785e4c6999476b85ff87ffc9656) (ReplayFast.packedGroup 6 0xcf1043c8a7443f5d488f85ff85ffc1d1a177eb047c2ffc2ffe4f0f0bbf83934fa1d4f0f8bff9a43ce0ee0def075f920ec171a7fb6b587d078c961f0e4d3cf15cc3e17fe1fff0f879c1dc3f4d7d0f8be99603aba1f1fff348783094178a1fc5048494c5c17ce1f2d38875a43e2ffe51f7042f5c43e17fe1fff25079addc487a09092fe185d543f4e0b670f7385f9ce2960cf106de9e03a941f0bff0bff87ffc2efe08ff0707837bc1d7e09e7207382cd419e2312d3c07daa5cab85580f85ff85ffc8fee0b7f0bbf823fc11ae0e0f06f78217c1d7e3aef2073823e4ff6d47f785ff981dcf0ee6b7728fb97bdc1b8a531736fb9c1dc10fe65f6b6fbc7ffca4ee0ba71b8f9c52acbef0bff383b87c3c143e71f7253b85edae3ef08f920f1547de17fe1fff06af9c1dc3ecd5ef785ff87ffcf5ee1fa705b387b9c17ce5d76bd7bc2ffce0ee09ff0b938375c2e1e1f0f060f8287c12be1fbf043f82bfcb6ee4a770bdb9078c11521f59171483a843f560b6b076f821ac2ed60907047d9878c92ee76bb0f8698f143e7d5b77b33b98ddad6ef0bff0fff837fce0ee0816b1bbc2ffc3ffe6d772ebbdfedc2fcd6d7785ff9c1dc2f6e41e30fac8dc7419e2171b168e8226a92ef084506d682ffc14f208790557831bcb7560d6304b18308c7f3d667785ff949dce0ee1f0f06af929de19f234052661549de17fe1fff0fd382d9c3ece1ee705f385f9c102e1fd3067c9fedaf0ef0bff0fff82f5c1b4e7077866c832d4a62d607797b78f75ca62d7fb7a55b996dccf6e70d517b78f75cb37567b78bff87ffc124e09e71d779d084166a40e727618b8a4463a5f370be18358c120e086b38de596de1b7a25a105bd87dec10d6096b063d82a1cfd6e3aef20735fadecd6e4e1707568bdbc1b9a3cf5048959adec9ae714b04c1824d48f2e79e2a55bd915c95ae7737298b9935c786a17ff0fff912dc13ce40e706509330a896f0935279b922dc1d4675c2a45bc365448ea096304b5980d410f60bccaf9bc244cd52e0cf0a79bc7b8ceb8577378fff88d845ede3aef066c835642eb208d904d385e9c2ece0de70ff38211c14ce0c671e1a9e4dc126a0e2d11de5e4de3ffe49d7054185cd411ce7637271b87b8c1d4609631a3a9c0d29c6f603704895d8de108a1fff04438e4d410d60e1b04838358cabe208c306118259c1cce1fb9281b82e44a102088b0645830cc1c6608330fe582fcc5d1a5cc0a81bd288c2f616037a7eb821ac16f63bd51f0e836b29faf08450fff8386c18f6090704b18358cabe20da3046191034192609670733822b43f720d890ffa82ec41b621fc105c89925c7aa25080a4ebc8ef4125a0dad32bc8b3041b46494d1dea8fd043dda0d631b9e82f0c1b06091337b285c0a95af1fff3e6b8336411b2552b05d35f35ea62e64d73c6b836f481ce714b3cf15935e2ffe3dd704935e35e108a1fff24ab88f74196a1735049a8269c2f4e0d670bb387f9c108e08e7057382e9caa561f0d0454962ec14f2087907338259cef2e695706828244c1346247504b1825ac10f659e3301a5a55ef32e4b96a4abc21142ffe1fff0fbf8389c3eae0a0f04f787e7c157e09e72073980ec2e7e0db7045487c34b1760a79043c822bc3f5e5bab04b18358c13460ba322065915e2ffe1fff066283b14a62e5f9704938279c81ce312d059a9725abf2f3dd7049a8f034d68577978443821ac120e55f0a3cbc263419f23c3513069ad0a972f0a2515fa8276c17b617db0435825ac1ad60b7b05fd8221c160e0a072ca15e65e144a09db06ed82f6c2fb6086b0535825ac1ad60b7b05fd8221c1bf60b0705039625c1ac6373d17da5aa5e1b5a171b044d821ac12d62b0d0fbd8a3d2b92f0cf10b8d9570c10d63c0d1c7e5925e108a0a590fa4832a2b12f0dad05128afd417b617db04b5835ac160e0a0706b19f90c12260aa317c88bed28e2f0bff0bff87ffc15fe0b7f065a82f9aa62f0dad05ff85ffc3ffe4e170bb687db411da0a13070982c9c13ae0aff05bf82f9c12125e1706279c90c49ee0bb6af0bce3dcc6160bb6a70bc5ffce02e0c2505e29fc0cd82e08ff046b8383c1bde085f075f9039ce8423f411fe65b05e17fe1fff04848369c3f4e0b670fb387b9c2fce081717915c05ebb8e43a720739899c8ace73670fe99379cf7ce08f70bb79bf8c131d7be78fff94f9cfbce085732f387d9aa7cf1fff048b9979c3f4d7de7b7f19578c162e65e6a6f3c303c2f3e6fe30fc75979e18024ce730f383604e90e72670550833e4a6cd61e78600836b4d9ce0e250b9287c94194a0ec70bcb833dc1ade0b9f052f85d7c11020d6d05c792a8c3e3e098d31715b39edfc6507aa673d6d9cf3c6724305c79d21ce4ce2af71e20823ec2ed60b6b16949fd9a81cf5c8b2cb35fd9ec4ce456739b39e78c3fa6724305c79d21c96ce7266adb3c31dce4860a36a5b3db214a9817367bab383002a6cf0c0107189659cc4ce45670fe99e59ceacf0c8105409bf8c2e8d456785ff9859af2cf496730535659e2ffe0e0f3be15259e17fe626720b39859e3e1e5c46a0b3ca58c120a0cf10b8d82a6c10d6176b0f758396c13b60c7b07439719c3e2172678f7b9bf8c2f1d626786d6833b415da5fe2ae33c30041b5a48673a438f344155a33c92dfd8222415120c18a433c30041b5a0e250b9287c94194a16ed076385e5c19ee0d6f05cf8297c2ebe088106b682e3c9546098d3e7187c7a874f0c0106d682ffc2ffe1fff04549b49c1c4a16ed07638371c2f2e0857067b835bc2ede0b9f0bcf8217c1abe175f0faf822041ada1f670fe990c9cf64e0ca1305399c9cff862963067885c441c9209050b8d87c6c10d60a6b05cd8276c1b360ba9051283a643e5160a7867885c6c10d61feb070d831ec131a77211d9a59c9e131a0c3114765ec9e108a08b72c5d821e41b5e0dbd074694122864f17b90fbc9daec116d6d2785ff85ffce24e09270f9383a9c3fa659bb0fbc908cc1c8d712785ff87ffcff8e682725138369c3f4e0b670f7385f9c102e59930fff87de484660ba6a513c36b417fe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x76bb06db5753e17fe23dd32a79c1dce3ee17b6b2a7c7ffcbf1e09a70bd38359c2ece1fe704239daec174d414f8bff87ffca09e464f04f39743c1d1a7d0eb327dc52c961d464fa0279413cc49e40e72e879c1dcd61e7d0eb127c2ffc2ffe690f2fc79013ca09e08a927c78309412120a0904889c43c2efe0b0d2d475413e2ffe7877046b5013e2ffe730f070757e3e2ffe6b77047f53e3e2ffe690f241d9603cfb1e2e290fd5821ac13b6214924479c1dc1d7e2808bec7d823c108a0bff34879603c161a5a8f04ff85c9c1bae170f060f8287c12be1fbf043f85edced760cf11b8e829e410f2171b05578da7418dd5a8f842285ffcd21e70770fbf8389c3eae0a0f04f7837bc3f3e0abf075f836dced76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x580f04549c90ce0ee309cbc67d013ca62e4717326b9053c2f720bc50be29603c161a774f33279039aee9f17ff2fc7822a43ef25d4f0fbf8389c3eae0a0f04f787e7c157e) (ReplayFast.packedGroup 0 0x1fff3c6787f14104a23611d779603c115272432ed882ffcf19e1fc5041288d8475de))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 38 ||| pos 60 ||| pos 66 ||| neg 77 ||| pos 78 ||| pos 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| pos 60 ||| pos 66 ||| neg 77 ||| pos 78 ||| pos 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| pos 60 ||| pos 66 ||| neg 77 ||| pos 78 ||| pos 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125)) (b38 : f 38 = true) (b60 : f 60 = false) (b66 : f 66 = false) (b77 : f 77 = true) (b78 : f 78 = false) (b79 : f 79 = false) (b96 : f 96 = true) (b107 : f 107 = true) (b124 : f 124 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 120, 132, 155, 156, 158, 193, 215, 249, 251] := by
    by_contra hno
    have : (neg 38 ||| pos 60 ||| pos 66 ||| neg 77 ||| pos 78 ||| pos 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 77 : Nat) ||| 2 ^ 120 ||| 2 ^ 132 ||| 2 ^ 155 ||| 2 ^ 156 ||| 2 ^ 158 ||| 2 ^ 193 ||| 2 ^ 215 ||| 2 ^ 249 ||| 2 ^ 251).testBit k = false
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h132 : (2 ^ 132 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h156 : (2 ^ 156 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h158 : (2 ^ 158 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h251 : (2 ^ 251 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h77, h120, h132, h155, h156, h158, h193, h215, h249, h251]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 156/2=78 by decide, show 156%2=0 by decide] at ek; simp [b78] at ek
  · rw [show 158/2=79 by decide, show 158%2=0 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek

end Packed313Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L1Proof : Packed313Bank.R2.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [sh]
    simp only [List.append_assoc,jumpsRun,stepRun,lastRun]
    decide
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [←eq,cnt] at h
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed313Bank.L1Data.last (assign p) (Packed313Bank.L1Data.link m extraU0 extraU1 extraU2 extraU3)
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b78 : assign p 78 = false := by
    rw [show (78 : Nat) = CertH5.slot 13 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (13, false, false) (by decide)).mp ⟨i, (coord (q i) 13 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b79 : assign p 79 = false := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (14, false, false) (by decide)).mp ⟨i, (coord (q i) 14 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b125 : assign p 125 = true := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed313Bank.L1Data.block (assign p) result b38 b60 b66 b77 b78 b79 b96 b107 b124 b125


namespace Packed313Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7fe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 125) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 125)) (b125 : f 125 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [250] := by
    by_contra hno
    have : (pos 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 250).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 250/2=125 by decide, show 250%2=0 by decide] at ek; simp [b125] at ek

end Packed313Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L2Proof : Packed313Bank.R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [sh]
    simp only [List.append_assoc,jumpsRun,stepRun,lastRun]
    decide
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [←eq,cnt] at h
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed313Bank.L2Data.last (assign p) (Packed313Bank.L2Data.link m extraU0 extraU1 extraU2 extraU3)
  have b125 : assign p 125 = false := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (60, false, false) (by decide)).mp ⟨i, (coord (q i) 60 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed313Bank.L2Data.block (assign p) result b125


namespace Packed313Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 77 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 77) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 77)) (b77 : f 77 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [154] := by
    by_contra hno
    have : (pos 77).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 154).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 154/2=77 by decide, show 154%2=0 by decide] at ek; simp [b77] at ek

end Packed313Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L3Proof : Packed313Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [sh]
    simp only [List.append_assoc,jumpsRun,stepRun,lastRun]
    decide
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [←eq,cnt] at h
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed313Bank.L3Data.last (assign p) (Packed313Bank.L3Data.link m extraU0 extraU1 extraU2 extraU3)
  have b77 : assign p 77 = false := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (12, false, false) (by decide)).mp ⟨i, (coord (q i) 12 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed313Bank.L3Data.block (assign p) result b77


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 :=
  (Packed313Bank.R0.main (Packed313Bank.R1.main (Packed313Bank.R2.main Packed313Bank.L0Proof Packed313Bank.L1Proof) Packed313Bank.L2Proof) Packed313Bank.L3Proof)
