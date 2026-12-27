import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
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

namespace CertH5.Sinz
open Wedge Q7.OrbitH5 CertH5
def badCols : List Nat := [3, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 39, 40, 43, 45, 46, 51, 53, 54, 57, 58]
def kCap : Nat := 5
def holeVar (i : Nat) : Nat := 281 + i
def sVar (i j : Nat) : Nat := 303 + 5 * i + j
def multE1 (z : Nat) : Nat := (adjacent 31 z).toNat

theorem chargeE1 (w l : List Nat) :
    l.countP (fun z => decide (0 < multE1 z)) +
    l.countP (fun z => !w.contains z && decide (multE1 z = 0)) ≤
      missing w l + (l.filter w.contains).countP (adjacent 31) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,multE1,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 31 z) with a|a <;>
      simp only [a,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false,
        if_pos (by decide : (0 : Nat) < 1),
        if_neg (by decide : ¬ (0 : Nat) < 0),
        if_pos (by decide : (0 : Nat) = 0),
        if_neg (by decide : ¬ (1 : Nat) = 0)] <;> omega

theorem badCols_bound {p : Path} {w d} (h : Sheet p 5 w d) (hp0 : 31 ∈ d) :
    badCols.countP (fun x => !w.contains x) ≤ kCap := by
  have nine : missing w (columns false) ≤ 9 := by
    have a := (h.capacity.2 false).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns; rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := chargeE1 w (columns false)
  have cov : (columns false).countP (fun z => decide (0 < multE1 z)) = 6 := by decide +kernel
  have deg : ((columns false).filter w.contains).countP (adjacent 31) ≤ 2 :=
    Nat.le_trans (Wedge.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
  have sub : badCols.filter (fun x => !w.contains x) ⊆
      (columns false).filter (fun z => !w.contains z && decide (multE1 z = 0)) := by
    intro x hx
    simp only [List.mem_filter, Bool.and_eq_true] at hx ⊢
    have hm : x ∈ columns false ∧ multE1 x = 0 := by
      have : ∀ y ∈ badCols, y ∈ columns false ∧ multE1 y = 0 := by decide
      exact this x hx.1
    exact ⟨hm.1, hx.2, decide_eq_true hm.2⟩
  have nd : (badCols.filter (fun x => !w.contains x)).Nodup :=
    (show badCols.Nodup by decide).sublist List.filter_sublist
  have le1 := List.Nodup.length_le_of_subset nd sub
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at le1
  unfold kCap; omega

def prefCount (w : List Nat) (i : Nat) : Nat :=
  (badCols.take (i + 1)).countP (fun x => !w.contains x)

theorem prefCount_succ (w : List Nat) (i : Nat) (hi : i + 1 < badCols.length) :
    prefCount w (i + 1) = prefCount w i + (if !w.contains (badCols.getD (i + 1) 0) then 1 else 0) := by
  unfold prefCount
  rw [List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
  have hg : badCols.getD (i + 1) 0 = badCols[i + 1] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hg]

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  have hsub := (List.take_sublist (i + 1) badCols).filter (fun x => !w.contains x)
  simpa only [List.countP_eq_length_filter] using hsub.length_le

noncomputable def extAssign (p : Path) (w : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n
  else if n < 303 then !w.contains (badCols.getD (n - 281) 0)
  else decide (((n - 303) % 5) + 1 ≤ prefCount w ((n - 303) / 5))

theorem ext_hole (p : Path) (w : List Nat) (i : Nat) (hi : i < 22) :
    extAssign p w (holeVar i) = !w.contains (badCols.getD i 0) := by
  unfold extAssign holeVar; rw [if_neg (by omega), if_pos (by omega), show 281 + i - 281 = i by omega]

theorem ext_s (p : Path) (w : List Nat) (i j : Nat) (hj : j < 5) :
    extAssign p w (sVar i j) = decide (j + 1 ≤ prefCount w i) := by
  unfold extAssign sVar
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (303 + 5 * i + j - 303) % 5 = j := by omega
  have h2 : (303 + 5 * i + j - 303) / 5 = i := by omega
  rw [h1, h2]

structure SinzModel (p : Path) (w : List Nat) : Prop where
  ph : Physical w p
  bound : badCols.countP (fun x => !w.contains x) ≤ kCap

namespace SinzModel
variable {p : Path} {w : List Nat} (sz : SinzModel p w)
include sz

set_option maxRecDepth 32768 in
theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    exact Bool.noConfusion (h2.symm.trans tk)
  refine ⟨k, tk, ?_⟩
  unfold extAssign; rw [if_pos (by omega)]; exact ek

theorem holeEC (i : Nat) (hi : i < 22) :
    Valid (extAssign p w) (pos (slot (badCols.getD i 0) 0) ||| pos (slot (badCols.getD i 0) 1) ||| pos (holeVar i)) := by
  by_cases hw : w.contains (badCols.getD i 0) = true
  · have hlt : badCols.getD i 0 < 64 := by
      have : ∀ idx < 22, badCols.getD idx 0 < 64 := by decide
      exact this i hi
    have hpr : present (assign p) (badCols.getD i 0) :=
      (sz.ph.present_iff hlt).mpr (List.contains_iff_mem.mp hw)
    rcases hpr with h0 | h1
    · apply left; apply left; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h0
    · apply left; apply right; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h1
  · apply right; apply posOk; rw [ext_hole p w i hi]
    rcases Bool.eq_false_or_eq_true (w.contains (badCols.getD i 0)) with ht | hf
    · exact (hw ht).elim
    · simp only [hf, Bool.not_false]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : (!w.contains (badCols.getD 0 0)) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by
      unfold prefCount
      rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
      simp only [h0, if_true]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount
    rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
    split <;> omega
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply posOk; rw [ext_s p w i 0 (by decide)]
    have hs := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hs
    simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scPropC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ j < 5) :
    Valid (extAssign p w) (neg (sVar (i - 1) j) ||| pos (sVar i j)) := by
  by_cases hs : j + 1 ≤ prefCount w (i - 1)
  · apply right; apply posOk; rw [ext_s p w i j h.2.2]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    simp; omega
  · apply left; apply negOk; rw [ext_s p w (i - 1) j h.2.2]; simp [hs]

theorem scIncC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ 1 ≤ j ∧ j < 5) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) (j - 1)) ||| pos (sVar i j)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · by_cases hs : j ≤ prefCount w (i - 1)
    · apply right; apply posOk; rw [ext_s p w i j h.2.2.2]
      have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
      rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
      simp; omega
    · apply left; apply right; apply negOk; rw [ext_s p w (i - 1) (j - 1) (by omega)]
      rw [show j - 1 + 1 = j by omega]; simp [hs]
  · apply left; apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scCapC (i : Nat) (hi : 1 ≤ i ∧ i < 22) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) 4)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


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


namespace Packed32Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(31,false,true),(35,true,false),(11,false,true),(21,true,false),(25,false,false),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(31,false,false),(35,true,false),(11,false,true),(21,true,false),(25,false,false),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R0


namespace Packed32Bank.R1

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(19,false,true),(31,false,true),(35,true,false),(11,false,true),(21,true,false),(25,false,false),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(19,false,false),(31,false,true),(35,true,false),(11,false,true),(21,true,false),(25,false,false),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R1

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 2348867587) (leaf 1275158531))) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (leaf 10939883651) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 12645390409731) (leaf 21441483431939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 110512261243017)))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 42332338626565) (leaf 42333143965709))))) (.fork (.fork (.fork (leaf 42333143932933) (.fork (leaf 81000834017453136196747268) (leaf 112711552868493))) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 119690002524450360552145028) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 81605370723245044522893318)) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857))) (.fork (leaf 9346855575561) (.fork (leaf 44531361898505) (leaf 44533509398543))))) (.fork (.fork (.fork (leaf 44533509398541) (leaf 44533509398537)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120900256599710839184916616))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 117108525703317))) (.fork (leaf 117108257235077) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 47830836387863)) (.fork (leaf 47830433718279) (.fork (leaf 47830836371463) (leaf 47832447049751)))) (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 100615582834823) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119309428007063))) (.fork (leaf 119309428007061) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))))) (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515))))) (.fork (.fork (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 51129237069837))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731)))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293649) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 1351717))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125905424130181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 88859811120685952419553314))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 31338833174537))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))) (.fork (.fork (.fork (.fork (leaf 101716168319113) (leaf 128104984289417)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 130304812884139) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131403384971431)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131404458746027) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 35737416622121) (.fork (leaf 35737416622097) (leaf 35737416572945))) (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 132504104607913)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642742935)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953542185) (leaf 66524816023605))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 46734412128261)))))) (.fork (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279))))) (.fork (.fork (.fork (leaf 56630687948871) (.fork (leaf 98531217785703672605851654) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127007083520135) (leaf 127007486173319)))) (.fork (.fork (leaf 137221566992414602499211398) (.fork (leaf 119310502125765) (leaf 128107668906183))) (.fork (leaf 128107668906181) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 59928820162629) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)))))) (.fork (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 122609439695047) (leaf 131405532717255))) (.fork (leaf 113813078204559) (.fork (leaf 131405532684431) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 53331750412365)))) (.fork (.fork (leaf 53331750412305) (.fork (leaf 53331750395921) (leaf 114912858317001))) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178579145)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995625029)))) (.fork (.fork (leaf 64327672045651) (.fork (leaf 51132995624981) (leaf 64327135158341))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 134704470204565)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 52232641470535) (leaf 65427317907539))) (.fork (leaf 52232641470487) (.fork (leaf 65426781003799) (leaf 65427317907527)))))) (.fork (.fork (.fork (.fork (leaf 65427317907479) (leaf 103367511432038939215151174)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526963769431))) (.fork (leaf 53332287348761) (.fork (leaf 66526963769429) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (leaf 136903761928345) (.fork (leaf 142662397308512430458568904) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717709) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972))))) (.fork (.fork (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699514015))) (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051153)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 16309330147) (.fork (leaf 15369789603) (leaf 15772475619))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15772442819)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500754985) (leaf 66527500738601))) (.fork (leaf 108807456308923179341512744) (.fork (leaf 132506789404873) (leaf 132506789404841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 128108608430249)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627146567755)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 110016824881924623630630956))) (.fork (leaf 110016382146554406048989228) (.fork (leaf 139104396091621) (leaf 132507057823949)))))) (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845)))) (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 110621361578709332567834702))) (.fork (leaf 110620845065368920025317422) (.fork (leaf 140203907735783) (leaf 132507192058063))))) (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (leaf 132507191861423) (.fork (leaf 131407143362735) (leaf 141303419363565)))) (.fork (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 141303419314385))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 151125025727869210456785076)))))) (.fork (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 140204444672231) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440055) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393857718))) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971))) (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))) (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4227337)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4276505))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4276535)))))) (.fork (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4276551))) (.fork (leaf 4211019) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4276585)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4227445) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4407687) (.fork (leaf 4424077) (leaf 4440461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4424089) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4489627))) (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4407711)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4407735))) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (leaf 4407763)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4424153) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 483339)))))) (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080021523))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 13422362643) (leaf 13422977096)))))) (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 11543470124)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 136351119769646))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 12080341044)))) (.fork (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))))) (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 14698332214)))) (.fork (.fork (leaf 12214689846) (.fork (leaf 131953610063926) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))))) (.fork (.fork (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 116561923440716))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 131955086458956)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))))) (.fork (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))))) (.fork (.fork (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144))))) (.fork (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 469803011) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (.fork (leaf 4496351235) (leaf 9329221763))) (.fork (leaf 13087563907) (.fork (leaf 77524764762243) (leaf 81922811273347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 39033669476355) (leaf 39034206347267)))) (.fork (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (leaf 22541666164743) (.fork (leaf 22541666164741) (leaf 84122371432583))))) (.fork (.fork (.fork (leaf 84122371432581) (.fork (leaf 110511187435657) (leaf 23641312026627))) (.fork (leaf 86321394720901) (.fork (leaf 119691183116071077963448452) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 44531361882121) (leaf 120900256599719085723467912))) (.fork (leaf 29139004465157) (.fork (leaf 117108525670533) (leaf 47832446984199)))))) (.fork (.fork (.fork (.fork (leaf 88520954929301) (leaf 84122774184073)) (.fork (leaf 101715094446217) (.fork (leaf 123318403422882320981606548) (leaf 1946378251)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959644171) (leaf 33537051025421))) (.fork (leaf 103914386186389) (.fork (leaf 106113677861009) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 125905692565637) (.fork (leaf 126945623585576177102004386) (leaf 126945623585573977877397636))) (.fork (leaf 30239724216359) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 127005338427527) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 57727112224777) (leaf 89464347826477860678582308))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408739961713229964)) (.fork (leaf 105015105904807) (.fork (leaf 129968307051481475121987726) (leaf 1450033)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 132504104607889) (leaf 33538661834789))) (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 34638307680295))))) (.fork (.fork (.fork (leaf 65424633258023) (leaf 93694038668630720082395158)) (.fork (leaf 101717107859607) (.fork (leaf 132386453901670706190794902) (leaf 35737953558569)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 12953575601) (leaf 12953559217))) (.fork (leaf 12953526449) (.fork (leaf 54430859288579) (leaf 97926681115943860034904130)))))) (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 117111747289221)) (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 56630687883271)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 128107132035269) (leaf 128106595131529))) (.fork (leaf 128107668971721) (.fork (leaf 59928820162573) (leaf 130306155323589))))) (.fork (.fork (.fork (leaf 114912724033677) (.fork (leaf 130306960662733) (leaf 121510062301325))) (.fork (leaf 130306155323533) (.fork (leaf 130306960629901) (leaf 52232104534031)))) (.fork (.fork (leaf 61028197523471) (.fork (leaf 122609573945487) (leaf 122609439694991))) (.fork (leaf 139639713815581685712470158) (.fork (leaf 132505178546321) (leaf 48933972254741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 141453323896930263274913940)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 67626072629275) (leaf 1810525)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 70925010329693))) (.fork (leaf 6778806307) (.fork (leaf 7718330403) (leaf 6644326435))))) (.fork (.fork (.fork (leaf 64328745918563) (.fork (leaf 64328209031237) (leaf 128108474425509))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643239) (leaf 108807751488355205487820872))) (.fork (leaf 136905372803303) (.fork (leaf 136905372803301) (leaf 147498100627510491568734376)))))) (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004481728683)) (.fork (leaf 139104127393965) (.fork (leaf 110621361578709332567638062) (leaf 132507192107217)))) (.fork (.fork (leaf 132507057856721) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005018599635) (.fork (leaf 68727329169461) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 140204310323383))) (.fork (leaf 66528440295513) (.fork (leaf 113643749955258445950943288) (leaf 136905775554793)))) (.fork (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825207992) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 68727731888189) (leaf 140204578693311)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227333) (leaf 4276485)) (.fork (leaf 4210959) (.fork (leaf 4260113) (leaf 4227349)))) (.fork (.fork (leaf 4292893) (.fork (leaf 4292895) (leaf 4309291))) (.fork (leaf 4292911) (.fork (leaf 4325683) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4358455) (leaf 4292927)) (.fork (leaf 4260167) (.fork (leaf 4292939) (leaf 4325715)))) (.fork (.fork (leaf 4342103) (.fork (leaf 4292957) (leaf 4243811))) (.fork (leaf 4309347) (.fork (leaf 4211047) (leaf 4227437)))))) (.fork (.fork (.fork (.fork (leaf 4292973) (leaf 4292975)) (.fork (leaf 4325755) (.fork (leaf 4260223) (leaf 4292991)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4424069) (leaf 4440453))) (.fork (leaf 4456857) (.fork (leaf 4440475) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4424093) (.fork (leaf 4456863) (leaf 4506029))) (.fork (leaf 4489647) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4424125) (leaf 4506059))) (.fork (leaf 4489679) (.fork (leaf 4440531) (leaf 4473299))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473305) (leaf 4489695)) (.fork (leaf 4424165) (.fork (leaf 4424169) (leaf 4522493)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 12214255627))) (.fork (leaf 286739) (.fork (leaf 11274616851) (leaf 11275493416))))) (.fork (.fork (.fork (leaf 745491) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))))) (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 116559507521576)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736)))) (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 100067101294636))))) (.fork (.fork (.fork (leaf 116559775957036) (.fork (leaf 11677491246) (leaf 116559910174766))) (.fork (leaf 11677818926) (.fork (leaf 100067638165556) (leaf 12214296630)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 12214558774))) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 192))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨extraU0, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [27, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x2d60cd6826b403583d5b0756035686ab41558055b872b032b4095a08ac00ad87cb03cb40e58365bc1658065a1d2d06960296c1258025a1e2d07160316e1a2c0a2d0116870b030b6042c082d00160fe6f83f301f34379a0bcc03cd8773037340b9a19cc09cdc03983d9a0ecd03660d66c1598059a1ccc0ccde04cc08cd006687d303d36074c1b4d05a680d30753706a602a68253402983c9b07260326869302937e024c1c4d0626811302136004c1f8d07c681e306e3705c601c6876341b180b1b0cc604c6806307a3783a301a34351a0a8c028d872303234091a088c008dc3e181e1a070d0d860586c06183a1a0d0c050df04860086878341c180c1b0d060506808343818181b810302034001a1ff40ff581fd06fd417e807ebc3be81bea05f50cfa04fac03e83dea0ef5037a0d7ae0af402f50e7a833d013d608f400f50fba07bafe07741b7505ba80dd075d60d7405750cba825d005d70f3a073a819d434e814eb013a0e3a831d011d7821d001d43f6a0fb407b586ed02ed4076a1db40db5c0b68336a09b500da0f5ac1d680d6a1ab40ab5f015a0e5a832d40968116b005a0f9a83cd40e68366b82cd00cd43a6a0d340535824d004d43c681c6bc0c68346a0a35011a0e1ac1868086a0835001a0feae0fd407d50dea82f500f561dd40dd502ea0ceafc13a803aa1ed5076a036ac35a815aa02d50e6a066ae04d408d5006a87d503d5607541b5505aa01aaf0eaa06aa8155412a802ab0f2a072a8195434a814ab80950715418aa04540855801507e541f280f2be1b940b9501ca8765036560594199504ca806507a57074a034a86a541528052b0e4a064a812502257802507c541e2a07141b1582c500c543a2a0d140515c1228022a1e15070a030ac3428142a02141c15fe0c140415040a800507f960fe407e50df282f900f970ef206f28179433c813cb00f20f7283b901b9786b902b9405ca1ce40ce581390239401ca1f640f65c0ec836ca0b6501b20eb2c1ac80aca19640965f00b20f32839940cc834cb053201328719418c808cb8219001943f4a0fa407a586e902e9407483b4bc1b480b4a19a504d200d2c3d481d4a06a50d520552e02a41ca5065281290229600a41f2507920392fc3648164a03250e920692c0a48124a01250f120712e06241a2505128089070960c24042504120012f0fe207e281f143788178b01e20ee2837140b88338b8271007143d8a0ec406c586b102b140588398be0cc404c50462803107d160f4407450da282d100d170ea206a2815141288028b0f220722819106917829100914388a0c4404458211001143f0a0f840785c3708170a03850ec206c2c0b08330a09840185fc3d081d0a06850d420542c0508390a0c8502420442e00841f05078281c106c160b0403050e820682f02820482804143c081c0b03020d02828140408380b830101014100a00041ff983fe01fe437f017f3e03f81df906fc817e067e609f801f90f7c83be01be70d7c057c80be439f019f3027c047c803e07de783de01de436f20b780379875e035e40af219780979c02f03cf20e79033c0d3cc14f004f21c780c79f811e021e400f21fb80fb981ee06ee4177203b81db9c1b700b7219b904dc00dcc3d701d7206b81ab9e0ab802b90e5c832e012e608b800b90f9c83ce01ce70d9c059c80ce43a701a73029c049c804e078e7c1c700c721a39051c011cc387018720439041c001ce1fd80fd903ec86f602f6603d81dd906ec02ecf0cec04ec807643db01db3036c0d6c82b600b670e6c066c8136411b001b30fac07ac81d606d67fc16b006b21d5906ac02acc12b002b21e59072c032ce1a580a59012c87160316604580859002c0fccf07cc03cc86e64173007330ecc06cc8166433301333806607a641d3206981a9982a600a6439301933e04980899004c87c603c6607181b19058c80c607467068c028c8246402303c33070c030c868602867808607064183204180819800607fa41fd207e81be9c17d007d21de906f402f4c33d013d201e81ee9f83ba01ba435d20ae802e9873a033a409d208e800e9c3ed01ed207690db405b4c06d03ad20d680569e1968096900b4879a039a606681a690534809a071a706340234821a400d03f5307d403d486ea02ea7c07503b520da902d40cd4c135003521ea907540354e1aa80aa90154872a032a604a808a900540f94f0794039486ca4165006530e940694814a412500253878a038a40c521a280a29808a070a418500853f820a000a43f920fc807c986f202f2407921dc80dc9c0b90339209c900e40f64c1d900d921ac80ac9e02c81cc9066481320232600c81f4907a481d206d2705a401a4875241a900a9304a400a4879203927c0c9034920a4901240e24c18900892084900240fc4e0f8807890dc482e200e261d880d8902c40cc4f04c400c487a241d100d130d44054480a243910191381220222401121f080f0981c206c2416100613f0e84068481424121002130f0407048182434101413808207024181204080809800207fc41fe00fe3c37e017e203f10ef806f8c0be033e209f100f80f78e0ef006f10d7882bc00bc61cf00cf102780478f803c07dc41ee207701b7182dc00dc43ae20d700571c32e012e201710f380738c0ce034e20a700271e1c700c710238821c001c61fb00fb103d80dd8e0bb003b10ed8836c016c619b009b100d80f58ff0758035886ac4156005630e580658812c41160016387cc03cc40e621b300b3180cc074c41a600a63c126002621e3107180318c3460146202310e180618e04300831001887f403f4607d01bd105e801e8f8774037440ba219d009d1807407b441da206d01ad1c15a005a21cd106680268c11a001a21f500f51e07501b5105a880d4075460d50055104a8805407947072803288694414a004a30e280628811402147e00501f9107c881e406e460b9003910ec88364016470cc804c8806443d201d2303480d4882a400a4787240324409220890009187c403c440e221b100b11c06203a220d1102880488c02203c220e100611f0d080508808443820182302080408800443fc01fc381f806f8417c203e01de183780178433c013c3c03c03dc20ee103700d70c15c005c21ce106700270e08e000e10fb083d801d861b600b6101b00eb0fe0d6005610cb08258005861e600e61033086980298701300e308318408c010c300300fd083e801e8786e802e8407421da00da1816806684134201a01ea1c1d400d421aa105500150c3940194204a008a1f00500f9083c840e40364305900190874841a400a438248004843c420e20062186880288404403843c18400842082100100fe0c1f800f821bc105e001e0e1dc00dc102e086700270601c01ec107600360fc3580158202c10e600660c0980118200c10fa007a0e07401b4105a080d0075060d40054104a000a0f0f200720819043480148301200e208310408801083801007e041f0207801b8182e000e043b001b03e0580198104c0806007a060e8006810d4082a000a070e40064081204110001030f80078081c006c0782c000c043a020d0005018240004043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2571046c8c9a460d208bd1334c335413ba1f9c9534c22543da932698600895c411b23069066a87dd418420aa105204c1a618020bed042a831546f531f9d0bf48290277530b250ff1822cc19660b129ed4c300417da0be906f487e7413320a4098d4c7bcc1be61fb304b982c6c11d6212904f64aaa618021f6106b082902795308130bf18e8c458c217429c54c5b347c9128a986f687f8c143a0e1d05894bca613020b21066849ca63efa0dde9d94c23f43eed2b298fff8379419ce0cd70bbb831bc193e099f0bcf8317c7b912129848487f8c1cda0a6d1314c5a24155a0b129514c266c3f360a5b06cd8216c1cb61f4706938291c5c023d489014c266c3f360a5b06cd8216c1cb61f4706938291c6b013dc99dc88f324123e25c986008fc042ec2280098e4c8004148121c9848487f8c12160b1b0b4482c4c3e5a0c231f6848b266da20b0c9e64c30045e220a4104cd87e6c14b60d9b042d8396c3e8e0d2705238b804123e0df51f0448d2614da39889ea4c37d46b012d498fd9839cc1216394984f987dac629309ed1b2487bb27c930a5b10808a9226c9309090b68891243da12a4984cd87e6c1b36085b0be38349c5d2124498494833242d11284984238bfc44093085b061d8ef825f130c01041d830ec1b36085b06ed87e6c7b130e090438829026b130c6d04368e62612121fe30656822b47d131689058987c2c16e6089a9d44c5ea416492a89845682c4a6513308905048a02411e2083b1eb08366c2f8e2e909844c376c3fb60d9b072d8389c144e2e909d84c24243fc60b6b0bb587ecc18e6090b058d87aac2d120b130556820d27c1335d11ac04b82617da1fb912b882364198617e915b84882612a63c0985e982c4a58130bed0b6a87b5414aa35909404c342414120e090478885825fe30c01068485e1c108e0a4706cd8216c1cb60ddb061d8296c14120e090fd8821c4169208f105204dbc617da0cbb0fa38fdc255e30c010bc38291c1b360e5b06ed832ec14b60e09046c883c63f820a409fb8c2b0c1986377192b88236415ba2b71845e87e7266e30c0106ed832ec141216a112b8c7ee43eb1397186cd8216c1bb60bfb061d85b5477c21ea105044e9c62daa1ed5066182b0c3e7a0cdd0fce4d1c618021f4706638366c10b6099b041d82f6c3ff62cb093d8c30042f0e084705238366c10b60e5b06ed82fec18760a5b16584c6c618020e27069385c9c1b36085b072d8376c17f61f9b051d8b2c63daa0a411df088cc271630d9b0fa34a2c6180217c706138289c1b360c5b072d8266c100e1fdb14c048cc610420e089e98c300417b61ffb1298c28243d4216d49498c7d1c198e0d9b042d85e1c1c4e082718704e8c613361f9b052d8366c10b60e5b0be38349c148e30e09418c7cb42e5a20318b44825b416252fd1848482c941b520ba90b444af463fc609ab058d87ed414da0b129ae8c5ee4131d25d18596827b4106a27810bb5487463f660b1a9f68c2c3413da36d18fd5831cc2ed53ad186928279255a30b4d1b888c9444f2224d113f04d3461b360e269268c7d3412be091f06fa8ed44144e3211072d8fe8445013b5192a88fe8414120ddb06cd85e1c1c4e2e9092a8ce44442a23d1111f082d0a42a30c010bc38291c1b360e5b06ed8296c5021325185728ef8410760c3b051d8366c10b60e5b0fa38211c2e4e358106fa8247a4f232b911dc8c2584123d2b919ec889f8267230c530f9187e727b23299112c889c426b2316950fce496467922389117484a646180217c706cd8266c7e212e9185f68204c2fc60be304518328c40c20c529e48c30041a4e085b0fcd8fc4271230c0105238396c14b63f1185208bc462ec2091e9b88c2ecc4e231f4d04af4ec4612c2176105204cc461b36083b1df04f44617da17e305f18328c44c13911860087d1c198e0d9b042d8266c10760bdb05208ef845fc13211860085f1c144e0d9b072d8266c3fb6281197f08290260230c6504e285a227fc3085b0fcd4bf861c12087113f0c5d343e3d3be1868487ea410d20b4891f0c300417da08130bf182f8c48c21f53046e8314c3f3a0e270693832f41b36085b05fd87e6c2e9a0a41048f87c7c2ec21e95056a4c3867cc208129070c204c3e8e0cc706cd8216c2f0e0e2704138f18246c30e030fce4f5861a120e270b938366c1cb60ddb051d8c68242c31fb105a44f98617c626611b30c28cc18a5266185f685f8c17c61f231130c5cf43f393c618bf18b18648c21f5306294918617da17e305f18237440c30a630fce4fe8618020d09047887a842e9a091f0f8f85b5417f6080706cd8316c107617db18d0c2d243f620e089f50c7f8c18d60b1b05268ea8610da0b129550c2fb4102616f5048f82c7c18aa2ec11a9085e0c1b060c53068182b0c3e8e0cc706cd8216c2f0e1ffb0fce8b486192a0cd49a90c2c94198608c7066385e6c10b616db05ed828243fe20b4d0f66837341a621f1f04af82acc18e20909059287f8c2e920bcf07028348c3e1a17ab0fd587ecc18e6090b058d85dac143616890b71831b41746244105764bb0618020bed04098328415e208f10b508b50419861f4706638366c10b60b0706c385e1c128e1ffb0fba8e10419aa0e33064a87af43f392d4186848204c2f06084306298340c15861f4705638366c18b6083b0bbd85bec16920d250fa282792688316a10fac491062e5a0b129c20c30042eda0ca1047887a8416da1f749bc0c240c3f392781863987aaa77030d830fce4ae0617da081307018340c5a012d81863685a226b030ac31e408330a73030cf105a44a60614820e09041087b527d030c0106e085f041c121ed51540c5f6c65030c5b040348a063fb60a089e40c360c17da08130fce8280c2f060c529840c5e0c1a060c529f80c2fb41cfa1fbd0fce49c0617da081305618330c12060b031680c7e7413060c529280c300417da0de905f48e00242030e5b05234f8061ce60b0a9700c204c3d660db306294e80618020bed046c87d641bd20be9064c82a6470031f9d1400c290460030a471000c396c14b5) (ReplayFast.packedGroup 6 0x9d705eb85b5c6baa2a8113cc4f7561b36178710f44d756181208e504044e75617da081304fe837f4117e0c3f13cc82fd43ff624b90fa14cb5617f60d9b0bc38389c5c0221e8926aceae45f3138d584b78855461ab0e61106ac300417da16e70b6b8347c11ee0adf04ef821f412fa0b611c004d55610021ed1071082b4252ab1fff1aca85b7a42ab0bed0b7385b5c1a3e08f7056f8277c2ebe087d0f82825f47e2934558fff821fc11fa08de942ac5d0c1a7209d8902ac5d0c7f2b0b0306294be5617da2571046c82a6478312b95854c87e72672b0c07072d826ea7b2b0de905204b656152216889acac7ffc2e2e0b3705f7821fc16fa2a949f4ac5e8c16252e9586cd829ea6d2b0df5134aceae450923798954ac2fb43ffe09ff048787e7c3efe0cbf0b6f87c1419c20a7d1f8aca1243f392f15865d8366c1af52715840082d041a821778998ac200413020a610bd987ecc11e525158fd98242a722b2e15188a4a456538a2114988ac2ef43e392115974c820027c2b0ad90b9c4b8561bda0c59061e87e62742b1f1b1dd44a856156216c8990ac5d1413b1221586cd85e1a782b34d117004b0563fc609ed0f76884a47fca096d15448a7927fcb09090ff185a24155a0ac9066482c4c15a21fd3041982e44187217991ed24a79612120b0904948244415a12ee584008242416d608eb0fd9825cc2f66090b06f9826042d1208110f684a396158630e5848385e6c118d3f65862985e0c118537658f6885b44182230b895b2c210c57b13365859482f1416253d65868485ca4195209e492b2c2fb410260ca304518b40242cb0d090f6482f2413c93665840985f8c17c63d110451828cc108e2c6586298d19610b60d269232c5f1c184e0d9b062d8266c2f0e1ebb19f44de961212090b05458bae42d1133a5844182b7411b13da5859285ecc14e61fb30739820ac3e3629f890d2c5c0c2e861f4706638366c10b6099b1952c5e1c2d7633e89e52c5c0c13b12ca585f685e1c3f0e0d9b0bcd85f1c178e0be30b9e87d8a6e4b3f69066349c96608a3325054b8a6e2664b0bed04098909413fa0dfd068b85a74152636d905f1898942e8636258bdc8293a4c4b1f4706638366c10b60dc705ed89ee43ec534258fd9820aa484b0c010684881e413c20be10fc08362410922ac518e28c224141233d9174885f1c1b361edb0b784e716130229c58fd985eca638b17870fc38366c2f360ddb04ed85bc414112ac584098f114418a178706cd85f1c2fc60be304518398c18a520c599ac894e43f8e08270bcd8216c18f60b7b057d8d5142f7208669aa2c204c680a08130b898309413ca08c51380837d42dcd26458ba985dac18e60a9a9922c2fb43d3222189e22c389c1a4e0d9b042d85f1c108e25389822c30041a12096505728c7e41bc20be1068b82a5c3f02270519ac8c6142f8e0d9b07138f212630b0bed0bf182f8c5d220ca3071387e741b360abd065d895c2790b3d490b734b216162621d105b549216164a1f79066582b2c3f660c73058d830ac53f1270585f68204c2f0e1f8704238366c2f36085b065d85f1c11760e7b0693895c42fc60be3055e8228c18a60e630519822e41b312c0584fa895a2680b0c53195c8219a700b0b250ff187bcc1be61fb304b982c6c1c563ba9058987b1418c923f984258292c3f660e73058d828ac53f33ba906324c7e617da081314dc8db6477c2083b061d828ec1b36085b072d87d1c108e17271748827f41bfa1742907cc7ffc13fe171705f787dfc6db23d79103c889e477c13d7986008204c3dca16b304d98314c1c4e0d270b938366c10b60e5b06ed87e6c14763e98913cc30ec1476085b072d8211c72b138798bc38abc41b363370903ccbfc44d313fb98fff87df419fa16de93dcc342414120e090578833c43f622f8905a44d6e62d321e991bd44e6e610b6084694dcc2fb410260dc31b6c85f8a5d730e6d05944dae612960b4b1fac4eae617f633111ecc4cae61606174505ec4f2e63dda0e6d1c5c4d2e6177a2958925cc216c198d38b984f688d243dd930b98400824241322169104c085ecc14e61fb3073987bcc16161ed11a9cc28442d11253985f682f8c7db217e2989ccde042e852139860083824141217b105788290274730df51ea485b5418aa34709e1cc5db42d2a0ca30bf185f1c3f8e0d9b0bcd87c1c150e0987040682eb415192bd986fa8330a67b30bed07138249c1b36179b0be38276c17c617e30b788fb66194609630fce4db66180217c705138366c1cb6099b041d87f6c77c23e98926cc30041a120c3105188302241b3177105944fd6619b2083897acc204c2e860b0306298298c2e6533598fa38331c1b36085b07138209c5d2139598b938ba4252b30dbd0f8e4c5661b360ca690acc200416d608eb0fd9825cc2f660df3056885b4418221fa104c04d16612120b250ff183a14130a0c64902cc5bd41a7d3f99873685a225f330df51bcccee6417d9279985fa8a9a277331ed50b6a85a54473308550fce4f66618020bfb04038366c18b6099b041d85f6c7d3328091ec44ba663f420c6104c049a6654923089114c8300265333281061348a6665123d889e4cc28ac18c92c999d888300269332be90fa3492661002090905b587dac11d61fb30739825cc2f66090b0505837cc13e20df1051485a2416621f4917944a4661c4e0cc71380484661bea37689f0cc7ffc1bd60e1b190c498663ffe09eb060d8c8662f7a0ae2910cc236478330be90fce4b0663dba1f9c9a0cc242473d21fe29c0cc2fb41aea17750b5e8ae043f3a0c9504da49fa615763be98bcd831ea57d30d9b05834cfa64ae223e99ed4823627bd30a110f684b7a65ed20cc69af4c25142ea525e9854a8290273d3172d0f968fa2263d30b730f85487a617f61ffb1774c366c10b60e270663895a255d31ed5160488ba63d2a0a409e74c28d419821f149a74c2fec3ff60d9b042d8389c198e35809fb4c216c3ff52f69842d85aea6ed336f106cd82c1c1c4e358106638216c2d761ffb14b4495a615862b8106614a5a617da)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97305e5828ac1c960c65062c821641a8a0ce904748d7743e3926838f718368c4ef92a83848482c943e5a172d199685a2451520bc511ae4a20e100209090592837b43fc60be50ff28217c1a020c1d18018306c14360e1b048d87ecc18e60e7304b98242c1636098b0fd5828ac1c960c5904f48348c3e1a0b0d0464839e42e5a327c9801c2c943fc61ee304f18308c1a462efd04f48316410960c4b052587ecc18e60e73058d82f2c14561f6b147e4bbf6164a1fe30f458262c1b161fb30639839cc16360c2b0bb585f2c51fb0b130be982f4c18ca0aed0f96835124efb09090592837b43fc609e3125e8388c18460d230f9687c7415d616eb0fd9839cc1b96082b058587c6c50e9327d8b448fed416253c7d8484837b4165a24bd060d8286c12360d1b1ee687ecc18e6097305b9833d42f66090b065582bac17e61eab0fd58392c1c1624f506ea87c7418b20ce9071187d7416ba0ae90446838d43e9209b0925ec37b43fc61ee304f18388c18461f1d057585bac3f660e7305b587c6c78120aec969ec7f8c10960e4b0fd9825cc1636091b05898368c3dc5363d841d8e2c418760a3b042d8396c108e17271a1ecfc044ad1243d84cd8296c1b360e5b0fa38291c7e020ac29beec37b410960e4b0fd9825cc15d6091b1b9687c726bbb0e1904c0497761bda0aef0bf78d16410560a2b0fd9839cc15d60a4b070d87c7410b2093d0f714b37613e608d09a6ecb4b417d924dd863a8957271bb09811c468278a61bb1fb3060d85b8a7ebb090905928242c1696168904e2826441c71235d8ff182c6c3d360c330589495761a12176d0b5a826d41b920dac9f2ec323c2d6e2c989b2ec20041bda17e50ff287ebc113e3ea09e2ec21b451512c5d868485ad4136a0dc9182e4a17618aa0a40982ec204c2eda08d306d64be763f3a1f3d0faa49e7618020bed050a8397c423a36351e0a8381a6b3b2aa919f4496763e2217c89ccec204c3e2209ad1f8e8314a7d3b08bf1d9a87b3473a9269d86938216c3f362c991e988c6c2793b3d311a384b27617da08130bc18360c4269289d8f5087dd2613b0bd912d682b0a7e3b2a351a8e85e6c17760c7b18164ac7612121fe3054485c241426261c9a8ec204c19f608c704f282ccc2e85211d860082fb4102a0a1504da4987668b20c2b0495831cc16e60d6b067585ab413d9241d846d83742703b09f506c187d0a603b17f50688836d27fdb0bd917008dfb669a2087a93f6cef84681a21a5046c82aec2d76256d0bcd8216c18f60afb04ec82ce413c93eed865d821ec3e8e08d904ec882b4681a16d90fcd8216c2f7534ed85f682fa43f3a178706cd87d1c13ea0ac297b6c9db42da1376d847887fc24edb1ef306f987ecc12e6090b04758c6a43dd9356d98ac87d1a4adb0cbb055d8366c2f360dbb063d85b6413b1366d8b8182fd415853a6d8b748270254db08110b444c9b610020df11a3687d0419a1346d8484837c413e20b31041485a2240db09090fa4824425f5b0d0905a485e4475593bad8fd9839cc12161f6b04f687bb46b5b0cad16c0496b677d208c69cd6c200412120df104f88ef34164232b49b56c27b4665a1eec9d56c342417da099b041d829ec2f0e0b491ed487e74144a0b83065c482b61976087b142a835626e5b0ded0ff187b0c138616e29996c7cb42e5a2e4c9e96c7cb45b012d2d8fce8d4b62f0e084706cd8216c3e8e0d2717008230a5c5b0cb90428829024c5b09810598825c42d11322d85f68230c3e862e0104be8f8d2485b0dbb053d82b641171302d8b6c82f62405b0dbb053d8f8525f9b097b06bd829e417f13bcd86f88c6d413e133cd84098b8047ec93dcd860d8d5341c3535cd8ff182cb413da0b6b0fb587ecc1ce60b1b070d89b363dc609e31566c368c659b0c23058948b36141221391cc04b3365c0235809a66cf3a4106924cd8fd685e54149928cd85f68204c13fa0dfd0fa14bd3613361f9b052d8366c10b60e5b0fa38349c148e27009aa6c7ecc1ce61f6b04f687bb4195a08ad1726c24243fc6090b058d880c2549b09090f6885b44142209290b444d136681a099b05cd87e6c1b36179b042d823ec3e8e0e7b061d8349c77c2238d97008210c7fea17429ac6c5d4c1625258d85d183932731b1fe3057585bac3f660e7305b587c6c4519268d8fd9839cc16361f6b1146c27b43dda08ad1d504d23613da35890f764e2362f66288d8fd98306a611b17b305398fc363f660e730f7982dac161631489586c5e1c108e0d9b042d823ec1876250d9df082792721b09090ff182bac2dd61fb3073982dac16161f1b1506c27b43dda0cad0456880c2581b1eb905924d03618020b61141a4e0362dea0b5e9406c32142fc5300d84098321478c13ff586848204c16060c53071282794168a1ed905a483144117135f58fa68377a4beb16f50bef4e7d65d2a1f4694faccdd4797131f58fcd887d668ca2e009f7ac2dac55ea1f6a9b7ac5f1c1a4e0a471bba4abd63f660e730bd98242c141624f49a7ac308c2ea524f58400824241be209f10f98832c46d692f7586c889cd26eeb08851e5449dd61a4609e89dbac23743f392b758512832e266eb0801048482dac11d61fb304b985ecc12160df30f6885b4418220a1106c887a442d120a770fd78260278eb0d9b0be34b1d670ea0d789a3ac2bac3f6609ea9c3ac31cc159528758b4482c4c1a8a3fb585e2831925f6b0801048487f8c16263da5058d8226c13021fb305b987bcc3e162d950b684c6d610020909045885cc46d6b0981073885a22756b0ded1c8a83162656b0cd10fa482ec2796b08ad0ba94b2d61b361787125ac389c7a9138b58f4882602516b0bed05468237415453f3585928288c1c8a1752939ac7a445dc93b3585f68204c1bfa0adf05fa8b2644c6a1f42929ac210c13ea1f42949ac39ec2f360926909ac314c7c6b1f9d1cdc8349a6c6b28e504da498d63e8e3a3586cd8266a546b1f83071285d0c13ca0ac7062d85bea486b09f505da4e0d62e8a0c52941ac39841481303586818b192406b0c010684830c41462) (ReplayFast.packedGroup 6 0x8c706638366c2f36085b04cd82cec2d762c9912b8823646b3a385b0fce87fa42d7a0c21066a4e16e18020c950bf48feac19a93f9b86008d6e417d9379b970d8ce6c47360c85055b4ce6e190a169691cdcb66c190a0a1e96cdca66c190a0e1e92cdc330c63c60ac294cdc300417da0c85058287a5c3d7e16b705ff82bfc2f5e3ba91c0282c6c11361fb305b982dac3e1628b305a78f97445d60d3f1b3687d1c198e0d9b042d85e1c3ff61ed50b6a83254152a1f9d052a829025c373aeb0f4b87afc143e1697070f85adc156e0bff057f8eea41636089b0fd982dcc3de60b6b0f858204c45d60d3f1b1e8ef844d3a39eb1af5c330c61020ac29cf5c7d1c198e0d9b042d8266c2f0e1ffb1f2e8e8e275d70ce111b54abae1a0636609975ca9b4130122eb859685bd4549a0cec9a75ce9ac17d924eb85f68266c14b6243d06cd8396c3e8e17c705238330c2fc6326b05f148dae17da081317d58324c44d63aab14b5c2fb42fc60be3105587fec10b60cc71d35c330c1586326b8b9e8edd244d70bed0bc38366c17f61ec70be387b542fc616dd0f514feae13420a4097d5c204c4356178704238366c10b61f470be38349c6b570cc3056185f8c17c61f531b30486ae17da312b06cd8389c69563aab84138309c10b60c5b06638201c74e134ab8bf182f8c61c220ab1b928330a41570bed0f6a8a8ac2da9372b9195830024e570c010bc38211c72e227b09195c309c144e28b1062d8396c100e1fdb12984c4ae17da0bfb0be387b542daa17e305f18a8ae2dba0cbd0fce488ae17da081307318258c6721242b8fff8303447961717059b82fbc10fe0dff0b6683214579738a9164c883e2479731cb06378327c12be16cd06428aca46de531cb9c6582a1411de0a1f0b66832147cc60cc31b3285f1c1b361787071389c042d1d38cb9ba587bbc177e3a73057f4fd2e198639e305614dd2e4a960bd10f538355c2fae0ab70b668321461e6272492a5cc42c1742378b0f4b8387c16fe16b70f6687c144d293a4b840085e845215324b8600832ec17f61f590f6a85b54134222e89425c266c14b60d9b072d8291c6de1378b840985b346d160c17041b8224c4a160cc305618321463160d9b18454c62e133617871e888ca644fa5368b84098a9cc3ece175706498942c190a0cc305618c22c1b36099b10794c22e18020bed065d82fec168e08d90fac89e642daa0add045e826844a0208829285c7d1c746a37b29485c21841301310b8600834244be60c310498829241c9209890b5b85b34190a08130bb68f98c19860ac31b3285f1c3f8e0d9b0bcd85e1c1c4e0a8704c3895a44aca1e8d056982eb24be73f73064b8207c1cfe0bff0b668a3cc49e536f39f318330c6cca17c706138366c18b6178704038de6249e70c851822881e251e70c851879ce2a4593120f38bc38d34a7ee70d091dd482c6c2e361f1b044d87ecc18e60e7305b987bcc2d560a6b05d587c2c3fea287304a4835243d2e3a738b668a9ce190a3e6306618d9942f8e0d9b0bc38389c6b0128738400824247b6616e10f70823426f671f4706638366c10b617870ffd89f4a7b672f3312d98321416fd25b386428387c3d9a31b394598b2644d660d9b0bc38aaca4d670c0105fd8c2ca556727d305fd87fec1b36085b07138331c4e020b4e9459cbd34169d30b38f6a85b543d2a285c9799c30041026335318698a0cc2f0e0a4706cd8396c19760bfb0fa385f1c14b60cc31a1985b346cca1e93164c87b543d2a0a41165285a643eb13433870f87b34593228489419cd74c1c3e3bd30f668b26469d227d395748300277a7099b0fcd8366c10b61f4706938d6026ba716cd1f698330c69a63d111e3a8266a7da70cc71f318216c104e0be3129c8268c195e177106368393269a70cc31e888309c18b63d929869c204c2d260b7f0b668d64c198637931b298300266a70c0104848204c2d12174912c985a4c16fe16cd1ac98330c6f2636538bc38291c1b360e5b06ed82fec2f8e0a5b0bf18b2643daa16d50f4a8323414821ea106044de4e7a2217c706138366c18b6099b1ec9c201c593237989ac9c9a4c17d9259385f68204c45c623e30b6689f8c19262f131349c7d1c198e0d9b042d8266c2f0e0dc70ffd8209c4a720be30fb1832f4593216d49789c330c158617fd130985e1c148e0d9b072d82fec14b62c9913cc87b5416de0e150b7a82844731209349309cf4442f8e1fc706138366c2f360c5b04cd85d1c3d7608071ff18d67454c53fe385f6822541c062f9c93f1cf98c19863665165a85f1a47c70e1f1f718330c15860b4f1cf1c2c0c12062c9c98f1c340c1c062c9c9f71c7d1c198e0d9b042d8266c10763be118b148b8e1a1208130f4985c4c74c61f4704638331c158e0d9b0bcd8216c18b6099b041d85e1c16f616bb0b7d82d246b3a092504628943262c71ecd164c8f2727cc720e119ac8a4c46a5926638fee87c7274c7178306614a98e787208829931cec2413d9226385f68389c1a4e0d9b042d87d1c108e236105614818e1bda1fe304258392c3f660973057582c6c12360b1304f187b8c104639a38fd187c7253470af517b64c68e47f20b2490d1c31b415d93ea38f718278c184622a29351c7c742dd60e730f8d88a8e17460b129e51c7c74162616eb073987c6a7147096112e44a28e12120b250ff1834a4178a2c85057649c8e1002090906f68d08c150217d104188380477860a1b048d831cc12e6098b059587eac1c960c5913e187c342e1a1f5d059685c526847080104848cf0c2dc21ee105008ef0c1c360e73166e49f0e1c4627749de1c278c1c46300299e1c37b4510621c30fd98212c183608590f71824f44ef921c38ff185ecc12160aeb058d8f10c798609e313418cb327987080106f68286c1c36091b0639839cc12e60af30fd5827cc3ed60e4b05768316410b2364304c0838642e423c7d0f8e8388c3eba088d1036823426c8708010ff182b043d82088d06118ea8278870801048482c941bda1fe30f9685cb42d120b1305e289a0c14360e1b048d831cc1ce6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed09927c36542f3609fa9e27c5bd46ec92c4f84758a6ea689f16eb070d8b63a709f083b061d828ec1b36085b072d87d1c108e172716664ae3e3f3621f5101448e3e7b9a390d16c7ca8ec13c5358f8fcd887d45e99398f859287ffc10723a8f051c4fa3e18020bed040a8305419a93a8f86e282a0a551f0b25057b8b0342f523af7157b8c03c6fee09b70b818acdc176e0ded108a87e8418c217b30439829cc1ae61fb30639839cc16e60cf30f7982dac183616f30ba582c2c1a961f1b0f7587b8c19b21f1d051e8b054127a0d51051c4c03e54761eeb05b9835cc422937f7908a87f8c2f660a730fd9839cc1056096b05b58306c3e3609e30f718208c1c460b1319fd82f4c15d93af7997b8abde2f7209b6997bc2c94136e1703159b82edc157225770bd488edc137a2a3b056182bac118e1fb30bcd87bcc10560c7b04ec85d9462ed25778fb28b8046fda09d898bbc3424164a08130fa38231c1b36179b041d824ec1c4e0c7b04ec83764188a0a6505a285d143fc20c6505a48314c158a08d1063b832447f0d23b78400837b43fc62723139b8cdec18b20859050c830643e3a0aeb0f7587ecc16e6088b040d8306c1ae609e304c0823a4158208c10b918354c12a616c9184349cde10023e3706f64acde10863237046187d1c118e0d9b0bcd829ec18f61f390532827627c6f29fb062c821642eba0ae9060c8e372646f0d6517008a4d43e712c37867883662686f0e231cd1490de3fc60dab063582c6c149a0b13061187fd26faf3b57059249f5e6bd608129debc37b43fc6090b058587c2c3f660e7305b98306c2dd6089b0f718278c144634d69b6bc376c17b60d9b042d85e1c1c4e0cc7102b8b33269af0923126bc2c4c1b461f1c946bc2c941c0a1f2e906bc2c941c363557073982ea479313b57856289d1c4a8e0e1b17e8839cc79313557848482c9418360e1b0fd9839cc12160a2b17e88c0424caf0c210ff44e95e1c0e25c704834c95e18020b1104d685f2410422434922bc296c40520e5b05238815e17da087d10634be5e18020d0904238291c10b60e5b061d8296c14821f9105a44965e18020d0905f68204c3e8e08c705638366c2f360c5b04cd8256c10760dbb058385e1c1c4e0c7b0b7d82904169216d917008f45c1b0617830fce8314c17d232149e8bc300410262e170bb2829942e8a0c531b03835b451392e17868482fb413b20be91ed487e741caa1f750f5487ca4155209e5052c83682602f0c0106848210c4bce1f4706cd8266c10760a7b052082d243f220c9915ba4979e3e86087d19164a79e4ece0d650fb28b8044d8e0e2704938349c2e4e084306cd85e6c10b60e5b1a96821ec1cf61f9b051d85f64484e3da9065c49d9e7cce3cc712638230c15860d9b04238210c12fa087b042d8b2742f76343a9f33c300417da08130fa38231c1b36179b04cd820ec1b760a7b06fd82c1c2f0e0e27071d831ec13f6090704538df1c544e332704218d29c2fb20de905f48f6a414821f9d17d6832e410fa0e6507128e67418a60bb504e989674191a09949a53c342410260a6505a285d1419720b4906298326415320d6d04aa87dd2664f0c0105f68204c2db23b87195c8376418a60de905f485e0c1ada0a410fce839543ee92a2786008909c2db23b8706ec87e447b29242786008342410a20c51052082d241bd221869be3c300412ca176505ec85f642db20de91ed48210c5c5925c786cd85e6c118e3cc698e3c7d6c19b60d9b072d85b1c798d26c797008fd1c558f0b270b6c8316c3f753cc78bc38389c5c0224c785f68230c15860b3d1063c25f43f393f478fb28ffb25e8f268704094dd1e13420b7493a3c37b43fc609e30f718248c144617a304318f28a4a8f0ded048582c2c3f660e73060d85bac13c61ee304918218c3e393247849e87c72448f0cf104d44f11e2e5a264505764d11e2eda0dad044882ed2508f251505b54c11e12122f870ff14fe1e19e22e0697c3c21b418da3e8893c3c868c2d113b87868487d1c118e0d9b0bcd820ec1b760c7b05a485b64168a0bd890c3c2d142fb13e878b9682bb41b1a28069343c26cc2d660c529543c242418520e2906948c01c15d9348785f68204c1c060d03109a4c21e12120b25057585bac3f660e73041582c2c6021330784098314c3d460a6306f14d41e1c661f749283c34241026176d05e487b4c1b593e079df087fc25c0f0d6d04d44d81e1026093b0713826a41ada0c529103c2fb410261f9d1a6e8c0d4108d38078f9685b22500f0b2305864c01e12120b250ff187db43e5a172d19b285a2257f735e905924cfee12120b250ff182c4c2d5a17d305648319253f70909059287f8c10960c4b05258392c3f660c730739825cc16360d6b051587dac123609e30f718208c16260bd30be982bb418ca0ac90b564cdee3fc637dd169e8304c40c5357b86428378a4af717b506ea4e5ee100220db04844c5ee2fc634eb05f14f9ee2f660a730fd9839cc16d62a7b8f8d827b45d761eec9e3dc2bac2dd61fb3073982dac50f71f1b183dc27b43dda3fbb848487f8c10da0c6d13144eeee2e060ac318728c07247770bd50bba4f6ee2f720c4e96ddc24243da216d104088ff6a537709090ff18eea454193ebb87398e8525d770909141887f8a4d773ba904f68eea442521eec915dc24243fc61fcd0416833b249770a110656828d251770c8506e68b0ea41770b2505598a8ec18ca342505754ecee3d9a2c990f6a4ccee7baa0bfa919dc296c4202375a969dc2c9415660c650415828ac3f660e7305758292c1c36323b1d5a4e8ee11820980951dcd2e41bd9323b86f6897742eba09e2961dcb2645f55343b8b6c8cae2487708010f798212c2da21721042c4ff6e1b22168897edcc36c6de137db86e687a5c3d7e0e1f0b5b82ffc77520b1b044d87ecc16e61ef305b587c2c3e0a34db0fa38331c1b36085b0bc387fec45d63d5b069f4d36e19860ac318f188bac1a7d30db86cd892d241b70df104f8835c44c59375b84cd87e6c1b36085b0fa38349c4ad13d5b860082fb43e8e) (ReplayFast.packedGroup 6 0x5921865d87aec1b360c5b041d85f6c77c20e08bf10c211c40923878b710c32ec2d761ebb06cd8216c18b6178707138331c184e30e1180685d0ac443308d288093102f8430aeb0b7587ecc1ce60b6b058587c6c4d7544219ae6892f2f043099912b85608611aa0c01062a820341482087104c685a343d5a0aa2b7e0c5bd4163e384f12cd87d1c1b360e27065398f0418c630dd216054f061a460bceb1e0c24241a12081305299e3041846172d062985eb418da0b0d0bc185eac3f561fb306398242c143616890b7185d2413460b49049285ccacd831f1f2360c7f8c683e0b6b0fd990b04e5830c133c60831b4439142c18ff182c6c4546365cb660cb804558e2576ba60c5bd450de16d0b260c308c608d44c1857a8ffbaf183172d061188b2415d948c186f687f8c2f660a7306b987ecc1ce60b73060d87c6c3dd62a3b04f187b8c1c460c23126b52d061c461f1cb9a0c33945c020e2706938366c10b61f9b1925535066c3e221f28809a9041ce65c40bca0c5ee4109d59418bfd85e6c120e0a8704e398506516a16b4a0a0c90ac6fb6379aaf20d040412116e418bb6969041b5a0db505218d21cf483085505ba569063d9a2798b520c2c2c72914a418423823644ae233e9112f5090616fe275f0f5f57106164a09051917531061a120813242082e14108a081f04b782fd4577d484184fa82fb41026768106ce82e741b860bc3054b832dc13be5e810fa38331c1b36085b04cd85aec3ff60827164c8b57c6af616bf0bff8353c18021f0512b88236451ae0de90f97829041a4616990b718318c175d5e819b368353add030ac30b818353aed030c0105f6952041ad217690b87823dc475e1ed10ff09b204136d42818f8283562f9030cbb117785aead903170306ec896b46cd95481860082fb4de0208150b4f8297ca101488185fd88bbc3ff5508191d787b443fc2279d0b818363ade0357010b7385b5c40fd57018684918048a020d49064b8ccec4b361f4704638331c1b36179b042d82c1c2f0e0e27048385aecf40145019c7f833843e0a284b122f8213ae2030e0507175440618362d49070d504063de60df30fd9825cc121608eb04f68f4b43dd94601845b8effaf4030c0106848e3fc13c20de10bf09800417ce29bf0b6887b443e0a0ce112b88e0642f5a1eed05b587ecc10ce2ecf17ca8299ac0030bed0f66822543eaa3635042a88d8277ff0d0907248966c3e8e0cc706cd8216c2f0e0bdb0b5d88ebc2da21ed10f828338449b21ecd05eb8d07c16d61fb317678215c5f2a1f969c7fc2e647cfe1f0506848204c517e0b850bc2821141bea2bbf05b78a1bc2da20c911cbf495fe5eea3fee9cbfccefc6b7e0b6f1bb287d3a7cff0ded0ff187b0c1386081f040e838743e0a287f05ff837d451760dcd12754a1fe4c322d491f0c481fe19be091f0f82825bc11be36be9ddfc5c0c109d2bbf91d78cefe3da21fe10f4785c0c613935bf8421822e473ea0cc294dfc7bcc1be61fb304b9823ac6d5936bf9d5f87b7c517d3abf97008389c1a4e0d9b042d832ec3f3608471a068ceba517f080106f68877c1602091d0fbb8d77c1bea245715548f57c19ee286f1ef485b443d6e090913af8a2ec2dee088f0596827b4603e0b6b073987ecc11560e6b048587e54549a16890414826441a9a0db704d18318c74020877065d822643f8a0d9b17e64d77e53ea0cf70f5b82fd44676245e90efc20041212249f06708de7c475e16d10f688cd7c1bea178f13af82f7c683e0b6b0fd98bb3c199e2b6516f48e8024ebf1ecd1d5c89cac5f31335f85fa88cec7abf245f1aaf4b57e112a3b3a9aafcccec4b361f4704638331c1b36179b042d85e1c167616bb12b88236444bf385b183487fa4152a0cd4922fcd9b43e8e0cc706cd8216c2f0e16bb1ace4de7e50de3de91bb285b443da20c1104c0828841522168919f785eb418020df5122b8aaa4148221190bc38366c19761f47046c8ad941bd20a8e924fc200412122d1f14378827e7bd216d10f688304413020a910b448242c3f660b6b1a464b47e475e1ed10ff082e3c543e0b5e988fc2dac683d211f9ad6824227c3f0acb06398286a6c3f0aeb1f8685baa743f09f514f34a87e13ea170314f34887e10962d4905254b07e17720e4e9a0fc27b43dda172d0f968c11a603f0b0b0fb58a1ea7fdf09ed0f76829b457dd27ef85398f8047cf52bef87368d06267df090b0f8587ecc16e60b6b044d8eea43dd929ef85f68204c113a08bd055e8cc1c2e861f5306f14abbe19762ee90b5d48bbe1b36085b07138331c4fad24ef8fd9839cc12160b1b0fb589aea7edf083d0f8e4bdbe3f660e73048582c6c3ed629ba99b7c5ecc14e61fb3073982dac16161f1b14dd4a5be1a120813053282594184a0825062982d241a0632569937c7c641271226f87028273a78df081305328a0ba68df326d1cd68260270df09cd1be74a1be3de60df30fd9825cc12160b1b162749ebe198e2ccc9dd7c22643f8a1f3899d7ccfa4171d23af8f79837cc3f660973048582c6c11d6307a98d7c2fb42e860cb904818ae526d5f0e25042188152755f0b250b5c880ba655f1ef306f987ecc12e6090b058d823ac13ea29bb05af482be148e28491797c396c14b6340c9397cccbc2e9a232f0baf4ccbe176635f49197cb4bc6db2352e9697cb73c6be9352f94248c6146be9392f9a068ff841a4d312f87088a852425f1ffd059185d4a5c5f1fa312664d8be2f720b8e9317c7b447bd20c1117da4c8be1bda2a3b1d5a8d13c3dc608590bae8c91a505f09d906128fe52405f3c4f04fa82d7a5f9f26cf05924df3e5b9e272493e7c5f1c104e0d9b042d820ec15f6250c96e7cd03413361f9b052d8366c10b60e5b0fa38dbd25d9f169104c88833a4d9f1ef306f987ecc12e60b1b07158a7e2599f0c0105f687d6411b20a99064c8dea2419f0801048485ecc121632ea93a7c5f8c17c60abd160c4cd3e3de60df30fd9825cc163608eb11464e53e2e06294f84fa89d9c3e221711180b4b93e154a17529b27c2fb419760b4719d24a93e3e82)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17db070482824104217b10b788c174155208a905da88eeabde30c0105f682eccd1e20815060a829bc2d3e0b9f072f963c4e9e20df5068f58bc61bda1fff0bee83a0ab9e30b250bd287e94cd6174f1a27883214f1e20d1ea278c5df41a3d78f186e693782b1e317b906c75a3c6102677710bc987e4c1a2e5f710bbe82b7abee34f7106e682b7a9ee37361056f5ddc6e662177d2eb88305c106e097f06e69e50419c20df53eb858dc611b27c110fac5f5c6110a4db0aeb8c2fb410266e7106e182e4c152e0cb706fa965c6190a0dcd140685f1c1b36099b041d9db82fce316f50f6b579c62f721fa6b738c3214d4e25a71067087ee4af61467186fa8ae3c59315a71a258929c2d4e30ce13bd8529c61b9a4070b938c5bd4d8c274c114378eea4d0e15c718592837b4148a16b137d087de4111a081104ae85c52d0e34c110f68521c64afe29a2b838c21e415f15071865d8885455dd40718fdc9c242ff63080104a096ec2df630d95066a53ec69d423a4abbd8c7ee48f6157b18fb383734f76147b186e690c42f7630df526d856ec62e820c34b5d8c2dac2ed608eb0fd9831cc12e6090b0645837ccf1614db185f699c44fd6208d90fe38309c48ca179b062d82cec100e61e104ee87b52fd637be1110a8a5aadd630d9b0bcd87d1c124e2cccb358c2c94194a09a51dd48f6945f9e089b18f49d242c5630acd19b78e92cae620b2d0566827b466de286f3590512c61bea56e0bc58c242415a2355506c892384662950b184008242412a20a11060885a24662a0921059455cc6164a08b3065983294134a1fa517e7898bae6636931219854cc63d8a0b12b198c7c6cc921433184b789ca413be16d70b738237c2ebe08850fdc8e1baf2630b250b5c8f13ad2630c0d04ef89ca46c5e489105a68237c123e096f0b6b85b9c3eee0cdf073787d7c15ce0ad70f6f9614417420c853a1882e3af8630909182385a24132220d8ba18d364448ca69511df0920c41c4e71510693520c69aa2603106cd9bb42c0630c01068482fb410260adb06ed832ec10f608fb0fa387b1c4ae208d904f2837a417d229ef0fce894043f0e08470b5085a642f36085b1f0387dec2f760c710b6c87a2413920d25195c824cc3d460de2b768c342417da081304cd836ec2ef617870b6c8cfa4157616bb0f5d85e6c10b60c5b0b6d831ec138e0afb066385f6c13ca5b510f4497d442e26093305998378c2e8608dd0f5157d4617da081306298349416063c6f0ba182fa477015b5186008342410260b4904928f59418a63e07195c8370418e14d5186848204c14ca0b450ba282d24bca20c52b4a8c20ec1876715186cd8216c19761f9b04238cfa2bca3625106cd8266c2f0e0ca719f485aec10b60cc705f6835b42f062f59189c5894615b60ddb065d87d1c3d8e2571046c8a7bc1bd2250106388ddb2b0a30d09040992a4411ea32af04428eabc119e0b8f26c88d03413360b9b0fcd8296c1b36179b042d8396c11f61f47073d830ec1a4e0a473748906429b233a01065d85aec1b36085b041d829ec2f0e0e27057d8331cfd2241919df096a42fd230d0904099ba4614ca0b450ba282d2418a61f8306288c6bab52308131b57827929523088505c78d63c681a79a0a148c32ec2d760d9b042d85e1c52317491a05082002a9230d4104d8592467752301ea248c915cf34178919c1a89fb2b1230aa106ba5a2461c4e27aea448c3214a121709196e799442a1236d110b6b8237c2dce096f16e75bc46164a16b90f478e8043e9d6711865d85aec3d760d9b042d8316c2f0e0cc706138c5ea86230d09052483924b2216d11846f825bcb22216e73288db8844ae24e11046c5644649b26e2106ed87f6c4ae208d906cd8396c2f0e0a273e085384618027e213e0885f1c144e0d9b072d8266c10761fdb1df0838248fc20a08be08c9d3c17d95c1185398faec4fdd4c1185968f7a4182209ed142394e82f0230b13109787c72d0231fff1fdc823f41bfd501185f68eebc11321fc50621880b43f3a0e75169055f8611b21f5923f0c5a8441e17be18600832ec17f6312b046c87d643daa16d5052383084134231c8a6f0c204c3eaa0bfb0ffd8201c1b36085b062d8389c198e0c271ad558786180226570f6a5fb861aaa0a95052082a8416e976e19df095582adc30d0904a4837343f720ce117d55ab865e2a1ff8a570c37b43ffe17dd054158b861026176d0f5a826d415a60daca670c5b543daa0c5512f4593861a12083b049d82d24104a2246a470cc4bc2d1170e18f9682bb2a1c30d9b06ad8381c3d0e3446afb0c7b946c7a3be0a7b0c7ffc121e0bb3064759d8617ea233aa3b0c2c9411660cb304d29050296c30b7105945cd861bea7960a9b0c7ffc165d6361872d8296c59317d6185f6831f41afa1f9ca6b0c5df411ed75618f7a828faaac30dcd164c8dcaa8ac30a450b445e58617da081304fe837f4126e16ff05d9832149cc20b42af30ca1bc611a209ea730c7d1c198e0d9b042d8266c10762c991df08f27294c3358f164c8a124757227d2a130c5ee4169d7c61868482c1445996c6184008242416361f1b044d87ecc1ce60b730f79829cc3e1616d11ef487b44be421688afd0c309c17c56fa1859282914700d77a185f687b542daa0c9511cc5ee862e0a0be3111585f8a974317331ab68330aa743080104848a9342d1216ed05488e71416d575a19e2782a3aab4316e332d0c29743dc545a199a787f8af3433f4b0fa38331c1b36085b1952546864cc609e2b0d0c37b415d63f6f06d587fd47d414ea18b7a8cdbaed430ded0ff182e8c3f460b13041187c72d5430c0b17b78282ae5430bfb110a8d3a2c543090904858ff6c6f495ca185f6829f416fa1f9cba50c7f8c13da22090f76512861cfa0d4307218250c3f7a34dcb850cb26412c225c915c7502862da22dbb1c5a57c8615220c1104c053c86119a397abb90c2c942d720b8f1ca78233af6431fb30fa5831e2d64308010bb587dac49323ef50639839cc67de0bf305058d1baea431703180e554867e6a2bfb049a87d041361) (ReplayFast.packedGroup 6 0x336f1a4682dac2ed61fb306398242c15160cab0f55977661002090939389c7641baa7fb104c08d55414222d812858527661c465ea8b8ecc2424e4e26bb105088fe64a1615ed98fa69db62ddb31ee33b508278aedb30801048487f8c3ffe6d190b7a97064d63245591c868f734603e348d073982dac2ed6172b05d5839ac1bd61fb3063987fd419561eab25ac87b8c2dc67f992e2c85ef4c3420b0906568b8bc18260e5306ea8f3a464c54b5986f687f8c17461fa33b5082c4c3e3a09e30456831741cba257b041a51566164a0ded05d487a945fa2090b068582c2c2e161fb30639839cc12e60d2b0b55827ac18360c9b053582eac2dd60aab0ffa971643f465f990f8e5716610020ded0ff187ffc3dc616e33fcc85ef4107a2e2f0526837546b12304707298d332ff3355a106f657e663fc60ba33b5082c4c3ffa3cb4b3ccc2c941bda17a91c868f734603e348d073982dac2ed60bab0735837ac3f660c730ffa8242c15160cab0f5582a6cb9320dd5171787eb43e3a6e993b5099682dd330b2506f687f8c2dc609e305d1831741cba0b131e5a822b42d4a1725049a942c453e95c9986f687f8ca13216e304f182e8c3f460b130f8e822b43ffa0e5d041a5426612120ded0ff187ffced421ee3052e85ef4c342083d07298293449762d80b58cdfda45fa260e8b98cca1247e0153198f668eae4415e27d339a08a12ada330b2d0b7a99462ea337f6939748a8eaca33090906f687f8c3ffe5c193e0c8e4347b9a348d39b482dac2ed61fb306398242c3d361eab05f594864ed420a5d0611967a43e3952198b7182e8c3f467818be0cdc06416495c19858d8226c3f660b7305b587c2c5fa2348cbc0cc2c943fc60b1323f49c06617521ea517e88242c16161fb3073982dac18360c9b0b7593ba28fd3080106f68e4347b9a301f1a469cda43e3a0e730bb5831741cba17f30435831cc111a1eab054d95482b3d30b130bee820f410da3ea1061983434100628a31a9c824d29dd30b2d33749930411d966e986f687f8c2dc609e30fee82e8cf02172e9848482c943fc60aeb0b7587ecc1ce60b6b060d87c6c15da0c6d043685a24162609450611905a42dc560e99e3d8a8ece5517f69858587c2c1ce60b730b758d13caf52089b3b505eda6a9220800adb4c2c942f524ba8a5b4c338413bd7369859691082a6d30a05045758da63ffe0dff06428f5e490516d69af7885bfa9ad30ddb05ed8366c10b6178707138331c7e022e0113805c5a69d422114a8b4d7bc43d2d6169872282c4a82d3172d27345f9a690527bc8af34d7bc42ffd6e69bbe49ef229cd3080106f6834ac2f560b6b064d8d07c15da175305c682c342e1a16c106ae87f542e296c6984b0897249551746986bc8f87c13c56469864793d84190a4d6135945a1a6a0d26fa906fa823daa0d30b250f9982acc191e63a9047b5bea6164a67a92dd493d82af5316eb3a5459ea6164a08f729d496ea6120a2a8f25d4c5bd49d4246a8a9d4c323cc753177d064283734d6515da984918288c9b530ded0ff187e8c4d4565a984848294c2e5a33cd057685ff418da2bfb0b44586a63ffe6aa90b6f5faa657f62786af54c245416196ea98fff9a2a4162d76a98ff18306c4d1a0e1aa354c2c943d72211526a05aaa6bde20ddea554c7b3494c172a99ee688e3c691a1ee305b588744ed416ca98fa587b2ce0e174a9870d8a8ec3dc564a986f685bac9682344eac54d22a4164968a9af7885a5a91531eb9056887bcc13e60df30fd9839cc12e60aeb058d8386c689e08eb151d96ca6e9421ee2b594c238ca8520c0105f6910a4b852682906b482da42f4e0b970bc082a74c2520d590b5d87aec10b60c5b391497e82c2530ce106ac82aec3d7609bb2c9085e6c18b60e5b04fd8309c180e17e3321487b52e453081306638349c19862aeb0561570a618020bed040a830549bc1542986fa910a2c8530c8d06ca510a6164a08f72c14c5ea4bde168299d4497bc290531fff2f7887e7cbf91602985dc9ff22805309b916675ff2647d21f58afe4c7ffc190a16df3be4caf2cfac20a4731b08a122f7931fff065f87ffc190a700930e4825942eca3be113e78ac3410760c3b06cd8216c19761f9b38e498dc493932c990b6f5c7263ffe7d610b6f58726164a1fff0ba69f024e6920da5160685ae41c9e0acf1fdc87ffc86923a0107048282419761ebb0698829c4f4920d9b062d9a42413361edb053d8371c1c4e0c2706d782f8c501a30e105978268c3f867b49073998cc411ea5b090b6f5ed261b161f8b0b658272cfb1173499fdc85d34b292434986ed85f6c3fb60d9b062d8396c2f0e1ebb051398dc2f2931fff0b6f565261c120a090698829c4fa125c113198839cc1b161f8b0b658272c2dd61fff2d2485b7af4934a49060056926180242492524c5e1c1b360cbb1a208abc284934c4906cd832ec2f8e6370a624c7ffc13361edb053d85dec1b8e0e272904836bc17326048a824d73c490e16049860082c943ffe0b2f060296c24f7120c27062d87aecafc17b898fff82f8c501a30e104d187f0cfb12428921045f626180208130fff82b3c599e0abb0b5d85e6c10b609c7057d95a24148216f107208f594188a0cd30fbc87a8c10ba1ee8ab44c300414420ca10b50832e4198a0e250b7c87d8c17ba1718a144c200418020b2506f682fb43fb20ac50b7c820641a3209190fac87c74130216bb042e839041682085b0fce82904490a0afb0531823c4188a3ad0ad84cdcacb2e20be310558301c1cb609bb31b85f42618021fff047a85b7c4e56500906cd9802419421ea136045a426bc120ddb0fed8366c1cb60e2705139ee82bc130bed0504948241b360cbb0be382f8c501a096304fc87e743dba1758a904c266c10767c60a104dc9c4eac17c098fff833842dbd6c09840982c1c1b0e178707139f5846e560be318708d41c708170098fff8b07aa0137d6118955802618020d0904cd87b6c10760a07058385e1c1c4e0a413eb0965c4edc23e8118068c384f7420be3105585fec100e179b062d8241c130e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cb90f6f82acca08a08fd073982c2c3ed61eed04f68847c1c7e0bf5196a83384b4823d2d055f50f963fc609e30f718288c7d294de5867b9d7967b9a7d84aaf2c2c943e0a65653eb294b9483ca5ef10b5c87b3c729e0b4ea0f2d7b94169a7564af72d6b94f5ca0b250b5c8233c171e17032f325eb963eee6764ad72c2c942d7216cf1ca78253aa5cb6d65307282e3a85cb5b2904f15f3961bda17dd2c725b3961bda1fe33fcc8388c1cba17a3122082c32b1cb0ded0fee820f42dc60c2315e858396c3521f770f6f95d9417420e61106a98882aecb436533b2c2c94137a1fcf07029ad96603e0e73070d87b8cbb5209e2a1b2c27d489217d65859282accc3516d6585a693596c352756586668e3544e5d656597008389c1a4e0d9b042d832ec3f3608471a068815cc0520b8eaf32d3994681a4d90a732c204c13361f9b06cd8216c3e8e0d270ba187e0c17060c531a7685d147dd97c65860d8a454a2016c658f8282c942f521f4d3c3259196593238a315145e196164a5aa504828f6ec19be4da504de8fc042f0e084705238366c10b60e5b06ed830ec14b62c0d0b7a8b26477c25ab90f718318c135e7c610f66966929b4b16f5233882c943d720df513af966963e7e0b2d12e8827b41a2a5e4105b585dac42b21fb3063985ecc12161eab108a892eca7415aa5866f87ffc11fa0ce1345285bd4b572092f27ec87cfc165a0d2304f68278c3ed617bd0739837aad14b0b250702824bae14b1ef10fff9c894169a7b2506bb85fdc141e090f0f8787d343f726468bd92c7ffcc64a5d2505f787d34a64b5ef1070f58c963ffe17170fa6945a2ba4b1fff371287bfc13fe0b17069b82cdc1c1e0def0bcf87e7c3f7e087f0fbf9bf141bfe174d2adc5b8963e9a5cb93bc298d14d9725ef1055b85d3486896a2586fa85d34848172258400824243ffe6825064082a043e12088904cb834dc2e6e58253c12d7bc4156d58258b7a9cc12d04b0b250fff97f1417ee1fbf2e5c83814145d5fc58b7a98f12df8b1fff0f7f82c5c2e2e0b3707078243c1bde0bef0bcf87e7c10fe50b8b1e2c3004164a0bed3e22976e4ef0a634537a282814a6c25ac506b482da42ed20da705cb835dc2eee17f7050785c3c3e1e6869143785ee41b7271693ad056b16dd525e6936b4986a4d9725ef119b78a1bc12be0d5f0b5b82dfc1c3e5f450f5f87b34c18a0b4f06fa92aa4d8d27318b062c36e43d9e71693c9857d16422a7270b7a2c7ffcf68a1eff058b85e7cefb24344bda2dc514dd526cb92f7890d1412be77d8b1a2c7ffcc77143458fff9251413fe0b17059b8243c17de179f0fcf821fc3efe55b906ff52516cc8a714586bb85fdc141e1f0f3f22c323c11ee4f612722c7df4ec8b0dcd0fdc9aca2cc8b5e6936b497bc4c3520d5f0b5b82dfc1c3e1ebf047e9c1e2f88b08010592837b41c0a684504b48269c14ee0d0f1ee69ee12d08b09cf05e785cbce609504586f687f8c3d8609c3040e838747c314f85af788257aef0b1fff06348383cbde2088ebdc2c20041bda0e810534839a4134e090105809f616691a5c19319882dac2ed60e730fd9831cc2fe6080b0b658272c2e560bab0735837ac19561eab29429ca142f6e5685859287f8c1a4616e306bc82e8cc2d14a859f5187f8ae50b5c85059254a16164a1ff50f789b214b90b0e050bdb5b21617320b250ff185edcce0a708507228291416260ba32e2c5c21612121fe304bc835e41b620a23058482c4c3ee2086d12c659c16164a1fe3063185b8c11f20a2329985cc16164a760506d38265cb472336f35508a1bc691a5c1905b585dac3f660c73048582a2c19561eab29bc978141a0a53b8af02c2c943f6e0e0533cc5d8163ffe5205058b85c5c1a6e0b3705f787e7c10fe6938a902c2c94900a0ae10f53968e466de6aa11a469706416d61fb304859e3e4d00b0e0504b35201617da081305cc87ee4f4f267f906ce8364c17260897065b9a4e2cff30b2536fc85a9c66de6aa11a469706416d61fb304859e3e41c0a0a56b6fcc2fb4102659f904ce85e4c3f260e17349c567e6164a52f904738cdbcd542286f1a469706416d6176b0fd9831cc12160a8b065587aacc6f26b79257cc2c941c0a17cea97cc2c94b1f21fe719b79aa84691a5c1905b587ecc121671013c7cda5e4d6f158f9b2bc82d9c66de6aa114378d234b8320b6b0bb587ecc18e6090b0545832ac3d56537925bc9ade6a7726798a5bcc2c941c0a0dcea9bcc2c94c6f30b2d3abc994641b4a1f25055297762eaf30b250682912e2caf3797905739a4e2f2f308fd22d09c5e2d2f30b2d225c99462e2f30801048482c943e0a0ce1349c85b843dc20ad10b5c87e9ce3720c66bd3cc200412120b2505e885f443fa2083106ab8235c2fae0a370f9b82b5c11fa46b93b548e634a0f20dd70f829c1e619c24fd8a83cc37b4165a736904f682dac2ed61fb30639831ac16361fab0b8692764ed421f1d041e82532a7734fb1279058ee612ee0def2f788287abb730c010fff83104a2d21716aadcc7ffc197e09cd3f3498da4725e2f46a4dccd134e3733a0134a8832ec2d763be106cd8216c14f60e27057d8331c471946b987028315af573226f059256ae612120c1b1dd68386ae573358f301498ae619763c1521485f2e6139a6368ae5cd7bc41afd6cb9af7882ffa99735ef1057f5d2e6b0520b7eaa5cd7bc416fd64b984ae87ba2897316f531585e2e61802099b04a38290413321ebca85cc2014927160b9936687f8a81731ffb06038216c1cb60cc704dd8b822ae73633906cd85e1c1c4e2e0116668d3a4118e324f066a58ce63df60bfb37d85f4e63fc60b0b0f85839cc16e657a91a27992a411362accac9cc291c7e0169398f82924e63de242390fa685bd4164a5c192d1c85ea494720b2d328c836943e4a0aa52bec568e6164a0905358c528e6164a0b9933cc838141a5d4239859297b641b4a0ba50f9282a94120a0e050400824243e9a503905d085bd4bcc15039a9b08a35c3f9e08fd27ec9df64185d4fd98f668da52efb30b2d2becc5bd450de) (ReplayFast.packedGroup 6 0x712d8592837b43ffe0c65158e830ac14560d230639839cc15960deb070d835e42dc609e304ae948b63fba17bcb116c2c941c4e7b9506cd85d3c197616b9046c83194563a1f6906158348c58e9482d840082424164a660d0b7087b849f9a0e05073353f36164a09f521e69b73415a216b90fd38319c2e0671b904218d4b440ad43cd84de8ae3cdcaa1fa6b6e6c7bcc13e60df30fd9839cc12e60b1b3b66567363ffe0bd106ab85f5c146e0d370f9b97b32fd9b60b925a057b363e0a66cd047e82b5aed9b0e1b047590b92cd9b630d216651b3619763c153e4056b36197616bb2566c366c10b60e2706639f332859b430d36665f3365c0209f513eb5b33613ea6e550bcb5d3362e064e64aa66c7f8c3ffe5f4d0b618384c12261f17064b822dc19fe1eff3fa6c7ee4cc195f4d8fff959341cb26b4d0bb382d5c2dde0def0ff794532d69b1fff26a6827fc2e2e0b370fbf9e524555230012e505353611fa16e72ca685a9c1c2e089728a6565362dae09df20a6836fca29b205717978291a829b560d33065f936100209090f8083224f719764d847e839baac9b1fff2746946349f1a624d05ab837bc3fde1fb92dc658936e89a0d97066b87f5c1c6e680d04eb5d1363e0a0ce10fa682b9c3ebe2b2932c687ee4b71a08ff0fff82c3c14fe09ff2902824fa9f1b0a85073b831bc19de1eef2c065ee36e60a1ee6adc6c204c3e0a0ce107378aca415ce1f5f32c69263415fa179304079a4e4187d658d8fff8383c10fe177f249c828fa931b0ae70faf969d2a31b0ba70bb38339c102e091734068279a9d1b788d06848204c3ffe0a850bc287e1416ce1f670bab839dc18de0cef0f77827bc17de0c1f05c4831243d261fb922065e2363ffe5f0d057085a9c3fce0e17058b8225c3f72630caf86df0243f72610d3586964342f9a08170feb829fcc6196b0d8bb382d5c11de1fef3186cd034861b099b0fcd8296c1b36085b072d87d1c1a4e0a4717008b012b21b490d067085b9a921b0ce10b6b8277ccc19610d868b824dc681a099b06cd87d1c13ea28ccab06c23f415bd660d868482c9410265a750bc287e141cee0c6f0f778207c17120c490f4994c941566440d2c065903611fa096ea206d2034f01b0ce104b75603616de680d8fa69cc12901b1f4d0471827d4a7ea099b052d8366c1cb60bfb05238815c96f273f504b75efd63f3a1fe9045e85c0c3e8573f5a37a8373aa7eb096f047e87c1496f20c0106e797dd41b0246f505fd8201c180e0d9b062d8396c3db617870bed826ec817208d90fac87b943f823f9b0b7887fc28deb0b2506f687f8cb4821f6f069198cc4683e6b65073982dac2ed616eb070d87ecc18e616e3058d82a6c17461fa3058987c742e5a0e45062e85d4abeeb0c0105209cdd4197609bb06cd8396c1af6178706e38301cc2e973758600823643eb216a13aba8366c2f0e60290f475d5d615b60ddb069d82fecb482385b063887fa43fe21ee5122f585d68cea7e74a0bac2754fc297e7585f68315419aa0b63064a87e741b0678b8a33ac5a6415e20df8ad3ac3424164a081339aa828b4125a0d2d06fb8327c177e0e7f0449952e411c60ab30fa68d1543de279b4a43ac300417da099b052d890f41b360e5b0b818380c1a760cbb05fd87d1c148e1f9d0661822f43e7a0b59132b83352876b0e0704838366c2f360b070bc382aec2ff62968a2daceefc2d6979b58f8299ad411bd69b585f68380c13ba16b4a8dac360c12e961b58600834ec1c0e16b50f5a85c0c1c060bc10ff459ad61bda0ce13daa85f5417ea47550b9f8a6fcc662341f073982dac2ed617f3046585b2c2e5608ab0435839ac2dd60deb070d87ecc18e6090b058d82a6ce86a51350f8e8388cdc6a5e35040082c941bda1fe3254285b8c18ba095d05c68318c17460c79058995a142e5a2bfb1e2382234d26b16a53db48a93c136151358fd1978d42dc60d230717578d6e2020b24b71ac2c941bda0d0d05069a8d43e3a1fa3388085b8ad46b0b2506f687f8c2fda0e5d06ae892f415c60aa505d18d632e86b08010592837b4cfaa0e153bea9dd541846172d0b8685b042e2a17ed072e835745c9e24bcbbeac2e54f5aa0cd4b3eac2c941bda60d526ea87c743f46083d071e87b8c15c61f2506118f17446b94dd5848482c941bda1fe30bf68388c91aa1f0d058682c4c3e5a3fbb05d185a24ff320e4d06d28381416e27b69282487e52f5ab0b2506f687ffc17f60c0706cd8396c1c5e099b0bc3826ec1c0a6b65046c87d64107a17bd36728fe6c3d5d48d58b96827b46da22806b06ac7f8c683e0b6b0fd982c6ce58277558ff182c4c17463ea0a3aac7b34b6a97b55a90287f7ab6ab0bf513cc82254b2817355840082c941bda4a5505f287f943d3e085f27c282acc123e08fd34aa87c1455a16955959487c148d821f1f0f669f88449a97e55859283814179d6e55a1b285c0c937262b93014836ccd982352d05f48b27294ab645505a69515411fa1f4d2f789d1541bbe1f0535125d15619c254558f8293592c8ab0b25380a97e543e660ab32f78986a411fa0ce106fa87c14b3295f95a0ca97bc4c35208fd067087c141bea4394bdcac389c1a4e0d9b042d832ec3f360847201450e56b32a2e0107138349c1b36085b065d87e6c108e33e905a75665689220b4eb4cac2c94100a0da50f9282a94e14941958400837b4952a0a690734825a43fee0901058087ddc7652649526f252a561bda1fe3344a85bf43dfa1fed050e8337cd8ca08fd041f9925617ea32d5244a962563e0a4c14b44ad4814a129489595549c25663ea6760a84ac7c14922a0b5f047e83384ee2a4fd905ef5dc561bda301f1a0f839cc16d608cb0b6585bac1c361fb3058d96454950a082f069185b8c18c61fa3063c87c7412ba5684ac8ac2c941c0a082ea48ad579417ea08fd06709045665aa4c14bf0ac2c941bda1fe30fd692a14f9ca1f1d3fcc8388c18ba0e5d05d182c4cf182172d1e2387e3457f61725315053056571e3d5f17008389c1a4e0d9b042d834ec19764a40b80ac2424164a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a8385f685db41c0609dd05f49dd74f106179b046382b0c798e0db306cd87a1c1b59788385ad9700ab1070bed040987cd4116a0d351d2b8c71c19aa0c75053a85af46dae1f4304e887e743e8e08c705f48366c2f361f3b06bd8371c16b609871a2385c4c3fe20d6304b285fe4485a0d98ac81d400c82060d9b06ed8dbc43dca1ff0a081c2fb41b760e2717008bf6c6dae08c70bcd82d6c16760c7b04839b00c3f3a0e0304ee82fa4176a5c03872882242d8070bed044e85af415321fe9066a85b642e06173505ec85d943fe1500385f6977f41b36175b05838389c5c02343d046385e6c1676090734da87e743fd216bd054c822f4827a0a5105ba577f617da0d3b070387d1cd36a7bf4b2fec3424102649fd06969a7f665aa5894a4fec342417da0813297e8266c17360a5b384a97cf41b36179b072d828b41c5a0cbb070385c1c148e6cbca97ec342410267b7d05168cb54ceba40ed327e87c14e57164fd85f693df419ca2e010fac823641c4e385b06cd87e741a7616bd21be833529efb5b7d06cd8389c4ad21f051ead5edf63e0a457cadbec34ec3e8e366d1a1e90df4b97a2262a1bec300417da0c95054a87e7414821fe904cc82d628afb0d090409951f448be6e7d19f49cae419760e2d06cd90ed4df796e7d860083424102617870fc38211c1b36179b042d832ec2e0e0d270fac823645c020de907168290418aa5890aa3ed06f4f0fa587d0bc35e1f6df7a587d86cd834ec19760bfb0fac8236470b61fe9054a986d2df7b0c01068482fb410260b0729de83254152a1f9d0520956f4f04153bd868482fb4102616b50f5a8380c3f3a45bd2aded9d741c5a473ca2dec300417da1f59046c999742d7a0abd05e09e2e2837b0bed07038241c1a0e0d9b0bcd8216c2f0e0abb0bfd8231c2e761f59046c8e16c3fd21f9d054a972f6de7a0cd4b65ec2364d36a74bda39e87e72a97b0d090409958f4145a092d06968305c106e08930b9f8237c112a6d3caf9ec339490e96f3d85f685af43e7a257106728330a8e7b085528da5ecf6555208e10fb08266c1b360d5b070385ad43d6a170304485b4f63d9a793d22da8381c1b36099b164c5e4f68eaa3f010bc38366c1c0e0c870f6398502827b0d113a908eeec120e1ee50bcd89072ac7b7cdd256e85b5c2ebe0b8f0b818e87c3e221711180b9b0f4571e340d27ee5b0f6137a097d043e8815c69ba178704238be5c1c860d9b042d8965c10f61f27061d85eec1a4e43dca7eec30041a12675d20768ae3c709e33e9052082d2419ca1f9112cb8966a87bb772105c7824241a120b250b818e87c679a294f0f8887ab42e8a08cf0b6c82d243f9e09d31e5287f2477ae1fc30fb485a2413c60a45060d8df5cf6427468a56ec23f465aa0ce12c4a951b417ad7cdd86008342413c20de10bf082f9c2dce0895047e9dd741c060d03386ec2fb481da2c9d0fce8215416ea6f5d85839bac42e0d775d9d2b826d2aebb2c993dae59d7619763c1528385ed76a8da3f01073e85e1c188e0a4706cd8316c1cb60bfb064387b1c110e0a5b348e595761732455db9aa8e03411fa715d0b7a82f7ae2bb1f05298c54576164a1eb91a2c882ec5a762915041553976bde216b6bb2ec2fb4173a5e68b32ecddc417d9465d8bd9829cc1ae61fb3073982dcc18361f1b0f759bb62f8bb0d4d05718a23418d54c5d926e83352e8bb09090fb687cb42e5a599d0b4482644ff39485d86f687ffc3e3a34750bde501763e421f94bfcec2c941bda1fe30bf69fe6418c60ba305898d0642e3609c5063985a2c2f16174b0ff592d8495c2326eb6cec308c9b514d9d859282bb416d61fb3121b8371446b9599d86f687ffc2f7a4da9041e85b8c1c1a0a4cbf4ed5a741a2e0b250b739a014a639569d85f68204cf63a09fd06fe82ff4126e1f130fdc9727415be7c9d847e8fa72b93b0c0d0fdc87c1415be0c01047e8a3343e8e08c706638366c2f36085b04cd82c1c120e09870b5d895744ae20a95052082a846e8d7b1d85929cc741c0a0a57368e5cc76863a6d1ca98ec7ee411fa521ca18ec7ee4a43a08fd0b6b5b4763f72666ca68ed8cc4683e0e7305b58386c3f660b1b25425a476112a1ecd2c105c476183624ef070d5847618020bed2a569487418d20d6905b4835dc2eee0bf70bfb9c87413ea46cd05ac5c876e60a0af6a90ec300417da601d06f282054182a0b77053782a7c2d3e581d398285c7ab03b09f5068f8335417f64acd0ffd5807618020d093e76827841bc217e104a4835241b12084928c6827d465aa16e70f8290bb4181a46cd20769de843eb261ed0f59836cc5c020e2704938366c2f360e070f4385c1cdc8161ed840985db46de2259b06cd8231c160e0d87071385e6c120e09871c0c98b8416da0d3306aa82dd285db546d05f35f3b618020d0938b682f4418620a310524839241b2e0cd70feb911b42dae496d05fa99db281db178704238366c10b61f4706938b8044b35676d8f82951b417ae1f9726b498ae43fe21f590f728d9b414ae63310fa38348c1ce60d9b070d85e1c2dc6324506318395a92db67f904eb5c5b6dcda0d57073b831bc19de446d33065b9b68cda17cd0beb999b2acdb1f6b153d599b617325a74a336d5eb417324cad051798ab294db080106f69cc147b9a09693dc25f1b63fc60c23067182c4c10da0d4caa36c2fd465aa5a40a236c2c943d727c65235485ecc14e60d730fd9839cc16e60b6b0f8d87bac547642e4abd6c24243fc60b99265698ab43f9a0c2d115d85dac3ed60c73073987eac1bd60e1b3f5685f7c3ebe69ad059f87c149fb169ad86f687ffc1a4649d904f1948b42dc57ead8f8299ab45c021f5f384a8917c3f1d66ad87138349c1b36085b065d87e6c108e33e90fc758ab610027355064096734d95b73050f6b532b63eae089f2d3a552b6100209090b808220415c20c890b538369c16ce08e70ff39f9342faa0b992796c24243fc61f05241683a14130a0d853d5c9d934164a081304e7988b45c02712d0b5c85a3c2e9e170310d29a544170674cd0fc18d3b4f121) (ReplayFast.packedGroup 6 0x767338b985e1c148e0d9b072d832ec14b61f590f47830044a020de90b509d5d2e2e70bed0fce9b4cc17d20add0bf482774a1c2099abb39c2fb417f617fb06038366c2f360e5b04cd85e1c16b60b3b04838261c13761f9d19f490df415ba17e91a23511ce17ba0d83042a85db4fe860e2339d9832ec2d7609bb06cd8216c1cb60b0706c38331c180e0b6d0fa183354166a0974b9d9c2424164a1f5937888206415321e990fa7832bc18c60ac50b718306c41ae1fb3048587d2c3d9616f9047c85dc48ac20878b759c2fb49f4636d705af8338411fa2b8f1c279d4cc11b21f5936598227410aa573906f485e3ad96768b317008389c1a4e0d9b042d82fec108e6d32b459c300417da08133cd09ca84da6617870fc38366c2f360d3b0fa3822ec15862b65056e8d93c3fd216d306c087f04561a0d990f7c8f81ada670bed1834899a2ea670cbb0b5d8366c10b617873448564ce18020bed06b482da41aee17f7050782bdc9c6608fd047b538ceb59a4280bb19c2fb410261fff06ce82e742d860bc30be18264c1b260b93044b82a5c196e0b0f062f823fc193a1e9d04ff979a43f721ef125b4980ccbdb2093eb019c5f5413ea4bd2bfe9c5bd494d95fd386f687f8c1c460c23067192174162617dd32d1821b418654bd3ab899b74c3dca3be1041d8366c3e8e6e80b6e9c300413be1f0505cc93c4c2d7e79533be19347418360a1b070d82bd43f660c7307398242c15161ecb0f9582c6c19160acb059587eac15360a2b0fb587cbc1a465e932a6982ebcce264c5305205534e12120b2506f687f8c18c67b530b9285b143d8a168905898d0642d622bfb057687de4111a364305ae85c52f6a7090906f69354c2d120c6d0bb888364f8ba16f90548834f43f294d538592829142d620c650ba89be82f2a70ded0f978348c9ca617b30fd98306c2dc61fdd3fa183974b6854e53a6299f14c89820af505b585dacf842711d0fd9831cc19560b1b054d905d2f8a70c01202997a4c14814c5386a7837a4d0a608d90fb285aec4972366cb429c5c0c1bd21711046c89fa42fb14053840082c941442671304c082ebc3d620c630b718306c14361fb306398242c151617eb058d82b2c3f5669930fbc85c94148a0e453e188b934c5e2235cb4c9c20041bda095d0f6092174111a17dd154157a4e13360b9b0fcd8366c2f36085b056d8376c1a760cbb043d87d1c11760c3b0bdd823643eb264930ff49124c3eca366cb249c37a41a9d4493868487fa42e0625350b6c82f643e220b4906388ddb4586e3e06b789d338418014f13ad2087b347b315713847e8277ace27169905789ab844ae15b13b68982e9c1b2e0b7706fb98c4e3eee49a3164c8eca4d3f96d138400837b4b2c60de505f285f943fca0ce7066b8327c56527e55048f9268cbec2401304de8fc04894217870fc38211c6c7a0d9b0bcd8216c1bb60aa706939904cfec60b553e3082abcf6ba48130f8f5904e112a17550f8f9f184155e4813863198f043dc6288d1f505004e18020bed308e8cb54a8da1f1f1c27903b4deba5ec33bd08966c3e8e08c705638366c2f360c5b049d8361c128e0dc70713838ec120e098707238271c114e16fb397183254152a0d550fce829041b062aa134a18399416ca17f105f882cd42d467642b971c300417da7f63042a831543f3a0a4107019810c10ea0a7524719c30c155e53c137e05238e1cca0b65058282fc4948540e3a4d18b262fec77e55048f9dd8c65aa0cd4bbb1c26f47e0244a10bc387e1c108e363d06cd85e6c10b60bfb05538349c11aa1ecd0f8f98f0485821fb3060d94f0413c55963860082fb4b8c60815060a828542d3e0d1f06709898c1b662e0107138366c17f60e070f438335411aa09430f6689572c4c708fd24408fa3af8c7172d1a7a5718e164a4fa3040283814bc6a0c0106849418c13c20de10bf09ce8c2dcd5063852b87f3c80c749a3047e8aaa482296fa3a4d195d729f4754bd06069728cc3460ce10b7385b5c61aa2b8f1a065ce8e17da08fd20769bd74eb461f9d070183254eeb975a386c19e902ab470b8d05865968e12121fe31543820cce1c21688a4d1c296ce12a0e5b2c9c5868e1a1208130516838b41a5a0c17041b85e2411be0bed15549ecf417360a5b064a85e6c1cb6170705239d2f2b9475023046f9028cfd3974a386f685ecc14e60d730fd9839cc16e60c1b0f8d87bacfd9a09e2a051c2e642dce7b2304de85b5c571e1f05372a82e3a8e471fab04465ec8e2dae77c3060d8286c1c361fb30639839cc15ea090b0f6587cac18d60b1b054d87dac6dae1f053891821f4c2457123a0769cae4171d6123840082c943fc6176d04be8815c2f0e084705238366c10b60e5b0b4387d1c18760d27052d82f34c0463be13e3082824162616af0538821b4174640230f628353480ba16f8a811c23f4f78560238611996a280470dd304368881c15da0c8315415df0e3dc609e30fd18388cfe857bc386008342417da6f8304f0837842fc20d49196a903b4ef4279c3042a835543f3a0e033bae5e70e17da0cd5064a87e74e1ba0d83068182dd46932381caf61c30043d660db317008389c124e0d9b0bcd8381c3d0e1f470b8382e1c1a8e44c3042a8360c703a0cd5059a82a54d2860a40a261c2fb43f3a34873461c325498ba1f42b861ca5bcc9c22165058882ed2fe870ded242e87c7415d616eb0fd9839cc18361f1b254256d0e3fc617b30539919743f660e73242e85eac16d60c1b0f8d9fe6417466543858985cb4500e0b8d05765a50e18020d09040985db48e7a0b75055085aa43d7a0e3305b65d90e1a120d350b9a8274c2f920b490fc88d81a94870c01068482fb410260cd5062a82154148217630fce8380cc0860a75063a821d413524ba105a48c95c18a560438600826d458ba0bc106ee5be0e18020d0932fe830c414620e31072482e04108209890fc48cb54ceba40ed0f8287d6411b20bed2c819620cd5061f9d0b5e82a64117a0cd5065a82ad43e861f4704638366c2f360dbb059d831ec130e16d90ff48941c17b1))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a3b064082a0417a21ea704cb8355c11ae17d7061b828dc1a6e17370f9b9e094f47608f53f3887ee4ccb60ad6bd1ddb2b4b4771fb92ce65a8ee3ffe7633281d87c5c192e08b70b878207c14be0e7f067f87bfcda3a08f50fdc87c142dea0e3f203187b7aa0771fff31ed831a4134e0ba706cb839dc16ee0df704078383c17321fb92d3a823d42dea6313067b58f6e3ffe735b2edc9836cb9b60b37048782fbc2f3e1f9f043f85dfc3efe0dff064287ffc1c9e6edb17a39cb6cf7916edb87138349c1b36085b065d87e6c108e340d38e4980a295b71fff396dc37342dbd52db86e69b9a43dca269d17a35736ed1b60d770bfb8283c191e4f61226dc23dc2efa08853b225a36ea64a54b930d4837d481b560db86d39baa281b71f0535ad9b5a4dd525ef1272e8357cceb71fb933368816480c661a8b5adc283cfc894b5ba722823dae6b70ded0ff187ffc11c6465b068e82bf42dfa1efd050b8245c1c6e0c0f0f778367c177e177f0ff682874d8ca083f05cc87ee494aa08f5066f9996e3e0a4062a32dc7bc4b4b57a5b8b7a907cab4b70801048487ffcef360881057085b843dc216a706d382d9c11ce1fe7070b82c5cc0b67e4d0bea962a4e0b71fb92a6693cb2c0b708f50f8282b9cbce216f5203187b9aef37080106f687ffc9b360be50ff285ddc18de099f0bcf99b0411ea16f5058f8d744b6254d9b8fff9282c2e2e0b37048782fbc3f3e087f0fbf9a4e43ffe0a3f298587c14883629bf2a6699c6cf53616e33fcc94a6af5370c1b070d87ecc1ce6090b2b3654a6e1bda1fe30fff8308c623e1fb3048582bac1636566d0f8e82c4c1ce60e1b0f7185f74107a16df154187bd410da4d9d0567826e4b2d60e4eb38dd846cdb3a0ded0ff19146c3dda09ed05e985cb4665a0b130fd987c6c18360e7304f185bac4cc5451b86f682dac3ed61fb3073982bac1c3651a0b08dc2004164a0ded07119d06c2e5a09ed0bb587dac18e60e7305f987eac15360e1b04f18397418ba088d3e318fcd457f66934ba0dc7f8c683e0ba316425106e11ea1fff0b6f9f024100209090592837b43fc61fff057a9c02498d608a50b5287d442d720b510ba882b3c1c9e596b060d8286c1c361fb30639839cc2f661f73048582a2c17161f4b0f6582bac2fd60b1b0bb98322c13160acb0fd582fac15360a2b0fb59b5ac91d60b132a95821b41d060aed0bf6838f43e5a30071f5085a242ee20b71070682434141a0c7904c082de474d948eb8400824241bda1fff061185cb4f8c60aed0601831b42fda0d5d0b4482234161a3e8726a982ac42f1a087904c0833e4163208a0b6b5c7f8c3f460c6305d19da84fe86496b0589565aeef8609bd2945525ae100209090b96905a415da1fb3063683134109a17b30fb98242c17160b1b0b4494b2c16324a8504508286c13020c73058a82ac48e454c6b86f687f8cb05674a33be18306c14360e1b0fd9831cc1ce6090b054582e2c12960b4b0fa587f2c18d60aeb0bf582c6c15960bcb0fd582fac153609f3051587dac93561fa305d19da84fe860b130b9692b2c15da0d5d2ad1526ae12120ded0ff1964ac2fda0e232c5583364c5560b1304369968c15da1f2d0b449f0c413224b610f8c8e63ac5570ded0ff187ffc1826172d256582a0c1aba3f5d044685ac4165d58ab840082424164a0ded0ff187ffc1d06552b060985cb495960aed05a98357418da0c65044682c342d1217c50b5887d241562178d04c09b2a42e420d210468554ae3fc60b1304369968c46b9592b840082424164a0ded0ff19fd0cc8560b1304369968c15da0c6511ae87cb41c7a16891f508353410520e0d048685dc416e20c7904c0835144e2a1779046082342c8571fff06118300c9595582b8484837b43ffe09bd3c259532c18360a1b0fd9831cc12160a8b05c585fac16361e9b064582b2c16561fab054d97f4ca59679cb242e85f7455060aed063685a24b8e20b2ebce5c24241bda1fe30fff85fb418ba4acb0589821b4cb460aed11ae87cb41d0616893e188264496c21f191b5c52b2e1212172d3f5454b2e1bda1fe30fee82e8c90ba0b13072e83174c49554cb86f687ffc96966b4b0fee8318c90ba0daf3aa582b3c11321f59065d826ec1b360e5b06dd829ec2f0e0c07056c94042d6971fff36a552d2e1bda1fff294582b3cea96485d0fee9b52e2dc60d2305975d52e1bda1fe307119fe641cba0c5d05d19b92c12161f0b0fd982dcc2f56089b32a15b92e3fc6624b058982c6c2e361fb3063985eac13d60a6b3a2e9568c15d9624b848485cb415da0c6d05c685a24161a2bfb0435839cc2d35784b8592837b43fc61fff05b585dac3ed61fb30639839cc3fe6090b04a582d2c18d617eb058d87eac1bd60e1b072783364a5160acf3a2e9862c90ba0e233fcc8397418ba0b0d05d182e3495c20b131fae82514788d618b848482c941bda17dd0fee830f4107a3f5d061c85b8c14720b0905629f1b42d221f70a945c37b417da3a01065d82aec13760d9b0bcd8396c1336178704a38391c180e570b242e82f743fba1f9d369985b8c192a1f030fe183772ae170bed042e9fe643f3a09a3042a82a6418861ebca985d2304fa720b250f5c884544e460dbd151d82ef4c9520aeb073987ecc2f960a2b0f8d8306c12120b250ff19d4643e5a172d0b44936a416260bc50b71831941a460d44a505c7ee4ffa6593305f68204c17326df304ce827f41bfa0bfd0bc98345c126e1f13061f87c14c0160bf5056f5802e18020adf0670823f43e861f4704638331c1b36179b042d8266c160e090704c385aec3ff66f1312ae9fb843eb16df38684907ccb3e61f052f79825249f4609e6acf9c23d413ea1fdf05b78279c13ae7354a0f9c29bc95e6171eaf79c204cf5e6660d3979823d410a64fa30fef5ebce1a120a4904eb92bce13ea5b12b979c34241026660d047a9bacc17120c49064987a4c16de780d3206825bc1ca20bed29b98236419760abb0b5d826ec1b36179b042d8396c2f0e090704c38331c180e7373223987e72e6e70e03346154dce88e6) (ReplayFast.packedGroup 6 0x53979d4487ffcbc8e6e6728cb82b842d4e0da705b387f9c1c2e0b17044b8379c15ce7197b4f39939aa32f1fff398b9da5c2f4e0d770bfb9b45c121d76978fff9791cb12e1717059b82fbc10fe0cbf0b6f87ffcbc8e69e73113828fc112a1ecd0f828338452aa3ab90f7a87b52b12f08132c139825c3f260d17368b5825e1a1269e70fdc99c5c129216e73ce39889c13cd6717af239a79cda2e17570fb79949c12dd7317840987ffc1b260b93054b827fcda2f0c0105f69791cc38e6e1706b482da43dee711725b382bdae22f08f7157b823f419c2428119ca96902dc2f5e472ef39f05c2d7e621704ef9a79c3d9a1f05047e8338475725a40b10bd871c96ce093ebe0bc2fb4102661c7380b827f46c4a781725b3830faf02f17d5056f9791cd3ce7c9cb80bd5f9c164a5e4730e382accd3ce693905ef9b39c16bd57e7bdf382fd4d3ce7e06bdf3cd8bc164a61c7047182accd3ce666d047a87d3491755de7af2382f5c2dae5e4730e387b3411fa0ce125b3880d2d3cf0bed0fff85e7411ce08d7043782a7c1b3e0b9f0fcf8297c1cbe3a892c788347c95ce4af930e352b9e164a61c7047182acc19c21f4d3d2d94c72d9cf1fb9047e833841bea715cb273c7ee41bda70e7058e8285c186e6466b873cea24fece17e7063f9529afecf080130e38238cc2ce73670f80822043e2e78a730e387b9c96cf1f4d31135cd9e10020ded33d383a0414d20e6904b48343c12020b0106fa98c4c19ee16f505929871c15661f4d3af25859e10020c81054085cdcf8cd6e678fff9791c17a21ea704cb8355c11ae17d7051b834dc3e6e526786eb87ee415ae7c67b0e387d34e8ce62270f6b5d19ec38e08e33c535919e164a0ded0ff19871c11c60ab333d3834742dfa1efd068987bbc3fda0a1d36329e29c107d67a7ae53831bc113e085f2d538ea24164a61c7047182acc3d9a55a70bea82fd43e9a6d12aad3c2c94c38e0ab3058f9a6542dea51a70fa6919b2a34f0b2530e382acc137a3f01142482c14179e0aaf3c138f734b83243e4ad53c2c942f5240e3058f82c94c38e0ab30b7a97beab94f57270677831fc751254a7b0e38238cb14e78a785fa9be8ab14f0b2530e382acc2fbe69953232823f4164a61c70559897d43e9a716cab93c2c94ca4e081f3c93838fc2f520b2530e382accd32a61c70b7a87d34164a61c7055996ae46e596527b3139a49cf24f40e3047e951b2d24f08fd0f8283384b4820bfb06038366c1cb6099b0bc3826ec6b3a1e8eb313c37d4bc8e3a893c139709cc44e0b6f067091572c44f0b2530e382accb0495c2785929871c15665b692f2382dbce142655cbc13c7d34c38d5827868482c9410265e470be6828b4125a0d2d042987f9c182e17d7041b85fdc11de169f0bdf825fc1126173f0bd487ee411be1ecd30e38238cccda0ce1047e96d542dea1fdebce3c2c94bc8e61c7047182acc17ea54bcb0e3c2c949c8e1fff2f239c31c3dfe09ff0b8b834dc166e0e0f0487837bc17de179f0fcf87efc10fe177f0fbf832fc1bfe09cd1d449f9a4f9722f4706938216c3f3649c8b863c2c94ea8e74b92f239a0a43d7e17ff0b7f8387c1abe16b706ef87a5c3d9a5d47067285b943dca2e012250837d44d395d47b408909841bea31b2baa3d791c1aee17f7050787c3c191e1ef727b0823dc3d9a177d06428abdcd6515e47860685d34ac8d4e4786d385ea4dd515647859287ffcbe0e1f33055983294134a17a50fd282194bb727785306d98d14d08e0d770bfb8283c121e1f0f226d8323ad08f1fff22439811c9972177eb023d9a1ce30e765d3c1297bc4b97254b9272e9b2e49f0a5c1106af8c68c5f9e3ba93fa682c6c3f6661a9213082004930e0bf5108a91d843da209bd062c890ec74754987afa2834fae30f1fff0f7f827fc1a6e0b3705f785e7c3f3e1fbf043f9c21acd0f1fff047a9721c3dfe09ff069b82cdc17de179f0fcf821fcb10d5c87bb2e97bc4a9724e5d29928357cc10d44878fff9b5a43efd58878fff9821c3f7e708786ff92b6cfcd16087af7888164fc0e0ddeaf83c2424164a1fe30fff9001c15120a850742826141b0a0d670bb38255c16ae0a7704bb87ebc10de08ef057785bbc1bde17ef0ff79401c2f525e07047a85bd41ade0e6f3f03c7ee4ccb55e07bd5c94574a99a1fb93d0382cb49e5a0d6ebd03c37b413da0b6b0bb587dac3f660c73073982bac13160acb070d9a01c139e0d2305bc835e43d6264b8b403c37b413c634370f715401e164a17a931a25001e12121fe30fff9bbec3f9a082d0616827dc17ee089f04df87efc18fe45fb059285ea415da176b0fb5831cc1ce61fab070d967ec145d45fb859285ea4b97159fb8592837b41c0a0d230b7182c3413c60e5d228d57bee17325f4cb77dc2c943ffe7d3b040283694174a1f25055299dec3dfe09ff058b85c5c1a6e0b3707078243c17de179f0fcf821fc2efe1f7f34ca828fc9ef60dff0fff9fdec3dea16debfbdc7ffc2dbe3fb9296d53dee164a1fff2bbdc3814165d677b85f69adec173a28d72f345adee164a081320bd8214c3fce0c170beb820dc2fee169f05df85efc1cfe54b934ca8238c120a1fdf0fdc9983411ea5b12a0bdc2c941bda1fe3359d9c2ecd0f60d1d058e82bf42dfa1efd050b8245c186e0e370f778367c3fda0a1d057f9b194120a0e05041f87ee4cc1a587b847a9418ad0f76995203d87a9c11ae5a3b0f6b501eebf764b79299257eee164a4bbb2edc9836c2dfe0d5f0b5b94da4fe9a08f533ad52eee164a0ded0482838149376171d0f8b8325c116e0a5f067f87ee494aa08f50b7a9418c1c7d49bb84009aaec11020ae10b538239c1c2e1fb9235d823d42dea50630f7351aeea99a7e4d0bea93cb2d5770d2f3c5d823d43f726cbb06f28339c19ae4cacb65dd29b413ea0cf728c685c7c13ae5094bc5dc7ee4917670a52c8a522ee2faa5b12b85dc300417da0d6905b4835dc181e0a0f219d87ee411ee0bf50670823f48d9a0958b59dc238c17665ef106bb8283c96b5433bb85282bdafa770b250bd4820043ffe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1fff30e39eb5c3dfe1fbf0bbf95deca72d7ad7af239609c99ae0afd048b838dc181e1eef047f87cfce32e0cdea66bd791ca1ae16c3064b822dc2e1e081f067f82afce32e1edea86bd791c8eae08170feb82fdc19de0dbf053f82cfce32e1f5ea3abde55cbc8e755705b38355c2eae0d7704f78307c3ede1fb934f399e9c12dd7557a4ab8225c3e6e3a89368b5e55e1a120949054b9255e18020b2530e38238c15665397040283694174a1f250552824141c0a69952e2b8310415c21ea7068b8279c3f7209f52cb15715e10020b2530e382accd3ce4f97302b85c042d4e0e170f739c16c3f72587ab02bd791cd3ce6d1705e8828dca4cd4f97860082c9417da5e4730e382acc1ad20b690f7b9c45c8675) (ReplayFast.packedGroup 2 0x30e387d343ffe5e473beb831a4174e0d97053b839dc1bee080f070782c3c2dee71970fbb5df5e3ffe5e4736eb8339c19ae17770fd7831bc193e099f0bcf8317c3e3e7197048f5b75e3ffe5e473f6b82a142ece0b5704bb823bc2dde0def0ff785dbcd3ce6ce707375fb5e164a)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 22 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b22 : f 22 = false) (b36 : f 36 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b76 : f 76 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 72, 87, 97, 153, 169, 180, 193, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 44 ||| 2 ^ 72 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 153 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h44, h72, h87, h97, h153, h169, h180, h193, h207, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end Packed32Bank.L0Data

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
theorem Packed32Bank.L0Proof : Packed32Bank.R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L0Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b36 b43 b48 b76 b84 b90 b96 b103 b107


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x16b066b4135a01ac1ead0756c0d58355a0aad01560e56e0cac04ad0456802b07cb60f2c072d0d9682cb00cb7874b034b40a5a092c012d0f16c1c580c5a1a2d05160116e1c2c0c2d0216820b000b61fcc0fcd03e686f302f37c07983b9a0dcd02e60ce68273601cc1ecd076681b306b3705660166873341998099b0466006687d341e980e9bc3698169a034d0ea606a6c0a98129a014d0f260726e064c0a4d0126871303136044c004d0fc683e301e37e1b8c0b8d01c68763036340b1b0cc604c6806343d181d1b81a306a341ffa0a8c07fd80a306ff417fa03fc0c8de048c088d0efe802307c341e1b03860d8682c3406183a1b834301434121a010c1e0d8383018341bfa1a0c0a0df010602fe867f4181813fa040d8203000343fea0ff407f5c37e817ea03f50efa00fec1be80bea19f504fa00faf0f7a0f7e83bd41df80dfb0d7e057e80bf439f819fb813f023f401fa1f7c0f7d81df06df416fa037c1d7dfc1af80afa06f50d7a057a80bd61cf40cf5027a823d003d70fba07ba81dd436e816eb01ba0eba835d40ae832ebc12e802ea1e75073a033a869d60a7402750e3a831d011d7043a003a87ed41f680f6b0dda0cbe825f41768076be1db40db502da866d026d4036b0f5a075a81ad43568156b80ad072d402fa0cb404b5822d002d43e6a0f340735e1b340b35019a874d034d605340935009a878d038d7031a0d1a879f41cf8146b011a0e1a819f41868086bf041a001a87f541fa80faa1bd582f500f543baa0dd405d5c33a813aa01d50f6a076ac0da835aa0ad5016a0e6af066a026a8235401a83eaa1a7d83d501d5436aa0b540355c3aa814fa027d06aa02aac12a802aa1e55072a032af8695071f414aa02541c55062ac08a810aa00550fca07cae07941b9505ca80e5076560d9405950cca82650065787a503a540d2a1a940c7d82a500a54392a047c0c95c0928112a00950f8a043ec1e280e2a1b15058a003eff0e8a068a814543f781f7a091581ef004543c2a06141a15c3778142a1c15060a020ac1028002a1fe503f20df2f05f201f2837940bc8177a03bd8679076f41b7a09e405bdc03c83dca19bd07720372c35c815ca02e50e7207b2f81d902d9406ca09bc1d6506b2c03780aca1ebd0cb2075ee096401650f32839901af606641a65053280990719783190219400ca1fa40fa586af02af4374a0ba403a5c05783b4a0da502d20cd2c1348034a1cbd065e0f52fc1d480d4a1aa50552025e80a961ca40ca502528229002970f92079281c941178364b0592005e80c943e783a4bc1a481e7a0525039e049286cf601241e2507128189068970512059e808943848067b061202128209400483f8be0fc41d3d03e286f100f143b8b06e2069e817140a78138b807107b141d8a06c41ac582b100b14398a093c0cc5e04c408c50062804f07d161e3c0f4503a286d102d17071e01a2875140c781a8b02a20d1e8251402883c8bf839101914348a02440c450222c1088147a00450fc2011ee0f8407850dc282e100e161d840d8502c2866102617806107a141d0a06841c3d0d42c1508187a02850e42021ee0c84048504428021020f6003c0f05038286c102c17c06083a0a0d0502820482804161e040e05030286810281701020e028301408083fbb04020ffc83fe40ff037f3c17f007f21df906fc02fcc33f013f201f90f7c037ce1af80af907ee80be073e60cf804f9047c803e03de7e07781b7905bc80de075e41af302bc0cbc825e402f03cf3839e019e40fba1bdc0279871e031e408f208780079e0bdc1fb901ee877703ee40f730ddc06ee8177407703b73836e016e4337209b819dd806e07ae41d7209dc01ddf035c0d5c82ae4057039720cb9812e022e401721f381eddc1e700e721b39059c076ec06703a720d39029c049cf009c0f1c838e40c700dbb0d1c051c86b7415b80473870e030e408720838003987f603f640fb21bd802ddff05ec01ec873740bb033b209d9807607b641db20cdc06d9c35b015b202d9026e0e6cc19b009b208d9006c0facf07ac03ac86d6416b006b208dd83560156401ba09580159c3cb03eba0a590e2c022cc1eb800b20f9903ae03ccf86d706e64173203981d9906ccc0b303332099900cc0f4ce0b5c035d074c875701a661a980d5d02ae82a600a6787260326409320898009987c603c640e321b180b19c06303a32195d068c028cc12b81232011900ae0f0cfc1c300c321a19050c010c870660c1804190ff486fa02fa70f2e072e80fa43bd01bd302f40cf48197403d03dd3c0dd035d20ae901740e74833a604e808e90074869707da707b403b486da416d006d30eb406b4815a432d012d3e01681e6907348297009740cd30d340534809a438d018d3811a021a438ba00681fa981ea0317437520ba803a9e1da80da902d4866a026a601a81ea9075481aa06aa705540154872a419500953022e045486ca4165010bbf80ca074a41a52052809290094c3c501c52005d03140fcee1a280a290114870a030a60428082907ce87f203f2781f206f24179203c81dc906e4c0f380b9219c904e40f64e1b9c06c90d6482b202e76039c1d9d0e64833201327c11903e920d9d02ce0cce82676019c1e9d01a487520352702a404a4805243c901c93074e03248692414900493c18900892084900240fc4c1f100d3a1a9d03c4054ee1b88029d05c480e2036260588198904c4872700627e1e880689064e812702274013b0d44054480a24391019138122022243e3a1f080f0981c206c24161203081d09e0f1c0d0902848242004243c13070403048682414100e3b808207024363a0c080409820202c7400121ff00ff1f03f80df882fc407e03be20df1817c067c413e201f00ef1c0de035e20af101780e78c19e009e208f100780fb8f07b803b886dc416e006e30eb806b8815c432e012e3805c079c41ce206701a71829c009c438e20c700471fe087000710fd883ec01ec407630ed806d8816c43360136380c7074743d620d1c0eb181ac06ac4156202b0051de0cb004b10458802c02474023b0f0e0f9883cc40e60366382cc00cc41c3a061c1a1d874c034c40a620a1c0131f0718010e868c4146004621c1d870c030c4183a04300831c0060083a0fd103e80de8c17a007a21dd106e8040ef02e80ce882744003803a30f68076881b443ea01ea387fb01d441fda1b5007ed86fb02fb407da1c501dedf837b0314408a205ec08510cf6c13d803da1b910ec806c8e0590199104c8806407a460e901eed034886a402a4783bb00a4439220c9004910448c01201e2207110d880588e03101d11068881440244601101e110708818406847c142004221c110376060881046081000110ff086bb03f8703f00df082f8407c03bc306f002f08678413c01dc3c0dc035c20ae101700e70c19c015da04e104700176e1cec1f6107b081d806d860b6003610676875803587f02b002768658411d801da09618058079841cc206601a61c14c004c21f6d0e300630c08c010c200610fd007d0f07b603d086e84174007421da1836801684334209a0076dc03403d420ea103500d50c154005420ca102500450f802807c841e4207201b6d0590c06403a420d2102900490e0b6c0e21031086880288602201c21061080db02087800807f041f8207c01bc182f0075b41ada03c01dc1c1b800b82056d04e000e0c3d801d8206c10d600560fc058039820cc10cb602608230600c0096d0da0805b075070f3602a0839b41280028303360f20839040c801483c048038820c4102200d36829b6026c08410e36831b07e0707c00dc082e04070008db0ec006c08160433001303e0180086d003687eb03eb43d030740034086a041500050387200320401021f000f0181eb01c0436020b000301e1d001bad068081400240601001e010700818002eb7050001d6876b40400380306000200836b410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9e980cc300416120d070b838221c3c36171b054d8796c19b60c9b0f0482424176217b105a487dc4128121e9854982a127dd31745053187ffc3b523f69063a85a7c2e9a22890ed6822ac2fa6082b0535833d42c260bbc9fb4c300443522969068385c1c56d31e1b0b8d8796c3cf60cdb0bca8eac43f421e0894b4c5eb448d216a51d5887d6c3c361e7b0bc38a9a62f2a1f95068182c0c19ba1f1d0af6491a616123c490b8d8336c108e1ec716e4878542f2a0b7b044d82d6c118e1e0904848c4c43ee21e31046f8d244169121a991948e2a454522dc91354c30042f0e08470f0d85c6c2c361f5b06ad835ec6c5138a986008341c2e0e08870f0d85c6c15361e5b0f3d8336c193636289194c3004158e1ec70ae38786c2e360a9b0f2d879ec163616db1b14c7e5412823ab111244a8a6685215bd1d6088a242d3d2c298f0d85e1a68530c010bd685bf42bda23c90f0d8586c128209e50fca835ec2e3608471ee448f262f0e3dc9994482c0a5b93328906814d72618021745053185d4c3ea608d30fb18237c2dd61eeb0ee985f4c3f96162b11a482d1c198e1e1b054d8586c2eb62f4917388327a5e931e090484831c43c621e0d065682bd246930c63043182e0c3d860cf506568583252930c0105a38231c198e1e1b044d82a6c2c360b7b0bad8ee024493162104844f12618020d5b06bd891263c121fa10bca4a1262f0e08470f0d85c6c1a0e0ac70fa38c4c27713161b058d8326c3c36171b054d82d1c3d8e088718984a626119a1f4d10c4c36241a5a1f629744c34242e8a09a90ad48362255131e2d0fb14ca2610720c4e9144c5d343b5a095510e0822aa49131dd30b754e22619ea1dad1844c20ac2fa608aa9f84c20cc19552f098b86885c46fe221f1118489ac266131e1b056348c26111a08df064f821d47c120cc711d882a6c61a231809f04c882461a21e090f2d8786c1a0e0ac718784882668e22409193888ac41405240986008341c110e1e1b054d8796c193631b09bf8c5a9475621f5b066d85b6c3c36171b054d85e1c2e0e15c717c08c7c610ea0c9e90f8cdbc47de308e1064f4bbc62e861e929b78cabc44d6126f1860982d0c2bd92af19a788f3c47ce122f18b72857b279e32b7116b88c3c269e30c0105a38786c2c3629709878c5eb42cc60c63043185d0c3e8628d106094adc618021ec70b8d82c6c52e12d7186008221c15360c9b14b8c250462e30ae1064f485c613a63e7184468237a5ce308e10570825024ce30a870f4e4e9c63c361f5b1d584c9c62f5a0c63043187d0c55a13471860085e1c108e1e1b0b8d8586c3eb60d5b04a08eac45d613bb185fa87fd411261fcc91d8c3004168e0cc70f0d82a6c2c36175b18d8cbac4128121b184128fac6170a0d889758c24242f6226b18f868267a75630b0905d485ea4169122b1860085eb42cc60c6304318b3443e26171d0609857b4158e1ec70b6e8786c2e361e7b058d87c3412820c9f04cf82b843dca0b949898cc7442cc521318b318341c2e0e1e1b0b8d85e1c168e1ec70b018318c10c617431f68490c63c360b4706314a0c62cc6178704238786c2e360d07056387d1c65a12bd1843e857b267a30b0905638571c3c360a9b0f2d85b6c72a129d185d882d2263a3086317688fb4618a60c129768c5eb418c6086305a18ab4611ba15ec9968c318c45a32cd10f898304a59a317ad06318218c2e3a28d18511857b261a30c01058487dc43f421f0d064f8267c2f2a1e7b05bd8786c11361f5b05ad8e54616920bb104844c54614c60a2b0b75858346ca30a2d0fb1499462f5a166305da8327c2d3e1e1510888f64413fa16fd0609829f41606178704238786c2e360d0706bd857b419ca0d949ec8c5d141a061f8704238346c2e360c5b06ad878241012170d04c682e343c62099f046f8234c10e23491868485d1414c617490497833e42c861ef50fe5820ac3ba617d30b3985bac11561f6b06c487a8c2c5a15c31888cef043d592111860085eb42cc61da1067887dc42f4223e1068185e1c108e1e1b0b8d82bec2c0e0d070b43835ec2d6a2bc106ca8294c19ca15dd0af648f861612166304fe877f418260a7d058185e1c188e1e1b044d87d6c17760c7b05a482d14190a15a49e70c5eb4158e16c70f638571c3c360d1b0b8d82a6c3cb61e7b0bc38776c2df61e070b8385b6c6b420b030f0182d4c13a60925046f8f184176a0c9f0b4f878541b2a16fd0672857b278c317450efe8573c5b420c71067887ebc3ef21fc30f42822343c1e0d0d0ef4824ac3f72163306c54b68641420b089ad0c97041a060b5305698274c124a08df145082c243e5a0bb5064f85a7c3c2a0d95066a822d4196a16a90b964a28616122bc11050c78241012170d0f188b88416920829052887aa4105a15ad0f958774c2f660a2b0f06858343f8617709710c342414c6174905d8824bc133e16430f7a87f2c10561dd30be9859cc2dd608ab06c4856b43b5a0d2d1de0c7d343ec52bc1860087cb43b421f710fd085cb42d6925c18bd685bf42bda0c7d0627487062fa615ca9f60c27442b9617d30b5949b062dfa15ec9d60c5eb42cc6087d053e8d40279830c0105238d90415361da10fcd8574261830c01058485e1c108e0a470f0d85c6c1536161b0fad8356c3f3615d10ee8825043f820b110404822a416912e418b16836226c830b090bc38211c148e1e1b0b8d82a6c3eb60d5b0fcd820242ba21dd10ae48314416912f818581886041a052781847882d22770309410484858843f292381860087f04184209090fca8e60616b62981844d82dea6303175b0f04486062dfa17ad0b31857b43f7a09fd06094aa0613fa0a7d060948a062e8a1e850ef482d62690317ad05818340c18fa30818f7e857b2410317450aec8e4025e0317ad049e828f42bd93b018bd68598c16060d03063e859f46a0315ed057e8304a720317450f42877a42cb121018400834243ffe1e1f0f2f831fc64012a01854d8221a64030d8106c487f4c5803083304b94d0062cc60ad30f698304a50030941044382a6c1935) (ReplayFast.packedGroup 6 0x171b069d876ec10f631b512dac20e4114d39b58b9687ad2536b08330ff94c6d62cc624350b318238c2c8a15a505428ec0410ea0a66915ac5bac418a1dd30b0882acc642a1ed0945ac2b1c3d8e1e1b0b8d82d1c2e0e27e4939ac3004161217250b528c35417c21fe10f7387f9c2f022134949ac7d8c49121f2a909ace8d41a0e1e1b05ed824ec50693a359e6a85d1c1a3617db069d8a0d2586b15f10f3a87fd2486b0c131c8a8229a506b2dd504534c0d62e8a0a630559826cc3ba60c330b758252c7ff21f6306c2820925bab17ad06cc87e64113a09e894eac2fcc3fe61dd3041985bac3c9626d59ffc8209275ab17ad0f96821f43e3a30e49e6ac318c61e21f4305638786c41ca08a6986ac5eb42cc6249510b28eac43eb60cdb0b6d8786c2e360a9b0bc385c1c2b8e30f10b5e87af42c0521558fff857fc2bce091f047f8859478aa399511ca8eac278ab0c010b318269419a616d3060982b1c3d8e15c70f0d85c6c15361e5b058d85b6c78892395866d85b6c2e360a9b0b838f692732b30191bc24a6563ffe168f059e8343a7d2b0b090f048242419e208f105d88a8e4169122958afc876ba792b171b0b834b2564c2a1f469a4ac57e41b1d24958bd68598c2d0621650631482562ef21e8504124bc56107217f69b8ac302c3c1628649d8ac20043cc20b6106c048c562e8a1de90f42856e26a2b1e7b1d388f912722b167d044287e62622b15ad04968e8527c2b17dd12524b85611da0bdd044c498562e3608469d0ac76b4497215ac990ac20041a12179106c8836042ba61fd30ee9820cc1566097304e88df963c220d8893f2c5eb410c6296506314cf963e1a0bee91f2c7c3418ed3de58600824243c121db106788250253cb08751c5c85e543c2a26a89772cc9c41a0536e58f9685b943e860c6305a385d1c3c360d1b04fd87fec140e1e751872c7f343be920e585ed824ec13d20d989bb2c21d41a0527658bd682b1c2d8e1e1b068d82d1c2cb60863063182bc452cb1f430f11857b242cb0c0105a38331c3c360a9b0b0d87d6c2eb63ab11e224f19618020b090618828c42c11386586b882ca250cb0a990b2c4c19614460d529032c5e1c108e1e1b0b8d82b1c3e8e30f095d2c2234186d33a58f868359a474b1f0d061f4f6962b8e30f096d2c2c24107216a50f5282294454a094906a487c341ace087518128b114111a0c169152c2d3c59493ca58f86832fa594b084f13124d2963e1a17ee9252c2f7411d938a58f0d87f1a514b0d1b05e387a4a414b08010f9582aac3ba60c330ae9826cc2da21ed10b08859841b013525868485d1414c60bf90bfc82092424b0bb50f9f4f896125a0d889712c77343d2536258bb485c624c4b0c0105848e09418621f0d04468355c186e36d904844e096111a2fc49412c21d4604b39450bd64809618ea20049fe2caf142cc52fc58b3187c345a8a1dbf15e2c21d4538a26a911948a52418c6313111688280a538b1e151e2485e542e360b7b0f7d8241c108e1ec7044d82d6c118e1e0918988af04718b2cd105014a31613660c33055548316100216eb04f58774c10660ab30fe985b4413a20d911fc24b5162f5a08751f228e5163f2a17950b72885162c2a15ec9f22c30043cf60b7b0f0d8226c2c361f5b05ad8f116743238389622c79ec16f61e1b044d82b1c118e30f09022c59847f0b0d6106c04be1611ea1f649bc2cb4e46db2338506004ae16530208c699c2cd764707123859738830027b0b099d0af64b61610020d090f95832ac15561dd30419830cc2ba616730639826cc3de209f10b148362412621f49177c492163ff60a071dac4a2161a1223050531482161a360d3a9f82c20041b020b91068882b42760b1e1104e84ac16160a17129982c2b94128123058fa68233477b12d058f3d835ec3c36171b05638211c500921058fca8f8643dca09409b02c2d5419821f649d02c294412812a058f3d835ec3c36171b05638211c5f0124058f3883602700b171b06bd4a01616063ac106814801611ca1f949ffcc5d1414c617530fa987d8a77f30ab304d98774c186616eb05558dde43b5925f98f468ece273f3080104e887b443e821f2106c04bbe61b021f21056849be63ffe1da504338215c3b6e0aef05cf8317c3cbe0b5f123c4a3e61a1209f10f78823242c520d889bbcc342414c6092d0f168cde61b1216cd0fb14f5e62c360b1b064d8786c2e360a9b0bc387b1c110e34011c5c4d9e62c360b1b064d8786c2e360a9b0bc387b1c110e2f80923ccfbc473723fb9064f4c1e63c7a0c3d0af64fee618022f0105708a0024f730d090531859cc2dd60d890fb1823343f06388892dccc22419e939b986008c5c41282161b058d8326c3c36171b054d85e1c3d8e08871a008327c10ea2b18925cc78b47fb138b9843a8be0251731dd30419859cc7e731eb306558dce63b5a2739999c856b276730c9b15008b4e266730d090f68884e413a12d398b0d82c6c3c36171b05a387b1c61e12139849482b241b112e398b838c0642e360cdb1d584a8e618021f5b066d8786c2e361e5b058d8e0e6121228398bd8825026073162d05168ff661a120a6305668333477b30d890fb182dcc2c661dea9eecc76a42e892dd9866687d8a6bb336d90f048e8643ee21f5b19e88786c168e30f09b6cc796c2eb61e1b054d82b1c198e30f09e6cc342414c61f2b04558774c2fa616730b758572c1b121f630b668255276b316630f968eec266b336590b528eac43eb60cdb0b6d8786c2e360a9b0bc385c1c2b8e2f809b2cc3004161217450531876a4603233191c4c8786c3cb60b470f048242418e20bb10bd882504125e0b1b0b8d8336c3d8e0b491878823c411be1faf067c87f0c1a1a0a2b0b158774c2fa61f2b0bb587bac3b5a15ad0f51828b43c261f629c4cc30042c360ac704a085ec412120d5b0b8d8211c5633328917c04cc6678321e1b0fad8e86416b6089b05bd8f864193d31198f09884661b261f629f0cc5eb42f2a1f95048a88bc274330b090f04824243ee229d09e0cc30043cb61e7b0f0487e842f2a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38029b91c2004175a0c690b8c828da66470b911cde48c8e2f5a16630f5e8777c18ea238519e18780a62471dfd0fda8780a7c470c0105848598c17c208110f7387f9c14ce0c13063a82394158e1fd50f0d823ea60471f3b068d85b1a7f8715fd0f7e8df0e182615ed1e4a87b1a57872cbd0fea4cf0e2f0e23c38f0d8586a7b8715c116e1c28241342094092e1c57f4128a16030ad28311c11360c7a9761c7ed4186936c386008598c2b421ea113fe823642bfa16991a61c2214182524c38ad087a8411b128c3853e8ef7261870c010584830c414621e5706ab8295c4a863981101248d0e3cfa16989ea1c57343f912d438f0d8341c5a0925438b0483294181129438bd68598c2d7a1ebd0b5f824fc404a0c7506bd898543c0522438f3d8786c1a0e0ac71a008b412708728a50fc34a10e100209d1059085b427f07167d06094be0e3fea0bf504498330a77070cbb0f5d878e414f1238384c8836227b071745053187d141a0a1fb914c1c770c3ec531838f0d85cea430708751f41cd4545c7230249b41c346c137526838fff85a3a75071fd9041c82e3a6507080106c085d842ba61dd305994920e10020d0905d68228413220d890b39825cc3ba6083305f9856ac5c2923038ee9859ca7a070c19044c4b40e440639029a81ca5d452052503977e83622720717dd04764a40e408a08009881c20041a1215e1065388a04134d26038400859842e323203845087b4244070bad064c87e742e31340384f58ffe248070cb10f644e00e10020d0904e887b442c221e110fc88c8024ffb0c010f50856843db133fd86008598c3bfa09fd0f4c8304c110a391505cc8570413d13efd84f4831625dfb0bad056687844135a16d11c7e821541aaa0b55050e87c343ec938fd8ba282eb414c61e2d0b1a87d8c1aaa0b550582828745f0a1ec891bec786c1a0d3d7d99848d0025afb1f2d04e982cf4427a17870f0d85dec15f61607062a85cb415693a7d8531876b42b5a3779123e834b45bb23dbc923ec342414c60d890b6685b2415921f630b6885e4c3f2608510f2c8346465b93dbd868485c2412520d110b684e6f610020d090f9582aac3ba60c330ae9859cc13660d8106c48284413a13cbd8516856b2597b0b031a5ec33ec497b0d1b0fc34e2f6182609fd04814c2f613a228c50ad64fcf6100215d30b75836047ff216110ed68a31413a13d3d84e28cb725a7b330905a34d4f613a21ed10b088c852527b1dd30b758ffe2427b1dfd1bb24f8f616522e3d8fc287d8a6c7b0b090b94832a42b492a3d9f84876b2647b17ad0b3187d0c2e8635009a1ec2c24139217c90ad24a0f62cc60c6304318c9c42e860c530b838ef7618262bdd8b8d87b1a67bb0d090ba28298c3fa6083304b9827ac1b121f6304828361465b92edd84d98c0d418661f5304a58209265bb17450ae987f4c3ba608330525827ac4da928dd92168ebb4465a259d152e8ad74109e23ed108e4ad762f5a084f12f68efb447da1e1b068d8341c12f617470af68318c10c616dd0afa82e5413dd2a5d98968ce7450ba327104638226c16f6202504f74a1761a0e1e1b05ed82d1c18c61f4304f48213c573b1e7d05cc4ce762f5a3b1d193885d1c1a36389c92cecfbb4723a312d138e8c9c4168e17470fa38786c1a36171b04fd85f6c3ff608470f3a8a274713b3bed04274a276109e2dd50f3e82c0c3daa15d505fa49c762f5a3b1d868382c1c3c360d1b05a38351c10c608dd0f914e476109e23ed190e884763cfa16030fc38346c2fb60d3b04f482e62643b0c010f96897b43c36177b057d8581c18aa3bed068d8256c2c121da10fd08e6d277db0d9b0bed834ec63d923ed8fa1831f418c62c950b01497b613360bdb049d8c7b615222dd490f6ce014108d3eed8600825042c3632ad048d4ebb618020b810bd88e8b4465a3d2d12568e5b4109e1e7d1d568d2b4180217ad0af68e9b43c420d99049d834ec3c360d1b052d8256c6859396d860085eb41842084f0f3e8eab42bda34ad1d36c91b4168e17470f0d8346c13f61e751242491b62f5a08630b6e87b746f5a1e1b0bfd8e6b26f5b1f2d05cd85cec2ef60afb0b038336418aa172d04a887ad2735b1e5b06038582476b20af10f3a8596c1a3615fa9d56c341c160e32ad8f0d8346c3cb6165b1a164d2b64d8217ac9256c5eb43e861de5043e8227418fa0c630ba38346c3d360d9b0b4882482465b083904274f4b61802160304278c4b43f32082105cc4c4b612760d3b0f0d8346c1a0e174719384e8b62f0e08470f0d85c6c14b60d5b1a16c2bc42c11242d8bd6884342d4a278d0bd889d344fca0b470ba387d1c198e1e1b068d85c6c15361ebb04fd87a6c2fb60d3b0ffd8281c170e08470bad858243cea284d10668580c519a15ed0f1182b742cf128cd8fa187794586920cd9ba68d1343e863ad49ba6c89341801274d86008341c3e0e1e1b044d85a6c17b6093b0bfd8301c1b0e178705a382fec18c61f430f3a8a134621a344d1126c36643cfa1e211dac4d1363dd20b7d0af282482509b0c01061082fd476b215d505ea82c0a4f1b2e8d06838786c13360bdb049d82d1c18c61f4304f48213c41ca0b990f3e82a425d1b0c010bd689f94168e17470fa38786c1a36171b0b0d87aec13f60d9b069d87fec140e084704a0833c43cf20a790f6e857b43cea1f431d6a82c0c3f6a0a911886c7e64109d210d86008f0344fca0b4706638786c1536161b0bad88032781b0c0106838221c3c360a9b0f2d8326c401b1e090484833c4507137f5939a8afd43fce249495fac5eb42cc624f50b5e87af43dce0aed0f718859410c636f50b018bbd610721f4e9b7ac5e1c108e1e1b0b8d8251c1ab63e950f914b3d62c7208b89a7ac774c149524f5860082c24732a0be10ff0831043f120c49113a8f9d46db21e0913b28c3c4168e1e1b052d82bc272eb0d8114bac774c2ba531758fb18341410493e75868382c1c3c360d1b0f2d8596c15e21e08913ac598c516a2fb506838786c168e0c63043185d0c7f6b162306094bed640ca27e50ba387d1c1a36) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbad0fff8938a70b71eb306684a16e175a15d30b3987aac4c2608ed05398d72c2c660aea99cdc7ed413fa0a029ecdce32c2f592d9b8f018d66e166a309a92cdc360451e615a294cdc34247936174490cdc774c2ed61ea2974dc34242e8a16730f0583624170a179106ac4f26e2ce63eb11a4dc298c2dd6081b042987d8a61370b090f9685f543faa0bc90be649c6e17ee0c3711c24ac6e2c6e0b1711c248c6e1002351b05d64b46e3ffe22e29a8dc5e9410ca08ef06cf8c54262371dfd056c4846e161217d50fea82f245435261b8f0a82502743734a312d14a86e2cc61f2d044985f3278370c010bd6859943ebe286b15e18f5f411f5201b8f8885ba418b12feb844887f226fd71663044882f347cd60c1299f5c5afc4646098d14a14b7ae4dd6098d0f97497ae7ed626ea9cf5c796c1ab61e1b0b8d82b1c108e34011d5549bae55d634011a754abae3d8e171b058d88e14789223289a75ceaac4c16084711c285c6c41d73c4913544fdae134a3aab0bc38211c3c36171b0b0d87d6c1af63ab111c288094197d396b8bd68598c13fa16fd1be14f9ae4b863c6b068d828ec1a76344a9535c20cc11d615a29135c291416913c6b8b3187eec3f0e15a50f298580a50d70c010bd6831942cca1fd497d5c7ed42dfa1e0293d5c22447a853bab8fcc8d00467573309049d48eae17321f590ad24b6ae2c761e989ad5c2acc13661dd30619859cc15563bf90ad64baae714a17869b55c7e1c410a0b989d55c79f418ea0b029955c28441b1122ab8400827c449561f410568492ae1a1209f10f78824c441570c2906c44fcae1a121f4906884dcae3d660cab139c4ecae3ba608330b39832ac3b5a15ad05668b9024a572e2b0f0d824ec2f0e0c590f928580a5c570b090fad82b1c169234010f828580c18b22c2b904287e1a685708010684827c43de2268b0f9089e8a7f970d090ed6856b4159233390688859cc3ba617329ee5c76b4639615ac9ae5c2eb414c61f03044187a8a639708cd0fa689fca7d971dad0fa68f2f43ec526cb84668b90275970b090b31830943c8a094505a48304c2b9a2ef09c65c832c2bd928cb8b28858643db120cb868385c1c3c36171b0bc387b1c6802090299a5c36041262167106c44b52e161216630ad28970c3c8a0c1305a482f3416861e929b25c574c3fa61dd30419825cc10e61f2b1c45876b268971e990fcc4912e17820d989c25cb22c1801284b85548354a609717ad0b9e857b446fa09869bc5c32ec3d761e390b3c4ae2e7f6a167899c5c77f43db1238b85a48321418252d8b8ba282414159a09110f644a62e3ffe1f6904d885ef42d9a17129b45c774c3d55268b84f88f18c3de12a8b8600879e412f20c451645c56843c31348b8b318d0047179388b947c856b25117176b1c05823aa41170a630ba6876b43e560cab0ee9820cc2dd608eb1e85c268c2b46350b84e18942e3f061f629c85c78247bca27809885cd0045f01210b9b02825527c170c2d040a858326c173cc118604982e2c360b1b064d8786c2e360a9b0bc387b1c110e3b009c05c774c10660cab0ed6856b4159a0ccd13f9c342414c616730b758862247e70d0904e887b443c22092906c44e7ce2b86090c94f9c298c3d5615ab0ee9820cc3e5609eb1e794ebce3ba608330b75832ac79e71dad0ad6833346ca124f38ed68c0e42b5928f38ae98c3ce3ba6176a9079c574c3fa62f738ee9820cc15661f2b04b98dce266e70d070b838786c2e3617bb066d8e5ce756215a494b9c342414c61eab0ad58774c10661f2b04b9827ac64e71dad0ad682b34199a21889a39c7cb42f760c071fd18d0f43f99207385ec85d127f671f691901836026f671fff05f987eac2e320899047487f727b67097306c44b6ce49860c009ad9c5eb42cc63833056385b1c3d8e15c70f0d8346c2e360a9b0f2d85fec180e164705a387cec16361dfb0b8385b6c7562289304e9857e44f26171d0f898dc4c17fa1e750b61830041612263304a0877042f820a091dac82e244ec92633860082c24134227fd05048791453a12c33860087d8419c209409c19cd0047725283385da82b7a60670c010bd68598c50620d03172982d1c2e8e1f4706638786c1a36171b054d8586c3eb61fdb061d85cec3f8e09db05c3821ec2eb63ab118f1825044d261dc10ae085a6414122d53061282a4c19b216d9060982df4126a0ced11a9c354c18f2091896a9c2c242cc615a51b1e8251416920c13064987f225ca717ad0b318d64c4f260d07058385c1c2e3a1f130f0d8346c2e3617bb06c387cec19b60b7d1d5889a4a4f2715f906314ee4e3bfa39930b8d85c1c3e8e28931ac9c598c2bf232d09cc9c336c1176087b1d588a24c2bf2164f1349c2c242cc6167d0609825142b4a1f0504cc82d243ca216d89449c2234107d309385da828fa41270bb505874fc4e630617869789ce04c622937138bd682b1c3d8e1e1b0b8d85e1c2e0e308106814d44e1636251395ee8d00272271f2b06558774c106615d30b39831cc4c2708010684827c43de20b310f988e18a58271f9119914d04e2c860ae89209c5c742bd938138400834243e560aab0ee9830cc2ba6167304d9827443da216110f0887e4417220d89055b823bc1b0131e386008598c2b421ea113fe82b64128a3f830b4c4cb8e3c360b469171c2fcc3f5622030fee8326249c708ed0fee8a38e3d561dd30fd54838e1b121f630b828dd8e3f0a082493b1c23a419313b6386668b8f41b1133638f5c858e246c70bad0474822e42fda0c9892b1c20041a120a630fb18cb742dd61deb06c08774c2c660ab305b988e0c3da13c638400834242e620d311c31c360414e20d889831c2eb45a060c989fd1c5fec2c8e0cc3040649e8e15a21f490ad84ae8e199a171299d1c2c8c2bb923a38f0d8341c158e38b89ad1c2e441b0125a3840082eb414d2372298d1c2eb411321719040e82ba26d4717ad0efa85c7419852aa38ba28210c1a0a17129e51c5d1417b21f0e9a51c5d1417b20a369c51c36043ed217189851c5aac2c660d4a9f91c7b441722) (ReplayFast.packedGroup 6 0x35cf8afc89cd4732939cf8afc8a73e4bf2238498e7c2c247ff228170b7587bac13d615eb0ef58774c2fa608330619858cc156609cb0485858ac1796160b05b9859d47c9e094906a48305c469f1e8d1ea7c57e45a9f2f971aa7c340c507a0b470f0d8341c158e2f809f27c20041a12338f04f08578419a12a4f8b318340c1606177d06ac8329c3e4e15fd0b3e831f4409f371306094fe3e2f0e08470f0d85c6c1a0e0d7b1efb4ce3e6e1e2d8f0afc85dfa5b1f15f9044f82634731f288f11c289a3c3c360d0715474ba3e1af62615058149a3e18021e7b10474aa3e7bee1e7b06bd8786c2e360ac704238ec042d9d288f930585b3a611f0b710fdc4823e3f2a17950f728986a6e1f0b090b31895dc1052277717fb8341c110e1e1b054d85eec2f0e0b47064d8340c601e1e8d141e82014180a0a050b02821242dc615e30ad288e143f5228dc9807c227c131a2385171c4bfde43ee089f16fb8263467ed2bf78b3887bc267ef238515028f7de420a0c0096fbc586c16361e1b0b8d85e1c3d8e2f8090fbc7a3455ee0d03107b8c9c465c6161a957bc211c5f2e171b0fa38218c4fca1ec30bd7835c42c5a090c907bc340c64e208c7044d8a6da4eef166304f185dfc3d1a21b7068188edc44ee0c0092bbc30041a12166306c485d247d6e09e30bbf87a34436e0d0311db889de1a0e08870f0d82a6c3cb61e7b05a38326c18c623850fca85e543dca15f504a087e842c1123b7993882d1c118e1e1b044d8586c536f0b7b11c28c092436f24b70bd64fade161217ad0b318bd5c5dae1e8d14eb83014140a16b7169b892de2f0e08470f0d85c6c2c360d0704a3835ec3e8e27e5043187c8c2dba23850bca4b4de1a060b030bbe856f4706e0d0704438786c15361e7b064d88e14404a1f950ef787994176a1e111fec87d52706f327105a38786c3d76160f0bd68213c15320c7d1a40857b4139e08dd056e879642cf21de90bd74a75e5f2e0d03141e88e8c168d2ed7844f8d35c1a060b030b678cb5e2cfa0c7d1cb54f35e14fa087d1cb54d35e2f0e08470f0d85c6c2c361f5b1d588f95a5eaf16630af18238c4b46339716ab8ae5c74e2178696abc2a646cae16cf13058ae5c108e171b1f2bc2634470a20ea9b2bc7a345f2e0d030bbe857f4507a0b470f0d8341c158e3b011acb82e3c2f1e3f978ef4879625f2f283110328a12441953b9785ce823b2572f09fd06814ce5e1b1e1e8d12fc8ac6c6fe935978b118218c168e17470fa38786c1a36171b068382e1c108e280505818db9416f93c979e6c876b2592f17ad056387b1c3c36171b0bc385c1c57a20b02978bc20041a12176b05758774c2c6615d30b39829cc1b1209f10f78824c44809311785d68298c17e6080b0ee9830cc3d5616eb067587d8c2b4609a30bc18905e178608ec9c0bc57f419b1281794ea85d12602f162d0f564805e134615a30fc18cf9a6fcf08ed0ad5820cc13d633e78ae187d8a47cf08e11fdc4f79e175a1f2b1fad832aa4bcf0d090ba28298c1a521f85149a87ab25dcf0b85050c4db9e14fa1e929373c2004175a0a631aa38f19c16da1f0306418779c3bae086d0b368d72c5db6176b0fb5823ac193208990ee985f4c106615d30b3987ccc13e6082b0f598792c19563dfb15fd823342e9a0d8106888228419a13c67840083424175a21a70f4085f4410621e01165387dac19d617d30619827cc2e96082b040583264794e1ef50b7a834742e9a176490d3c20041a1224a704f0857842c022ca70475820cc70b53ca786218d04a594f15a306218fc1a494f0bad10238ec9c3ba60bf30bb58226413461e5d1d7d4ec9e14c615d30b3987aac2dd629c714938568c7a8e250a9493c2004175a1f6b0475833ac2fa60833061987ccc10561eb306558202c3d5a0c99044c88f1c1b020c1904508b5ec11da0c43068e827d47e560cd091e3c200414c60ac10f60827d43f06365094e3c20041a12174505d68298c119a1f4d06c487d8c3f0a3d470fb5823ac19d617d30419830cc2f161e4b040582094193208990b82823a43ed22cdb04764f51e134609c31d7d4d51e2e8a0a630b7b8968c17e617f30ff98202c3ba617d30419830cc2dd6178b0f25832ac19d609a30ad187e0c2c8620069023c20041a12174505d68298c174a086506af8340418da3f070bb587dac11d60ceb0ee985f4c10660c330b3985bac13e6082b0f258202c19320ae90b2187bd419ea08c90b9c87d3446f53f078ba28298c134615a30fc18590c4c0e0ae9064c82fcc2fe61ff30ee985f4c106616eb0bc58792c195620069303c5d1414c61ef304f9857cc3ba617d3041985bac2c9608ab0fc58801e3ec60b9306c9820943d5a08cd0b824afee10020ac10f6087bd27bf70801068485d143d5a16f5067a85b0415d20ab10b9c836241a5208249d7dc34242e8a0bad05318568c73760c430fc18590c119a08ed0f55856ac3ba6083305c58292c12e609eb107148dee1b1237630fb14b5ee1a120bad0ba68e6ec2ed61f6b067582bac51161dd30be9830cc2c6615b50ae9859cc15961eab0ed98572c1056080b05398984c10aa08ed064c823a418860d1d0b0e833a413ea17550fa487ac273770bad05318268c2b460c430fc1823b43d5615ab0ee9820cc3e5609eb108c87ab269770a6305f98202c3ba60c330b75833ac3ec609c304d149cee17d21fe90be7831143cdd233b84fe8354a7a771f5b16148336c2db6171b054d85c1c2b8e3bda9f1dccdcc5e02343b1d5887d6c2db61e1b054d85e1c587715c714024d0ee66e615a5178085eec18f61e1b044d82b1c188e280493edc8f0c58653bdb97808a01257b717d30b158783247b7161b064d8786c1536178704438bc04160531db867a87bd4119a1eb0976dc2eb417e6080b0ee9830cc3d560ceb1ae5823b259b70c1906c04d36e175a0c1f068f8d49414961e4b1fadc774c10661eab0ff9823ac11da215b044c48d6e1a120a63042683134117e1ead06218a9ac1955215b8f2e8268a7cb70d0905d68298c109a0c4d05df859fc3d5a08ed1b4587caa68b7)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7c60a130c3634a8c17c61b3d0981843e3e09d321e096182a8c32f97173f8340ca0422804ac30c7bbc18ea61a13830c57e4171a6c20b030c5d1411a6752104128d3d43d554fa184c688e143f2957a196a1879eacf43174505d691c8491421f1f04e9857e43dde0c753e509fa842ba60a330ee9858cc17e60a4b05d582264104a08ed0bf487b3c3fb278a0b0d0c326c54024180bf50c5d14878242a1064c82264b5421eab0ee98292c89415aa1840082eb411da0c1906c087da42c5d42a1ba5085d12f94343c10ba29a284193274a18ff9820cc3c9644a184129e286503e0b8d19bf5a28611d2162ea450c5d1411a6082505258792c3ba608330f5587fcc11d65521183159c8611820d80a390c5c343dde0c75219087c7c13a659c0a990ccd7c4d3e2da4a190c2a34f2421f8f041c897aa9a4362210af75d4867c2a0bacaa90c2eb469b6091d0ad15e4862e8a0bad0469820941496164b0f2587be43ba617d30419858bc175e15d30f558322c3fe6236312528ddba9443174504128c28c3b5962218ba282ed4f0425c21847c858bad843238519af5308610020ab305f9990863da208a1044c5e086c0421eeeac10cb9fc5f2e0d031d80940865a7a283cb010c5d14fb8209b306198252c104a0b53046987c7cf382087529e0825d4171a43c12b8054f0617de3eef21e0c20e43f1d7dc184e887b443f1e0c110b0887a441072087534e05e7062e1a59c19f378cf92d3837ec10b868cf94111a1f1f04e98abbafd83174525608574c3ba60a4b041282d4c11a6281f0f8f82e34ae014ac1840085d141b020d2106c887b3c3bfa774105a982a94134a3401041285b1c138e2aeb06a58346c1136098d0b1985bec3ef60bef0b5594502ee830c010bd68598c4c16213d04a085e1c3f0e1e1b068d85dec15f60d070563834ec18aa0cb5055a858542bda0c7d0b74894ac18b20b2d1a6154506100215ef062a85d34176a16ad04e887b44105a16110f4883604156a0d910efe87b3ae4831f9106c45490617d20d80b120c2e34182e1dbf044f830dc3bee0bff140b8cb747ff216eb0f75827ac3bd61dd30be9820cc2c660ab3044587cac3d16170b0ad582dcc6cf20d8f0ed78200418020bad3440858e446c608ed168d826742ed21f690b67836041a42094133408e0fc3e7d498184f887bc43ce2334ab0c0c7a4419a141818b0d82c6c3c36171b0bc387b1c500956818bc399402cd030b090bd68eaac3cfa0ae50f8885e1c3f0e1e1b068d8341c1a760cfb050382a1c2bda0c59061a9bc042f922a1ab440c20046ede7f011a2d8b46c18462e1ebf80c2eb42fda2a1eb780c77b43d3a1769168d55c064ffe5b013580857e4106d5b018afc8205ad60373010afc87c7ae60341010afc8227ac60317ad0b31821f414fa15ed0b618304c14460ba2b280c340c79ae0b02bc80c30042f5a178704238786c2e36161b240050406180217ad0afc87be4182e1dbf061b82ffc2dfe1f6f1ffc8c0d42dd61deb0ee9858cc3e560b73144785b3c4e36383f0f9f8eaac2f0e08470f0d85c6c90030d0706bd87e542f2a0ce50572857b4122a094093ffccdfc182e1dbf0f8f8205c113e0c37041b82ffc2dfe3ff90b75877ac3ba61633055987cac16e616631c1f87cfc7a763ab115758c3fc71ff0d03154082c0a61ff178704238786c2e36161b0683835ec4e3629e499bfca77c5fbe203f1a5f88e1417a20c270f0b8365c2dae17d71b3f4b9fe7abe16629b3fca05c65ba3ff90b7587bac13d61deb0ee985f4c1066163305598222c3e561e8b0ad582dcc470a2b1b06ab8e0fc3cae0a97171f82c0c2f0e084714248786c2e3620cb056387d1c18c6086305c187b0c463e251f0b4b4b2fe153a09e89a5fc300416121ee105f085f8410220a2705d385b9c2fce0d671ffc85bac3bd61dd30b1982acc3e560b731c1f8c4fe7c7e1e66909fccaac1b013e3f951f8b8fe5062087d053e8e5ac1a052a3f85818af0c2f0e28490b8a8786c15f60cb49c1fc5d34176a23f30b56480fe2f4e0b9711c24bf7e2f5a161b064d88f6c3c360a9b0bc382d1c110e0d0306318e37c10c529df8bd68598c66be16e3146f8b17c4dbf17ad06318218c433e0d7b0b8d8211c1a060b031c6fc2374482528df8bd68341c3c361e7b0b2382d1c3f2a0c63064e85b0a66bf16631d2f8f57e1a0e17070f0d85c6c2f0e0b470f638857e1a060b0306318218c4cbf1f131f684e97e2f5a309f0f0d82b1c40be2c5f8fa38231c2e36089b042382dec54d1205f86318218c6262219f10f68340a773f269f184f8786c3eb60ac71d588da7c18c608631ac98ba3c433f17ad0fca8ac7c2f29369f914f830024d3f0c01068385c1c56d238a8914fc231c198e2949044d82a6c16f6175b12244c27e2f5a1e7b05a387e542f2a0c6304318ac7e193a16dd0af648c7e2f5a16630b118788c4de1251f840082eb46ede2a1f04768b46c5c3f08190fb487ee416e20d80950fc2004175a1fad040e8decc2d721fe90b5883602503f1fff04ba8b7bc2bce15d7048f829fc3bfe1e8d0afc88fbe4bf2238510aa4b7be7dde0aef05cf8237c3d1a15f9137c8bf3a7ddf30ef0efc87fbc3e3e1e8d1577c57e45f2e0d03141e82d1c3c360d0705638ec043f1d30ef96b78587c3f7e234f0b7f4ddbe10020899064c87fa43ed20d8091b7c340c65ae0b0296b7cd9bc17a20a2704cb85d5c106e1e8d1f37c57e4539e37f49b37ca2bc18c2386f040b877dc17fe32dd14818363a68df080105308e2ba70df1e8d11d785d9c3cee097f196e8debe5206088e93d7c586c1a0e327115c28f7da475f080106848aabc3dc215e10ef08309c3b4e1de71a578ffe43dd617d304858a93a555f3d4f0b5b85c7c65ba29030b074d2be2f0e23c31fc74e2be12c20d809457c30041612342f0618858c42c921e490bc4830dc3d1a15f90b3187cb45f2e0d0305818a0f4168e17470f0d8346c1a0e0ac70ffd8281c500a323d0bfa8324c3f99342f98e785f9c2e3e097f05ff87a34739e35ce97e7cbe5c1a06283d05a38231c3c36089b068382dec6049) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ad04f79a22441ee0d03068382c1c3c360d1b0f3d82d1c13760d470fca85e5410c61ee5066e8250410c21fa12784512262e160a8b167a5622613de2d4eb444cbe5c7f1e09eeb844c586c19361e1b054d85e1c168e0887177253c2614f21f22bb84c87a42cc557098ba283314138a3ff9196e85bac3bd61dd30b19821cc16e6268abe84c5cc41b015d09841c96082da1365090555830cc13666108b284d2424176a22b52bb056426fc121744b484c5974142949098b398774c1566610985da8d4f282130aab2bb05f826160a4b110f2a87b229c130bb52e045d8262b5608eb2604598263eb60cdb0b6d8786c2e360a9b0bc385c1c2b8e310aa104c2c6c4a263678ae04ca22c52e64c09ba908568ae8130b1b12898982ac81317450fff85964dfe20958b404c30042f2a28250f0a8a002c0130c010bd68319414ca0d94b7f8c5e143ef94ff18ba2821dc40e61da937b893dc4e5e27cf1049b879f49b620b3705d68a40c2cc20d610ae982f4c3fa60a330ee985f4c106616330b9982acc3e56176b06598242c12e60a0b04f582eac13460a9904768217474fa1e5d0ba882562e5e3752105d5858cc14662902be78ca40c14c615d30fe98774c10660a4b069587cac2ed609eb0ad18268c2f060c430fb190c441b261eacb7b8dddc49ee30839049b5ddc62e8a09370f3e936c4166e15d92cb8876a4a8e21ddd3a9082c0c3d561f870ee98346c15660a4b069d82e642e4a7170acb8c7c94680233ab05cc5c5c6161217450b3185e1c3f0e1e1b068d87d6c2bb60ac7069d82e642f321e05061287c14110a0c11041282d2418261e850668832dc3d226350aa38c2004175a0a631e33976c484220c99044c85fa417d208ed0f5582eac3ba616330bb982dac2ed60a330ad1836043ed20ac104608350c12261e130f6492142bb63080130d882eb29b631dfd3b588240c2f0e1f870f0d8346c2e760d3b066c83094173161b1b288832641132091d067482fa44b3576b184928d00460460cd8a358c30042cf21e790bd08786295630bb10fe45cac62cc64cb1060987e1c14fa0d1b067d85f52996338ff0b315d2c618f65e91044d830f4188e6500ac58c2c24184a0a450f4982f34169160b185d68298c2ce6097305b98774c106616330bb5856ac3bd609a30ad18210cfa617331857590cc42c660a72a198cafdc5e2d7d318521974c63ec609c30476534c62e8a0cf90ad7554c61802171105e687f242c422ec2b498c2f0c1345493185848572419215131860082c243d8e15c70b8d82a6c163616db04a082944169146319a009c8c4b46309c70f4c8226c3c7572318f928eeaaa4631f290b96588c618020b090bd68598c3e5a1e510b2882d2412820891062c85ba417821e210510857b43faa70e113d587cd418260d5304918288c15e2178d06045ef4618020b090b3187c14110a0b49060991644165a7b910bd088d4a9ba30b090bd68598c3e0a088505a48304c8b220b2d31a887dc41aa616b50b6e82462bda309dd0b5a5bb4614c60bf304058774c186616eb06758568c13461dc30be187d8c2f062edaa168d89442cc57cd185848598c3c8a094505a487d6c2db61e1b054d85e1c2b8e3f8304815c3462fd208eca868c797411d960d1847887aa281a3097106c45fd46161216630fad82b1ccea2499105a459d462cc60ac70fe38304c2c46233aa5a8c8c0c3e557351868490d4414c5635184789964286a30a2d0b168ef62baa3301706c45b5463eb67a910f0d830f4ad01655184008574c3c160d8105f48256292a30b090bc387e1c3c360d1b0fad830ec1a760b490f4c87c143f316651849d834ec3c360d1b068387e1ce12216fd0481589462da60cd306095f14610320c230bdc5b1461a120a290f14834a4ee221eaca228c5eb42cc6087d053e8df0a90a30d090ba287aac2b561dd304198292c12e621b0a7c8c22445fd62ec3062c876c4e9c17b9185968c192b7231e7d044887e647b361dfd0f4c58e4672d63d9aa1c8c294c2d697d9185848598c3e5a17c90b4985f32ab233ab1040459646165a1ea8a2c8c598c2bb60ac70f5492646165a0c12b8c8c5eb42cc615ed1ecd8a30c2e0d5e918bdd831ec3c36089b06838311ce1214691846687b22f5231f5b066d8786c2e3617870b839c242c52317ad0b0d8326c3c360a9b0bc38221c2bda1e3d043e82c0af1230d890f669024416260824b848c5eb4ca021e3d0af6502462e8a0985177357c461a1208c9056482702ee230d090ba28298c115a08cd0fa68f8f41b114b11958285d12e6230d090494858a42d414311868485d1414c61f630f6682e4c2d920824b288c34242e8a0a6305f985fcc3fe6080b0ee985f4c10660c330b7582cac3c960cab06758568c134617830fb18364c17261ead041285b243d99421185318bb6c69761e63188b5304610721716ba08cd94414c55411a2089904611f21736a208c968c17e61ff30ee9820cc2ce616eb06559b582802315f90bd15ff862c560d0caff0c30cc13663b04a7f0cd72c17fd77e19cde876b2afc30839066759f86146a0854a3f0c34242e660ab31f8287b443fa61f9104198f6ca87c308010684824a413220c290486836042c5617d305e95e7861002498106845a7862ba61fd30ee9820cc3e5641e184f5876b496c215acb770dcb846c154ee186559ab82edc31eab0ad58774c10661f2b2d70c27acd5c31dad2970856b2e5c327db0bc354b861a120a630516858b466f15ce1a2b0878447d814ce1862a82ad2e9c358e10bd6553862f320c590f4c83094671558e18b4e85f92d1c315f92130523861072174eb870c29f4179a0c34b070c254c2e5940e18ba287a147f2d5f618684827443da20a11392055d861a120a631ffc8c9caf6c315ab14b99ad8610663402a5b0c342453120a62a9b0cc0cc2c05636186848298c109a0c4d0b565b5867ff2372b0ed65d5861566293d1ad55958619720ae8a2b0c7844159a0b54acb0c34242e8a0a6304c4877e417f217f90ffc82e9c3d2e0d97055b823bc3fde0c1f050f8347c163e096306b193484b842) (ReplayFast.packedGroup 6 0x727906c0827443e8216b90597569e698f2170d363c8a24ae4f332030400549e61a121745053182d94be227890b63cc57e4f6314c79a3dc859cc12e61dd3041982fcc3e56176b0ad5876b42b5a7739041f893cc2c5a0a2d056f8a2143f6a68e10b6f51ee697721dd3055987cac6e714bb984008574c1a660cf3058585a2c10961dcb051587aac3cd616eb1f9c820cc12660bb30af987fcc15161f4b0615902e4f0b257990500972e43b5a0aab0619826cc73f2080105d69a8e411da260304748c80c63455cb9840083424a5c208c90ad68362413620aab04b885dd418661e0d04d9832843da140b9840093f642c724839259c83602ee730bad3a908c18cec1209a3044c9ace6123a50d0a59cc2eb4c072080105d6904e4a5c215ad0555830cc136661392c9c823b4103a6420ac9cc2eb418320c15044c82e7416196139bd1c820028273080105d6876b415560c3304d9968e411da6a393d1cc7c843da15a39847482cbad4730d090ba282eb414c60c19060a822642d420b9d0586858b4145a0d890fb182c1494420d910422520e6a0721f690597540e6175a6039864c8880c11da17ed055c82cba9fb3080120ac83604dbb21dad0ad695d8463960adf0b6f87ed4d1c2083f3a9095a64165d6dd9845585aac2fa616330bf58352ce3b2083f20ec835c4737971d9ba908c18c19d23de6a0ecc2eb42bf27b59051c88c543b9e7ad906749f14411d97ad9868485d14175a0a63064c8880c11da0bed0bf687fb4b1b21f4506c2826143ec60d892f8885c4ab1b3174505318598c104a0bb90f028208c3ec60a1305898304c13ea09450b6f83634b6d17b59868485d14175a1fff0fb495a642e3222030ef4823b42fda16b9055c87d14120a0d0504dc836244fe6349b05868e1943c6a08fca0acc20041a120bad050087fa42e320899040e823b42f3a0b9d05b883434161a17b90b3a94b84e6220a39059c876b41b1209f5055597f842ec97859abcc82dc43fd2505938cc87fcaa0b30bad0b8c82264103a08ed05ce85ee41a720a38abccc20041b021f4135cc858b461796b99868483624119277e0a9ccc3234165e08012b848d92cf3321dd3043987bc413e21e713e845e6662ce616eb1345831cce33308332770546663ba608330b3985bac19563ff9357053a662efa1ec3042955a66175a0c99044c8ddbc11d251c8b54cc2c24176a0adf284c82fcc3ba60c0b0f058593c15321e7d2dc88f66c1692177d0efe829143b9e40e1043754266193217690b279fc663cfa3d9b05cc88eac3d31771985da9940415bd671986628cb728e3365c90ba25ec662e8a16630f8685b7c9fd21ddd0f1e8a654187a71c9068382c1c2e0e1f0704438b8e41aa20bd90f0d8346c2e36089b054d8796c3db60bdb049d856ec2f7617fb041d87cec13760827066d858ec3d8e16bb05fd8326c75621e752a648773c3d32384b2ff48cdcc3c0a0b2f0f1c823e4bd926ba90f42822145716086eaff4c3094e592164ea7f4c2c242e8a37f51d9c9012458660d0f05ec9e5a4b6d216850f12933a4168e17470fa38331c3c360d1b0b8d82a6c3eb60c3b04fd82b1c1b3609db0bed834ec14f61ffb05e3821ec108e175b0f3a9052484921dcf0f4c8593c9c524f8916ea82a4417ca0bc90ae482fd299d3166306318218c2e861f430b298304c158e09c70ae38786c11360a9b0f2d82f6c127617870f1d85b6c2c9e72c937e487a62b6d3337336b48c3c4158e15c70f0d82a6c2f7616db1cb95b5a6168e1f470f0d85c6c3eb6087b1cb95e5a63c0a0c2536548819498d2164f0ba287c14110a0b2f047c9c9a461e2327113f285b1c2c06086f068d87cecb251726985848598c168e1e1b0fad82b1c3f8e5948a634c2c242cc671a905a385d1c3e8e1e1b068d85c6c3eb60c3b0b9d832ec3d7609fb056387f1c3b761ffb043d879d43c72454935d4c30042e8a16992ad4825045b6615a104d08773c14f21e850437556a618021dc10be087fd417ea17431a1e82a12e35317450bd68c3c418c60863193889f942d8e09c70fa18580c10de0d1b044d857b43d0a1f3b0f1d87b743b9e35b311a183362d9530c010ba28598c1a0e0b070b8387c1c42621e1b068d85c6c11360bfd0549856ec2ff60b470f9d858ec3d8e0bfb06098218c3cea16230597821bcb59259290f428773c6b6636c30f3e827542daa09413b8487ec417e95929940b8cb748d921ed10b2787a44879209990b6c8773adc531dfd0ee7538a618020b09063e8580c2efa3b8920148250413420a092c14830442b9209d105a482acc148a1dd304378302c3c160a991fcb560a62f5a1f99062c87a64153a2431061d500a618020bc10ae083162df930b090f2282d248f921e7d1ad951f2618020b090b018ee243eb21f9927c4857245b8543c98400877a41b2238a2b6e4ca05c65ba376ebae4c36442f227c48b2e4c2acc13661dd3061985bac129626d4b8e4cc1e42f5951c98519820642c660bab047657b26100232dd140b8326411321f69292051b265dba1744bd64c774c6e295ac98ba285de411f20a2eb964c30049f12094104f48268417320a090f3e82ec44bd954c985848598c819215a504a28791418260b490ee682ec4aa9140c9860082c242cc60c251b61825043b8217c10504879d43fea0bf50ed18224c687a0c1305a4857f450955d499c0b8304ada930b090ed8857247df9554986008f70c3f914549844287c14b2930c1305a485eb413fa23ed3dc8857b282930b090b3185694d4920c130f29835142c060b4904ea8775495616a4984e685d0c6dcd72499bf593e42a4931ded047658926536a3a1aa124c77f4a6c17c498400834242ba61673109f5d126156609b30ee9830cc2dd60aab1e795a12614c61dad0ad687d3455116049847c8cb728093708933c495e24470a09dea7c4c30042b82244aabc4c8e14b1116789bac49a224e312354eadc4c2c242cc637f5040283014140a16050424829242dc615e3146e5d62613be34af068189ebc3c361e7b34c4c7e543dca6808b8c4c2c242cc60c0505028578c1802))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed0b6aac7e0ce6a14d558fa687e0c4b721eacb2aac2eb414c615d30fe9828cc3ba608330b1985dac13d60bab3a908568c13460c430fc1974c2ccab0c43047651956da120b8ebd2ac598c2bfa204eb52adf214990a59652c4a820cc91294255841c82d3af8ab097b068d833ec3ff61e472a2acda8c2fa964558472906149b2a0ae111c28586c3e361e1b044d8266c2ff60bfb0648924c43cea15cd05fa59e563cb61e1b35ca8341c6db16b958f868355a972b23853c805ce56503e62412b8058e56a2ca0d08a1cadea543c4a17250b528f8ea9b2b17ad0b3182394131a4185157588e142c360c9b0f0d82a6c3cf608fb0bc38221c3d2a66050b0a8304c2bda087d19cd5ea56171a2aeb224a88e142c360c9b12fc8ee243c360a9b0bc38591c168e088731808280a892b269f1fe25e256131a2024ac4ac25cc7e7168958f0a8a0e2912b1745057c9dce2a12b1fb50bd68598cf22a16ed0f7685c0c2d061e830ff387f5c3fbe45150bc38211c3c36171b0b0d835ec3e8e17453742900442b7e17ff320a8263a8a2b3aab05675e456180217ad2d0a825a416d209f70bdb99fe413a20c11330a824da9c2b0b37109e8fc4c623566158f3e85e6458563aaaad0ac30042f5a4415063287e7c2ebe5c14a10ac79ecfa0a0d7aae0ad9fe413a20c111e0d879f4149d6415857c9b312882b77e504ef994042f0e1e1b05638299c14ae17df0ba28343cedf24fe5847c82cbaefcb0b092b329db941a9217e72bd098684cc1265010bc387e1c108e0c470f0d8346c2e36089b0aed87f6c1876173b057d8581c1a0e0ac70fe385f6c1a760cfb05038356c18f67a64bb72c2c242cc658e50f268353412fe7ce504479ae143d6608333b9c93392f9cb17452672833e4195d4ce58bbf9f614171a23853c808eaac169d58e58ba295e84c342660932809c1842f0e1f8704238311c3c360d1b0b8d8226c2bb61fdb061d85cec15f61607056387f1c2fb60d3b067d8281c1ab60c7b2032925943d1e0af905ff565962ed628b9047552596e0c24fe1203254596156609b30ee9830cc2ce60aab2732c76b44d9615acab32c5f5c9f8966658460822841b017a65860082c2480ca0be10bf082044d0ca0c173a328359c2e4e506536625d1962f5a098d047287a545786161515e85a1962bf20b8d1f1f8e97aa0cb1745047c87a9a80cb17451d589ba14470a706133fc87b4413a21e91060892094dd4a0b7922d282be4a90a1f2b04558774c2fa675c90f99830bcfd4a16cea2d2d52143e5608ab0ee985f4ceb921f330ffb85fdcfd4b1dfd0f3e9e292dd4b4d2506c796214a90a08330f95822ac11d61dd30be99d7243e661ff70bfb877f43cfa78a50f7c8303c101e1fc32252c590c3d4578a5840083004ee4a0d810688834842e9209413e6882b942b4a7d9117615dc9610020c010584828041a8239bd04a0820a43c2a211105a483654ab221f0506729b5229a4b080106008598c3e5a6cc52c429521410661f2b045587fcc3ba617d33ae487ccc185e16cf0efe879f4d84a0a0106a082304737a09410b8c820a43c2a15e90b5a983843db16c258400836041a2226030ba485da4f9a20c5926e895382904b17450edf85c3c15f25885041987fcc11d67738a7e2c300416120c310518858c43c921789328098c142f0e1f8704238786c1a36171b057d8581c1a0e0ac7067d87fec140e0d5b33fc87b4413a21e91060882c5c818a4ac504c682394d1c20bf50ffa830dc169a0b83151e9d822958b0d572e62857e4171a3a5f266282822b98b0c373662dd4844dcd4cc58bd68a0c462620c6304318a86c186a0ce50b8a857b42d6a0a233b02503162e8a08f9054b57d1610020d09058492514988a1e490f2b9a0143da209d11a9e8ec143d221611044b836043bfa213d04c885e1c1b121e1b238285dec15f6082d26705251610020c01068482c242fc208110f339a0143da209d11a9e8ec142c220aa706c0877f4427a09910bc3836243c364705057d820b415694c45bbc2858fc6cf20b0f0ba29c184470a1f3f057c9d4844dce0c3f20c287be418de172f27c2dbb44ad317785840093a141a1167859609922128f0b08753dc2dc184171a2fdeb5c2c27441822638529c2c79f4169d638585818d2f410697d858b0d98a443c3616fd0bc38340aab0b0cbf06c6901228b0b1dfd0b6c8fc4c1a0569858559826cc3ba60c3305558f72a830b098d1a8a89a7c50496e85847293e829d0b68053b42cec143da209d10b088360413220d890b398774c3e5624f2b142c322c2fa61f6abe42c7aac5ee615aab642cb0a41a054c8585f98a2e43fe554858ed6856b43e9a08cd39a85621612e60cab2d70522163b5a15ad0f1699c12c10b1eab0ad58774c10661f2b04f59a122ee0b1fd316009a782ce0b092d144251c162ce60b730ee9858cc3e561deb1ffc856b2c60b0b470fa39f4163c36171b05638211c996175058bce823b2aa0b0bf30ff9914163ba608330b3985bac19565760b882c574c3fa61dd3041987cac12e609eb2bb053816190a2e24bb02c2c243e5a5230b302c273414fa2ec2bd02c2c242cc60c250f1285914148a0c1305a4829f4aa615c0585848598c7706378b04788248c47154405867c858baf00b22ab1a1583602d00b0ab304d98774c186616730b7590422fff30bb70aef82b7c3b9e75f91a9e55fe616e679e0b3fcc2acc13661dd30619859cc2dd60aab357054fe62ba61fd30ee9820cc3e56097304f5927e2ebf30ab304d98774c186616730b7582aac93f31fb52bb082b7aa3f309111201587e63b7a1e430b895fbe617863e0aaf7cc5c34d8f16ef9bb7c93be61072164ebb7cc20042e8a0bad29cc969e42ea61f53046983314138a3ff9041f8a05c8e3232dd0b7587bac3ba617d30b9987bcc11161e8b24bc85da4fcf20adf04e887b44182208c10b27836041a221e7d393c836443e424c210ba48c68c3b9e37b31891877f43f6a665105ce85e1cf9a20c590fdc8786c110a7f510437525e6175a0c990b8c8b46c2fda4e78bf3cc2744760a161112b1539e61002) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17870fc38211c188e1e1b068d85c6c11360a5b0fed830ec2e760d07056387f1c13b617db069d833ec1ab60807063d8e5cc194a576d052c877f4c4621ed90af4973b4ea427f2d044c85b7c165e0bf304058774c186616730b75833acb3da0b490448857344f562ec3062c82884a0d959ed8600834242e8a17ad0b31820a41b120905140b9abb418264591059685e8410f20d532d76c7b7412316aed85318284c139a1f6324da82e4c170616a2ae76c300416121eab04d58774c2fa60ab305f9832cc2e321769062c943b6182208910f88833441692094104148348410a1576d8ee787a64573a17690446951c417ba17dd176d85c643df21de90437575b61a120b090ba285a14184a1e250b27879f4b95a606d328085e1c3f0e1e1b068d830ec158e09db0bed834ec19f64c6d0f4c87e6411220b4904149153417e628170ee9859cc1b1209050597531b62f5a16630efe82514f9a20c1304489c384aa620c592836c5a7413d1606d8b3187774fe5a16df3156946b42f0e1f870f0d8346c187609db0bed834ec19f60bc73cd687a643bfa09453e688304c112227ab3870857d49c0979ad8bd687e64573a1f11058e827a2a35b17ad04818d22c3bfa0b5d04e68c12c163a08c30f498771c2f8e1e1b044d830ec16761e9915ce58ab62f5a0ac72a568271ab95b17ad0fad82b6ccc1254ad8f0d8226c127617870f1d8240c3bfa0b5d0f4c8c12c163a2b9cbf96c2a344dcd5f2d841f9b544e962164f0ba28598c3cfa66512d6682fcc3fe61dd30419859cc18161e0b0b75832ac15323ff90afc97b34756247cd32809a3842f0e1f870b6f8786c1a361f0d0fed85cec3f8e09db053d833ec985a1e05061287c14110a281706099fd4413fa086f3d4687a143b9d4c2d868482c242e8a0a630ad29c9242d0a0b49140b820a4148a1e4506c4821bc3b9e08cd05828fe5c3d5a17930fb151f3614c61ddd38e4878f4187a0d070b838832c72d61e1b0b8d85df43bfa0a1304428771c2c761dcf0fb18cdccd4922e9b051685b7c119a6a9904d657b36158e1ec70f0d85c6c2f0e170738e488dbaf59b0c8d3cf056b36b49a17870fc38211c3c360d1b0b8d8586c14b60c3b0b9d8341c158e1fc704ed85f6c14f60cfb05e38356c100e71c923a683294144a0d2504fc821bc165e628d30a651d3618020b093d26830943c4a454d05a48dfac11222feb062c925445d860a2116a58eb2c2fc9454d85228791410de1dcf0f4c877a46c4a2b9cb0a6c7a64d31a1f9915ce87aac3e2217690ee9827a43bda2d1abd26d8934165d5a4d91b78240c3c7a6b8d04428e5aac49b17450b3187f6c1876173b056387f1c756215a50f0287c14110a0c133fa8827f410de7a8d0ee787a643d0a1de9196e91c642e3243c90bb48334418221798b5c6c7774e3920c990b838832c2ed2171b0efe8b6ac57394d8d861287c14110a7f50b2c6c2eb41932089904749c342d31b0bad0bc387e1c3c360d1b061d85f6c3d322b9d0fcc85da43e2222032924827a2f51b0b090ad287c1416921e513de887b62c51b0801060082c243bfa62310f6c857a42e3217690fb48316411221f1105a48250410520d210bd0836048b220a1319ee53c36100208ab06558b614722617d3041991c143b660c733c0254c36fbea0898b186c2eb414c673310ad18268c178615c3047685e0c3ec616eb04f5877ac3ba608330b19821cc3fa657f8bf06c26d410ea660cb706caa8c96221f550fa087ac2cc1b0a9f0fda917d4ebf253f905db85edc15be6cf53db08a22caa0a79f50eee8200cd019540d8ee98226410021ed104508fcf2d01b0d0f064c822642ed215e93efa820fce3920d07058385c1c13a21ed10f0d8346c2e360c110f488593c12761f3b0b1d95382fbeb0bad0ad19ace413454df585d6825942fda0cf4b2fac822c737545f58fec9ffe2f3eb080105d685eb4176e09d10f689ffe41a1e16110b279bbe43bfa0d81056387b1c4c0608a10f0d85c6c113217870b83820742c0608ed063e8f612d9eb09d3041f82b7ca9eb7b61144595414176e58950419922541a1d70f5840082eb43b4a0ba50bd28219410ce08570edb82bbc1b3e0b9f042f8317c1abe0b5f0680822042de24ad518f883004193e4c7534da82a943d4a09a504e982b4c3da63401046f82b1c3d8e2aeb0f0d85c6c131a1e7b047d8301c2f0e0b1b04cf88e14d3aa3ce105da825042d3e0ae506ca8585488a22d9aa63ac7774167a093d17808237c1a0e1f0704438783c4dce1e1b044d82a6c133e1e7b0bfd8591c17f60c9b04c688e145c721ef90fd7996d4e76b08e529dac265418021e150f3a825042f621ff505fa82734198565b58b4f82ed451161fc304d15a6d665125eb4a4dac29f470860a02a8dac304c14fa0a02a0dac2ed4c8aa169eaf5adab5411be50b50f7c87ebc125e7cb504cf826346cf223851a5782c0c1a0632d706275f2d62c8669d5365ac2ed42d3e6609328085e1c3c360ac70fe39f0d43f86219b35aa542d614c67dd505da85a7c6cf26609328095e84470a6e851d5885e1c108e099f0f0d85c6c3c1e0ac70fe38356c4dce7bd53e1a9ad543ba61fcb0bb59d8d4115a4e350f7a87a8c3c6215c3040487d8c18e22bdb0f75538d62c86092ebb1ac298c19ea1ead057a8328c145a1e310fb1820243dd60c710be99ff82f86b0d0905848598c14264d550fc187d341826082d0b16833d413fa1fcb04158774c2fa616730fb5836243d4617490f6182d241a8a0d52bdeac7cac11561dd30be99ad5410561f830fa6833d2fbab26f92c4a820cc17660c2b376a85a7caf4278952ceac267cd3ab0a632a4287cac3ba66b5520eac798c9aaa162d13dc5bb56d00a3b0520c28267c2e9a0af5067a8590c3d616ad58afc9ee1295ab174505a98234c198a09c51ffc8237c8e3216eb0ef5857e43ba616330f9582dccdeaa0c9f059e82e34feaa43950b4f5fd56707e26f92daa5bd564df253550b4f8327c167a0b8d1c1f96d566fea099eb5aac298c2dd633e7118d54d5618ea0c9eb1aacd004b4625970beaac2ed4d00a) (ReplayFast.packedGroup 6 0xa8d0f5185dac3ed608eb0ee985f4c106615d30b39828ac3e6609f30645820ac3d661e4b065596254707e080106849f48c3ed23dfb06c0822b4119a40d104865f48e1a121745045c82ae4120a16b106c48344487c20cd0ac91c2634afc20ccf3a049d88c470a0aa51fc788dbabc470bff04e995f84d5a97623ba0488e145c7235151efb5e88e3bba093d051e82cf4b186170d0b4a9308c17fe098d3f96826fa984749c30bff830dc3dfe098d1780876fc1a0e0b070b8387c1c3c360d1b0b8d8226c2f0e16470ee3820ec13760d47066d87b1c2d760ac31a00878e4c5fa212530fe97bf43df255c30f3e85b3aab87090331c8877f413fa58b1069191ac293877f2d27c2826342d7e15bf06ab829bc5e021ef9068385c1c3c36171b049d85eec19b6163b0f638eac468027a43061f9cdf4a8ba0c990bb48253c3cfa7f19044298e42b18717ad0b3197e0c2e0616830f418260c1b061fd70bff9fcb42b7e4c43043a9690cd2861e2506528eac43eb608db0f0d8346c2ff609bb044693e14f486176f0b9f879e411ca15f10ffa5a50eff060c010f7c8d4547d2a095b068d87fec111a7a430b9f82394132a68950ffa5e90e176a6e7cad21c586c16361e1b0b8d8796c19b63ab1362187be4ff056c439f4a9fe0a98872385054a8586c12361e1b068d85fec107609bb0ffa877c42fe22a8b3fc1dab742edd5f83860082c242cc675830618828c42c621ed7061b8bc04fe5a0d0706ab8786c3cb617fb0b238950c152a2f82bac1c5eb42cc67c030b5e87af4137a0aff067187bfcfe5a16bf177a821d4a506238505708586c3c360bdb049d85e1c13d209030f9282e643e9d5283ae4193c0c75624c8334415720e3f5245032641c586c3c361e5b0bc39620c154a0902ac41cfa5484056883843a9080c83fa095b06ad8346c2e36084729018240a9e071f5b0f0d8796c2f0e2ef53a81826943c4a1725065285ea412060895063a8d1cc3e9e17b112f65d40ed5ba096f0f7c8fa528a070c01053a830e43f5266030fad8786c2f361e5b0bc38574412060aa5151c876843c116603a10187be483fa6ee104ad8240c1a3652038f92930f43e9d4203b56e825baf8070bad05318bc041a0e17070f838221c3c36171b044d82a6c3cb60bdb049d879ec2ff61647066d858ec17f60c9b3afe87c0c11060bff0b518eac4470a41fd0bb5833ac16de1dd306198574c1016376ebafed4df4e1fa1dbf1d5888e14a9fa1f3f063a907f4bdfa61fd841c85b3a83fb0b090f7c8e42abdfb1f6f2b4c82fcc3ba60c0b0f0591bf62d9e7afd8f3e82a644196177d0efe90384185d62fd840087c34990a67f91079832647f660898aa7ec2ed42e9a1f0d2a4293214d00a540d0f955c3f6fe5a737d3fbe82ed4bcf97f7d861f831d41802094f0f3e8832cc7221dfd044287a641732783d1c8a5cdf61072094ea9bec8e145c721ef9333e935f418ea73b4a6bec20041a127e7d0fb787cfcad320bf30ff98774c106615d30b3987accaf797e7db53e979f6111a6e7dacb29321452e6530d1831599f6136a0bb539da88494d4fb6add0637529f63ffe1da504338215c3b6e0aef05cf8317c3cbe0b5f387a8327c7ce20b3d0afc8bc22d0fb0801068485bac13d61deb0ee9820cc2c660ab30fe982dccaf7b1ed11d8282744cbba0d88addec35f412fa16c2a5dec79f467fa3d9aa9decdaac160563bd8ba2824148d217dbd8bd687e542f2a0ce510a25d6f610020bad06c08364417d2655106ce99022937b09f9043188c7c18c561bd860082eb42f5a17691101823b43bda15ed04f48585415ca0bc106ca5aaf6180250ed05845caf62cc6173b056397522857b17430b3e85fd4160624bd0ffd5d2f61aa62eab0681592f610ea4048a25ec20041a1223f306c4826b4132239750f95582f687922080a05eca66c3fed7f3db08482e3abe7b0d8504295bcf6160a1ec8a79ec290c1171773d8f5195cf62fda09a2b39edd12414c5473d9dcb8568af67b0bad0f559d4143b96167518a854cf6176a7104b19ec33342c260954be9ec2eb414c615c305e187d8c2f0608ecb29ed8c343d5615ab05d58774c106616330439825cc14667accbf1ec21cc8a0a0c72b71ec79ec46fa2a04bb1ec298c3b5a31190ad6518f6127a6a3cbd1ec24f418066a3d8bfe87ff4147a3d9aa91ec5d14141e0bd92cb05f0f6470a08e11fdc90822987b0c010bed834ec3f320b993c1ec208413d1583d95ce87c4413d1483d8f6897d846b45503d8fad8336c2db61e1b0b8d82a6c2f0e1707161d55f76153e0a570fef8277ca9ba0adf0ba29eb74107e09d33cee85d4c3ea60cc504e291c64176a7e78b2eec26442c220d80bceec2004176a5ef938829a014fc1a550504e887b442c9e16112f6683604ddf208a10eee82262f5bb1745046993372d5bb088d27c252b761a1217450f42882043bd208250482882ac7b054cdd85da82234a9e954dd852a87ed4c8ba0b53049287c94154a09d305698d004107e0ac70b6387b1c3c360d1b0b8d824ec2f0e1f3b04dd8351c1576164f0f3e919743bba752118918beac3d560bab0ee7918c4c6aa1dd30b19830442ed20b2f0f1c82acc17e60a33066885c64879215e90691859e410dd465dbf969f2743b9e1dfd044695174193208990bb4857a418b21ed9044887c44a261545db28890842c8bb17452f968228c11a65d6d224e878142e4a164f0f3e87c14110a0b2f39ce82b1c3c36178711b78240c3bba1dfd3e4e8773ae73b0b0905318598c3ffe0c131a458264c13fa17870f0d87d6c2e76167b057d82d24165a729d0ee79f274ea4217dd0f55856ac90a21dd30419831ac17d609eb0bde87d8c2d9a2aa2b94ec5eb43ca25c9d2f6887b62f93b088d2a385727618021e510f6c916442d6a17a1068a512762c9e1e7d2e56978743bba62ad3f9685b7ca35a17870fc38211c188e1e1b068d85c6c1136161b052d830ec2e760d070fe38276c1a760cfb06ad8201c18f639730bd683294aeda1dfd311887b642bd21f5d044c8c12c3bda088d21085787618020b090bd690824ca02))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd890fb182c143d920ab10f175522e1a1217450bd68298c96c277110fa68233418e21f6306c487e141ae217af11969218c1606177d0b7e821f416b208530af6857a43d860b071b41835e2fa170bb53a859842cbc154d0b85c69e3caea171e570afc82e3478ca1e5b05ad8786c11360d0705bd9f6f2c21715f905c6896d466bd5e0bab059568adc1777110fa6835c467b9560b8b5282294171a4494bd05c2004175a77f305d285e943f4a086504338215c15de085f06af831b42bf20b8d1bfa8bc24133e3ee91ffc8d7242dd61eeb0f1285c942d4a1dd30be99a04aefe74df30bf385f5c2e3e15f905c69afce10ea3b9f0b5291252a7e7080105a09b1ca87e70b8d1b4f9e40455d64cf2a6f9c3544abe575f3a99e8d1baabe740f33279825d4171a5af31481857e483e6161f1a5299f8a83e776f311d28ce94d72a0c7529905dbcecfc616e70b6b878fc18ea4394ad79c583c2bf20b17058785c9c18ea79012b318abac6d3e4cf3934f8d64c62620a02b279c2e34618678f3843a857e4b4e616a534b985e9cb71217eea079d49cc52060b8d0afc82c24b6e616490b6b8f194cf2a7104adb9c2c242cc676730b5285894164a7173043a9a5cc140a16050bd382124149216e30af18a3742fdd6973a24a893d41acd717384ba919ccbce616e719d29c412bce70875224a5b9ce594a0875134f5d9ceb4e609752e39919ce2c3e34a53882569ce10ea2fdf19af85e9caac552738afc8bc54171a160f2e39c21d466bd6c738ba08355298e71f2b045582aac3ba617d30619859cc3ee609b331d95c1cef2023aaaa839c34242e8a0a6305668ed8abf671e1b068d85e1c2d8e310aabd9c5a34e20a346f24d985d342d1a1dad38829a0149e1963b3868485b4450861f9123318ca0a9b670801068482d443c22161106c48ca0c2e420b28a4d9c5d142ea61f530662827142f8a47193f3c5bace8fa660b30b8693be418ae0a570afc92acab56717ad1fe18598a956709ef29595cace1b0a1f62a959c7f7c13be0d0f053385f7c2e8a0c9f0b6f82edc2bbe1eef0f6f8319c17b2653306309824cd8f160b3b7998343a816709eb27895fcce2e8a1dd930845bcce2bbe1eef04ef82edc846609ef052b8327c3fbe0a670b6f87b7c18ce0c570bef93be48a660c610afc83634ca6767d31bfa514ce2e8a0bd90ba293f94afba756104e887b447e461f9105c88e6f4f8921dd33d1997d84185a4704bd19c20041a12174506c091f847f960cc9338c508ce136a09ef05338295c18ce0c57064f87f7c2dbe1edf0bef93be42e8a0bb505ec876d415be15f906c69a384e3926d5306308b8e2cfa72e3938e451f4e12ea1fdf30a9830f43c7a71c9068385c1c3c36171b05ed824ec2c761ec70f7785f7c13be0c5706338577cc3a6174505ec8343ac3a70d0f0f8687b7c193e09ef053382edc2e8a4ef92a6999f8c52066cd3066282714178a47192bee830b48e0a7f12b669da6143da2678536a95534e14c6166304da876d4176a0adf36a98a40c2ba61fd30ee9820cc17d609eb1ffc9354c3c0a73530fb18264c182671912e299b8a2e6a70a130fa698e442b7a171304a182cbadaa740930ba25354e8aa663910f3e8593acaa732dd14815154e2cc608e338c8877f43d32164f2c1e8e452c2a74ef93f295054e412a1744bf29ddc4c2e1a09df064f827bc14ae0a6705db8577c3dde1edf06338315c2fbe58930afc9214c2c9d5c538ba28298c14261f63059785e14c091445386849cd441b1217911c325214e2e8a5e930ee7877641a1e290305e987f4ccfc6533d0be9820cc136a66093b8c85d4415be090b05058eac42f0e1f873a58879f4cca20a992f668786c1a36390104ed829ec19f6086f26c682c242b4a7249113557a4e1a1e290333f194cf4136a66093b8c82b7c756217870fc39d2c43cfa66512f66877f43c360d1b0fed85cec3f8e09db0bed833ec99c558938ba28343c17b245e30ba29824e3b6a4093a7f295f72fe27483d040057c4e3f565199043553c4e7ff25884bb89c7b7cf02609b50f86834242e8a17df064f827bc14ae0a6704ef82edc2bbe1eef06338315c1a1e66090afc8eac417b21db53b8c8211c2e360b2f06ad823e4afba0c61148185d443ea209090f048574c17a61fd30f18831c43ba617d3041985dcc3e560af304b9827acc77a77111ffc97542f02717df062b9404ad0271fcb0b159b5a446915013bdf187c3418ce0c9f0f778343c176e15df148199f8e3fa66b613b825ef8edbc60c9f04f78295c14ce09df05db8577c3dde0c672f7c5b78e193e15df04f78319ca47a45e3840085d141a1e0a6705db82f64adc60cc504e282f147ff232dd238c9538cafb956e3bb829a614990a7c852cb287b4413a262e3284a82b7ac5c7174d1d82858443b5a4b51225e5338ef51a0c2526365538e3da21deb05c8858cc1b020b732fb05238e3ec661f904765438e532a0d8eb071c5d14178a6462bfb1c867c10c55f638b3187a543cf60d7b05bd8786c2e36089b05638211c118e215eb9b1ceac49b4553638b938583cdac616a5058b9ea52dac75463158d82e3466bd5563b8c485fbacac716fd0581821f42bda0d070f0d879eca2c717950fca8785466097e63858487d6c2bb60b49052298342acc716a5281e8eac28cc751f906c45e98e2cc6161b058d8786c2e3617870f63946d284c709a51e9d8eac2b8c71fff057b8274c17ed746395e082bc2a8c70c7530d05918e2e8a17530fa983314138a7394a431cbf7c972a0d02a831c7f645fbe23853c80884f2bf47097105945be8e10ea45a2a7d1c21d4ab4577a38fff87abaaf470a9b064d88e128f4717ad0b1e834f42bd96ba3859e85eda97471fa90b70830e46d3e15a5136f88df42f756da38bda834fa9b470b8d11c28da7aab4709d3356a5968e10721f16a2d1c5eb42cc616bd0f5e87b5c3dfe09d30afc9ba8c14057ea3b402883cced096ea38bc38211c3c36171b0b0d87d6c470a3ab110755aa8e8546094ea551c2a94134a2aeb1a0058a8e11622d8aa151c274c7cdd7ca3af119648c137e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff05ef87ffcf4f62903233dd5aacdb457a7ba66d8782418e229032a3d5c9ee2e8a1fff1b4f8abac4d3e49bd0431835bcb59277baaa3dc5d143ffe08cf0bec87f3cef4608f932c6877746d3e2aeb134f926f410c60d6f3bddc7b0caf771e850ef487ee28f7717450fff8318417be23850b478586c16360c9b0f0d85c6c153608cf05a387b1c110e17d923d187f3c937a08630f57835bcb5921ec30f42877a4879217190edc87b4412724718a35dc5d143ffe09b53b6d89a0c119e17d90fe782ed417be0d3f3f1d88e1415c2161b058d8326c3c36171b054d8216c3cb60bdb049d82d1c2c761ec7044387a648f464deb24de8218c6b261eaf06b796b243d861e850ef4904ec10b20c110448821c414120c710fdc85a2c3d161dd30be982acc17e60bd3309dd0f2419a1413b965f85eb2fc770801060085d143ffe4cdb048487824ffb67b9b0f0d9f16c2e0e0887134f85c6c15361eaf0eee8336c193608f9258d8250483fa0d4106b7836043d0a1de92b4c83644f5920bf2bfedc30042e8a1fff05c0876843f420cf106b785de43d0a69db0f0d8216c3cf617950eee87abc10e25ec92b4c85d241a0a0bf30ee9859cc19e64452b4edc598c15f61607068382b1c8f46369f04318c4c487222bc0bb6dc7ffc18c20bdf266d878242d1e6adb8ba287ffcbab60cf106b785de4520660db06628f4f299b71e5b05ad85d6c3c36089b054d8341c16f60cc723d19fd8c9bd560db8fff8a40c176a1fd3069f820cc13d6535b0f2d82d6c3c36089b068382dec8f467dbca9adc24243c121e3106389716abab70c010fff9ee6c3c361e5b0484878243c627c5b058385c1c110e0d1b0b8d82a6c3d5e165b066d8326c128241fd06a082bc4105229030b3087d442ba621010ee985dccc7797c5ba3d18c27ab8b7174505318a40c2cc20d610ba887d442ba60bd30fe98774c2fa608330bb987cac15e609733b8887ab42c5a0a2d10809bcf43ec57b9b860082c242c360a5b0fad85dec15f60d070563825048f464deb39b188e046b26313124de8218c433e097b05bd8346c11360cfb050382d6c12121e090b10876c415e22a1b0554822a4186a4ce0a54dc30042f5a09d3268d8319414ca16ef0fcf8597c3ebe6d1b238d821d4153d789b8b31878942e4a3ab136b487d6c2db6086306318786c153617870ae382c0c4cbe0d02a38ddac6c2bf25d1b054f5ac6e167a0a9ea58dc574c14661dd30b1982fcc1756658cae8dc2e34bec56d1b841c8293a9a371663288d87f8c10261ee7348d82cf43bbd691bb88d82e343bbd711bb7d18777aa2371745375982cf4d7d61f8d0bb38239c2eae08d70f3b87fbc173e1fbf04bf835fc2bf20b8d33f590954f0360c6111c28bf7c111e0c7505ec9006c2c7d781b8ba29ffac2c7e533d300d82f64111d601b9bd79006ead565beabff5c30042f5a0c753c809218c5fbe6562b3f5d0954b7d609751e5256fae10ea5584b5f5c5eb42cc669eb0b4185f8c3fce1fd7043a937aadbd708391d55537ae2bf20b8d13c982d1c3c36161b0fad9cd8ad3d746eb05e88289c132e08753375507ae2dea0af50f2185d92ddd70bad04869a4243c1956eb85da8595acdd74c11356a51bae10020d0937b587b8413c215e10b4487a24184e1da706738779ce9d54ceb841c87c9ae9d717450afc82e34e8d642a30b338259c164e0bb50f8682f642da20ab3149e99cf2ded77b6b0fb387d5c103e0d4f041c93e8af6d77d6b0efc82e9c1b2e15f905c6948f418c26bf2beb5c2004175a446b0634829a4124e1e170b5b82ddc2dee0a6d0f369c9ac18c20a370afc82e346fea34a311f2929ac98d61fff05da954143e325f130fee529aec8221744b935c28dc2bf20b8d21518d28c47ca546b2635c7edce8d70c752ed5551ae2e8a0bb52a08511ae9496606b0b7385b5c2c3e087524709568ac0d74dab0afc82c5c2c1e1e8f3dd5827642e4e4784b3d5c21d484122384bdd5c5c9ce7560b8d215185c3ae7577dab05878783c3e1a56aabed5c31d4a6c55dab85c69598ca6554dab8ba282f64955617a705cb82bbc2e3e084f0afc82e3410726aab0f8695aac3bde0c7538398bf7c470956ab85da9a1f4faaa68051ffc9152ad55764bd0bf752aaef1560b8d043a952ac99560d570f8b857e4ba114cabb551820e4d5a954ab86b3857e4ba1208a6bc55c25d4f25616a50452820e43fb20b8d0453821d49e5617d72f1153cae2e8a1f1729959acac4d6270f5047c824bad6570b8f0f2787c34da11532ba19588e1487e5432b8b0d8326c77121e1b054d9e98c2f0e0b4704438e312f2570c010584918ac17c217e104088219c2fce33a50afc82e3410ea60e332a58c4fc66bd462ba91593e8af4570c010f0a82c5412821f11061a548ae18020d09058485d1418620a31042b85f5c3f020a410bc49ae543e2e15f905c6821d4c1c62e7f32a58795caf423aab0f3e8e7ac2f0e1f8704238a12414121e1b068d85c6c152e1e250b9287f6c1876173b056385f6c1a760cfb050387d1c11f249bd13c98218c2d2e2a1b2aa591d2cee960c11226587a643db21e91066882acc2d661dd30be9859cc2dd61f7304159d32c9296162d055883622e9971ead046687d34d19544cb8bd6930f4153a0b98b465c34242e8a0cd105598c0d43ba61f450b39833cc70ca0d88bba5c5eb418b2506d061a51d2e3e560cab05558774c10660c330f5587fcc136661bd30a6831643db20c1130c05552eb5da17acb2a5c2954f295454bb17182742f2970bb5299e9ed84be89494b86848298c3e5a52e10b16828b41b121f630ba498ef414260943060885f3413ea1e6517615292e18c27a0b04da9be2c2e1a584b05da9d42c2bf237f519af8ce942d4a083937395612e161216630402830142f4e0b970f86857e497464d0ab7c5c34241612174505318598cfa1608050602828142f4e0b9705778587c2e3e15f905c692e8c176a08d10ba887d443bde160f26859418cf202290304e78574c17a61fd30ee985f4c106617730f9582bcc12160c1b04b9827ac7ff2548b0f56858b4145a) (ReplayFast.packedGroup 6 0xc010bd687ffc12d20b6906938245c11ee0af70afb9a35c2e1a088d326b52b5e52064cd6b96bc5dac19d61dd306198574c101629031bb75335e3fe615ab3a908ddbac9af0bf72e31857e4d7466ce6b46bd435cdeae08750bdb5435e2e8a0b53046982fdceaae17b6b7abc5d14e6ae43572e3155d5e2b564d96b3abc5bac13d61dd3041985dac2b567596b9abc5d142f6e4d5721abc2be49fe25d5785da94cf4a0ad4d5785fb9d55e167a15f932abc2e34d9cd455785218210cb2af0bad053182f0c6fcd71578ba687e0cf72d615786848284c3e9a348b0f56856f42c5a4b1106c45995e2e8a7257046985edcd4af1fff3fcb82f7ae4af0bb52e2b5495e1a120ccd258897542f8af0a2d04865715e3ffe785705ef5315e3ffe75e704f35515e14c6176b1d79823aaf0af17b706338315ce20a7f97282bc5d1417b22903352a5fe5e9536083eafcbc2634ec456f9794459702449e609a30f9589224fa797b9785319565c3ec64b978ae1828b43d5a63978f95832ac3ba608330f559365e11d67597ba908268aab2f16eb04f58774c1066176b0ad59af9cea426930a8cbc20041a121745064082a0413c215e12af39d79c114608d33ef382c9c15f20c6705da85d142cce61a1281e95e843b6a0bd92b3182634470a0967328085e1c3f0e0c470f0d8346c11360afb068382b1c19f61e47063d9505c1612174505d685eb414c616630fff87c9c2d4e16433b04820cc1a161e4b0655859ac1ad609eb0ff587ab4105a0a2d0fb18284c55460d05060985ef4104a09fd0fd6877b42fba161d0b4287df42bda31170f8c856942c2a15e90f82970142d6a0b490f288c40aa82f17ad05318598c169a1f4d0f93879f4f4560d950672857b4133a16fd35f3820cc13d61f6304c98304c110a0ac324da5af9e175a15ab332a9d822a7cf0cd136628da2c15657de7859385d14dbcf0af926f3dc79c2e8975e7a54d8205aabcf174536738205c11a60b27057c9479c18cd71e785ec9db9aa3cf174505ec9db9c176a166730d092e54ca0176e78b6895b9e15661eb304d98774c10660c330f5585bac11d6760905559d484b9cf763d04d15b39e114650c726339939aa9cf3b153d665939e180217450bd68598cc18e5b470434825a41ad20b690f138349c2c2e09170f5b876dc12ee1f7704fb82104f1361da93533858dc17b246670630824dc755666150f3e85e1c108e0c1129de8786c2e361e05061282214158e1f4735a387cdc18260863059b823e42c4656a6a333d699c842a2024ad33dfd1c126d6a67843b82ed4e20a16370ba282f6452066d093a639f55298cf0c010ba285eb43b524a9b0f20821a412d20d6905b48789c1a4e1617048b87adc3b6e09770fbb827dc2e8a17b7355387c34176a0a77043b858dc842a63050f9b82f6411f220250631831842e860937330a8eaac3cfa0c11044885e1ca77a4db10f0d87814184a0b373fa895a9e196e1e85238c8cb74502e613ab553c5d143e1a0a770f9b858dc17b208f90ba2828d4964e421531828809418c60c610ba1824dccc2a3aab0f3e830441122178729de936c413a21e1b0f0283094166e7f51238c87a14196d4b278ba2821dcba4e0cc504e29954c93655d27bee3820a42c5a6e2714818574c17a61fd30ee985f4c10661f2b060d825cc13d609ad2413824dadc4f687d049b9889c3ba60ab30f689fccc3d220b370efe91614128a2d7cb113c20042ba61673040d9209c135a0aab1052830cc132209b306c08584413a1482785848298c2cc60b4d0666941cc3ec6099339e38786c3eb609fb056382d243cea0c1305d890af2e78f178705a38340c9d320862bee3c3424e58e1dd30ae9859cc18161e0b056587aac3cd6290306c482154760a5ce1049b82a642d661eb30ade85f4c10664db10fb987fcc166e62a33ade99632e58f0ab30bb982d2c13961f2b2a6387b44fe6674c78f4893852a98f0d091481835843fa6083304b985b2c13d62502a863c21d4c18f17450bdb9ed1afe8f6deb330a8e7ac11221f8704848346c18b60870bda3c76a495355b479eec92a6ad68f166306099caf42bfa6c84b1a3c7ffc9536095f0fff857e417be754791f791e8c110e57a3171c5e51e3ffe49470f5f5a51e14ba08fca4a3c7ffc2bf26d7b3a23878942e4a3ab119b987d6c19b61e1b0b8d82c6cd88e1f0d39239291e470a0bdeb923c5d143ffe168f05ec82f7ccbf6309eb623c7ffc8f460bdeba23c7ffc3e1a48472c23881cc2d1d5847befd87774be0d4847858485d143ffe0bdf047088e1415c2168f0b0d8246c16360c9b05ec8786c1a36171b054d8216c3cb60bdb049d85eec168e165b041d87cec3d8e0887046791e8c10c6279324de8c4c46b261ec32aa5904ec1ade5ac93a438282415e278870654822a46c7a168b0f4587b643c0a1dd30be987f3c14961eeb1ffc9054ae90f0b090438877242b920c58bc43c2c242e8a1fff063882bc4195208a90f6c95eec3f9d5f0794ca85d1414c61fff05ef858f41a7a47a3068382c1c2e0e08870f0d8346c2e360a9b0f578796c17b6093b047d8591c168e0d47066d8326c11f209090f04907f43c620d6f25fd826d4d5b65699046782fcc2fe61ff30ee985f4c106608b30b758322c14d617eb0f5995aac3b6a3ff9069f9f8ecd57a4ffb0fd187c8c13261f6304a187d341a0a16b90b89823a42f794ffb86008598c2d865bbd04428224cee961621061a52feecfc640b3041987fcc52065698befdc7ffc3e1a69fb0b47967ec99b665fb84da99f8c520672faacfdc7ffc17bd69fb8f04831c4f6f667e32059820cc13161fff05ef87ffccdf66afb134f59bee3ffe52fb0f0d9f16cd5f772fb148185a3ae5f71fff233d54bee3ffe0a5b0fad87f6c2e760afb0b0382b1c3f8e7e7b13418a40cad5608cf069f85ed46d3e7dbd393d8c4c41af61fcf0b8d821ecf51a09450f229d18af6f70c010fff826d417be269f3e2d8786cf7361da10fd09a76adaf709d90b5282c943ffe1f0d235d99f8c816608330ff98262c2b5647bb373d85a3afcf7161b0fad907f2dcf7))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x201705315afbefbde1744a5f7c5d1418ee16750b78977bcfbdf0cf90b9b577becdde46ef0ba28298c2e6e62ef38f783414120a1f630ae192e3ae3df0d09053187ce4117209b1042185c243ec6177105168e7cacddf08390f1b51bbebede1ddd05db8263474360c61043a9d3bac5df1745053187f0c3d461db904219cacae9df4aa31a5782c0c1a061e370b3e97e5c18fa7a550f7c834dc116e4eb70b9b57dbe69461f18b7b7c5d14d2de1e270b0b910bce20a7e3d3402893cccbee1f2b04558774c2fa61673067982b2c2b966a6f22b785be49b5d456f8ba287cdc19f27e8eb4b7c5d14a8de1ee10513910bce20a7e3d1279997dc3e561dd30b399e9bc19f21ea6bd37d31bc9b5e7e8eb537c5d142e9a5c6f240785714118a0ac53967571be2e8a16f92457531be2e9a48af2407551be80de49af221782f44132e1f970bab82b5caf5d506f85f382f5c885d406f858b82a3c111e160f048795ebaef5f6657068755ebe2e8a49af2a2b8a7cceb5e0b790ae282314158a16f9057c833e43ef20d1727e7536beebe67accbad7c5bc4c19e0d173a908568c13464557064b526be10020d090ba2827842bc26de7059357abe3d6e1e1f254d87c7aed5f0c010fff85904d56e15e6bd57d10142e895aaf868485dac765608eab957c3634c36d52af844682ed4885d42af8ba69603ce65d5cafa54d82dfad95f4a9b05ff532be953616feba57ded1c2efd54afa54d85dfac95f4a9b06c7512be111e160f04879ecbad15f1e6506ca522be176a57b2b857d41dc2e4d50af9e858298ac15f0a6304b982dcc106616332bab9d824d7ce1deb1a8551cbe110e2f00bd97c5bc4b05e088d05da990bae65f0801068482eb414c6174d3d3b99554ab2e71573dcb995dc972e15a33b049d03c622e1f6b04198774c2fa608f30655835ac3fd617ab04f9820ac3d5a52570b168344c2caa1dbd06c49bf3c19ea08ed28fc82ac4181a0d8105749483ac85f0a8f2217c5d1415f2760eac17c5d14919e15c50ee282314158a0af9067c87de49f9d6fcfadc782eb29f9f0801068482234b79e0c6105da9fa8ab79f77a304c78343c181e71cf17808341c2e0e08870f0d85c6c15361e5b066d8326c756241fd04c69073c2e1d71cfa0e785c3c131a2182a0e7c5d34176a68053882893cc3e5608ab0ee985f4c2ce60cf305658572ce59f0801068495aacc99e085529f98360450861e111720936cac99f0d092b55931cc3c223e2526d95233e111a60ceb867c268cfa7a15a2b067c20041a120a630fff9283c176a65f73b079713c52e6288b2c42893cc10661f2b045587d2c17961e2b04358774c2fa6167505658572cac9e09a30f519a63c971e083d3d9e85c24159a7ef90f318584c10aa36051e4b5593e175a0a630ae182f0cfa7a1f6304768568c199a0bed0ff699f8412a95c4f8ba282eb42b521ec51744859cc3ce6097306b98774c2fa60833061982d2c13961fab0bb582fac2c560bcb0ad587b2c2cea4b8f2dc7c2f0c931e08eca5c7c2004175a0a630fff8268c3d46698f041e85e74fdf2160d042a8c0e4e6a2161310855a63eee7a0baca4c7c298c2b867d3d0fb1876f457457e8f8ba282eb43b52297314459621449e608330f95822ac17961e2b04358774c2fa616750b39833cc159615cb0bf592c3c10aa7ef90616823b4e11e7d3d2b9e5c23e2e8a0bad053187a8c2b4615c305f687fb43ec62ba3066685b143e8a1f5526d98bc4a961f0bad05319143c3d4615a30ae182f0c3ec608ed0666876f43fda0954a287c3424175a0a630fff9f4f4134617ed041e9ecf42f3a16130b06915845c81760faa3b8ba2498ed660f85319155c108667570fb15a83e5c722f00a507c5d34176a480ea907c5d143ffe7521060c87c641aba15d9067e5d03e175a1fcb0f9585dacbaee1eacac07d51dccaee7520a407c3424175a0a630fff997dcabee29731445893cc80ee1f2b04558774c2fa61673040d8572c14d66df73e9e85fb43f0660f704765b7de3d4615c305e1947daabef5ef70ba2597de2dd61deb0ee9858cc3e560b731744893caa3ef1745053187d8ce5ee5ef78ad487b145d12167304b98774c10661f2b0bb582fac2b567b76b97bc2004175a297314459621449e640770476820cc11560bed0ff682ecc185617d304fa8572c2fd66e0cb07bc7d8c1b3a179d05168c54410a61f7505de8979c6fca1f54bdbbc5d3496ee6d55055652dde175a0a630f518568c173a15c32471575de3d4615a305ce828349bea08ecb2bbc34242e8a0a630f55856ac3ba608330f9585dac13d61ead0b16828b41b121f63058287e0caa6e1ea2bd3bc3424e2ae174d3dcb9d824106608f3065587fac3d5a59091720531deedc2752137cb551de12e60b730419858cc2b5676092bab877acfa7950778ba2876a4baad40778ba6997d2ff6f17453bdb8203c19f20d8ebbdbc5d1415f208f90ed751ede1a121745053182134189a0b6705ab859dc1b3e0bbf0b3f82dfc3e1e3ca30457859bc11a609ad0f95832ac3ba608330ae992b5ac36f1fff0eff857e478aa6346b75bd2a6c3dfd4eb78ba28576495b956b78ba2952dc2b861f45255b56adea67a2902b55bd2a6c182d4ab7a2ab902dc2e8a54b722ab8570c3e8a6236b65bc26345c722f011f41552de2e8a0a6304469155c2b86760904198792c13d63174b05bc34143ec540b785319d4842fba0aa30f55856ac3b561dd30419830cc2b66088b063582fac13d61f0b0fb1858e4197208b92a9b93824531555378fa6944daca6f63473ca3514de11c223851fdc9d0242d9d4937a54d85ffae26f75473ca3544de10020bad05a587f2c3e560beb2a4287ab42e260a0d067a85bd42d820a1d0b2a85d92e46f08e11fdc97e5ac46f0d090ad1982c4ec12176b0fb5833ac10661dd30be9830cc2de60c4b0655827ac16161eab0ed98322c10166ae10b1c98f5c197208b939eb87da4108a17093628826c2e7af15d306059d75ac7af0bad0476823a4111a08b931428568aebaf0bad0f2e821741002658d0f8c87da415320d81059099542c3af) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f01049e8341c3e0e08870f0d8226c15361e7b0bfd8591c17f60c9b5e807c1062e8a08a351c0a220587022833283b82f652902290357c08263495467cded7c0c77745e02093d051e8341c2e0e1f0704438786c2e36089b054d8796c17b6093b0f3d85fec2c8e0cdb0b1d82fec1936098d3afe85cbb47032093444070e06176a0c3ec1c0c5d1417b235253030922846a060a4ad6c0d2a6c186dcd818bd687bb4926df581860085eb412d20d6905b4857ddb201c581aa3ba2604ea421eab05d58774c2c66087305199539b1303b1811d8a994f3630315d30fe9828cc3ba608330b1985dac13d60bab386777a063e560cab0ee9820cc3d5616eb04759af9cea4250aecb40c2d3d35022f14d340cd66c1b29c68185d687ffc11da28e3041e76a0616ea160ccd40c5d1415f2948114818593c159ed48104a7982bcd98a7f2d0f5585f743ba60b8b0bb58ea0ccaee08cd0fa692144b2ae44a50b82752063e2e6cb6ca40c574c3fa60a330ee9820cc2c66176b04f582eacea4270ced440d52bd7e02088ec440c228d7e02098f4f809bdbc161de081c04085d15be021726c040e7c04151ebf018ba2b7c0615f27dbecf80dfedd0c028f013edf8bc531e0399010eee9f6fc1a1e2f01049e8341c3e0e08870f0d8226c15361e7b0bfd8591c17f60c9b5e8085c3da60340b32a42820cc3e5608eb0ee985bacb7ddbd01847282634a7699d01860085eb4f17e99010434825a41ad20b6906938585c122e09b70edb825dc1aeed901b46b858db32030c010bd6bb8043b4a0c650532856dc2dde179f0fcfa0404dede1e9ec080c7ed4153e0d950f3d9fcfc1af5ee01eb008289c124e08670fb39f6fc2e4dd601c50082f443c2e08570faba1806fb7e0b16fd00c341c2e0e1e1b0b8d85e1c3d8e3401328062807440209970b5b82bbc103e7dbf0b0768807d8021f8d0bab879dc173e7dbf044767006195641e0f600d23fd280208af064f82edc18ae7dbf0407650061a120a63049791ffc109a164d0b3b87c3cc6c21f2b0455832acc72e1dd30be9820cc3d5615cb3b049d484175a0bc31f2d88d6c183a1e1d2c7f82554147d47ff84008342414c662ff0b4085f443fa21e010b808345c897e0a552c7f8255cab2e79ff303f823aaf3ff5bef3a9085f7417ba1eab04d5982143ba617d305a587f2c9dff0ccb0b1585d94142a74ff3e7f5ebfe10020bad37b78a22caa0a1e69328f58bfe101e17373edf5f3fe14c61ea304fa933fe2b863bc0ba7fc298c3f060ca30fb1828b4161958ff863a8890cf12948ff840082eb4d57e7e7f05d285e943f4a08650fb685e5c3c1e0c9f38bf85a7c511624f30f95822ac19561dd30be9820cc2dd615cb0ba282f64e1ea7d3f3c9f834142b461ea3058c9d8fae2ff0c7511219e254d67e099ebf3fd86fcacfe0c5705db9f6fc1a1d567f863a8890c10020bad3c4a911fc18d21e69050b831dc81665485041987cac151608eb0ee985bac9fdd447f85319fefc1a2e09572acb8590cec12607f8419832ac7d957fbfbedf82eb42e1e16432059908fca90a08330f9585c2c151615ab04758774c3d4616eb209f5f6fe2e8a0bd9341f9415c2ba61fd305198774c106616330f95827ac17567521311f586fe9d7e44bf37b782c3ce87e5056a75fc2004175a0c690534859a43cd20a172d1f5aafe175a167706cf87c3cc6c263970f95832ac3ba608330f559d82414862416a25fdbdbc2cad78bf84008342419020a8104f0857843d1240bfa6f382c9afe7f1e1b0b8d82b1c108e34010fda932c2ce7f1e7d0efe8832af67f53850bea56cfe2dfa08b4b59fc298ca90a1f2b0ee985bac83aa7d3f853187d8c2b863150a69fc2634aa7d753fb4b7858faaa7f0c75101282394f8a9793fb19e8298ab27f1745067c824ba927f174505bc857148cbd613f9a899518a827f1fc305e1858e411da081d27f75d8fe3f864488ab1fc298c2b4609a304218a60ab47f09010f8087edce47f288b2a829687ac47f5ce70ad1508feb10a083304759b0fe134645570ad15d0fe2ba61fd30ee9820cc3e5609732d705a0fe2ed635032cb25c0fe100263952bef8a40c990a1ed104e882264ccca0c98abefc34242ba61fd30ee9820cc3e56097327325cf7e2e8a5cdf05bc82294154a0bb50ed48577c191e0bd90f7c879bc111a0875356f82afc2e9a1dad0f95822ac155620a50ee985f4c186615d30ae5826cc520662e305aa5ab7e131a5aaf0fe18268c3bba67ab3e6fdb8f4d3115cdf8ba2876a4111a64deba6fc8e1447ce3d78b26fc5d14191e0af924708577cbabe1ddd17808341c2e0e08870f0d85c6c15361e5b066d8326c40e60bb511c28eac4b55e09a30fe1879bc83fa098d22af5757e176a67ab0ba282f6410ea418522afc2afc2e9a22890ed683594c72a1f2b0455882943ba617d30ae9859cc2b96290322b0912f28cbf17453a2f9497c2c6e08f90f9b5c97e9536089ea92fc5d14b8be26833e2fc23e4ef455c5f844692a6cef6e7f1eba2fc20041a121fff37cf85a043d020c8905448585c13ae1dd72fcf9fe7e95360836afcfc2ed4dedd6f9f8ba287ffcb73e0977063f972bc19f208aeadcfc2ed4180217450bd693c7ced5e6d1f204f9fc7c11f277a32b4f825a41ad20b690f138245c136e1db706bb823dc13ee15f7346b9a01410721fd92d5b9fcf2ad3f4c57249b9badcd4ae6caf254d9c414d00a08df066f830dc2efe089f304f876fc131a689f0b67821d4bf2e723735075a27e3fb20c2f2d5b9fccaa13f5ab72b555827e520656aaa04fc7ffcbd5d7f1f8fff85a3c2c6e64aea78fc20042e8a0bad067c98c7c3cd21627055b85bdc51165505328f58c7e2c5e092f04d79bdbaba3f4a9b046f5b47e3ffe0869067b92a6c3bed651f840082eb43ffe09810434831a414d216690b138249c3c2e16b70adb879dc2eee0cf70f7b824043e025a1f9279997dc81661f2b045585aac10661dd30be9858cc17661fb305458262c3e960bcb0f15821ac2ce61e0b05658572c1a964bef35f785cdc9fdf174505318590c3d4608b90ae1982dab7df) (ReplayFast.packedGroup 6 0x593f064faeb8484c6b9110eee8bc04f47a0d07058385c1c7a761e1b068d85c6c3cb608270f63bd445b0221f1520fe87ebda882a51104cf7d44611ca0c9504cf907f43f5ea5118fe19f0d4134630f318a86e446180217ad4e808890cb1fe099f3304be8052f82dfa13ede994042f0e1f8706238786c1a36089b0aed8581c2d0e094705638276c19f60a0705438791c178e0c7b61088339415ca0b150af6825042dfa26515490828941a4a1ff105f88335415868120e108c30042f5ad8110b0a878542bda0941043eac8841a6a17355208aea843f5e4e35365a69046144a0d250f7c82fc59c41b811dd7088e13b023593f064fb204444860d94e408c77745e027a3d068382c1c2e0e3d3b0f0d8346c2e361e7b041387b1c132a098d04cf9f0d4d6aa1dd30bb5938d42b4597e1860085eb5a3c20c650532859943f3eabe0edf0c298c185a559718886af86146a0a9f0ba285bc573c2a3e17af082be4121da3e18f698d004158e1e1b0f3d823ec180e0d9504ca87ff4131a309afaf0c5d15f3c21ddd0487add8417b294811481ac783f3c3421530046e7862e8a0c61048782f657e020af94a40bf58563c38cc1069774786ff6ee1e0c8f0eeb85c381e1e1da10825d565c20c617570a3b8414ce0d0f0ba2828d417b257dcc770eeb85adc2e6e10b9375b86470a0b177370d9554c15ede815960b75857e01bae1864d984fc1536472ef570c223ccaaa60af6f40bf3855101b2e1de708277dc1020d0f32aa982bdbd02fce18edab758379c30a6353b0877745e02093d051e8341c2e0e1e1b0b8d85e1c3d8eb7610447abd842ed61f6b04758774c2fa608330b3985bac2fd60cab77b087d8c13260a2d0ae19c6443d5a177d0efe823348179ef618fc19855b5ec309a30ad182f0c1886b2a0dbb0d9555aec3174505ec8a40cfe59a761ce80aed843b6a83610b936ed8716c2088f32aa982bdbd020a356eb062d864486613f5390828d5f402660978b082c5d06c365557eb0d82bdbd02dd61aacb85d1417b229033f969b31417ba17dd2c0787aac1356da61045687d343ba617d32cab85dac1996162b0f5182855b501f1618400830042f5a426351d099554c15ede816fd0994042f0e08470f0d85c6c158e0d5b5e30857b43bda0ce506ca8785412820d4106c09565db4c30d090ba282f6452067f2d36629603c135608ad046685f4c1b12248305799b144bf45bc61860085d14133a161535f38365410661e650572827ac12820d21108882f64520608093f969b3143c621eab04d58774c2fa61fcb0bb58332c2c560a152c079f3fc115a0b75065185833bf430c01056987b4c68020ac70b638786c1a3608fb060385e1c2df61e070f43bce842c2a16fd17d58365419aa0ae5549082503e74317ad0af69114419caa6810f0168e86180217ad6e508250415ca0d950b0a857b410fa91a104fe82cd5f342340105638786c11f60c070643ac883f3430c010b3199404592e72b115e187e1c18260821068d8224c4ce191a18f0185e1c3f0e0c470f0d8346c11361fdb061d85cec158e09db069d833ec140e0a87063d8d00564421735069aaaa8575437a053f318d0f42e220c34d550c24642fee1f110b749538365430bad6340823b43d5615ab0ee9820cc2ed609eb2df777286180217ad05c0878541b2a0ce50af685bf591423401056385b1c3c360d1b0bc385bec3c0e1e8717d5833555241c8a1b28085e1c3f0e08470f0d8346c2e360afb0b0385a1c158e0c5b0bed834ec1ab6a921108883354101217f704f49d21b2e4316510b0c82b634e430ca50552828941a4a503d060085eb54442fa013ede994042f0e1f870f0d8346c2bb60afb0b0385a1c128e0ac704ed833ec140e0a870f2382f1c3df20bf10ff8b388419ca0ae5058a857b4158609410b7eaa485d2430cd540906a48618020b090b3187cb550420cb505d085aa42bba0a530b9660486161208d5056a87a4c3f920b490528916439c430c01058485eb42cc60d950f0a85854128217230af6821f564421735059a834d43d5274bd05a4954c41825b221860087f54423608210f4e68886162e0a9732aa8590c3df216970ba282f6452065cc50fe18866c3d55b42185848598d3f821e4d04a68353411ce08d70571832fc13be08e564106a0862c2a5b3ee410c2635c0427b3f047d8786c2c362384f010d34fc5e020d070f0dbff0611f617fb0b23951533f83a7c10b938343c2e1e0b17462088f9cc27e2b1acbe0c2becbf6616fad3e0c3004161281c10eeea8f0417c2081106b38299c5e0208e506838786c11f61fd50f3e8229b47830c01058485d1417b2b2c14a408a40cafba2f01049e828f41a0e170704438786c2e360a9b0f2d82f6c1276163b0f638326ca8e2a1c104c6b870418620a310f8b92ef44a85e1c191c2b51034383094f339f82f3b038317451121b3b0414ce0bd95960ab304afb9cec1b09fb160418020b090bd6b4b0417c2081106b382394131a1e957d0085854e8ca15ed056987b4c10fa3e22d960c76d57e01d2c18ba2828d5f402ecc106ab9e25418c20bd94a40a3304152decc1e660ab30729022902e660dba15ae818cc1e520a5304a8ba27636060653061002752105ee87aac13561dab76a08774c2fa60c330bb58332c2c5617cb0f51828542cea660f05509f15b8183080105d69517411326c3f064c85dac3ed21dd306c087aac183208eceba0c20041802174505d685eb417b2426311c2a5204a8eeb94106ca87f943c2a161504a0857b41a821ded06c087cbd9482ed413a90823b4a8ba3d02f6a0c7aac13561dab0ee985f4c1866176b0b1585f2c3d4616753307828b42c19b9418400830042f5a0ae50672825042bda0d2104ce85bf41b028a4140a08b7ac129d81418fb4b2904aeae08330f2585cad1c82545d064c63906ea4217dd0f55826ac5db61dd30be985c643c660b4b0bb5877cc3d46527925cb9983b94831fc32b5b62906154a0a250692994042f0e1f870f0d8346c1876173b0bed834ec519609e90f4c8ae74129d8c41da208228da881b441a54db5106b1fe)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ddd049e828f45e020d07058385c1c3e0e1e1b068d85c6c113617870b238771c107609bb06a387b1c2d76703f0531876bc3c727a2305618a40c2ea215d305e987f4c3ba617d3041987cac17d60af304b9827adc3e21f6304c9828b488a21ead2ae19b82c3edde1f184a19855b43e31e27048b876dc3eee08f76f78d3dc5eb019ef1843b858ddeb0209d9041c87f64b56e4654eb78c2294194a0aa505128349555e21e27048b876dc3eee08f77ac06abc62e8a4caf375b9315c95365d1f56c08337d79e21f3f06c7bf3c617b2509ede78c5d15b1e21daf0f7c8d2543ede6a57178082f64f446290305e987f4c2fa6083304858282c8df9d8f1912198685f4026609328085e1c3f0e1e1b068d8576c128e0ac704ed833ec140e0a870f2382f1c180217ad0f7c820fd702279010ff882fc59c420ce5057282c542bda0ac304a085bf5d2429570d5b8c2eb414c61fff0451a6ac412da1f3d045e832f4157a0ce70b7385b5c3eee161f052f87efc3efe73df0f1f8323c91c2c570cab8c2bec2c0e16875490715c74762dab174b87e5c62cc616450609829f4b161e9718aef85d1575c20c7505ec9098d94e21ddd3d1e824f4147a2f011e9d8341c160e1f070f0d8346c113617870b238771c107609bb06a385aec155e1e3905618590d75621e6f2ae1879f42e9dca719121be8057f2266096fd0a5f04ca0217870fc38211c3c360d1b0b8d8581c2d0e0ac7062d8276c2fb60cfb05038356c155e0c010bd68590d20e23e3b3ec8a5ec412820ae506ca858542bda087d3d1585d3b20e30c010b42a01c52f620940c038c20041a827a050f3787f0c3d46176b0ee98574c2d160d81139d8c23b2f630c01058485eb417021e1506ca8844419ca08090af6827a410e216fd549082e242b920cd5129585d3b47630c010ba285eb4194a0aa5051287be43cde0aaf0b21b6ac42bbebae1063a8f4ec17b2bab10eee95e84ca02fa015fc885e1c3f0e1fc30f0d8346c3d4615db0b9d8251c158e09db067d8281c150e176b0675a90443ba60c33067282b942ba61e0b0405857b412822903305e85bf4519617cedd58dcb5c2b45dab1dc088577b356316f10400834243ffec4d1054087b8413c215e10ef08309c3c4e1da70fd385d9c15ce09e70b0082c043e120889205f826d5a9a2d931045282a94144a1ef905938269c2d4ede810b21a1b44ec12083306858792c2cd60d6b04f587fac1436208106538298c3f861ea30bb5833ac3ba60c330b4587aac101675214d989ee5c3ec608ad0ba2876d417b2f9d0cd98c5d142f5a0a630b318798c14261f4d1551b6f843d5a15bd0416877f41206178704238786c2e360947056387f1c1af60c1306a985c8c176a0bd90bae85b7418ce68af5be8764c618ce4ceb0ba28298c176a1db571188599c18861f835d709655c164e575733ab82f64f72e08330fb182dd4115a0d0b0f25835ac14369a310ee985dacb7de1ddd7d009465c4486dfa0cd18c5ecc2d1608cb051587aacddd675210bb890845f3a1e2318ba287ffc176a1db50593b7a04ab2e760905ec820cc1a161e4b0b35835ac3fd60a1b4368adf4550621f4d6c1885ef5d061d83185d682875d0632aa30b536a0c614c61f633dcb8570c145a0d750f5185dac19d61dd3061985ecc2d1608cb051587aac10166eeb3a90be7442ee1b7d18ba282eb414c6e6d15b6887a8c2ed61f6b06758774c2fa60c330bd982c2c2d1608cb051587aac3b6609f306458202cea42e1d10fb19ee5c145a17757ce885dc42c720b0d050a8257418ba1fad0f8c8214c3e8a6560fce8c5d14175a1fff104083614104a0853047e829743e32d051049c876e3c3a3174505d687ffc3e9a09f50f5883414554608250bde858749e7a33630f8c6db4614c615c305068c443cda30a635568933fc19e986d18fe5820ac3ba617d30f5587dac9811aad18ba282eb414c61ea30bb587dac3ba617d30bd98232c1456082b067a87d34115a1f633e9f9bbac142a0c5d2f9e85dc3a9a30c610ba282c9c17b253e6e268c2004175a1fff506882e9410ca1db705778317c3cbe59d504da82ed42d3e328959c868347daa2cf51134160346175a1f2b06558774c10661eab047591cf39ea36555305785d1417b229031e3382f74ea4217dd35f387aac10661dd30fc58792c13d6176b068485d1414c6580f046687d341b1259570fb187e143d4608250b2185c13daa391514a28ae5454aa2d551737082c3baaa31fb54bf0b9b842c1da551f37082a3b8aa316ef0f4f87ed56721b951860085eb412d20d6905b48349c122e09b706bb823ddb201915184ec8229410721f17049b8293c114ece510f27912bce2ae4e08e728c7d3d2ca2164f063a8213d2d019651863085fdccaaa60af6f409b3142b5608337e70a7003d4a317ad0b3187ffc2dda1eed0b818778c17c60be70ff387bdc16be0cff0aff924dc131e60af7a28829543f6ae450fa28c5cfca0de15b5215765146176a7afef228c5d142de2ef9106308263d65820bd9352aa5205fac21745596082f652902f390e828c5d1414c60b0b0b4585bac147272b30edc6fe46a2c60c00efc8de254131a3e44f7c8c5d14131e8881596082f65b72294813a908a40c3d561dd32a3b87cadbac2f390edc8c5d1565820bd94a40b5d845206f391c660856bb672308010ba282eb5de220c690534879a4124e1e170adb879dd9b220af9051b736462e8a0bb75d7088e1513221ddd051b82f643e320bf304058774c186616eb0675a4784b7de0c76c4c8c890ccc12fa014be09f6f4180217ad2131a478418eedfa1328085e1c3f0e0c470f0d8346c113615db061d85cec2c0e168704a382b1c13b617db069d833ec140e0a87063dad24415ca0ce5058a825042bda16fd54908335415aa09e9564887a642f321e36d648c59452e4216192a7085a6369230c010ba285eb41b2aa4110b0a878542bda0941043eac8841a6a17355d50822dc3f8617370b2187a8c2ed61f6b0ee985f4c2d160c8b0edc87d141171ef11840082eb52fc21da505d285e9410ca0867042b82e7c4df2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x174568548234c3bba2f01171c87be4125e1faf7f548a22ccbee563ec4b4c5d1418c21da95c0885d15a15208d30b4f924fc2e8a1e0f05ec929f33cd3c269040f859fc7bb28e69e8548228c131ae6694b34c31d523c1e6698ba2b42a411a60a3f249f9d37de4d2174568548234c6126088d45007c9a7a15208a317808b8e43df2309323db709a62e8a0bad0531b5ea43e0608830b8fa61a4167e1da90ba2b42a411a6493f685482ed4111a174568548234cb55e35cacc34c5d15a15208a304698239418eabae10ed4adea43bba093d051e87a3c15f20bd90b5185dac3ba615d3148182634eb0609aedbd4c890c9f41d7a9cad48295418ea8ba90ba2b4f25a15208a304698583cff6e1da90446ad08317531745685482be47bb217456854ad6a417b216f1044685d15a792d0a90469acb05290229034660878bb6b53d0a90451a47832b5308751eecbfaa533520b0f7cd4c5d15a15208d32fcf666a62e8ad0a9057c85d15a15208d3283b85d15a792d0a90469877bcf87af040ff54c2235a151bea9858485d142cc6d3c90fc687934129a0d4d0bb38239c2eae08d70f3b835dc3fde0b9f0fcf87efc10fe097f06bf82b8c197e1da90ba2b42a411a609df04c68223d395209b5063a82234ea7d9ca9e8548228d095208e552548786c2c360d0711c28bc04aa7da4a9e8548228dff8184a98ba2b42a411a652af0b1f662a62e8ad3c968548228c11a60a55063aad083a153174571e487ffda792f32904ff857fc2bce09d70aeb833dc15ee1e1f048f8797c12be0c7f053f87dfc11fe1ebf0eff836347bb26537395790b443d8e171b058d9291be653174553e49d2bc2e8ad3c92da387c7c3b7e17ff05bf82ffc106e16ff0f7f8237c113e0cdf061b820fc182e1df704c6876a592520aa50f528269468027a3d043a8abab9253b12930fe821d4731db1298ba287774a1c62f01049e828f447ce0bd9058385c1c5c720d1b0b8d82de4114a0a250f7c88a541a8e08270f6387dbd7452087542146e8a62e8a0bad053187ffc138a1f45068282414bf06290305e987f4c67ba17d3041982bcc3d16096b060d825cc13d61f6322299cd441ae23865041187e4410a669470fdc610a62d9ed8290b91a60a3b053655336e4660a61a1217450b31833143d0a09852fc1830bc520615d30fe98cf743ba60833050987cac12e60c132d59836241aa620cb0b66820b43cfa212504d669f27a79209b706bb823dc2bee0bf7053b9718c2f6e098d059e857e49ee26ce6e9e4c25d43e1ac3c8f1e4c789c3b524c56e1e4c5d143ffe9d4905a98234c198a09c505e285f143f8a76af368fbc424813e89c90b0b8245c136e1db704bb835dc3eee08f7057b827ddbde189c98fffb232523924caf0fbf64727b992f2c966c09fe7c95365caf2a579b2bcba3e67e3066f8a05c8e323ff906c785bac3ba66a5730fe8200515920c7514819918c13a21ddd064c93084ce418ac9b04f87cfbe5931fff04ff857fc13ae15d7048f8797c12be0c7f053fa4323b9931fff04daa932413fe15ff04eb8575c123e1e5f04af829fde191a4c9e6c09fe7c953654af56c09b2bcba3e725f066fa832391931fff375b823fbe1931fff5064831fd21931dff4984994db41934a9b2e578a05c65ba3ff90f75857ac2fa60c3304858582c1b1e083f1092987f4520660e30eee8bc04127a0a3d0b67832641a0e170721319ebf43cfa17690f0d85c6c3ede6391049d85eec2c761ef904429fc633a930d090ba28298d52920bf90bfc8569c3d2e0ab704778307c1a3e99490ed49eabdb29383810507665262e8a1da9204f6a5261a120a630fffa2924109a0c4d0526859dc12ee0d9f05df831fc2cfea6490ba2876a43d5a08ab065585f4c1066082b0475a1924115da6498ba2876a4b95d86498ba282eb419f216430f51833d42b461fed4068629262e8a1fff6c2482de43b8a82493e2f85a3b84930cf90f57609262f5a9c490f76934c4926d9c498ba2bd1241aee54af057c8223be893d4493fdb6d12614aab390ea24c228c13a64a9b04db823dc2f6e0b3d27b89955bb09317450ed4820041a121fff46c485a043d0217d10fe8820c42c2e0cd704eb8775c3c0217013fcfaf624add60a55068b876d4ab2e8b892df785dac3ed61dd30be98232c1456174b04159bbac115a41eb3dcb62e2617ba75210bee87aac13561dd30be982d2c3f96176b277f6f6261a2ede810ed6856b43e9a55973a0863626175a0a630fffba945c9120b6d0bb687c0c11060c83054182d8c3bce17e70beb827dc2e3e175f04bf82bfc10da166d04ff9b2bc6b96176b0fb5823ac3ba617d304198574c2ce608cb0515876cc2e96082b4d44bea2452061e8efd44c7a3c2e8a0bd92c4a66a26136a1e8f14818a16c176a08010ba285f7c3b6a0bd96bb08777539120a010bb29f28c63b59c898400834241b020a150b06822b42c5a16f5065883623c9131fff5784821a42c4e09270f0b85adc2b6e0b770bbb833dcda3e08a37044b0224c49240b2f044c3185be12c08984da82ed43f6e66ef59c877c27a6021ddd3377a28035e131fff55b89dabde21295090aeb82bdc123e1e5f04af829fc3efe08ff0effa8c24136a67e313418a40c2e8a6a5705ec9cbeb26131fff05c682f7b46131fff05ef857e51a1247a30b8385c6c3d8e42d105c69e51b1a130b8d389b8269455d642d0ca84e6424122e09b70edb835dc3eee08f75484a7bc33213725f2a57b242352131fb5588472426d4ae087558847c4263c4e4c56d884c5d15ade2a1f126579badc98ae4a9b2e8fab60419be0d8f6704bf3c43e7dce09b52b987f42e8abae105ecbe8248c7a22437d00914ddbf41fa099e9da9fc44486fa014be0994042f0e1f8706238786c1a36089b061d85a1c128e0ac7069d833ec140e1e4705e3831ec84c630ff229ba80242b4a16cf0600879f530120ce506ca8785440360940cc04c5eb42bda0ac3261e858542dfaf9710f4c825142eb233a2d004c3004161216633ec885b3c3cfa08853d1587c1418260d9505a4827f4165a0ae51d0285ad34fe3) (ReplayFast.packedGroup 5 0x8d3466087abb2f3316635f54bee6410261ee77acc7ee67a7928b1979ccbd664172e17ef04f788cb5af51f3998584a2c6412920a6761cc896d53151c3998ba2b42a411a670af0f33776662cc61fff05f185f8c3fce15ff7accc30042f5a16f142cc835a49ee261d70b1b616662cc6bf197f4c8778d83320a550fef831d42e8ad0a90469a2c64131e0af90446b91438333d0a96cf485cfbfd3317ad0b31b42a5653216bd177abda65b3d2093efb4cc29543bbe174569e4b42a411a68b1919f582a3c3bba0af90446ac60417b2b2c11481a33042d5db299c64cb42a58532088d3bd782b7b8533174569e4b42a411a68b19628c830fc111ac38134b7632662e8ad3c96854a2c657132c5190b8782be5fd52737d4c546e2669df2174568548343c15f2174568548234dc13209b57f549f6fbc133174568548228c11a6088d5a246fc663dae1fd7058b85d15a1520af9052ba6c6414aa0c7532d185d15a792d0a904518234d16322ba553e066c662e8ad0a9046994abc3cad8b198bd687ffc3b4a09ed0fd387e5c2b6e0cef0bcf8297c2cbe095f0baf87d7c7bb26d1b048785d15a15208a30469bfaa4a0eec550e28cc34242e8a0a634f0c82fe42ff215a70f4b82adc11de0c1f068fb84643b52c118f08cc5d14880ad0a8e08cf42a4111a174568548234db2919e198b788263587d209d90b5287a94114a0c39041c87f6541d287e90f1b8353c3e4e174505d6b42a588320b6d0eeb87a3c105e1da9057cb086547d20b3ee10cc5d15a15208d305daab06569d2683f1ae56b0662e8ad0a9046983184fe661eb30419823ac111a35cae20cc2004175ad0190bd28219410ea41b50ba2b42a411a62f09137c8cd63a03317456854bffa41a2e1da9057ca6ba3ffd308750ba2b42a411a68fe9322a9ecbc161d8fe98ba2b42a415f2174568548234cc8aa48cf0f2761fa62e8a0bad0531b42a411a6096d06b6822f4197a176306738335ce7be1e3f51f4c31d4c8a9c3e985d6a77a41ada0ce7066bb3da33bd33dd946f482d9c2cfe8e68c6f4c2005a15208a34374a67a419020a810ef3a59a5a15216676cf4c2235f35199e9840082eb5d6d209810634829a42cd21e690b7b824043e020a370ba2b42a415f208750ba2b42a4114608d35b74822359b21b6e98fdb82ed42e8ad0a9046982234e47d86e9840085a043d021dd77fb466ba63ffed3c9685482f44144e161704cb87e5c2eae0ad704eb82f5c12ae0d174074827642d4a1ea50452830e41072088d6a746d3a65c722ca4ea74fe6a42caeb8e904da8315c131aa0e9322a6e3a62e8ad0a904698315c18ea098d5074b7e4418c256e704e8830449b29a0e9978088f9c5c7180e9862bbfda7a152088d77b4be6a42cadef69e8548228d2cd1cf698ba282eb414c6d0a904518234dd6d2096d045e832f42ec6161f39efa59a43c7deb69cf3482bbc1b3e0d5f44b48f7642e8ad0a904518234c131a9d69052a831d4111aef10ceb4c5d15a15208d30b4f924fc176a95690446bb0032ad3))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd3c94aac877e4174e0d970f5b87fbc143e1e1f058f82fbd1632c5190f77655662e8a1fff6854a656413fe0c7f0fbfb092504b19959e9e4afaa582b21f3d0b7385b5c3eee161f067f82afd88b215dee0acf4f25ecb217030bf385f5c13ee171f057f826fd88b217defb2cf4f25b4b21f670fab825dc103e17bf0f3f822fd88b21edeed2cc5d15a1528a59412c82be42c1d8a598ba2b42a504b21dc5057c85c9c164e0d177acc609667bb21fff69e4a6ba508b21ee106138789c3b4e176705738279c17ce09670633b116716329e18c22cc7ffdbb32c8590693826dc1aeef599057b721672f321fff0b4787ffc2de2a0597cd4834fb40b3174568548234c14aa0bd95960a5204520617450fffb4f25a152) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd3c943ac821a4124e1e17055b85adc3cee1777067b87bdc18eec45905db61d663ffed3c951ac8219c10ae1db7047782bbc173e0c5f0f2f82d7c133ec459064f68d663ffe) (ReplayFast.packedGroup 0 0x6854822343ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 22 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| pos 84 ||| pos 90 ||| neg 96 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| pos 84 ||| pos 90 ||| neg 96 ||| neg 103 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| pos 84 ||| pos 90 ||| neg 96 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b22 : f 22 = false) (b36 : f 36 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b76 : f 76 = true) (b84 : f 84 = false) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 72, 87, 97, 153, 168, 180, 193, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 76 ||| pos 84 ||| pos 90 ||| neg 96 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 44 ||| 2 ^ 72 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 153 ||| 2 ^ 168 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h44, h72, h87, h97, h153, h168, h180, h193, h207, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L1Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b36 b43 b48 b76 b84 b90 b96 b103 b107


namespace Packed32Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 96) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 96)) (b96 : f 96 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [192] := by
    by_contra hno
    have : (pos 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 192).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 192/2=96 by decide, show 192%2=0 by decide] at ek; simp [b96] at ek

end Packed32Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L2Proof : Packed32Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L2Data.link m sz extraU0 extraU1)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b96


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main Packed32Bank.L0Proof Packed32Bank.L1Proof) Packed32Bank.L2Proof)
