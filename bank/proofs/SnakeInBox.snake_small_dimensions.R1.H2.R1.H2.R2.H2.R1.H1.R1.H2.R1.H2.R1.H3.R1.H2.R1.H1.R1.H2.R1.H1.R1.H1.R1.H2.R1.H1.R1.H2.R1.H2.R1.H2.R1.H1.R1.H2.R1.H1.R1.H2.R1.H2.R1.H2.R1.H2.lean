import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  (∀ z ∈ ([(56,false,true),(45,true,false),(4,false,false),(55,true,false),(32,false,false),(31,true,true),(27,false,false),(47,true,true),(8,false,false),(51,false,false),(15,false,false),(31,false,true),(3,false,false),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(56,false,false),(45,true,false),(4,false,false),(55,true,false),(32,false,false),(31,true,true),(27,false,false),(47,true,true),(8,false,false),(51,false,false),(15,false,false),(31,false,true),(3,false,false),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (56 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (∀ z ∈ ([(44,false,true),(56,false,false),(45,true,false),(4,false,false),(55,true,false),(32,false,false),(31,true,true),(27,false,false),(47,true,true),(8,false,false),(51,false,false),(15,false,false),(31,false,true),(3,false,false),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(44,false,false),(56,false,false),(45,true,false),(4,false,false),(55,true,false),(32,false,false),(31,true,true),(27,false,false),(47,true,true),(8,false,false),(51,false,false),(15,false,false),(31,false,true),(3,false,false),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R0.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (44 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 2348867587))) (.fork (leaf 4496384003) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923)))))) (.fork (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 40134925950983))) (.fork (leaf 40134925950981) (.fork (leaf 14844279480323) (leaf 41233498071043)))) (.fork (.fork (leaf 1155085) (.fork (leaf 24740957888517) (leaf 42333143932933))) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 119691183188135269071143044) (leaf 1171471))) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 45631544647683) (leaf 1220629))) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46731190509573)))))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 47832446984199))))) (.fork (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 1253401))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 2080595979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52231030431771)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 99517145063557) (.fork (leaf 126945623549545180858433668) (leaf 126945623585576176900653188))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 100616656707719) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 90673421238059478307651620)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 91277957943850287122137102) (leaf 131403384971407)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 132504104607919))) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 1482805))) (.fork (leaf 33538661720085) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593222676))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915996881045) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104703966975552176150) (leaf 105015642841239))) (.fork (leaf 105015642742935) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 35737953558569) (leaf 66524816023607))) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 66524816023593)))) (.fork (.fork (leaf 1531963) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 17248559295))) (.fork (leaf 17248559293) (.fork (leaf 1109271653573455062324326301856) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 97926681079912863791333380))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 112713432342661)))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 56630687948871) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))) (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 118211393151111)))) (.fork (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 57729796874311))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 1679437))) (.fork (leaf 59928820162629) (.fork (leaf 59928820162573) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939107644646129676))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 130305886871693))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 131405532717255)))) (.fork (.fork (leaf 131406606491851) (.fork (leaf 131405532717199) (leaf 131405532684431))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 53331750412365) (leaf 53331750412361))) (.fork (leaf 53331750395977) (.fork (leaf 101553901283135817486237712) (leaf 132505178595533)))) (.fork (.fork (leaf 132505178595529) (.fork (leaf 132505178595473) (leaf 132505178579145))) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 102158438020455122562727954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 1744981) (leaf 64327135158341))) (.fork (leaf 64327135158293) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974726248130400518164))) (.fork (leaf 121510599237829) (.fork (leaf 121510599237781) (leaf 119311307415701))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684))) (.fork (leaf 1761367) (.fork (leaf 65427317907539) (leaf 52232641470487)))) (.fork (.fork (leaf 65427317907527) (.fork (leaf 103367511432038939215151174) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 142057860602720521998090390) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 66526963769431) (.fork (leaf 66526963769429) (leaf 66526963769417))) (.fork (leaf 119311441764505) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (leaf 142662397308512430458568904) (.fork (leaf 67626341195803) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 121510330736797) (leaf 143871470702081848601378972))) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 122609976598687)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 144476007398866557538582686) (leaf 1843297)) (.fork (leaf 53332689952801) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024035)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (leaf 16309330147) (.fork (leaf 16309346531) (leaf 16309379299)))))) (.fork (.fork (.fork (.fork (leaf 16309313699) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 130307497681061) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 1925227) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291503))) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 132507191861423)))) (.fork (.fork (leaf 141303419363565) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))))) (.fork (.fork (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 2039929) (leaf 66528440393833)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8523833459))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599027) (leaf 17114816755))) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 68727732084845))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578693311) (leaf 2105473)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4227353))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4292893) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4292907)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4292909) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4292929)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4227409) (leaf 4292945))) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))) (.fork (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227433)))) (.fork (.fork (leaf 4276585) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4227445) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4563499))) (.fork (leaf 4407687) (.fork (leaf 4424077) (leaf 4424081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4473271) (.fork (leaf 4440509) (leaf 4407743))) (.fork (leaf 4424129) (.fork (leaf 4522433) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4424137))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4407759)) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4473305)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4424177) (leaf 4489713))))) (.fork (.fork (.fork (leaf 4555249) (.fork (leaf 4424185) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 1335307)))) (.fork (.fork (leaf 1531915) (.fork (leaf 14227767307) (leaf 14362001419))) (.fork (leaf 1794059) (.fork (leaf 1925131) (leaf 16107044875)))))) (.fork (.fork (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 16643981323))) (.fork (leaf 1335315) (.fork (leaf 1531923) (leaf 14227767315)))) (.fork (.fork (leaf 14362001427) (.fork (leaf 1794067) (leaf 1925139))) (.fork (leaf 16107044883) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 16643981331) (.fork (leaf 11274616867) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1335363)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13691543628) (leaf 1335387))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 12550733864)))) (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 16308830248))) (.fork (leaf 16308863020) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 12550832180) (.fork (leaf 14698315828) (leaf 16308928564))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 13423304776)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 14228611156) (leaf 14362828886))) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 16107659376) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16644530296) (leaf 1925187)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 116561655005256))) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 131954818023496))))) (.fork (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 14698578004) (leaf 16309190740)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 16309207126) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1990747))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990875) (leaf 16644792440)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16644923512) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 16644989048) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37934023614467) (.fork (leaf 108311358775427) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 109411004637315)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40133852209157) (leaf 79791760605869320014209030))) (.fork (leaf 79791760605869320014209028) (.fork (leaf 96216999387271) (leaf 15944596496389)))))) (.fork (.fork (.fork (.fork (leaf 29139004465157) (.fork (leaf 83418980840614172431630340) (leaf 47830836387863))) (.fork (leaf 47830433718279) (.fork (leaf 84022336846697872777953286) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 14698143899) (leaf 14698373275))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274414891845003001860) (leaf 125905692598437))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 30239724216359)))) (.fork (.fork (leaf 56628540137479) (.fork (leaf 127005338443943) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 89464347826477860678582308) (leaf 90068884532266470469812234))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651596)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 91276186993368266130636814) (leaf 106114751783081)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467618452) (leaf 34638307680295))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 66524816023577) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 35738356211743) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362575921) (.fork (leaf 4362543153) (leaf 54430859288579)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 97926681115941660810297348))) (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 127007486189767) (.fork (leaf 127008023060679) (leaf 127007083520135))) (.fork (leaf 127008023109831) (.fork (leaf 44535120453641) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 130305886822541) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 46734814781461) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 52232641470535) (leaf 65426781003847))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 53332287348821) (leaf 53332287348809))) (.fork (leaf 53332287348761) (.fork (leaf 53332287332425) (leaf 1794139)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 53332287299617) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 108203214782563847118569510) (leaf 135805726941411))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 68726792429613) (leaf 132507057823949))) (.fork (leaf 132507057823917) (.fork (leaf 69826438291535) (leaf 69826438094895)))))) (.fork (.fork (.fork (.fork (leaf 110621361578709332567638062) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 68727329300533) (.fork (leaf 112434676557187077582389300) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))) (.fork (leaf 2023543) (.fork (leaf 69826975162455) (leaf 113039213253971786519593014))))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 8255332459) (leaf 16980599003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114816731) (leaf 16846119099)) (.fork (leaf 139105067245805) (.fork (leaf 4243715) (leaf 4227337)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4243725) (leaf 4227349))) (.fork (leaf 4210967) (.fork (leaf 4276503) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4210975) (.fork (leaf 4276517) (leaf 4210987))) (.fork (leaf 4243757) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4260161) (leaf 4358465))) (.fork (leaf 4276549) (.fork (leaf 4260169) (leaf 4342113)))))) (.fork (.fork (.fork (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4292975))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4538755)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4489661) (leaf 4489663))) (.fork (leaf 4489665) (.fork (leaf 4456905) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4489677) (.fork (leaf 4456911) (leaf 4424149))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4456945) (leaf 4440565))) (.fork (leaf 4407799) (.fork (leaf 4456953) (leaf 548875))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745491) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 109962437656616)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 12550766636) (leaf 14698250284))) (.fork (leaf 12550783022) (.fork (leaf 14698266670) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 14698332214) (.fork (leaf 548923) (leaf 1531971))) (.fork (leaf 1794107) (.fork (leaf 1925307) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 876611) (leaf 16643981379))) (.fork (leaf 14698512460) (.fork (leaf 1925339) (leaf 16107921520)))))) (.fork (.fork (.fork (.fork (leaf 1794163) (.fork (leaf 16643981403) (leaf 16643981427))) (.fork (leaf 37716295688) (.fork (leaf 38387613732) (leaf 39327498320)))) (.fork (.fork (leaf 39730249820) (.fork (leaf 39864483934) (leaf 39998783592))) (.fork (leaf 40401535092) (.fork (leaf 40535769206) (leaf 4964915))))) (.fork (.fork (.fork (leaf 5046879) (.fork (leaf 5128809) (leaf 5210739))) (.fork (leaf 5292669) (.fork (leaf 44162933309) (leaf 5472915)))) (.fork (.fork (leaf 5554845) (.fork (leaf 5636775) (leaf 5718705))) (.fork (leaf 5800635) (.fork (leaf 5882565) (leaf 48995361355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6062811) (leaf 6144741)) (.fork (leaf 51143107153) (.fork (leaf 51948511827) (leaf 6423303)))) (.fork (.fork (leaf 6349397) (.fork (leaf 6505233) (leaf 6587163))) (.fork (leaf 6669093) (.fork (leaf 6595163) (leaf 6677085))))) (.fork (.fork (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 10939834499) (leaf 10939850883)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37935634358277) (leaf 78582687194285503361908741))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 79187223900077411688054791) (leaf 40134926082057)))))) (.fork (.fork (.fork (.fork (leaf 79791760533807327459983364) (.fork (leaf 23641312026627) (leaf 42334217674757))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 25840603750407)))) (.fork (.fork (leaf 81605370723245044590043146) (.fork (leaf 96217938927759) (leaf 113811198828687))) (.fork (leaf 97316511015053) (.fork (leaf 120900256527653245146988680) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 30238650327047) (leaf 47830836371463)))) (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 12550643867) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 33537051025429) (.fork (leaf 52228882915343) (leaf 105014032031887))) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 55528894341157))) (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))))) (.fork (.fork (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637))) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576177102004386) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059360903) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160291364786691915910) (leaf 22542605918217))) (.fork (leaf 57727112241189) (.fork (leaf 26940786663433) (leaf 31338833174537)))) (.fork (.fork (leaf 57727112241161) (.fork (leaf 57728185999369) (leaf 89464347826474012186542088))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (.fork (leaf 1400875) (leaf 33538124898341))) (.fork (leaf 59926403915789) (.fork (leaf 90673421184014633310388236) (leaf 103915460059301)))) (.fork (.fork (leaf 130303739125925) (.fork (leaf 130304812884109) (leaf 129363770354696766184784012))) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 34637770711055))))) (.fork (.fork (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))) (.fork (leaf 132504104607917) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))))) (.fork (.fork (.fork (.fork (leaf 64325524299827) (.fork (leaf 64324987412517) (leaf 64325524299813))) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 134702322573477) (leaf 134702322573461))) (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 1499191))))) (.fork (.fork (.fork (leaf 65425170161715) (.fork (leaf 65424633258023) (leaf 65425170161703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 100617327796375) (.fork (leaf 135801968418967) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 35737953558581) (leaf 35737953443865)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 140200686117047))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 12953575601) (.fork (leaf 12953559217) (leaf 17248559281))) (.fork (leaf 46734412128261) (.fork (leaf 55531042021381) (leaf 125907840311429)))) (.fork (.fork (leaf 56630687883271) (.fork (leaf 98531217785703672605851654) (leaf 127007486173319))) (.fork (leaf 44535120453701) (.fork (leaf 57729796874309) (leaf 44535120437257)))))) (.fork (.fork (.fork (.fork (leaf 57729796874249) (.fork (leaf 99135754491495030974873608) (leaf 137826103698209809360273604))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 138430640403998419151503498) (leaf 121509793849485)))) (.fork (.fork (leaf 121509793800333) (.fork (leaf 122609439694991) (leaf 122609439662223))) (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177))))) (.fork (.fork (.fork (leaf 114912724066449) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 134704470204565) (leaf 135804250415303)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 136903762043081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 67626072694811)) (.fork (leaf 139103053717709) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470702081848601379020) (.fork (leaf 140202699579599) (leaf 140202699514015))) (.fork (leaf 70925010280529) (.fork (leaf 6913024067) (leaf 7718396003))))) (.fork (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 6644326435))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 15504007331) (leaf 15772442787))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 146289027247455171178430628) (leaf 65428391780451)))))) (.fork (.fork (.fork (.fork (leaf 131407143526599) (.fork (leaf 146893563953245979992965286) (leaf 108807751488355205487820872))) (.fork (leaf 108807751488355205487820840) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 59930162339885) (leaf 110016824881924623630630988))))) (.fork (.fork (.fork (leaf 110016382146554406048989228) (.fork (leaf 110016824881924623630434348) (leaf 139104396091621))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 139104127590605)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732))) (.fork (leaf 140203907735783) (.fork (leaf 140203907735759) (leaf 140203907735727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 149916247450678124873580752)))) (.fork (.fork (leaf 149916247450678124873580720) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 151125025714356761367576756) (leaf 65427854778423)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 66528440393817)))))) (.fork (.fork (.fork (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 113643749955258445950943288))) (.fork (leaf 136905775554777) (.fork (leaf 8389615675) (leaf 8523833451)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816747))) (.fork (leaf 17114816699) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 141304224768221) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))))))) (.fork (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 141304358985975)))) (.fork (.fork (leaf 141304358985967) (.fork (leaf 141304358985951) (leaf 140204578889967))) (.fork (leaf 140204578889919) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (leaf 4309251) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4276485) (.fork (leaf 4210951) (leaf 4260103))) (.fork (leaf 4292877) (.fork (leaf 4292879) (leaf 4260119)))))) (.fork (.fork (.fork (.fork (leaf 4325657) (.fork (leaf 4260127) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4309291)))) (.fork (.fork (leaf 4292911) (.fork (leaf 4260151) (leaf 4260159))) (.fork (leaf 4292927) (.fork (leaf 4292939) (leaf 4292941))))) (.fork (.fork (.fork (leaf 4260177) (.fork (leaf 4292959) (leaf 4227429))) (.fork (leaf 4243813) (.fork (leaf 4260199) (leaf 4260207)))) (.fork (.fork (leaf 4276597) (.fork (leaf 4260215) (leaf 4292991))) (.fork (leaf 4424069) (.fork (leaf 4440461) (leaf 4489613))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4522389) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4555181) (.fork (leaf 4407731) (leaf 4522419))) (.fork (leaf 4473269) (.fork (leaf 4424125) (leaf 4456897)))) (.fork (.fork (leaf 4473285) (.fork (leaf 4506053) (leaf 4407755))) (.fork (leaf 4538829) (.fork (leaf 4489679) (leaf 4407763)))))) (.fork (.fork (.fork (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4456927))) (.fork (leaf 4489695) (.fork (leaf 4506083) (leaf 4440549)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4489709))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4424181) (.fork (leaf 4456951) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11543085067)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627)))) (.fork (.fork (leaf 483339) (.fork (leaf 13422362635) (leaf 13690830859))) (.fork (leaf 745483) (.fork (leaf 876555) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11543085075) (.fork (leaf 11677319187) (leaf 12080021523))) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 548883)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13690830867) (leaf 876563))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))))) (.fork (.fork (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1925283))))) (.fork (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16644333688))) (.fork (leaf 11274772520) (.fork (leaf 11274838056) (leaf 116559507521576)))) (.fork (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 11275165736))) (.fork (leaf 11275231272) (.fork (leaf 136350717116456) (leaf 95669054717996)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543207980) (leaf 11543273516)) (.fork (leaf 109962706092076) (.fork (leaf 11543470124) (leaf 11543601196)))) (.fork (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732))) (.fork (leaf 136350985551916) (.fork (leaf 11677425710) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 112161863598126) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 131953073193006) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 116560312827956))) (.fork (leaf 117659824472116) (.fork (leaf 12080341044) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12214362166)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (leaf 12214558774) (.fork (leaf 12214689846) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 131953610063926) (.fork (leaf 13422362683) (leaf 13690830907))) (.fork (leaf 14227767355) (.fork (leaf 14362001467) (leaf 876603)))) (.fork (.fork (leaf 16107044923) (.fork (leaf 942139) (leaf 16643981371))) (.fork (leaf 13422362691) (.fork (leaf 13690830915) (leaf 14227767363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044931) (.fork (leaf 13422518344) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 116561923440716)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 131955086458956) (.fork (leaf 136353133035596) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 14227824724) (.fork (leaf 14227955796) (leaf 15772319828))) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 136353669906516)))) (.fork (.fork (leaf 14362042454) (.fork (leaf 15772336214) (leaf 131955757547606))) (.fork (leaf 14362239062) (.fork (leaf 136353804124246) (leaf 16107044955)))))) (.fork (.fork (.fork (.fork (leaf 942171) (.fork (leaf 16643981419) (leaf 136355548954736))) (.fork (leaf 38790381618) (.fork (leaf 39058980934) (leaf 39193231434)))) (.fork (.fork (leaf 39595999320) (.fork (leaf 5374599) (leaf 5456529))) (.fork (leaf 5538459) (.fork (leaf 46176444995) (leaf 46310679107))))) (.fork (.fork (.fork (leaf 5735091) (.fork (leaf 47787254343) (leaf 48324190793))) (.fork (leaf 48592659017) (.fork (leaf 49129595467) (leaf 6013653)))) (.fork (.fork (leaf 6079197) (.fork (leaf 6095583) (leaf 6161127))) (.fork (leaf 6103631) (.fork (leaf 51277341265) (leaf 6341373))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 5 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 15 (by decide)), ⟨(sz.holeEC 16 (by decide)), (sz.holeEC 17 (by decide))⟩⟩, ⟨(sz.holeEC 20 (by decide)), ⟨(sz.holeEC 21 (by decide)), (sz.scInitC)⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 1 0 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩, ⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scIncC 5 1 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 1 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 9 1 (by decide))⟩⟩, ⟨(sz.scPropC 10 1 (by decide)), ⟨(sz.scPropC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 13 2 (by decide)), (sz.scPropC 14 2 (by decide))⟩, ⟨(sz.scIncC 15 3 (by decide)), ⟨(sz.scIncC 16 4 (by decide)), (sz.scPropC 17 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scCapC 17 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scPropC 19 4 (by decide))⟩⟩, ⟨(sz.scPropC 20 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 23, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.holeEC 8 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 14 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩, ⟨(sz.scPropC 7 0 (by decide)), ⟨(sz.scIncC 8 1 (by decide)), (sz.scIncC 8 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scIncC 10 3 (by decide)), (sz.scIncC 11 2 (by decide))⟩⟩, ⟨(sz.scIncC 11 4 (by decide)), ⟨(sz.scIncC 12 3 (by decide)), (sz.scPropC 12 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 13 3 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scPropC 14 3 (by decide))⟩⟩, ⟨(sz.scCapC 14 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x38101814340a0a0402050e02c1808080a080500020ffc83fe703fc0dfc82fe407f03bf20df9817e067e413f201f81ef9077cf037c0d7c82be405f039f20cf9813e063e411f200f81f7907bce07781b7905bc80de075e41af302bc0cbc825e402f03cf20e79f033c0d3c829e404f038f20c79811e061e410f200781fb907dce07b81bb905dc80ee076e41b7302dc0cdc826e403703d720eb9e06b81ab9055c80ae072e41973025c0c5c822e401703e720f39c0e7036720b39019c0e9c834e605381939049c804e078e41c73f031c0d1c828e4047038720c39810e020e400721fd80fd903ece1bd80bd901ec8776037640bb30cec04ec807643db01db206d9e1ad80ad9016c87360336409b30c6c046c803643eb01eb20759c36b016b203590eac06ac815661958095900ac8796039640cb3e1a580a59012c87160316408b3042c002c87e641f300f321b99c173007321d9906cc02cc86666099801990f4c83a601a643533c153005321c99064c024c86266089800990f8c83c601c64363382c600c643a320d1805190c8cc123002321e19070c030cfe1a180a19010c8706030640833040c000c87fa41fd00fd21be9c17d007d21de906f402f4867a609e801e90f7483ba01ba435d3c15d005d21ce906740274863a608e800e90fb483da01da436d382da00da43ad20d6805690cb4c12d002d21e6907340334869a7c14d004d21c6906340234821a600681fa907d481ea06ea4175380ea076a41b5205a819a904d4c03503d520ea903540d5482aa780aa072a4195204a818a90454c01503e520f2903940d9482ca701940e94834a40a5032520929804a078a41c5206281a290514fc045038520c2902140414800a61fc80fc903e486f202f2407938772037240b9219c809c900e4c3d901d9206c90d64056480b27873203324099218c808c90064c3e901e9207490da405a480d270ea406a4815243290129201498792039240c921a480a490124f8712031240892084800490fc4c1f100f121b8905c401c48762706c402c486624131003121e8983a201a2435120a8802890e44f0644024486224111001121f0983c201c2436120b0803090e84e0d0805090c848242004243c13070403048682414100413fc3810181204090404000487fc60ff007f10df882fc00fc43be3837c017c433e209f001f10f78c1de00de21af105780178873c7833c013c431e208f000f10fb8c1ee00ee21b7105b801b8875c706b802b8865c412e002e21e71839c019c434e20a7002710e38f831c011c430e2087000710fd8c1f600f621bb105d801d8876c706d802d8866c4136003621eb183ac01ac435620ab002b10e58f06580258862c4116001621f3183cc01cc436620b3003310e98e0d3005310c98824c004c43c6307180318868c4146004621c31f830c010c4106200301fd107e8c0fa037a20bd101e80ee88374702e80ce88274403a03da20ed181b406b4415a202d01cd10668f02680c688234401a03ea20f5181d406d4416a203501d5106a8e0550195104a88054079441ca303280d288294404a038a20c51f02280428801443f201f22079186e402e4407221d900d9102c8e1990099100c887a403a440d230d48054880a44392019220491e18900891004887c403c440e230d88058880c443a201a220511c3220122201110f080708818461a100a110108870403047f02080408800443fc01fc207e186f802f8407c21de00de102f0e19e009e100f087b803b840dc30d70057080b8439c019c204e1e18e008e1007087d803d840ec30db005b080d843ac01ac20561c32c012c201610f300730819861a600a61013087180318408c3e086000610fd083e801e84374305d001d0876841b400b4219a1c134003421ea10750035086a860aa002a10e508328012843143c114001421f210790039086c860b2003210e9083480148432438248004843c420e2006210d10c144004421c210610021082087e00201fc107e081f006f04178301e00ee0837040b80338209c1c03803d820ec103600d6082b0602c01cc106608130063041183c01803e820f4103a00da082d0603401d4106a081500650412838050079041c8206401a410520c048038820c410220042080107c3f001f0207810dc005c080e061d800d8102c0866002604030387a003a040d021a800a810140c3900190204810c4004408020787c003c040e021b000b010180c3a001a0205010c800480804070f00070081804340014020201870003004080208000001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf3302998150c160e0487059582aac080e19248a0ac2a6c33ca0eab029983d1c1de51be58581811643ff2046308d44679614160b1b054d82cac1d560ac707a383c2c17660af28872c2cd415e91f65870882e4408811b6582da8297408051d658ed4855960a120a1702c4815441c620b110264866c416cd146588f4810da30cb0bad028144196094e056705a845e960a06040307de83eb23b4b0b0305058741414b2045907d482fa42c4a0b2b02038391c2f320af307798150c0a6604870555864960b8e112587858132c0805162582008180416060a0b029582bec17f60b0705c08150c1c420aa1025083fa4143204d3056983b4c16de0b5f057f82c2c0bfe1799020f83c7c0aba054705a383d1c1f720465079582aac1d560fdb07bd8141c1676041d0c4282cfc16aa0af5055683e4c14a204b90f4c8175c1c220ea7055381102310b0e0902818100c2a720ead058483df23a0b0b03058d82a6c16560eab058383d1c2f3205428e02c3ccc08d21805877986b6414b11ff982008296408b20fa90efcc1464170115f987d1813d233f30b2b055582c1c09360b4702a18116429f304630579463e6080605430fbcc7ba4080d17798581841e416560b6b072385e640a860487074382aac175614788e3cc3a94147114798775816ac3f9110798581814ac09d60b070fe48150c1ed6179905d58131a3d730a0b05638149c1d960f0a8e5cc14241dfa0b4d026682d240b791739823e85e4236730f93059c44ce61e16047d0201454e61c8e0547059583cac14f60e6b07bd8616408620e1c8c1cc18040b820bc1030245f661e060e0b02e9810cc1ff115d9878883f6415ae0ea7096c45b660ac20b808d6cc4584153512d985b382d4239b30b6d07888394414a60fd9071c8136236b30b6d078882b323ab30f1107ec4556608e20e848cacc3ec41fe1115982cb82e5c094e0ea7072b82b5c09b20bd88c2cc2c0c14160ed3057645e6616060a0b026982b4c09e51599858183d4c09fe05428f4cc3e4c14a20e5102b38129c29330e57076b83d641e711f19850b8145c094e0fa7026b83d5c09b20fd8888cc1004175a1aa88b0cc39b414a20f930729840a409711819871b814dc1d4e0ba702ab82f5c32111de982e283b84089119e9856b847a61d4e0b668f74c2cac160d16e982d6814d415e912e987aa813d239d31d2905a3453a60b120a650742443a61416050302038141c16560aab056382d1c22d30af30779859a617661a69829983c2a24d30b5102a8839642aa205588834c3ef41d6a0e5c8bd4c570425811ba987b3859c414111da982538159c0aa119a987a582e4a23530af3029582cac1c8d1aa9857a83bd4156a0a5505c0462a608aa0f63077a47ca6160e0b2b02038140a2653053b0e94c2aac2a5305070281464a616060ac702e382cac15560b1b02438150c15c61ac88814c4624081d1fc98200838240be20ef1076881744259119c9855982da223930b0705958161a2d930ec5076c46b261cd20a588964c2e040b620a888a64c2c0c35120a588864c100416060ea90aa446d2615560b4689a4c2ccc178a0b4a8aa4c100416060aa905cc814ba2c9305250db0469261f26046d05294712608da0ecc8a24c2824081205310db047e261e4e05a7025382e9c1dce0e170f684662608e60f0a88c4c129c1dad1e8982cb8129c146d1a8988848138c0a851c8987938129c2c41188983008142408120a090538815c40b120a310220464261eb205388884c2c0c14b20ba305cc468260b8e16508904c2cac158e16508a04c14241f9204948804c14241e9204948bf8c13ac15111bf1824983c8c0ab11df18295812ac16560aab076d8171c3ce11af185bc82be225e30b2b076d473c6178a0e148a78c2d2c0c0e0f2b051347dc61e161961020346dc61636049b059582aac158e05db0f38c59441c29167185d382f9a34e305090204828241ce204710298866440b1117b185c2812941c2913b18271854c23b630f770ad8c3a9c0bcd19b1875382c5a2363060102878123c094e046707938285c082e19d08858c285c332204a702b88588226630f0b0b688150a2a63056302a1464c61c120a0b07e2810943e211a3187e2838522463048f0b50871822863056d08a8460c60c020fb7053b8129c1f4e0f27050b83f9c33a315110a48447460bb60e148f68c5444314116d18709838cc169512d1851282d2a39a3040105818165415d910d1830082fd4099a046105e0811023aa30ad502204554617821e508ca8c2c4416a11151826a810323ca305a102204594614160fcb021583c2a38a3060109088156409320ae9022045e4616060a0b05c183e0c1e151591826582bca33230601050b8385c094e0ba707738169c29230a09079881102212304a7050b47c4615120f0b05f582eac1f8d1d118208816222a2305090204828241f6212208b08c16241f6204408908c29e41cb11c1183008143c1e1e048f025383e9c08ce0f27053b8105c210119e1820483e841fe91ee1871d814ec16560aab02758141c31c305030870c38240a520b29054446d8614e2058889b0c140c091a1dc103034658616560ac688b0c3aac1e8d1e6183008142416620e310a90471860c02050902878123c094e046707938285c082e040905048110414e21a208b50c119c0ae21b008950c13f41c511ca1870a83a94151118a183008142408120a090538814c41e62152182c4811041c2e0ba702d3458861dce04088d10c28c40b11122182988162238430a0b057d82b1c1cba1fc1823e83c2a2f830f2b07bd8287227830afd0256477061e5605ba8ae0c18041c1e1041023383a8435830ae702a844b060c02050902078283c1c1e04a705d38119c1e4e0a1705f382b9c0aa20b5102208170408220ff105e48162230830a7d0544441060a12040f05078383c094e0ba702338285c17ce0ae707f88154416a20a490a40c2e440b1118818238816222103044105048108408191b01820b8102226030509073882e441fe20e3102c44780608020e0902ef829fc17020a89025582aac1dd5) (ReplayFast.packedGroup 6 0x1ca08aedc2aac090e106288edc596c1e7e0f0307058174c17a6058b0c6dc4ecc0be510db87e2811223eb706010284865440aa20f9102288548232b70f27050b8528a3cb70f9102204596e0c020509070582d141e8a0e9f024a812dc156e04a707d383c9c09ce199b82a882d441f220e11022046a6e1e060e0b07f18104c1f16044b0bd48394a2e370401058182a6c16760459052c8298c1d8204f48b0dc3c0c1c160bd302198287c093e0a51023285864150a0f130c0c477ae08ca1e988af5c1004160613ab0754812041d02058302218552409de0b1b078d8126c15360e9b07718710c16560f2b055583aac1756043b07ed8141c1e8e0f3b07aa82bcc36ca04f489d5c3d4c39560ffe8ad5c135c15ae11ab825383a9c1e4e0a1705b38528a39570401058183b8c388618cb0965860ac14b204590291815a41de60e4707a382cac1d56052b059d8723230570a0b058d8126c15360b2b055583aac158e050707a383bcc15e60e33089244b2e16060b2307118601231970b0308c18622c08b2198b0f258146428e605430f7482f6a3c970401058186fcc1702052b02d582cac17560bdb072383a1c1eaa0af30afc8150a33170b03071d82cec16560eab058383d1c29f205428c45c382414160b1b024d82a6c3a0a0b2b055583aac33ca0bfb02ed83d1c0a160ef308e18392c1c2a040302e483df237e70b030d798296415361d0507558118c1e8e0af28d79c100416060a690760813d414c60543058383c1c16560f2b05238391c14760ef30579816d40b660a5d0ae1451ce08020501055084ba23f67186507ca85f040c0d13b3828782c3c2b6704a705d383c9c3d670a1707b38528a35670e3507de8397239670fe102ec452ce0b8e11128c59c2b1c222510b3889986d8c29c604070f7487f4a3a670ba90b64454ce1e0604a307ea444ce3aa610630fe98444c35a60ac7052a82cac1c760ef48fe9c2c0c080e0507059582aac0a56053b088c83bd408aa05428d69c100422260ac702e382cac15560b1b071d812ac22a60b808ea9c121c3e520aab0d044454e08020b03077a82bd4156a0aa1022c83e6417ca0b230f948150a372714130a7187c4c2226040105638171c16560aab071d812ac090e0b810831843923e27111305638171c16560aab071d8121c3c2511138b288140a3c2710630909839541de9121385818418c30c51413820082c0c080e0507059582aac0a560b07029d8418c1dea0af50b7482cd425c70543072a82e0229c70e09050583cf41ff91f63822482a222ec704a7078b46d8e1c120a0b079e82efc1ffa1f7908314798e14561c63070a84bc4160d1c6389d882c0a28c71063077a4618e2dd205428831c2c0c15c60b6302a146e8e142e0ae70ed1c18040a120b5102a883e4408a21d11022044a8e0a5a0bf48e51c60e4088114a383008142432a20b5102a887d940b11132387d7839bc36e210c88c91c2904088111238300848440ab20ae90230811023847060107878123c38220fa70233829dc082e19e08ee1c3a8c0a8515c38581838cc31f111c385818282c16360a9b059583aac160e0ac707a383c2c1de60af307198750e14e605428aa1c12ac09360487052c811a416061ff902a14710e14161dfd056c8701434061eed051786a0a2707054307858121c155605c688c1c2c0c080e19f9028346a0e0bbe1b028941c68c415111c8387048282c0b920ba50fb88100a2e0715b1021b46c0e2a06141502a786f922a070b0302a182c1c16560e470b8a4680e16060a4307218393c085e0f830e8285de414b20ba90ed2477f633da1efd0727810bc2ad91efd8200838243cfa0f51026883c0426ba054707a383cac1d56051b07bd82a6c14b21b5d070e479f608020e090aae8160416020f09024484d741c8e054705a383d1c098e0b2b079582aac1d560bab056d829ec160e0ac707358146c1ef605db028382a6c1ed60a59022c86d741606040309ee8150c1cd20b23028e8107408620aed022e83bc227bb0b0305058120c1c32041905b4843741596047d070a8734409f20e1c886ec282c1e160fa50e7846d761e6619c889aec3bcc1e6615cc8aaec2c0c265a185d059582c6c1c8e045905798118c2e29185d8505814ac14f60b070563866741de61ded0d344667608020b0302a382d1c1e8e0f2b055583aac1ef60507054d82cec08060a59022c870741702051905508150c164604f50dda4707608020a0b026083b04143a051d0576814cc3f811ded857982ecc2e2919ed8505839bc3ddb10c9058d8126c15360b2b055583aac158e050707a382bcc1de605330892455b608020b030996869341f061415052c8116408c6051905798391c0a8e0b47059583cac1556052b053d82b1c1ef6050705c0813041d820403050e8147415da05330b9c44cb608020b03054a816541dbe0a810741857340a8e0f47079583aac0a360f7b054d8296416d20ab3020e4573614160af30779814cc1566134d05b4829641636049b059582aac158e0507089244d3614160e1b028d82cac1e560ac7030384492349b0401058184fd4311a1715072383d1c16560eab029582c1c15360b3b02a18296408b21a8d8591815a4391b04f5055082e02311b0b0305058134c1da60a830bcc874141c8e054705a38296416560f2b0555813ac0a360f7b02ed8141c08021675070444fd608020e0905818282c376a04d3076982a0c2f321d0507238151c168e0a59059583cac155604eb028d83dec0bb605070b3ac100c1c3a041d056082da41fa204f90544817241c291bb5886a85c54168e0f47055583aac0a0e0a9b052c811640a06040105818282c1c8e054705a382cac1e560aab0295812ec17760a7b057d82c1c088e0f7b023d828340a860fad079982c8c0ad2041d05c082bb41e420fe90550812841f7a0fcd0cd482d7221ab0e09058185c541c8e054707a38131c39d20b2b079583aac17560ead0295813ac09760b070735816ec1ef60a9b07b587f241c1a0543052c839a41e660b230511815a40a3a058d07c4810c22e2b0b03050582bcc1de6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xec50f7b82d1c155605db070a83ae4143e0f9302a94eb860a120b030532811940b120a1f05c483ae438a20b1f07628557c30760e15057983bcc1db60b33025982cac24de054296b0c382414161d7f02a982c1c1e0e0487054983e4c16560f2b05558287c1db60b2707758171c1d7210e1070a810941f8a0ec5078582a24163e0b7d0765811cc093e23a18a378e00438a12da187048282c6b820e6305ba875fc160e0f07024382a1c16560f2b055583aac1db60427077d83fec1dd605c702bd8438444420ac5078a8154c1f260a1f075c860ec1c2a0b0902d2812941e16049f09688570c0a660f7307be813b40aba0eb1074287cec146d22218d9d8f0860a12056705b38129c1d4e0a17051b8427c086e0a1f075c87f7c0b120b890c1d83b14163e0e310bec4d706480227810a378e00463830601028486cec0ace0b6702738129c1d4e0fa7050b83c5c1d2e0a3705db82ddc213e0b17054b82adc143e0495075c8114c24223241058f817a41d8a0f81070883f047c820589022885c7a7c830b890264857bc1d7a0ef3055982afa6483060105748714422460441024f83e44094a0b2d072684aec1c120ac90e6f49e06158a0f1515408149415d205f903008142470021b3b02208159c1ece04a705d38285c17ce195902c44aa06163e38010d9d8159c16ce04e7025383a9c1f4e0a37084f82cdc1eee0ab7050f82c941d720b891280857bc150a1ef7024f494060c020509058f82c94171210090724857bc3dee0ef3024f82acc09320abf0220817540b3924018a378156270031f3b07934a0061e060e0b07a982f4c0866054f0517815bc0abe05df053f813fc16860f43079f83fbc2e1e0b5305e582c541e2a0e2b08bf83ffa3aff0b0307b18398c0a85117f828482c0c28de1b3b02b382d9c094e0ea707938285c1e2e0e97051b82a5c086e05b702bb81564213e0a1f075c84b7c1ec60e6302a182c1c090e0b2b055583b6c1dd610e10eef87f7c0b120b89058886b3c30760ae9076282c7a3fbf0e09056487b7c1f8a0a888eefc3e14148a049f0e2882c7a3dbf0e15025285564093d12df8b2f8396239bf1d5f02df815cc15e60e470aaf82cac1f8a17f08eafc3dc42541155f85a3857bc15560b2908e84597e17d20a53054986e7c16221acf0acf82ba4148a0b1e8dcfc14240b1204510d4f4567e16221acf057482c7c1d8a191e8d4fc14240b120ac90a77855641d31109f87c9829442931171f828483a641d0a04f102148551a323f060105c482c443d320a1f0af783bcc3dee0ab3024f82afc09320ebd0220817541d9915ef87048391c168e0b2b0555813ac0bb610e10e50453be0c020e21024c82e84093e0e29025283e1409fa196f8bc3816fc16560573072382bca24df0bb3056385e4228df059707cb8129c174e0f27050b84ebe1ece1da28ed7c18041c1205090792815440ace0f6702738129c174e0fa707938299c142e0be7055b816241592140905328127c1f0a1ecf02208298414ea05bf02b982bcc1c8e0b47059582aac09d605db087084a0a3d9f060107e083fc2359f050902f485f640a920ab10a99871223e9f0a73057945d3e0a120e0b02e5828a40ac9154f88a783c4c1e7d114f8b2783c441e7d164f8b8783cfc16a60f150d2487c6420ca1f8f87938395c09b214a30cf483f622b1f148f07938169c094e0ba702b38135c16ae1cd88a47c1804088204e908ac815622e1f040f07078129c08ce0f270dd14643e0b321f77055c82ee40b720bff079f83fbc143e0f110789829441f260e5105738119c1c1e0a5288fbc118416591ef785818282c1de60af3025982ccc08e60e7309c147dde36ce0a1502f2866dc3cee0a5f023f871dc16fd1e778a3b83a3c1f1e0a4f0e3bc39e43e6d14778bdb839fc3e6e1fb7873c82ffa2f6f0545026782cbc1f3e11970f33466de08020b03025482a3c1e9e0f2f055782ebc14de0b6f0bf347cde1606155707a98153c145e056f02af8177c14fe04ff05ff83cfc21c215ab027583bac16560aab058d838ec095604870fdd8418c1fde0a59022c83c441e2605a90f3d82fa408720543078a838640832161a8aabc2f8c089e0bcf02378117c15be0fbf057f85d1c21c20ee3027583bac16560aab058d8121c292e14c888cbc43841dc604eb059582c6c14b21497884b81162312f050107f04425e08020b03027583bac16560aab071d8391c090e1799077982bcc0a46046302a182a541d2a04f48ff3c11c41c5117e78870813ac1dd605eb059582aac1d560b1b071d812ac090e1063052c811643cf605430b8d877e236cf1e0705c283914088a1e67073f8519a3ccf04af072f8137c1c560e790b2d4519e1ede0f03070585d1c0ba60bd3021982d0c1e860bff079f83ffc163e049f0715839e427660bf308638771c3c4e0b31070885f640a2a0e250ef58671a3c4f05090be3838c417e21f5b02b38129c142e0a370a7445f1e2fb20405071283ba23b8f049708d582a5a338f060107c08384416a20567025383a5c146e0a9905424431e1fae11ab021b45d1e1efe0eff0715839e435351547873a812b2328f14f102014451e08060407059582c1c158e1eb902a183a4c1e15104787048541c1415178782358116c270f0591051c4761e096e0ab7025383e9c09ce195a8b43c11440aa11a8787048282c08fa0a7d078582b1c1f8e0b2b05d583fac17d61f628a83c11f414fa1f108883c14940b111e0782ef813fc0abe0a2f0a3d83d941dca0a7f099183d4c2ca21b710ef882b1c0b8e0bc7059582aac1d560e1b071d8121c20c60a59022c8153c160615430d3d879ec0a86171b05b4479ee08021a8d0581469ee080219290534877e228f70f6f0e9d82ffa20f711b105f947eee090e10630aa146eee1d8a0e1489ddc382408060a7d023e82a2432620bd10570811222577060107938796c2ac918bb8dd48656a21770a170f9dc129c0ace1b3b85a8838443eb51d3b82a7868ea2a77040f07078129c08ce0ae70cad468ee14fe15eb0715839e423b5183b870482c1c090e0b2b055583b6c1dd6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31f9829e8f8e408153ef98fdb8e8e25df304710f304dbe60af20b04937cc10041c820b4105464cbe617720a0b07628f1e4175217b1077c82a9416b20f0b0525874ca5ef30aa507854dde60c020a09020483cc40ae2044091bcc39e41e060e0b02e982f4c0b160b8b1f3c8d14242f33de910dc4f9e60a1e30d905874d9e644f22a7907368643a54f30bad07ca8d1e244f305ad0dc94f1e6088a1bba963cc666c0c01347995dc8754c28c5387987ca82a341d7605bb059583cac158e06070b288619257730e3b090487b824773190f05778d3625b730f950fd9828742ca2196105bd4c6e60a420b8090dcca1a408013eb98a948576c443136b987858a7a40a853ab9873c811e40bdd32b987db856cc08ed3cb98f448161259730509050b83c5c0b120a650ff34c2e614e22168905cc14240b120a1702538399c0ace049105a84cce608120e310598858425a7310bb0d9d894e60ace0f67025382e9c1e4e3ee89f1cc14f438452e3988588f364311126399c6c869c274730b531bf48154416a2343902494b0e6178a19469a1cc18040a120a1102888520408812039870982d2a7fb304f302e182bca6fb30e090505815f41cfa1f1099ecc2c0c160e27e9053d813b4384125d985258123273b30b03050583ecc14e63ed98785838cc0a8536d9826a817d41f6e0477025382e9c3d653cd985f382e9c275d34d98c8783bbc7c6138d9877382f9c61b304a705d383c9c142e0f67190c49d661e8204309dacc10040c020e09028483c9c142e044102c48388415920b810ef482a227cb3045707d383f9c14112659859582aac0a0e2898992cc754c59d122598581815540b86041c9a2cc43a42e29245987d982bcc08020e0905818282c1e160fb3027983ccc0bc60eb5055182d74179a1eb9059083b240b4a0e9098ccc2f7c17ba0fde9f4cc282c083a0403050e83dcc08fa0ad1078583fc41d8e0eb1079583bec0ab9289982d6862ca61330fb30785482660a6610469f8cc2c0c1416052b0255816ac16560aab05d58391c0b8e0e870e3183bcc15e60f3302998ac427c330f3302a14b8660c020ff50206811d43aa12a19851e850c264330e6d0ed14886608020b030994854a41dea0af5055583cd4096a04ab024384b8a6fd30b6d0a5149fa60b4605429df4c44640a852be985748101267d30513059982d2a7bd3052b025582cac155604070a594a7a61c260eb305a5487a614e610689f74c2f9c31112ee982f08436a6dd30f0302cb82fdc37e12ae99a348754c082a10631674c7f4c0a0534e982ad83d6c35e138e9851284b441e1a04489074c121c168e276897b4c73a43e5227698e3183bca76d30bff055f839e41fde3d69851e8b9a46ad30b5102a8814441f22045110b4c18042a4205089734c18040ace0f67025382e9c1e4e047707fa83ed40881346985d6842ca48d30425028982d2a50d30e610b6c4c1a6168e0aab023d8141c1f5a050293d4c383c4c620467022886b024753060107818382c15860f5302e982f4c08660e8b02b78177c09fe0b4307a183ffc2e1e1b3b1c00851bc0ace0b6707b38129c1d4e0ba7050b83c5c1d2e0e57051b82ddc0bee0b17054b82b5c086e05b702bb83bdc17ce0477057b8ac2473120e5902ac8777c17d205a915648692414a610d1050f8136415260a210eac811040bd20fef0710812642fb20eb9024f812940a120e3102c482b242f0e3fd1059583cac1db60aeb087087f7a55930601028482c0c1dfa0a13022983c4c1fde109f050f83ae46b120441074c829041c220ae907e0828841d0a0b1f07a682fd41d8a0bb502df88e240b120afd05c48f9041d7a0f2d0af782afc15220ab3027983a8c1f662f89059583eac17361cb297c4c382409d6045b022382a240b261c7891c4c142408a2042907964d6260c020f9108fb4e6261c7e0559124483c4c3bbe0fef18e0875fc160e0487059582aac1db60eeb087088882491306011598828842a6604410a8882c74093a1b590bec817a256130601028483bf46de20b290572817941fca10e1027583bac16560aab07d582e6c090e2bf1071f875fc4fa20b1f0bec82fe415d20e310258811040b120f9107d88757c167a040895f8c18041cb205591db8816a414260f13022683fbc17ea05d907da8648c1fc136f18300814244ce20e5902ac8edc40a9a0f13022683934213e0bf507da811041d320fc107428132431013b7183008692414a604d90216838b4145a15d905fa83e341442044102f482e841c521d649338c38fc7d620509072c8156434920a530716828b4716237b102c4838a41f620471074c4dec60c020509077e82c443f1e1c490d67815241d7a0f8107f8828241d320b71059e4fac61e2605590eef83fbc63821d7f05838121c16560aab076d83bac784138b1830081424149a0a210fc786b3c0882058905d0838a256630601028482d34099a1cb90588838440b1204410cac83c742a213e318aa78df425c630ff1078283fe24c63050902078383c094e0467050b82b9c32a205889218c2d1c1556283182838100a60630b11080483d327fa30a6b052d84e1a6fa32ed105f749f4616060a0b027583bac17d60b2b055582eac1c8e048707e382bcc1de60b331d884bb4650020a1307818382c1ea605d305e983f4c0866054f0517815bc0abe05df053f813fc16860f43024582a2c1e7e0fef0b8784ecc54a23c511a2883ffc1f0a0a45024f88e84163d2e518284812541d0a05250c404a94617960a2b02f983ffa78a3245107ff8d1461c5605f29228cb6841e4a0515058a8b58416060a0b0a378e0043676056705b38139c094e0ea707d38285c1cae0ed7079b813dc086e0ab707ac8b84421c204eb077582fac16560aab05d58391c084e048707e382bcc1de62311058f84d24762304b31588c3c2c176605429188c1424141617d90718812c40b120abf0532814cc3312049e9708c18040a123ae1024f89784163e0bf90574811041c420f911af08287c0aca174f075c82b241d1214090ed782fa408c2055307ae82a4c32dd35e1878c86ce24bc3) (ReplayFast.packedGroup 6 0x271d9e6a8cc7415ba05be998ec9fb4175a05bf140e8d87421c2391d827583bac16560aab07238121c7439361d8f94873a4743b1d7f150ec2bcc73b20ef2910ecb0740a853c1d9fec82c0a583b0a0b07d98e76440720f0a940ec2b1c1f8e0b2b05d58101c17d618e093f6c100416060a0b05ff816fc1c7e3fb505f7829e47b9a2b2d0f94873a42a52050305558101c0c0e056b073d813ec0bf60b87059583cac08d604eb025d82eec158e05bb07c38289c4f5a345913368e7641f660a7312a683c2c0a860bc502a58289417860b8d13ac814724cdb0b030505813cc0b8605330acc83c2c154605a3023e87084741a05ed058984d8448b20e0c93d6c2c0c14160abf0276828f430622aad0579813cc0b86159919ec887a414960e0d053681234172a040c9556c2c0c141639d907d9829cc1de60f0b02a1891a41d860fef09a482c7c1ed204b11f2c81562565b0b03050582ca415ca10e1027582bac1dd60beb07b682cac1e560aab05d58101c1c8e0427077d839ec090e0fc719e682afc09da0a3d0c1883fd4146a3bcd07d9829cc26613bcd82ae83ac475c933cd92a68826417f93dcd85818282c155a0ead1c6c851bc0ab22e4d055f8b13416ca0ae50870817f409d60aeb077582fac16560f2b055582eac1c8e042705938121c1f8e254d0799814cc73b21599078583b2c15460af292a6c2c0c141604f3077983a8c1f6636b89726c1804147a0a0907e0814c47ad22e690b43882e2589b0b0305058fa3409d60eeb05f582cac15560bab05bd8101c1c8e048707e38100c08fa0f0b0299813cc1de60ea307ce889640a853e8d8505885d4401a0ab30799814cc163e1599131283da41fde208d05558141c0b8e13389046c2c0c141604fb02fd82d1c15e60aa302d18e83414fa047d082383c2c326205e1056386a1c16560bed07f68101c7d313a0d87048100c1cba0407030382fb416560f2b0f5c8106c390629f89006c100416060a0b107a82aac0ad604fb05a383bcc09e60ea307d98150c44b20555076183e740a3a040302038181c16560f2b025d82b1c0b760a27070683c2c25a2058d09a489d6241eb0e0905058286c0a0e05c707138100c14fa047d054483c2c48d238e907f783f441ed20b1e90bac382414160b07024382cac1556040707238171c08060a7d023e82a241e160a25029988a9409e53fb5870487edc1eda3ed508708c75471b228b5051e82afc444a25051a9a883a415a20aab02838389c08062469053e83fbc15120fd1058f838942fb20fd71d32810da516b0a0905688d4d4157e1a71025883cc4746a049f058f8eda417720ec51bd24d4d61c1222251282883a415560a1b02838389c080638e90c204e8d634e204b1029883cc4093e0b1f02b987bdc664a232507238151c15560b2b07958286c0b360f9b02ed814ac16b63b59197c8129c1fde05671ab44c7563e521c6312424fb561dd60beb055582eac090e20e9199283f1c73b13cd587818382c173a3de502e983f4c08660b431baa82ffa5eab0bad168a4dd5614161fb7198a838fc175a2d151f8a8a15417ba0abf1572888540a5210e1027582bac1dd60b2b079582aac080e0e4707fd8121c17fa1d7f0ac883df250ab2b95055f8ab9421c23a951c6c8127c16e2040895cac7e246ef22c6502f383a9c0b6e0f771d4a843845cca0b1f149282ba409620bd5074e4ea5609d60eeb05f582cac15560bab07238121c1f8e1d7f07798d09415e53f1585f78f0941cc20561029482ca43c01331587ee83db449ca3ee4968aca45421c232590f94875fa522b0b03027583bac16560aab071d812ac090e18a90ebf8efa2442b0b0305948438409d60eeb059582aac16f604070723839ec090e2ce50e6883bcc09e622590ee14f79609ba05dd076e82ffc3f6e0e3f055f83db47cc93ee582a88e3641f2204511f524eb9671b204089572c2eb43aa61ce91e72c75fc68b12ce582998df6417f924e582b3842444a7128e5879387224094e057105388159c1dce3ea49db2c282408120e310598815c461712d658773856cc17cd2565872389964168d29658fc4842c44a7237e89f32c7e245c712e6582ee8754c3afe24649d32c129c1d4e0f27050b82d9c64312c6585ff898e4093d24658e7487bda70cb0a710228813f40aa20e290bb18159a6f4b0a0b0e318798c160e0487055282cac1556042702e38cfa41e1529a5879883a72634b3f1910dc8d9e27d4b060102848282416a205c10524885a2654b237907ff48a9608020b0305ed82dec080e042702818100c16960f9d020e8387415820423058682d52664b0487190248c96158e05c7059582aac1c8e048711024a4960962040507eb8afe4086d2e25825982ccc4c4b0b030505829cc1f6613829112c14cc4a093c259c1282eb41c7d342585818b2141415382592e28f714778a3cc512fc8cf141f1e3ac505274ef16147e043f12c24cf16798a35c512fc4f7160b9e31c507e74d7164ff20a4e92e2c3a3c099e25f9054f4c7164b0a3cc51d6288de44ff20e2f12fc4eb161c8a0ee30994839e469893cc5854783d3c4bf134c58200838247c8a0b6107b08e1e40b1e2745162282e3a4e8b0b030f94873a41de60af305398e7640a860ac7022a83f0c16560ebb07464f91608020e0912fc83d4409a22db905678d1141d9e2c459c6c8d612688b0b030f948b61414e60543022a83dd414ba060302038141c16560aab05638e76441d12d858e7482bca6b0b0bdd1142496161d5e1f291e428391438c6248507ef839e45e0a0bdf18cc8e364450b1f891bbc4f21646f2053e9642c39cc08e63ed89242c73a45ed2050305798101c32c239d89782c140c080e0507059582aac160e0b470e318d1625a0b0e5b026d8dbe24a0b0a0b1e0283c2c1f66047d02018101c0a0e0b2b055582c1c640b0b471102c718c15e53c0585638171c16560aab07238121c7ff21c630fa74ffe6160604871f0c883a24ff3237905a74efe642f23eb895fcc129c1d4e0a1702f38d7e25bf30f9502764d7e62892050892fccf7a443722ae894fccbba41511)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfab05cd851bc4f160f3f15918154c16a6121102ac82a4c1f260a13078982fa40b520a1f07f781764312e3fd093c5c143441f93b8b851783c0c1c160ac307a98174c17a60fd3021983a2c0b160b8b02a7815bc0bbe04ff05a183d0c09160a8b05ff8ca9416e62ce3028687edc08da208b8ee38761c5aca21130a9d8b84c1dda25f3058f8f82c17de280312fe838fc56e605bf10b98140a7c170e59152982fa4093e35f3071f8adcc0b7e05731ff9813cc0a663433059583eec080e17a49ff9c391c0a8e0b47059583cac1556052b02758106c0a0e3fd29af9c15d473a525f3830083de415663d7302df8adcc1c7e315312fe82fbc36762b2302ac839640ace0b5302a98129c1e260f93074b817a41f020fc1074c82dc41fe12b73995c83f7451ca2e189eb9c2e747ce60bef1f8c8a00c0a0625d310b9ca24c41253e7382cc8c5f40ab20e5902d48e4cc1c7e3333024f8de4c163228731e998abf250e706011d598c1a470021b3b15918cacc0882056705b38154c177a0ad507e08129c1d4e0bf507f8815dc0a5a042d02428c0c459713ab387de890c465670b030505813cc1d460fb3198983b0c58720f0b02e382aac69d221fd056283fbc1e26158e9999c15cc09e63d3385a38c1a415560fbd14184e4ce0c020efd02ba8c54c36762b2307b382d4c174e0f13057b817a4167a0fc105044d0ce14160e5b026d82b1c0af22f7902824ff4e08020559072c83da417d20fef168282ec427760b8096e9ca864147a183092e9c15d4612539d38300814241dfa10c716b28b84c1dda38010d9d842ec0ace0f67025382e9c09ee0af7106982cf4667218ba9069c142476ca3b5307fc859241fe13b5383008142416620e3105f8811040b120a751c32828a41eb9315382d689bf242a70e45052283e1417de0b1f024f8a94e6f262a9315c983c9c154e0b15078a8129c1d4e0fd7071b83fe45df20e849bc9c12641ce23cb909084ae4e55260f2705538169c094e0ea705d383b9c1fae04b7071b8385c5ca205150532879845c612a9383008714408820b97059882ba41d4e043702024a24e1f7a04029849c16b479c520939e028c1a41f5a2cfd023d8158c15563ff89989c2c0c7bfa054305838121c16560aab07238171c59f9211382cb856cc1f2d2e139e7e82dcc0ade05cd1a7183dbc1cda341302868b38a68270bef07228b38c0c020f0307058a78c0ba60fd3055f828f4700236d9163c83ed416ce0441075383ddc637929e3855f838fc70022d650771842ec65c605bf05ee8622265c721631dfc8f38e437223b89671ca3f41e7d34e382cc8c38c73fa3ebd079f4c38e0a1a0b6d07b78ed8c157e3d8302df4ed8e1e060e0b05ce83d0c09160a8b055f8b1f44f522a191e31838fa42c7052b0255816ac16560aab05d58391c0b8e0e87150e4f18e3676056702538395c1dae0bb705bb817dc4f460f13159182d4a4f470efd07f783d647d4631a307c982944213e35e10732839d4278131a3850f83ae466453ea3852283e1416da0bef07818382c0ba60433055f82c7c093e04b116b28431c2fb20ff10202814941ce204710574885a256470b1519414cc8e0802050905818282c1c163383056383b1c0b8e0b2b079582aac17360edb071d8101c1c8e0ffb02558121c0a0604030ebf82ab40b5a0af307798132c14662d430539829f414ba2e2502a1864c41f86052307118176409ea04e1072082e041c4224c305a2813140b3e0e1f025883fe428ca0b509261c3dbc1cfe0bef030083c0c1c160433079f82afc163e38010863812c457d2044096a1c3df41d4a0e15056283b1478862e4307b78fe0a5c8705090705813140b3e0b9f070f82f7447793c4382848382c097a0abd075f812fc0a3e0bdd1dde4fe0e1e7e0abf02df82c7c5aca0bdd1db24ce0e7d060f6f16c14f60e17ba2d3896c1c2ffc1ebe0e7f079f82afc0b7e0bdd14b24fa0e723a228305ff839b41ebe0e7f1b814ca0e1e2a23a89141c282c4a060fc5021283c2c208e0fb302018cff40a0e1b491e0e4dc0e1d4a2b0305de8f40a5607040312188c40c080d3d03870482a2417123e029281c38542abe0edb1881c2cac160e3a1c9f01c14241e0604a5056183cfc093e3801085d8b1e40b12056702288129c5971280382038141c16560aab058382b1c168e3ff90e318f1f267fb0b0308a38282a7bfb0b0302a1847240bc525fd87228c69273fb28fd02d74a7f61e820be098fec9764141521fd855983b1409e605731a7449bf63aa625651e724abf615e62e25077948bf617fe3cfd87b78ca9259fb0a0b077982bcc0a663098947ec153c145e35bc907ec28ac6b793f7d87b782ffc52fa0f5f07ff838ac1e060e0b02e982f4c0b7e05f3021e848c252fb237902bf4c5f60c020fb7023b839dc094e0ba7023383c9c1ece0a5709344f1f622d20a0a963ec3edc61b20476923ec282c1dd60beb055582eac664a20e91ffc83f1c2cd13bbd8258886f43b620a9c91dec12c4437a170307fc4d6f61ede0e7f070582e2c7d7931bd876a8a692437b04b105044faf61e060af1026189af64e3a05e5027283914148a0f8512ae82eb40bba2f550f948f7a475721d7f05ff8f4f4467a05bf055f82f7458c9233d976e810027a7b0401140e854a40a06132905558101c0c0e0e7b02fd82cac1e5604bb02dd8289c63ba0e0d024f82c7c71b23fdd07ca89be463720f749feec142409da0abf025883fc408e220dd07938169c094e0ba707eb8385c220e17d898eec38d471ba2df907ba4bb761f2a186515dc83dd4080e0521059582e0414f605410e688b6e271bb0b0310f488874356520dd82008180416060eb107388110414820b81029083dd40aba04550ea14957617fe3ab905f7818041e060e0b02e9810cc1686048b071f8127c163e389d07b685ea4433a059705cb83e5c08ae04a7075382e9c1f4e0f27050b810dc1fee0f6707f38fbe40aa20b51078a84c043945219d8eef815641e4e0f6905748129c0ace0eb707db8dba40aa2043509518294a713b0a3d02588f9643bbe0f27025383b9c34e1) (ReplayFast.packedGroup 3 0xe0b05618174c17a6043302c582e2c654a0e4505f7829e442a52dab9dc5814a416520b65057283f941ea62acb027f83dbc17fe05df0736828bc4a560e7f07818382c6e5605d305e983ffc1c7e053d0e1183fca6e570bad0f33839e41e060e0b02e982f4c1ffe2dcb079f494ae1cf20e7f02a783824151204eb02f582cac1d560fab075d82dec080e0427055d83d7c6f960f0307058174c1ffe0e3f07158c7e26f973bcb1ae583cfa77970f0307058174c17a60fff16e5c38ac31b535cb82008fdf41f2a0bfd07de8411c1c1a31fd123482a3453fa051c9565c2dcc09fe0bff07b7828bc0b9a0e7f07af810041c120e0b02a7815bc0bbe048b054587edc15120e6d123e813ac15d60bef059583cac2e1e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe3f02ee82db442a6208a98f5c3ca40bca10e105f582eac1f8e2a6b055f83c0c09860f031eb5828ac15861fb715b582db45aca358502df82b74723a2dd3071f4adae7ad60a2b135e83cfa7ad70bff07ff838ac1cfe0f6f07818382c54d605d305e982e2c157e0e3d083d4a9ae44d60edd117e489ae58d60a2b117e4b1ae0abe0a7f16d582ffc1e06) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x55f05ff839fc09fe0f53053f83d7c0a9e0a2f18f582bc41ede0f0307058a9ac0ba60bd307e9810cc1d160b4307a18122c15160abf15b5814343f6e3d6b05b9828ac5ba6) (ReplayFast.packedGroup 0 0x15bc0bbe)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| pos 116 ||| neg 121 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| pos 116 ||| neg 121) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| pos 116 ||| neg 121)) (b8 : f 8 = false) (b32 : f 32 = true) (b46 : f 46 = false) (b48 : f 48 = true) (b56 : f 56 = false) (b68 : f 68 = false) (b69 : f 69 = false) (b72 : f 72 = true) (b73 : f 73 = false) (b76 : f 76 = true) (b80 : f 80 = false) (b92 : f 92 = false) (b96 : f 96 = true) (b97 : f 97 = false) (b103 : f 103 = true) (b116 : f 116 = false) (b121 : f 121 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 92, 97, 112, 136, 138, 145, 146, 153, 160, 184, 193, 194, 207, 232, 243] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| pos 116 ||| neg 121).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 112 ||| 2 ^ 136 ||| 2 ^ 138 ||| 2 ^ 145 ||| 2 ^ 146 ||| 2 ^ 153 ||| 2 ^ 160 ||| 2 ^ 184 ||| 2 ^ 193 ||| 2 ^ 194 ||| 2 ^ 207 ||| 2 ^ 232 ||| 2 ^ 243).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h112 : (2 ^ 112 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h138 : (2 ^ 138 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h146 : (2 ^ 146 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h160 : (2 ^ 160 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h194 : (2 ^ 194 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h232 : (2 ^ 232 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h243 : (2 ^ 243 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h92, h97, h112, h136, h138, h145, h146, h153, h160, h184, h193, h194, h207, h232, h243]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 112/2=56 by decide, show 112%2=0 by decide] at ek; simp [b56] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 138/2=69 by decide, show 138%2=0 by decide] at ek; simp [b69] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 146/2=73 by decide, show 146%2=0 by decide] at ek; simp [b73] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 160/2=80 by decide, show 160%2=0 by decide] at ek; simp [b80] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 194/2=97 by decide, show 194%2=0 by decide] at ek; simp [b97] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek
  · rw [show 243/2=121 by decide, show 243%2=1 by decide] at ek; simp [b121] at ek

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
theorem Packed32Bank.L0Proof : Packed32Bank.R0.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (55, true, false) (by decide)).mp ⟨i, (coord (q i) 55 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b69 : CertH5.Sinz.extAssign p w 69 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (69 : Nat) = CertH5.slot 4 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (4, false, false) (by decide)).mp ⟨i, (coord (q i) 4 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b73 : CertH5.Sinz.extAssign p w 73 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (73 : Nat) = CertH5.slot 8 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (8, false, false) (by decide)).mp ⟨i, (coord (q i) 8 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b80 : CertH5.Sinz.extAssign p w 80 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (80 : Nat) = CertH5.slot 15 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, false, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b97 : CertH5.Sinz.extAssign p w 97 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (97 : Nat) = CertH5.slot 32 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (32, false, false) (by decide)).mp ⟨i, (coord (q i) 32 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b116 : CertH5.Sinz.extAssign p w 116 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b121 : CertH5.Sinz.extAssign p w 121 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (121 : Nat) = CertH5.slot 56 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (56, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 56 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b46 b48 b56 b68 b69 b72 b73 b76 b80 b92 b96 b97 b103 b116 b121


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1e540e55032a0d2ac14a804aa1c5583150115410aa00541f9507cae07941b9505ca01cac3b281b2a0595866502654032a1e940e95034af0d4a054a80a5072560c9404950c4ac3408040a0805044a004a87c57078a07fc86fe407f01bf219f981c503be4362a02f80b15018af8745063e401f01a2b0fbc03bc814561b780b7901bc875e06454122b815e004543c2a09780179073cc1c280c2a1a15050a053c808578705071e418f030f3003c03dc830560414081506dc866e026e4037383ae02ae4002a0cb800b9039cc3fc81a7205390c9c07f2824e7e07e41be5009c0f1cc17c81c72063980f9077941bca05e40c39021ce19e409e5041c8079000e43dcb0fec07ec81f641dc837b21dd9e06e41ae50572076cc0db005b21cd98336013643eb20f5807590dace0b58035901728356015640cb30d2c012c8716418b010b20059f0fcc0dcc873902e6603980d9902ccc3330133201990f4c074c81a670d4c054c80a6439301932049986260226401321f180f190672f0272038c863906c660b1808e5018cc3a3001ca0d19028c0c8c82467008c0fb2878641c300c321a1982860086438320c180419040cfe00181fe907f403f4c37d017d203e9877a037a40bd219e809e900f4e1ee80f65077481ba06ba40ecb0574017486d9439d016ca0ce9e04e803650c740474c01d03aca0d6587da03da40ed21b680b6902b2e03681d690cb2835a015a432d304b400b4825943cd01cd20165f03340d34829a009a61c680c690234c10d000d21e650fd407328199707d403d486994175014ca03a98099071943b520da805a90cd4f04d400d4831907aa60ea806a90d54c155005521ca902540c54822a70054023287ca41e500e521b29821900ca400ca1fa4012907d2fc3c501c5206281a29828a01e9408530414001486e9417483f920fc9c07483b4a0da502d20cd28269601a41ea5075281f206f241793c07903b920dc806a586a902a94054b0e5202e4832940948339209c9c03903d920ec903640d6482b2618c808c9006483d201d241693e03481d490c520452c01481a921f25865203c94129201481e490392e1b240e49032482c906924149302240424801243f101f120789e1b880b8901920e92c1a480a4a1925824900e243b120d88012502c4e1988098900c4878907a241c4b031207448689414480d121a89fe0a8802890e440644c044809121889822207094184a1b080b090184e1d080d0902840c84c121002121e0983820182434120a0802090e04f06040212810203fc607f00bf101f8c3be01be2082500f8001287bc707780fe286bc415e005e21cf1833c013c431e208f00fc503e2f803c06f1417883ee301e20ee28371607701b7102e282dc00dc4338b875c035c4138a0570017100e2c3d8834e20a7101380e38811c783b1061c410e000e30fd807d881ec61bb00bb101d8876c036c40b63866c026c403620eb006c50d62c3560196204b10c58005883cc7e07300ac502980c98c058812620131878c038c40c621a300a310118e1c300c310218820c000c43fa307e80e6281f44198837a20bd1e04c418c506e80462c0ba0018a19d18274007443da20ed006d10d68e0ad002d10e6883340134411a30fa2006883d143ea00e8a0f51f03a80da286d402d4603500b4501a2c3aa01aa205510ca804a88751700a80f28839440ca034a2025187140314408a20850005106a2f0fc807c8815101e461b900b910ca2c1288072205910cc804c8806470f480748805140d2015221c918324012443122089000910f88fe0f101e4503880d88c162006220e458744034440a22191009110322e1e100a110108869102914102301220ff083f840fc037c20be1e03e01de106f002f0c33c0388a09e1807807b840dc21ae00c450c70e08e004450070821107d84008b07b003b086d8416c03f0a0361f0eb006b08158065860f84096100b0c0f08370a066105c20d3080e1701300e308318408c010c21d85801807e841b0a058407a10cc2f0dd005d080e80261601841da106d0c0b40334209a100d00f5083a870350055080a8439403d0a1f2183a101a141e42192009210d42fc1508050a06201a218288008843843061002108208400401f8207c1c390837821dc106e002e08321604841885076081b002b040583c3980110a08c000c187d0002141e8303a00f8286d04168006821d41c1a800a82194100a00782819061a4002410220821003e040f03e1b800b8101c00382c36080b020b05866000c1403021e800e810e82e06800a81014087200320409030682028286414310011020081e1f00090507800380c3600160203018041074041a021e0405010c80e090001010700818006804140301000e0083004080010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb490c32c13cc388a0be88fd2c100417d20de902a4876961f5205808ad2c390c1e6919a584e5810ac1f0e049b0293839f41bd214a582a183dca314b0a3d073e87c9637f20a868b92c2cf4304a09cb07358289c3e0a0e7d05238151c0856052b0575838ac2a311825859e83b2c1ed60f870a8c839f416d61f05029583c9a238b09f302538399c1c960a0a8962c3a9c0b02042b07e546316088a0a0a8862c3d743b211f4585138389c13960bcb04fd82eac080e148506e8814b22c8b0bc9055c4691615ce14448922c2b840b011c45899082a6a288b0417022846116099a0b11050647e16172e0f9707b382b9c0aae0f57058c83e62230b0e7707b382e5c08311a85876b82b9c1f2e04188a42c2cf413e60f1304e647c16167a09f3028982c4c16e51d0584eb811e22a0b1e5907654641617c6059105c883f9c1ece0557026b814641cb1180582008113427b11ff9850283f841c111bf984e583e1a27f30f8d07ca812d22bf30fe5079a467e62d32052688fcc27cc0a7a0a8702c38272c085604a70293843e61ee604f30bbcc374c36f30e93050544de614020e7707bb83d9c17ce0fe705cb8379c08a20f9107f485d44083110798a6883dd23f730b5d05aa839b237730e7707bb83d9c17ce1cf08cdcc2804159a1621022885904170112b987cf8117c085e0a9f075782c7c175e0a31054e8482430120b708c9cc16dc22730f670f1cc3f9c1f21163987c582b8a34730f7104f983dac094e1aa08c1cc162c14151039852a812d23fb30f7307658272c144d13d9825a82ad40aaa0f6502c04476616ca0a23055a45b6616ca15988d6cc1004167a05650850814f408ca0a7505438272c1cf51359879e837cc1c060b8b0569445661f0e1e5984e584e622cb30b3d05438161c1396042b07c38149c1cfa0bc3051983dca27330a87029e4766617960eba8accc132c14460ab50f4cc3eec2d33042b0d4cc161c0a791299859e8129c21320ea68c4cc29d41ee9109984e5810ac16360a47073e874660a461be88a8cc10041ee20a71023883d4409a213e8890cc114c1b911c198701815f228330a7707b38103a20330f8704e583d1a2fd30405054c46fa609920be889f4c16040a620df08af4c1004167a04490fb447ba6085605268b74c3cf41e5a04ad0701828c41da518e982c9838140b151f69820082cf41f120ae90527475a617c60e4d0209465a61ece04b688b4c3ac415d91e6987e98282a2cd30f67026b469a61ece09d68934c3ea41bd11c6982d182c141d31186987c3839f220d304a7050547ea61d4e19508bd4c3b441c111ba9855b82b9c1ded1da988d8839dc1ece0a3688d4c272c094e19508b54c3bcc378204d307a9839dc1ece0a9705cb82ca408311b298e948482437811d2982078143c1ece09e705b3839dc3b911a2987b8827cc1f96042b057583a9c1be20a0b050282e142b911dc9852b858c22b930ecb07e58272c0856043b07538682225930b03059447326140215490ab88103c161e0f6705f382d9c092e1c488aa4c28041cee0f7707b382f9c0a2e0de70e24c15c416e20ab10e4844126087205388fc4c12941396043a8dc4c38140949138982c583a1c179604668cc4c282c36420a868f44c2ce415b60edb04e582f2c094e0a3b0d044422609520e8502028392415d21d09858d8126c1396042b0253838ec341319510252448261cee101107b387d8230130a01079e8145c1e2e0f6704f382d9c14ae1561020c87bc60ad20b690ea846bc60a2e0f67053b473c6172e0de70828463c61c4617b08878c11dc15ce0b168bb8c11dc36e30b81058a810c409591571879e82bcc2ce20ef28f38c6f041425167187a982acc0af9127187b382d9c17011471879e83ed4176a0515091845ec61f860e7c8dd8c3dc413e60505058285242336305050252446c60a9a1e308f58c3d341e7a0fb505da82854246114b182a6862c63e620f3c8858c3d3436a11f3187da82ed40a2a0ad502be474c62082050e8a98c38ec094919318241815f222630f6702db478c609aa0bb48b18c55842ca204188918c27540af91c31855182a4c0b1518318fa8827da20630f0502c547f4608020b3d05328273227a30e1505c04774614020f3d050683fd417820a830a2846b461f6a1e110e68c2c54170114d1877a83d0417c910d18798816023ea30ee7022b45d461b8213508da8c10541f69135187d082e023aa3057d029482e0232a309f305a583d2c14151651850083cf408520fc90a28c15f41ed20b808828c28042ac2041902b4828a417011d91859e827cc1b7a0bbd050547a4613e604a7050583a4c3a411c91821882e0229230df10c48c282c13d6052b05d345c461e7a0dd90ab0810641426052908704444608960a0a8f08c3cf4176a0fb505ea85f0238230f3d05cb82bdc35c110118500839dc1eee0f6705f38145c172e0de705b8810641f820b808d70c384c14261561020c82c0c21c30ac302be47d861402051705cb815c414c2156186ec83fa232c3048b05d1445861402040f028782c3c1ece09e705f382d9c166e04970ca045e860ae20e6105da44e860b760fbb0ad0c272c08560f6b02c385a863942053c8d50c37c41dba0a0a8e50c3dc41d12058906f8442860a7a0f7509a083a1a364309cb025344c8614560b268e90c28b40a7a040705e583a1a3c430b4502d2458861d620dd502b88610417691421879e83bcc15e60f530f6045f060a2a057c8de0c3cf41de60af307a986b02338304a507c2837c23d8304b302be45b061f46057c8d60c130c0af912c184f98381c094e0e6d0860c3d7414151f4185e58101c1c591b4182158281a26830bcb07bd4750609ba0df08aa0c3a441f21194185c082dc408420fb48b20c280413820bc105b883ed430830f170820c279c166d1f8187c88114415220e1105c0476061e7a0e1305098118c1bc6057c8b40c3d641d0a04a9052c4720614020f3d07e4810a438011f01821582baa2e030a0105cb83e5c1ece0ae705b38155c1eae0b81058c8384417311c0182be850061702180187bb82f9c1bcd) (ReplayFast.packedGroup 6 0x1b6b0c258606c32561eeb025383d94139605bb055a4606e167a0a8702c38272c08560ecb07dd86014156a0b65073e47bae0802192b025383a9c1396042b058d816ec1f96156b02c046dae148e1159021587ea22ad70401059e82ad4096a055505d0837a413d20e250501845641cf91fab876e837c22f571c2b0e65842ac32560401025383a9c1396042b02dd83f2c148e05810c25848d22157192b025383a9c1396042b02dd8291c2255192b8ca8814f22257184b0d1583b9415691a2b859e8612c28951c2b820082cf4150e058704e5810ac1d960f8707dd8612c156a04b509fc8115435970e7d07728160239970f7104f983e74087910cb8704837c23e970f7104f983e740b3e043d0f928612a32970b3d058d816ec2c970be9050182ad2249718f1059e4712e30960ab48a25c4fe41cf9184b8dc582cf220970a870ec58161a2f170423081c46e2e0a460423073e4762e1396042b0765815ac08020a7102388134421a11c8b857b827dc1ece0ee7073b8115c26151b0b8786816d2261715610ce9810622a170a01050a814a438e605b48b05c28043de20f3c8905c2e3416ba043c8a05c2b3c1d9e1d090af447fce3ae60f3c8bf9c3cf416ce0de70bea83d9c17ce0af7020783ddc14260ef30cb982bca29e70f3d077982bcc28e605370773827dc3ae70a130709865ce09861c1888b9c3f441e711e7385008558408320a290e39c158417011473879e83ed43d660bb48fd9c28040a1e0b0f08b08279c17ce0b37024b85e823d670f030761815f235670b6706f383d9c17ce0f770e08442ce16ce0e770de0874c42ba51333850083f9c146e0f9107da82ed4162a046105c0448ce15ee0f6705b382bdc13ee0f67077386f4e1cee05370ae94774e166204708ae9c6b44140119d3850083cf414520e290a2846b4e2d820e128969c2cf4152618a48a69c10041ee20a2707938272c0a560ecb07b582dac1be20a7102388594e16a210d08d29c2cf413e60b1b054d8272c14560f87025382c9c141604f307b982a4c23270433073e47a4e1f96049b052382fa4169218928a49c104438d11893859e87e941cf91f1384f98528c1e321c6509d184cf4171e18128889c39f414160a47021583a9a24270b3d0543866940b0d1813820f8498a202709f30c71828f43dc60f7302258282c37621f89025347b8e144e052704e5810ac34720e3b0cd84638e1ee20a8705c38272c0a560f6b029d866c41be1196387b8827cc09120a450cc4828f224c718630b5a8123c31691863859e839f41f0e09cb0513851d227470b3d023e829f4151e0f8f05de875942e4a0be90724877522947173d0b9182a3c1f1e1fdc8b91c10041ee217c305288394416021c03071382c9c17960a2b070d8101c15360be90901814b22f87040107b88600c1d0205010778827c438060a2707138149c164e0f2704e582f2c08560a2b029583f6c13f60f87025382eac1c360407071d8161c15360b6b05f4837a424060b3d051e8720c1cfa04c9050182cb4145a0dd104e683eb408e11c83859e827cc097a0ba90754837243c060a4b07ae812943fa20e3902964780e13e60a0b072286e2224070b93090c4700e09e60b930b8e4600e167a105d08fe8272c16360a2706f483dcc0a86147488fec27cc1d9609fb07c38129c21fa04f3085e86de221fb0401059e8389c0a4e0b2705e5810ac1456040702c382a6c08f60a3d05f4837a42b7a058107d482e841cfa0a03079a863322b7b040104f9813041d820e2d0596827341d2610c08a5ec3d243b4a0e7c885ec3dcc1ba614748b9ec27cc1d9e133d8af482c6c09360a9b04e5810ac145604a702c382c9c1ee604f30749845523fbb0401059e8417433da0bbd0b5a82fa41bd2054307d483dcc144e0e2702938272c1796042b0765827ec094e040702c38160409820ec1051e838b4165a09cd07498431230bb0a4508e24417608020b3d05d2829941c3e0481075e85c741c4e0b2705e5828ac1c360407054d82fa41b920453051645c7613e60f73027983a4c08a6101d06e482fa41636049b04e5810ac094e058708aa4407613e60a1b070d8272c179604a707438455233db0401059e842b434da1475051382c9c13960a2b076583e1c1536047b073e82fa41bd2196d850182b243cdb0f3505d08160234db0b3d04f98144c1e260abd0f8287594144e0e27029382fa413960bcb021583dac1c360407071d8161c080215cd07b8442b608020f71059e827cc319a0513078982af43e0a1d6505138389c0a4e0be904e582f2c08560f6b070d8101c1c7605870ae6c28f40a5a0a2d05608372413a20e3906f881224094918cd8906851d40a4e0b270215828ac0b0e0a9b05f4837a40a7a0401059e827cc144e0e2702938272c1796042b0765839ec09f609fb070383e1c138e0407077d811d41cfa0a4d05c98280c15920a2d02c0827341d420aa905d08168416ba0b0d0b1c83db2241b0f71059e851d4144e0e27059383c9c33f209cb05e5828ac0a560b8d076583dac1cf60f8705d583dec080e0a9b05b58546414ea0e7d05f48132417260a0305fe82b24165a09f505048374228eb0b3d04f983dcc09e60b930749839f41f0e0a4704e5810ac150e19548b5ac2a6c366a0a2b074982c9c09e518b5859e837a43f4a05430fec46cd613e60b1b054d8272c145604a705938282c1ba60f72891ac115409691c3587aa829b4147918358226814f2206b0f6707f3811422fab0b6707b382bdc1c251dd5859e827cc3aca0be906f4815241e52165504e582a1c144e1f0507b9813cc1cfa0e930523810ac32ab0ea708aac282c08960a3c8b2ac100414020b3d04f983b2c1c0e0f0707c3816041cfa0e2105d081684155205a9028982c4c1e2609cf05f782d7c1fe60f5f0f82812bc1f5e0b6d07138149c164e0ed902a282f2c08560a2b079d8101c0b0e047b051686394093e0de5025a8163417c6059102ac8641415ae051105738139c170118e587b8814f4147a1f4505c682bc413b91d65859e82c6c153609cb051583e1c164e1f05073e471961726)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa27052382e9c1ee604f31a10c164c4981242184f98289c4a8209cb0582841a27f8330c107c38111c148e054704e582f2c0856052b0735810ec150e0487057583a9c1c56047105388eb04383e04a49d60c27cc160a0505090f48b061e4e34c1029582daa69831dd30a69493061f2638c185058374c1cf930c1859e8288c17860e7c97a0c149c4a82042b02c4854c256830e851140882040a4e1ca10215854c24a830f7105138149c1396042b07b5838ec394219c09320c4c6c082d3a41821983dca54830a2311404c906348a0ab69120c13a4660204d907ac83cbc08be052f0278837cc17c6045d052e815741e3e0a6302c8861141d1a1131025b4d60609e20df3077c827e417f2056f05888164414c60e59022c859a416ad328185108466a45030b3d04f9813cc1ee60f9302c983f4c146611129040c2cf41ed60aeb04e5810ac144e0a470d7f4cc0631fe0f25051282e7c091e0b9d05c783d3c09de1f7f0e5082c8c1ed609cb058d82fa458020de89100c11bc1fde1ca09600c1004167a0f6b05758272c085605bb05138291c3e0a04f307b98100c0a860e7d05d283e941e691aff827983dcc1f260a33073e463fe2bbe0f790fbfc280409e20df3022e829740aba04cf07cf8117c0abe0f1f056582f642b5d147f89c4828f230ff040104f986cfc3b7e0a0b076884b123b7f040104f9854fc1eba0be109628282a357f0a3d05438272c1f0e04a708e2839f41ec60a0a8d9fc3dc427be09f28e9fc7f7c1ee1153f87b8827cc1eba04dd05058129c174e09cb0295837ac13d610ca8fefc3dac08360a8906f844f7e1eba04dd0a484577e083e11de8cefc1544157111df85cf85b7a3dbf1969073b45b7e09de0b8f0a4f83b141f8a0b9d0faf4437e1f021fce8fafc502c14be19510e8485724094e0ea702d38272c08560a2b050d816ec148e184b05f4837a4091e0b3d0f4986a7c3d3e0e7d0b27837223d3f04010cb682cf2353f0401094c83d243b49149f8267867bc08bd109f820082cf40b020e55079a83f941bfa0ffd08184447e148e184b0f494587e1be204dd051e4487e25de0a0a8e0fc10041ee209f30584837c416a20a3d02c08292c1e6209dc8cf7c123c173a178f056582f6438dd12ef87b883e1c148e09cb021582a1c15d61fab051e44dbe1ee20f8705238272c0856043b05758670234df042b05238612a38df0f9f083783c7a30df05050704441be140204f106f98117414ba055d0ad7c4cbc13c60a13057b837dc1ece0be705b3816dc1c2e048d07468114408c216ce8997c2804369e17cf07d18384c1dee0df7057382f9c156e0e17050687b3c1f211fcf874882e022f9f0f3d02be86b3c1cee0511081a4673e1f2204510f67c3a442d9f051105c046b3e14020f3d02be86d3c1cee0b8107b383a443c711b4f879e82d9c1bce0f6705f382bdc1eee1ad28b27c1004167a0a9b023d837a417d20b43076083cd22f1f0401059e8403c08920f010540826f41f7a1f6906e782c6c1e36049b054d83a6c16461f1304e582f2c08560a2b029582aec1e7605870593829ec1fca0f730e1a83cd2201f0a5f02af85fde08020b3d059187c4c276e1fb709bb82fa41bd204030564813cc144e0b2704e5828ac1d96047b0f3644dde13e60b1b024d82a6c1396042b05158129c0b0e0b270a3bc13cc1ee60a9308aa47ede167a0a0307fe86192276f0b3d090984f5c1bd212370a5b83ea4362e0e7d0dfc82cea296f0401059e8455c0b020ecb07158272c0a560b3b05138151c1fca0f730ad2839f2246f0b3d02dd811ec13960a2b07c382c9c294a0e7c89ebc3dc413e60b1b024d82a6c3aca09cb0215828ac366a0f07071d82c9c17e604f30d2984d5e151604a5051e8122413b91157859e8415c17d20a9b0eb2828ac0a860b2707b94415e08020b3d07a483b041e6a0b43073e83e1c088e09cb05e582f1c144e0ebb027983dcc1eaa0b53053684b4a362f0401070082e842bf11517859e827cc344e054b05658779c08fa0a7d02898102c1f1e0abd05de8137c1ef212868ef3c2e7c274e1ba7020f8739c0b1e0b4f0dad8732a39cf1787091d87d9c204e044e8fb3c6d6c0abe0b230c6381004167a0b230f89844ec378e058102dd829ec1396052b07c383a6c24d20e7c8dd3c3de40abd13a78b5383de41cbe051f02278373c2a3516a7820082cf4214e0ba507d287a64166910a78d938163c169e1f9a8d93c649c2f0e151b0c138113a324f0b3d04de85b64089e151a8d13c2e3c268d12278c1a815943e820e868c13c2c8c2f8d102785918631c2f8f1213029e46f1e167a0ab5025a83f9416760f3b04e582f2c1f0e0f1b073e82d0c1bd118c78b4c87d1a218f1419057947d1e167a049b07dd8592a268f0401059e8611c174a0fa507f78287c1c3e0b3502dd8661c1f75184787a786a1a208f09f302458154a2f0f0dcf07bc857a41636049b0cc3c272c085604a70b43c161c32551a87852f86fea250f1107020082c8c09e61d65051382c9c13960a2b0765811ec313605808883c1004164604f30eb2837a4164e0ba10515811ec09691ffb85ca82d741cd91bfb85cf85eac173a133b0ded8389414f21ebb09d086eec32f60401070082b94156a0b3502118612c1eaa1d990223465ee08020b3d0a8281604273209cb07c38612c096a0ab502aa813941cf91bbb859e85e2c22b2184b073e8139415691ebb87cf82a7c175e0e9d0e64472ee1de60aad050782b9c08ed1f3b85318384c37521844899dc157c09960f790dad814f22277175b04e582c6c0b76189a891dc3b2c1c5609cb029582c6c0b760547096d46f6e36b615db04e585d6a2bb70b1b02dd84b6c3db70a47021586b6e1d4e192a896dc2cf43096194b06f4812d416860e7c8badc129c32551b5b820082a1c0b0e09cb021583b2c1f0e049b07dd8612c156a169b05f483b040b011f9b8a8d87d2c39960a870dfc8606a2b37056505164666e1c9217e888cdc3cf415060a948b4dc100409360fbb06f482e840969189b820083de416460ab5076082fa226370ae7055b828322a37) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe7d05998294c1efa0e850818874fa6eb3040106f582a1c0a7a043d07a583f14453220590d9f495660b7611a909d04a566173a365902c682c7c5cb3044d0fbf4d96614be3c58932cc1594244e0e2d0ca886c841ff53c5985c78e4642412269907738285c13ee3398902cc9fc40942058097ccc38b409260551077989aa416e13399850083cf4169a1ab307c88284c1c260e9104f182e040afa052907018fa224d3304570707855844a320418914cc2cf41e96195102538169c13960a2b02dd82dec150e0ac702bd814d4087a23f1053a86cfc1efa0ba30208813d24a332af1079e4e4667bd22de902478107c09de0b1f05cf8a4241e9e2a1991f4810ba6433040107b882cf413e60a41022082cb41bea048b027e8411c14160e7d10b482d8c0a66185d06f848fa6674204009ef4cd7a45bd30a1d058f4d7a6091e0f4f02778107c173e042f058f85eac2a2e0b2505a6854143efe1b6b1ee44f3a635321a6f15c44d3a614163bf1073e4e3a61fae0a570985887c4150a1e2097b4c2f6413b20a2e93b4c10641fd22b6987148b22266d30bb7054648da61d6605b1086383bb26ad327a10c95816341f1a16de98b4c2fd41d292169856887fe27cd30a49029c4b9a60aee0a8d057382eda74d30acd0a384a9a61546058a9934c2dcc09fa0f729e34c122c1ee92c69859e827cc17a604331434c282c15260e7c9034ccaa41f0e0a4702a38272c0856052b073582bac1c562aa896d4c39ac330e056a92d4c2cf4684209f294d4c28041fce0a3707c883ad41d221cd09354c125c17ce0b0e9554c1074781132a9859e827cc458204f307b9810cc17a60e7d05498282c094e0ea705d38272c0856052b073583f2c44113d298531861125a5318e90818837d472530b4106e84a4a61396042b02c3887227c531b6b14784b8a6167a09e5027e828b2745311f90a3a4a8a617a60f731114c10041ee20b3d04f98282c17a60b7305c983c8c16aa058307b681434238a0aa102848111409213dc989d08c1245d1135c987b4855824b930bf30f484e7261c5a0a2d02298374243930f8d0bad4fb2617a60a0a9764c3e34448136c984f9813cc1ee60e930f344cb261d261b3e9164c2cf413e60ecb07e5838ac1396042b02958289c1d4e05470925813cc1ee60b9307498e30246930b93073e4f5261ea2186e96a4c2804176a0fb506ea84f4252930e37057382adc08ee0bf70b7483fd24c930a37059b83d9c13ce0e77028782f6429e53449854f83a7461e13849820c8674c1fd13049859e86dac0aca1ad9059a83df446113b898d42812e257130401059e87a6435320ab5025a810ac14aa0e5507e58291c35953e89978483bca5d130401059e82ad4096a0ae50272816040aaa0e7c9644c2da40af9348987b5827ac1396052b054382e9c32a20e3c9784c143c13ce0a57020c4ec26350a19de9584c138416c205809184c3e0c1cf93d0984f98282c15ba11c49284c60141cf93909859083ec252130ecb07e58272c08560a870d6d4d826167a0f7305b987c1409fa0b529104c27ac7813047112f8829c268130f3d05cb8103c08320ef305798120c3d812ff184f0838041dc127f187f085ea277e30aa305298162a67e304330fdc48fc61bda120b0c4c4b7c61d4610309af8c104430dd25f1820083dc43ba6165306f8487c614020f3d07f4810641cd20a690ea84abc61de60af304e1864c279e309c502c54b3c64f421b6b05928612c51e3181b029e4c3c65ee20eaf05188d7825ee304f106f9828e4173a045d052e839740aba048f05c783d3c09de041f05cf8297c0a160bd91c0882c7c74622b3102178fec43a520ef3057989cc41cee0f67057b86ca414253fb185008e6c41cee118507b383edc15ee040f050985aa414420fc102564e6c638220f6707fb892c41dce09f707098284c37820a0f028782b9c13ce0e97052b88f8249630f3d022b8383c1fd20af30a10855c413860fb29398c7fcc306216309598c15e46c6204d907ac814bc1e5e211107f38385c1ece0be7073b837dc3b0136319f088f94448613a3185b38379c1ece0be7057b8103c1eee1e709218cb3440a5e040507248447c08560aeb05cd8296c1c760ea70ca88129439920baf07b8827cc2112058505c2838641be20a0b024c8666c29260de1025183c7c4c8204509668c28043e760f1f13d082fb41d3e2d11022883e441c22255105c082d9c1bce0f6705f38103c1eee142092a8c280408c20eb102b886bc415d93e519b288e044163d3651820082cf415c20f6102c083b2c1b960fcb07158732413960bcb0215814ac175e0b1b056d82a1c0ab60b9b07538151c30962a910297810141c9215c907748161417520eb90d14839f41ca605389548c3c643e760a19078f8113432560bed074f8b4441f220f110b4083cbc42220b6706f383d9c17ce0af707bb876025a230fe7050b83d9c1dce0e7707078508242231f8105004f84608021ca107b582bac1396042b058d83f2c148e3811058f8ce845fc138118bf9848cc26660a1307b3842ca5fc30401059e8612c3a320be90a5e837a247c30f3d020c85c44259135e18278837cc08ba0e5d07578134c39753ee18782840c416ea0e089370c291c0a4e20e09570c2d9c1bce0f6705f3828dc1eee18b09270c2a7456c204509470c67e422b220e18925813ca7ec309f31fd08ee84147a206105b94ad861fce0a1707b383b9c16ce1bd29ab0c280413de0def073782dbc17b20a9d1230828dc0a6e0f67077382d9c142e154105c04b1860a6e346187738285a48c30a0105da852c41daa14009030c63143dc53fa184f9828f47742111093d0c11343f353ba185828168c0b1533a187b08491247430527021583bec0b0e0a4d029e4e68613e60ecb07e58272c08560a87051383a9c28ed3aa184e48166255431359055c4ca86156e0ff49150c3b040b313ca18293810ac0b0e0a3c9250c289c0a4e2f4104e5810ac088a0f8507838161c13ba0a3c9590c27cc144e0e2704e582f2c094e04670c748282a52430b3d04f983dac15d609eb04e5810ac0a56) (ReplayFast.packedGroup 6 0x25591e26814f422b22909054383a1c618209cb05e5814d41cf60f7b11464f136144a22b49626c10041ee20b3d11c682c8409620f0902c0839b408820541052a82bd413fa0e7c91c6c100416da04a1184a4d6364c1a0b3c92c6c10040aca183512ac814d4150e04a104e58160413f60a410fe889962451b0b9502508a252591b0b3d19f88e8343ff5388d84f98282c17a63d089046c6c2c08253f0d850083fa40832330d02b4828a42801330d93b483cf2461b0f6b05758272c08560a27052388432521b11590cfc8843661820f731634813ca6c1b3e151b124983608663a0d93fa839f2541b0401059e827cc1ee60b731bfa83c8c1f0633f10736829d4367e048b083c4dfd664d20b3c93fac27cc17a62c6915348282a47eb2a550e50899525beb124b07d483ba41e860f5907714c7d608020b3d04f982dcc09e60bd302198282c1cfa0f7d057e8ddd41d0e0bcb05d583dec080e046704fa8e8d416593775851e8c594175a0a670da08b8a246eb0b3d07fd82a1c144e3dd5051e4e5d6148e1f011e6a4c5d654aa3cd509254f9d6167a09f3104a8c6d4456a11590cfc86a640a7a3a29021582a1c1d0e0b0702638272c17960eab07b5839ec09f60ec712da8b1a409fa0e93191a839f24b6b0b7305e9810cc756931b5825382e9c1396052b0543827ac2d413ab584f98282c6e6a22b582c482f1439420f6b05758272c08560a87051383e9c148e3fd49b9ac1004167a11590cfc86a640a7a3a29073e810ac1d0e0f7d057e83eac140e0bcb059683dec08ce2d289d1ac63a420623928991ac282c0b060f8307ae84b0453aa0bcd05d18428454520a749feacdf5465920fdc9beac2cf413e60b73027982e0c17a634e89eeac2dcc09e60b8305d68b8a41cf929d587b8828f41cda0a870743810b413960bcb08e282fac32c633c49e6ac3dc413e60f8705238272c08560a87051383a9c147a04dd07ae837c414160f0507498ab9416e52d5587b889594474a26e1021583fac0b0e0a67051e8fb843a81265588ac8492c44c92a558575827ac0856052b052389b8476ca0ba716344a156089a2194982ac16c40ae1205587b582bac13d609cb0215814ac144e0a4705d38f656618204f31f3283dca4b2b343902004e6561e7a156115b481062432b26950e508f8a422b230c0934ac2cf41ed60aeb04e5810ac0b760fcb05238476461822508944ac29d4612b2b0502c04825613e621e50e5083dac15d609eb04e5810ac0a560a8713708ed94714a0ba707ee83a4c08961d909f0ac14947e492e1584f9811340aca12270716828941ff6040704e582f2c1e0e0f8702138129c17760e8707138c3046d920fdd07b9814d4089609dd07ca83cca6bcb30c11d1449796144e292902934a7963dd2058698f2c67e4450121e5870e8a1927dcb22c911f48cde26dcb0e05050549b9615b604db08244ab9608020b3d059d83fec150e0fa7029e828f40b160bad0516814b415820dfd02ba8379276cb0a471b524ad961f260593059e827cc08660bd30889495961d2623a49cb2cd994089a0b1e98b2c3dc42062161e9f32c2cf454ca09f29b32c2e3c163e048f1b124a99614660fd314344899633f228e1029e83dcc150e1b2116344a1960a7a0a8702c38272c08560f8702938492c74512ba585ad8376c7d8923a584f98ea94141635a585e983d74147a0a8702c38272c08560f871b52c149c24960f729d52c129c1d4e09cb02158289c148e38a509258e902714b0b3d052388d244dc120a591f485eaa7e4b1ca11792c3dac15d609cb021582c6c0b760fcb05238b49647d23b79096d49496143a159b02b28be62624b0fcb11f48447a7c4b0ad910f84b89615963a249b12ca42447d22cf09d12c3e7c7df2059d05ec82b342fe61fb30a79839dc1ece0a01028b828dc16e20bb507da83b5408420b8099e2cd7c41be123c585b38379c1ece0be707bb8d022738b1701020c4a7161ee20df10598874fa7d8b0fd905dc4bb165fe204009b62c10041ee23085029e86a64150e0e871b22810ac13960bcb058383dac0b360beb022d8119c1c322f051102837c40b0204dd05988148409421d3f02b68131432c60fb102168ee826c8b040107b882a1c1d0e09cb05e583dac1cf60beb07bd829d45e0a2b0506f88160409ba0b3102908dc12770b040107b886a640a7a042b054383a1c140e09cb05e583dac0b360e5b07bd83b1c1432230502c08148416420f211c4283ec41ea220849c42c1094098a0a589842c38944a09208586f8813746e092f0582088f5226e0b0f7106f883e143a7d2b0582008110453f12305820082cf413e604411efc4941608020b4b07a583f1432a204a704e582a1c087a1b3f0c3f83d4472112205820083dc408820a4107208f5241be20b3107d881094138a04989bfcc10040a42049102c082cc414820fb09efcc29040a820df50596827f432c129f982a0813d263f31eb10c008b5227df3397913bc4bbe6170a0a0a9b7cc280416e20571021883ac4170122f989048fde428422699028783b9c13ce0dd705eb8e3a27ef31d290904850826ef30ea70b4349de6169a34489dbcc1634089a2ec899bcc95e45af20b4d11204b5e6089a05651e1c495e61f1a17aa9cbcc2f6409e20df314ac827b4173a0a5d02ae8123c171e0f4f02778107c173e0a5f058f812741d3e33b9148489564169a3bb90d5988ee27773042f150c8e8e26773058d172c48ee6169a13790e0883d9c0b6e1f7f0db5815945a722739059a88a646eb2053d0d6c8272c1d0e04a3073d82f2c1c260a7507bd837dc09ea0be706f08385c08a127398200828040b2a0e5505468437c0b012d3985ca888e416692539850b827dc08a20e1306f08128c1be92e398ce7828026c7332810500498e66b92057c9d1cc4d1c164a3ce8991ccac240801223982b2890e2787325590db58712a68730a4106e8490e608020b3d04f98482c16ba0b95054383a1c6912053504e582f2c09f60e0704e38109c094e0beb07bd8101c1f8e04670ca88c8640b020b21029083db40a1a0f8b05c182b8c1416)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe79075782ebc099a2b339f868ccce172e045707b383b9c16ce2533850b8b8e272670b3d021a8e48c1cea0f4d129182a7c5f460e9f1bbc814f408560a87074383d6c13b60bdb025d8281c160e0a4702638149c13960bcb02538399c08ce28e31689839f416fa0b9317a9816540b5a046d1bfa815cc098a09c505bc839e41efa0eaf05d7851fc7e1a11c505cb8158c1ece05b702464bd4e1e7a09f317f18a64c098a09c505bc839e454260eaf05d782da47e1a0b9707cb8115c1ece0ae70773816dc1dae0bf704fb82b4c57260a0b05e983d741eda0e4b07188158c14260aa50e8283b0c09192b9385968162c0aa204a307518384c0a5e0ea50b224a64e167a09f31d8182dcc1efa0efd05d6838cc17a6043905d78282c6906147f075783fe4160a3f0d029782e5c08ae0a6305e483d9c1dce1f8505b38285c42212d13859e83cf41d06043315098ec0c16e60443022983f641d5e208316094a84e1e7a0b79073c83abc58270baf1f8686ee41f2e057d057383e8c142a32a097f1c2804167a0e6505e68eb8c1cfa0de5021983e0416e60b79073c83abc175e2a9d1f86816d4172e0ed509384eb8e167a09f3025e82bf41bfa147502b98271417a618389471c1004167a296307328958c7a460e93029682b041bca04bd057e837f479e2147492b1c165468c605b494b1c2cf46e462c63073e810cc1f060a4307b9815cc098a0e9308628471258c70b9305164d18e167a2a9d075782de460460f83121183c8a5f470a01079e83c7463f20a37071b82cdc1e6e0f6705738279c17ce0b67073b82adc1e2e0e57020c83fa43ba20b031e5183f047e393ca3850083cf4146e0f3707b382f9c16ce0e77072b898e41701372384f9814f4150e09cb0253897247a4709f3050582f4c25812523854e8a48a72472503078f4a48e1e9a10b1020a8a5227c4709ed028e83fb41c3a306c9d11cf1a413e52a238db5897946bc9222391408a904618216590f6d4908e167a0b93057e828b260471a9902158149c1ee62b65027949f0e578631c29de1c3fb444d92bc397ae83fb4083e0b9d024782e3c1e9e04ef052f8a57263870b9d1b4181634089a2f5d023983de416f20e7917b48117c099e0a0107cf810bc163e0baf07578aa747e1a12b905cb83e5c08ae0dcd07b382b9c1dce0b67076b82fdc142e09f7022883e441d220b81051483f44178205b507868284c08260ea515504910e140204f106f983be41bf209ef05e782abc0b5e3f0d05cb83e5c08ae0f67057383b9c16ce0ed7050b83e441d220b810514845ca6d072f5d023983d3c09de041f052f8f40a790704010590812c2690709f3022982dcc0a720bd31b724820e13e60e3305b9816e41d262ef89d81c27cc09e60f7307498fb227a0720dd02678117c4a072cdd027483764171e0df30585813c41be6045d052e8123c1c16050b058f867e422b2290916d489a740a7a31b51c168dde41d5a0a870743810ac13960bcb028d82c1c098e0eab07b5839ec09f60aab07bd8119c4e7a04c504e2813e416f20e791ac683abc175e2a9d1f8686ee4172e0f97022b83d9c15ce0ee705b383fdc09ee0bf7050b827dc52fa0a9f054e852c252fb0dcd06ef8bb14159a0adf04ef8c4f41f220451071f837840a7e0b3f079f812fc617a0b5d05ef83dfc16fe057f073f829fc08fe0fbf05df836fc137e0ebf055f8a6f41d262cbc94dec2cf413e60a0b1c4682d8c0ac604e3073e8104c1e5e0b7d10888398a597b3bf11dd0814bc1d920bc9076f4c2f614ea0ef5027a8128c1cca208c939ecacf4507a3e74959ec2804153e0a9d05668938456c2164107c88ab843f9d313d879e813fc15fe0eff07ef827fc1ce60dff05ff83ffc087e0a3f09ac816cc09860412941ec13e4209630dd1aee82d7444520e931bea8ee841e8a0f051dc28dfe4538935dd820083dc414ea36c515828160409420b2107d883d441be20a11026e813d41f9a056c966ec10bc091e0b8f181689a7251bb396507e74c37633f23a28906ec123c7ebb275d17aec133c6d3a045e93aec2e3c5aba0a5f05ce813bc7abb216d10164b57614be04ef05ce89a7272bb31751b564a5760996269c98aec133c08be04f106f9829741cba0f0b07cf82fc41fe20e0b02858157c1d3e042f171282b2c093a0dd90e5088da41ed60aeb04e5810ac478a22f9090483fec1bf60a9f134c87f444a4a0ee71b0e82c7a6d3b2e2502af49a7644da389d022f4aa76146e0f3707b382f9c16ce0e77072b8e122713b0df305ec82c2c4e39209d887c827ca7e3b0f1d05b84bc76089a21ad142a49c765a3a381c9d8ec39dc1eee0f6705f38379c53512d1d826783a7c1e3a11b1051b814dc1ece0ee705b38d876142e19b8930ec27cc15d609eb0215814ac76ca26e11c5282e9c2ef1381d8267813c41be6045d072e82c7c1d3e044d142a8d9b442da042f14f6828941cf221ad1cf6c83b4175d29ed9fb683a240b121ca107b582bac40aa09cb021582ebc0b560dfb052387f446182292112ca8b85441db2e6d054f4fdb6435a11590cfc82a7c61820b1d0279899b409260baf18f283abc72db0a311ed6843c41559216d82268a9b450a92e6d858e899b26cdb0f791b06499b660aa15490c044a9b617122909191c489b613da051d070e837cc161604cf022f8c1b6163e0a9f074f876a4159a2dad0a38828dc1ece0b671b7c4f6b614620b7096d6c145c1e2e0f6704f3839dc166e3a6890d6c4564521230c112c64dab608020f71059e827cc5aaa22c91d5289594474a3cd51ad2813cc4dc223750d298389c085609cb05e583fac0b0e0dc7053382d1c1c360407051e8c594774204dd0745815d415460df11ac6828b41cfa27f104e8816b40b020dc916fa4e0b6165615a107954c0b61ef223f49016c113450aa31b516a68af3452122ecc95e6c2f14144a1ca107b582bac1396042b051383e9c148e358d186083dca5d9b1a99029e8456433f2290d021582a1c1d0e30c104e2839e414d60dfb05838272c17960ecd073d83dec08ce2c8d053a8d634589a057296a6c10040aca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38cb078e81354146e0f6702db829dc1fee32c7027682bb40b620bb291b3c280471960f1d051b814dc1ece0ee705b3829dc142e045107c8814441702046108b44c99e754a23a105268ec0c1df60fc302158e29250cf0b3d100d839f41f0e0a4704e5810ac144e0ea71d814ce9e09e20df302ae8d69a5b4f36a7079e4d69e09e20f3d06f98117414ba2b4714138ec9c6d4f04b7055b83adc1ece0ae70773839dc1f2e0e3702cb83fa4083238490a8582ca40afa0e151d63816d2764f0f3d09bc8a89c1ece05b71293828546b8d2527850083cf41fea040d07d1814440afa3ca305c082f540b692a2787f382a5c172e045107f481064709229470ee84a09e1e7a0b6702738379c1ece0ae705f382e5c096e0bb707bb81064651635c79963815f24b8f04f106f98117414ba0e5d02ae8382c153e252311634eb1e1e7a0dc30ab04cb1e15aa288a9163c2c7c518e042f15a3814bc09b2361a9463c13a4568e052f1da382f8c0b22193907464ed1e7c8e0f2e95a3c2c4464823d2891a3c87c40b22113905b34d51e1cea3d0302268a372528f0a01079e8370425913e4785ac8911a5c8f04a51c4d86c8408753a4787148ee22548f0e7707bb83d9c17ce0fe706f38b8e2488f09f319838129c154e0ea704e582f2c0856043b05438289c090e0a47029e828f46182058d07c683dcc09e6044b02498d21c1c662b65026783e7c085e0f1f1e43c3abc56660bae9a43c27741f0a04a50202813c41be6045d072e83a7c153e0eaf058e8e5b2660f2d7b12838153c13de310706f74941e099e0f9f19fd8117a620f0f7104f98cfec179e0b6f07b789d2c1f1a2e6d02d7881541d0a2bfb028282c141be20a0b097783f4c1dba30c1051e8a7941ee52bfb92508fbea67f73afb021783a7c153e3e4b07c6892845cda0baf07428fbee094a043b04e583e1c7b293afb84f983d140a0a0b0502028282c25de30c1080983b74147a0e8702c382f2c08560fc702938d8241fa6042f1cf683a7a5af70f7104f98f46c461a319b07a2811141d0a0f85164d8282c1be20b5d16cd8117c080209f305a68daec0a9e09ef05e7815bc0b5e274b19998f6ec68760433178d8fc34155d3dbb98608fc3408320f87072382abc149209cb05158164c4dc936bb826783e7c085e0f1f05d782a7c7c96223b1860828d426f20f8702238391c301209cb05e5828ac15b60a2702838136c17f6043907668b8ec14e633331cca810647cd20eae971dc2db416e60e3102c9839c414620eae911dc100413e62adb1a1dc3dcc144e0e2705938272c17960a2b0235827ec1c0e0beb022d83cec08ce047b07668966c213e0e0105f0812c41c120b6d0260829540b32048b1b2d4ab6e13e6043305368bc6c1d5e365b16348122c70b60f8704e5816ac1bd60f9b10ad82f441c120de1022883f9c142e0f67077382d9c1cee04571c244856e08020be10720816626cb70b3d02798289c1c4e09cb05e583e1c08ce0e7d07518162a70b7040104f98b1a409160f8704e583e6c167605bb07d38427c1e6a0be111504b66e64723fc110344966e64720e351e4182db2633709f31c4d81414160a0a0b0d9f82f4c147a381b02c387ba46fe92c9b851e8f28441360a869c4dc12945e82043b104dc272c1f0e210c978dc2cf456ca04f305138ac8413960ea30c344f46e167a0ecb07158272c0a560a2702a38c3047342119307b94d86e09d20f791892810ac0b0e0ea71ab488fa42a0a0f8d1db54e06e167a1abf04f94c06e1f060e6c900dc2cf41cfa101907914dfae17a60433059e827cc28ea397505138389c48420e7d04e582f2c172604a702338b7c4141536eb859e827cc6fea0b93057e83df417a60a2d05d6828f4150e0e8704e582f2c094e0467050582c140b153b6b87b882cf413e60ecb06e583f2c1c5622c904e582f2c0856052b021d82a1c178e0a27024383a9c0a8e124b1cd0813cc1ee60e7d1634896a41ba6135705a94feae091e04cf0278837cc525609f906fc83a3c1c9e0a6f05778c32c1cea0e4d1f5589d2c179d3eab82748541449560e6f11f48545c09b20f59071782cbc17c635809255c10d46a561a9902158ed94714a09d30219828cc1ede05af1c65816c41f721a69051b4d4ae16de24e102888d582525704f106f982e7408ba0e5d02ae82e3c1e9e041f07058f32c085e35cb021a82b3472462523054f86a6408563b651c52810cc14660e9f05d78e32c1e3a1841182a4d72e163e39650a828829447d20f1f0bfb813641eb2052f07978298c7a521ba90eb44f32e09d23e4a9665c2d04142134cb873a83d3c7a0538cb878e8c7e25197209d11a44c32e15f20e4f053782bbc1dde2b4a93a5c13c408123e4a95a5c15bc77863d0291a5c28041e7a041907f48d7241f42057d07c88b1842a153e4b8278837cc08ba0a5d072e815741e9e041f05cf8297c1c16369d02398132c7c463933058f8ae2c1c9a340b19c582a7a57173f5d078f4ce2e1e7a388b05b38139c1bce0f67057382f9c172e04b705db83ddc08320fe91d45cca2c5916057c9945c3cf41f460a8307fa4b22e1e7a09e306e181232711729f318454a22e13c6048c9845c10641fd22373075782de45c1620f307b3839dc2c623e250b05814bc1e5e0baf020282d641d0a2f4111114b82e14020f3d024a83c54170235c902b083e845cd2057c9a05c28041b9a3ab3178e83a7c1e3e3f3315118393442e629f3020c83fa443e60baf02d8815a417020a2113d94a7ce08ae0ee71299487ce08320fe911b983abc79e60e7707b3810dc6c7220f29e79c58c47c4a052f07978101416b224a11111483ce14020a97025b83fd4081a0a6307d1837041651237385008e12414521e7302bb82e0415ce0fa119b4485ce1e7a0b6702738379c35660f67057382f9c172e0437025b82edc1eee04191b1c83fd41f460fe302be83f54091927b3850082e044b66041907f4837042c161edf0206496ce14020f97052b82b9c13ce0ab7078b839c41382040c9d59cf5746ef2053d078f810ac150e0a4702938272c618204a71d818fcce16f2) (ReplayFast.packedGroup 5 0x295d1bea8d63417260e93073e8282c0b060e4a9f97c28041ee204f106f98117414ba055d024783d3c083e0f9f06f882d344c3a0bd907b582bac13d6042f04e5810ac0a560a87051383e9c148e0ba712e78d73c1e3e30c119998ad1c548e1561020c82c7c722e2da7129388d2c14420b809ae7cb79c167925cf9fea8a572739f0b8f052f83d3c5eba047305cf82ec4091e041f022f82f64719e04cf07cf8d33e1e3e0e4d1acb4e33e699620dd05c68a5740b1a397511cb810bc099e040107b882cf413e60f9f177b84de453ee0f2f1d478371416b2052f1b4788dd413960ecb07b5839ec094e0a7518fa8389c0a4e0bcb021582fac08ce0587051e813741eba0df1050589fc438623ee102c0839f413a20e21074183abc390204851ce24da3e167a3c8f079e4ea3e167a0f3d11db8dc3c791f0b930229839f41d5e0e8305e4812140afa0419023187e126e1f040107b882cf413e6237504e583b2c1ed60e7b0253829d463ea0e27029382f2c08560beb0233838ec0b0e0a3d026e83d741be20a0b078289fc420621c311f70812940b0204a3073e827441d0a0e21074183abc175e1c81024287e147e1929f791a38164408ae346107c84bbde08020f71027882cf413e60df3077c837e426f2307711ba8272c1d960f6b073d8129c14ea31f507138149c1796042b05f58101c08ce0587051e813741eba0df1050583c144fe210310e188fb846b1a058102ba839f413a20a2d122183eb408d22ba4983bc2cf41e7a049305c98114c1cfa0aaf07418e91c0af923b78278827cc1be60a5d02ae82c7c1e5e052f09bc8ef5c1d4a2b37054383a1c0b0e24d704e582f2c08560f45058281414094e0407029386cfc141625e705e98dbac70352b37851e813741eba1bb1191b88dd47f2e09cb02198dfac175a0a6d07b58129c40363d2307518ddd2646f0b3d079e8124c17260e930229839f4367e0eaf0741810440afa153f07148ec2277af0b3d079e8704435660f6702db8cb1c0afa0b7d073e810cc75ae0f45058281414367e381a9d6bc27cc49ae0a3d1fcb8955c1eba0e930c484935e13e60a8707438161c170e09cb05e5810ac0a5604a702338149c0a7637d5025283a4c3189255787b8827cc147a04dd07ae837c408223f9707498114c1416153f07578129c1da21c8b04e58384c14360f9b02518ea827f2f237505b98272c1c4e04a705e58119c7ec12397930e8e5727b2f0f4f020f8d65e432e0f7905bc839e4790e042e90cbc971c1b9a04f106f98d79c08ba0a5d02ae82c7c692e3ee502174d25e4c2e333315a38a91c1d3e052f11a3810641fd20f2f05ac8e45c46e6160b075782ebc080a0e8517234e45e1e7a0b67027383d9c15ce04b705db8ea2a4c2f333315a38a91c0a5e234710b9810641fd2130b0797829242c160eaf05ac82ebc08a6040515a083a1461821e8904e884dba5bcf28cb02794d79e086a21e692f3c3dcc09e6043305c98a19a43cf3fab0278837cc674e0a5d072e815740a16042f07068c99c1d3e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x47302658eb7c086a0a9d1bef816341e9a3bc31c914df7e140225df0c588ad8455c20e3707c882b9c1d22177092efc28041cee0f771d8e83d9c17ce0ed507db8379c36e13adf9baf811cc09960b1f028e8c37c7996058d02268cc7c1e3d30df9baf811cc099635471a674dd7e08be055f05658f57c099e0f9f13bc4f57e1b9a319f04f6838741bda0a1d0247813bc08be04cf05c7813c41be6369d05ee83e7c173a0a5d072e82c7c1d3e055f0e5082f64159a0acb07b58992446ce1fb304e583ed41e3e14f305bd8399416ee0ee7129c4c67e5d3e04cb07928bd725d3f04ef05ce88c7c144a045f024782e3c099e0b9f07cf8297c6d3a2b1f023983de41e3e042f06ec89d2c0b1a3d96958fc39d44f85331f873a8f65a463f39cf07448162417120ac505e28149414be316f05cf8133c08be041f07a782d341f3e0b8f079e8c07c0abe33b9056582f647ddd301f85ec83dc41e7a048f02af837c415960f6b07758272c145604ab05bd83fec150e0fa702bd883bc7ddf0b1f02ce87ecc29e60e7707b383f9c086e0a37057b811441f6a0e130b208140c62d120ef97b7839d43efd2f6f878f8bc940802315d02b283f7416ba1b3f053a8e88c774204f5166582cb262df0b9f022f8133c08020b3d05c78fcbc1bba3faf05d2829941e1e0481110083dac139605ab07fd8e7227f5f048f07b8837c41ed604eb0575827ac13960bcb0215814ac15f60a2707d38159c148e0ba7070683d3c167a09f31ae78c304149a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbc505128149439420f6b027582bac1dd609eb05ec8272c1796042b0515814ac16360b3b02dd82dec1e8e0a2707d38141c1f960dfb0523815ec174e0ecd129f810d4647e0f1f134e8ef0c6b1a2a55150683dcc6fea0f2306ee8c06a4a7f375f026582c7c0a3a2d25102a88c34085e0baf173683a7a547f0bd91e1f4c8fe6ebe047312914f0fe6ebe) (ReplayFast.packedGroup 1 0x8be04f1059e837cc7abe375f026582e7408ba0e5d02ae83c2c091e0b8f07a78133c09de041f05cf83e7c14be0e0b054f8a8fc0b12)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| neg 109 ||| pos 116 ||| pos 121 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| neg 109 ||| pos 116 ||| pos 121) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| neg 109 ||| pos 116 ||| pos 121)) (b8 : f 8 = false) (b32 : f 32 = true) (b46 : f 46 = false) (b48 : f 48 = true) (b56 : f 56 = false) (b68 : f 68 = false) (b69 : f 69 = false) (b72 : f 72 = true) (b73 : f 73 = false) (b76 : f 76 = true) (b80 : f 80 = false) (b92 : f 92 = false) (b96 : f 96 = true) (b97 : f 97 = false) (b103 : f 103 = true) (b109 : f 109 = true) (b116 : f 116 = false) (b121 : f 121 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 92, 97, 112, 136, 138, 145, 146, 153, 160, 184, 193, 194, 207, 219, 232, 242] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| neg 109 ||| pos 116 ||| pos 121).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 112 ||| 2 ^ 136 ||| 2 ^ 138 ||| 2 ^ 145 ||| 2 ^ 146 ||| 2 ^ 153 ||| 2 ^ 160 ||| 2 ^ 184 ||| 2 ^ 193 ||| 2 ^ 194 ||| 2 ^ 207 ||| 2 ^ 219 ||| 2 ^ 232 ||| 2 ^ 242).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h112 : (2 ^ 112 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h138 : (2 ^ 138 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h146 : (2 ^ 146 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h160 : (2 ^ 160 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h194 : (2 ^ 194 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h219 : (2 ^ 219 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h232 : (2 ^ 232 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h242 : (2 ^ 242 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h92, h97, h112, h136, h138, h145, h146, h153, h160, h184, h193, h194, h207, h219, h232, h242]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 112/2=56 by decide, show 112%2=0 by decide] at ek; simp [b56] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 138/2=69 by decide, show 138%2=0 by decide] at ek; simp [b69] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 146/2=73 by decide, show 146%2=0 by decide] at ek; simp [b73] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 160/2=80 by decide, show 160%2=0 by decide] at ek; simp [b80] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 194/2=97 by decide, show 194%2=0 by decide] at ek; simp [b97] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 219/2=109 by decide, show 219%2=1 by decide] at ek; simp [b109] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek
  · rw [show 242/2=121 by decide, show 242%2=0 by decide] at ek; simp [b121] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (55, true, false) (by decide)).mp ⟨i, (coord (q i) 55 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b69 : CertH5.Sinz.extAssign p w 69 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (69 : Nat) = CertH5.slot 4 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (4, false, false) (by decide)).mp ⟨i, (coord (q i) 4 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b73 : CertH5.Sinz.extAssign p w 73 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (73 : Nat) = CertH5.slot 8 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (8, false, false) (by decide)).mp ⟨i, (coord (q i) 8 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b80 : CertH5.Sinz.extAssign p w 80 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (80 : Nat) = CertH5.slot 15 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, false, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b97 : CertH5.Sinz.extAssign p w 97 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (97 : Nat) = CertH5.slot 32 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (32, false, false) (by decide)).mp ⟨i, (coord (q i) 32 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b109 : CertH5.Sinz.extAssign p w 109 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (109 : Nat) = CertH5.slot 44 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (44, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 44 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b116 : CertH5.Sinz.extAssign p w 116 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b121 : CertH5.Sinz.extAssign p w 121 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (121 : Nat) = CertH5.slot 56 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (56, false, false) (by decide)).mp ⟨i, (coord (q i) 56 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b46 b48 b56 b68 b69 b72 b73 b76 b80 b92 b96 b97 b103 b109 b116 b121


namespace Packed32Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1e540e55032a86950295404ab0e2a0ffe831541ff808ab81ff06ff410aa0bfc03fd002ac3bf81bfa1f9502fe0cfef07ca04fe81e5403f8372a1efd83bf00e540dfa1d941afdc1b2815fa05950cca04ca806561e940e95034a86a502a57c052805fa1c950e7e067e813f60c9404950c4a863f068170502047e808141808080a0895803f07df40ff21bf80f7de077c1b7d05be80df075f41afb02be0cbe825f402f83cfb839f067e40cfa1a7c0a7d013ec38f813f20c7d0f7c023efc30f810fa06f90d7c0d8a80be6007c1cf9058a874507ef707de03de833e4377831f20bbd803e00ef41a2a1f780f79e1dbc07790dbc836f02de40b7b01bc0cde875e41378322b8245015e4037a1ebc0ebd035ec3578157a02bd0e5e0f0af832f012f4317a08bc00bd0f9ec1e780e7a1b3d059e019ee01781d3d069e839e014f4327b049e009e878f40c281c7bc0c78347a0a3d011e0e1e830f6043c083d050a800f07f7707ee03ee829e404f037bb05ee01ee8777438281bbbf871e0177433ba0c781879003cc13b803ba1edd0fdc07dce07b81bb9040a83b701b7435bb056e05dc80b7407703b73c1b700b7219b90e6e066e8137618dc08dd006e87d703d7703ae04dc806e41d700d721ab986d70005405721cb80b5df01ae0eae832e41ab80aba195d8257005743cba04b818b9c01703e720f39072e032e86ce60b381a5d052e87f900ce780970717418ba045c085d002ec3a703f3a0f9d03ce0dcee0b9c039d0ece836701676199c0d39029c864e03f97e0938099d03f286f90067402730f4e0f1c82f941c701d3b81a706a740c721a380a9d014ec393807ca0c9d0ef206f2f02f2024e8627414700472089d8027070e4187204381f1dc1e3813ca0839038e001c87b961b1c1fd907ec81f603b97c37b017b20b1d018e01ec877660dd806e50e8e81760676704ec068e807643db01db2051d81b606b64323a091c0ad9e02d81cd9008e83360136431b3006c0fac83d640eb036b382d600d643c3a1d580d598156038740c3a19580959fe1a1c0a1d00ac8796008741cb3032c0d2c8296404b038b3870703074083a081c001d062cc08b010b200590fcc0ff6f07f607cc81e640fd837321ce582e600e643b320d980599c333013321bed00cc0f4c83a6606981a99054c80a607267c193009321899044c004c87c660f180bed067280fb01397038c0c72877b43630163208e580c6074641bda00e405ede19ec0d19028c86460246402330fb20f0c838640c3013db86860286404321c180c1981060206400321fe80fe9f81fa06fa403da0be803e90f76c3bd01bd205e907760cf4e09e801e90f7483d903ba40dd30d7403b282ba405d036cbc39d016ca0ce903760d76813a603640aed0c74823a003a70eb206b287da41ed005da076986da02da40aca03681cedf0eb40cb2835a40ad032d20969805a033b409da18ec0965c3cd01cd208ed00b20334869a60a6802690e34831a011a7821a001a401da1e641fa90732c3ed80cca0fa903d40d32e0f6c1ba905d481db0299603a802650e3286db02db7f01b60eb6835b43b501b5205a9815b066a4135201a80c65c3d501d5206a90cb604b6805b61e6c1aa9055480aa072a7839b019b434da0a6c026d0e36c095031520c6d02360454e00a8086d003687eb03eb40f5b0dd605d68119407583e53e0f2807290d94876b036b4165302d60cd6826b403583d5b804a03ab40d5a1aac0aad07d2c0558395a1e2906560714f03140d14828a40f4838520c29812b010a41052002818adc3748174a08ad00560f96c1f90074a0da507960396fc0b48334a09a50d96059680cb601a41ea50e9683a901f270de405e480f243b901b9206a5834b02a940a5a192c02a5e092c1ca50096878b038b40b9306520316868b4145833938272007243d920ec806c90d64c1590319208c9006407a4f81d206d241692022c1c2d01a4c1858085a082d00160ea4e1fcc0fcd045281f3002941a9302a40ca483c9412900293c3798179a03cd0ee60f248373605cc07250d9286730273700e6072487b340c901d9b05920d24829240d98359bfe02481c49056680b307334199b062402248133431981093801207e241f1207881b8905c4c1198064a1d2506920292f00660c928249407103b120d89804907d340b1219880989c03103c4a0f4d0f440712818960e881a25051281d301a27c3510151202890e440644808960488188904448709030970da605a680d343a981a9a054d86c20653416120308094de014c1e4d0e848393034240a130c840484804243c101c13818206824141202081c090604c08480c9a040904040004fc34983fe20a4d07f803f886fc60bf003f10ef8837c017c70cf8012687134189813e2044d821303bc40de21af00af1e02f0004d0e78833c07e3409e307c603c686e34171831e380e3023c41f8a07c400f10de2c17883ee20f710ec603b8f86dc0171416e203701d7106b8c13880ae2097100b806c6e1a70058d0538809c071c408e307620c38821c43318131bc00e03f620fb103d800c686ec60bb01e8d01d883a3076c7034606d8816c43360136300d80f5883ac40d88358bf86ac06a3415620a8c02b10658c0960316208b100580f98e0f300731056280a306cc4391b0e980298864c405881263c02603c620e3103180d18832360a3002310e18830c01237021804188623400603fa20fd18223073140fa2008c1f0df0786066286f440e1817a203d186c307744318a0dd008c5c0ba0018a19d104e8058680c3601d01ed1076881b406b4782b400b4439a20cd004d10e86c01a01e8a1f5103a207a8e07501b450da88343014360b50035105a280d107547e0d5005510ca882540751402a30f280728864340ca0121b86940043414a202501c510628c08a010a2005106a20fc8f07c802a281e44372017221e0d86510251407220e0c060dc3b20341a0d9102c80cc88264601901e910748805101a47c352015220a0d01060e0680a461c900c91024886240224700480f8883c443c880e221b1182c403034081a080c000de03100e450e8887fd034440a230c88048883fd40c8802238784038440fea1bf40bf580fd077d414220df40211fe05f419f504fa807d069143deb05220608810441020048b83bd01bd435ea0af41fe1017ac39e81fc20cf5027a0c7af03f0047a803d437c03eea0f7582f800f843bc20de005e1c0ee836ea0b750cf001ba8711609e001e10f7083b801b87c35c015c21d7501700670835d6057419750622825d005d70f3a073a819d409c031c21a7582380111414ea02741c75e00e00845063a87d80011408eb0c3a07b081d8436c016c387e1021d406c21d60007587ed03ed40f6a0d600561f86ed065841f0a09600bb501dac3b681b6a05b50cda00b0e1e6009b50730806d07ad41d6b03c20dc281984170834c3c14c00d6a1ab501c2055a80ad602601c6106308118021870ec2003087e8439681f420cb5812d062d4116a00b40d85f02c203d0866143740174203a187cd03cd40e6a1b341da1c1b400b4219a104d000d087a860b3403350e9a834d014d783a801a8435420aa002a10e50c1940094219350c500450e00a01e850f90824d03a1606840f21039086c802c87f01900690814843240026a09218048078843c6a0e340621c0c68346a0a35011a0e1a830d61a200435041a800d028878088070841842042008210feac1fa800421fc107e003e0e1c841bc103ea8770037040b830ce004e08070437a817abe03d40c850f60877503754090b0c42076081b040ba8158380b007304198204c018c10442c33a8118209d500600fa0f004207a081d043e0836820b41807507b5406821d400d41c0a801daa06d50d6a0ca0c128015aa014107820f20fc05a81c8206410e6a0d20829060cd404d5012087100310702200420801043f001f020781863506e04170203801d81e08d40d81038286c1003543eab02c005828660406081303806007a041d021d0406810d40c1ea8150202810e400640f8120034140a0a1904188103aac110001021f0104820780e07001b5505aa86c002c040603008201aa874041a003c0bc0a003202090100800eaa835561e000e0102aa86550180704aa00aa86804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb50b5d8289c3e4e17a70b738345c3d7616fb050b856c44422256114708570a4253089d05468c8a46c530ab5065a85a542eaa08dc9914c30043f8e0a270f9d87aec2e7609fb0b7d8c0a669e222089014cd42447e227c906004df2670820a1693e4c802444113bc98fd58759257930b55059a4cf26176217930484857b411621f5318e88562a539334f119884c7263cb615db0b7e87c4a5d930b1905e4823724d93153d046e4eb2619761d869564c2a344a9222c985aa832d2799335b11664ca624163134c9846a82372499316030491820ca519316c504194c32610021f1d0ef287e325e9316ad055a830042d5a234895a4c2a543b013349855a88d2665e21e950ec04b52618ea1e410b8a495263f8e0c270f9d85aec3c2e16e710604b92613a216809b24c5aec184d264984118d6843f852a49865d8201c1811224984608d12278930ce106484b126112a0ab49a24c54843b0124498600822742eaa1f551024c237410521d8097c4c5e4c18e60a730fa94ee262f621707064387cec3d7609fb0b7d85bc43c6215b094c4c3004113a0bc90ee48ba2611ba1e690ec049a26180235b1058c829a42f921d809e44c7c742f26099d0ace87d4a711315490b3c4a2263d1a20c09844c5cec157609bb0f9d85aec2b760ce7068b8599c418123098546883027a1309bb1c808d4262e760abb0f9d85aec3fce0d1711484f826180209fb0efd87cec2d7608fb055d888263b623c098fa88760258131f3b04fd4d02611e21f530b25877cc1475300985b085bc2401323f10ad88d3c4146209fb13f087cec3fce229091f8c23ec3df61f3b0add8785c2c2e229094f8cca44116931f18fe88581243e3089d065c8d6c416321fc3041489ec255e308b30fa94cbc6113a0cb5055a82b54652134f18bd8856c43b620a311af04c3c6180217b10fd38319c2cce1f3b0b5d856ec11f61dfb04dd856c43b620b510fa88a5c62de20a310ec0485c63d1a2db09f38c22742e0e0ce71838499c618021fa70b3387cec2b7608fb0b83826ec3b620b191438c2b043b013071841187f0c7f6335b1058c878f44f63087d046e4eec6180208fb0b83856c4164235b096d8c2ae468c135b1865c834624b630bd30b814e6c63e7608fb0fe3890c243630cb5055a87f0c10461fbd0b1e8237255630c01067385b9c3e7616bb0b9d82bec184e26409458c30043f4e16670f9d856ec11f61fc704dd8990256630c010f0b8345c3e7616bb047d87f1c157626409498c7cec19cd3131860087f9c142e16170f9d87aec2b76173b051387bec4c813c31860082bec184e24318ad885c84196928318ab582dac40631f730b7987e2c2d3627d199e885c7277a308f10af687d4a67a30bb104c48562411e12dd18f1885bc26ba3171d0bda8e984153529d18fa98c7463ee617da90e8c27cc3bb53ed18b0d833cc153536d1855285b924da31d6b06798586a55a30c010bd885d443aa229109668c5aec3bf534d18bc985d341436161b0fb9833cc2fb609db0fa982d8c19253b51844e8fa443f253351860085ec43c2e0d170b8b87cec2d7615bb047d82aec2ff62b909728c30042f621fe70b0b87cec2b76173b04fd87bec57213451860085ec43f4e0c670b3387cec2d7615bb047d877ec13762b918ad8876c43b021e3119084b6463e761e169ac8c54c419aa15b11220832d2632315bb0a988a1027d230b930ec98578c17c63a918ae98568c11b932918b4a823724523089d0fc982e4c3b261da30bd18a2465ec215d29848cf0443f2520919f08876027e23089d05c98764c2f462ce09d88c75945623162504784cc46180217b10ad8876c43c620b510fa88a4462de21d810efd8f8462d760aba9708c785c4fc21f3b0f188a84611f615b09908c55442de122119b7087e4a78230ce70b7387cec2d761e17060b8c04617261d930ed18bf862bc615d29bf0c32642fb127e18bd88785c2e2e1f3b0add823ec2ff637609af0c2d442de125e18bd88339c2dce1f3b0b5d827ec15f637609b70c764c55c23ae185d98574a55c3089d05c98764c2b462ce18bde8237269c30b931270ca384146615d29470c227417261d93051e8bd8613c608dc9bb0c5bc416a21db09db0c5e4c123617db05e68f58615da1f5296b0c33cc2c361d4c92b0c3004183a09210a98828c42e42081d0b064d9862de61e1a9330c7d543e693a61867987baa54c32e011930c785c44423c6198d08b1863e7608fa9a30c30042f623ea10fd38319c2cce1f3b0b5d856ec18f608fb0efd826ec11220c9114608af026b43089d0fc982a0c3d06228098d0c3004694217b09f50c30042f622d2113908208c3f8628c10b5d82bec408234a18f0b85c5c3e7615bb063d85fec11220c9104908d7024e430c0104f38c7042b7609211e90c25ec11212d219110883044a430c010bd88339c2dce09e70f9d85aec2b76173b04fd82bec12f627c09110c30042f621e17068b85c5c3e7616bb0add831ec11f60abb0bfd89f0611220c9115e0c76043e820b610b588b7063e1216f09ae0c20442d620bf10b784a7062dda08f098e0c5ec419ce16e704f387cec2d7615bb04fd82bec12f616b104488324417e238c1840885bc25183167b1860c2844112120c18411881043f852f41860085ec419ce16e704f387cec2d7615bb0b9d827ec15f6097b0ec0832443e820b611720c5ac46c8316310b78499063b021db10b6082ad264830c010fa0833043b620ab51220c5bec70831ebb05134a1063df615b09820c75442de1204185a1822743f2608dd064185d0c2ba52b818ba18ce063d0615d291c0c5d142a921f9896c0c5ec42cf61dfb0448832442c2208e10b784fa062c722b009740c22743f2608230fe185a0c13062281846e8750c2ba52c818bd8859ec3bf616c70b7382244192208230470829642de20a890b724ac06104a1f29056c48c0610020bb10b3787bbc2cbe29009c80c56ec2ccd29018b40823c415e63e018b798312a5c031f9304b9875cc2ba53a0186008227416320d190ee482f2410d20c69046e8a0063b0230018b33856ec1375) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f730f6d4c856502a1e5d04be8b0562a6a1d350b2a820542d0128158ff282df43a6920158ff28fd927fcb1fa717f2c7cec6fcb0cc70b7249f9610021f1d0bf28d7442e3a15e50f5a8326c4bcb1f7304754e796113a1f93051e828cc2cc53ee58f9d823ec136136e584cd89b963ee630e49d72c7c741936169b0fb985bcc133615db0f2e825f43ec60a929872c326c2e3920e58679825aa7ecb167305be874d44ecb0b6b1db2c5bcc56cb169b0b8e4cd96654a154691b2cdde411b93d658f658596c3bd208190fa4833f252cb08010f8e8799467a21f8b062587dcc2de61ecb05798766c5b4a16810f2e82aa47b49386586798216a50cb1f1d0bed8be9410753fa58f5a85ed25f4b1f730b7987b2c3b362da50f2e4ce963f660d050bb44f6963afa081896d2c7df4764935a59a7087e4a4b4b388506734e6962a46083294d2c200417620cb1045882e442f2229249352c7c8c13913aa5851e82372554b2f250f8e4ca963e761fe69152c2aa42d013ca58f658596c43f20cfd060c4e2963cba0cfd1852c266c3ee6165a9f92c5d143b312f25961285c526e4b083d060c49c96660a1eca9d92c7d2418312b258fa48b4943bd23d258afc87ae25a4b1f1d0fa4859e42dba0c189492c5a042da208f09092c7c747a0a0c189712c57ec17f60cbb0f5d87e1c130e37e09112cd9142ba53c258adc833e2584b083d0f6e83062484b2cd10b784e09610021f1d0fc48f712404b1f1d040c877a413ba09c893e2c5bcc2bb53bc58e9182314106533c58f4d877cc10d53dc5840087c742f121de90b9b4e7161186088d05e14c7163f0e0cbb048b4fb162ba608dd174c8345a4d8b1f3b0b9d4eb163f260ab7057b831dc5d52098d0fe38309c3e7616bb0f0b85b9c5c021fc3041187d0c67013b458b5d85b1c2dc93345844e87e4c2ffa1ffd0b4f8747c5d52098d06138b86417853e45864c82f625c8b1f250b784d9162de226458b8b856ec2ff52a458bd887f1c144e1f3b0f5d827ec2df616f105a887ac2608b1db10ad882d445ba12f858b9d82aec3e7616bb047d877ec539123858b838a014190d2d8586238551c13720b049cc2c22743dee1e6f0eaf87a7c2f3e0b5518788901453e12a8585828ca166e0a08fa9142c5e4c2d4a08c50b028921616c61f529c42c7cec2f0d288585468c216645230f118d44fc163e7617069782c5c1c6e0b1f3b0aa349c16100208410fc0825e2660b1f730fc548c163d5208189e82c87e46a092d058b5d8211a6a0b177d0f2e494161a060ac50bcc4a416180216c10f6087be27c0b1f9305c98764c17462fe09d02c7b3c2a92098e9902c7c742f2609fd0efe85ed42a3d24058fe38289c500b1f3b0f5d85cec13f616fb1dfc4dfe62e761f3b15084efe6180217b10ad8876c43c6215310b78855443b0139f9864c8776253f31f7318fcc266c3cb921f98f8e83064157a1de89b7cc20ec5f1126f98428877c275f317430fe18339c3e761e270593826d451f124f985e28796271f308130ae94a3e617da080c987cc9ea44ef227a911bc8ab226ef31f3b0fd349de63f8e3b7996c88b80256f315d30ba185f0a46f31fa71ebcc7cec3f8d2d798fb985f6c5f11257984618806272f3090f0aa48273a62f317b1044485b927cf31773057987dcc2de60bab041d8e4e264f31e3d0594489e66c9216e69e3cc30043fb2152105ec491e618021fa70b3387cec2b7608fb04dd856c43b6209311e044aee63d9609cb0fb9833cc3a5608ab12dcc7ae42cf139b98eb28a6e63ee60baa98dcc5a043ee617729f5cc23143ac92eb985c98764c3b463ab98ef18574a557316f30ae54cae6113a166917644f2e63ea631d1064d4d2e62af21f2b045587dcc19e617db0bd58e4e25e731f29041285d142a921de9199cc7b2c2b961f730b7985f6c3f56393997c487592527308ab06798272a42731e6f0eaf8e1646c730c011a1c87e4a74730c010fc98cf643cde1d5f1c2c8d0e63ce615730ae98785c1a2e17170f9d85aec2b7608fb055d85fec605133d985b98d3642f621f930f228251414de0ab90b728331c2d8e1ec70f9d85aec3d761fa7060b87b9c7e221e8d0fe14d3667fd21d93044e87e4c70b217fd0ffe82d742da60ab91b2c8770c13f20ce70b7387cec2d7609fb05f382bec5392161290acc7e9c4ce21f3b1dd84d966113a1f931c2c85ff43ffa1d2f0ee185b9c50b224598b5d82bea70b330f110144a1662f6215b10ed8824c42c620b511f0485bc277330c01044e823ec2df61f3b0f5d85cec190e35b1058c8c66614d2166910244fa66105208dc974cc5aec18cd36998bd887e4c3c8a154511b44ca66163222998fe48237279331685041287592693316f30aa5492661916094b051587bac3c761df10fcc859d410660b41063c825426633170704dd89a227a3317cb0f158f7a26a330b810b40494662b8216809c8ccb8445c0129198f94820943ff121198bbe8c5a27c330cbb067d4b8662d7616e69b0cc5aec2d8d26198f1487be27433085f0b968227a64330d17111085aec78612c19867987f6a68330c010ed8856c42aa209310ec048066151a1fc29ff4c30043fce16170f9d856ec2e7609fb0f7d8c0a27bd31f19056c4b7a613c61fb29af4c3004113a32f1055a832d42d2a1e95046e87ef43f860ce70f9d85cec3b0122e9844e82ad4196a0cd5046a8aac411ba163d0411483a6113a0ab5065a85a546991276984fd8f82456d31f3b0a988a84246d31f4f1eb4c218c11a20b93057c8e5a6102e2969865d8791a62d3157d0f2e485a617621793066282b14681126698ea487e6274d30c6305994a9a6198a1d649934c33cc14552269844c85e6278d30bb10bc982114188a1d649c34c2d243cb928699ac88bd2466222c610b9d4bea62c2e3191172849ea6151a22c89dd4c26345753089d055a832d4192a34c896d4c86a42a5a172d10948227a53530a8d18d4cd8a4113921a993548daa410bd2ea984c68b1226d5322a90fc949aa63f261e2d10948567c45530a8d10548aac45662313105c98884449c215c29054c7d547862) (ReplayFast.packedGroup 6 0x29bc923ec20042b821621045482aa43c9e152f0e9c87494437a2dbd049a85f94517a151e96dec7fbc2e3a1e0d17a0895e2537b16870bc38f912437b0c0106728b8043c2e0d170f9d85aec2c8e0abb0f7c85d443b0134bd8b9d87cec19ce0822945ec5ec42a6a1e0d04888230c416a23b517128321419c23640919ec7c742f26225d060c820643a9217291c1e87dcc19361edb1cba82a4c2d261e5d0a918766c2de62c3d841d8d0f63ea608b30e8e4e0f610020c010f8e85e4c2ee6091b0b8d8266c2d021e5d0ae085884144208a905548308c144616230afb855bc16be0a53046f8e5d43a9e172f0fe68276c2bb61ddb0e9c8749419e616f304f9829ac2c36169b0bb5855345cba171f058a854d43c1a08c30488820e4476a1f870fb0832ec11761d80972ec2ec42e3a1d1d11d6824343f621dec912ec7c743d961dcb0fb9827cc13361ddb1cba8797240bb0b2305a48be762d2635f5060c49e76158a1f529dcecb27410012b9d8bcd85a043be615f29ecec7c745c3a1f730bb987e2c534a0b8b0bc5827cc3be61dcb05ed8f872753b0bb10f8e85e4c2cda289d04af4b276183208190ea48e2763d521680944eca8743a3a169b0b798572c2bb63e1c938ec26f412693b1d8f8e87ebc12de3c6905d587eac6a3b1f730b798266c2b9615db0f2e8f876743a0818970ec7c743db627d51d0ec56f415252a1d85d887c742f26166d062f8797c483b1d1d0f2e8a076786a0c9a980ec7c7473da1f730ac587b6c72ea1e5d0ecd85e6c2de61df31af64b7b6714a1f1c9af6c312c2be629a49cf6c7c742ee61f8b04cd8a6943cba178b1cba877cc17b52aed9f3a8227265db23150e8e48bb610021f1d04a482d243a921ef90b408788c2ee615f30fb9877cc3db6179b18b485a4a66db216d05d848db610021f1d062e87d5c2f1e39750ea48c6e43db5216d8fc58ac445cdb17930bed854ec3d661f529536c5ec4183a1775047a87fc43ed9346d841d85a0470db16f305794a1b63c4a1f529836c2ec42f2616450ecc8323a6f5b0aed1e4449eb6118617d89dd6c7d4c575b0aed0e8e4ceb62e4a15d291d6c7b6c13b61f73067987fac1916161b15ba8594416993ead846187f625d5b0c01044e87ce43d8a34ad06248592415ee39cd0f2c4d2b64b9a382d1316830044a5a277517008785c1a2e0b170f9d85aec3d761587055d8261c799a32cc9296c300419ce0ae70f9d832ec2e761d87163a876024c5b36cd13ba8b8043c2e1f3b0fe389982585b1f93060e858cc3ed9382d844e87e4c183a080306018334c6f2a0ae7065d8761c2a4e15a70aac85dd43dc21f6c92e6c2934599939cd8ac38761c3e760cbb0f0b82b9c661936cd8b7385aec184e26609566cf5e413f532cd9b7a85562459b16290eac4f3362dc21d809666ce3342d3e1fad19a24e3367e1a230d0fd682b3c529a2e010f0b8345c162e1f3b0b5d87aec2b0e0ce706338261c641a0bc294a6c30042f62089d0fc989dd44d2a0ce7057385b9c3dce1f3b065d85aec3d7609fb0b4387e9c3c2e08070ec38225c184e1ec70b7288a34153215590f2c85b843dc20a290ec085bc411ba0a31065282b542d6215d30f9a87de43aea0b329146c5ec43f261f25045285bc42ba61d510f708823616da0c089f86c23ec15f61f3b0b5d8785c2dce330d970089dd2461b2d0d17008e4325a1b0d170b5d8f0c45661390d93ba8a4362dce16bb1e188aac27c1b2ea91220876c26c1b089d0fc985d0c16863ec49906c2274168608c313fa4b0362f621f930f22875143d5e15830570876342ab22575041149fd6153208dd05148796267eb3df50adc48fd63d4216809efac2c942de12df58b498d7d643a21dca92fac7c4473eb09e70add825ea63eb2c8119ca85aec18ce2e809b7ace714153126f5846882be275eb09f30ee54abd6111a0b4305e148bd615c215589e7acb6442b0d2cf58b1887c1269eb2d910ae9493d615f629c89c7ac2b9c75921e58987ac25b474d120f591c282c627eeb1e47065d87c1c163127758ac18263410452b758f8e85e4c2c461f8c9ebac27b42dda1d549abac582411e125759d6482b9a72eb1f1d0bc98308c14460c929f3ac23743f4e0c670f9d85aec19ce0d17170085f0a78eb154706424b1d6185216e10eac491d64dca17729c3ac2b842b063634983ac5ec413f62e45060085cec2d0e17870ec08326478f123b58461824443e220c7b12dac7cec736b16870bc3832643fb121b58f0885bc27d6b080105868b0526d6b0c7b0f3d87cec3d761e170f638e4d2796b1e8d04888230c2f8625a5041c4a2d62d0e17871cfc482d63a8e0b47065d85aec3d0e08471cfc4acd6188e154704dc85c127a6b1e390aa4887e26a6b1f450b30877c2726b2e010b724a4d61a0e154705b4832127c6b1787171ac7cec18f536358eac87c443b0e2a35865d829ea646b0c9b184a8f0d63ee6099a961ac7ae414f13435868687e542a6938358f8a824d2506b0bcb0ef987daa406b1d230fa94ff563ee61eca97eac7e4c5c022b7893eac20042b16174b0f65832c410321fe904a0878e4139139d59db28576a53ab17930b8e8326c2d361f730b7985f6c2bb62ad5854985a4c45ab15631e6ac548c3ea52cd59ac88c864480a34511a2a4a3562b6234191b204835610020c010b66874c4619216b10ac885d443a9a1d81048a894626aab1e47067c4955618021fa70b3387cec2b760c7b0b83826ec19220891068c889241631225597008830278ab1d311dcc856c268ab2e011174491565a9217b49c2ac33b43caa0bcc982ac7e9c2cce1f3b0add8cc626f2b089d0fc985ff43ffa0bc299cac9c844a4123958b3d891643b612d95860f87a7c3f5a39849ccac3004171a359106488c9043b012e958f9d831ec112126958b9d82aec13761f3b0b5d856ec19ce0d170b338ba02712b09ad11c283462612b08010f8e8326c2d361f730b7985dcc16d63214998ac7ccc1285231585d885e4c3f1617db1de8494567e0a173a9c8ac32ec11752915862a854d2622b08010f8e85954137a1681130ac2a4c2ee6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e97042b82d5c10e21e710bcb82e5c15261d970f6d8576c17b61d390e9287dcc2de61df30b45826ac2fb61fab0b4d85e2c68363a1b0e8e82bb478353a1b8bc987d4c2a4a0ac50eb24f06e186208b111d64d06e2f261e230a9187d4c3a3a171d0b59878343aca0b4504618a6f43e763afd1bf24f7ae3e3a1e5d04cd87dcc3db623d294f5c7c7418ba0a5d0fab874dc2b3a225d180e830642a92233c9175c932c49d61f570e9b8d52a49d7080105d8895ac152209910f008ccac13b61ddb0679827cc3e96161b0ee58306456560b4c92b5c200417623d2b04408580410e21e71199587b6c13b615db0eed82f6c3ee60cf30b79827cc3be609ab0ff58266c2fb60c8b0fa58586c3f56169b0ee585e2c18320819159587c743a3a32ab0f2e87d24107a1f4d0aa6859443f1a15cd04584caae3e3a1793064e85aa4195209c91b9585acc15da1d65186487ee41699372b8bc987d4c2a4a3eb89595c2c8c4d49332b8b4982c8c49153d2b8f8e8b62c5c561f731c95c7b2c3db608190549856f447a52e2b8bc985dcc3fd6099b0bed8b0ac2d262ccb1e6a4b0ae10021f1d04ed8576c3bb60cf30b79827cc2c36169b0ee585dac3a3a0c19040c8872c2d021ea90b1087974107a09351e394872e1002179304a0875043a9a1f4d0fc68548c7ac122cb8ba48e2743cb92ccb85498558c47a524cb8bc9827dc519738250f658572c3b961f730b79827cc2fb6169b0eed82a4c2d2615231a1e4d52e10021f1d16c58f82c2b3a2cd3060c820642b7a1ea9054987b6c13b615db0fb9833cc2de617730ff585f6c2c36169b0b40825043a821d1d0ea687d343f1a15231bd64f62e124a2e6c96c5c20043e3a1ee50ef2827bc1a02169d12458276c3bb60cf304f987d2c2c361dcb060c827243e46154c9245c5e4c152616930a9187c8c5a1609c9060c87b2c2b961f730b7985f6c2d36343c9685c5e4c2e961f4b0fb9833cc2fb60a9b1a1e4f82e10021f1d16798efcc47a61edb0eed87dcc13e6177304cd8772c2ed61e5d060c820647fe7083d04648dfce126a16210b404efce3e3a179306118588c153a3975112e87b6c13b615db060c87dcc19e616f30fc587d2c2c361fab0b4d88bce1002217305d84b3ce10020bb10f8e85e4c78e60c230b1182a7472ea225d0f6d8276c2bb60c190fb9833cc2de61f8b0fa58586c3f56169b10b9c7474169a154d0aa08272418a21fb9047882c243ac93c73959988f4c2bb61ddb0b79827cc2d361dcb060c820642e3a08010f8e85e4c3db609db0aed87dcc19e616f30bb9823ac2bd61feb048d8266c3ab6161b0bf585ad43cba170d0591820f41192154d0b4087e34184208a90b108288419da09f5198a820b256670bb10f8e88f4c3db609db0eed82f6c73aa1f730679827cc3be6090d0bb987e2c11d6099b064587bac2c361dcb0bc58a6943d6a1e5d060c87d241646083d05ee823243e9a0a7519e9c27c42ca123d38f8e85e4c1526169305918548c3cba099b0ecd87dcc2de60c9b161e49b4e3e3a169912a9826742b3a30d31669c772c6ea609f30a918776c2d2530d38f8e82064773a15bd130a4dd4e2f261ecb0ee587dcc13e617db0eed87d4c2ac60a9292a9c7c742f26233d0bce87bf413fa15fd0efe82ff419ee0c6f0aaf8594c139e2c430fb985dcc3f161e2b0e9582aac3cd6171b0b5c82ae44b261e0d11c94ce4e10aa153491c9c2e343b1a1fef1bb18547a4b27080119308b80441c61fef19ca8904c6a26151f12498306410321d490b40822a44af21e4e9249c2ec4139615cb067985bcc14561fab0b4d8bc0c3a3a0b450bcc8759412c20b0904784d44e180217b1172188c0c4c9209c50fd38599c2de21f3b0add831ec13760c9104488b04e3ec208110ec04904e2f621fc511f18547c5c8626490fd387cec18f608911e2482a242de123e384008e78c2d021d490f308c50a73c72363040c85b642b961dcb0f2785bcc13e61d250b4d8776c2a5e171d0e8e82a4c3ff208e30ae8824343bd920e393b18547c161a37638bf28d7424ec728a30fe28818c4ac62363845482aa43c9e1d250a974958e100216810ea482854183215cb0ee582f2c2de609f30ef985a6c3bb61f6b0549824d43a6a0d0d1431c75543b9a1d1c9031c2004176208190b6c8572c3b960bcb0f2785bcc13e61df30e9287eac2d361ddb0fb5854bc3aca0a930ffc8331411c608f10ae8824242d020b1d050a834343aaa09349451c3004176217b10fc98fd0c168a09c50ae28574c47861f3b063d8f08c11e20a090b78877ec2d760abb0648822443ec215e10ec0830443c9e162504ec4f08e100237c30b408ef0c103209cb0679828ac2f320c6106484df0e3a920a6118a14ef0e11521e4f04888224247870801060085cec152e2ac3060c820643a9216810ae0822a43b021e4f0fb088ed2558715cb0ee585bcc13e6169b0eed87474152608ed04b18830e2e861fb29fa1c30042f62297d1b5a85b9419c21f61066387cec2e7609fb0ec085bc41022089098a1c306417323e4399348272a5c8709fb1498877ec2ff616bb0add8319c2e2e26489621c20043d960c2b05d5855ac19361edb060c820641526169304a4875242e5209630f11891f42d0208f30579833cc2de60acb04958312c58061fef05c682ae475fa339510818bc0c168a09c50eb285e642ff20c6111be854ba5e073fe50b728331c3e761e1714444cc0e19f63bf89181cff942dca0cc70f6387cec3d761e170f738992242070bb10fe287594198a08f11e01827643c9e339512bc4f00e47fa0bb09601c2ec4157222fd0a8f8763475fa3cfd0fe282d943aca0cc50478828247bfa23fd8684874727bfb17b104ec8793c11860911171285bc43aa20ce10f7c87c444dfb2a350f234ebf65c0221bd1e308785a45fb0b0d0b8e4f3f617623a7d0f2787ca42a5e317d04ec85a942c4a17990478831843de2171d0f0688df66afa3d7d8f9d831ec1921357d8bd8827ec6c823c7494becdad41921317d8af087d643aca0b4504468dad411213a7d85ac85ea42ff21d6505a28230c5fca) (ReplayFast.packedGroup 6 0x330f045682cb47dee1d6e9987c32bc131a390f0eb782dcc157221969c87c59cc784e0c8f0f9c88c327c1f21190f8e4b83e3e3a3b1d1307c7f742d253a0f9107874d2541f2c0f04d74c83e686a1e5c9107cebdc3e393c0f8f5a87ed2581f086d1d1c4d03e62ce1f1c9207c326c65ee169a9407c7594678a171c9007c5ec43fc61d3105d68764c3fce0c170b0b87cec2d7615bb04fd85b1c3df609b10b72875447be93ef79d1c826ba5def1d7d148a4dbde103228350a9a4ebde3efa1d7d0f2e4cbde3ee616f30bb98762c48ed34f78f8e82d2418320add0ecc4c3de5d5a174e907bc95dc616e16af172188edc18f6097b0f9d856ec3f4e1e1704f3899224aef36771cbbc339c13ce1f3b0add8f9de13f6097b103b4d9de3f86257906218213c2db209d9045485f8258ef1ea30fa64d1de11521680923bc2004196208b10bc88b92240ef0c010bd88324411220a110f088c0243b0133b78ffa87cd2476f0c010bd88f12419220891160985bc2536f173b055d87cec2d760ce7068b899224d6f35b11b9382c62556f1fa7195bc7cec19ce3f369e5bc3004192a082918cb87cd2716f0c0118cc82272616f090d105bc33b42a393f378fe18fc9c10453737920288ba24e6f1fc315c08208a566f2e970fc94ccde3d06360d0fe14f4de3eee09f7199c8e0924a6f1f7305554e4de59ae089c949bc22742e7609bb1a5e87cec2b760ce70ff38599c3f860b93126b8764a586f17b1044e87e4c432e1f850f22825142a8a085705eb82edc18de156f056987b4c5f123e790fed820ec19e616f30b5582cac71ae37171b6bc227417261d93148b8309c2d7616e7166bc7f0c104624d78bde8ea9271af0c01044e87e9c10ce16670f9d832ec2b7617070b2387f1c2bce1fe70ea385f9c13760ab5065a82e4c3b26093d063e8258c3cc61db90b5c8d65c3fee2f9704178c15c3b021f210b9082c1260af0c010f608fe5e2ea208f897cbc2004180209f904028584c15520cd50b4082e043b01359786008d6c4163217c918cbc7c843b0121978fc98a25c5d2f1fa7063387cec2d760ce70ff38345c3f86082305c98764c14663ae0944bc227477ce1f3b0f0b8f45c6e2f0c17050b85aec3d7616e70513886c27a2f0b930ec988844522e22790fe14a45e113a0ab512f3832d27c2f2c1706004b85e18021fa71cd88a2c2742f0c011df387cec3c2e3fe7160bc285c2c2e31310f5d856ec144e1efb12184ff9e113a1f9305c98a79c3b253be7844e87f1c3fce0ab5065a82e4c3b2625e7849e831f411b929e78fd182e8c512121e7844e87e4c3bc617e31d4849b9e10021f1d1f338a39c3cba3ca50b5485d242c0a0bd10b404a39e10021f1d064e827747aca37678abc82aa414a2168095b3c7c742a922f391e528226415ba3f2492b3ca99c19be17ad109c4c59e117a0abd04024f99e10020819060c82aa42e9216809533cc19c16de22678fd68c21278cf16ed0b844b19e2e7609bb0f9d856ec2cce3e709833c5eb4554e1fc316d387cec11f61fc70ff382ad4172608cd0ed84b69e2e761fa71f888df24414d29a78600831ec3f8e0891055a832d43d2a1d210ec04aa9e19ce1f3b0b9d8339c2dce1f3b0b5d8e29e3f4e0c2710534c29e3da208b09053ccd2418013f278f4182a0c6c1937278600822742f921fc917444cc9e3e5216d89193cb0242de13d278f8e87ca45e721de90b5c82774100a2127845e879727c4f080105d885e843f4217989d13c5e4c2f5609db175d87592784f2bc70bfb4b09e3e3a17db041d87dcc2de61ecb0ecd8c61c10320c190ecb832a470d12bc78fcb8f1a4630e16f30fd54b71e16920c189ae3c200417621f1d0bc985e843f421d971e238206418320ca905a48797413361f73061587b6c4f0d24c78f8e8248c483928c7840082ec43db60bdb0fb9877cc2ee61f8b0bc5823c4196208b116a3c76445c9135478f8e85e4c3d961dcb0fb9827cc133617db0eed87d4c2d260a9304918891e2ec61e5c9e23c5e4c3d9609cb0ee587dcc19e609f30bed828ac3bb61f5313c3c5e6417a6169295c3c3064169208010f8e8306410321d490654822a4610d318785798572c3b360c191b43c2d246e0d26878f9d8339c3f852a8784b089412650f08010f8e8306410321d4905a485aa41552308795ce87972410f1f4305ec4fc1e3e7608fb0ed84dc1e3e3a3b9d0f2e4ec1e3c0e16470a9487be2460f1793117585a6440ba29eb14658200417621f1d1b3d82a0419ae0bd7049b859c442f626fb1b7d87dcc13361e5d1669820642e5215bd0b54832a4152615d70f6b8576c3a721d250b7987eac3aca0b4504618a6f43e761e8d06638a9842dc936fb9c9587c724df71f1d0bc989dec3ee61ecb0f6d82064152616930ade832cc2a4620fb8f2e87d4c3b3616f3041d49dee3e3a179304d58266c3cba2cd3040c85aa41952152514bdc5acc3a39317b8eb085e6242f71f1d064d8d4742d35367b840087c742f26359b0f728779418ae0877045785bbc1a0217010ece8ce6c3c4615230f918233c55b6303b0fe285a946d761d1d064d85a6c3ee616f30bed8576c3ea62ebb865982a4a6d770bb10bc985acc3ea617db0fed828ec3ee60cf30ef987b2c18560a1b064d87b6c1596164b060c820643a9a171d0549823c4129217290bfc8564413e21e0d04b187bc4185e17a91abe85d643e7617990b238339c14061ef9055c8c9842b8a2fd4981dc5e4c53b61d1d11ed82a4c11661f5310b48e6e42fb523db8f6d8576c3ee616f3118a87eac54d129db85d88326c3d361f730ef987e2c10d63adb9534823c255b70bb10bc987ec440b62c5b0fb98332c3c5617db118a87d4c3a3a0a9b0b4d87a6c19e616f30ef98322c2c361d8b0ae58576c10d61d4d060c8206415261d650b2887ccc16c61e99045885ea42c1209d8962dc222c14360c9b0ea68747467921650902dc2ec42f260b0904928f2e43a393b9b9f0c8791a573708d90b844ce6e2d2609db06798586c2a99359b85d887c747bd62cd31e9a83064103230d304a4875242e5215bd0b54832a43d52)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x167b11db594863e3a17933b208308c2c4609530aa9855bc16be0a9d0ace8294ce7827620a710d7f04a4417621a31082e14b0416621a010920828c437821241090084133e5221160782b7aa4430801047e85a4c44ba1edb0eed87dcc13e617730bb58f8fc2d017821afe09608615be70212410daf042e3d7021a0108267c10da3858a010c8bf47da227beafe0c200411fa1693112e820643bb6162104f985dac2a696bc1855c87634693d73c18b39821942cca0adf055c9b702bb831e430aec5b70682820801296082804102a61c10b30975044f7e08510f0d8d2643be161c1bf6097502838316f50f5a5fb06176227bf050d8586c3ee60cf30fc5879ac3ad60a9b0478858d47aea151ca960c2004f6822c0f04cf85f944f7e0a1b0b0d8786c3ee60cf30b7985dcc11d609cb0eb58342c13d616810b1a821542c421eb50ef487ed42f6a09990ab05ed0610020bb10fd89c5043ee617730b8d85a04da825d4196078267ada8317e50aa68586c19e61d6b054d858d42a3a0a55042a877b2e2830a1b160789efc133d41418b8f82234693d5e418bca833b417994e418ef085762ec8317b10fc987a3471fe375f117f8ebfcb5021e4504a2829bc15726c412e20c599483016c41840094e0416de0b85047e88c1c67fe790116069d404151e168133c0855ac3ed61f730ef98266c17963687109259e06100215350e9a85884cc0208191fea8266aa70353010b72856bc198e16c70f638a0c4ce021f3b0b5d87aec175e1fa7060b87b9c175a0b931c9b8764a83031da504328be24667217db041d87dcc2de6156b0ecd94002b503410127008599415726301141899c04d10208010500828543a6a16350ebe8883c3aaa20e50acd5a20610021f1d123a85a0461ca1f7304cd8883c2a6a1d350b2a830543cb967018f8e8bbdc6dca220f0f2e830543a69730199ca8de52a603086d19ec58c06da024301960785a7afa030aed0ee987d4ada03349f16078787aea0327ff0fb987b2c2ad63e3ebc80c5dcc2be61f730ef987b2c2ad6179b2800504069c020b850f8f87d7c4e9d4e0199ff910043ee627feb300c20043e3a42010a9a859542c421e5d040c85f745be942018f8e875ac3ed60cf30ef9829ac179637250f8a510063d96156b28009a0063b3616f33800c20ec44bd50018f8e8883c711e08190a9a8dffe3b7a1e5c93ffc5f6c44bd3bff85d8834242fc133ff84008326c2d361f730b7985dcc133615cb05b58883c3a6a353f060c875042d013aff8bd78297c4e9e091e917fcc8fc753e219f064d8f0d4407d38ff8f8e85e4c3dfa09fd0afe877f417fa0c6f1b9f856d4157208011e5f889fc19360a9b0b4d87dcc19e616f30bb987bac2d0222bf0baf82e1411fa353e913fcb1fc2bc228be963fcaefc2ebe1673117e4e1fe14aa16ed0ee8820b42e121e210bfc85b8a4f7f17e50aa64eefe2a923f2495dfc54742e3a08ed0ed28cafc3ee61e2b04ec8793c118609110fe18339c3e761e2705938aafe136a0a0c995fc5bac457f299f0bda4f2fe18020b81184487604142228bf84488ce5464c20c7b1bbc883026e7f2d3f0a8f49cfe2b060ae112fa8208a667f089d0e9e856527a7f1ecd0ea64b4fe1572349e9a9fc20042b960b6b040c858842a69213f85d68ed427c7f080105c2823f43a6a1d41060c4a8fe104a3326991fc9b7c441e203f112f8b77c2fb608150fb9855ac3a69203f8f8e8326c2d361f730b7985dcc16d63eb50e9a87f943cb92ddf84008897c2fb6083b0fb985bcc3d96156b05798cb7c2d0126df8ecd8db942de636f8996fc20043e3a1d350a9a859542c4208190bf485994107a36e50f2e4bd7e2bda08f09bafca17c433e3e5f112f820042fb6083b0fb985bcc2ad60af30ecd85a04441e33929f2fc897c2fb6083b0fb985bcc2ad61d9b1e2f4897e5f12171c9e2fc883c48be345f8b0a874d248bf1f1d11078c83a50bf08010f8e8326c2d361f730b7985dcc13360b6b1107874d42a6a3435042a8967e3cba16150b404a67e2fca319f960782a7a433f0bb10bc9859b42a39369f8ef8823c24d3f1f3b06034ea7e176217930b368317c2a3a281d11074d27e7ade326119ca899243f4e0c670f9d85aec18f61dfb11db4ec7e18da2e171d0b4cc7e5dde29ef0eb782dcc157235ef110787df41336179b0fb9877cc3c160c2b04ad857cc1606088d06008f5bc4fde0b810ec08dfbc191e158313908208a5fdf228d054c4dfbe3a921d9893f7c20042d0215c118bd8323c2b06252104114d7be195e098d1cf7c31b4432d29ef8b398f83c3aca29b904cd4bbbe3e3a2f0f1e97875bc16e6362f0657826345f5e356f0bb9857cc3ee61df30f6582eac2f3608190eb2879741952084f0e9c892ba7adf09bb1c808a6da6adf0ab91157830641032366f04cd87dcc175634ae9b37c20043e3a089d0f2e8dc1c2e7a1ea9064785a042b0627750ba48c3dc19ce0c9511b24bebe15722aaf0bb9823cc3ee60cf30f65830ac17560c9b0b85824ac69ee1d6506478959c4d2a2c370ad6883dc3b5d2aaf945783064455f15cb0b7987eac695f1d651257c959c18da2c369457c20043e9208c905a485d3c2d020c8f0f62857042b06252d13ba4f4be2ce61d6505d587eac3ee616f304cd8572c2bb62e0f10924d8be10021f1d0eb782dcc541e224f15a78dd3c157233cf0f6582f2c3ee61df304cd87dac3cba15350e9a859545e9d33cf840087c74183208191467855ac3ee6099b0f2e8dc1c19521ea90b548323c109e16810fe785d243a4a174f0f628763415c2297c9467c20042a6a1d350b108bd3e142a16809ba7c78344e9f0ab919ca8fcda569f1f1d0bb9857cc3ee61df30f65855ac2f3608190f2e832a43b7a084f0a9a874e43c1a08c319ca87f0a449f0cdd060a89e3c17961df30fb5874d43c1a0ab918448e5dc666e082293c7c20043e3a0c19040c8b694169208c90fee85d3c191e1ec50f9c8560c2e622c8f0fb985dcc2d0215c10454894b4738a084e9647c222c143616510fa64e23e3e3a1ecb0ab58823e1832083d0e9a4bc3e2c5a) (ReplayFast.packedGroup 6 0xce1183a5d22616b2408905cb93424168617c33444c339c13ce1f3b0add825ec87614089af849bd445b495f098f8e85e4c42f66c51040c8306419521e5d14328266c2b361f73067987b6c2d2608790e918e89c3ea54d098f8e85e4c3b725a0936388337442f66c51040c8306419521e5d04cd87dcc2e961f5b0f6d827242d2609a3042982b146b8d5a098ae28c3d43e2e4ed1044b5482617621f1d0bc995fc42cda0b770bd78297c3cbe091f0e8e8326c2d361f730b798266c2b9615db110783064efe2095f13078ea72efe30b7335e055fc6e6620b73055c99ec2f7e3089d0fc982a0c3d063ec4b9f8c5e4cb562220f04cd8766c3ee616f305d5820ec50da1d64b2f8c2ec42f2615490ba28bce4d2e21fb1357887df4441e099b05cd87dcc13e61f2b04ad97dc42e560b0305e9896e2d5e30bb10bc98c61c570e5ab10b7987b2c13962bb90b1587dcc19e60bd30fcc874ac115609f1161a523c62f6209fb06238551c2de209b9167a57dc63d960c2b05d5877a4777e17590eb251dc61762099b0ecd87dcc2de60c9b06258bd7c3a3943718f8e8ae1c3d9609cb0fb9833cc1336085b0f2e82d24182a0c3cb4b8c2ec4fce2220f18c38ae1c2de64eb0bf38c2ec413361d9b0fb985bcc17560c4b1d88519c62de61d9b1107569c63f2615d30f319c9c613c60992a938c7fb45bd162718ae987a0c17460b6d05995b1c66c1a2aeca638c5ec43f260c1d0404874cc3ed978718ff687a22b0e31f9306038785c3d1250718ff68574ac0e308fb0b58501c6104a1f290eb28cce410320bab1e1a8883acf636cb136d88d182f7630cc50ef856ec6180217b11e248224414221e11148850ec62e7609fb11db576c614221d80b6d8c30042f621f930f22825143d5e16e5066387b1c3e761ebb0b9d879ec836308910648828443ec21d80a758c312c56223338ab58c25ec2b7609e71f9b5eac6656e09faad58c2ec42f263187161385bcc3ea60c4b0fd58789475b56cb1844e87e4c2ffa1ffd04e9912c6672a17c2bc58c228c2a9958b1840087c743b96176b040c830643b7a1d41049a57cc64a6e1ecab798c23749e631fa706338599c3e7616bb0add831ec3bf64b3184dd881dae66308010f8e9a8c43f120901058087a74173a3dc50efb87b2c139615cb0ee582f2c11fa23070fb9833cc2de609f30ef9879ac14d6169b0eed87dac3e2a0a931431824d2d4635e913e6887c7c16de1f5f055c9bf42f8632e950bc3570c62f261f450628875942af216b306518f222f06317930429823143aca0c250412877b42a860c55057182ef2dfa37be11a4f53f4611060c3cbbe8c5e4c182a093525e8830643d9669d114e852f4610021f1d0fee823242d021773047987dcc19e60a1b064d825ac2a9a1d1d0f6687552d3a31ecb0ae587dcc2de61e6b0b4d8aeb43aa95ed18ac38761c9da31f3b065d85cec13f60a7b11db5eb4617620d0904848788295a31f3b065d831ec117615fb11db5f34610021f1d047e88c1cdaa254d1a1a89bd44183208190fee823242d261edb0eed87dcc13e617730bb58dfcadea317930f658572c3b961f730b79827cc2fb6169b0eed9cd462d260a9304918d0f286a31f1d041e85f745f396d518f8e885ecd8a2081935289c5443d525f110f2e8f0d418d57151840087c74cf2216810bb9857cc3ee61df3063587b6c2f361f15054989c743cb96a518f8e855ac2ed61f7304f98266c3bb65c519d0e87972d8a30bb10bc987b2c2b961dcb112e87dcc2de609f31ba985c6c3f561ddb042985a4c6a8e6f918be9875943a3a0b090ef659e463e3a6391060c8772c44ba09f30ade94e463bb60a92b1c8c20043e3a17490ea0824d43b7a1e5d04cd8566c3ee60cf30fad87b6c12d6169305498755413461dcd126357a463e3a17930ab782d7c153a159d052982b7c2e3e225d047e8e5d4460e0ab9060c820643db609db0eed825243ee60cf304f985dcc2f961e2b0ead829ac2ed61e432f888a984ee215f118400828042c423834bb88c20042d02236d0ea485d243e320bcf0f628fd0c70ea1fc50af08244413b21d4eb688c7c742f2656e1043982dcc15ca6e11062e82974184609530e9b82a742b3a0adf05c293882dc2356110f7e831bca7c15611b1f09af84a42208af0b7787dbc5c021d8d193054846b822163705bb8cffc433d5c11b3909e404a8226361059b5504667fe1e8d3df0823f4a2c208010f8e823f4460e75012eb085a042ad61f6b0fb9877cc13360bcb118287972f7c30b6f0faf8a982d7c30b8505b787d7ca7c31e8d153058f86ebc20b8504af857bc166e1df7191f5d78610021f1d34f087b9413ca27650b1a5a786a3c2163705bb88bfaa3c35ee133908c8fce6c20b36af70c7c743d3a2015059b8c8faadc3080105d89598419020a810548826443ae20bd70f1b824dc3a6e5c4129b092384186e58e1307088054581e0b36ac70c2e14bcc20b36a470c8bf42fca2d61054d58386e6c20b372bb08883c13361f73064d88bf2aec35b6105b585bcc2d3622fcadb0c74d42fca2c0f061b5cd8611fa7d60a9b0daf04106d6361847e94584fac3217b0b8e575863e3a1d350a9a87c5418d60a6b0fb9833cc133609cb0f2e876f4103151619db287c742b960b6b1047579862d0a09850aeb99e8413ad5661840087c74f8c21ee504f2833bc15de09ef0b1a855ac96420b6abe30c20043e3a65210bc482124176e0b770fbb823dc13ee09010f4e99c843c267b210b3282e942d0a1d8504c2826dcbd4216b6b3d0c30042f62086d0431823447a120b930ff38205c2c2e1f3b065d856ec13f608a70f238329c3df609b10b18874c4126216f1062687604138a2905056657a8617620ab935e08b03c14ee1e770bf28a0c445fa1635064d82a6c3ee60cf3047587fac19160a2b0f758586c11b67f213050900843e9a1f8d0b2885e5413e23c0eb050c5e4c17a61ea2bf90c9f943b321795045b855dc3d8a200eb390c77dc170a7b219c1296c863d9615cb2590c7dcc2de617db3190c5a6c44bd43218ff38305cba431f3b0b5d85cec13f6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2f0ef1929e2d6f3080105d8822743f261fd505ea8883c1336159b0bcd87dcc19e61df3050d87d6c181615f30b408570411527ad1047887bc4bd92407139f882cbc3ba615d30ef1981e43f660cc3253cd31e411ba1fa304c987f9c3e760d0705b48d5f298f317b104338319c197616bb05838751c3bf60b690b78858c419096079860085ec4152e16970f9d832ec18f608bb0afd876042de21f6135dcc78442e214bb98bc987e4caeb2173d286c9ece43efa08fd11078337c13361d9b0fb985bcc17560c9b04ad858ec1896083b219093cc464c27959109f85e7c3a3a4cb9047682c0c3fa61dd30eb28574c3f8a0cc304f187ecc152e4ad10b4b532e6176217930fc9874742dda0aed047887d4c3ba628c90ae98788ce4e140b98ba287592fe730bb10e8e85bb415da08f110b4821448e730a610ef85ece68ab273d9060a9dd6486425ed119309a8e43d9609cb0ae582f2c3ee60cf30b79877cc3cd61feb0b0d85a6c3ed60935271c87554efa25e398e8e87b34f1614e39852a85e7c56ea0bad05f1855343c461592b51cc20043f260819060c8b6942e520949046482d243b9e0b8f0f6282b843ab217830ae98330ccfb216810554822a4165e154f0b92824442dca08391c428331acfb308010bb987dcc2ad609350b1092f42e7b31f1d0fc9879741336159b0bcd87dcc19e61df3193085d2c3d960bab0ab58286c193615ab04b5857cc10320c190b949db64aab274d8bb6cc2004171e0ae12a6c876e47cce1749059785a042fc608a90aa7824443a4a1f11171a8acd2e9b316992d7455366100209c90500825043a8209350eaa8f4fc3a3950d98f4f99264beb26d51224c57d66893208012a6887c72eeb349590fc955d663f2661592eac96564113a1f9327988c98411ba0cdd36a89556419bd5d598fc99e56464c245592aacc55cc3ce615d2a2acdcc6419bd79598fc99656611fa0cdf24acc55cc3ce632610ae958566113a789905019ca64e932089d0bc987e4c2d325f99047e8883c19be1d9b0b79820ec86424f31046e8c984147a1d8304c98574c176617b30b998778c3ea60b2f0562901c42a9e091112da98f22bf330bb10bd8822742f261f9318c385bcc18961fcb0b1587eac2d36083b049d99a643b9e432127988c98411ba1d830ae985ccc3ea60ac50419875942a461fc529248337c11e263c90f7887cec13f649e90b7859a663e3a63a91ddf8327415464371044c5ca66113a1e9f27988237419ba2c0f324c9b54419bd749985c782e0cde616499847e91266581e0cdebc4cc2274ba320cdf047e9cc64daa20cdd37a893a2411ba0c1916d282e3c3f4e09490ee782b843d8a1f3b0ac387562e63324eb102e98ea47bd63d9d1369574662f62089d0f09920a48642326127988237419ba76a937b48773c3f465ed13fb482e3c630e16f30ed587eac2d365ae931e487cec2e7609fb062390ec414f61e7b065d87aec3c8e1ec738f487b2c17961f730ef985dcc3a560aab0fb585ae4bbd24fe90b7287be419f21d5119fa53fa62f620b6504e2857142de21e112c3882b442c621e31059785e7c2d520ae30502577a610020c010f14884fc3b02179f0ae0831542d020a15049a527a63c226948b8f4c7e4c570e32870aa782cbc3a4a16e505a2857143aca15d3292485ccc2a495ae98f8e85e4c3cba099b0fb987b2c10322b87194385ca42a9e0b2f0488874943a3a28b50f9d8331c2dca0b450eb2949242d661524bfb4c2b843d8a6828b7b4c20043e3a1db931d482e3c15c26a690f2e8a19413361d9b0bcd87dcc2de61df30f6582eac1936095b0b1d8312c2be60819060c87c0c129217490b40822a42a9e09110f88831ec14f61f3b065d827ec3b0e56c905a287562d4d33d7d0bd8827ec87620a7b065d8761cc0d20819060c85ca4195216a904a48553c165e1d590e928b6143b8a3640b034c7b2c139615cb0fb9833cc2de61f8b0bed8556c3c761fab0b4d87c0cad921f4504628cbb2c7530bb10f8e85d14630e15490b798306418961fab0b4d820ec3d9609cb199c949243ee60cf304788266c11561e5d2e1887472ed531e9f043685e8c2b2609632f148773cb1520b8f18c39c8a4ec5216f30fb98226c2eb6083b0ff58246c18b6178d3d94562a615c260a90fa8832445c6a4e28b054c30048e521f3b0b9d827ec87621d810b3d8916469e14729863d96ec2f6531f930ba28c61c2a923d350b798272c66721fab06798236ca2521dd30ae98778c2bc60b2f0bcf85aa418aa783105e6544a62f261f530b518289457715e2984688fc1c9c53239521d85d8a63e3a1ecb0635855ac10320c190ede87524706972298f8e879741336159b0fb9833cc3d960c6b0ab582b2c10322b87194397c442f51682985148756290531f7d0fea8883c13361d9b0fb985bcc3e560bab050d8326c12b61f5b0b1d8312c10765dc939e4c27eca7931f3b31e4c31ec87930c910fb096ec2bb9360c905c787c0c15c255c985d890c84581e4e490f4f8c984427e179f2b6497b24839308f10b7687472bd930bb10af885b143e8a2c76ab64c2ec42f6217930eb287f14a49208f10f7885bc43a3a1e110b5987c443ea60c7b0f3d8774c10661f3b0f5d8328cb0e21ec70ee787b1462f160c98bd8822742f261f930b4c90c84581e1e9f19309e9243de20cc50b78875943a3a1e110fe285acc3ea61dd30ae99392411ba69490ee785524f2930c510651855e2d2931f930fd18264c17661de30597901c42a9e2e951cda539263f4e16670f9d856ec18f64b30bd24c2ec42f2608f12924909243ac9524985d882c243a39424985629f1268ee21f52ae24c2004176217930f04823c43b221d1d0b4085acc13a21deca424c2004176252090f8085e843f421771042b82d5c3eae16010b2b82ae4efe208d7047e88c1c3cae2a610f8e99a241406158305418565ced12173d27448797444ba099b060c87dcc2a920c2b0fad87b6c2f32169305628268a9d136f5116e35da26113a2ab7046e59a26e9121d970461824442f860ce704f387cec2b76097b0f8887d8415c2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d810b788ab443de26dd50e8e5c8d62e221f612342858c4d6a97c358bd8980d419c20b110b78858c43fda1e8905038581c197616bb045d82d1ccea960358bd897f54d77216f0afeac7bc43aa20c090ab687474dbaa43d5153685c4418020a113baa87604722a1696a1eacccfc2b2a1fa30f7c5b75617620b810b8885ac42bc20ad10e9885e7c2dda08f111808212c11520a5506798302c3c416ed58600822743f2615fb0efd85fec197616bb0add8751c2ace1697055d8319c2e2e15d30ef195554ceaa17110508878443b022ad10b589dd54e1ab08f504ca8c15c11ba1e050661879f42fea1fb2bbaac2fd43bea1fb2b3aac30043ec21d8104989ad563e0a16b105bc8264aa6ab0801064d82a6c3ee60cf30bb9828ac4cd21680aaaac22743f060a3d04c95e5563f265595066f8773c165e3261212a95564fcab74550ae285b94164a53c9232a5595619c21d511046519562f6209fb21d885bc414f60ce10ea882db454914255866387b1c3e761ebb0f3d90ec2e8ab17b10fc98574c2e4a63c90f9d827ec87621e7b0f5d87b1c2dca09c50b78878442c625870bbcac7d841921579585d885e4c15da16ed0fa985f6c14761f730ef98792c2c96369ebecac7e2c3a96170904785365615da16ed1a0455656d782659585b99ef828b2b08010f8e9cd943dca09e50ef28597418ae17d7043b87cbc115e0cef057785bbc3dde09ef068085a743ede0ab93a0a90a54c52b2a6128b250a562d1e62e5280a9125411fa15ef05b98c22440ed4495849a855ac3ad60b6b0fb587dcc19e616f30ef987e2c3c5617db06458252c1456161b0fd582f2c5f120c19040c855242e522a6105d885ec42f2666150f888318419c216f10504823c4198a1d650fe28f2d4149e1e250bac87d4c2f320bd30ef8855342e620950b30ac2ec42f6215e1048887844149e16f10f78823c42c4a1d650f4c82764188644b0ba0ac280c2b06168f25728578412221e1105279df94a02b09fb0bfd87cec2b760ce70b8b8b8047e6d77e58bd885bc43de262e525f2823f4efe215eea5f2c2ec42f2609350ab582dac2ed61f6b0fb985bcc13e61df30fc5878ac2fb61fab0eed82f2c11e22f89060c858943aca0ac50f4c87d4c13b217330f999efc4152615ef05b99069295cb4b65367287c44c5cb0c7b0f9d8785c5c0256b0b672c5ec418c20ce10b7882824176217313bf8857bc2ce608fd1b3d824d42ad61d6b0fb9833cc3f160c8b04a5828ac11e223810662825443be14b65974a827eae6cb62650f7e833dc18de155f0a8f82ae454c25fa4bab2c20042ee61e2b0b40822a43db1596584e78e5e4777e3e43060c545962b060ae1139f824443c223f370bd88339c15ce1f3b065d827ec2d0e1d870b7882a643b8a1558b132c2ec42f2677a50fb887e14108a0c450b2287e5c3bae1db70bdb821bc2cde096f0638825c418a6331f0b5757e96ad6230893d58881daef4b43a5066b82f5c126e1537041b82ae454c26bc0b9d2c560c15c225f50be150e96ae4a08730ed282194b34a17770bd78297c2cbe6bc1048f566967a6e56a50afb855bc16be4821046f5069616861fc318448339c3e7676a584fd881daad4b2f89199c8f9e42fb6083b061d87dcc2de609f30ba5855ac3b36220f060c82064d14a1e97042b82d5c2eae58a5b5e08595ad14b1f1d18c39bc94fe4a1e5d2c5882722fe4b08011ff987c72de4b0801143285d2471395725860085ec4113a694505c483124149216490f2487a5c3f6e1777057b87bdc2bee15810bae859dc1572634505b997094196e15830570825642b0e1d8705c387cec197615bb04fd8785c14f60ae70e938bf543e2217c30f0882fd42de20b6d067a570962d3250450b798312c2a961fab044d85a6c1076093b2fe287474858a1f3b0ba38331cbe895fc585d885ec42f2662c50f9d831ec2c8e0ce70e8e823b4918a08f10f78833143aca1fc50b5987d4c3ba641c50b78878443e220c610ef8856442df21e2314648280c104541c58fc9857ec2ff60cbb0add87e1c2d2e17170ae985d0c410e1fb3055b8778c80e215b6b162c7474858b0bb10bc9823b4918a08f10f78833143aca16b30fa9877b43ba640c4a462c5e4ca49215ed13ce87592818b16cd21a25fd16c4e216f0afa2c2ec42f261eb70ba2875943f8a16b3058485b943ea608f10ee987bc42f896345be6882fda868b17b10fc9827ec2f8e0b270f0b85bc413aa15d30f0885d0c2c196945a4248237c2eae16f70f378597c3abe0b1f25dc82b942eca15390b9c8553c171e65f10ee7941142de60c4b382287a7cc9322b87224c9bd44daa17445840087c742d020a55049a87c543bba17dd14645c116808a7884a822c766c441e3186a022d6614570e3187161387b2c13960bcb0b7987dcc19e61df30b4d87fac2c361f6b324283054126a1d1d2ac2978e456ea78b0aac2c5e4c3ea615ed2d585e61618c21710acc2c7df4441e099b0fb98326cc90961858bd8822743e2e0b330ec182374760e0c670ea8890928d0b0c010bd88785c1a2e17170f9d85aec2b760c7b055d85fec3b0216f105089521619c21710b242c747411da6884bc42c337c11fa4558b442c200418021f1d044e8784cc80a62f90f0b8345c2e2e1f3b0b5d856ec3b760c7b055d8319c2ff65e0515c387b2c17961f730ef985dcc13361f6b0b40879742b8216550b9e87604126a08dd0fb085d4417ca1e2904e05781610020c0105d885ec417aa220f0acd85e6c19e61df30605857cc2d0215c1045487604f5a21f61047885c443de221b4b202c200414020a150ea494fe4441e099b05cd87dcc13e61e4b06158286c3eb60c1b3f9c8add42a9a1d4d305087a8c14820ac50fcc54fe610021f1d15c38c61c3d9609cb05e585bcc3ee60cf30ef987c2c2a96162b0a9587fac1336161b046d87dac77fe7f390f2e824d456ea0ca90f5e855343a9a15d93050829042d4a1f98b17cc200417621f1d044e87e4cd6f22b870f6587dcc2ee6080b04cd85a043cba15c1045485cf42caa7ad1047896ac43de20cc50ee9901c42ba6) (ReplayFast.packedGroup 6 0x90b06028a4643ac20b63044c8f11af73b08010f8e99074a93a1ecb04e58772c17961f730679827cc3be61f8b0f358242c14561ddb0fb597c742d260a93254e8cf44125e098f0fb18238c44ba0b4921a885774126a1f990eaa828043ac14a9d85d887c742f261645064787f3c3ec6225d05a4857743b31549d860c820649e3a5f1d304e8cf4412de0c8f194387f3ac13b1e5f04978ca1c131d5f1d8f97833bc67a14f1d840087c743f160c4b0fb985bcc2ad61edb0ecd8e5d42d260a930fee856f43cba1ee504f2824d2ea3b080105d887c743e0208810bd087e8416e217710eab85d5c3eae15970bcb9f0741832081905a487ca42d521e5d0ecb8266c11861f730be1830ac14063e26be0ec772c788e09f305b194e42e83b6eed144490fb2c83b08010f8e87e243b6e0b771ee289c9467a1501d8b4982a4c2e461f630f2e57fb610020bb1054887a442dae09d70aa48306452720a78b5f6c7c742f2609fd05fe965942b1d43ed846f85d5c2a6e16f70b3787bbc2cbe155f066f8773c165e33d1047e8a5943f1617490fb987b2c18315eed865487972dddb1f1d27988ce5464c242553f2a8a22411be17570a9b85bdc2cde1eef0b2f8557c19be1dcf19e8823f43f160c4b0fb985bcc3d961edb0ecd820645b4a5c50b076c7e3c15be1df704af8235c2bde1d6f0baf82cdc8edb50451f008cf42b6db33d10fc58312c14961f730b79827cc3d96156b05798766c441e0c19040c9fc943cba58b11c4e5a5b68b2a16650f5282e942d0a0b850ec282614f4da4e6d8fdb879bc16de0b73055c9b6c2f4db0c01044e912b418920a490f2482bdc3dee167705fb87adc2b6e0b73055c9f6b43aa26fad375685b94198e0ac70f9d832ecba5a1e4705d1833e2df5b17b10fc982d94164a17250b78827ec2ff61f3b0add8591c2e2e0cf921d6c2e8c2ba57dad8bd887e4cc35a0b65059285c9411f2164704a387cec2d7609fb0f0b8325cfe8961adb75685b9411f2296905635bab62f621f930ae282714955a170505828778c2c622224a556c5ec43f261d4705a3832ec2d7615fb048b8581ce95b16f10ae987844876944adaf969c2b2f15b1e0727688241ad15b164727688791ae15b572d0f8f82c7c15727f2d85b98d182be5b1d5f0faf82dcc15726cb0ab96de55415ca176504729e8b2b65b089d263c82372965b17330fa95ccb63de253f4a996c346c2db616e304165f4b63ad20c84ae96c5ec43f2609fb0f0b964b4a0e216f0a296c2004c25a1792ac96c7e4c3c2e0a970ae98778c4185612dbf469b8b43ea608511a365b8b6100217932bca82bb414c2346d0fa95e8b63f260ab90a9c85ce411be17570a9b85bdc2cde1eef0b2f8557c19be1dcf05978553c171e760d04698774c174657cca816c747419361f7304cd85f6c5cda1e5d0b2187d4aaf9b0c0139c6831843ec20ce105889ed34919a16313b6685ac411f60cfb0f9d832ec2e760c0704838791c3b021e890f7c8570411da1529066e874741536535506798556c160576cd8bc98564411a21e9f0ef88792c1296154b0fb9833cc2de61feb0bed82a6c3c360cdb0fa98747415da2b750ea682d34182a1ea2a466de634af1a15911568824c42b621df105d68252c2f3e0cf32bca82a6c3a397b4d8bd883074b09a08d10f4f9993455a2798d0b78824c42b6209fb0afd82eb43e760cbb0f8b85c9c174e08e7040e9b93412ea0c0d050687b543d856e4d8599986142aea1ed506065993617620a090b18823c43f161f73064d9d1343e7608fb0ad882eb42f3e7e8d0e8e5d1361802173b05dd876042b824d0cac26c2ec4af1a0a090b18823c42d621f8b047d87dcc3e760c9b06039f4d2af1b0c010bd89e6342de216b10efd824c44121738da9468578414221e1115689ba34f31a16b10568874c42f3e7e8d3cba5e6362f6208fb067d87cec197609fb0403959542de17e8d85d8936542f256e8d8bd887bc42de209fb0f9d823ec2c8e1fe70b5882be4120a0992a946c2004180217b10b88831ec14f6167b0f9d832ec2d76173b05dd827ec180e0807057d959542de20a090b1887a242d6208ed0ac885d4411a21d810f4f857049a1a1d1d064d82a6c3ee60cf30bb98252c8e721680a686c2ec411e223010fc58312c3a920a150fb985bcc3d96156b0ecd8883c126a17e905ca85ca41141760d860085ec4113a1f9338ba87cec2e7609fb060382c9c3f4e09670f0b82a5c2ba617330ef1917d4876a16f10f78833843aa21711053d859ec197616bb0f2382bec2d620ad1049887604170253f5047687ecc198608dd0fd189862a7eb080105d88747419361f730bb987e2c92ea16810ef0823c28beb0c010bd8822742bc20a110f0882c44eeaa2ad10ec085bc417021ef13e7a82b448eea0a7b0b3d832ec2d761e470a9382d9c182e5555386a5f3d610020bb1044e8f1d4526a167d0b9e8330c3f6628f9047685e7c3a3a0c9b0fb985dcc10161f8b0ea58246c15b616811c3f823c28eeb089d22ba833ec3df60cbb0add8549c16ce16172aaa823d4132a08dd066187ecc11da7974a2badb754f2eb49750fb98326c3a394975beca82ec2e2eb0bb10bd8831ec11f61ffb0b238271c124e09a70eb387f9cddaa48b50fb985dcc2d161f8b0ea58246c133670750af0828443c222ad10b7885ac43de20ad10e98823c478ce179eb83ad81d43ec21710b03ac5ec43f2661b5229a82a6c19e617f33eda822ec15760cbb0b5d8281c1a2e15d321da952142de143b58b189e1c2fb6b08010600876042e2215c10498831842d0216b10ea48564411a21741050a87a7ac36b0c010f8e822743f2609630ef185f8c3fc615d30bcf8245c1a2e4685065d85aec14121631050382aec18ce1e890ec08237411da15c1066e85f443cba0c550416522d6113a1f93064d914d43bc617e30ae98245c1a2e0cbb0b5d8281c15760c67046e87e8cda6a17110fb091a142c627d358f44823b43a396d358600828443c221d811568898628a6b0c010bd887e4caaaa7c350ae98245c1a2e0cbb0b5d8751c157672350508878441622))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5863055c9f28c156e1fad213185a4c3c4617230f5b823443b623b9b0b7c5098e10021edb0eed87dcc13e617730ee583064103208c91a3b5618e42f66c51060c82064ff460ab70e9c9f28aff4708010f8e85e4c195208a90f2e8266c3b36179b0fb985bcc3be616eb0fad87b6c19d615f30b4987ad42d0217490ea08590413460bd3053a5668e3e3a33d10fc58312c15721f730b7987b2c3db61d9b3e51884947c1e0ab70b49820643fba5eecb551d1c8c2ced4aa3855088fd2e5470c390f1c858e4e50542a3855b9f28e12227c3113d65b28e3e7616bb04fd859ecb44564a38f8e85e4c133617db3ca15a28e2bb616f30bf585a6c2e1a171ca051c5e4c2ee60af30fb985bcc19361edb041d9cd428e470ab93e915ec8e19ca2e011e7a8796296471d9b1f078c61aa6471f6517008c71417b17d23b9119348c5c024dc2a691c279cf84655238add878447a414523b91190f245c02097b0add8279c6f295123851c87592c2470b89047b9b50afc471f9327119c88c2ba54e23844e87e4c3eba17fd0ffe97e0c17855a2384488f12443694a23a6e19c88e3c2e5fc30f9d831ec78917c238bd88339c13ce1f3b0add827ec12f644239e2485bc2f04708010f8e82bcc3b361681056487972c04715db2011c5bcc2d361d1cafe1c5ec43c2e17170f9d856ec18f617fb10da82242b7871edb0aed9850c3ee616f30f12858942e36169b0ef6874729b8727370fc95d70e536e49c30f9d831ec19ce23b7132289922938709fb0f0b88edc73ea2648a0e1cbf943c2d7ec38bc987b6c13b61f73067985f6c3c763bc50fa95eb0e16da16f0ad61c7c742f261f8b06258592c3ee616f30ef987b6c3b360a3b054985a4cc9871d2322a15130e9286099b0acd8766c2f361f73067985bcc3be6158b05d58326c3e360c4b041d857cc11620cb125a1971243ac94b438bc982b14198a7c48b1a1c2f6cba861df30bc55750e614e28c6b6a1d3cc4bf0622550f0b8b8d4908545438b919e50e3ea615630f2e5a50ea792173aa4a1c7c7416fa097d0f2e5850e2bb67a430b798562477916e438412919f484fa15db19e885bcc77917a4385d887b6c2bb61f730b7987e2c3f5633d11d885f10e2e0e08870f9d85aec2e76544384fd9910e2cf62076a221c7b0416517843856085ac2b087176305495a10e16fa467ca421c345c2e2e16bb0add82aec2ff62076afc1c339c13ce1f3b0add85cec7ced67838fd38319c2cce1f3b0b5d856ec18f61dfb04dd88eda870708e925de830e412ca0c650f1c858e4c0fa728328c19c60c83060a8f38415c60e3cde7082a8c1c253c189e6302a0c1c230ce1065e838bd887e4c3c8a09450ea287abc15c209110ac187f6491061558b941c3004113a0c490524859243dee1677065b82adc15c209110ac18230c12b217d92441ce2142b0d7083844e87e4cc6061ffd06018757c3a3e094f0ec782b84122273a50f8887d9418f61f3b0bc387f62a60709111f5658c0e180217b10fc9991f411be16f70b3787bbc2cbe0b1f05c78553c15c209110f88831ec14f61e7b0f9d832ec3d76173b04fd8301c1a0e1787059387e9c3c2e0a9704038761c2b8e1527044b87b1cd9fa5ffd05b287c94114a16f10ae982db42f060b33057a830243ab208cd3ffec7b04667d5ffd860085ec4113a1f9322fe85b0c158615d3046e82f142f061d590b14854f43a7a1d810599823d416da15f50b78828c43d1145fda77e820e2f3fb0c010bd887e4c3b8a0bc50b788574cb0e21fed293882c8467494efd8b7285ec4113a1f930ee282f142de215d32c3887fb4876a0a310fd98583418fa1768b67ec22743f261f650672999f419be08fd2abe820e42e52417d05979edf43fd209490eac85e0c170615d3046e876cc2cfa160cbdbec5e4c3d961dcb0fb9827cc2fb61ddb0b4982a4c16c61f630fa98248c44b9557d844e87e4c2b660ac30ae9823742f060c330eac874f415e9417d86008227412d215690ec082374170622ccb33ed55643f25467d8f8e85e4c2d260a930b918748c16c61f63107d509f63e3a1f8b062587dcc2de61edb0ecd94072c8fb787d343e8223af0fb62950b279a1f6672a326104618b8043f85607d8f7e833dc18de155f0a8f8563c3c9e0ae128b2824443eca0ce51b5a87c42977b696d0ac4855942b4a1fa505329c6f4eb7a0c6f335e5d6f6cb7a0857335e596f6cd7a1f8505eb82edc2f5e58dd27365c6f610021f1d05c487a5c19ae17b7043b85ddc19ee15f72db659af6b17a1efd05ab824dc11ee086f0b778297c16be5f2d19e8823f43f160c4b0fb985bcc3d961d9b206e88492b17b4d3d339e82ae42e7208df0bab854dc2dee166f0f778597c2abe476d05c759cf610021f1d2e9e9fcb411be17570a9b85bdc2cde1eef0b2f96db2ba7b155f3bf88547a9a7b6cdd055c90b7411fa663d289e98b74c83a423d314a8547aa27b6e3d3b1e8ce5464c22e013fae5b8f6847a59dd320e5d8f62a3e65dd35f6598f62cae4f3119ca8c98484aa2e013a0e94594fcaa7f5ca11ec7c742f2653dd0f658272c3b961f730679827cc3f160a2b0aad8776cb5ba16932cee9ee74cfba7edd19e88314c60da15dd058159f76123e4f3119ca8c98484aa2e013f2a9d072a7bb0c19040c93c74b5ba59dd3dce9fb74123e3a0532eecc98484aa2e013f2a56776106e5fed19ca8c98484aa2e013f2a9a572fdbb7b9d19e885abc191e3261212a855245c027e550ba756b76c5ba52dd19e898a542d5d52ddb14a8247ac5bb6295041b50b763e3e7be128b2983b2d9bb17570a9b85bdc2cde165f0aaf8337cb1bb33d1047e87e2c3ee61ecb060c903769e3a0818bfaec20043e3a17933076823f4ea3a695d0fce8217413fa0bfd05a985d4c3c6e158f0a978cf443f160c4b0fb985bcc3d960c2b0579820646fde22a4b4aec200417621f1d3dce83204150216910f48855c43ae215370e9b878042dae15d7382e8306410320b490f9485aa43dae1e5d04618266c3b3617c30fb985bcc14061e0b061587f2c3ac22268b82ec7b2c13961f73067985f2c1556) (ReplayFast.packedGroup 6 0x16f3062a8295415e61d9b12cf5e92ebf160b92ad25c20043e3a1d350a9a82854182a16810b2a87972b8971d8d11db5b12e2cd208dca625c7c742f2609fd0efe92e2c2a3e09651bb15a12e3f16164b0fb9877cc19360a3b17c482c72bf170a170f5d8321c1631778b8bd985b92af171ec50ae4879628f171f3b0b5d8785c2dce4dc2a5c5d5984121d738b8b50832842d01638b865e8797287171707068c5f62e7d6a1e5caec5d928c12060801325187f94146a1fc10b4085e042ce9698b8b918748cc945718b86818748c1065618b85e087cc28317090306819928cb5156e8b868182b143b31768b8bb982bcccd171f730b798326ce0015a8b8f8e82a4c192639750b6e8268ac517163705bb8317c3cbe095f10cf85fbc646a091eb245c5ec42dca1dc50f6285bc42c622d84b845c59e43e5608ab0fb9833cc133609db2785d250c2d25770b8b2595c2e1162650b065851c2e3f521d2505ec56c2e17420a010ed052c2e11c20c08b985c59844df1530b8b018228c1065430b8bb18e152fa171e2d185b8fe92da171759044c5342e15f63bf8ba85c7a34b165550b84b09eec2ca17080105d88c29c5a8e08f0b485c7c74183208191f3387d248fe5410badf9857cafc1708c305ec5782e175a3bf8b705c2eb4f4154e0bbd0582fbc3c5a2c0f0ef75182e768a0c16bd05df02c11f61efb0f9d856ec3f4e1e170b0b8ed42f8172fa90ad8854c468a233511da85502e3f4e0c670b3387cec2d7615bb047d877ec13763bf8b005c7f8c80171d310f825ffce104a40710f948cce45f1208192338820ea8fe715f30b5496fce3be6179b0f2e52fce2d0a098505a754fce410e15d2b1f9c2614b9e543f38600822741a320b190634821a4409155f385c98764c14fa26c8bcf9c7a34da8559f38ec69a7cecf0675c2a4f9c265c8de60b2d2c5285f943f6a16eb0f7587dcc19e6099b0eb58e83a8de753010f2b5ebce195a0b0d3579d7a4c4dbe0965110798bce407e171ca179c2cac195625b8ae79c20043e3a220f16d28306445960818a279c2584d2e178f3844e82c6443e23278a479c2e343b6224591640583ce10021f1d0bc98231412f21f530fa485d243cba168106548590c9c816b73843182e4c72d216f8a9b9c5b1451920bb50ef85f5cee1661e0d058682434ea665873323985bcc2d36083b049d83004113a56730624829242c921e490fdb82bdc83261ef6ab39d09cc14de1e6f0557856bc15726233345985d8481660a8ea139d31cc157258b32fc18de5298e71d5f060f9e1cc3d3d64738ecd8576cc1657873b959926cab0e708010bc99cc647c1e157d0bbe8266c2b361d9b05cd85e6c44ba1f73067985bcc13e61df30ba582eac14360c9b0f6d858ec12560b5b0b6d8312c3f96083b060d857cc3a3a0c9320599dcca93670c012b5987eb486664cb30ec0881dc3eaa09fb1ebc832d2ad671e950fd690ccc156a1fc70f9d85ceced4972b38b9c82e3c964616f30b4d820ec127640b2a659c5cec13761f3b0add87f1c2cce31a8ac59c2ae4da8568b38fd690ccc192170b39cea8db94c1673e0f0b49502ce2f267c5323f187474daa60c92bb99c7c64116657630f2185a04547e08a90f71877a4139a22f2b199ca91419694333863d859ec3e7616bb0b9d8e29aea67080139698280410820c4134e9900cc7c1e157d04f48266c2b361d9b0fb9833cc2de60c9b0b85824ac16b61fcb0f8c9c8cc77fe1d1cb919c2b64eb261ed8b119c300414de1e6f0557856bc15721fad3ae987f1c184e1f3b0b5d85cec2cf630c10ec0540ce184e60338b5d859ea806717930b4987b6c13b615db0fb9833cc2de60b0b0be5878ac133617db042d85a6c3e327993061e8580c3a3a55930fa95d74e18020cb514d487d54500179d386008a4442f6169d3af698f83cf326169304818276c70ca0c3caf69c266c3b361f730b798326c3db6163b041d9f14c19256ad385aa89014196972d3840087c742f264d531f0785a4c3db609db0aed8776c3ee60cf30b79827cc2ee617cb0f15874ac3fd6091b0ead85f6c3e9608ab0f1d85a6c3b9616810be082f043b821fc105f498e4c3a3a1e5d3fc991f8cdaa7286d11ed5354e1002179304cd8566c3b36179b0fb9833cc2de61df3064d87b6c2c76092b05ad87f2c107615f30b498324c2d02157d04f4877043a3a7c53045987c643c861ed8be29c5e4c3a3a47e315785314e3f5a08d10ed8833ec15f60cbb0b5d87eec3c8e167b047c83244138a09e0bfc9c7c743e3209c91e8c9d5947d0216a50b5e87ae4f4861e792de1831442f1a1fccb1c9c7c74193a0b490f8c8f464eaca75938f128790aab270ab31dff8789413b179938f8e8f83c3cba169306548776c75ea0be8a0c9d668cdd265e93858688bfadd270c773f318f83c2afa177d04cd8566c3b360b9b0bcd889743ee60cf30b79827cc3be60bf30f2585d2c17560c6b0b758286c1936095b0fad87b6c2c76092b04b582d6c18961fcb0675820ec2e560c1b0af987ad415727ca3055b820042dbe1e3f049f854fc3a7e0b3f3af182ba4a42671130ea4875042c826d630b81829d2e227179333098548c2fa61d2305e98aa94fce209c904b0829d2cc2717930fa9878943aca087904e4833148ee152138bc98324c12c65be33c0987d4c3c4a1f330eb285b643d321f18bc09c5e4c10a61dd30f2191f8c3e322025151f85b64118a15b70fe29f9c42e0a1ef1255651f8e158a0d03041956f8e3a9217492bb1832dc3d6e09770f62823443f5a6de38ed89378e773608f8baf1c2004176217930f6f877a43e7e08a90f94832fc2d0215550adb87ae42d7e09df04df876fcb6c60c9304b195d8c12ee44e30ebb8758c3ea61dd30e8e85bb411e21ef10b62875943f8a4aad0b825138e16aa16ad13d48577c2fbe1fc70bdf87dfc3e761d7f0f13879fc136a0c7f0eef55d8e122a154d0e8e827343f195b638bc99a58cdac609a30fa9824548ee21661042885d02dac708010bc985f4c17a67e710b30877c42a820a74b4b1c5e4c3a461f530f12875943e8a4770bf31c8c1c12ee)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f5f3a8551eee2f621e170b8b87cec2b7608fb0bfd8b902c7770b730bd887e4cb3761e4504a2829bc155e0c6d22ddc2e34887579bb8ff19566ab37746bb34ddc207cea1549bb8fd38785c7fcd51bb8ef7878b417dd41bb8f8e9daec794a1edd0b6e87d32ed770b490ea482c5458ed46bb86369f2ece9755abb847d87bec3e7615bb0fd38785c2c2e3fe6be5dc2a34b8355cbb8b5d85a7c182e49eaba5dc2e34e53554bb8f7b879bc3abe1dcf066f8307c18da5b3b285dc30042f62667d0f0b8345c2e2e1f3b0b5d856ec11f60abb0bfd954eab677168d1d8f5acee180217b10fd38319c2cce1f3b0b5d856ec11f61dfb04dd954ee2b621db10ea885d4452e1593b8edc826142e8a15493b1d544eee79243c9209dc31ec2cf61f3b0b5d85cec9a15763b8bd887e4ce0761e4504a287edc14de1e6f05b782dcce876726b2980970ee2b5e0b2d261dd406cda21743b8557831b4151a443b855c8f85c2dca36d71bbc8331ae0775d5b0f7b8757c19be54db060f9db2c91360c6d376d9276c5a1a3e17170b8764c17266beb1df38a45c165e1f3b06138bce4a636173b04fd85aec2a9e0b1f0b3d854e4476d49db8f068b03c3d3e6e0b294d85e7c3c5a5b20b76dd99f43c2e0d170b8b8b4343e7616bb0add8783411f60abb0bfd8efe44272179f0f4f878b4a5362ab915b25536ee4d650450b7985a6cd6b60ae5333e8785c1a2e1717193087cec2d7615bb0f06823ec157617fb2f0585e7c125a171cb5adcb03c3d3e0b2d117e99d2c3c1a0d0d34a25756e113a555b0fae9d56e3d1a5f2caaaddd42c17ee0b7323cd9db2c91360c77063682a341572525b2fcd8788c17260c17050b85aec3d76167b0b738289c11221fc3392dc7fd41969525b85d885e4c5e72531b0b3b8eb1412ee529b0f658272c66721f73067983094144a1f8b0bed822ac11e279490fa957e6e85e62bb90b798f4d41832449b16f651e6e2baa726b282285bcc18961fcb0b1587eac2d36083b055c99a6c14061e8d32cd5566e9fd6600ab2cdc208c15ce1ee7065d87aec3e8e1ec7274d858b4125a0b2d0ebb8c24412ed4e9baf4997d14dfd60b1cb34dceefc4702089905ac913cccbe14a9b86368f85ae5370ab91cf754a6e10021de91e9a830645bda0aa3224d85bcc1956376721795126e3f96162b0fd59a2ac3ac9489b8ed28be24667217db041d830ec7a6a0c190fb985bcc13e62ded061587cac1656082b16928ad9c3d71531b8bc98bce492361ecb04e58cce43ee60cf3051285f2c2fb60a2b044c9ba2c3ea5491b840087c74d2161de91e9a82aa45bda1681056e879843f320c2b0515858ac3ee60cf30b79874ac2f560cab159287592f837326118fa5706e113a1f930bfe87ff43ebe0b7314868570af0372d0d17005606e3f223534b40dc5d147111481b946a85ec2e0371e0d103b5406e3c1a0d0d058692122ffd717392ef557fae5d721f92b7f5c343497794feb99b28764aefd71fa70b3387cec2b7609bb14d356fae71ea0822b5f5c764c43ce0b92b9f5c587ca7d70b8d36a158fae3f2617870f0b94fcabbd70c910448830042f62176104708e3043b0179eb85c6883a2b3d71e230501820ca93d7086305c95c7ae2c060832a8f5c5c8c2cf161eb864985b7415257eeb85d885e4c13da1eed1a045dbae424e1692ab75c7c741336638b3d75c7fac2f1a3b60b575c2f4c2f694aeb8f8e85e4c3ac617632175c7d4c12461e5cae75deaac13361d9b0bcd87dcc2de61df30ac58312c2be651aaa475c562c96421d8aa875c7c74c9861792a075c5b943f261ef9047c8318c675a15b8abb5cb8043c2e0d170f9d85aec2e0e0c67135b5cdae18267d2ca9b5cbe1461e21db11dcd83004113a08d5066a823743b020a63130c5e5ae2d766442acb5c3004120e1d870aac8796411821d28a0b5c564cfcd71efb0add8585adcd71f930f0b8e3e491e1566b8bd882d442de20b250b7285b1c2d7624f4b935c20043e3a1da504328be2466723e790bed820ec18761f730b79827cc2e96156b0ecd94114b9e6220f060c82064d14a161d27d5d1eac3a8208c91bff878d28f5708010f8e85a0413921621041e878d2a75708fb057d87cec2d76173b04fd859ec9a9575ab918a9928c66d965ab85d8820947d021f290eb287d146aea2284a8d5c74b4ae1561ab8f8e8306410321f492f765baae2f6216e50ee285bc41a2279fd041c5eaae3e3a179331a185a4c152617630eb18797412461f530bed820ec14761f730b79877cc2b160af33b855a2ae3e3a09dd1a7b9b42c3bd160ab9de28a3242cea5f2b852085942de5708d1339589adc7e0e173ab395c321c3d7616fb0ed856cae2e0e0887064387cec2d761ebb0fd38785c2dce0a1711088d6943b85552b8ab582dac8a571f730b7985a6ca055692b9a1a854d410aa7f4aa895c9b7cc5e5612b8f8e878542dba154caf15ca75447a56e2b8eb182a4cec57080105d887c742f261f530eb18324c164616fd0f2a87cf4105a1ef51736820842c121e2505f0550ae5062534b2d25510ae3cd235b0bc15c77bc135a0beeb415c75342a9a1f230b28540ae1a1a27feb015c2ae48f95402b8eb187d4aff9716ad15e457f2e1a1a4382b7e5c5e4c2d260a930a9189212cf9715233f4651f2ed3e67bcb8fb2833945c0236b5068b85c5c2d7615bb055d85fecb8956dcb8f8e85e4c2ee60af30af987dcc2de61df30f6d820ec2f363e0f0b4982a4c164615233ca15bb2e16461e5ca765c2e44f76176cb8bb987bcc7cf21f7304f987b2c3e563ca50b958ac92a5970c01065a82ad419aa2b48ae65c7eb45d516ccb8ac1855642b0e1d870f9d832ec2e761fa70f838f3229197170723c58221aa1971f2306495832e3b5a30f8a065cf83cb5857f4b840087c742d021e5d24a18d17aae970ab90f7b59d2e581e1e9f35a59b82c2f3d6b4b941899c0296970b191b9383462a6971f1d136f85f944fca1635056e98e2a9a971e8d103b5d52e7eea0cf8aaa5c551c3a8e1f3b065d85c1c11762688a4a5c7e4c3d5a3010a8a5c20043e3a276515b2874d42a6a) (ReplayFast.packedGroup 6 0x5b978600822743d1a2c67044887f0c10460a1105a18760411ba0829051e9e92acb2f0887060b8d6c4e12e0b18b4cbc7c7414e62f890bed830ec3ee609f30ab585bac1936095b0575828d42a3a7d0b0f5a9fa3415ba170304b087ed2c52f5b2b1ad882c6418022159384b87f9c2c2e1f3b0add85cec3df61db12c73856c2e12f55f3044e5425efc2e71172f8b9185cde2d5f17842b9d42ade2f6c17220b99c5cae2f0c6f3a8559c5eed1670173d8bd245cb62f1ff73a855ac5e10020bb10f8e85e4c3f0217810fa6859d417a616dd305087d4c3cba581b05218338c7b1608f0a48bd2a8c100171178596878b4155e7a0b05f75f85e9c2e0b2d05579e7ca9c2f46173d0b5d85e2a7a1e62ab0bcad948ce2514aa30bc22bc42e17a17840082ec4b82e1f010bd08218410ae1d5724f98295ab82f4c17360bc7e14ea154c17a40b831bc3fde6bc126255105e155e750abc0bc7d4ca6161e5cb40bc2bec2b614817a80b9c05e176e750aa80bdd42c2f621f930f22825143a8a1ff70b729449c198e16390f9d8313c2f0e5302a5f3c57542d1a7de6a9f3c2ae411720b0ea1f3cc3c4de557de7a2f382fdc3e1e0cdf05b787d7c197273eaa2f3dfd9c3dee1e6f0eaf82c3c83ce667d06368b43283cf08b937735fb9e3d261d790b825bb9e1802089d06368ec7c5c2e4a9b05c98764c522e082705138589c19761ebb0add8241c2df60a870ed882c641582153d05945e39e192a6c4aac73c2c8450e168e7948b8764a91cf0b19068c9439e3f926c4ab073c7f1cba420c26bfb3c3004113a0b7324b38312414921fb7057b875743e6e0cb90b0c87c1c110e0c87065d85aec3d760b670b738285c104648cb0fc98210c14660c6d05c95259e113a1f933a3385ff43ffa155d06878570c19720ce7057385b9c3e760cbb0b5d85cec120e0887061382c6418da0c01065a82ad46b2e4442ba33c2ae473de646786369b89a88cf08e924335e19e2d1a2076ac33d2cb42ba5686785c6962ca90cf0c01044e964eca54e0c490524879243f6e0af70f7b856043d6e0bf722e39fa9c18ee75a70b16821b4175a5e9304bb875dc2cee1d8d2a135d69ea04e16650b42856dcad4e7aa70ebb825dc3c5a6b4b2f4987834e04d7ea78aea831b4c30e16852d53856daad4f79bb05b285d94401d7aa784689adcab54f0ab932bd9b81cce0e6286a953deb1ce24e1e6f0eaf8773cae4e0ae5333e8785c1a2e17170f9d85aec2b7608fb055d85fecee4e0c1f19309a49cbc16092d0bcf5dc9e18da50baab93d1c9c2baa54baa393c307ca64e63272f499c09cb882674aa993da49cc64f162d0596824b4a04e1e9f0bcf85a1411a20863059787f8c82d61db0b493d7a4c924f0c8d058f5c49e16e64626a893c2abca60215af059687a34884d6e278bd887e4c3c8a09450537916ea8c4f1e8d0bd887e4ce84e1e4504a2829bc984e0aaf29809109c165a15aea613c31b488757427af969d42aa84f70272e209ad2a884f65212f499c09ab04f1f1f055c87634dfa1702786869a5b2a04f726b282285bcc18961fcb0b1587eac2d36083b049d99b1c8b8e43c70f378757c19be41c71b1c87a7a878f0b7305b787d7ced8e59c70acf824b47232085ea2e3c7bdc16e60bf6ace3d7a4c3d1a4ec6a4e3c78c4f3a571c7af498897c3c1a7346a0e3c2cb4bd260b1f064693b1ee68e171cbb63c2cb4a036171cb363d0b1c17ee7ac7abdd8337ab58f16470f2387cec1976173b04fd8cc0a858f49873a638773c2b9e1eb73a855d31e1762179329a387f1416ca17650eb29951c198a0ac5047887d4c2bda0c01044e9a51c3c921ef71eb4825dc165a5e930f4682c74e68f0d0d313254d1e17626c47322382824dc0e08f1066287594b28e6547844e87e4c3eba5f86aca3d251cd28f79f335ad5251e1802089d0bc9829242c921e490f7b99c1c2b6e7ff3051282264156e1f5331f58aa1c3e761677067387f9c3b1a0b932cf58208ad88f74472ba59511ae88f0ab90eaf5511e15726b5ab223c3004113a604706248792415ee1581370398a1ac08f089d0fc99ee1cbf0f17fd0ffe8757c98761dc30596972ec2dcd7b87b2c385b94138a17b10b78827ec3bf617fb0f9d85aec2b761fe7063385c5c7fcd6587866385b1c3e7616bb060b926ea930f1fb70f378da64b8756187860082274a97677bb0624829242c921e490fdb82bdc13021eb705fb831dc16e60c6d230358a1e3f264f0704fd857ec2ff61f3b065d856ec11f60cc70ff387dec2e2e16e50ec982e4c7c0a15d30bbc8778c166209b0a783c5ec42de209c5218359c1e2c6263070aa387cec11f60cc70ff39581c136163078b1882c12860f17b10fc985bc43aa208f90b238791c3e760cbb0bbd8785c19f608171f02826c43b260b93059882e8c75716e078ae282e8c8c160b92ab03c5b942ef20b92a303c2ae4171a52fb32039d01cc40e5afb3c035881e2f620a890444822442b6224590b3d5d01efff640073c035901e3aa209c536f15e01e2f6216f104fd87cec2f760c7b04f083242800f69fb2d7d5ffee141279fb0adb96fec104a0ab70b08822447c6a1dd8adfddc7ec198a33390eb28ca1c175617ab0fb9833cc2f961d2b05558266c145616b9233d5e7ee2c622a850ad85a7ee789209c51b5a5c7ee17621f93047887e2c3ee60bab0eb282d1442d2460b20e185ccc875a0b92ad7dc5ec4f84616f13ebd8208aa5f70bb105398769410ca2f89199c85f6c3fb6083b061d828ec3ee60cf30b79827cc3be61e4b0615831ac1436095b0fad85aac16561d9b18c3820ac2c9616b9233d856dc82f608f10504995ecb2f57d7b84fd87cec18f61fc70648955ee16ea0ab4b2bdc2d94df5a1d5136f1565ee2f626ead30d685b943aa223270663505ee3de26fad3b3d859dcd8f6550abb3dc56d498f64a7b04bb519ee681e3d2716f68226469ed4a7bba3d8f49c2b6e79bb0ebb878b483766c7b8ac8986b298f708d11f065d1ee17621f1d044c8eb1469ee09770f2e82c0c794a340f0bcc856dc13e279bb3b5d878b43aed77bbb1dd95eee16de))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f73050d87d32f35f0c390bb29b82c2f3e1e2d34979da2ccdae78770b7987aac3b36572f29f355abee55e08fb0f7d87cec2b761e170b0b9afaae55f089d0ad89e2bc3e7617070ff38764c172617e30682823742a7a0918bc57c5cec13f6481ab457c764c172609630f11830142c0a16b90ad4826a42e8a78231a5c55cbeb65e0c1f248b8883cb4955b2f8b469e0bc2b620ad10a9c8553c865f3b1f1f0b8b4345c2e6beb0ec982cbc97e60963041287ca42c09692f8f06904bca7ce650f0b9c82e3a825f68cf060f9e0bc3b6215b10600958bedf9e1e810490828c42f626c2f0f9d831ec2af63be70b889acecb85f0bf106685b0be2f6209fb0b7882fc4786260330b885e0be11f616fb0f7d87cec3d7615bb0fd38289c2c2e68e72e875bf3e180217b12ce787cec18f608fb0ed8856c477ce086706338599c197616bb0add87dec3bf609bb0ec09206c3e820b310f8485c42b39f0c010bd885cec2ef61e27059387e9c3c2e1d812e8792a6c648235a511089afac3b26291704138289c19761ebb0a938569c2df61db10ad885b042aa20b311616832243e120af5155f5a33e18020bb10bd882c34163e53e70b9c854e4922e0b8f0aa785dcc11e60af30f7987dcc19e616f304f9830ac3e560bab064d85aac18961fcb041d85cac5f126c4f3b27823ec15f61f3b0b5d85cec13f6167b0ec087d842e221e1135c75d93e3b6215b10ac882b44a49e098528bb85d142a922c34a927c773c2d722ad10b189de3c165d6c4f860087a041422578f0f9d831ec2af608fb0b88876c42b620ce1066882b4412621db9059785ae4ef1f1685148c55e3e176217b104fd8301ce71e6b8f8b7887bc48391738f85189f4d2a71f0b73384758e3e2fca178ca1c7c326c2d361f730b798266c2b9663f2aac7cc1142f61658f8f4585aac63e1798fad25950ac2c6a2f89062a85f6c187666370fb9827cc2dd60c9b057590a3aad1f16e73e1185aec3c626816ad47c56443b616a8f84f39548c4bc1728f8f5a859fc10fe1ddea147c5f94fa157c8fbb459245cd5e56c8f8fc987a1c122e0a990ae982f14b2d5788f84488f1245b8215b0a447d348c9445708fbaad9a5dc18da0ab905c68a4dc7c2e36d70fd387cec180208fb0fe3876c4196a0ab50faa85b043b01630faa85823c2861f0b19384b83462ba1f0c6d254d82e4a9a1f0bb1047887b4492e9650f8b4c9119a8a1f16b905025e43eb6160800ac87c2004176256f70b8e8ad9419360a9b2c0785bcc3ee60cf3058d87e2c2f96094b0515878ec11327af7307b823c42d0216ed0f68877043f8249750be687a9440b61f3104a691f8ab01f080105d88326c15361f73067987e2c11d6094b0f7587ad4f5ee72f7047885a042dda1ed10ee096bda97ef080105d88ad942e3a16f3064d82a6c3c361f73067987e2c2f961e2b0f758556c3e3262f70b4087704178217c1277b87cc4172266f6a77bc31943d4a0ad8ab7bc5994d9ed66f7847885bb4b5ed7af784b093b2ab5ef0bb104788589492e972f7840085e04aaed62f7840087c742f26178121bb5b3de10020c730539821945f1217db0fb98326c2a3a7e8d229682e44c31560f7840082ec42f021f81042093b2c11e21ed10f9883194174a1598adbbc20043b820be10b4087b443f021f30a1bbc7e04188216750fa6857744b61757792f287ad2aaef0c410fda595de2d720804a2bbc7834b16579779dd48c004a5956977ad5b951dc2c5a4676a8bbc5e4c2e8a6ab70aa48f2642af20a25044c87d4c17a63bbea33bd71dcf4ef53010ad7569de144a1f52b53bc7b144de94a778600876c42b621f51213bc54c43b017c7784c29a06ab8ef4e0b04968b03cf416089eaa3bddedc157250773cf95e1de10766320ac3bdc1dc15ad68778ab785c3ce0ef0cb93cf9541de2f621f930f22825142b5e1ff704369a15aef6f319f15079eedc581e1e76bddbdd6dc42e2085705eb822bc2f5e156f0557936dcd5e61e8d2736536deed164916badbc78345b620aaf0586939b2f36f1e0d058697f2ad36f17e513df89b443a6951b784b29c9aac36f7ab72b5b87a348706768b336b8db94b49556b7858685f94ec6d46b7b80d9da2af56f0d0d1baf56ade15724ab6b55bc261481714ab7ae6b858b4f96d52b78bca938dc2c6942b7a0d883002f96f44b7220b572defffa0c00b65bc22743f2608d30bd99d85c132544b7b45b87834eaad58b78ffb9b50ad16f17b10fc99d42c3f0a1e4504a28215c17ae0bb7045785ebc18de156f3b459acdcc66e7b16b59bc2eb4175e41370ffb98cde2dca0cc7056385b1c3d8e1f3b065d85aec3d76173b0fd38241c110e1ee71e6492d2c3d1a6556a09bc23a4acc209652b0b5b8dee7160800a71bc5f94e86d7637b36b89b7c741d66378f8e82b743cba30a5057e5a8de3f021650a51bc5f943f6a16eb0f7587dcc19e617db054d8be2445f97437840087c742f2630b7067685e5419360a9b3425828d43ee60cf30af58246c3ab60adb0bed8252c3dd6161b046d878ec5f126b170b4082f043b82082d0f7a87ccc117a09430fa9879742dc608a3056e8209451924974a4ebc574cfa02082ca8ebc20043c960c9b0b8e8547414e6086534cb9be5cfd1966d78ab58b5e450617ad78bc9830ac3e56095b1f92859e417a60b02a16bc7faccd16081aae6bc2ec42f2653570b368555c2c6e0b770bd7833bc18be1e5f0bf782cb496ae151d064d85a6c3ee616f30bb98266c16d65b57314b8783ab6af3a9f248b9692a96af0b0d2cf98247aa6af45570f069d55c155e2b3719308ce5444a975578586939b4da856557bc798208a8aaf1f1d0bc99915c18ba0a5d06118588c3aa61f570e9b855bc143e0b2d314b85c3c94ae56e1248b85dccd7827256a52bc2594cc4172578b8f87dcc143627bea12bc5f942dd63204ae2bc5f9491c21d4d17c48c74414356457bc2b9115e17ae750abc2bd415ca12d5857849e85652d0af21590b728d864cb2d505790ac9965c2d76167b0b7396e5adf2f730b27cbc7f042d0177978ea68788c2b22479785c99f9ac3b61) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f010bd082184946e1e576440b9c0412adc8818f8e8db9473aa1693054985d8c95d61e5d0bed87f942bba1f730b75821d33e03080105d89f23c152209912e2b830dd4e020a377380d4ead4601a7018f8e8db95c60217630f2e87f94146a1dcd058e8326c2d361f730b7985f6c95d66472f180ce7541525a30184d6b540386030c771b72a5404170a3e0f628082fbc1572e9010ef79e0aca756d50197c2929db2a03538f0b0f794063ec60b6321757140673aa70b30b8e82a4c193631d125757a4062e3a0c9b0b4d87dcc2de6099b0aed8f83cbc55e1018e9582aac8a1dc101970b8dcdb02031793730087d4dbc031d630576874741936169b0fb985bcc1336d6018aed8f83c1525e6018bed820ec3ee616f30f6d8766dd4023e0f2c217a8063e3a1d9b3765991cb1403538f046b7c8063d1a5d7f060082275b00239ef04c0875742f621f932fdf9f9fc911e6b3f0b5d821ec2cf617670b738b2041922082304218278414660bf123cb76006fdfe0c01044e87e4c67b20b890624829243d2e0cd70bdb821dc2eee0cf70afb85d7418ee67bf0b66997fc3e6e16190b838221c190e1f3b0b5d87aec17ce1e170b738285cbfd61fc30ec982ecc2c2565ffa2df967fc12ca51feacffd47fce3fe0b0d39515c7fe9b6e5616a8ffd07fced16411ea0ffc2c34d1fd7effad7f9d42abdff4bbf04785bbfe153e47bf1a4f87e2c2a3e1f7305869095ab5ff0c01044e82e2418920a490f4b8335c2f6e08770bbb833dc2bee0c7704bb943fc8b7e637f347fd223c2ced48ff86869da2cfafd50ff8bd887cdc2c32672b0b838221c190e1f3b0b5d87aec13f6167b0b7d82244192215b105f88b702c6ff56b70586936dafaff49171baf575fecafe39ef2abf9b82ceb7d557fb09f936facaff0c01044e826043aba6fbf063b97efc3aee1e2d04bb9f9fed51e1fc3041185d0ce0fe5a7f0f9d8785c9b86727ead3fc31ec3f8e725b04485c9fe3f2608a70f0b831342ba61da30a99824cc172608172305832ecc40e0ca73c0382d441999707f8fc98260c91e615d33fdfc2d44bf855fbfb91f946fadf7f092d0596875dce47e0976b3dfd84fc3aed47bf8bc982d4c2ea633d0b5dfccf44977f1f8b062587dcc2de61ecb0ab582bcc3b36593ea6dfcb03ceb7f51bb049682cb4113d45bf85328cf44e37e0c4b1c369245ae37f1e6538de546fe3f260b8d2c5f82ad4a57e1d952b4794cfc10461d930f4182dd42bc60c910ae98b64418f552bf8bd88271c2b8e0bc70f9d832ec3d761e17053d833ec102e0b7b239f562fe2f621fc704138309c144e1f3b065d85aec3d761e170ebd859ec2df60a17239fcf81419225c2f0ed85acfe3b8e0c270eca82ad2a67f0c17050b85aec3d76167b0b738289c1922557b0411594fe3c1a0b0d26e1859dab27f49173cdb94002927f0b2d13df85f94ef2d613f8f569c8fa827f0af3248b94112bc7f49172e795b8fe7cf24916a71fcee6c3b61763f866385b1c3e7616bb04fd82becab1d6a3f8b5d8309c4f51723f97089252c3fce16170f9d856ec13f61efb2ac75d0fe3f2615d331f587d0c4d0d783f844a87c34ff95683f859c900fa907f093921f95c0fe188e154704dc82212807f2cc9068c5ff7e3f4e0c670b3387cec2d7615bb063d877ec13767feaadefdd77c3d3d6bdf8fd38319c2cce1f3b0b5d856ec18f61dfb04dd9c06a9bbf0c410b405d77ef35e799f370585e7ca33e096504d285e9418ca715f05879db7c2b626cef2b5794b7c165d76df847d85bec3df61f3b0f5d856ec3f4e0c870b0b90c3aa5bf08010ed8856c42b220ad136779f3bc3e76173b0bbd827ec2f0e0be70f0b96bbc7fce1d9305c98d69444221dcf04b18788c861e1f070443832ec2d761d7b0ec3859ece036768b3c3b85bcc119616cb065587aacf1de15790b02828e4129209a905c78d4648f3d715f8f1c858e4171e154f202f8307cfb3e49170b7485dcc11e6768b0fb9833cc3c1a0b0d041a8286c193616ab16c082c7c2d76694339e482bec3b6215b1240d8564415a20b2f0b0287474139a1d4ca02fc5a345b0216bb06138319c182e1d93148b82e4a8f3f17b1066885fc417e21d58a5cfd615c1139739f8bd882cc419121f090b065f67ead6e7ab7058f832348706768b2b0b82594823d799f8f169e82c2f3d699f8f0682c34a2760b1ea8cfdb82c2f3e1e2d304f823ec15f616fb0f7d96aec3e7616bb0f5d856ec3b9e173b04fd87e9c3c2e167b06438585cd7d60b2f05429f6bc11d2589f0b469e0bab13f0c1f235b9245c871e51b735ad5827e3b6215b10ac882b4490de768b3c3b85bcc3fe608cb0b658572c16560cab0f558766cea3e6cef05879047c183e168d170b5d47efc3e1f3b0fe387f9cf9de1d9305c982c3c823e0c1f0b468a45a823f49173e0f5f87e2e76177b04fd85a1c2f0e08c705f38785cf15e0b2f2bf782c3ce83e5c1f260f8307cf83f5c412b0b5707e922e0c1f260fc5a347c2d741f8ec982e4c93761dcf300f9245c183e168d148b9e5ac184d601fb1f99943c183e0b8f0b468a45ca0667feaabf7c20043e3a08e92d778764c172649bb11088d69412c61e230ee782a14f1de0b590412925bcd15e0a990b0282e3c2e5209a90ad4834642d021e5d0f83834542d920cbb0abc85d043b0e0b45063085562b5df0c01050b97e2c3d760ac10643913bc3b017cef8b8387f9c861d6cef860087e9c4ce21f3b059090e2a89df0b21068c5e3be180217b10fc98553c87e61f070443832ec2d761de70b63975bc3b020b3105c08c5e43e4a1f0905a2878cc736a15790f3185a6419ba1ec8aeb7c30042b8209210590820e43f8a08a50b028584c2e7a0ba8a4b7c200418021f1d044e82d64104a16050b94856a413520d190f2e85a04110e0cdd05c0821042d7608dd0ec08d2e42d8e09e3051882d146da1746f9f0b9743c3b2629170b13856ec150e430ea437c7834180232612b178307c1a1a0b0d058f93cc4f88673c921909a50c90360b931ff382cbc3c461dcf0542976bcfb5f430f0587576be11d27365248b820d42ee6) (ReplayFast.packedGroup 6 0x86e193e285a6bf5c3aae10f0682c34f3e66ad3060f6ab8792c2e4e16e70a0b84ea160c1f0f4f8901461e2c2e18b468a1a305c308ad7e70c9b7c9286d660ee70c5cb43e4626df1cea8324c2e3a0c9b054d87dcc19e6ac60f270f6d84470a540b0f8eb5d85dec2df610b9687c8c4dbe39d5064985a4c2e3a4943045e85a6c3d1e1e5d0b7985d14199242f2efb0c283c78aa162ef7b0c307c3d3e08ad0f9189b7c73aa4f0aebb0eed84161e0b2f0e98883d41a32fb619bfc8e2db76c30b8d166a76d87a6c230f9058782cbc61e220f51c4a8be14716dd361bcf98307c161e0b8f0597822b42e8a1d31136f8e75450b24943047d85a4c15261f3b04b19a62c188e1547381f87dcc13721fa905d587c142a9e1fc52891725872cc2d16169309d42c183dd161ba8582e3c2d1a1e9f0f1c85d142a92e6614630a39842a9e09112199822431cc31f2904128cce417d1d6619cea919f32cc3172d748079986165e1d311bfc856c411f60afb0f9d85aeca885ea618f18878442fda08910f4489a7c18f5d2618b39823f4115afe812d618cf4304c30a8d1bca9a8fc2dcddc6185c2826142f9dec61a9c787d7b58c317db0f1dbda0318c317931f078a7bc13361d9b051287dcc2de6163b041d9c62c3ea5d8618fc9826ccef15e8618bd887e4c16ca1f650b9282c94acd615d30b78875b49615c061bc0db040300c30b8d6bd07fe86f56e7cd0dfd0db72c922e61b6cfd0c22b52f41efa18f168567c151a30f119149e06c6bd1d7a1b2ca9f06b2f430ab96ea079e863e56172b12dc71e86180217b10ed8832443e820bf13ce97ae8642725bded5d0c20043e3a0c6b050d8326c2c76171d0e8e820cc139a154d05a6855043bba1db5058a7b686b166ada185c682fbb9b43fd215c508748c2e4685a10fe282c142a8e8dc10ea3616863e3adea10bed820ec3ee616f30f6582eac3b361d650f2e82d1410f20be9065482adc72321d253b1f85b93bd4317930fa9a3a84156e08c3659063a863e3acaa10eb28cce417561f730be5878ac13361e5d06548590c17d216d95550c55243e31caa18f8e87d1410f2fca105f487b2c3ee6099b3ad58590c3cb9fca185d887c74195208a90f2e8566c3b360cf30b7987a2c16961d3b0625820c411e215ed15cd87acb71430bb10bc9a8d04112616f30f6d8276c3bb60c4b0a9587eac10760b3b0fb9833cc13e617730e958266c191608ab0ee587ae5a6421d65046287d143ea608f1118a87acc1886cb21055b986acc1e627050f2872c863a4a0b0505ec8b414168dd3218fe285a94160a1e790aa3856447dc9fd219f0782c4c13361d9b05cd87dcc2de609f30f9582eac2c760c4b041d85cac3d727c77065bb0484156e1d2505828551c3a8e1f3b065d8339c122e2e013a1f8260c1045c1218bc9b98843f8a16a50f1282c14fce21f530aa38a3243e760a0306739ec8c1045e62185d8875943e8a08f1050482d54c665da21cae0a3f047c1e0b1304cd8566c3b361f73067985bcc1756163b049585aac3a760c4b0fe5820ed3b820bb10bc9aa0843ea61dd304628a7bc3f8a0c2531f5823c43e7628c906738280c72320822d410c2ec43f26173305129aadc3aca0cb705a287d1411e215ed0f598310ca6461fc32df58339c130634f4c7e0f2f04854608250f94b6f043aca333905d582fa43ee617b9426076f0617720879040297cc417d1cbc1d1a08224c2de61edb062587f2c2a561fab041d87dcc15560b8d3e51a7706156e082532d59aadc3e318dc18f9d832ec11f615fb2ac76570617621793068982d8c3ec60913436087d4c3ba608c5636085bcc1896154b0fd5824ec3aca3c990fe283094156eb0c131f5823c43e761ef11464823ec2b0e1747050185f1412b20c612d47877c38d83c0c10f8e61b063e3a17db041d87dcc2de60a0b0f6587cac15e61d9b4c60be303a5831f930f1c858e4196e0ab705c68b6045c2216bb057d9563c13f615fb0f9d832ec2b0e1f8762608574c130624f8e260c2294410d84c1855582013f18315cb0ecd8f83c7ccd98c18f2e87d2417d20aa905fc89c142b41b0c18f8e8774c118aaf410b79b03062b960cab0ecd879743e9251eb05fc82fa35e830bb10f8e8312c3f961fab049d8759479320c250efc82adc113208f131f58a3243e760a030ac387964196e47e30f018552453f27ad6d1a0c766c2bb63e0f04497f50617ee45c7790077507da821e8d4aa07b50610e616730b328259417eef9816520831db2a83c6410fb2833948b8e2e0105c28785c122e1f3b065d823ec2c8e1f8767209aa8cfc1615b57f4082adcfae61e23067c87adc3e4609770fd69fefc3b61ce418f1c858e4196e0ab73d918270ca645e64184d68b8434c831d9b6b00719071b020c773551856d4f9460ab70b1ca290594830c6d79006290617ee0b853eb98788d448192418b918748dbf01a2418bc9a3e059f0209770fd6bb604d51e1eb70b918748dbf02f0410fb982eac3db60a931f0787f0c10461d9b0ba185bcce0fe083b065b87d4c3c4a6ab6f820c7c742f26099b0bed9ebac3cba1f530f5e8789415da2e6cefc0c7c742f2617630eb1883eb9f031523408063e063aee0b550ed6a2e0412ee1f230f5b9901cbf861f9313d48ebe4104e15d3065d857146aa98b81b54787f0c4f525a7f051387cec3d7609fb0b7d9563bfb0315b75ec0c74c4110a32850ad87b60698a66a770468938fb1b0315d54cc09aa8b6b0317b1047d82bec3e7616bb04fd859ec8845f9818ed282194dc7e726accc0ffa0410e6167358c0831dc161a9480d8c0e8a0503020b0d3e47824dcf76e1536c0c0e5404183dfe81ed4082c34183e0c7705579a6eb5d030bb11464907231d031e150aa67da063e3a1793287587d8c16c61e5d0fa982314e3d5fa818f8eb94042f25da81e140b8a05650294813e47b4a0519021756d940f0c04183dd281ca40a8a04f91de281de40854db45038a010bab70a0610ae0bd73e4782abb7903c3014a40a3204a71e8a01059b9f23b19030b85047e89d941572a480ca40c7a5c19ae7c8ed240c20041762))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb230a9194f9dbf021f53054982bb43a3a0c9b0fb987e2c1236099b0a9d879743e7a0cbd0f59a9cc43c4a750b058782e3c2a9e7c431d00696c63e3a17934568a5ac5d56236e51cea8ad942e3a5e2b0b798326c15360b1b0f2d87dcc19e60b0b0fc5823ac2bd6155b7b5892bac2dba15234c5887973ed630c930eb185d8d756196b18bed828ec3ee61df3064d8592c4fa1bab18bc987d4d0562eab18ac487e9467a21f8b062587dcc2de60c9b0f6d858ec3b36a0b0c158c20043e3a36e51cea8ad942e3a5e2b0f2e85bcc15360add0f6e82a2c3c360cf30fa687bac3c7660aadc58cef1451925f2acc58c7d4c3e7a0cbd05768ed854e62164d0b818d744dc561eb4d058f7cc4cf96091cc058c7d4c3d661f3d054977cc63e3a1793064985a4c117a1d633c0b7dcc619261693045e82734c2561e5cd398c2ec43a3a0bcd064d82a6c129a1f7306798b9b41296205b31877ccc61762179304cd8766c3ee616f3064d87b6c10761d1d0b7682bb411e21f530b628548d57420c92da98c2ec59f028101323985bcc2a96169b049d87474a6e629c0cc98cdb947c1ec500d498c312c2c9616f30ef98766cc8e6a641051d92bab426316cd41e8a98c302630b0d7c187f8c63a6215b0df18c7e2c1896164b0fb985bcc3be61edb0ecd828edac6349430b49bea041525a631e01885754161af8314618826242b121e6519e887e2c18964bbf0fb985bcc1116081b0ecd8c32492865ac329f3b30c5a322d430f618c7a7d586309ad57e8730c6d46e0800c618df23da52253e76a18ebf44135a79f30f4f690c6113a35b1287382c63f063e83119e8944ac6dca4942f418c7c743f160c4b0fb985bcc2ad60af30ecd8a05492867d8ae018e7f455fa21dad055c8307bbfa31dad3c1567f472fa21dad57e8c8e14480a540b2d63bd8459fc2c950cbe8de7cc183de7d18f8e8562467a21f8b062587dcc2de60a1b064d87b6c10361d9b67088c3242d260c9330958849b47a31eb561e8dcbdc2d0183d18b1688e14480a9dd0eee8c2a3580c19dd1ad63bd844a816cfe146e8c22743f26c9510f7e85ff43ffa0c0305ab824dc11ee086f0b778297c3abe0b5f3a23a66443a3e91d10b39a5b4323a31f5f2f9694e3c16e60b8d19e88207c3f160c4b0fb985bcc1436081b1864924fc7472169ecb68feb442e5a169f17c289da49a95fad1fa688207c171a089129d5828443c22c7a0c568c5e4d2cc233d10fc58312c2c961f730b79877cc193664735320ba8041476091d0a91822cc7911f4d18aea82c35d2a284d10687a660589a31e6535df613461002af510fb98222c2ad60c9b738085a7c45fa09890ac48cf44189616f305798206c3b3630c924a19692da3225ac3351b6bd46176217730fc58266c2fb633d124a18897da52239d5289589d9415260a9b0f4d85a7c2d260cf30ef9a8c04d316fa8104a587bac11b6086b047d833ec2b9e1d2f0f9d832ec2f0e1d87238595e2c129e1d8f051c9762c83160ac50eb28589411e2550b04f889263d2a3158575488573b92a30bb10bc9b01443ee20845052287e5c3bae1db70f9787ebc2cde096f04b88794c1572bb611700a6644195e7a0b0b57875bc161a16730456b9c04135e17e5792882e142b0a1e85554885fdbe4a382510bfba4a441632174f04a487c8ce11582518f8e823f5c8a21f730ab587b6c3a6a0a350b499245c3d42311505919042bc8a31f1d0bb987fac2e36099b248b8c324407e69b70e9a8247445fa0b233528877b43cca1e5d0fca8dbdb80a31f1d0bc9b2e44184616230aa987d5c3a6e08df055caed845c029991050f9e82c2e3e0adf0b39822b53722e70104cf66e464f7e40214d488286b9723f39145c8dd42c2cbdf3918f8e85e4db32209fd0efe8755c3c6e155f055caed845c0299910ff79e82c2a3e175f0586859cc115ae701054f85f946ba2320523df8cc142dd5d991ba85a0a4333230c010ec683245ac22f6e10fb0909dc2b61d1918bc982c342fca48e10ea6829941436161b0fb9833cc2e36099b056d85f6c3ad60a9b04ed9250cdf96091d0549828d411661ded0fca87b8b3523330519e87aa46a75699e0d548e4a4416320d1905a7874c5f6c1d2918586b8a432523c1e1135b78a464dbe39d56148d250cbc5582918bab854dc2dee1eef7708830e415ca1765047294f9c117215390b9c8553c171ef8913d058337bf123167305c2bd4443b7217450aa4a4244115a172d060fb0b843d3d909185d885e4d3422db110f4f87c8cc8e616f3062587eac10766ab71e4c878942c4a0b2f0fa9823c43a621dd30f78856c458c26e6aed88e8c0411f61f3b06238551c1372dd113721bb444165e1ddb0e988b61413e617290ee582fa3ba2308fd61708307bda23467d054982cbc12c6400afa88c7c743b9ea1e1060f823f4115a413f25df85bcc67a2169b041d9c71c922e0aa10af99b72c44be40a30ef987a7c1a1a6c510bcd823443cba22ed065482fa3dc23b41150f0ae8439c2315233f7582473ec230c7b1604904ebac23173b1bfc87cec2a621e31063d823ed8f41ba11860f9a67defc19a1184c4855942b4a0a6519e887e2c10960c4b0b2587dcc19e616f30ef987b6c2c7616ab0ecd828ede82253e74a0882c3be82340cb5a08c337cccfa7a0aca08c30043e3a089d0474abf8419be5ac324a1883d41a320c1f0b94b5d85adc20b1f7b40858141926658f056885c8c2b8237f90f2e876042e7a3e98d7f0d99f4dc15cfe18f0b8ada466a1f7e18b39822b52dc20b1f55f0b0785f7c27c8f75f07ef8614ca1e6519e892efdd7c34b4b05876af863b9e158551f08cf4418965ac30b798766c9285a3e1936f8e755dec2fae141709250d46022769170882cbc152608fb067d874c412c61f3b065d8311c2a8e080704dcba1843e0999e18ed8856c43aa217510a989271be3c317b10fc982d942b8a09c53a56687862d1a22c8e0f0c5cec6ff21f3b0a98878c411f62ad10ed86bb862b1a0895307382ad3edc308fb2e9082bebadc3158d15d465b86191a513af370c7b6c8a5615dae370c23f57f41) (ReplayFast.packedGroup 6 0xa4b0fb9833cc2de609f30f6585bac12560af30ecd820ac15d6a4295a14fe0a4155e0c7741e882fbb48531ef70f37a0f442f3df829855c82e35ff92e02957c4aa0a61802089d0624829243aee097750e487cdbc0531fb70ffb856bddd920baeffe4cf83d5f921fb74fe4c56bd75920baed7e4f0b241802089d0624829242c921e4904c0825ddb792b1c90f5b986ac8545dbc9d8e487adc100216f53e5187ad4156e72f70b40877042f820ad9555082fa307930c01044eafb2418920a490b24879243f6e1ef704c0875dc12ee0c7750e487cdc170a0a8d055cb4b05b393b1c90f5bb68842b6e1d315ec08258d9b41b1c984689314d15921ec526f1687261972161940e4d9cac16a23b88df64e7b25bd931e6f616467b261572e6c8f764c856441d21fc7051387cec3d76173b0b7d929dbcd9344173a85856bc175e0b8d5d64fcb24efd620e90fe387cec2e764a76c564c23443b61f2c9847d85bec3e761ebb0fd38289cf3d5c2c9844e87e4c2e62af890bfe87ff418061d5f6da482e7d1e92a4c90b9685a7ce88e9f48d264dd11dde9281314fa485a7dfe92098905328cf441896be310b79874bca756081b0e9885ac46192159168c87fd266dca768b24a1b7a233e9309ad67a47bd26103e1dad67a4fd8452da18f498f0682c34e88e081f2798876b464c25ac73e2189015ec228dd0eda4c54b56c92081f6f24878351693744739807cd2610020bb10f8e85e4d6a626dcb7300b3e050202f3316f0085a4cc8e6f7b11aa38276c2de61f7306798552c2d36175b049d8316c3e96161b0e8eaba048fc616ed0fe9876d42c0608f150c4855343cba730b062887b342d0209c9763877927ec920d0f065cab926171a7300e724c282c4062160afb24c2e1511e1b6498586a04c52d62984943249da2d249186498fd28299467a21f8b062587dcc2de61edb0b1d8766d4312494305496492656ca171d1b728e755a7e216f3064d82a6c92860ba50f428262c10360b1b0fb9833cc2f1a08eb0f75878ed95121eb550c4b96243e259849840085f94cdaedf890b8e8db94ed160c9b054d9250c3ee60cf3051a823ac3dd6ea88efc4c2995d5619f89a51b9d5dca3adaf898400b002414ca0ba505c2856143d0ab2890586822b5026236e53b458e754a7ce49433cf9b06252d622b650b8e89d942de60c9b054d8262c10360b1b0fb9833cc11d61eeb0f1db3a243d6aa1890f89b96253d12178cf2c4c200417621f1d68c482f042fa209090b4082f342f020c41062a821d42bba1e5ce8c4c20043f9a1fc161e86862739e21f1ce0c4c5e7dbd12ec30ff44fb224135ab308ef44eda2410019e898bf29cbdc9f2e0a34e744c5e559512638f051a6da262fca22fd336b828d419361fc10fb985a043fd61f8118649715bd51317950fe0a8f4395131f1d2185bb3c4bc81b289e904af4242d9acf0929f3af224181e0b8d2c5b6f226d0ce0ccf0517bb226180217b1060e8c15548623b990b8387c1c110e0c870f9d832ec2d761ebb0b9d827ec188e1e170f2385b1c3d4e576b240d829b411a216b10b18824c42de21d8104e285f2481d5ef098fd68a2135e131fad21f373c26183e0b0f0ee782cbca7cedb097384c30041a320b197e84829a42f922800ed84c5c1c110e1f3b0b5d85cec13f6167b3c336cc26d676fd090b838321c3e761ebb0b7d9e2bbfa1348e7044e6f4274a12179f060f82c3c3b9e0b2f0e98876b4470a540b1bfc822e49695a509a9f3a28251c120bef0667828bd1212c9090f069b50b9213768b688462427bfa21def2a059bcaba213171d064d82a6c3ee60cf30ff58586dbc11be098591a3a03bc13305552188ee642e0e26c5106a63827d41216cf0f17b582660aaa4310b838221c3e7616bb0b9d8785c2dce576b11847a8263b5a23852a05aaa431413160f0607876b5bba1d2098b16854b42e5ae00946049d42c2f3e1e9f05878773c470a540b17c292d2b18130c010bb2823941572179f0f4f8773c165e240517c2a8c0411a21d31047d94dac3e7608b50aa38b6543d2a736b0ec078026183e7077060770027426297f10b16822b42a5a3a190bcf82fbd5b420ab918788c8a454c235e8cbf8ef7c42baa0b0d7ef894f9d07e296b169f88cf45d7e31f8b062587dcc2de61edb0ecdb8fc3a7e336e51ceab8fc69286a3f1854992bac2d2583f1bcf985e7bfbe3c4d13e476f7c73be2eda10bcf677c6100217935078ac3c52d6288f173788db9473aa2b650b8e85bcc19360a9b0b358206c16361e5b0fb9833cc2f1a08eb0f75bbbc415260c936c7885bf4add6430b05e987ad45a9235d0f778c7c742ec64aeb0f2e85a4c15ba1edd20e085ed3cde31f1d0ac487e9467a21f8b04258312c14961f73067985bcc13e60c6b0b758596c3db6163b068d8206c3b360aeb0bc6ab3c539e317637678e63c43cb9acf1840087c742f260a930649b63c42dfa0cbd218582f343d6a7e8d05e989153b1e361eb0f8e663c62f261d6325759c7ac3ea588f1d4988cf453261b0f18f069d42c183e22670f4f683c63e3aa5b10f0682435e6e217db041d828edcc021f730b79877cca7ce1d9b0b258cf45ef621f230591879742e7a750b044e8773c161e7c4312aa8ca63e6e31f1d0bc9b15c42b4a1fa519e8828743f16084b062587dcc19e616f30f6d858ec3a761d9b6f9882c8c2a464aeb4058879738ae3080105d887c74113a179353d8ab1c5ef621f730bb987e2c11d60c5b0ead87ad508e209db0aed8776c19e616f304f98252c3e961e3b0b4d8772c3a3a16ed0576823c43ea616c5398594dcc8fc624c90b408314413921e5d04aa85cf42ec6750b05c78773cffbe1739046e9f10c1452ec71058c82c3bd8e33e0f4a386b1c62f2615235dd887d4c2bb60aed2011651c63d520be905de858e42a858471840087c742f260c930b498758c2ec61f530f2e82b743dba9fb1054d833cc19161eeb0b0d878ec14eab8b10fa667ec63a3aae8104e6824ec6cc2612afbd8c7c7414360c9b0f6dbdcc43a39a7b18ecd8f805e66187b1d498bccc47c1dbbb18f8e85e4d9f02)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8159408c827943bca0a350b899008302b30b8905db823dcea1616f6cf2cc5e4c11c60c9304028548cb4edf6598bc985a4c152615232015799661802089d408caa16418920a490f4b8335c3f6e0af70f7b826043aba0c77708c87cdc1972bc5904bb87eb4171a50fede2cc29342c3217070f838221c150e1f3b065d85aec2b760b8d722cc785c2b8e167b0b738589c5c02d8598eca82244676e1fc2d42cfc1642eae15376f647c167523208e9065ca6c643f26af9904e982d5d8591ff99b45990ccc648208912659976c35f3317b10fc9a22642a8a0857057882b4c3da60aaf1cea8db94ed1648eb4fd485c752d62ce493c3b85b3419360a9b0b7987dcc19e60b2b058d8796c16161f8b0475857ac12161eeb0f1da96642b5e1fad05c69a2cc64826232d2ccc3074149aa89952d882e942b0a1e8550c485ae43e9e082f3c878277dce120b8d0b6f85c1c3e0e088705ef878fc3e760cbb0b5d824fc3c4e1da705f38569c3bce16e70a9f826d4103a176d0e9f87f7c167e173f045f82afc3d7e15bf05df87efc14fe097f05bf823fd993216ff057f833fc107e177f0676855fce51dcc99844e87bfc13fe15ff061f877fc2e260bff0bff87ffc147e163f1cf28284c2f7a0bc2d44cc5e156132240ec44cd4fac14aec2c8d84cf0465de320ced3b158548dbe6247e30b5285b1497ee5b7726877bc6610020bb10f5a9643ce5ee16810fe082f043e620b910478855842dda1fb50f2685f333633080105d882a442d22099105eb824dc3faefd190ac287a1413aed6090aeb7f467ba3260cb051b7746673aa36e5668cbbc24186dcd198f8e978ac2e3a0c9b054d87dcc19e6091b0bed8586c169abe09257587974197a1fccd48ce8465a232e119788cc2f5d623309373a857446610ae911985ab9d42bc233f6494fd4684661a1e5b16e08cce754bc55811985d8857552c320b710bb887a5c10ae0b570bab87d5d3302707704cb65867d832b219790c82e1534321f855d0cc21bcea16166ecd0cea86473aa3974d50cf6a042c6e90e910cf7c867f832e218d90cc5edc2eee15f74a407886611be15370b378597da501fc19f4b4a85a4a71e1d6f4cc07b06763d2b419660cc5edc2cde538f0eb76d0676fd20cd70fdb85ddc15ee1ef70afb82fdc3e6e45c741348db94ed1696b13c3b85c74197227650b798326c1536f2010f0d82c6c3ee60cf304758242c3dd6155b7ef4821b412edb7e9d4f48237c2a6e165f41348db94ed1696b13c3b85c744eca16f3064d82a6c3c360b1b0fb9833cc11d6090b0f758556d96d2fde9840087c742f2617e5295b9e63c3d6a27e54fc49cbdd16d2168106818240c12c20bc1052a9fa343ea61e5d0671820b353d3538f7630afea416de79f2d8f4c784d03d20cd705eb824dcb0ee1536c0f4fbba42f6e17770afba2ba53f51eee9db748237c2cde1e6f0b2fb0b236dd3f2e97374821bdf5d1e6e9c374a2ba416be6876c374c297d55d1fae9b43baaba515d21f85383b85fdb55d317af383b8783b15d3a4a95b247cba785d2156f05af87e7d52d2a2e98b98ab0c385d31f934e748274c10de0a5f6164673a6a7ce0bb10bc9a23a53f521e6d0bd7829c43b3e219f314585cc55fa20a9b04d6833cc193e0c8b0b0d85f95e1d188e98fc29e7cbe1d31d4d0aa687c8d986190e9864d87dcc2ee6099b248b8c253fed308df0eaf85e7c19be2f891f3cbae842fb6162d0436831b5cad21f73136fa66043d3e81810ab58326c2fca20b755b4d475cf31dcb69a24c87a7b16d3080105d887c742f2617e5295b9e63d3f1227e5317b855842d0209f1052a87d34146a16dd12d87d5a618daeba1333e85a3464c1e5698f0682c3464c28181333e831b5d741d9698f09b0b2332d387b179a47a5a6a71e095ed4b4c7c742f260c230b11a45a362d30b5f3a858237b22d30a1f20108267b42d3538f056f705a6ea16155ec0b4d4e3c2ebdfe698b39a7ea37cd31d5f57e8779a62e62afd10b16876b42c3e9981058682995fbe1d6698bcfa11a43b12a26975d082b94ccfa1e17068b85c5c3e7616bb0add831ec157617fb71349e19d0301e26984d09ebcb44d3162d0ad6a660304d317316a3487edc15ee1ef70ebb82fdc8b8e1f37065c82eb5e401d469dc34879bc3abe0cdf0bcfa11a6175aafd0fc34f3f84ccf9b8698bd887e4ca7cea0690f228251414de0b6f05d787fdc16e60bad342b681a6f3e60b9f0faf82eb523a1bfa9a9c7832e43e1d9fa98f09b94a51f521ef76f6463ea6113a1f93055cb68a5cf5197a9956a85e4bcf53fea905c6a1ea38f531523325161ea79b52c2c905d7876b44f521fc7061387cec2d76173b0b3d8e653a75316fb0f5d8289c4f51a3a98bc98312c2c9616f30ef9a9904c8e6ea01051d88b539b530c01044e83124149216490f2487edc13021d770ed6a06a43e6e0b856ea08cf441896164b0b79877cc3b36a6413239828ec12c6fa817ec0606a611d250feff54c3004113ab8a90624829243f6e1d77063b82c350262f8a90f9b828642e0e0887064387cec2d761ebb04fd859ec2df68ca96654825ddfe9217e573e88cf443f160a4b0f4687dcc13e60c910b7582bac18c23c0ee654c26b4ab1d8ca9853285615fe921eb704bb826b51591a4a98586b54a5026184a984d6a9ca3f1530b857ef86e2a70e52c2c90bd887e4c3c8a1545055782ebc161a81313e478db9473aaff490ffb9250c2b5e09ad5394820bc3d0a82e10b4987d3c3c46d7298468a2b2477360af8d394ff8c448f23b98c394c5ec43f260a6519e887e2c18961f730b7987b6c3b36c2c904a285514155e0baf0586bf7c57c6249430ffb820bcb5860a930e9887d3c12c6554b0f82754a63b12768b371b794a62c5a08ad055685cb50c521e0d0f0ea24a43dee1e6f0eafabe2312530ab9489482e7d04c2081ec894f04a4155e0c773a85704a61802089d631483124149216490f2487edc13021d7704bb9f28d50520ab705c2858e5b391c629cfe4b0b230c53089d0fc9ba8a5b4531f5d04e9b0b23d45383c90ad2829943cca33d10fc58212c1896) (ReplayFast.packedGroup 6 0x1f5b0f6d87c6c1076179b1f079028c2d260a930f2e92baca1d6156337c88268b860b0b85637060c169bbe0a34fe82c5bcc163617ccee82d245dff419d05860085ec4113a0c490524859243c9209817482828642e0e08870f9d85aec13f6167b04469688bd20bdd410f9b6a417ccb21676e482f90143fed890585478313c11865e82e882c57556c0a2b650b79a9905d40209630bb187d8c175e082f7902874c43e0a37050fe36d8162b5e68b30fb0988cbcc0b1583117a6981614821560e302c56d502b2e658fd02c56442ca21ef123dd668162f620ad163ac85ac414123040f902c76b4f2edb205855d85fec476d9205cbd49bb2bc40b17071dbc9232b840b088d26e16081610020bb10f8085dc5ccb21656f602c5bdc2cbe155f542c82c7be80b16f70aafb0b24163d9405865ca6ee3c80b17b10fc99e7cc3c8a09450aa287514176e08af0637855bc19e20af1056987b4d3d721e130b39affe43d5eeeb9732c6ffe7aff2162d0456854b42e5a0aaf05d7856bc131aeec8ebfcc784c111a9f790b9d822ec13761f3b065d856ec18f608fb0b838591c138e1fc704d38339c2bce1f7b058387e1c2e4e0ba70b33b53e589f20aaf058c834641292cef94cfc82275ce121fc90468a2b2411ba16b104d6910ac166199f98bc987d3df9c2082f195c87ea4151e0c4f0ba2828e42e3a280f064d85a6c3c4a1f730b7985f6c406a42f2e77cc30742b5e1f6d2e5badee411220c9129818284535f2bfb90abab6be617ea0bc2cd7cc2274183ae7090fe4820bc3ed216630b3e821f455ea0af90aba85644101a08ed040e82c742d9a3ae51864830541646fbb91a68753e62b0a1e850fa7b9c24105dc4f9844eb83e4192a08dd044e830741a32167d043e832d417861dad0f3a820741019e0f9844e87cd52af20b19068c87d3c2cfa2298cfbcf29e4155ece7912aaadde500f24b4adbbcc30043e9e8d790ec0b0de43e0e0887064382a1c197616bb0f5d856ec3af6167b0b7d8589c11225ccb0490833442d61c37986008227416320d1922158548411ba089128198f2db1af30a950fb0a55e4a0660c90cabcc7c742f265ccb055a856bc3b5a1f2305d79e1dc2e3a9db90b798326c15361d9b0aed87dcc19e60c930bed878ec3ac617630fa987974118a0add0419739e6180215850f4287d3c105e305525a585c1c3e0e1f3b065d8551c3c8e8c390534824c41609ca7992aaa51e4856e0c7b0b3d87cec2d761787044394c0c96960b19068c8f324189e1f4f1c5b82a3c1472082f0ba2a81e328f30c010ac287a143e9e082f25a59552c110e16bb0b3d8224419221f610ec08548412420b04c83cc9b7c9286ebb8d03cc2094c286b3b8c03cc221c2d7687b8dfdcc30043c0e09270bba87dd42b060a83046082ca36f7326e50ff575ee62e0e08870f9d85aec2e7687b98b3d90adbf773171d1f689e2c3b7736aeb0bc966ee6f79659f2f5dcc9b7ced16552b349562ee64dbee6e161486cee68cfa684324a18eb94d001a3b9c1dc8238c619183b98f8e82c8c3dba154ceedcc2c8d8f519db995b285bcc2bb60a93492085a4beb7317e519026d6e62e62ff390b16ac6e417121e97066b85edc3f6e08770bbb82bdc3dee15f7775cbc6e61572fd40d8dcf3ae43f0a085705eb82edc115e17af0f37855bddd729eb9a9c782dbbdd731e130a96b94a39d73f2b9046f85d5c2a6e16f70b3787bbc2cbe1d5f455c8337d557209856b34824b59bb1aab9c134878b596d18ab98f09be0e3e573ccb90f0982e142b0a1e85045685cb539b2d20905ab824dc11ee086f052fa10e39973e96979acb30654502ec6150b494e3c166e15ef585c85b343c5a092d6f6c8587da172dc6105729acec5b51b0b9d05ca09a3a173161f605cbbe854173de69042f702e7ddb21e2d41347fce610020bb1759c83204150215710eb88335c17ae09370a9b874dd8e72538f059b71ce63c260b85732c82b5c3c1a0cb936a17ace7ea72155705bb85ddc2f5e0cef052f8597dd2d21e1305c2856143d0a1e0f0f67824bc1972d6090bf782c356dd1f539860082275cfb21e0d0586a20e43c260b850ac287a14a7cef8395d1c8312414921e490fdb82bdc18ee1f370adb87adc143217070f838221d03521f3b065d85aec3f5a09fb06038785c3c8e1de70b73bc7845c020cf91cf28208b7473b4396d1cc30042f621f930f228551414de1ff70fa7820bdce1217070f838221c3e760cbb0b5d85cec3c8e167b04488284518731d810be48fe5b6873943904379d42b287361232c5982d5c2dde843985afb0b23f07308df0bab85bdc3dee166f0f3787bbd85918839f9acb3065dfb208df0bab87bdc3cde1eef0eaf8337d9bb2098529f3b95a3dfb39dd957ecc7edc15ee0bf7063b9171c18da97d9855cbc803cfb30c01044ebed65b5b2f359660cae764130a168566eca776418920a490f2487edc15ee158105fb831dc8b8e1eb70adb831b4b54d9dd9f630bb766a71e0b6f3a857376611be17570f7b879bc3dde1d5f066f8307c3b9e0c6d3b93bae8373b391d9046f85d5c3dee1e6f0f778757c19be0c1f29f3bd5a323b3aed97630a0604a71ebfa905b7a018497cdded9f76c87bdd96d1eed9d36cabb663f6e0af705fb831dc3e6e45c70636832e5e401a6d9f63094e3d03020b6f77848567bb5b31e1305c2856143d0a815957acb936539b2e6590afb855bc16be08df0b878287c133e94d905e76736610ee08af0b7787bbc2ede080f0467823bd29b30cb957847936610020bb10f8e85c741536169b067985bcc19161eeb0b0da0365ccb21ee50af2877941a021fb519e98753301b31f1d0bc98308c14460a9d0ace8c7235eb31f850bdb821bc2cde17f70ba787f3c195e0cb96b0471d6610020bc10be87ed662baa9b5905c2a4d6336b3f359408c821dc3dde8b59a9c7857bbe6b30b890b7b94e3c3bed93598f09856143d0ad9595aaca046417120bb7047b85bdc2e6e1e770b5bae564136db559843b822bc2dde1eef04778203c185e08cf5cacc32e5fd11d959840087c7445fa17e50b4d85bcc16d6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaea50e8f793962f621f93720287834f3e61e450aa28751415a61eaf044ea0594155ed2a512aaa0195af720c4f058c834642e52bb65046e82a0c3a7a97650f9d85cec716e082f0412ac5932ecb0c7b04938269c19ce08916d7c8a9b376cb089d0b9e859a410fa082f0412ac5942e761f3b063d8781c2b0e0ce7064882245cc0a0bc30af082a3d844a0a390edcab294158ac96505b1b5a943ee61edb0649b66942b360b9b0679827cc2d56172b32bb725962f261f53160ca3f1362cb26b71e6487d3c151e1745051cab29302cb1f1d044e857544aaa16f56bdc85c34d1460d190ef582fac3ee60cf30ff58266c2c36d9a50b498324c117a1e5d066ea8ee411ba166904177c9961802089d0624829243f6e167750d287635678a0a18de32c3004113a15b56302b2294121afe690f06a9ec5c34a91a550328312414921fb7057b826043aba0c77050c85c1c3e0e0887054387cec197616bb0addb916340cbf9a54fd2b002300cbd8a504888221cc0660890cfd2c2004176217b10f8e85e4c3f261e450aa289555b34af7b10fb985dcc3f1608eb0bed87ad508e209db0aed833cc2de6094b0b0d878ec2d361d1d0b7682bb411e21f530b629cc2c519224c929b9a86242d021db50f2e831442a9ada390ae6876a5c201f9a58fc98274db691d9a58f8e822743c460b230f91879743e9e173d41e282373234ba1a5508c7869747529968d0d2c3004113a0c490524859243c921fb7057ba48935d4b088d3f1173a962baac304c752d839c3b5ad611296575a962f261d2b055585f6c2d725a7704027ea96180217b10ba88754415621d810b7885b55d4c21689051674a961a1a8bb8c952c5cd4559a17b10b9a8309c144e16bb0f5d859ec2df6788ed652c7595c78a0bab18e8a7913694b297b0bc975297240a1692ca52f9804d146170d7b2c85fac2afa16f375007629687e60911174a85ceb514bdf056e8272296161a8118c452c22743f26d7250fae85ff43ffa0b57047b8757dd8c21e136792878343b1ae6590e8f73c97ee4a8f25e1648747bee4b6889229185f0bae4ba7250f4b9d42c2eada725e71285bdc3dee1e9f224c8784dba4a15d57e92a0c94112a60e761926cc962e0e5d21044364c96f8866943122482c63864b1fad055a60c97b2d20b1efe92c78342b1aec04ee92c307d5a4a0c8d7a026b497724a0b854cc0823f54a4a179f0b98826b57cd1a525b8ffb4495404a491721c16e496161ef4050ada99e0d824a15850f428773db78a0b2ee892c34344dbe552b3b45a1893824b7c4334a1920fcd07e154f67e282e3bdc4b0b1f0586adfa39c4be6254712dd42c17ee097722e3821b5e401e6258f09a68941712750ac312e41e49286c7c4dd12c343448ea7d7ecd12f8894ea16aa2586008227418920a490b2487925244b0981748278897c04a1e8d6e12708961802089d04608c9e3784b3fb1044e77096da860c01044e83124149209770b3baa414161a0c770f0c85c1c110e0a870f9d85aec2b761e170b3d85b9c2c4e2e01044887f0c3fea1fad065a780973a0a9bb8d012c5dcc15e615f30fb985bcc3be61edb041d85e6d47e1cfc5851cb37131f8b092b05ad977036f8b0afb5ac085aec3c22167b044871f1610029bc50bca82f050609dbc5d9e2b9c23378b0d0d216b833b42f2a2b650bc6bf413678b17b10b839b28c110de3c58eb2ada1463a20baac1e2c7f24ea95fdc58fd38599c3e7615bb063d826ec856dcdc585d885ec43e3a17930fc9b9d142fb61fdb041d828ec3ee60cf30b79877cc18560bab064d87b6c3e361d9b0b2585c743a3a49430f06834341526169304b1822cc3c46b0c5047185d8c2dda92410f2e885a411e215dd0fee875943f321d990f7887f1418c217196162879142a8a15af0fa78234415f226fd064870b17498a1f934e628757c19a6f984ce62c5ec4f3e60b1f0f4f8773c165ef6e1046885ac4e7923640d262c3004113a0c4905248792415ee1ef704c0ba4142b6e0a19178285c13618b1ded0b1287594168a17457fa2b4d151e89ff458bd887e4c2a8a15af05d787d3c135ad728c7a2e5d143a3e169f55a282e7b2e8b79f36b2279d17cc8a8b4569a2b2d143abe1d1f0b4f82e7c3d1aab4584d6944eb968be5457b2262d163f6e0a6f72a2879bba68b0c01044e83124149216490f2482bdc3dee09817482825ddaa8a1d76e6a2c20043a6a0a350fe087553aa8b09ad40e482863ca8b0bb10bc99e7cc3fee15af05d7b90141a1a84a90417af8c4104a9e45066282b1411e21f5323b882d8c2bda49430e8ea1b8415259e45ade18759417561f7304cdb58c3ec8b1ef70f37b59163d3e9645d17485e7bcc8b0bb10bd885e4c2d9a9c8575f8aa6143f8a16a50f12820942c4a9e850fa9823c419da1dd30f78b9615488a1ef70f378757c163e0b2f06469cf24879216f1063d878442c621f3b2c3869116100217930f46b16143f6e0a6f0ffb87abc105ee4056bdca81151f0a17637142b9c243e9da045a4a1b9c241632099b05cd87d3c12921f7304f98748dcf418f85854987b6c13b61ddb0fb9833cc13e6168b0ff58246c12960a2b0535878ec2ed6178d6cc29d11414020a610be8877c43f9a0941062a87e6417a61f1d0b4987b6c13b61f7306798266c3c761e5d0f01820cbcb0b6e372261973ab8b0b1f937f42be6162da6b985bf118747bb30b6e370beab1d643f99a9858bc9ada14198a0ac50fa99fa343ac61d1d7f8285a6c4f8ad8f0ff42c58953d0a08ed674267a163a3a602373428326b9d0b0bb1047887bc58d09b6858eb29850c1756e6858fb98266dc7e1c685b6a183004113a0c490524859243c9209810ac085d75d20a43450f9d85c1c1431e2858f8ea49042d261edb3f6187dcc3c0631f8ce42c7c742ee615f30fb9877cc3db6179b24a19028c448e0a92d242c23a4170a413f0b7985a6c107671c7248b891d41a1adf04c442c326c2d361f730b798266c2fb615db6042fa8047c1e97a8ff82c7c74a05a1792ef82c2ec43e3a17930bb9823cc15e615f336e587dcc19e616f30ef982eac1936) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x905057c7ded6ed160c6d05d68307c823e179ed3daf7354183e78ad345697b4484aa43217b708c984ccfa5bdf05d685e7d13aab325619a82c643e3a089d0587923fc922e71ff0bb9823cc15e61ef30af9820d42faa0c3527989cf2487921f73067985bcc13e61df3063d829ec3d961f2b05d58286c19361f9b04ad87d6c2c7616ab0ad58296c16b60c4b041d85cac2f361f3b065d8341c2d0e1787062382f9c152e08070ae38799c3bcee0b50b9e825743cbab8b5665a82e3c19320b49599a82fa43b9e17293f2a82cbc3e52154f048882b0c2fb1ccb58b4c82b85c96a1ec50b728bfbc2cb1e4b58ee7969c415461f490ee993f43716b16390f1c8553c171e0ac305709baac16ca228d0eac85e0cb4e1e0b58f8e8227411ba0cdd0f2ea9cd5ce6a0b8f0f81a535415c2099525cf957241326096363ea79cd63c72db34d39ac773c2d727e5527f487e8c7849db358aa49aadc17d2b4a5292485aa419523a1ad99ac78e417d20aa3355b8f494f8edc33584a4b2754161e48ff248b9c7fc2ee608f30af985f54186a4f3139e490f24d2861f730679877cc18f60a7b0f658296c16b6179b0f9d832ec2ef60d070b4385e1c164e1da705f382a5c100e15c70a938569c3bce5cb70bd88227567aaa03504aeba8d417d216390f1c8553c171e0911056182b85c869ea35860085ec5d86a15290494832643d020ac13f2a85ac4165e0b310f948784411121dd90aa77b0d62f620ae1741a82cbc3e52154f048882b0dc86b17d9041c8316410b2228d0f9282bd4f5865a70f41ac7e4cfcaa17e33245969c413261d25365b828ccd91da0358f8e8227411ba0cdd0a9e879741326096363ea82fa42d520ca905978553c3a4a091132458a2d38fab16e90b1c878e4177a154f05c78310c2a866eab0b99874942c25b3d58600822742e520be90b1c878e42a9e0b8f048882b858baa08dd0a9e878f42c520993057a8760498e209696c308584b8bab089d060e859f410fa6eab0b06822943e4a081ce4ead9e0dc3a989d5becf82c3ccf06b32548eac2c65c3ab0d19060085ec4113a43c934a1a019418f60a7b341f92d2c716e1f3b065d85dec1a0e0b2705f3875eda5aa08dd0fb4854f410520b2104c985ac42c260cd10bf8b6183a5ab0c01044e825742cfa1e69043e82ca4e73e7842ee6afb354ccfab0d4f66ac785c1a2e17170f9d85aec2b760c7b5902653562f261f93066e82e0c3e060b3d0f118568d5d025866f46ac2c7d914ac8d5c0c0bd5a415cab0d5863696f7ba1ab0c01044ea5d5418920a490fdb821dc19ee0af704c0875748b8efb550b3bb229418ee0a8d7caa65d5702d2538f45aca7ae576aafb558446bf55376ab1f1f6452a0604151afd54d5aac7a5d4501cb55c9aa821dc19ee0c774b0c859db26ab816929c7a2d65030296190f8f7f5577caa0c01044e8312414921e97043b833dc15ee09810eae9171df2aae955065cb88142c31f9558b3bb229418eea95574aac2ae55449a955865c858643e0e08870543832ec2d7615bb0ae3859ec2dce16276c2c6f957d8c2750aef2ac784dacaaee558f7e833dc18dec168c72ac5ac411f209310adc759562e62aa54cb2ac2275664a67833073a4c941a3278e70f9a769563f6e0a6f6482879bb54ab08017e2a822043d2e085705ab85d5c8aee82050ec6980ab04ab940504cb7f15758aabc55843b822bc2dde750b0f776b15753ca1ef70f378757d85920b1f6ef282c3db32ab7b91418a415473aa0c930f91b21543b9da855d992b9c2390ab53e706469f10c9e62694325a5641579f2ac0551372b76e380ab171d0f8e8326c2d361f730b798266c2bb676eae7cac7c74193a0b237eca85c741536169b067985bcc2c361e3b0aed85a4c16fa0add51dc8307c734a3bc5059782b143b9e0b8f059cb9c242b1ab324fecac5e4ddb2a171d0eb18f2e3db2b179f4aca8307c3b5a24052a0587c3457519595e95282df4182a169366a287b6c3ee61e6aeccac78350fca15d5695294f9c9e62f6e159928c984e792694321e4831ec2cf61f3b0b5d85dec188e154705938229c154e1da70fb385a9c109ae6150bcf9a67d3e2a0963614a87dcc3fd6099b18649250dbb72169304ed833cc2c3696154a4a9928b852b0bab068c82c6500ca683f25a58e2dc2a9e0b8f0ee782cbc104a0a39205c652563e3a1f930ee98548c2ba6c095059787d8c3cba099b05cd87dcc13e60a1b0f6d8306c2d2630c90fea85533812b1d310b9285ac43e0afaa504dc67c5610021f1d0bc9ad0543db609db0aed87dcc19e616f30bb98202c3fd6171b04cd85f6c2c36169b1864bd45410a6152305a6855343a3a1591041a87754182a0a150ef685ac43cba16813d68874c43b520b2efa8ac5ec43e3a17930fa985ccd694ad6150f2e85cf5b14a154f0f618590ceb56de15173687bc43e4608ed0b788773c3c621e110b5885834185afaa4ef0ac5ec42c8675ab0f7882d342de215910f1885ac3ac2b0b234b0ac30542a99e6158bc9830742d9a0a6d0ad8876c490360ad10ac882cbc11c6be31720aad0543db615db0fb985bcc123617db0b4d87d4d87ca173305768310c4ac2082d05ca9ce7b682b0c930f9192d2c3b9de415840087c742a460c930f6d8276c2bb61f73067985bcc2ee6080b058582aac13360c5b0b0d878ec2d3649430fa6aba043a3a08350eee87754142a16ed0f2e85a043b521e210b0282ef419b21fe0c3f2c3004113a0c1f29f39839cd7beb325068ca4c943e6a0a95064a823743cd269430ec070f962f261f530576ad2945cd9dde5b6e5a2214191ad5e5060fb4a94922e43830b8e757962baa171d0b7a9a28c2e1a1deb0bf587dcc2de6099b0bedb021353cb0ab95e32bc99599ca82e570f287abcea15e1e5844685ec43f2679f304a2855143feecea50557aeb95a209cee58600bc8143b5a35910fe38309c3e7616bb0b9d859ecef2a1d80dd72c5bd5294a68a30b8682ebc3bd61dad69d4bf8c43ee6082f04cd85f6c7c1e6fcac172c22743f2617fd0ffe8274c3a3e1d8d7b92733963f26e4e504e98334c2da6) (ReplayFast.packedGroup 6 0xfe2d0ae985f442c12173347e262cb63e3a17930fc9823ec3fce09930f1182e8c3f46c52d0ae985ccc3ea608330fa68780c2b2216510f2e85ac43de2173d049896cb38a5bfa050fa6614b62e7608bb055d826ec3e760cbb0b5d856ec11f61fe70b4b877ec1a2e166704c9a6815fc59812d8bf1ac3d3fc5b089d0fc987a4c17461fa30ae9823742e660cc30fd985cf411da532cf316cc98484aa667d3f2a618b611d2adf50646b68b6a7ce6783193090c85664ab7c5212a9e2b4ccfa91d4c916c2e142b0a1e8505878773c165e53e70646aa153385b8bcd4816a30b43dfa5716c616ee0b5285a1f5f05b79609b285b0b8529f3b60b4f3e61d1f0ec69cc03705b15b55adc760b62f621f930f22825142a8a0a6f0ffbb39e44a2ad4f8c816c3004113a0c490524879243f6e0cf705fba3734170a1e850f9b856dc197217b10ec6828642e0e08870f9d85aec13f615470b3d82244789216f1054498c1b179b0c01044e8784c16e6f35955aa94e3c18920a49066b87edc10ee0cf7057b857ddeb9aafd8c6e6ed6e42cedf5cd8aea82ae5544a0a190b838221c3e7616bb0f0b85b9cca7ecb550ec69232b539b0bb10f8e85e4dafea09890ac4876242b4a1fa50f32a6b34184616230fab874dc2bee156f05af8237c11e21f8b0fb98286c3db63975056f82dcce9760a1f13df92083359b0c0105d882275ab1aab8d506682e2418920a490f4b8335c3f6e0877057b87bdc8b8e08f1055c87e2c1496afd90fb9827cc2baa45bf0f0585bac14360c9b0b1d82bac3e6e0a190b838221c3e7616bb0f0b85b9cca7eb78d6102859db419b0bb1612685d5c2a6e16f70f3787bbc3abe0cdf047887e2c10960c4b052587dcc19e616f304f98782c3d961f2b0ab585bac14360c9b0b1d85aac15e61d9b0575af5343c1a834d0b468307b069b15d55bc69249b7a9b954d1930a2534ccfad14d0aea82c35489a0b1f452682c3b2a9b0ae50a9c94f9c2e72154f05c7904fc183e0c6d3c17856c415a2432ec4a6cc984ccfada4d68a6c307c18da7a0b3c1785e7c2b621db1056885644ba1e2e171d8f8f85ce8de1e230ee78764cd7d60b0f0abc8258c165e1605067489b9bb49b15d52c9f82c3d6f1a0b1f4526d0954f15a43217b70acc94cf06afe148ea70937b89acc4d05db823dcea15dc4d845785bbc2bde0b7310b8731363d1a5f2d222bb1133689b750b05b782abc16e66466d226d7bfc1761c44d855c97c5c176217b10fc9823c4ea161e4504a282dbc16e616e5066385b1c3d8e1f3b0b5d87aec3f4e08870f738208c3f8664675e1282abc977e1ff6dbc6d2efc100282690bf28247419da7e8d0f5ab6ee48fc61fb5530287d33571b1efd0eab878dc19ee0c6f0aaf85d7c8f7e0ab905b987e2c3ee616eb7ac6878343b1a0b8d0a8fbd6e43fddf58dba5d9bbfc3fddd58d8f09bb9541762aa8d0bab854dc2dee1ef70f3787bbc3abe08f151d494f9c3f16084b06258592c161e1f73067985bcc3be61edb0b5582cac3b360a3b7a02ae03492860c1f0ac6acc951d4a0d190bcfa59542e520b2f4f2c8238ca19616b8d546c300417621f1d044e85e4d761a0b890624829243d2e0cd70fdb821dc15ee08f151d482ae43f16084b06258592c3e6e1f73067985bcc3be60a19061587b6c2c761d3b0ecd828ec2e0e08875c0687cec2d7649430f0b859ec2dce0c77170082e359b522c8106488208c3f860cb706308280c18861f991cd282774fd1a1f536fc087acb761b08010f8ebc4651c1a1e0d050eaf4343dca1de5062b83404be3a1f8b0fb98222c1436682ade86fb43410ae0b572c597b436176208f10fc58212c1896164b0fb9833cc2de61df30ef587b6c2c761d3b0ecd828ec3f26890d04e9a2d23121b16f5380b87c742f26b80d24a185c342b6afe696f98a8624164615230f2e87d4c3e7a1eb2c706c2ec42f621f937c06879142a8a085705db822bc14de08f10f46a8ea415721f8b06258592c3fee1f730b79877cc19361edb0b1d8766c1476f7f55c0687abc9286d7b97ee282c64155ed9a504a4b3b9419260baf047190bcdb471f80dec069d42b701bd4a50f8e7603617621f9305ab823dc2dde0cd30b699d11c11e21e8d0fc58312c2c961f730b79877cc19361edb0b1d8766c1476b9857bfac56d54162fe68ebfae1fd52feb0cd705eb824dcea161536c3faf6fd42bee156f58b476fd702b2de5555aab43543dee1e6f0f778557c3abe0cdf7afa87835bbeaadf50bcf9c7fd91a9ddf5a9f3a37d5ead28180d6fac2eb5f0d25bdec6fac3235dc49f5f5f46a856d54f6a0c39057285d9411ca5bdf29f3823a5ef6a1731063682eb4183e179f3ecf87a84106a17d5061a92efc922e15390b9c85dcc11e60af30f79857cc2a9e0b8f0fb9833cc2de609f30ef98222c3c961ecb0f9582eac14360c9b0fcd87a2c2d5615ab068d8296c1076172b0bcdbc9d57ceae5750597a75d43b9eb0f546babd3d43e760d074d3a7d3d6113a08fb0b2387f9c13261e230fd18237410ce0a67065d87aec3e9a0b070523856451caa0b68d87ac2ec43e3a089d0bc987e4c12c61e930ef1acdd411ba0cdd0f2e832a4177a16430fa98774c158a15d30e8e8785c1a2efa050b7687cec2d7608f1063d8591c15761df1369a9e61366eb17930fc987e9c18ce1f3b0b5d823ec3bf60d174d029275b3aeb1f1d739a85525666a1e5cc6bae55d413261fe70f9db69d32aeb1e2374ba795d63e3a1f29041282fa4d56e0b490b5cb29d43cb9e975844e827e43d727c770ee787e8c11ba0867065d8751c190a0931443a931e37ceb1f1d0bc985cf43cba0b4905f485ca43e520b2f0bf1b69d43e761fe704c98788c187a1e031dd6769d7a8ea0bb0cd3ac300416d215212bc7729d6104a0ae304027c9d63e3a094905f485ca419521f290f2e82cbc19bab3350ee782ec4113ab075046e85f8d70ea1f3b6a3acf1d46afa0ad10f78823c42dda162539966e1d63fce09930f119fb9c17464aad443ac7bc598621f4cd83ac30043f4e08670f9d832ec3c0e16470ff38751c2a527ee705608264cc0e2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xbbecc60ec32e52839f41dc1b6859cc2b6ac8a4ca0eeefb42f621f930f22825143a8ada550f0682c343d5e801d680ea0194189ed7ed500e7407700ca0c4f051ca8076151e0ae13665600763f4e08670f9d832ec2b0e1f87730294c0c151e0c4f051cb5fb7fcda836d0b39b37134fdbfe6d0537856bc1572e36cddf6c3004113afe6d41b6859cdd3da0c490524859243c920af704c0825ddbbda1677775c82ae51149ddedc1b6b97b418ee08ad5af6832e53f421f36daf6ff9b506da16736b92797b7fcda836d0b3982ae54e4a152d0ebbb2db4b995e9ed8fc9a0db43c2616733a858334c2da674475752a3c9343db836d0b39822b5744aa8a4df76c76242b4a0a650f328cf443f16084b06258292c2c961f73067985bcc13e61df30ba587b2c2ad616eb049582bcc3b36082b0575828edfcdac2ed0b4f825dcea15c2ed844ebe3b43eba744741b6859cd5c92081f0456bafc4173e09ad7320bd844a81624052d6388e151ba1f8edc1b6859cd9edaad6d3a85831dc15721fad05c6a43b55262cda8c876ff9b506da1e130b39854b43c3a1d7777b6ad0a42cedef6d844a82d552549cf6da9f383004113a836d0b399e7cc18920a490f9bb55143aee152d75f8831dc3f5a0b8d40d472db63f8e0a270f9d87aec13f616fb665478db6151a1fad7fcc8300306dbfe6d7ab687bdc3d3e0cdf0436884e35adb15d52c9f87875e2d9f56dd2b687d7c16de0ab97f36a38934adbfe6d05b9a65b43f6e0af744b6825db32dba96d7f3690c0352dbfe6d3d3b9d42b12db086d4bec7c5b610021f1d248b904fc441e5e3f040c93eac1831fe6d8526b69b42c5a172d0f1682cb43e5ae66d0f7b879bc3abeafd10bcf799b7f4dab44d2f9682e34103dfa6d8fdb82bdde371da6d860082275ab5a08730b398769410ca166504b285595e6b2ab55660ca6eb418920a49066b87edc10ee1777067b82bdc3dee15f705fb8f9e45f1217db041d87dcc2de6156b064d8766c1572aa255fd6bc8042c321707044387cec2d761e170b73994fc18da0c76dfd6ea895da82f2010b0c85c1c110e1f3b0b5d8785c2dce0c6d05d6831dc3aee20b76102859dc2fcaab68cdd6ed6b5975a81690aaf72eb7dbb208df0a9b879bc3dde165f066fbae8418da81817cc082c3c175a53e766d6bfda4924dcdada9f3bfda5b45a0b1edad6fb1843abdd5add2d6a56b63f0a17b75d0c696b7735a17770bd78297d1721b9ad8600aa73418ca0a650f5282e95385a08df0bab854dc2dee1ef70f3787bbc2abe1d5f5c1682c7d245a0cdf431682c3c130a16850ec28773c165ecdd956fa8575491fe179f3ecf9c7fc191a17d5041a87ba42bd249170f5082a842ee608f30579857cc3ee60cf30b79877cc11161e4b050d8326c2c761e8b068d8296c1896083b0bcdb98b415ca17650472854e42e7279af0aa782e3d025a852d459687cec1a0e1fa70f0b82a5db4ea9a750b9e875a43b02175143968264c102e1617065d856ec3c8e1efb057c878142d61872d85d887e4c1746) (ReplayFast.packedGroup 4 0xd69d046f85d5c2a6e1ef70f378597c2abe1d5f0f4fa4275933a0a6505c2bd015533a0c1f0fd682255a239a99d8aeab5873933b836d0f09859cd063a33d10b25877cc1476ae9d29f3bd0153d3aebf14b2267a76183e1fad57706ba77fcda836d0b39aa4c5d862179eeb4ee9a752d3b1efd067b95c5b4d3bba9d0afb855bc16be750add4eeaa742eee17af754ec297cea15aa9dff36a0db5813a085705eb87edc14de15af5e4e82e143fee0cb96c166f27706da1673418e8799467a21f8b06258592c15721f730b79877cc2e961ecb0ab582bcc3b360a3b4e0eab5b5d7e2be310ffb82ebd0952082ee84eefbb577d9909dc1b6876242f0a831ce04ee0db42ce6b31d053282e15705ad71d7b8e82d5d04aa1656fb8eeefb4126e5876eb8ec3004113afe6d41b6859cc18920a490b24879243d2e0cd7057b8260412eedded46e66cc77063aa31d0f4b8335d7dd9a31dd88ca44657dd9831dcbfabd47410ae0b570babbf9b506da1673055cb5c93ea3b951d0fdbaefb43ded951dff36a0db43c261673430e879bc3abe1e9f708e8307c3f5af405044a8563464520ab4e88ecc8a43e1a0ab4f08eff9b506da1e130b39857556c3a0b0f6e92a0db42ce60c390b9ca9214171db61d8474b5876a7cefe6d41b68784c2ce6dd24c30ec7e4db43a09d35df676877443a08e9490ebd07543da0c390f1c858e5120ae9ecc90eeefb5c43ba7ed055768877d83a5b17065cbf9b577da15af4e0ef8db4155dec1d8aeaa30743fee)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17570a9b87bdc3cde1eef0b2f87a7c183e179f41b68784c2ce6939d0b1689014f07ef404efcee5a751f3a0bd70457855bd77398f9dd3ce9d42c3d2e0cd7043b857dde739a79d85ab824dc2dde0b5f79ce6ee7706da939d0456b2e743f6ee21ce5cefce743d2e9118f9cef4e742eeed09ce9cefaa75a139939dc0acaf1552b5afe6d41b68784c2ce6) (ReplayFast.packedGroup 0 0x12b5afe6d41b6a4e74115a152d40acb7e7411be))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| pos 109 ||| pos 116 ||| pos 121 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| pos 109 ||| pos 116 ||| pos 121) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| pos 109 ||| pos 116 ||| pos 121)) (b8 : f 8 = false) (b32 : f 32 = true) (b46 : f 46 = false) (b48 : f 48 = true) (b56 : f 56 = false) (b68 : f 68 = false) (b69 : f 69 = false) (b72 : f 72 = true) (b73 : f 73 = false) (b76 : f 76 = true) (b80 : f 80 = false) (b92 : f 92 = false) (b96 : f 96 = true) (b97 : f 97 = false) (b103 : f 103 = true) (b109 : f 109 = false) (b116 : f 116 = false) (b121 : f 121 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 92, 97, 112, 136, 138, 145, 146, 153, 160, 184, 193, 194, 207, 218, 232, 242] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| pos 109 ||| pos 116 ||| pos 121).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 92 ||| 2 ^ 97 ||| 2 ^ 112 ||| 2 ^ 136 ||| 2 ^ 138 ||| 2 ^ 145 ||| 2 ^ 146 ||| 2 ^ 153 ||| 2 ^ 160 ||| 2 ^ 184 ||| 2 ^ 193 ||| 2 ^ 194 ||| 2 ^ 207 ||| 2 ^ 218 ||| 2 ^ 232 ||| 2 ^ 242).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h92 : (2 ^ 92 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h112 : (2 ^ 112 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h138 : (2 ^ 138 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h146 : (2 ^ 146 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h160 : (2 ^ 160 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h194 : (2 ^ 194 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h218 : (2 ^ 218 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h232 : (2 ^ 232 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h242 : (2 ^ 242 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h92, h97, h112, h136, h138, h145, h146, h153, h160, h184, h193, h194, h207, h218, h232, h242]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 112/2=56 by decide, show 112%2=0 by decide] at ek; simp [b56] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 138/2=69 by decide, show 138%2=0 by decide] at ek; simp [b69] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 146/2=73 by decide, show 146%2=0 by decide] at ek; simp [b73] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 160/2=80 by decide, show 160%2=0 by decide] at ek; simp [b80] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 194/2=97 by decide, show 194%2=0 by decide] at ek; simp [b97] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 218/2=109 by decide, show 218%2=0 by decide] at ek; simp [b109] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek
  · rw [show 242/2=121 by decide, show 242%2=0 by decide] at ek; simp [b121] at ek

end Packed32Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L2Proof : Packed32Bank.R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (55, true, false) (by decide)).mp ⟨i, (coord (q i) 55 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b69 : CertH5.Sinz.extAssign p w 69 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (69 : Nat) = CertH5.slot 4 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (4, false, false) (by decide)).mp ⟨i, (coord (q i) 4 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b73 : CertH5.Sinz.extAssign p w 73 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (73 : Nat) = CertH5.slot 8 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (8, false, false) (by decide)).mp ⟨i, (coord (q i) 8 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b80 : CertH5.Sinz.extAssign p w 80 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (80 : Nat) = CertH5.slot 15 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, false, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b97 : CertH5.Sinz.extAssign p w 97 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (97 : Nat) = CertH5.slot 32 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (32, false, false) (by decide)).mp ⟨i, (coord (q i) 32 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b109 : CertH5.Sinz.extAssign p w 109 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (109 : Nat) = CertH5.slot 44 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, false, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b116 : CertH5.Sinz.extAssign p w 116 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b121 : CertH5.Sinz.extAssign p w 121 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (121 : Nat) = CertH5.slot 56 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (56, false, false) (by decide)).mp ⟨i, (coord (q i) 56 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b46 b48 b56 b68 b69 b72 b73 b76 b80 b92 b96 b97 b103 b109 b116 b121


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 :=
  (Packed32Bank.R0.main Packed32Bank.L0Proof (Packed32Bank.R1.main Packed32Bank.L1Proof Packed32Bank.L2Proof))
