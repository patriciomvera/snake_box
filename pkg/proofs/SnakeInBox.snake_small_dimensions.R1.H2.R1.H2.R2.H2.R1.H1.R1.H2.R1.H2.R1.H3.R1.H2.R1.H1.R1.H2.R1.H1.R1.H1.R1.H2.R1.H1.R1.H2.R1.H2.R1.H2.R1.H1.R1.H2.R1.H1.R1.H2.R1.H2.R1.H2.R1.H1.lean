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
  (∀ z ∈ ([(44,false,true),(45,true,true),(4,false,false),(55,true,false),(32,false,false),(31,true,true),(27,false,false),(47,true,true),(8,false,false),(51,false,false),(15,false,false),(31,false,true),(3,false,false),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(44,false,false),(45,true,true),(4,false,false),(55,true,false),(32,false,false),(31,true,true),(27,false,false),(47,true,true),(8,false,false),(51,false,false),(15,false,false),(31,false,true),(3,false,false),(7,false,true),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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

end Packed32Bank.R0

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 2348867587) (.fork (leaf 4496384003) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 955748349207967563039883952259)) (.fork (leaf 7147429601283) (.fork (leaf 37933755179011) (leaf 20342374440963)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108312969388163)))))) (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 12644987756547)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39035280089091)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109412615250051) (.fork (leaf 40133852209159) (leaf 40134925950983))))) (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 1155085)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 112711552868493) (leaf 1171471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113811198713999) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 14844816416771) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 1220629) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801187861)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 84022336846697872777953286) (.fork (leaf 100615582834823) (leaf 118207768879239)))))) (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 122713866717090412655427718)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 1946378251) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 14698143899) (.fork (leaf 51129237069845) (leaf 51131384569883))) (.fork (leaf 52228882915351) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414894044026257412))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952352403462) (leaf 96218610196615)))))) (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 1384489)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128154696997159993552978056))))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 1417261) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169870) (leaf 129968307114532419996565646))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783081)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 1482805) (.fork (leaf 33538661720085) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 34638307680295) (.fork (leaf 93696104730989123407855654) (leaf 132386453901671256282153110))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 8657575999) (leaf 8657575997)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 17248559293)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 1630279) (leaf 47834058006599)))))) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 127008023109831) (.fork (leaf 1646665) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 1679437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177109791426989342860) (leaf 1695823)))) (.fork (.fork (leaf 100949364644899552838074382) (.fork (leaf 131405532717199) (leaf 131405532684431))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 53331750412361) (leaf 53331750395977))) (.fork (leaf 101553901283135817486237712) (.fork (leaf 132505178595533) (leaf 132505178595529)))) (.fork (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 132505178579089))) (.fork (leaf 132505178546321) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 51132995510293)) (.fork (leaf 64327672045589) (.fork (leaf 102762974708232082422267924) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 52232641470535))) (.fork (leaf 65426781003847) (.fork (leaf 103367511432038939215151174) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 66526963769431)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 66526963769417) (leaf 119311441764505))) (.fork (leaf 119311441666201) (.fork (leaf 119311307448473) (leaf 136903762026649)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885))) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 105181121517887267174711324) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 53332690051153)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 1193447346517305449837751713954))) (.fork (leaf 64328477483107) (.fork (leaf 64328745918563) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 134706081079523))) (.fork (leaf 130307497681061) (.fork (leaf 125909316706469) (leaf 1892455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 135805726941411))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807456308923179341512744))) (.fork (leaf 1941613) (.fork (leaf 68726792233005) (leaf 110016824881924623630630988)))))) (.fork (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 132507057627309) (.fork (leaf 1957999) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423))) (.fork (leaf 141303419363565) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124604948656))))) (.fork (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 112434676543674628493180980)) (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578019901624)))))) (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 935920755438411884356153589818) (leaf 16980599003)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 16846315739) (leaf 16846250203))) (.fork (leaf 68727732084829) (.fork (leaf 139105067245805) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 70927023611969) (leaf 70926889394241)))) (.fork (.fork (leaf 70926620958785) (.fork (leaf 141303956250817) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4243733) (leaf 4276503))) (.fork (leaf 4227353) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4292907) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (.fork (leaf 4260143) (leaf 4210995))) (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773))) (.fork (leaf 4292925) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4276553)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4243789) (leaf 4211023)))) (.fork (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4276563))) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4260191)))) (.fork (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4211043) (leaf 4243811)))))) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4211071)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4497955) (leaf 4530727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4538769) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4440501)))))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4424133)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4407767) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4555249) (leaf 4440565))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 286731) (leaf 1794059))) (.fork (leaf 942091) (.fork (leaf 1794067) (leaf 942099))))) (.fork (.fork (.fork (leaf 11274616867) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 942115)))) (.fork (.fork (leaf 1335411) (.fork (leaf 16643981347) (leaf 109962437656616))) (.fork (leaf 14698217512) (.fork (leaf 131952670539816) (leaf 14698250284)))))) (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 11677884462)) (.fork (leaf 14698315828) (.fork (leaf 14698332214) (leaf 12214755382)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1532019) (leaf 1794115))) (.fork (leaf 942147) (.fork (leaf 14698479688) (leaf 14698512460))))) (.fork (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 14698578004))) (.fork (leaf 14698594390) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16644792440) (.fork (leaf 1925235) (leaf 16107069552))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1275125763) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 2348965891) (leaf 9060786307)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 10939850883) (leaf 1089541))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 108311895646339) (leaf 117273036364967636236304517))) (.fork (leaf 8246941245443) (.fork (leaf 39033266823171) (leaf 39033669476355)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691))) (.fork (leaf 109411541508227) (.fork (leaf 117877573070759544562450567) (leaf 40134926082057)))))) (.fork (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 14844279480323)) (.fork (leaf 42334217674757) (.fork (leaf 81000834017453136398098442) (leaf 86321394720901)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112710479093893))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044))))) (.fork (.fork (.fork (leaf 25840603750407) (.fork (leaf 43433863667727) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 87420906365063) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198828687) (leaf 97316511015053))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 14844950634499) (leaf 46732801122309)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (.fork (leaf 122109330011298504329281668) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 47830836371463) (leaf 47832447049751))))) (.fork (.fork (.fork (leaf 47832446984199) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 1253401) (leaf 119307280507029)))))) (.fork (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 12550660251)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 51129237069837) (.fork (leaf 86322065875085) (leaf 103914386186389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1335331) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))))) (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 56628003282983) (.fork (leaf 30239724199943) (leaf 56628540203047))))) (.fork (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 100617059377319) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 22542605918217))) (.fork (leaf 57727112241189) (.fork (leaf 26940786663433) (leaf 31338833174537))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57727112241161) (leaf 31338833158153)) (.fork (leaf 57728185999369) (.fork (leaf 89464347826474012186542088) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 33538124898341) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 103915460059301) (leaf 130303739125925)) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 25841409253391)))))) (.fork (.fork (.fork (.fork (leaf 61026049777679) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122137102) (leaf 131403384971407)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 1450033) (.fork (leaf 106114751783057) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 64325524299827) (leaf 64324987412517)))) (.fork (.fork (leaf 64325524299813) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 134702322573461) (leaf 103915996881045))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702859460757) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 1499191))) (.fork (leaf 65424633258023) (.fork (leaf 65425170161703) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841239) (leaf 100617327796375)))) (.fork (.fork (leaf 135801968418967) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))) (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023577) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))))) (.fork (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 68723839311925))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 96114251522628260181950494)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 4362543153) (leaf 12953575613)) (.fork (leaf 12953575601) (.fork (leaf 12953559217) (leaf 17248559281)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55531042021381) (.fork (leaf 125907840311429) (leaf 136617030250594996665729156)))))) (.fork (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 47833655336967)) (.fork (leaf 56630687948871) (.fork (leaf 98531217821735768226848834) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398))) (.fork (leaf 57729796874311) (.fork (leaf 44535120453641) (leaf 57729796874309))))) (.fork (.fork (.fork (leaf 44535120437257) (.fork (leaf 57729796874249) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 119310502125765)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137826103698205960868233352) (leaf 138430640403998419151503498))) (.fork (leaf 51132727140421) (.fork (leaf 59929625501773) (leaf 51132727140365))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485)))) (.fork (.fork (leaf 130305886871693) (.fork (leaf 121509793800333) (leaf 130305886822541))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989293708) (leaf 61028331806791))))) (.fork (.fork (.fork (leaf 61028331806735) (.fork (leaf 131405532717255) (leaf 131406606491851))) (.fork (leaf 122609439694991) (.fork (leaf 122609439662223) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 53331750412365) (leaf 114912858317001))) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))))) (.fork (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 51132995625029)) (.fork (leaf 64327672045651) (.fork (leaf 64327672045637) (leaf 121510599237829)))) (.fork (.fork (leaf 121510599237781) (.fork (leaf 119311307415701) (leaf 134704470204565))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 1761367))))) (.fork (.fork (.fork (leaf 65427317907527) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638))) (.fork (leaf 122609976631447) (.fork (leaf 142057860602720521998090390) (leaf 53332287348821)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 53332287332377) (leaf 53332287234073))) (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 136903762043093))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762043081) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 1826911) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))) (.fork (.fork (leaf 1843297) (.fork (leaf 53332555800609) (leaf 70925010313297))) (.fork (leaf 53332555735073) (.fork (leaf 70925010280529) (leaf 53332287299617)))))) (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 6913024067)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 6644326435)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442787))) (.fork (leaf 16309313699) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 107598678076773038304034852) (leaf 130307497681093))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407143526599) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 108807751488355205487820872) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 110016824881924623630434348)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))))) (.fork (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 69826438291535) (leaf 69826438291503)))) (.fork (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567638062))) (.fork (leaf 140203907735783) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 1990771) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205941))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025714356761367576756))))) (.fork (.fork (.fork (leaf 2023543) (leaf 65427854778423)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775308983) (leaf 140204310192311))) (.fork (leaf 135805189939383) (.fork (leaf 66528440393833) (leaf 66528440393817)))))) (.fork (.fork (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 136905775554777) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 8523849851) (leaf 8389615723))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332443) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732019293)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 141304224768221) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 141304358985975) (.fork (leaf 141304358985967) (leaf 141304358985951)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 141304358969537)))))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304224751809)) (.fork (leaf 141304224686273) (.fork (leaf 4309251) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4260103))) (.fork (leaf 4227337) (.fork (leaf 4227341) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4292895) (leaf 4276519))) (.fork (leaf 4210987) (.fork (leaf 4309291) (leaf 4227373)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4292911)) (.fork (leaf 4325683) (.fork (leaf 4276533) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4211007) (leaf 4292927))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4292939)) (.fork (leaf 4227405) (.fork (leaf 4227409) (leaf 4309329)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4292957))) (.fork (leaf 4211039) (.fork (leaf 4342113) (leaf 4309347)))))) (.fork (.fork (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4227437)))) (.fork (.fork (leaf 4292973) (.fork (leaf 4260207) (leaf 4292975))) (.fork (leaf 4243829) (.fork (leaf 4260215) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4473219))) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4506001))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4522389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4473241)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))))) (.fork (.fork (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4555181)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4424117)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4440509) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4506053) (.fork (leaf 4407751) (leaf 4407755))) (.fork (leaf 4506061) (.fork (leaf 4538829) (leaf 4489679)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4538837)) (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4522461) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4456951)))))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (.fork (leaf 1335307) (leaf 11274616843))) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 548875) (.fork (leaf 13422362635) (leaf 13690830859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14362001419)) (.fork (leaf 745483) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 1990667) (leaf 16643981323))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11543085075) (.fork (leaf 11677319187) (leaf 12080021523))) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 548883) (.fork (leaf 13422362643) (leaf 13690830867))) (.fork (leaf 14227767315) (.fork (leaf 14362001427) (leaf 745491)))))) (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 16107044883) (.fork (leaf 1990675) (leaf 16643981331)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11544059948) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1335363)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362632278))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745507) (leaf 1335387)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 1990691))) (.fork (leaf 1990819) (.fork (leaf 16644333688) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 112161460944936)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664))) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 11275231272)))))) (.fork (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 116559775957036) (leaf 11543470124))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276))))) (.fork (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 131953073193006) (.fork (leaf 16308879406) (leaf 136351119769646))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 109963242962996)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 12080341044))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 116560447045686))) (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 12214689846)))))) (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 131953610063926)) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1531971)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156))))) (.fork (.fork (.fork (leaf 14362828886) (.fork (leaf 1531995) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1990843) (leaf 16643981371)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13690830915) (.fork (leaf 14227767363) (leaf 14362001475)))) (.fork (.fork (leaf 745539) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 16107044931) (.fork (leaf 1990723) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 13422518344) (.fork (leaf 15772221512) (leaf 131954818023496)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 13690953804)))))) (.fork (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 131955086458956) (.fork (leaf 136353133035596) (leaf 117661971955796)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 1925211)))) (.fork (.fork (leaf 16107044955) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 16643981403) (.fork (leaf 16107044971) (leaf 16108052592))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990763) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 37716295688))) (.fork (leaf 38387613732) (.fork (leaf 38790381618) (leaf 39058980934))))) (.fork (.fork (.fork (leaf 39193231434) (.fork (leaf 39461732434) (leaf 39595999320))) (.fork (leaf 40401535092) (.fork (leaf 4964915) (leaf 5046879)))) (.fork (.fork (leaf 5128809) (.fork (leaf 5210739) (leaf 5292669))) (.fork (leaf 5374599) (.fork (leaf 44162933309) (leaf 5456529)))))) (.fork (.fork (.fork (.fork (leaf 5472915) (leaf 5538459)) (.fork (leaf 5554845) (.fork (leaf 46176444995) (leaf 46310679107)))) (.fork (.fork (leaf 5718705) (.fork (leaf 5735091) (leaf 47653020231))) (.fork (leaf 47787254343) (.fork (leaf 5898951) (leaf 48592659017))))) (.fork (.fork (.fork (leaf 5980881) (.fork (leaf 6013653) (leaf 49800766029))) (.fork (leaf 6095583) (.fork (leaf 50606170703) (leaf 6103631)))) (.fork (.fork (leaf 6259443) (.fork (leaf 6341373) (leaf 6423303))) (.fork (leaf 6505233) (.fork (leaf 6587163) (leaf 6595163))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 23, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 10 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩⟩, ⟨(sz.holeEC 20 (by decide)), ⟨(sz.scInitC), (sz.scPropC 1 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩, ⟨(sz.scPropC 5 0 (by decide)), ⟨(sz.scIncC 5 1 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 6 1 (by decide)), (sz.scPropC 7 0 (by decide))⟩, ⟨(sz.scPropC 7 1 (by decide)), ⟨(sz.scIncC 8 1 (by decide)), (sz.scIncC 8 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 1 (by decide)), ⟨(sz.scPropC 9 2 (by decide)), (sz.scIncC 10 2 (by decide))⟩⟩, ⟨(sz.scIncC 10 3 (by decide)), ⟨(sz.scPropC 11 2 (by decide)), (sz.scIncC 11 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 12 2 (by decide)), ⟨(sz.scPropC 12 4 (by decide)), (sz.scIncC 13 3 (by decide))⟩⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scIncC 14 4 (by decide)), (sz.scCapC 14 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 4 (by decide))⟩⟩, ⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 20 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1f980f9903cc86e602e6603981d9906cc81660666704cc00cc87a641d300d330d4c054c80a607267832601264113200981f1983c601c643630163380c6074641a32051809198046078641c300c33e1a180a19010c87060306604180819000c87fa03fa703f40df482fa407d03bd306f402f4867a027a7807a07ba41dd206e81ae982ba00ba439d019d3813a023a401d21f680f6981da06da416d006d3f0eb406b4815a432d012d300b40f34839a40cd034d3829a009a438d20c680469821a001a43f501f53c0f5037520ba901d40ed4c1b500b5219a809a9c03503d520ea903540d54c155005521ca80ca9f02540454802a43e501e5303940d9482ca406503a53834a014a4125201281e29838a018a434501453c045038520c2902140414c00503f920fc807c9c3790179203c90ee406e4c0b90339209c801c9fc3d901d9206c90d640564c059039920cc902640464e00c81f4907a481d206d260b4803490ea406a4f02a40ca48252402903c930724032486920292701240e24831240890109300240fc483e201e27c3710171203890ec406c4c0b103312098900c40f44e0e8806890d4482a200a261c880c8902440444f00440f8483c240e1036130584018487420342702840484804243c101c1303040d04828200827e1c080c0902048202000261ff00ff103f886fc02fc701f80ef8837c40be033e304f800f887bc03bc781bc06bc415e202f01cf1833c013c411e001e387dc03dc40ee21b700b7180dc075c41ae00ae3e1970097100b8879c039c606701a7105380138e1c700c710238821c001c61fb00fb103d80dd8f05d801d8876c41b600b630cd804d8806c07ac70758035886ac4156005630e580658812c022c7f802c07cc41e6207301b3182cc00cc43a620d300531c126002621e3107180318c3460146202301c31e0c3004310418800c07f460fd007d10de805e8e03d01dd106e881740674609d001d10f680768f81b406b4415a202d01cd183340134411a200d01f51c1ea00ea21b5105a801a8c3aa01aa205501951e095001510f288394019461a500a5101280e28e0c5004510428801407e460f9007910dc805c8fc07203b220d9102c80cc8c132003221e9107480348e1a900a9101488724032460490089100480f88f0788038886c44162006230e88068881440244700880f08838440c20342305080108870403047c0820102200110ff007f0c0fc037c20be101f00ef0e0de005e10cf08278007861ee00ee103700d70f057001708738419c009c30470007087d803d8703b00db082d8406c03ac306b002b0865802587f00b00f30839840cc034c3053001308718418c008c38218001843f420fa007a186e802e8407403b43c1b400b4219a104d000d0c3d401d4206a01aa1c154005421ca106500250c114001421f200f21f03900d9082c8406403a43069002908248402403c4383880188434420a20022187080308408401043c00403f820fc103e00de0c178007821dc00dc1c0b80338209c100e00f60c1d800d821ac00ac1f80b007304198204c008c1803007d041e8207401b41c168006821d4106a002a0c128002821e400e41e06401a4105208090071060c40044104200020e1f800f8103c086e002e0603801d8106c002c0f86600260403021e800e8181a006a041500050387200320409020880008187c003c040e003603c160006021d0106800280c120002021e000e01c0c0034020a0101000e00c1800080208000001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba1027a819240ada05a502824435609fe073d0a2a8125c0b2e0b97020d8126c0d360f67023d815640cb21f150c1c451560c12040302158172c0ae6047307b981af40a8604e702f38106c0936060702438176c0cae10288c4ac12243792052a8f8ac10040806042b024b81a5c0b2e0f97020d8146c09360b9b07f58136c0d8e0bc702138129c09ce0517022d8149c1f8e075b0c94814340a86062d0254815cc1f8606a909fc8150408da05a1037483e841742067d0326877a40a391665823d86e940d36047305cb8172a30cb0403032c85de408c61ae88dd2c10ac0b76047b020d81a6c08ae0b9702958182c0d9512a5829a81bd2394b05d7025b81b42314b06d702eb816bc0a6517258200818240806042b0afc815640cb2062907b48651408360487024b840e40d9605cb02a1811cc0dce05e705f38146c09360b9b021d8176c0cae059b0295815040ad6066b05d0816840dca064905c481222328b040103008100c08560feb0273815040a8604a107d081ba40bd20733035983e7c0a7e0bff07ff840e40bbe043f034b82e5c16f206a5028d81a6c08b60f87029381d1c27f2073d05df82e540dea0bcd05e981544177219d90247816441fae0bd703a044fe61eda06bd0258457e6080605bb023d8106c0d3604e705cb840e40a8514f982b9814a421f305cb089c815622ef3040102ac819640c52157987f48150232f30fa3027a445e608c606ca8f3cc18240bba042a8d3cc100c2372041b02ad8125c2072054302f382f9c09360b9b02ed8166c325111b9820183fac09b604e70c948150c0eb6103905cd83e5a3e73042b022b8135c1ed6052a8e9cc15f427c1153987eb878e232730be102a0444e62e82047a8f1cc1adc0da1163982d682e441f19123983978175c0bee04d88c1cc4f641ff910398201810ac0e6604b3026544f660d7a04bd0af4457660b1e0b848cecc2f4c0aa20751025b8175c0a1e070f05ec816e231b304010216853a23eb3041b027345d661f9a0635037a44d661f2a04f48eacc125c303205968cacc1b2c0b961e598305811cc0a551a59830081cbc0d5e05d7039b812dc0bee05370368813440eb21f11026c466660e5e06af02eb81cdc34611a99830082eb4368206d10d4081d0221330b7f07bf81bfc0abe047f05ef81afc1fbe0bb103ae85ac439620408890cc2f3c383305d70a0cc12dc09a11819820d8126c1ece0ffd0df4c2ef40b7a15e88ef4c11ac09a515e98304810ac09b60457096045ba639c20ffc8d74c1b2c1fd6041b024b453a60dea05f5025a81a540a811769824a8184c0be913698301818ac08460fab07f9445a60c12042b02738179c0836049b02b38176c0cae1fa987fe82ef40b7a12c089d4c100c0ace0f67020d8126c09ce059702a182f8c0d1606ca8a54c100c08ae0657020d8126c0b7605e702a1854a60e2613c88c94c10040c1205f10378818c40a621dc88e14c3dcc0b511429821181d0a30530745031c440a60912052b05e286f26094a06e489e4c12a40ab11dc982a0811c4091119c982008100c0b9218c88b64c180c09da06ed021182ec4081518c982008100c0d920b99038f46d2617a6052d0219475260bae04ce8aa4c2e4c0b8a073888a4c195c2a211e49836783f5c175d1a498c6881cbc0bae0f8e8a24c106c08ae15108824c3f2c24820bf302f981cbc0bae0f7702fb82da409b11e898d4485ac424811a8985b781bbc0bae0637036b81cbc34111f098304810ac0e36049b02ed8195c0912052b02628189424111a0982078614224130feb038d8106c09360487032b87ac22fe3062305b446fc60c0212f109e882dbc0bde05d7039b81b5c16ee1b708978c18040e5e06af02eb81cdc08ee05370db8c3fc4081205710970455c6083604868cb8c1c1417f60ffb020d8146c08ae06870f58451c609d20fc503a2810a417321bb182dd83eec0836049b022b8161c3d631511037245ac60e5e11a102eb87882396306010301811dc0aee05d7031b81b5c081e1421026c864c60e3204990988478c608ee05d70297468c60bee05370c08470c60a2614d08a18c18bc1fae06768818c18bc3fa30741026a816c40dd913d1830182f2c23a20fca8ce8c49040c6511d182f983e2c0e8516d1830181834081a07550fc8453461fc605428c68c1cb428a110d183568180c0c1a040d032a87e423aa319510301455460d5a17108ca8c1834081a075505da81d0a34a31f010377449460b0e06e48e28c175c179d145182da8103230a314210f08813623f23047503a145e4621220fae8dc8c1004080606150236456460aaa07408cc8c18040c060f8d02c6818840a461c108e48c18343f421891826a81d022123043707fb47c4608421b108b88c11540c191b11823081d022623074302b481d022a23042b027581bac0a551e1183008180c1f520ba90e08c1d0c0d3207408c08c1804284204d9038c811a40e8113e18201810ac0b060b830295447860c12042b027e83df432c112e182d881d0239c30b7d02be8182408560bbd02de86d860912052b05ed82e6c0ead19618244845861f7a052a8f30c180c09f21421026c818cc0ad211208c30c2eac0cd6052a8fd0c180c081a060d02ba869023b43060302fb816bc364111a1830081cbc0d5e05d7039b811dc0bee05370204813640a4207408d90c14cc0c661421026c8188c2243076303a1478860c02047702fb83fc40ac21421827c81d623043060902158191c0a8e041b024d8136c08ae0f670a6083ff42d8306bd025e84b06091206fd0295453060c12054903a4812223e83041b022b45d060d360b968da0c2dc40cea0ff10840810323283060307e582f2c0be617808d20c1d540e851241830183f2c179605f309c0441060dca0525024445e06171607428dc0c114c0e85138182b181d0a3b03042b02538115c083a057d029545a06097a052a8d40c18041f820621020481834210305770f80c18dc0a9d1701826881b4408a2069103a0454060c06053303198194c0ba607428d00c11e41f8a04e9025c450060e821801835781cdc0a6d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6af083145dee08020403023d81d1c0cb20559033182f0409e9167b82008100c0856123b02e482e7c0d020f81034183e0c3192045f02dd82eec08f6067b024985a8c0836051b034d82e6c088e045707c382e5c098e0f9502e581b2c09ea06b5028582eac0a55123b827f840ec0bfd143b830486e6c0855103b82008100c092616a30b4d8666c2eb60559032c82f0c0d5205cb024b82e5c0836069b07f581d1c3f69175b8304810ac0b760bbb07dd811ec0836051b024d81a6c08ae0fa702c382e5c0b9606cb07d986e6e0a56056b037282e2408f9199b820183f0c0b8610f88b4dc100c3dd606590ff586c6c1fd215ab02a187d64170d1b1b82008100c3ed6054107f58166c08360b9b05c38125c17ce0f950365865e40a851feb82018191c0e8e041b034d8139c172e117902a147bae0856047b0afc81a6c374a0b9705d58172a21d7044902fe47dae08061e6b02ac811ec2bf2069b023182e5c0d951e6b82008100c0e520bc1027a8198c0a8604e7020d81c5c092e05cb0fd181bca2b570401028083e8426b11eab821a819f408391aab832b84aae2e160ffc8e55c139c0bce041b024d8159c2e5706570d95c3ff4265706090215815f416fa19608895c3f2c0bda0f6f07eb818ba245705530299879242c71182b82018514c2aa60659037a8198c0a851dcb8f3c86b2a2b9704290c144672e0c06052305ea47b2e1fae06cf07c646b2e311614530ca587d2c09b6134b0cf947d2e25161f8b022b84d2e0d2a041b0323817d23297040302b383d9c0836049b07f58151c289718d902fa812540a851f8b820084a2c08ae0657020d8126c0b760b87032381c6c261605408945c1824085615110fd44622e0bce1169024d845222e1706090b60810aa2617040103048100c085605f5037a812d41f420659022c815941f860ffd02a18179c22d2049b07ca8195c2d8119f382008100c09b605db020d8126c0b760647038d8179c0a82145302fa81bd4096a0fa10da9465ce08021bd30f3c87acc30e61333026d85ecc0bb5187382008115c0cae17b3820d8126c0c8e071b02f38150428a612a48f59c44cc26660457032b8106c0936064702f38514c2a66059502fa44cce2a2211e107fe454ce080614530e29444ce080604db02ed8106c0936064702f38514c0bea175902ca8150a37a7040102018159c1ece041b024d83fac09ce05470a29817d40dea1759029a8150c0b2a05408da9c150c1f8604588ea9c55c409cd15538201816ec0c8e055907e1817d234a71c3102014494e28a605f48e29c5d640a851453820181c4c082605428fc9c508424c604d88dc9c18040caa0569080983fd2332706010c988180a3d27059f05cf86ec4339112938f098180a39270603036b814dc314a05d7039b816bc16de06af031983f2c34260bca8f09c18cc0a661a1382b1850a2242706010a108136408d2101383b081d023fc706d7029b8175c0e6e06af0ed04578e0dae072f09208694434c516e38300812dc1f1e04d103068103409aa066103a045d8e0b5e05d7036b816bc1f5e05d7021b8798e0e5e064f0d31c72440c01126383008180c08d206690e084418e370205328fd1c2eac085517a3838d83eec0bce055902948468a334707110aa44468e0806177902a145a8e08020403021584ff41fb214f90b018630c0d920bc905f781a04339205bb05dd83eec08f6041b028d8126c0d36045707cd82dec0c2e058705cb81b2c0b9604730295815ac0dca06c5039e83e4c092205388c61c187c268510c382a1814ac0bce049b032b44d0e0e7e11430b3283fbc30c911438200818240806042b0afc8150c0ab20659027381b9c0bce0429020d8146c0936055b024b81aec09f6065703658172c08e60b6d0295817c40ad6046b038585c941fc2041105c081ae40831160382018110c0c86041f028f82e0c2bf21a7902ac810a42e4913fd8b56847f4083e051f0e16447f6080206090201810ac267a064102e882f441fa204810c0e8125c0d2e0b97020d8146c0d3604e7022b8135c0a760ffb07c38149c08f6074702ac81964283a0f6d07e1812f40e7a054302d4814ac172a0663023182e8c0a0a06f502d282ff41ed5133d8200818240806042b0ff6811041fc20611038082e040e12181d024b81a5c0b2e0b97020d8146c0936069b025d81bec178e042702738115c09ae053b07fd8141c1f0e052702c383f1c1ece047b03a3815640cb2141d025e81cf40a56191d02818198c08c60be905d1816a417f2109d05fe82dac0afa06f5037286e44172a040507b6442761ffa0f6b0326816940c5a050502b6813d2323b040302a1812a4178a06e50392818940831141d82b9870a2303b05cb02b9842323fdb04030fa685bb4083605bb024b819640d9604630a2a45bb61fd604db02738115c080206090201810ac0d7a04bd0244814ac094a11ad034b8165c172e051b024d81a6c0a0e0587023d81b940ab2065905e2812a42b5b07290abc8150a235b06cb0305851522d5b042b05cf867240b760bbb07dd811ec0836051b024d81a6c08ae050702c382e5c0d9605cb023983dcc35e91c2d820187d3431ea0b830b328196408c60ba303658125c083604db022b818240d7a04bd09ec8122427c204a50f9c47d36080206090201810ac1fca0615025f816040906108d024b81a5c0b2e0b97020d8146c0936069b026d8115c0a76052702c3811ec0ab205a907b983db40b120405025e86252211b042b03658172c08e60f730ffa816a40ab205bb05dd83eec0836051b024d8115c0a0e05870d7a47fd60856063b029d81cec0836051b024d8115c0d0e07070d7ac14ac0ad606e5035e82f1231eb0401020184354376a1455024b82e5c0836069b07f58139c08f6074702a1815640cb2187587e181aa43f6b04f507d081502376b040103048100c085607330359816cc0e0610390afc8125c0d2e0b9702ac819640836051b034d83fac09b60fdb029d83fec0a4e0747035e8122437aa05410aea83e8417fa06f48deac10040b820bc107b645756080205a902a0816841f42) (ReplayFast.packedGroup 6 0x50b08614f98674c2042d035f4d9860806226102154e9860c3e06bf07f78e28244c3068b03858b50258c31d59088785ba40d9605670fa08ad0240c305970d2981b2a5f430457032b8106c0936049702f38b68434a6143696d0c100c0bce2a810a474e6864c8206ca94d0c5304634304db02ed8106c093605bb032381c6c0bce32a197e08f88430553ca1838d8bf042b8d34a182bc8e80249430beb18504e28652022fc11c904c28616fe2f209050c4344300232809790cdf047a4137218312814aa4e430601020483fc40b620b7103a04f4860c5606ab12904d4860cae30209290c12b47e0139218bfb8622c1eca145319204f886179a042d1dc04d88644422a21025687f5a5443042d038a8e08244430fcd0cb94f086300e06009610c4d5c0c013421982081d0a4843350102004e0864042188b09294c0862a2223009010c191c2892182097e0c77dc080137c1825681cf425cd3bc1837c83de40ebd33c1826c81d647b83066916804b7061f9e06cc9ae0c1824085617f7156081b940d8a05c50244814ac0dfa22c107fe4ab062fee3cc11160c2f3461813cc18304810ac3656133307fe82dac21d530c187e687e9a418304af036683f5c1f9d374185d685b424e8304cb026181b2a5683040302158142c09162d41829583ecc0a852541820184edc085529418300812dc1f1e04d105fa81944312126418215861841ff92a4182a9858e2648304030c458a40432960ffd0df48106c0c8e144a9820c1a642841204187e2862dc0dca1d5308db49e060a16052a9dc0c3f343fad2b818201810ac1fd6071b02cd8106c09360b9b024b8195c17ce1a5302e581b2c0ae604730adb4aa060ae605429940c1804081a060d033a856426903044f07eb81b3c0c5e066f0b64816327e03047f026e8d0026e0304d9093181d6276030ffd025e81af42ccd230182ed83d9c2e552d01824c81d0a6a0305e1027081502720318d902a14a4061fd6071b020d8126c0ace05db032b84a2a74030601030181d6409b20519030c84c426803280105ef82ec4231d28018284818ac1ff206dd05ee83f74087a063d07f78187c093e063f039f815fc09fe04ab037c8593c0d7e1f5f0bef8157c38fe1a8907e582f2c207e072f02eb816bc3d1206328e3fc18043d7e072f091c8175c085e05af05b7818cc20920721029081bb23d7f1da102eb815bc227e043707d7814cc0c66124107b781bbc1fae0637027b8103c3b1d113f830183fdc09de075905e58650427a206e30325440fe252617910c2845f7e088a18df033c811e409be06df0e67812dc176e05d7039b81cbc08de15008c6fc533c39de115e8fafc1b5c0a6e05d7039b816bc16de06af0ce84457e2a3e04df03a2810a42b8e049b02ed815ec1ef60587032b854440dca1bf107ef81824085614710212818940bb204890295810e42b9619a302888164c0b7e1c3703684547e0c02122b02df85fdc0b3a067f0ce781b4409a2069108f781d040dae053702eb81cdc16de06af0ca0447be0c02066105b883fc43c62049c8e77c63bc2c9e06be8c77c100408060be10370815041fd6061b038d8166c37e2041b028d8126c17360fdf02dd82fec0ace04fb02ed815ec0cae0be70a2986cbc09be07450214848241f32042505f481a143e120543027981812365f0fd9091581b640b7e042d0945816740cfe19cf026883e44340206df0e6781b5c0a6e05d7039b816bc0d5e15008ce7c12dc0b6e05d7021b81cbc09de19408e67c5c040c0114cf82008530409b605db020d8126c0b76071b02f38593c0d7e1df70c274593e392617630b71818cc0bae15e28c27c1004080614530a94815642b5a06588ec7c180c09b21e610bf84463e0a12062b05ee810f417be0bf308954523e0bce05970b074423e0dae053702eb81cdc1f1e06af0ea84543e0eba1a0f03684443e3ab211690b07c694c0b951a0f825b816dc0bae0437036b8798a201f064f021b816da2fef042d0ee546fde0a1605bd0295477de0dc219388afbc125c0b2e041b024d8136c08ae0fc707b3818b4255518f787f581c6c0836049b024382e9c092e065702e581b2c1f6605730a1d469de26d20484893bc1b3c0b191c7782158125c356e1d37020d81c9408ae116089dbc19cc16e615b782958182c0a8511b782018184c17c605428d5bc165c3a6e049b03a484942316f0fc50eab8715c0b2e14c1024d849423a6f0609024b8165c0836049b026d8161c298210408e1bc7b2c0d6d1437824581b2a306f06130eab440de2a7206ce8febc1664272e0679023c81b7c1efe04df0284818ac17a60bdd07ee818f40b7e055302a8858e40b9a1c51026744d5e0e4219ca8eabc100c085605cb036582dcc0ce6070b03458430a38af0403026d8176c0836049b024b8179c2bcd13978b73813940cca057f07f781b740c3e049f031f84b9c29820493026d8106c0b760559032c81004080604db02ed8106c09360647024b8179c207205cb036582f0c08c6054307f28105409e915e782e581b2c16e6068b02a145b9e28ce05450973c18040a12062b05ee83f740c7a069f05bf83dfc0dfe05ff02df82fac0df214468b33c18240856057d05be86d8228cf073f02bf87e9a20cf1d49039747e9e0c7e061f09e383e9408ca06dd0f49813fc2a221bb109048115c0cae0557020d8126c0d36063b03238179c28a60559032c83fbc080617a30fe38609c0a86177b02d44609e08021875020147f1e080214a90394855e2278f069f08e383dfa2b8f05e70a2985e8a238f0fef0f3c859ec17d606f909a34731e0c1204e702f38106c0936048702ed84102268f0b7f02df818ac0d5606010284818ac17ba0fdd031e8511e250e06d30319816bc08de05d7039b81b5c179e0bb70266817340da206610bfd44a1e0c021afb0b038114c0a660baf023783f5c0e6e06cf05db83e343ff604d08f03c19440e811607830181d0c37f6072f02c887292300f04d1036887fee0ca217fb82c881d0237f70601030181d0c35f6072f03a08175c0ca214188d7dc180c0dae053702eb81cdc0b5e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46103a181344201e1b929a7cc14240c560bdd07ee810f40c7a049f039f815fc09fe072b15388152c0bd62cc9154c81afc42f2052d139c8f9e408fd21799eb8816fa7cf3060319dc81b5c17ae053702eb83f5c0e6e05f7026783f3c0d5e04d903ac8c1e67f7227b903a14fee60c0604530291816324f73060303698178c099933b9991c8f6e2477306d302664f6e609b207591f6c82f7c0c8a34b91eec8175c0e5e18511a508664c09be06df07ef81d141f723de111ec4d2e60c02060302ea81b540e82304103b08118441820742939cc18040cda2859039e819fc0b7e2d9902968f364647204d903ac8a8e41fbe0f71038c81d040e423958951ccf7847871323987fb810dc75313c39826c81d647db20bdf17ec81cbc0bae0b8f16108f7625fb318511a508137c0dbe074507dc88f6638ee3d489eecc18041eee04cf02c682e340aa60453021082da27db306011b80811a4242604af03a083f5c08c22dc09e6cc180c0dae0bd7029b87f8c0bae0fd7039b817dc171e04cf07e781abc09b22c2102c68114c1fa6074305ba8133272b3060103a08e96409b2075902108664c20ce0b8c9d2cc180417ee040f07eb818dc0d9e057705f883f04171928599f388d484760205bf024d8159c0bce0597020d846dc08ae27f116ccc19141f0a0bdf07ef816b463333c9110ccc17dc1fee05d7021b81b5c753305b71e104aa6608060f75156481ab47592047f1294819fc6a423b01024d8159c0bf6040703938169c0bce041702cb8106c09b60457026b8b1a45ed2054302b98bfa41faa0bed07f68b844174a064507c282f7c1fbe04bd1e4887ce40bee075302eb82f3c09992fe98301810ac61d20ba5032283e1452d20bdf07ef81264792205f707fb8175c086e0bcf07d7812f40a56050b02be814741ed60fb103a9818cc0bca15d902718133261d3042b02658142c2d012f6982018180c0e46048b14b489fc4099606a307b9817e417be300917344a5a60c06064507c282f7c5cd30fdf1e488666417ee074307eb8114c0caa12769634cc1a40a2a3ec907ea8b2a41fe9306982018e7246b52054302458128c0b4606cb03a582e9408e61d390f9c4d6a608560573025e83db40a56043109958142c5c22061d032283e141f620bdf18f883f7a5953040307c781d3c78e205d7039b82f7c0dae072f030781914489204d903ac8128c0d2622490cc983f7a4a53060103018157441420f8f02278153c0e9e05d707eb818dc0e6e06d7039781b3c0aee060f026c81d64332206231be4814844f6137c983008180c1f1e074f02eb81cdc0dae072f03078d0840e8139c99d808159c083604571f64c12f40856052b0285876027593075d19644ab266be205be9964c1ab42aa204551a404b3260d3a045d05ce83e747da128c987f581c6c0b36041b024d82e6c0ace0497032b82f9c236e32489ea4c1d143aae183708db84ea409ce06e702f38106c0a36049b02438119c0cae34489924ce6840b95224982158b8440e1616809a24cf3040dc9244991808126c0b2e06cb1ab08172a7f13378912c44be26173a3dd09bc4cb5c4173a073f036e83fbc0c3e049f031f813fc74e12589836e8b024179a042d16b88152c0a8a064507c28ef041efe069f030082dfc0dfe055f035f83f7c17be3c711e48842640bee0bf707fb819b40bae0fd7021b81b5c0d1e066f02db83ebc0da204d1032881d0408d206b1031083fd40e9a0633021982f9434ed2c0996b88127c0c7e073f027f88fc26013042b02c58132c0b0a04731b9049fc6085605cb0365811cc4f0123f191b881a7c1efe35f183158ddc409f206ab15784c7c617e2047702bb8175c0c6e072f02078eb8255e3062b02d581afc0e7a0601023f81d74175a150f0d0786a0409a2108f0f034ddc60abe0fef030f8bd4464e133719f308197a46e30fef1eb8c95c45ae3069f153883dfa4ae3061f1738813fc0dba063f1f38cff446ea12e71827f818fc3cf232709d38c17ac64e12a719250817fa64e33dd1103883dfa78e30f8f03a78175c0e6e06d703978183c6e012071831581be40b563bb09bd8c6564085527b182ae81022776335b114584aec60e5e06af02eb81cdc0a6e29409ad8c1a7c0cfe055d0c6883e3c0c9e05d7021b81b5c0b6e1a989d58c10ac0bb60bdb024d82e6c5ac2148f16d081d5c3cb128b1834f818ac0d560509031582f74087a06bf033f810b44fa2055f129883e14626125319718853047bc2313187ef81cf46fa2047e9718c1cf422d21d59023f846dc0cba05cb1de882ecc1fbe336105ef82ec469a2143102f64ff46085a33d119f04df460cba3bd093e8c15146a213bd191f084bc4396133d182648a40448413dd1834e811741f3a062b02d581a7c1efe06ff1f68c1afc08fe067f0d2482eb449a216d107c78175c0dae27209a68c2ec4081124d1823b815dc0bae063703978153c6e812f5182a28d8426ea3042d19f08e8440e7a3d5114808d9427aa306650a608136c0bb6041b024d8125c0bce241108db81b2a6ca323010b74845a43ab22b11024d8159c16ce11b707c28196c0c4e05a7020d8146c1f5a06c702e388a440e1a241103a5810040c120403194881a840ce20f8902a081074098206c1039a81a340d8605429948c73840c392291920887aaa7923060103ac8136461220719023485002612333c103014824609b605db020d8126c092e05e711884ac4622d21d591188c46dc0d962b4102e54d44656c238a09288c100c0d962e1103498128c39c2041c9708c9d040805361198088530470213a11822b81d5c08360b9b02b382f6c298216e89208c6fdc085538118e558694c58c1301182ed82f6c09360b9b02f38523c5ac2075715a04cf86085a22e091f0c3dc41fe13de1826d8176c17b6041b024d82e6c092e05e703ab846dc0b96366103654eb860c0614211ee08136245c324e10a608c90422d211b69270c100c09b605db020d8126c0c8e071b02f385da4236e390095b0c2d94534133618eac8755a46c32b8117e08d8825ac305e710304d58616e606730201810ac0916) (ReplayFast.packedGroup 5 0x6010304814240c560bdd07ee818f41fde049f039f82dfc0dfe048902568eac40df204db02ed82f6c0abe041b024d82e6c092e05e703ab81cf441aa05bf08db886645c4a25450a10813640d7e3a951572889945df2072103a0483565c2a04029faac187c0dfe04ff024f8b5c40a96057f07f781cfc1efe06f9039e81a7c16fe315582df814b46ca93e55824f81cfc6cab225502a2819141f0a2e4502af48956454a066d0284818ac6c2a0bdd07ee818f40d7e379511b08157a6f2b249510cc8b8944a8a067f026f8989409b20759036f83ee4752a3ed90cc982f7c1fbe074507e28ff12752b0603036b82f5c0bae0fd7026783f3c60f1249590cc8b8944a8a04df13128f36409b207590fc981b7c1f92199305ef83ee41fbe0f7303a2862dc1f8a11b70cb881cc4398d2e1599fc8172a6c2b0f751942814240c5636e507ee810f40c7a04ab02af811344bca067f15fc815740b6a0f8f02eb82f3c0a5e056f1b9281c74093a0f710225497965f4215f7031689fc41f8e0fe3024d8b6826dcb05090315818f465c92ae598728180a65cb05090301818ac17ba0fdd17128b6947cca30e5826781b3c0b9e05d707eb810dc0e5e0bf7022781bdc0eb204d91b8086e4c16d2074302aa8fc941fe93e658301869645f4a05d705e7889940caa32a49132c18040c06058d05c68114c0b2207431be481d040aea0ff497d2c12dc1eee05f7036881d6409b237011e12866425b4b0603036b82f5c0a6e05d707eb81cdc0bee04cf07e781abc09b23fb91952cdc940e8522a58284818ac17ba0fdd021e818f40e56047f1d6489c927e4b060302f1850826e4b0bb511dc49c960d7e2d2502af8b89409be06791e224b4960b322e25026f8f89417a60551090c817327c4b2425036f4b89617221037152049896740205510e0c81b5a644b23f102168cdc2784b06010301810842fe1242587dc814f40d3e055f13e283dfa7f8b06e5132287d04090d27c58315816ac5b8a0bcd1a7c816b41f7d2dc5831581aac0a12068902df811fc43322545026c85084768a0bdf1e6281d1440820fde9e62c180c33260499036b81d0c0bae06d50229812dc0b5e3dd91f7c81342768b3701036b82f5c0bae0fd7023b83edc47f12545839781abc0bae0737025b814dc78412e4585ef8c6641fbd2645837286adc090e041b027388c42788b059902a28f28463423e61024d8161c0cce0f67032b8d7045f82042b07f581c6c0b362b81020d8126c17360717024b8195c17ce1a530c7b8172c0d96254105d581bca650b0fef034f814240c5606dd05ee810f40c7a061f024f81cfc0e563bf902af888141eea0bad15648eb2408fe3ab119028126c5ac22da1024581a2c0cfe0fdf15fc81574210223e09902c3d9c35552205835f8f98451922fc102df840ec0cf20479026f81b7c0aa62a410f2486d2277f305991a7c4afe60aba20a099fccdec4550123f983018f2440cd20bb11a6881d0c17e2065d1820813c27df3054d02194bbe60c020603026c81d646082)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x301112884abd64b6a05eb035f8117465423de110488157c1fbe37d1033f483d60df237749fbac96d40a963ac89bbac96d40bd6287507ba81d744aea0bcd03568be245591257583008e9d43aa21a0f08478113c09a20fd70328840c274eb0601039781abc576205d7039b83ed4085e05370fe84a1d64b6a054b02f581afc08ba23b51dfc82f34085a253502df48ed64b6a054b02f58c89462a925b587bf817fc17d62eb5034f82dfc7a412eb5935a83e745ae126b5955a817ac5ae12ab5831f81b74726a066507bf818ac0d560fef030f81a7c0afe0b7f027f8a9c47f12054b02a2816fc0abe04f91a7c82f347ca9253582468f952726b3f5502a481d2409fe36351be083dfa6c6b057f07bf81a7c0c3e) (ReplayFast.packedGroup 2 0xf7f0284818ac5d6a25b502f581b7417ba043d031e83fbc0c3e049f034f818fc0e7e057f05bf813fc0dfe072b023f883d40cca0b650a608136c0db605db05ed81be40836051b024d82e6c0b76064707f38125c0d4e071b03138179c0eae0fad157a83dd47eea05bf19388be244822))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| neg 109 ||| pos 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| neg 109 ||| pos 116) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| neg 109 ||| pos 116)) (b8 : f 8 = false) (b32 : f 32 = true) (b46 : f 46 = true) (b48 : f 48 = true) (b56 : f 56 = false) (b68 : f 68 = false) (b69 : f 69 = false) (b72 : f 72 = true) (b73 : f 73 = false) (b76 : f 76 = true) (b80 : f 80 = false) (b92 : f 92 = false) (b96 : f 96 = true) (b97 : f 97 = false) (b103 : f 103 = true) (b109 : f 109 = true) (b116 : f 116 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 93, 97, 112, 136, 138, 145, 146, 153, 160, 184, 193, 194, 207, 219, 232] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| neg 109 ||| pos 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 112 ||| 2 ^ 136 ||| 2 ^ 138 ||| 2 ^ 145 ||| 2 ^ 146 ||| 2 ^ 153 ||| 2 ^ 160 ||| 2 ^ 184 ||| 2 ^ 193 ||| 2 ^ 194 ||| 2 ^ 207 ||| 2 ^ 219 ||| 2 ^ 232).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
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
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h93, h97, h112, h136, h138, h145, h146, h153, h160, h184, h193, h194, h207, h219, h232]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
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
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b46 b48 b56 b68 b69 b72 b73 b76 b80 b92 b96 b97 b103 b109 b116


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7ff03ff40ffa1bfc0bfd01fec3bf81bfa05fd0cfe04fee01fc1efd077e81bf06bf415fb017e0e7e833f409f811fbc01f83efa0f7d03be0dbe82df6037c1d7d06be815f065f704be00be879f41cf80cfa1a7d829f009f438fa0c7c1f99f023e043e83e6400f83f7a0fbd81ef06ef4177a03bc1dbdc1b780b7a19bd04de00de87af60ebc06bd0d5e82af00af7872f032f41332019804bd045ec01783e7a0f3d039e0d9ee0b3c033d0e9e834f014f4127b009e0f1e838f40d300c7bf0d1e051e808f43878187a043d820f000f43fba0fdc0a99c0fb837ba0bdd01ee0eee8377605dc19dd04ee807707b7783b701b7435ba0adc02dd0e6ec19b809ba1c99046e006ee1f5c0f5d03ae86d702d7406bb0eae06ae8157432b812bbe015c1e5d072e81970697414bb012e0e2e8317408b810bb801707e741f3a0898079d0dcec1738073a1d9d06ce02cef0cce04ce806743d381d3a069d86a702a74053a1c9c0c9dc0938113a009d0f8e078c83c76071c1b1d058e80c707477f0d8c068e814741238023a1e1d838702c640c3a03181a1dc3a30143a021d0e0e060e810760d18081d000e87fb03fb781fb06fb417da03ec1ded06f6c0bd833da09ed00f60f76e0eec06ed0d7682bb00bb402330e7606768786409d811dbe00ec1f6d07b681db06db416db01b60eb6835b40ad832db825b005b43cda0e6c066d0d36c14d80c32026d0e360636f02360436801b43f581f5a07ad86eb02eb4075a1dac0dadc0b58335a09ad050c00d687ab60eac06ad0d5682ab00ab7e1cac0cad0256822b002b404330e0c060c8106410303e5b800607fa41e5a0fe8072d03f4c37d017d21b2d05960196f0e960696814b41258025a03e9878b077a41bd20e2c062dc3458145a022d0e160616810b605e8082d0cf4800b07f37c03d03dd20fcd03e6037486ba61bcc0ae90174873a033a7027405e680f343b981b9a08e9817306734139a01cc1ecde0ecc06cd0d66803a02b34059b0fb40e668333409981ed381da02334019a1f4c0f4d03a6c3698169a034d0db405b4ff01b40eb4835a40ad03a9a0d4d825a005a40a9a194c094dc02983c9a0e4d03260d2682936024c1c4d06268113079a7839a021340cd21a680a690026c3f181f1a078d01340dc6e1c680c69023482e300e343b1b06c602c6821a400d03f53e0fa8198d03d486ea02ea4075304c600c6876a41b500b53866a07a34135201a81ea90754c0d5035520e8d03460554f0d46054680aa4051839521c8d832a012a4191a048c088dc011811521f0d00540f9483ca60f0c07290d9482ca00ca7e1d28070d0d86834a014a4125300940f14818a41618061b868a028a43a1a02280d0d0e14c18500a1a090d02140414f00140fe4804341f903c1a07c986f202f241c1a060c03c9c3b901b921a0d050602e48672609c801c90106870303037c3d901d92040d03640d64820360ac8000d0164873207fd707fa066481fd40990119200c987d203d2437ea07481b49e0b4803490ea482fd035240a930ca401fa8252402903c938392077d41bea06481a4902fac33e8149209f500fa0f7afe02480ef5037a86bd02bd405eb0e7a0e2483124089019eb8212001243f120f8807890dc4c171009ea08f5007a0fbaf01c40ec4836241ee80eea1b7582dd00dd43aea0d740575c0b103312098900c40f44865d6097401750f3a839d019d7c34e81d120a75013a0e3a81a260c740475043a801d07ed707da03da86ed41768076a1db5836d016d4191219b409b5e01b41eb5075a81ad06ad4156b02440444802243e10056b872d032d41e1207081b09025ac1610116a00b50f9a079afc06103a1207350d9a059a81426090803350e9a834d014d7049a0084878241c100c121a098282004d43c6a1c080e35e06340c090d1a8102028d4046b0e1a0404830d40868106b800d07fc41fe207f01bf105f8c07e03be21fd507ea03eaf86f5037c40be219f009f105eac03e03de203d507780eeae0dd406f102ea86750275403ab0d780f6a83b5405e00dabc35a839e20ad5016a0e6a833560cf004d5046a803507d5707aa03aa813c436a816aa08f1803c00d543aaa1f700f71ff06aa02aa81dc432a812aa01558795039540caa1a540a55c36e004aa0b7101b80eb8835c60570197104b88715005c7879c039c40ce20c541a71022ac14e004e21c7106380238e08700071042a801507ec43f2b07d807ca81e540f60372be1bb00b9505d880ec076c41b6301ca02d8876541b283363816506654132a01941e95074ac0d28352a0a95014a04d8f0e4a00d887ac41928092a0eb1822501ac435620ab002b1c3960012a0cb102580458802c61f140f15038a86c502c57e1f3003150e8a834501454122b0798039886cc416600663874c034c4022a1e140e15030ac3428142a021502980498f00980f18838c40c6034620a31820c07054182a1fd00fd1c0828102a07d1000a0de887f960fe407e50df282f402f97c07a007ca1dd106e80ef2817460de405e500e8867907b4704f20768807943dc81dca06e582b400b4435ca0ae402e5e1ce40cd1026882340339409cb04720068803943ea01ea381d406d443eca0b50035107b2c3aa00eca0d510db202a8fe1950095105b2805400d943ca30eb207288194434a01acb82940159432ca0964025100b2c3cc838a20e6506280332f022804288699414c804ca1c6583190119410ca00640051c3f481f4a07a50fc80dd283e4607901b9105c882e900e47c3b20074a1da506c802c8866460da405a50cd28269006970f52075281a941320354a0aa580a907a441d2206901a91e0a9002910e48872903294094b06480452812441120012387c403c44014a07101f250792c3620162203110e880688fc0a20122201110f080392838461b240b2503088684028470e0806088104406483a4a08118349000440a4a09241fe1e0fe007e10df082f800f84024b0ef00f12838940c481bc38689028940bc219e002250e12c1848084a0825001204f0f87f1007843dc20ee006e10d70c15c01f8a07c50de205e2e03c41dc506e2817100b8439c306700ce28138411c0138bc03883d8a0ec503620d6282b1602c41cc506628038013170fb007b081d841188018a1b6187d103d140e8a1b440b45fe03441d4506a2815106514128b05b000a2879141c880c8b80d8069143ac20a4402450e22c1888088a084500220fc2f07c206b081e140ac032c21b8582e100e1412c21d840d85c02c00b0a19850f300730819861a600a6104c2806107a17c04c01d0a1c610630023082186068400610fd086a102a1701420e42832141f40090a088581e8002143e0a0f040705e1b040b0501828741034140a0b04820082878143740174380e8076841c0a0da0060502d0c3340134201a10f500d02fc1408040a1c0507500350830161aa00aa1015081010201700020ffc83fe40ff037f21ca182fe00fe43bf20df805f9e19f80ca102508228002843e4304fc0790807e43df01df381c806c84164206f803210e90c1a400a421af9057c017cf873e033e409f208f809210090c3c401c420621007c0d10e1f780f7903bc82880088438430610021082084004036f3c16f006f21d790fe007e081f060d781bc105e080f0015e70cbc04bc805e43cf01cf21dc18370019e434f205c00a79fc04f038f20c79023c043c801e61fb80fb90ce081ee027070ddc05dc80ee43b701b7205b987b0066e4137201b81eb9e0eb806b90d5c82ae00ae41d830e5c065c81b043580158380b0012e4117200b81cc10f9cc198009820f390460039cf86ce003043e820f400b39019cc3a701a720539049c03a0e01381e39071c818e068e4368305a0051c808e438700683c3a801a820c39021c041c800e605401fd904a080500790707200320869041fb0148202418710031040fb21bd80bd9f811000f643bb208400dd902ecc33b013b201d90fc00f6ce0ed806d90d6c83e002b6405b303c00dc08736419b01703c070009b21d8106c002c08660608d800d90fac8260006070f40074083d640d000eb21a8182a000a0436b20b581c81f01ac06408756409001ab2088181560020432b21f000959c1e000e021b01058000ac80c061e581d01068083960196781400696412020a5802590e2cc02003c020c590700022ce08580601002c86800280404030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15db041d8276c18f61fbb1c94cfdc4521129299f8489fc45c520c009f14ca1043dcd2e2992048a4226c5308ab0432498a62f2a17d49d14ce0a42ccd2a299fb88984264530a2705938a7c27853163d046e4b0a619623ec90b49490a617b615069c14c576c2f8d28298f068ab2440531795051a4ff267d622fc99924828626f930c55046e49f261002151d0fb28323267930c01041a821d43a420b4105c0497263c5a16350600878b44d9121c9840a82e027d931dad05d68c8226d9316351364ce3c4142a0b809564c7d1c198e15db0fed8579c12ce2e409264c7f6c198d38c98f618a2842d8530c985ed875ec17e13f4985a089d225e93156104884dd262fca163493a4c588417013b498600874743f2a08551ea4c23742b920b809aa4c5a4c176617b305294a52615621dfb0ffd8576c10760c7b0fdd82dc42ba21f309924c30043a3a16c905648d12611ba17a905c04e12618023eb1050c876a43d920b8097c4c54742d260a9d0b4e8294a57130a490adc4ce2619621e310b18823c418121e7092c4c32c42d260aed06768b7c24313150d17204fa2613b617db061d8576c3fb60a3b0b3382f9c134e2e409644c2eb43ce1348986768d82249131e0d17204e22614a6173304324c22618762a011f84c276c2fb615db0fed8339c17ce2f109984c300418f6167b0aed87f6c3b7617db1484c22c462131f9105c0484262bb60c7a9f04c23b43eda3609865885a4c3f5a17ad1904c79c414a61e8b0b798336a68130a6105b8490264fe21f311fb887b4418f63ee10aed8339c5e2127f18edd821ec2bb60a3b0af38279c5e212df18f388d7c610da0a5292f8cfc44186939f18668877e253e31e930bf68c44243e31d1d0f1c8fac4143216c30ae48b6c255e3169306428cb4416fa1d131a78c274c49e31d3305294e3c63a3a0a350b1a859547e213f71855887cc411621ed111704edc618020ab1055387a9c134e15db0fed828ec3b76167b061d87cc411620b910fc8899c616e21ed105c04a9c62a1a21b09938c74743bf616671dd84b1c618020aa704d38576c14761dbb0efd830ec11620a190fa082e0277631ec30b618cec67d620a19061e8b6c6177a08dc9ad8c30043b761dfb0f98824847d6121b1849c8e6827d631e39060c4bac62bb61dbb0fa38ff4275630a350b1a85b0c3d861dbd041e8237269630c010b338259c2bb61fdb04ed85eec198e3a409b98c3004154e09a70aed828ec3b761f47061d8e9026a630c010af382f9c2bb61fdb0edd87d1c2fb63a409b18c576c2ccd263186008339c3dce09e70aed820ec147609db0563821ec74812831860085eec198e3fd18f9885484146937d1865885a4c3b5617ab0ab987dcc11160b5b0b0d8bb44123a29d185d6876b443a31e710b768294a5da30cb1064482a243ce13ad18ae882dc255a3157305ad4cb46190a0b7d056a82c4c3f5624d186798556a71a315250eb24a34618020ab10bc88764468212f518fed859ea6ea316930bc6833ac15d6157305b982d6c3cb60a530ab18544a72a31d1d1a4887a4a62a30c0105588579c17ce1fe70aed87f6c14761dbb0bed825ec53212c51860082ac419ce09e70aed828ec13b60c7b043d8a6426f230c01055882a9c3d4e09a70aed87f6c14761dbb0b3d830ec53231f31045882e042ba227e09748c7d1c6d2315db0af349a4617a20a550f988e10414692291851d82f4460812c918af68222269230a93064982b8c3dc63091856987a8c11b93f11860a823725e231d1d0f4982a4c192609a30ed188c4662c20ad29e88caf843d252d11940882e026a231d1d05498324c3b4633609888c5934129a1fd30eb64b84610ca36118ee2879c24c230c01055887cc4116215d105c887e4468230b7105c0859ec50231fdb0bed4c0462bce3ee10aed857446fc31dbb0f9849f862b220b709df0c83843d252be18b338259c2bb61fdb0af385b9c4bc30a9306498268c63c30ae305694878612320cd89f70c2ac42bce1fe70aed828ec3b76097b10b048b8617220b709e70c2ac42cce09670aed87f6c18f617bb10b0483861926376117b0c5acc15a537618e8e82a4c19261ea319b0c56f411b9236185498f5866ac217d305694d5863a3a0a93064987f7462c30ce3046e4858616e20b9104584b98618f6167b0aed87f6c2cce1ea71dc087b0a78c316930b7582d6c2e9a38618fb68294a50c31dad05294c186180217ed051082f443da215211dd0c2fb42be92ba1842a820d2674339a111d0cd0047b4315e71ae08d6865e4225a18aed876ea73430c01055889c84154e1ea704d38576c3fb60a3b059d876ec2cf60c3b0f088244442823cc09c50c5b843ce128a18e8e87a4c3c0615031c404bc8618022921055849c8618020ab11c108c8843d8616c310a087f6c2f763b811490c579c3fce15db051d82cec12f61e110488828845181322186008759c7e820a3b05108908619761e109c10cd7045c823021860082ac42cce09670eb38576c3fb60a3b04ed831ec2f760cbb19604d70618020ab10af382f9c3fce15db0fed828ec16761dbb0bed825ec65831e1104888f30617021d410530854c47183150905b84a3062bc215310b7882dc27e830ab10b338259c3ace15db0fed828ec18f617bb065d854c43c2209110b788c5062bc20b7090a0c7cec7c831de10f084b9063d863b810b614990613a20b709d20c2e04116208c10b1a4890618021d410ba0822c42c6a38418fdd8a10610760ac69820c21ec3e6120418558877442bc2153113c0c764416e13b818621874743d2608dd0b018290c15a535818521896062a060ad29cc0c311414920a9898c0c2ac43e76167b0f088244417c2096105b84aa062bb235009940c74743d261ec30b618240c3a063881846e8210c15a53081855887cec2cf6164704b38784412221ec304b08266416e217090eb24d4063d8a09290f2c4e40610020cb10eb78207c19be32009700c200419620a1f0b6f8c80254030a3b04d34c8063d021e710bb98b0063ee60a8a9a00c7a4c18e6167305694a0061702300184d3828ec1875) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16930fd9825f43baa23158ed585eac3f5615730fb9833cc16b6161b0aad824743a2617ad1278498565aca1d869d0ac901411b92a158b2585a6c15d215e90aa485df2682b08010a8e82e945da2088b0545855cc3ee6164b0bb98746c71ca1e81042e82ca449c92de5865882ac4135a1fad05f8879c42fe20b709f72c2dcc11352ee58a8e82d6c3eb615730fb98592c3a3638e5042e4b3962b6608050b34493963cfa15e89c72c75f47b4928e591b087a4a61cb20450b334839610020cb10f18858c411220c9117524ad962e4608c899b2c7f7411b923658410857a27acb09ad05f84b5962bb60ce69ab2c54743a3a16930f4985dcc15e61f730b7987d6c2e360a53042e824cc2a7a21249e32c2ca43d012c658b2585a6c5a0a177d0ef44a19610ba177d048d855cc2d352fa5862287c626f4b1e71052985514574b17c504324ce9617ba1de891d2cb6142c953da58aa4877a25b4b154914d282ba4734b1f790e9c4a6962a3a15490adc85b743bd12ea58f40825443ce126a58a8e896143bd12aa5853d879ec17b6083b04438781c43c124a59d6282b4a714b17390f3c4a2965ea20b709852c20042a3a15891792c20042a3a09890574824da564b0ab104288759416622d2585a28eb426a4b34011c64494963c860a0d06614a496110e0bdb0ef34849615a608dd192c82f9a6c4b0a0d053a498963d260b370ebb82bdc3b6e20690e8687d1c198e15db0fed8579c12ce34010b6187b0c2c8625809de2c7f6c2c8e1d6499e2c20ec3b8d23c58be885cc27b8b1d1d0f4987bf413fa0c5f04cf881a43a1a0cc710cc8330a6d8b0919046c49b162c4a0b709d62c2dc4558b1fe7051d825ea458b0ab10fa382b1c2bb6083b063d87eec16e20b910e984fd1611621f3105c88eb424e8b09db0bed8576c3fb61dbb0b3d8a8a25a8b1dfb164287fea4a8b0a870ec382ce4180931458e8e830fc2eee0b6f0aef8297c3abe17951db888a144be13c4586028b116570a1dba9a22c5a4c3a4a16450efc8c1162ac60a529022c576c3e0d3f858f068be1676523b711c3449e162bb61dfa9dc2c77ec570b15db0ec34ce1610020c41042082ee25b0b157304454d6163e5215e892c2cb414530939858fed8321a530b157d042e4c616180208c1066082de25d0b1e9305498324c2b4631e09542c573c14921e8e9142c7d1c158e2c858aed820ec13b60c7b0fdd8fc12610b09db0aed8df827e0b0c01055887cc4116215d105e882dc42b220b809e82c24643eb12d058a8e877a43e7a0ae89c82c7d6c6a912905852185b0c2cce15db0f6385f1c2a6a32049d02c23143b312a058ef182b4a640b09ed057a488165cd2380517348ffe4505124058aed82a9a700b1f471402cda446801300585698290c15853ff985538bfe62bb61f469bfcc55cc16b635489dfcc24242f8a0a5299fcc783c14921dce9efcc2ac43a121d649afcc2ac43be21d649cfcc222c3ce129f986588222c131633990f384bbe62d060c3d050c49be612e617730ab987dcc2e561f5b12dc4b3e6187a16289a7cc932412cd24f9860082b642c4208d8987cc3004154e09a70aed828ec3b760c3b0f98822c43ba231089ebcc592c3c96157305b98572c3f9631798e9c856e242f315730b954f9e63d02157304b94d9e615260c9304d18a9e62dc60ad2993cc7dcc1295227985298ab4418352c798bdc85f2c3f96157305b982d6c3e5625b89fdcc24a43d8a0c45052482ba45773164b04a5855cc3ee60b5b0455896e66a9208649cdcc7f2c16e61e4a98dcc30fc16de15df1fac8dae6180224b90f494eae618021e93119c830fc16de15df1fac892e610e60a7305698579c17ce1fe70aed87f6c14761dbb0bed825ec725123398f398e0e415621e930ec282e142ade0cef049c87594188e16470f238576c3fb6083b055385b9c2ace35110a8685b0a707328591f8c8324c3a3a1e931fac87bf413fa095d05a9824e455b208c30bbc8599c12ce15db0fed831ec3ece17bb151485f8a6db30aa716388576c6b612ad98e8e87a4c50b23f590f7e827f4115e08c304b38bd6441b31fdb0bdd4fd6676e2292897acc2ac43e6208b10ee8827441722330905b84f56618021d1d0edd87eec2bb6083b04ed87fec7d620a191b2cc76a417523d489d2cc572411b92a599a0087b0a64b31fdb0f534896615621e930ec285e1447d124598af1885a4192528598e8e87a4c3f863f1905494be66139208dc9bccc74143d8a08649dccc77ec1876384899ccc2bb4121123998bc087a027b3330111a004b66612521ec50b7c49666123a0aed1f4c4a6662afa31e898ccc2f6c177521998fed8259a7d333489048e4ba663fb616469b4cc7f2416f126998faf87f343f3d2a9985f38d7043fb628309e4cc562c59330b730bad4d266180208b10f988564461331dd105c04826617b61d7a9f8cc300419ce09e70aed828ec13b60c7b043d8e4a27a33175104844b46619c615b29a8cc30043a3a38f10b1a828d4182a0a15046e876f42d8616670aed8c86613b60b80910cc74742c6a0a35052a83154696208dd041e87b0a40331d1d0b1a828d4182a37c893f4c31ec66122be98aed82f446fc123e986678f7a62f4608510549825e473d30ae714f4c2f6c3d0d31e98b3e8217243d30cb10b4987914128a32089374c592415313ae98fd1878ca55d31dc505e28d82245d31e4504324f3a616e60cca9674c7864193134e9865885a4c3d0a098504324c3a63c92085c9074c9a444b92261112d08276a4ed30c010558878345cd226910fa382b1c2bb6083b04ed831ec3f76299090b4c279c45222c509734c7834405136698e86899a63a3a1635051a87f946f912269943482f343f9a28a90fcf491a63c1a38699f948747250d32fa91fd487d7a40d31d0d1ba44fea657521e9297d4c7a4c2b9a28a904af8aea63c1a29a91a588d4c44c620a931df08f5843e8529a9842a8a0c4146a1fdb05638209c194e096705f3820ec3f761ee70f988ef8460c235610fa14a2a63a3a1e0d1d948fca62c6a0a35060a87e5411b93b29860087d1c158e) (ReplayFast.packedGroup 6 0x25dd125e830043a3a1e93143e87f0c14461e53135e8330c647a2e7d12de825e25cfb0c010bf685e44170209db0aed87d1c138e1d270ab685ed43aea0834943ec30044d7a24ad1a008579c17ce17e70aed87f6c107609070bed8781c5aba235c92dec5a1c57ba15db0bb08c862437b1d1d0f4987f0c14460978935ec30042cce1e670aed82f6c13b61507181682e02497b2f5d1256859cc4e7a34010af38576c3e8e2ba0939ec74743d261fc305118c8f43ac217ed131e829d42ada1d270b938576c10760c07058388d724c7b15c705ed8231c5741323d855887d8457ba097904f8829d4138e15c705e38576c17b60a3b060385cec2e0e386c95eec5a1c76ba15db06034f7763d2617ed0fe9855b24bbb1d1d0f4985fb42bfa1dfd04a9887d43cce0bdb0a838571c164e17990bda87d842ad934dd8b468d57249bb09070a838576c17b615e70f33890725ebb09670fed8331c57413b5d84c388d743fb61d0691aecb1b42f313d5d8be487e625abb176105c04d57662ba2e5d062f822b47b89315d8f2f820bc115a281c972eca874703a08ad0f678de74680215e705f385f9c2bb61fdb041d8241c2cce1ea70f03893b41985379d860082ac43a3a1e9312568e0d42cce1e6704b38559c2bb60bdb0fed820ec18f60c0705538579c3af61507060b8331c3c8e1d651c8e854642f321d990bb087d8417920b8105b8823743da209250b2a854c415a60835053c876d43c65391d855887a4c2c4a1e2505b882b4c3b221f611d0ec25b417e12a1d8edd85eec2bb61fdb0af38259c483b340112564e0766bda2dec940ec74743d261fc306118288c3cbe17e504288253412f21627051d8561a5bdb340114f64d7b617ce1fdb14188d4c253db24ad18f6c259c3fb628311a584bbb63ac217990a8382f6c68d92aed90348e104116122ed8e8e87a4c14860c431092493b63a3a0c430f218f5b261db0ab10f49876143f0a17af0581875842e1a1799185687b0a7adb1519046e82f243b31256d94b685ce272db0ca10f404a5b6184a0b7098b6c2c4c42db24d10aa54f9b62c222e6d8eb3828ec1975266d984089bd43fb61ea71940489b63bea0c430b614b1b64a4a15189a36c5cec1221246d8428825e270db170d0eb085844198617990bac854626f5b0cf30aa549eb6141a0c4306614aeb62e1a1d61063a48eb63ac217989ed6cda44120d2dad84e8858126b5b1ed10a98496b66d220ad29cd6c5eec545129ad8f33890a43b3121ad85368eba27d5b2d45050c4bab63bf60bfb0aed82f6c180e15070a8c87662795b1e8705ed82fec143124ad8581874343d8528ad8ff8879c2615b24290f33482b6123a2b551cea855cc6529272d9e9682472765b151d0b498570c3b8615129e96c2eb43b5a21d49a96c7eac19e6170a9c96cc8b411b9292d9f16857544f9a1dd49f16c76ac2f5615730fb98222c2c362d0c9916c2a9c3d4e15db0fed8599c17ce340105614a0b63b0e09049816c77242ec21f989fe6c547413861ddf042e49f3610021e310b18879043f821e809ee6c7fd4759a324d0ed585eac3f5615730fb9833cc1116161b0b858b432759b09730bb9855cc3ee60a8b18664b3363ac20b0313464933615620c7b13628fd32619b1d0b060d8b4327e9b0c0104ed8301c3e0e0b81048c893e2669b1e430ff0858441676354d8aed89536180e1f07048c82b62629b0c7b0f3d8576c107609070f03854642f312a4d8bf082dc2649b08010ffa88552789b0b3b045d8576c107615e70f238fa32609b150d0ff08790c158630e50b6c49e36180e1f071e824ae36170e178705ed87f6c140e0c871e8249636150e1d87059c82812631b1dd905248b4127d1b34010eb24ba363e0e368d8aed82cea4d1b1f990b088aa362a0e328d85ed85cea451b1573048d4f2363a7209b89646c5fd4112a15d49246c2f9413a9388d8af48a2362ae6164a9846c7a4c680230049f86c20043a160b8b0b25878c42bd209e90b208776411912d0d99c4824726a1b165b1eea8256a721b0b71061285812621b1d1305898f8363cc6092305294d8364d222a9911428de447be9320d8f988d2644c813c0d8f43879e2581b0c0105538269c2bb60a3b059d877ec187609110f08830647e920a1895facd0045c8133f58be88f5643e613df59a00888625beb176d04ca85d324beb0aa704d38576c14763b9890fac74743d261efd04fe8330a4deb322118104ebd63e7620d904584cbd6163e0a5f04568c51259eb0c010f8689a441222224105c04c3d610020cb10a8e8ced466aa15d50eea85c543d7a0abd0572823943a2623550b2d8256c2ab61d110588830dc2ae61f730679854341856161b0aa5857e4123a0b6d1e5a857a42bb21f570f2187f842bea17c71ddac576c16761e1099dac5474160a0c850f828c4d4123a15ad0fd685eb46e6a15d5055e8f2d443aa1573042d8596c2d461e129e5ac5b5c106e0c370b1b8335c16ae1dd70a968c3e47ab22f589b9ac5a4c3b560bab0fd5855cc16e60cf305ad8316c2ab60a530b5188f52626b151d050d8586c16e61f73062d85eac12b615d50eea82af411ca1e13121ac5eb42d45383584ed85f6c187615db0fed828ec2cce0be704d38ca0257ab152d16a28306247ab1d330f094f7562ae61f730b0d8247473ab1fad0bd68875263ab15330bc14875619621693044582d6c43a126d593c28276a75ab0a950aea4ab562d26091b0e8d855cc3ee60c1b0fad89d5271ab16930ed585eac41ab15730fb982d6c2c362755848e8ed562f5a386095aacf82412393355918a85a4a46ab08010a8e87a54157a1e811caac744c12e615730b2d485562baa1dd50f4a82b943d0126558672825f43ba92a55867289c5264ab0aa7112ac576c188e1d64962ac74743d261fdd0be98318a50ab15e7182ac576c3b760b309fcac32c42d26091b0e8d855cc3ee60c1b054587d6c5b2b091d0fd685eb443a139958a8e8306c2c3615730fb98246c12b6085d053e82d8c3a25329584008742c3b560c1b0b1885b544b32091d0fe08ce24172a0c8b05b9856aa4e2b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15a10e80875642d512b1b8a8e82e742f3a1657051b85a7463862d830ef48292468c5211b8a8e8832c50360b9d0b2b828dc2d3a0b8f1e79828e42e3e15ad0ecf874346c95281b8400832c42a3a169316b585a042a220b110b88878047456165b0f2d8556c2ae60b7306798246c16b60adb0bc587f2c3d560aeb0aa587eac3bd215e9131585e3417ba1dad0ad68217411920a530ef287af42d7a0cbd0edc857543a4a1fed0f994b5ae10020cb10a8e85a4c64560c8104d0876842c021d0104d88e8ac2cb61e5b04ad8556c2ae60b730fb9833cc109615cb04b585dac12360b5b056d85e2c3f96092b0f5582bac11561d6b0b0d8552c3f561de90af4898ac3b5a15ad05298e4ac163a1ebd0b5e85ca4197a08c90e9c8acac3fda17330fb68575410ca27c90ef282ae42f192b2b848e87ccc2aea1d250406876e43b1a09d49c95c547410ba15490aa282194178a15c50b54498ae3a462b649d15c2c4c3a462b0a9915c54746716202b0ab98592c2cb615e90e8985af44e65202b84b98222c12360b5b0400832c42a3a169305d6876b43ce20a530be28a32c3cb6095b0aad82dcc3ee60cf30495822ac2a9608650ef4857a42a8a15491265c25247486085c9465c744c3cc627329065c5a4c3eee30a50b258792c1296154b0ab982dcc3ee60cf305ad824ac1156155b0e8982c4c124617231ff94d92e2a3a338b1df985a7456a615e90b5e832f43a26165b0ab98222c16b6204b865882eb43b5a3d2d0f388be242f8a300299c5c20041962151d0b4982d943eca0c1f0a80822745616165b0f2d8256c2ab6157305b987dcc19e6088b05ad85e2c15d608ab0aa5877a4119217230bc6823c415721dad1d194ac2e2d261d1305898248c2e46320b0464877a42c961e4b04a5855cc16e61f7305ad824ac11563ff29905c5a4c1716178b0fc5855cc16e61f7305ad87cac2a563ff3852982ccc10ca0bad0aa24efce1002151d15d98f3cc4e66165b0aad855cc19e60973048d8552c3f56085d0ef4857a475e70bdd0ea48cbce13aa22f3841087a0279e708010658854742d2615c305e185f0c3e3a3b2d18e18596c3cb6155b0ef4857a42ae60b730679825cc1116098b0bc587f2c15d61fab05d6879c478e61e811239820843fda15d49e39c20042c8209410bc6491ce100208c90f4087704104217c104ea824243b1a1d250edc4aece656609c3067b823bc17be0b8f14d9856b43b3d29b38eb08244416760cbb0aed828ec154e15e70eb38d492656715ad13998596c12b6155b0ab987dcc19e6161b0aa5877a42bd23233139649cce1962151d0b4982c4c3a4609230b9182eb410ba091b0e8d855cc3ee61e2b0b9582a2c3eb637a49d19c79c4574a0a529919c20042a3a16930b2d8796c12b61d5b0ab982dcc3ee616f304b98222c18d6096b0bb585bac12360b9b0b0582bac3ad61f0b1072878d410ba080d0aa48748c17ba1d491ce187a04191a1dc10a94820842f82176d0aba8c754159920d38a8e8746444a60a9d0b4e8d54c56a7154b18a9833cc1246155b05894d54e2a3a15e91a6185af472a931538b498592c2a961573067982d6c2ab60a530f318744a44a73463047e855dc12de09df0eef8773c12722f931bc94fe4e192a15d497c9c5c344e2537939ed08d0044dea3c9313898300415622c1316f18e324168a0aa704d382dc42bb60a3b059d830ec12221e111949c79842bc20b809e49c2ac42b5a1e9f16098e324154e15db059d878445e92170905b849c4e2b5a1e9e9d89c5fd4172a09d49989c793c3b8a1d589e89c5fc459112d138521856ca6a270c0105588dd8c789a1d650ab087984188e15db04ed831ec17020b710af08784278273ce90f254b04e18f636310b3d825ec3fb60a3b0f5387f9c71912fe38ec882de42d0e1e870aed82f6c13b63de385dd8fc125bc732550eb28311c3c8e15db041d8579c2ace38c89771ceed46dc70ab1063d82dc43c221d910ab08f38e17e220990b9d4d38e680221631ad08579a51c715db059d8244241c70ab1063d89904505937639e26824424ec717d105968a0b4120a15db05c3876ec17b61ddb053d8fc1252c70c070f838db1242c70c0104b28d0042bce0be70aed87f6c2d0e17db05bc85e44170134638400832c42a3a169318e1877a42bd216490f148828c2ae6172b0b2d8ecb43a260b13042e8248c2a361d1b0b8d82dcc3ee616f30ac582a2c3eb60af3052987a0416661d330be08770410ca09090578879c2414708010600854742d260973048d87a0410ba16c10410854a4165215c305e1833dc11de0bdf041f8ecb43a9e0aaf0f2d8556c3fb2082505b9833cc2c161eab057587eac738615ad0ecf877942baa1df50f2187f842db2334d04438798417b61ddb05c04e70e2f1a0bad0f484c70e2a3a164b0aa5855cc19e6091b0aad8ecb410b932c38e918792479870b1310b6877a269872e4304004930e2e361e810b7982bca6187151d13c1855cc12e6088b107285c2c3e160cf30b798552c3ab637829aa1c592c2a9615730679825cc1116170b10724b90e3bd215e90b248e90e3e521e809521c2af413a932438a8e859bc2ede34e90b95822ac708715730fb98246c1296095b042e8de0e670615e893c1c54742cb63f0d19c1c5af43a252383865887ab42d252d838a8e8f20c2ae61d0b0b2d8ecb410ba1d1b0b8d87dcc2de632829d41ca1942a392a838ee282d6265070a8b0579883927907151d04b98222c123620e5042e87c2c765a16f30ead4bc0e725a1d1c9b81c20042a3a0c490f248592416f21e810b11825cc15e615730b798596c2e3631e905894b80e70060cb09b01c55cc2cb615129d01c20042a3a0b9d0b2b82e3c765a16491f3c8596a7007088b1b088c00e2d260b5b056d87ccc14a537fd855885fb42f6a08750af8855b247fb1f730bb94f7f6196216930ac287c64111d39fd8400854742eca1f650f5782fbc78c136fd8f21833624dfb0a2505694ebf63c860ad8957ec30043a820b410ebc4f3f618021d1d051c875146efa0b890fc4875dc15ee24dd0ecc4ddf669ba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33cf8e8e8a53c2bb615e717678973e2dce1ee70fed820ec12ce0ac71d584bb3e15260c931df08cb3c69f216c29967c74742c6a3a4f051a4b33e6e9e0c009a67c3004154e2eb11b984a33e1802294f0aed8579c5a9e374f8f738279c4c62083b051d82b1c10f63fd096a7c74743d260a9319278324a529f1d1d0fa38339c2c6a0a3505498324c749f0a3d0bde82372649f0ba30ad188c42789f1d1d0f4985b8c13c630909c27c20042a3a2c8f19c78217458ca172904a4877e43ea21e8099c7c20042a3a0b1d0f6e8a8544b1f17b9059485a443d01318f8a8e829247f722c650f0c82b745f493a8f9847828fc3e5a31b89147c2cf43e7a1ef89647c20042bd21de90594825243d01308f918785bbc7e1f08ad17c24bc3e11da09089b87c276c187615db051d8269c64e1230f8f968c03c2d86360f0aed876ec3e8e0ce70b1a82a4c149a08b09b07c276c154e35111f1488fda641f0c01059d87d1c3c221635051a828543c420b809807c599c2bb609db0b338259c2bb61fdb15fbc2a9c198e23f79b64830027bef15030f0188bb26bef0c010e8e87b241392344898fbc842416e121f78a8e824a47f720ae90a9c87b743df232f7859e8217245ef0801065887a842b420c98927bc5a4c3e561e5b16b38219241ef39770efb4fdde2a3a0b5b0fad855cc3ee6164b0e8d8d2dc2bd21de9044b874a461d139778b4b8d3a4696e1f7304554f9de3c921de8973bc20041962151d0b4987a842b4208971ddb857a43bd21d290f24821741236157304658596c436d37b784e985a4a4f6f1d63042e4eede2d26164b0f258552c2ae60b73067982d6c1996155b0529886de19321ed305894bade3bd21e490400854743bd215e90b24874a42a522d369a5bc5dcc12961d1b0ef48c2de3c922936905bc576c2cce16c2979bc20042a3a1de90af4859243c92172905948b4de4986085c9a9bc590c11b125378aed876ec116129378a8e8d30c10b921378b7d85a1c18520b789b1bc20042a3a1693108d8746465862b1b116b826243b121d1704808c2942c961e4b04a58552c2ae60b730fb9833cc16b61ff306658566c1156155b0e8982c4c12460a530599821943c8a15ad060182184113122d78400832c42a3a32e70b4085ec43aae16d7041b858dc3c020b010f58876c44dce251717cb855cc1236085d15a9857a43c5216bd0b94874a43a260cd70fab8256c3fb208250fb9822ac10ca08450f218a58c2bb6150d062388e843ac92f978a8e85a4c2c96172b0ed58596c3bd215e904328744c16260c490524878a4108a09450b3185af42c4608d7042e8546c3a3615ad0ac682dcc3ee615d70ad587d6c14a609630ab1874cc17ae0cd7048e85f443bea35171d898275a6a2f22c705584945e2a3a16930e928e05c2ae6164b0b2d857a43a260b130b5e82ccc12463c17842e8294c3a361f730fad4e05e2a3a169305a5874ac1236085d15a9857a42d7a17290e948744c3c321fc50f2d8264c16e61ff306658566c2b5a0c031b73c2184193126e78a8e8306c7086161a9973c20042a3a2e3b05b285d943eca09970adb826bc3fde0a1f0a8087c043d3a27bb0b118248c2e46256705674b59e16661d129ab3c8ba43ce125678b49826b4175a15ad05c6827bc644e0a53161482d6c2eb617f10ab982dcc2c96172b0ed5855ac1836165b0ac58312c3d96179b0ef4857a413aa1d130624878a43dde1d0d18d3833e43b8a16a898d3c32c410ca0845058c8d29c2c120aed05c18756412722ee30ff08293a694f0ab1048e8b49c12520af90bb18293c12121def0fec83384165a1e4315528bf8c16e12d278f49878bc2d52307b0eac87a0c12723da11a7189bd46a260ac3051289602644f0cb1055885a4c12662afb0e898598c3a660b3304b1854cc2ac61def0f178e31c3ce2088b0ab98592c2e561dab060d877a42bd2086504ea8247418921e29042287bbc3bea17d11163c9d8c165a0a650b32830945a0d38c78bf88de1c2bd2164b04a58552c3a9615730fb9833cc2de61e0b04c5822ac3ad6161b0b85821ac10ca091d0f1882754108a1df5056887bbc2fa2090905968c1ec149e1fd9041289d8c5bc61fa91a008a34450a937878f1488a1c3bd2164b04a58552c3a9615730fb9833cc2de61e0b04c58212c2d960adb0eb58586c2e16086b17fd85aa2450f0ab106248841c2ae6172b0ed58306c10ca09d5048e821143dde1df50be882cb44ec60a650b328b41e58260b710ec882de41662310798cc87a1a420f1e0b04c58212c2d960adb0b5488fec10ca08ab065582aac3ee60cf30b7982c2c2f560b6b0f0d8bfee3c6209d5048e82b4458f60a59048448fee108a0b190eac833841272170d0f498db8c69c63da10aed82b4c102e15030f194abee1962165b04ad8556c3ab615730fb9833cc2de61e0b04458262c109616cb056d8f4b411561d6b0b0d8552c3f561f0b0f38824743bd215e904ea878c42f8a1df5043282c6458f60929052787f6467412c7b8b4985aa440f615330eac8c1ee2dc2080c903dce7f43e660ad11bddc5964121127bb865885a4c1626165b0f2d8256c2ab61d5b0ab982dcc3ee60cf30b798222c109616cb05ad8582c15d608ab0eb58586c2a961fab0f85877a42bd209d505d6876b42b5a3d2d0524879c414a6091d1ce185f142c6208650aa887fc4163216a90eac8760c10192e3b8400832c42a3a169313cd8ad4c631a1de90af48d54c189216490f5e85af42e520cbd0e9487ca43d4215a1058b87a5c18ae1e5705d882a5c192e1d13044b8596c3cb6095b0aad8756c3fb208250ab982dcc3ee60cf30b798782c3a56176b05ad82b6c2c160ccb0f5582bac2b3608ab0fd587c2c68b6325b04c9856b418060c990e9287ccc3eda1fed13e485b442baa16310ef28e70a64b71693052987f14128a08649a2dc588c124615ad06018765c1932170d04228d38c5bc5279b8400832c42a3a169318e1821743bd215e9048d8546c3a360a490ab982dcc3ee61d0b0b2d8312c3d961f5b0e8982c4c12460b8d0529878c4166615330ab18d18c1342) (ReplayFast.packedGroup 6 0x47a10ab98592c3b5659c10bcf87f7cf78147a18400832c42d26088b048d82d6c573e3549048e996843ce2086d05788294c2e6651a0b2d0c2004196216930b588782443aa1dd328d0c2194577208ab3d40877a2bd430801060d8586c2ae61f7304b98246c129617ab15cf87754b7821de904a087a0285430a6f046f884fc2d3d6ca191c1987029943151d0b49823f415fa16fd0429825bc2e3a159337e0824e4f0425721060d855cc7d1267210fd690482ae4347213390c3384a0414721865899a042fbe1fb3064282df4123a15ad21e087eb43ce21e091f44904842ae6164b0b958216c2cb61de9043282c4c2d7216a2b090c29245f49412184008300419620973044585b2c3d021e710b6085fc41702331305588790c3fc216c30b338759c2bb60a3b063d832ec16e20a610b08510862a6a09f4bc10c30042f023e8905c087784a0431e11137a8f6841676240517205bf06f7821e9ea7e0c2c0c3ac23e6d0f6159f063a3a1e3d0e8a5ef0612724280ade0c2004129617ab0af4820842ba963c18b968e54287830801044582a2c2ae61f730b25876ac2ee615e9117985752b3830801064282df43baa09410ef458706de822b9f35609db04111646c134a05db06818274c105ad91b0615ca15730ed587752d583151d060d8586c2ae61f7304b985eacb983324d0eea8339410b974c184009030416b61f5b0ab987dcc2c9616ab0ed585dcc8e821e80a060c32c42d26354916ca5bd063a363f953ba0c7dcc7209574186588a7442d2547418400832c42a3a16930eea857543d2a08210af487ba43b4a0bdd048e821743a363f950fb982f943eb629d0b4a0c20042a3a088b0545855cc3ee6164b0ed585dcc3a361e8115cf877542baa1e95041094a02d483080132c088e0ce0826c4123c08222ca8820a8ab620c200416b61f5b2a20c55cc3ee61dab0bb98746c3d022b9f1fc95c1069702478105ad87d6c2ae61f730ed58746c573e5b8133c0c27943ba947819aa48962412395b818a8e8ae7c773d4b818a8e8222c151615730fb9876ac3a362b9f0eea8b234ab0309e5042e596061002151d060d8586c2ae61f7304b98246c2f562b9f0eea85754591a0c953b40c217413ca1e80b340c56b48d03339f042f5ea0612821f730bd587752950315db047d5ca063b7208c8a940c217417ba1ee8a140d40047b4226f51c6482a9c3d4e15db0fed82cec2cf6301eac40c2ab4699e28cea440d9804dc020aef0f39824e482022b9f0ebe8246c2e3615730b7985fcc1196099b05798300c141a0c0128009e4042f020b8122808223c160632210f6159406723a1518a280c59243e317901840087a042d8236e7044782c0c60421ec2a080c56bc3a1a5e0185568f0badc031fb3182f82194ac032179048d598062a3a215f1d3f82bbc3ce6307f0ad78743465fe400104b982bcc2ae616f30b2585cac2e3615e90432821743a52084f0fec88dfaa0030c3b15008efba8003093913bf877a42bd223ff048d855cc2e56337e91ffc20042a3a1d1d042e8a4dc2a7a1f29044787a04160624ad04a48dc7c2cce1fe51d0a4cbfe12722f7f04b9855cc2c9608cb184f8223c751e3835138f87eba5eff2d7f0ef489dfe12961f7304558cdfe10ca237f9d4782ab46edd2d7f8400855243a921e49046787a04111e1d450b6082c0c4d7a24ac9d3fc7ecc10ca172b0455855cc3ee6091b04a58256c40be26a4983fc20042a3a0aef0f3989e7c4fbe2e3f189f824e46d7e164b0ea5855cc2de6091b0435821742baa1dd50f4a8a4fa6d7f08010a8e877a42bd22d3f0ed5855cc1236085d149b874a43e52172904478213c3d020a2f04a482094119e1d450b86875846ec52d3f8400857543baa0821149fc7b943d01313f8efa884fe127226f515774b8fe2a3a09730579855cc2de6164b0ed585c6c2bd2085d0e9487af4109e15d50fec877d43c8626f50b6149f7e19ba16e510ef8752c2de6086b0eea877d412723e89188f893bc3d8521df8400877a42bd238e50f2487524119e088f0ea2828e41606375f0ab9825cc3d0216c10a9489af44a4a084e9bafc5cac6abe0c1d04324ad7e100208210be0827546a5a16309aafc54742c961dab14afc77a417ba1dd490afc273474be0c2d0be68d27c15dd3a5f8ad78743468be0aef0f39824e4785d345f8fd9883dc111e0a391c0e4c17e5332151c902fc547464861ddd05894de7e573e1dd493cfcce7c3f5d3b9f964682172573f389f0a8e4ce7e195a3ab891cfc8a3c2a393d9f85588578c2fa2172d06498339c2dce09e70aed87f6c14760c7b0b23821ec16621d650ec88a5b2593f087b05984d27e75721fae924fc79f475a9389f8ebe879f410b9309f8a8e879243bd20add0f8c4dc7e79fa08ce938fc56b4175e2c13180f82cec197615db051d82a9c2bce1d671c644c47e2cce1d670aed828ec6c3f0c7b065d8a87a743f15290f404a87e18020ab10488878443bc217e11a0482e02703f0cf5041a4a07e55fa0b80980fc300415622f4904888784465260b709df7c276c2fb615db0fed8599c17ce38c89af7cfac46bee0a189cf7c2a9c53df15db0b338abba43df0c010ff285724445e08349377c30046cb21d1c9577c5b0c7bee1ec29177c8a1444313cef8b618d6043d8534ef9a1787a4a49df1503117685b0a51df1e770fbb8aee461493f6f8ab9830aa5edf37af0e8e4ddbe15621d1d0f498f0bc2d0a1d8505c285e143d2e16d70b5b825bc11de15530ba98d5244df2175b0fad82dcc3ee60a2b0ee58aebc4b9e246f8e8e82a4c192632cf066387f6c12ce37af8b6187b0c2b7a336495d7c30043a3a0aa70b538269c2bb60bdb051d877ec2d0e1f4705b38339c170e08e7061d858d4146a0a930649828f42f7a1663053187ce42a72262f05fb8d4bc2c5e232f05c0874842a420c049197c300419822d2f8bc8859e26a5f0801060085de43df217e30594829543d02362f8bc082e024c5f0c011f58828643d92222f8e9082e02785f1e9319e78d0be154e1ea70aed87f6c2cce0ce705f385b0c3d860a93064985f4c5ec1)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1573042d8596c162637b70b515b5262a3a169304e1823bc17be1f1d0b4e82e4c2c7e1d9f18e182df4765a3637049c877a42bd2165b0f2d8556c1892157305b9833cc12e60b4b0b6582e6c3d561fab05c19312447426448a624c20041402082112465912610021e811d0185924129216190fe7875146a262ccd0b62833843fc21d590ea75de262a3a16932a04876cc3ce615653ac482e742f3a15c30bc9828dc3e3a169d0b1f83214ec617589bcc4823f412de1ddf22845e626f2124d092f44826bc3fde0a1f04f78d0042e1a3da0af44c8e0c1002151d3d448555c12020c9d2b585ea2610020cb10a8e94844f9121e010f589cbc43c6d7c89865885a4cbd42150d048e9f42416fa363737848d57ccae24b710ab987dcc15e2086d05ad822ac71116f0984008547416fa36372d08903c43d021dab0435855cc2de6091b0ea58d61410b97d098b7787f7c3c7e23a0a684c32142dde1fdf0f1f914262a1a23a0bc84d8424190a1edf0b0f878dc2dee61c0b084c20042a3a460905b285d9417de161f0b6a82df466a94609b50485f5c14ee6ca0b504c2004b81242090aab82404ad614209b0e09e7c43c6d5c098a8e8327454aa1e3730e05502610020cb12b3882a042d0208710b6b87f5c106e0a370b1b93b4495e215ad0eeb9efc4d7e22a5519cf878daf7e30c852f38878dad7e379f10f1b90fc4573e2ad52ef850fc6abe238d52ef8c2f5c2e5a15ad1d5c8775aabe31dd50472917c6673e1dd6bcf8c54742d260b7d13738cd541272091d0bd69b5c417ae30f5042e8246c3a3615730fb98596c3eb624f10e8952bc6b7a215d6b978c2df46c6e4b7113738247481e21dab0fd5821ac89c21573067985bcc12360b5b0aad8752c10ba6b711578503c62a3a1dd50aea82f942d561eab0ab982dcc12361e4b042e9adc63d7a15e8a5b8c5474b2e20b130aad833cc2a961fab14af5b5c62a3a1693124f87db4782d65718a8e8252c2f56295eacb8c54742d2615dd04e98775418da0bab05b9877aabce31d050b828335ccf6208d6ab38c20042a3a687105b285d94135e0bef0bf787fbc183e0a1f0b6a876ac2f5615730fb98222c16b6161b206096f4413dd6871840085474d16216b7053b879dc12ee1f77047b82404193a5eb12b5859ec618020ab1065685e8c10a2308905498339c15ce09e70aed82f6c14760c7b061387a1c144e087b0598827442fa21dd105b882a3417020b4518c282532bd635bd119cf82edc2b5a1fb6ab58c5bdc3f660c8505be8d8dc614a164b0f258252c3a96157305b987dcc2de6088b05ad87aac2c36086b206082f943ba968b18e8e87a4cd26209c30fe18208c11a616df0eef9b2842a1a0b9f049c90cc43e261e3f0fd983214bd42521132988247286630ce70b73974c62bb61fdb04ed9d4c618f61f3b180f594c610021e3f05be8d8dc8c2169318a8e85a4c8ba215c30bc9823bc17be1f1d0b4e92f44ac617631bfe8988c2ac637a3106429a0c28c6315ad38185e8c6b06270310ad68597cc462339f0b1f588c610020b7d05898c70c2cb6155b0ab9833cc12e61fab2ce087a02b0637fd13418c58fca0627031ade88767aa06315ad0b2f832b47eb17fd1840082df4162631c30af48556c10420cf30fd585752b7a309390b8690a0297a31fb30b1f824e487a163d185c182d6287a36dd119cf977462b5a165eb6e8c767c141a4280bae8c7c542eda174cb2e8c2b8416b145d1855887a4c2a1a4ca1365090a8492a21d8505c2855bc127276d12768c7694baa176d18400903442dde0c8505be8d8dcbd425211187696844191e1e813c68876ac10d615730b798246c3a9630b713525e346100215d50eea82084c3c215e914468246a81a358510eb2821bc188e16470f238df44f8a215db0fed820ec18de0aa70b738559c2e5a0a9317b78324abaa308a50f528d52457720b5b0fad855cc3ee61dab0e8d9a18292a35fe12ac8876943a0a09392b488df44f8a24a50a728c21841531765184b985dcc2ae61f73060d969463eb66a51aba08247294a37851214082a7c2a5e172d122c5f1462a3a6851124f9a504c7222b9f042e85b943ba97851937a887d2b0a30cad119c5a146df22088b0545855cc3ee61dab0e8d8ae7c97216f91b1c88ae7c97221dab0bd5855cc3ee65b9185ad8586ceb214b918a8e8927cab021dd4b1c8c246c3a3615730fb98306c9b231f5b3ac8d1a4412395591af5094844a52247a10ab98592c3b5668610e8d87dcc15161f5b1aa482474ae8209392b48d5844cd23339f062f51a46196216930fb6823b45be14a918fb685b4c14a5529184009a5043d027f110ebe8ae7c12361d1b0ab987dcc2d561dab0fad8d524123a0b6d2ba082f94e22216d4bf88c5474b7821f730fad8d524123a0b6d2ba0924443b56086b0ab985bcc12361d4b0af4877a43e521529042e879241272561104cf8563c129e1fe127e0524462baa71118b8a824e4ac221d1d0f49827f42bfa21f51d1482bd2ac23428119cf8327a8c235a113a0887a02b42347a10ab98592c3b5659c0a908c25cc15e615730b798592c3b56171b34305d04610025bc10fb987d6cc02244e130f085754123608211c46580463baa40e11146876aabfc357e1064285e7c3fbe213eabf0c2004bd427fa134a09d5842ae60973048d82d6c3d022b9f1aa4824747a5a09392370987843baa1fab0435833cc2de6155b0ea588d9455e161e184008547489c215d50f4a8208410ba15e90aee8c5b28dc31fdf04008547481c244e10aea87a541042085d0af4857742a960cf30aad82c4c8502179ea270c54741756086b05b985bcc3d561d4b19d282f9281c308010a8e877543f56086b067985bcc2ab61d4b0af4877a410421f290a948abc410ba174f0bcf879243fc24fc10fc75d58610020c010b2585aac3b5668610e8d85c6c3ee616f30fad82bcc6a921e81048e85b048e8257410ebe82df417ca095f0bcf87f7c2daa093904109400415d20b810624879843c2a1f91048882b042e760bdb0b1d5a1862a3a2b9f1aaf857a42baa40618f5e82172ff43) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc010fe498f0417021d5f0b6082a54cdf31e810f7282752f5f31e93175b8bcdc2a9e0caf041287594108a1745043282b4c95b209330fe2553e62a3a085d048d8546c2ae60b730b258312c2bd22eb7179b96ca42d515f798eb087514d4714f798400854743e726bb90ec7875848cf2085d17728246c2a361d1b0b8d855cc16e61f730b798592c2e56158b054582bcc2bd21de90624825243d0215290aa787f842c22173b05ed8541cc7b208450fcc519e651c60ab1063d9dba42e760bdb0a838571ce0f215e90ef4878a43a52172906248553c195e1f990412895143e8a2640b83cc74742c96094b0ab987dcc1116098b05ad822acc7b208450fcc878f4135a0a74b5dcc32c4188a34b7052487dcc3bd20a8b0ec587d6cfbb22bb8badcc297c195a1da304498598cba7217cf2d5c8763c696e71393a9c87dcc2ae6081b0fcd87d6c2ed616eb064d82234f1715ab98eb098ae43f2209111b46934e2c5730c01225c8576c13b60c7b3b7482e043e7620d91fb8512e6167661e8bc5cc7a4c188a34b705248c6343ee61e4b15dc822ac16e60c5b299c85b4c15a616e30571832bc3abe1729054a902a42e9953398b498294c194615c51ebc574e610a22537269ccebd4edd175398a8e8592c2d561dab0af4877a43d7a164912465c4e62a3a085d048d8546c2ae60b730b2585aac3b560c4b0af48badc5e6e4c490b545a8e617921f98a51cc31243f31723995cf8246c2a361d1b0ab982dcc3ee6172b0ac582a2c3eb650393c1cc31ecb07315db341cc2cec907309110f30987a2a0731d1d0b4987a4c673e4dd9052f8f68411ba63d90422826b43b5a0a53049982b4c3d4652990f1958f66196243d984329f76695b22c88aeecc2a443e4617b8a6ecc2a9c134e15db051d82ceceb5179d9865882ac43a3a1e710bf882dc42ac24ad9043282114188a62d90be7823743b220aa704d68576c2af60bf0a56cc32c410120a09289458b662d261e93042283114128a17cf052987644174609330569826b43c660bf10f0b828ec3ef560d98400832c4853208810f508568414e21e97062b8595c3cae16010ecb824e4f932095705be8d8dc172e23a10a8e9a96417fa0b030f0187c5cf4b2153d232c821746386091b0ef4855cc149208cb042d8596c19320b1304a285a8a8cb360291f3b5e9663a3a39ef046e5a966f0b208970f2187f84158616670eb38576c14760cbb0b08879843ac2156112665e16610b24f99064b9966418860ac3302cc599c3ace15db051d832ecedd14f99abcc980a471c957998a8e85a4ca99215e90ef4874a410ba2ee5048d8546c2ae60b730b2d82c4c2d721523127b8294acb33151d0b4987ce495325fe9066e953242bd21de90e94821741236157305c58216c2cb608c9058985a8c13260945173b52a662e8a21ad294cc205cac520c16a14cc8e0cb9317c998f3996f42b93355a90f39824e4ebd174998e8e87a4c3c06150310925e266196216930524831147f725a190b589cc643afa2b9f048d82c6c2ae60cf30be58266c9c320bcb060187b4c62f17319865885a4c696e2eb73bb487dcc2c961e4b1ebc82b2c2ae60b730f6982a642b961fcb0fb88f232a2330ab1063d82a1c3b0e0b71059c8b6b29c33164b046585cac15d26121062c82192b4330cb1210c8ae7c696e2eb70fb9983a284330cb1048d8746c2ae61f730b9582a2c5c2164198fb98746c573d78198f4982b4c14c60ce30f895c0663bda2d18a80cc2b4cc03315030ad1825b43c655fe991768bc0adfd30ab10f4985fb43be216330ab651fa63bda0888bdf4c7a4c11f615e704449cfa63bda0ad2a9f4c7b141252086515dc857a42e56228d15cf5d7a6a6d246e93cf482e7c734179e98e8e87a4c73421fc30411947a686621f12b0f4c300415622f490f08877842fc23410bb74c276c18f6301eb374c7784170146e9860082ac43d261d8505c285ebc3aca0c470f238576c107609db045d9d3a63c2209110ef087984170178e9972085b0c154e2e610aed82cec543d60e985458d84457717f69865d828ec3ace2aeea7b4ca7bc18f57769865885a4c696e3f770fb98294c151608ab05e28d59aa6d31d1d0f4987bf413fa0cd336b4c9bd415854d698e8e87a4c3f86082305cf8797c86620cad0449525a61002151d0aa587eac2bd21de90f5e8250413a94e698a8e857a43bd20bdd15af519a610020cb10a8e87a0412e61d730bb9855cc16e61f730e858592c3b5615ab0545878c42c621de9047882f743ce209d50ea882e52c0d33f6f0b25501a63a3a1e9304118288c169e16af0ff082094609a0a0505818ae32d753082519a652ea611ba73a9855387a9c134e15db0fed828ec1676167b3ad4c30ec543d55a98400854742d2644a90ac487ddc12021701064e826745e4a16f70b258792c2a961d4b05be8d8dc2ae60b73067985bcc13560b5b0f558556c10d60be505898744c13aa0b9504b18274c14a544a9b6a49c8a42f3e16ef0fef878fc12724928b054ceed43e0d40a98b498264c2c8a086504e287b143dda1f83054a87d8c13795b298400854742c9616ab0ed5857a43e5217c10ee09312410ba151b0e8d82dcc3ee6158b054587d6ca2514929be8490a02e2530a030bee544a6196216930ff682eb43b5a3bf90f38538a6120e15072b14c576c17b609db063d85cec603d6a29865890f242d25722984008547416fa363732e4970a69b9260290ef4857a43bba1d4905898596c2ab615730679825cc3f5632f2b014c32c42d26164b0f258252c2a96157305b987dcc19e60b5b0ef5822ac2ab60b130e898788c87930a5305998219415e20c6ca6e4c547417ba15dd1e61597262a3a54c90af494b2483921f29262482174451a16aaa0e4c20042a3a50c90f40825cc15e615730b7985aac2cb6171b05f28744c5486085ca964c54743b561fab0ab9833cc1236155b3a64cce0c10b954c98b498552c63860cf318a98556c13a60b12b864c78243dd950c98a8e95d243bd2154b18e1833cc2d7a77498aad8744aae9308010a8e82524128209d50f5e821741236) (ReplayFast.packedGroup 6 0x72b5862185b0c7d1216670aed972d618f62a1eb65acd524577226f905ad87d6c11b615730fb9833cc17161dab0e8d8ae7c3bd215e93d9a82c5c3d2e0c57052b8795c8e6b5bd10ecb5ecd62a3a34b73e9a98cd410ba4969046458cd610023af30a8e5f4d610022ee504a48e90a9a6b0c01055887474952a1e8905c487e2410920b1704db859dc3aee1777067b82bdc2b021d810f2e875742f6e09393fca879ccbfaa1d37058187584173209070a8385c1c2bb60bdb051d831ec2bce173b0f3382f1c611a1611056185f843eea0b7104b6831d2bfab0cb1358a87dcc15161d8b0ba582b2c11560beb0fad9fd542d1a7dd50f9b8311487b17dd5a36a8576c2d0e0cb1055885a4c3d260bad0ed6879c414a617f1256c824cc10ca08450f3c859e42b460ad30ff3828ec12f62780a36ac32c418f615e705d690b543ce20845256c8219285ab0cb1055885a4c3d260bad0ed6966543ce20a530e8a85fc412661d4705b882b4c3fb60a17300c5fd5610ee09ad22aa87cdc2f460cad0428855e42d0e1e870ac38576c17b60a3b063d8309c2bce0bbb0b139a55416621e4d0b6682a328aab0c4505249ce5410c96955855887a4c2f460cad0428855e43d0e098705ed87f6c17760a4705738285c16620893212a875947bf21eb3312ad406416e14255863285d14168a2b252fca53156196216930f9b8311410ca16c50b99878243aca0a530f3885b4c2ee20ac4bfcadc8a43ded5f95855887a4c18f617470be38579c16e21555056985f84148615f4b9cac5a4cdb2a0c6d2d0c8574c3c326120b6cac32c42d26086d06788294c2e320bc50f0c5665619620ab10b4987a4c135a0bad0ed6879c414a617f1049982dc415a615610a819806414ea33c50b0b52a56c1b2083f061f8295c16ee0b6f066f8577c2b3e64650ab2829943cca17d9061c8553c3b1e78990be79ac543ee60a8b3d8a8297cfe0a2eb72f82980a4cb9147159f8c8224af62b4c650ff19cc52d62b1d1b15cf8d2dae62b59e5175b8d2dc7eee164b0f258752c3ee6157305b985bcc3b1609cb04b98246c13e6086b3df2833742dca1e4904ea820041962169304d682eb43b5a1e71052985fc412667c150f4082b843f825128be0ac7a4c2f02616505698568cc02a15db059d884dc3e2228d10aa08778417420a10b00ac3004156209db063d82e0416e21de10ab08764479c60a10bdf2c20041962151d0b49821743fda0bad0ed6874a43ce20a53256c8560c16b23003057082af4cdf159e58600832c42d261e930ebe87d54573e091b0a8d8746c1636171b0ab982dcc3ee60cf30b798282c3a16164b0b95833ac10b6158b0fad823ac15e620e504d682eb43b5a1e71052982a8c2fe20933293285e042c920ae90f14824a4195e616505698568cc6ca09e30f898339c2bb609db184c8a0b2c6cb1d1d2ab28576c18f60aa73cec85c0c11b95565855887474102e1e330b8182374426e1ea70ec88a292c2cb0c0105588579c17ce1fe70aed87f6c14760b3b0bed825ec17020b710ef08558414215265840087a0473860ae1064682d44a2514c65851f82df4bf0954658bf082842c8cb08012122854f48c8a4d250ebe82df43eaa0b5515cf828fc1236151b0e8d85c6c2ae60b730fb985bcc3de617f30b258232c3c56172b04cd8562c3dd60a8b0fad82bcc866273a927148f684df0a63c10eaf95c943d025ca5065885a4c3d261fed05d6876b43ce2086105298300c16a23981049982b342f9e0ad30b318568c3e255ca58400832c42d261e930ec787584175a1dad0f388294c95b20b51049982194a2520ad304228770411064a39057455c962f025d25065882eb43b5a1e71063092b6410ca154504a485a442a815d25bc12832c2da4b0c4504325349610020cb12fc2943142dca62452c62938a47b4279c50b258792c12961d4b0ab982dcc3ee616f304b98222c1316176b05ad827cc3fe6160b05758226c2b3608ab043582754fb8a57c50f409ef142f02782584d682eb43ce217f1256c82194108a0c450be7960e4df8b0c0104ed99ba46dc557c5840087f0417825128bde2c20043d021dad050182eb42fba0c6105c685502fb8b08010a8e855243a921ddd1ce187a042d2a0c8cbce2c20043d2615e90ef48e3943c520c490ea4879242f9e1d8f0ea2875843f3208830569824cc128654c50f4082ca42a520caf0aa7828943fc21d650b6c88114188d54c58b4985dcc3ee61f5b1430563166a861de92734875248cd150c58a8e8217412361d1b0b8d938a42ae61f730b798f6842c961f5b0579857a43bd21e290624953e410021d8f0eb0905143e722c8f04a4832bc3d0209e30a948553c3fc208250b088da344b1941458be785a4c3d261d8f0eb0875143f3208833a425191614be7f05252299724be094a45af8282004b852151cb122d5e143d2542458f499ee14908a4f850e8e87a4ce7523da1046e83374cb924045051f521163d266f851ed097e14808b0a73043982b4abf0b6505051f5be163d264f8585be828fcaf0b0a7304398f68415a57b858e8e9bc14c90a60850e8e85a4c3d261d19354282df4573e0a3f0e8d87dcc3eb6433139d4823747b421fdd0b8187c4c15a616b30f59824cc2dc60a53065782514a7d2154f0ff08d534d0716a858e8e85a4c3d2634b70fb987d6ce7523da1046e85c0ce90b0ad304998a182c90b1d1d052f9cea411ba0cdd19cf9fc14cb920a3eb042c763c3e064ba8bf82c2df4be0b339f051f5bc163a3a7105051f82df4ca0a65c9066e980a48cb208dd0ef48e3943b1e0aa7062485f3c3ac21d450aed8241c3f316505940d8746465866bb913cd8c30c41a571058558874743fc6723921988f684e75208dd066e9d6e49ef217cf05d1938a4bef21d8f1a5b87dcc15161d8b0595822ac3eb654f9341c8576c13b60c7b05439dba42e7608bb05ed820ec3d0e1e473d7c8592c3a9615730b79825cc2b960c2b0435854e4c3f27df90eb282de43cf21d9112b65f7e615620c6505a285d1416e217e13df48794413a215d106578757c2e521f630afc587e61002))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e731cd05d9762bbe1fdf0f39824e4a6d17a5db4268559414ca1e65282e5c9762aaa15f4a92ec2d847ac9625d8f758296c11c60accae2ec31a412096c5d855887a4c18f615e73c2e9cfa416e1785d8f498579c122e0ad30b718b44aa0bb1e93049c85f641872083f052b830dc16ee1d6f040f8337c13be0a3f0be7832bc2a9e1d8f39368594c2da615a33ff682e843cc2156106089ea74ad3a09d1334e854c417760bdb0f7d87a1c182e0b79061485c0c135a1e32ab4ed6074cd3b085105d68297af53b0ab10bf69e87410a20a5f338e8a344ebda0b710ee887cc418f60a7b0b968576c17b608170fe38229c14ce0bed378e826d42dea09f504aa82d0ade3b1e332ab2856d412aa16f4b38ec32c42a3a1d1d0bf8827443ce2088b0545855cc3ee61ef3046585dcc3a364e1d0aed82cec3b7608173396830ec147609a704d6878cc17fa1703054c9dcb411b94e1d86008276c3c760b810b60925b2f43b0c010658960742fe209d10f38854c411161dbb0ab98576c2bd609db0f1d82e042d82496d06365607618020ab13af682dc42a62167b0ee88b442ffdb1d1d37b6833843bc217e11468913b4ebda15310f2885f443abe54ed04d6937b4c02a15db2ab283174426d4ded8bc0917b2ebdb0ab10edd9f3b4177545ed855893ab42ae609ad0bf98232c10c256ed23c682dc418f615db0b438271c95d956ed85bd85dec3fb6083b04c38771c95db0b7918c2829d418920bfd054c5f3b62bb60bdb063d875ec8f1a0b70aa76c32c4851a1692a276c2ac42ee20b71063d8576c3b7616870673854c412f21ff90f895bdb618020ab1050882cec2e761f3b0aed82f6c3fb609db0f1d831ec3af617bb23c682dc42fe209d10a9885e4410a20b81052f85b04175a496d8658879c47202088b0545859243dca15730fb98592c3b561d1b15cf827543dd217150f1482c82e4db0ab10f499dab42bb609db063d823ec154e1da70af38245c15a609330b7197eb4ae5a0b710ab087644142271ad0b9d57eb618020ab10e8e833843bc217e106089293451a20b8105b885dc4b35a1e5134d685cec3e760bdb0fed87a1c2b8e1fa70b73911349c9959ada4d6854c2d35b61ad24d6c2eece35b0bdb0ebd8f592c35b16931a4c96334195a7a8d052f53ab6e51a0cb0bb56c32c415620b3b0edd855ec2d0e09c70bd38339cb69a5c2d0ab98782c1116098b0b758246cbe5a0ce10ef085f8451a20b710a9885dc43ca217d10f388bc3c3abd5f2da7968798414214f2dba9699732ee5b153d187455cb613a247e8b396c200418020b81050885b043ba20ba10f40854c42c921f110428855043dca0a5eba96c30042a3a1d1d0f498598c2dc609e30af182b4c3abe1de705f39859417b61fdb0bf88274419f617db0f5382224170208dd05b685b0419ba08d1042e82a5415995c2d8600874743d2608cb04cd997342dc609e3056982f9c3fb617db0f538237419ba0ba32ee68284417421e6130b282e042fe209d10b60854c410a20a5f05d6876b472020c0313745773618021de10bf082e0451a23698b2e6c2ac43d2646cd05698779c17b60b872766877842fc20c1105b88a3447ac94ecd850887984c2ca09d12e2651b36156254cd0ab08304416e209d10ef68222419f60afb05ed87f6c3bb61787292655336156278cd2a3282dc2f19b1d911eb256336196217810508854c419c21e510be88757c11da1e711c808322c2a52169505b9877cc18415b4d8600874743d260a7b0b3d825ec17b61fdb051d82e1c174e15170bed87a9c3fce0ad30b7191134a49a0a110ef085f84170228d10a98929349c9b0875048a88cbc11ba17f904a1831f411ea15b2a526c7dd42eea15b2a926c30043cc20b810ee8971362c0a15310fdc87c4ae89b080b0b65991363dc20b58a226c747419061fdd0f895a1363d265c8d051f85f3c195e3da12ec690114df1b658d0ba287594184a58392dc651e362ac21d911d0e56e3615620c7b3b7482dc42e7615610ec8825b461915d8d86238791c2bb6083b045d9dba2cb1b0ab10f4982b4c144a68390aed831ecedd208bb041d8791c3aca0b4505b885f8413a27be8b346c79841221468d8bf087842f51b2c290ed68242479320a52b946c222c1316628d8484879c2851b1f6d04768c822b91b4c8d2de85b236168a0b70a646c79ccfa11748d840085474d2ea0b650bb287e74132e1ed70adb87abc135e0bef0bf787fbc103e0c1f050f8227413de09392ffa92c34d61b23a1233a52c36151e48f535fa9343416fa161f0f398fa24543d4d0d84ea876ac2f56086b0ab987dcc2de6088b0b6582d6c11561d4b1aa4877a42bd21e2911d0832c4156216932606858442ac20b710bf8879c43c8a08650b628c134149e6c0d85e28d7c2981b0cb10558833843fc217e1052782dc42ee21e710ee28219416321d590f419b5a2bfeb0bfd058182a3cf1ea0ce10ff085f84149e5df535fac31ec12f615db051d8599c3fce34011577577d615620b710bb8923d4f3ea0b7d3e4c8587af3eb0cb10b49827543b5617ab0fd5821ac2ae61f73067985bcc111616cb05ad822ac2ab61d4b0f388d5243bd21dc504328251416320a530eac824cc2a6674990e898587c3ce672b4bc7ad65d481ea1611247ac2cec2bb615e71a009fda281eb0ab105d08558416e217f106589f2642c3e1fb305be8cb9c13aa1dab05d587eac2ae60b7306798222c19960c5b0aad879c473020b13043685a8ab2eb3bb5063d5a5d6f0ea08fd0abb825bc13be1ddf0f4f824e4dceb23a125da539d63b9e33f930908f04c3bd146758581875849f821fe10bf08abbc156216670f338576c17b60c7b06038541c16e215190fa285e62f0eb0cb10b4998ed42ce216850f42826142b0a1697056b82adc3d6e1e6f0eb785dbc3ede15b10ec992204175d4bb5bfb48fa249ed22a1eb1dada6d43aae16d7041b830dc2c6e15d7049c996d647425bd0a2dac2c0c3ac23e6d05615a6d69a6a1db3045287a94ad6a167705378237c19be16df2de885a7aad6b28ef365a8270c19ee08ef05ef9c0c4107d) (ReplayFast.packedGroup 6 0xb770eb78207c19be159f0ec78553c3ac21fe10b0882cec2e7608bb0aed82f6c107609db063d823ec13f61f070be382a9c2bce09170ebd8541c2a8e15c7060b8791cd4c658e30632858943c4a0b710569825b411061e33053a82fc43f320a4d3c71c3304cf8158e3860082ac43a3a1e9321b18750c2a860ad3046e8231411061f990be4858f43c7a0b810f19821d412da0b7505b887b4411114363a4b185b62fac70c01055887a4c3e8a08c505b882b4cf7d21ded380c8248459c949638eb282ac43a3a1e930fa28231416e20ad33df4877b4ae5a1ed10ad9857d42f7a1668b531c74743d26166504b29868c147e0b7d29d185b643c5245a306579fe8c13d20c490fcc8220c3e060ad3046e82acc10fa15f4bfd1c5a4c2c96154b0ab9833cc16b6155b05898744c2ac60b6305298788c638553a38e8e87a4c1966154305698237411060bd30fcc878f414e945a38600874743f52086905c0823743e063d5cb0d1d01143d2541a3b85182e7c2f1e0b4f0eb082c0c3fc21e430b08832ec14761d67066152a8e18f60b70b951c74843de952a38a8e85a4c16261d1305918548c2ac60b631e0b5528e2a3a088b0545855cc3ee6165b0e8d9f1f2e14760a33f9187c3ac1476b0d0b279fc8e4dea3da10f218d0042d857723847e855dc12de09df0eef87a7c131e1e4f0eb0919d43fc2166504b28f1342c216d23b19e82a243f4a1f250b5285694d44669c32891825bcfc4609dea891d788c3d2e0a573f11c24e4e8455e23ab119d08c12720c3f39615588e2d0a16d70b5b829bce506653cb511c20042a3a1e89058b8755c3d6e15b70b3b855dc19ee50bcba11c5474d38672c304e18795c2c6e08f70fb78287c2dbe1ddf061f82e7c5da24e29044582a2c2ae61f730b25876ac2ee61d1b358a8ae7c2f1e1de90af48758416060c49319a878a43f32085d04b285ca43a524068b4e1c23f418ae083704bb879bc3fde08df05ef9d9745da20b7d044582a2c2ae61f730b258746cd90626a4b961d9d0cb1860939061c820fc14ae0c3705bb875bc103e0cdf04ef922f43b1d58c3840085474ee864e5d041f8295c186e0b770eb78207c19be50bcbba1c277cf9321e9eb3a1d5a0c12726e8305be9650cfa865e832d3e9b90cd61a1e9ebea1d550c8a8626f51ed08d00499055543b7219ce0cb4f945438f4f96e0ca0f959438ecb9cea44dea3da12ec68d0048cfa467537c69320adc87151d0b499fe0c2c961e4b0aa5855cc16e60cf304458332c2b36155b38c182c4ce70648032c219360c5da21d931efe82774180558438b4f9cea44dea3da12ec68d004df1a467cbfc1c77a42bd264fd38c19ce0c90064d830b4f8aa14b7073da12ec68d004df1973838aeb9d1f44dea3da12ec68d004df1a5302a6c1d200c5da20baf04478f684bb1a0a491a009be34119d7183af419fa0c5da26b0d05d75fa0ed61a169eaf41dac342bad6e838bcf9f4248cea6cbcab41c295c186e0b770eb78337c13be0a3f3941cbb4416fa088b0ab98592c3bd26c83b27e857a2990708010a8e85a4cd97a0b7d23be94c0c2b3a1d9d067e85bf410a60c530feb8263c3e5e2ed1044582a2c2ae61f730b258232c2ee615e922808f192a607080106588547490060a810b408744416221fb10438830dc146e1e010bab8335c84061de90af487924125217290fab821743c86091b0e8d82b0c2ae61f7305fe85fcc1196174b04308b3a28407164b0f25855cc16e60b4b061587fcc13f22d9904308558c3c323bb6a401c20042a3a5a7d3d7e8592c3c96154b0ea5855cc16e60cf30b798222c13561ff306658556c10d674fd05898744cc3fa2ed10b9787a3c16c6176318e1879249b9209dd04ea82a64172a51fd850082182c3fb0cb10a8e85a4c2b0a088f051782d8c63861e4904ee87c62f5fb1de90af4993f4e9fa5cfd176885dbc111e2f370517573f615be172f179b87a3ae9fb1eaf05f78bb42c9fb08010a8e8222c151615730fb9876ac2cb61d1b1d9682c4c3a261ddd0b5e8217416ca176504ea51df610020cb10a8e8220419021ea10ad0831c414e20857052b8595c3e2e0a97273e877a42bd21e49049485ca410ba0897048d8790c2ae60ac3046582ff445ed4e7d8aa58eedc19e615633ba4519f6ab7a218937de569f61002151d0ac482adc14ee2f2511d28bb42f8fb0b130e8982c8c16c6085cba3ec200419621511058885d5c11ae0a490ef48e6e41371507d8a8e85a4c19fa16fd273a8263adf7b083f052b830dc16ee1d6f040f8337c13be0a3f0be7832bc5da20b7d1a0a8222c129215730b25877a2eb7b1d29042e556f62a3a73a9137a8f684bb1a6f8d10c4820fc14ae0c3705bb875bc103e0cdf04ef828fc2f9e2ed105be8222c151615730fb98592c2cb61d1b0af48e394e9915cbd8fba87842d97b1f8f0b1f85bdc3dbe09570b0f82bbc2fbe1e37245edac5458022ed0a85ecbb4411160a8b0b45855cc3ee60cf30b25876ac2ee61d1b15cf877a42bd26335042e925a47485633dba4682c94194a1d050642822142e0a493d329ec26dc16de16ef0f39824e48dd1493d86008747495ba0b890bc4821243aee1777057b85edc3dee1f37065b879cc127277dd0ec8990f4cbba1d6506238291c2bb60bdb362e87a1c2b461e78b21ec2ac43d260c6506128289416e20c7b04bd8576c147616870ff3879e49fbb15a305695df7615621e9336ee83194184a0a250b3c85a1c130e15db0fed831ec2bce0a17312a5b776cbba1d650b3c8a7a4148d65dd855887a4c2e8a0b4520ee82814180a16e304e88929283bb0ab10f4982e1c2f0e0bdb0fed829ec3bce0afb3d6ec2dc415a617e12b9652b763a3a1e933b2e905743f8608230511859742aba0c3f05cf878fc105e16af0f39824e48662089328ae9b574ceba17910f30886f418ca1d4535d49d572cebb0ab121ae87644126261e9059d8576c18f61d871c8650d76437a15790ea2830a2dabb16fb2b1487beaeabb0c0104c08798412220b3b0aed827ec3b0e0a690502545762d0e56290f4350576f4ba179f0acf824e49cbb)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15612b498d894e8a609f10b36826042a6208b10f3485f442d59562b8581828648c66178f3e79912cc12361d1b0ab987dcc2e560a8b34f9570ae18020ab10b5a83304ad26745305c082dc412420888b415c7a2412ee664ab815c7a4c805645cb0569500ae3a3a1e930bae87bf413fa6493066155f2e18020ab10bda821d46ffa15610f3082dc4170235ad04268fdc2fb977f9333a55772e3c222f4915265372e2a620bf904bc5572e10a21530b2e5da32c8b9715e72d658576c16762f48a4e5c2ac42cce1d670aed828ec18f60cbb3765cbd2416e14ecb8400854742ee61d1b0f4082d2410b95acb85588579c3fce15db051d82cec12f62a4d0f085732e2d26165b3c1998b4c2ae60bc505ad8d7c2f1970c0b0f6599132d1973cef0f495232e77de6f4b0aed82cec2cce301f15628e322de970c7b0af38c07c5cda38c8b3a5db92c161e6e75040756d2e44aa15e6b5a5c25b416e14b4b8a8e85a4c11160a8b0f45855cc3ee616f30b2d8746c19b61d1305899e52e2a466a8aaca5df264bb1a3da10b878d0043e0a0b0504fb9be342bed6e4ba0d99292ccc95764b84a28791418d9664bb9d49924c57ea15e71b469564a94971d1d0f498270c3f86082306118288c3cae1637047b87dbc143e16df0eef859742aba1e530ea982e7c2f1e6493219894e2cfb166d8b0f1f82c143e0a16af27f9820bab7170ab10eb285814168a2640a9c5c76cc3f661f130f1f5f62e9b161e3f36c5c79cc3e254d8babf985b1418ca16652b0599d4cc3664839059d85cec117615db05ed820ec18f60c070f838211c3c4e1e870f2382464143a528ab545c2c8c95170a530f3182172a5170c0105589f42c2d5e470b0417879e43d920b810b6087784ce160b4f0a929214c13b217f104b88f7e4c6a61e290e9085b0c3d9a1e83206959c2e135236fca385c3114a546095b0fb9822ac10ca09d905a78790c2d857d0b855885474184a082505b882d3c2ee209d91c24820bc188a7833210c821943a260b130b958548c164615733ba982172ac170cb10b49912cc2d86091b0a8d8746c3d061e430ab982dcc3ee60b4f0b9585b6c15161f5b04ec8bb4410ca09450f228311414a61e71041785bb43e6615630b5793fcecea661b31c2455fce2d2672f322598246c3a3615730fb985cac15161f5b1768967cc108a09650b618790c169e09d9210c9b03410c959f3a41c9a7ce15620b3b0b9d8576c17b60c7b0ec39b74c3d0e0b4f04ec938cc16e21771210c83114105e1d9110de5cbcea366567333a9986ccf9e70c010558920e41676173b045d8576c17b6083b063d823ec13f61d870ba385f1cdba61d7b0f7d8791c169e1d6504ec85d0c7d6279730417858a4188a09810f3087d04dae60b710bf09a74adae7177105f898b4c2cda0b130b918797af2e70c010f648e1244c5e0b810b57877843d8a1ef50f5a9bf14196217f12119559ce108a0965223982d143d920879060082ac4c366483905c082cec3e7615db0fed831ec2f7635ad05b8511ce105e61b3241c82cec2e7608bb0aed82f6c10761d8736e987e1c144e1e4705a782b1413b2177129d998b4c140a52a30b5754ece18020ab1041782b142ee235f90f7898b4ca5460b130b5785c8c3b521e5f05c0878542a9951b3b3a982862c367583904ed506ce3a3a1e933ec98270c10460a230f2b858dc11ee1f6f050f85b7c3bbe165d0aae82e7c2f1e64930f61876cc2cca09650f399a2cc3c7d44b38a8e825f414fa085cb459c2ac42a3a6753241c82cec2e7615db05ed8276c18f608fb04fd8761c3df61e870aa38571c14326dd305a782764c466097d053e8217412361d1b0ab987dcc2e560a8b1768918cc9c660b710bb885584e8a642190f6483114105d4e33865885fc494661e450f38518ce160a1f050b578e124105d4a33843287b145b5a16aeb119dc0cc18314233a21985d7c2ec61d130b2d9e0cc2ae61e451cfc510ce3fa22c90bc19c256cc5a61f7305448d8a2e0671e29066187a0cafa615613a299ef4c3d921f05041755f4e15620b710bf094f4af7a715613a2987b24105e0c4520e954f4e15620b710bf89934c5b5a1e68b6e9c790c3fc2254cbae9c7b14a54654a304ad8bb443ee63628b4e9c2ac43cd21605041882c24e4b941d3860085dc42ac2334d05a798b4c162652a30b9185abc3cbe1da90b3682e043c2a0a74b169c32c42cb6095b0ab987dcc111608ab17688b842c9a70c010b60876a4124216af044487b14160a15ed2069dd1342ebe15730bb18596c3a2577538f3182d6c5f1167538efd85fec2bb61fdb04ed92d4e18f673538f9d8a87aa6a70cc10b1458d4e18020cb1055885b143c220b3b0f9d822ec2bb61fdb041d8276c3c760c7b0bdd8791c16e217f11efc830942d5e0b05362982e0416421e550baf85d8c3a26165b04ad855cc3ee6088b04558bb446acd6c5386009314e3e821530ba29c2ac42c5221bd04f883144cf823624b429c758c3a254853855887a4c13661f090a925014e12fa52a2bfc9c7474a7260b03048182e7cc92673a9046e889b42cca09651a008f134ab255393b8c987584173e7d93b2499264c2bb60b3b152c9564e17ce1fe70fed828ec2fb6097b150f5264e2bce2a58b8c9d924cfd260b9f3b8987b0afd271ec304b289494629a28e32b49c276c180e1519180f8aa342f316a93b6498276c2fb615db0fed82cec120e16071c365b24e18020b8105648bab4143164938b338759c2bb60a3b04ed8d87a91270aa70f538269c2bb61fdb051d82cec2cf60c3b180f5dc4e2cca09651bb159c4e12d26d230f6c85e94134a1dd90aec9dc8c9c26751326899944c191e4c12a689c2dbc9825751384a78313cafc565138f219304cf2270ab10f4987614170a1f850bd7875843fc20b03056c9b04c2f314e13860087474171217890fc485ddc2f6e1d37059b875843fc20b030f2182e6419b26c1390228241a98271d1d0f4995f8c13fa1dfd0aef8267c129e158f0eb087f848b6a16110b3282cec2bb61f07056c5df8e3fc23afcabf1c300415621e9320d1820fc187e) (ReplayFast.packedGroup 6 0x16930ab28799418721d8f3d8d87dcc15160acb0fad826b42f5a1fad0ad687cd42e6a0a530f388297c730209330bf885f3c115a5e87050a829442c6a1f4704638576c17b60c7b0ebd8d0245bc95e8786009aa1c1702768784ed830ec2bb60a3b0fa38269c70d16a878e8e87a4c10aa1de1051a87d1c118e15db05ed87b1c2f8e0c670af387e9c182e1535056987bd475d20b43062e82a0a810f093933255fc1e115a670704885bc1e6a1a3f953b83cc17c162557079162828d2ce0f0b3b0f9d8576c3fb609db15fb52c1e100216933cdd828042f020ca10620829043f025f7b25fd8c17c2cfa1f69048d8546c3a36157305b987dcc2cb60c0b0f6585e6c2e961f5b0a8985864a40e1ee10ee285eb412b2153305295481e3cb25f3b0aac5081e1802156f05b7833bc3b5e086f049c822b495f61f4706638576c3fb609db0f9d8f90417014007bafd830fc2bbe1d8f052f830e4e75208ad1c34973ecb7f70cc735fdc7f6c3e754bfb85898596c3cb6350d0ab982dcc1236089b3e9d9d4eaebf76efb0f2f8317c2d1e09392e7d82cec197615db051d8276c2bce1d671a009e3a2ddf708ad049c9cea485f6178f0ac78c03c95f62e9115fa52bee18020a35123482154500142fb84569e3ecb9f709110f08825843bc217e1327dc300468220ab0bc7dc300416761f3b0aed87f6c13b60cc7051a8215417015f7b8e8c96dec60be753b058987ff43cb63ee50bee56dee2d26091b0a8d8746c7f2a157305b987dcc3bea08cb0b2d87b2c3eb60b130a8987da42b5a17ad157485cd414a639810ab1854cc12c60b590670996eca4f60b6f058f8757c14be08ad253dc5e54450a0a34a93dd11ec3b5e0ccf0b17831bc10de08ad173482144708223c4a23dd7eec3a3e1f1f0f0f8247c127273a90a9689bd460222bf4afddc24e43a3a1e930f0882cec2e760cbb0aed82f6c14760aa70af387bec3ace21f515fa8288c2cba082f0f2f830a4e97565bb84db9bcec2eed79bb84009baec60be0b130b2d8d4342ae6097304458262ca5756ebb84008546c3a36171b1fca82dcc3ee616f30ac582a2c15e652bb8f40827043d820cb10ff687eb455d2628cba5dc22b410a208b105dd85eec17b61fdb0a9d87a1c3e761679048882d1411c15f3b85e282e0ade77080105008328418820a410edb974ec60be753b05898796c6a1a0b73044d9f4ee2e6a17dcae9dc56b410ee08ad249d5d4ee2a3a305f042e82c4c3a52155b1bd685ba292771693048d8546c3a36157305b987dcc2cb61f5b05898544c3ed2675b0b4982f142ac609630a99832dc18ee78cb0be88b9a42fe222c4a61dd8e6cc876543b8ffa9b282c8771db73f2d8c17c2cfa157d048d8546c3a360b1b0b8d8fe546386157305b987dcc19e616f30f7985cac10b6165b0f65856ac2e960a6b0fad82f2c15e60935049c95a6c166e093f055f85afc3d7e09bf0adf9f36c3ad256db0bd685a4c14a60bc5043285ae48ab556db8b498544c2f5a0a5305e2854cc10ca0959058c85862c5b708b1216dcc41c2cf17cdb840085a4c2a7e0ae905df854a412521fbf0f40876543a720c7f0e9f859fc12fe555b0a89856b410ee475b063b95d6e12c6675b8bd68294a8eb717950f168b9a4167e08bf0fa3875fc3dfe15db057f87b1c11fe15350bbf85cfaaab7795b0bd69156e2b5a16a2bcadc5a4c2a460a5305e2821943d721f35059a85502fcb73637043b9616c1272569b059b822b484b60b130b1182c8c3e6e085104588c41c2af1425b84008596c2ab615730679825cc2a961de90af487524743d585baa64877a42bd2405b059b87f64ad35405b8400854743a521529042e8246c2e3615730b798216c2cb60af3058987a0412922434b1cdc54745da2088b0545824e42ae61f730b258596c3a36569b13528c17c166e0b130af487774eb79419bbb8d85edafd371f211cb657a6e3db21dd90aec9384aed370b372b4dc7f84c15236fca34dc576c3fb60c7b0f9d9772a9537151d0b498246c16b64a8aa14dc596c12b615730fb98222c16b61d6b0b0d82034d4a1789b84b985dcc2ae61f730b95857ac2cb61f5b05898744c3c461d2335145dc6e1272531aab8dc259468023dad0ecc5ec6e3a36305f1a5b5ac6e2cca3401149282362a63745cb3e8d8d004d1957d1b8eb39272cda370a3b0bf089082ea3745cb241c8d00419760a3b0eb3887d2d2370c010e8e87a4ce0561f5d04e187f0c10460a230fa9823dc143e1ddf0b2e855743c7e6493241c986cccea60b3b0b9d87cec2bb60bdb0fed831ec11f609fb06038761c2f8e1f270ebd87bec2a0e1e870aa38571c164e17bb06638249cb0d67e6b060c828648c661e29062496bac4a4a0cc319e482d3c2a321e83066088eb4170216290bc785b043b5221bd04ec85abc3d8a0ab10ec882dc42fe2744d3c65855cc16e6172b06458bb449c655aeb860082ac42a3a17ed05fe85d0c1606178f36e982d3c13b2616b05c0879a42f021e610f6487d0419821605041787ed4106a0c450bca85d7c92d60b7105f685dc4dae6166d04fa98b4c3cbe0ce10b918544c167a09632ab5855cc2fe608cb2728555ae1962088b0b6582e6c3ce20b831541525ae156217e10584827d2c2d70c010ef09ca8afcd71f1f050c909ac160646330bc79f3cc8966091b0e8d855cc3ee6172b05458bb44b3e5426b860095f2c198267c105c08fdc43f1a0c4d15d6886f42c51586b860082ac42fda66ab054485a942b4a0ba517688222c151615730fb985fcc11961d1b2cd587c7c89664b4b0417886f43cf21ec90ec88214417020b710ef087b44886616ad0f98566ae18020c19050c9e2ac18920bfd058182ad42f1e0835054c821546c5e0860b355c30041562472b060c82864f15615b5058182ad43d6a6dd3041a8215417021e690fa08581417e22640bc55c30044a4a0cc30a8c875d43eea0b751776820d4196a0cc105c0858a412420889177151cae3e3e562b359556cae13b20864b595c2ac418320a1912928330c3eea0b752e15914ac16e208890f68827443cd1452b860082ac42fda))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab0ab9bc77d4543d67378efa85fd43fea60d8ad9bc30e4d46d6b379b3c87a4a966f17f536915ccde4c2a0c92a99bc339c15ce16e70aed82f6c3fb609db063d87e9c3e7609673c9bc7b0cc5ce1e1104889c8dc2d05513785538269c2bb60a3b061d8c83adc6f29ad0f61538de19263c4f0549558de113e66378f869992a8c6f1e930f838579c9b4d6a37848887844e46f0c0105588598412c2314105c0570de3e1a2018b61bc5e8c15254c378591856e2e86f15130b6e8744ac86f32f70589510de2a3a091b27b39a0de2ed6088d1e305c0de2a3a169304b18758cffaf0a530f1182172dfaf151d3ca585a4aefaf1d650f4982de42cf21fa3137e85ce2d7af17e50fea87d1c198e15db0fed9d4c2fbaf16931a7882472dbaf34010af382f9c2bb61fdb0efd87a9c6bdd59d785f197172d3af27451db8822c4620e0c010e8e8315414aa08dd05c08218c6d3156d78bdd99b5e3fb67352a36bd9c4c121e7dcaad6bc30043df615070bcc8766416820a28a16bc224cf9af087b051d8279ad9af1e930af38a814a23154d7855882e4416e20c250eb28591c3fb639acb86bc74743d261fc3041182e7c3c7e175f0f3990cc42e5a0892b3abc20042a3a08a50f528d524577226f905ad87d6c11b615730fb9833cc17161dab0e8d9ac54e94e2b9f0ef4857a4f66a161d28abd795c12821d49203087b52bcaf08010a8e87a041192082105ee87b528caf1f1f23335e95e3b7617bb352bc576c3fb609db063d87cecdfcd425790ea92a6c5c055c57865887b1455020929043282914515a3444bc2bc54743bd215e90aa49d6f2e0af0ab10eb287d1416e208113eb185b62df2f151d0f6e8c27cacce0ae8b3cbc32c415620c7b05b885fc43f5a1e70b9cbc2144fb2e35ef129b8276afb2f1ffb041d87eec11614d978ed585eacab2f15730fb98586cd92d7997964685754192a4c16a4cbc246c3a3651978ab987dcc18360a8b0fad91e02dd2f151d37a09d59cd582091d1cea855cc3b565cc0b54bc5ea47d614a978f629d74c10ca5601225950a5e3c3e152d048f5725e16e61eeab64bc5fd4ffcd4c97849c9225ae92f096305295525e3c5a2628b24bc5fd4ce2544978b4982c4c3a26092318225225efd4e70978b328259468023c4d05f387f9c3fb60a3b0bed825ecc5cd67178a8e85a4c12e617730579855cc3ee616f30b2d87d6c2e36305f05898744c3a46092325455945e3a46085ca28bc25cc11e626f90ab9833cc2c9617cb163282f2c5b497e178600828d42c6a0a5510e45d85e115a2068ab0bc2c0c2f3209070a838576c17b609db055382fec7f9162178efd9e39c2ff57c178b918544ab82f305f25a55b05e165a2768a60bc20042a3a1e81042e912cccf017817849c85ddab02f339f052f9405c84ce1d5ea80bcdf44f8a16017850c8d7dc18317fe7844582d6c8f016fe78a868a87a9fcf3cad0f3c5df9e3b0e0b870aed82f6c3bf61ddb1c245af9e3d26092d12f05cf9e1002151d28f39a79c3baa15d50fb982a542d2a17730e8d9da028bcf091d0ed682eb4a9d969e785458586c9b2171e7ba7382a4aa3cf1dab0bd5855cc3ee6088b2dc85bb9e123a0ced3e735db9e2ee62c013b2859b9e1002151d0eea857543dca16e50f4087a5410b962e78b868c07a85cf0ba9046e5f39e15da2c28ae73c32c4111638a114fc5d39e3dce083b0ffd8286289cf1eb30eb25e39e2bb61fdb0af38259cd19570e78ab987dcc11160b5b0b0d91e02becf08a10b9087a029ecf173d042e5dd9e2c96094b0ab987dcc11160b5b0b0d9030296cf1dfb060c5cd9e2d260a5306768c00a86cf324d042e5f59e16461523254d5b59e100609450f8c5d59e12e617730ab987dcc18360a8b0fad9030292cf0ab10eb287d143a8a0b7104e889512bccf44b305895b99eec960864a733c258417e176678eb18b7d2accf0c590f0c5999e2f763f04a333c5434810d7a678a8e877a42bd22c8f0aa494e9aa4cf1e43046c5899e2e5a3f04a133c5cb4a8cd7c67aa338247c2b9a4c6799cf8787ae8cf3bc50b735519ea0ce1dbb043d8576c14760aa70af38279c72a1506790b487cc417a2379118a88e542df4f0aa70f538269c2bb61fdb051d876ec2cf60c3b1f8252e9e2bc673a78be885812a74f0af30b9485bcc2e36085caed3c74142e0a1f4ea6d3cd4dc15a575a78b829d29aab4f0c010e8e83064143215a904d48f522934f0a93064987ef4785161a78a869992a834f170d3f53d224c91955ea7a753856b48e694ea7ac2882e5aed4f1d1d0efd85e9c5df146a78516854743fea543b37a085e94573e3dcd35608217419ca20acb653c772c10563178ba53c20042a3a2b9f1c72877a4499615e8b453c7e84b43148a78e8e8286443e22cf8b053c7c34116220d9184057c9e1002151d0b498591417720a530aa48252410ba1e810e948560ccba153278bd182a4c73d21578be93dbc1c3bea1ff505fa92c1c2b5a7a470fb982a2c2e960acb04e587e6c3eb64e47182f859f42afa091b0a8d82c6c2e3631c30ab982dcc19e616f30b2d856ac179608eb05798544c111a0c010e8e9209c171217890fc4821243aee4c3b0bbb5209e978e156f05b7833bc3b5e086f049c82004840e7f070bc0859843d020c8f0a949d31c15d14bc7a0a3824e4fb8e40873249887d2fb8f08010658874743d261fc306118288c3e3e1e5f065f87cfc3ffe17ff05ff877fc2bfe09ff306385e04142a1e810a9482ba4e98e16190bc79481c2cc20ae10488879c42e7608ad0fc885dc417b63228ba63c32c42d2617ad0fd68294c3ce242190a9982b8416321558b063c5a4c127e0abf0b5f87afc137e15bf0edf85efc10fe61470bc785eb43e6a173505298e60412c615390baf856543a7e1e2d0bca829fc117e0b3f0f3f85bfc2afe0cff0fbf82dfac28f1d193afd5051e187e15df058f9a91c14bd4e4785899096ca9921de9202d857a2f48f1d1b04ad9dc1ad48f704706009511c115a67073b4382e04543e0855063d8bfe414695447850a822b4ce0e16350fa38576c13b65cb4b823c32c41562) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b1f048e5f27e8a3e6f1f2c4f830fc16de15df051f9f47c6d720a5eac4fc79cc2dde1fdf0f1f9547cee3e095f0ee68f6643ebd6f1f8bbb879cc3ded771faa1d91c7cdccd671f8ae8993ea8e3f543b358f96c7e3bea47eeb58fc32c42d26759123c0824742e6670c8be8fc5f34a876159f0b0691fbcd4a1551f8be699cdcd4a1451fbf0f87bdcb23f4acf051f5a47e2d0e1e870aed82f6c13b60c7b1ef15f87edcde661f0be782f3c3e6e082f23335987e19621d1d0b4987a4cf7de16c506328299410ca7eef0f22825143ce20a530b769c07c3eba0a23061f9fa3c7bd217cd0f2f5c07e18021d1d3b77821242eee3de9043b85f34a876150d048e91fbe2fea7874bdf7c32c43a3a1e932977933bc2fe21e710f2282194fdde4eef0fae87f0c187e7e8f0549877342f9a09e70baf8797c147615d104288b27afddf1d1d0f4985d74f6dd4eefab779dbbec34e700eab77c30043a3a16930bc482124c75e0cb70ae28d7c2a5df6cef3e779e05cb9dd7cef849c8577ab9df093938075b3be12720c3ea677c2ac43a3a1e93287787f0c15260ce73a338576c168a4aa2a877c30043a3a576f05c4821243aee1d813557991baaedf1d1d0f4990dbcf6df1efd04fe8577cfd1e08c30be694d3c12cd436fa8b787594168a0ab105b8831ec2cf6097b0aed87f6c14760ce70f5387f9c5a9d516f86238591c2bb61fdb0b739833adcdf09b705b788964c31d566f860087474fc9e6acf05c485e243f12084904db875dc15ee15810f9b87bdc3b6e1e73055690abac8df1e9325d7831ec14f6097b0aed82f6c14761dbb06238339c2b761fe70eb28324c15262e850569831e42dc60c31059852ebe15620b7105a2916bac75f09d132d78761c2bb61dbb06238339ca55e0b30b2d7c2744180945af855887a4c16e21d910b3c85a1c3d0e15db05ed826ec2bce0bbb05738ba1416620c930549830c42b462a78b557c5d142b467467054954abe3aca0c79054950abe12721f0d2a17982bce15e64af2e179fcbac95f0ab10b84874243c221f31106c87ceae15f7b2f23979fcbac15f1d9105a298b6afe5f0ab105b8831ec2bb6093b059d823841221472fb717970baf65f17f13f17832dcba5e1ec5059b82f843c222e8d0fac574beec5e1e4515dc821945e6e172b0f95855cc16e60b4b0ae5830ac12360ccb0a9c9db3afc5f09d11e2287cc2dc5f2f4905a28f132ec5f0cb10f49879c4111615730b9582194108a21e93a3396d2c12664fdd0549570be156249cb05b89b73c3d85542f8658822943d4a354915dc82d6c2eb61f5b046d8336c2ae60b730fb9833cc2de608cb05158772c3a3634b70fa587a2c2a7276cf065b97b3c3ce217f13ce79273adb9f0c7b0aed82cec3e8e091122e7c2ed42c6979cf8632990f43b2262daa4e7c2ac4cbba6ddd0eb28764463ee0c46af67d3b3c3f5a17b6a767deb3cb59d76cf91cf887dc75061e19184f5eb3e10a22aecad67c2eb410ed6acfb16792b3e2dde1fdf0f1f9199ac59f1e73055887a4cd19e1d8505c2855bc19de1daf05569e33e3e1a768eac67c578cf6ed68cfb7a79233e3a3e4656b867c2d44121150cf85b082fc2c19f0aa70af38b53afe9f1e1f0ae68247ade9f0aad39a79f53c829d574f8edd821ec2bb60a3b05538579c13ce2d4eb9a7c7834f16d534f8fed8317c2dce6c36bea7c300415621d1d0f4987f0c105e0a9306738279c2bb60a3b04ed831ec10f65f8eb0a7d3e3c3e61414f8f86931dafc9f0c3f0bbb82dbc2bbe17cf051f82c7c155a544f2d27c3004156261a30af382f9c3fce15db0fed828ec3b7617db04bd97e3aa89f090d2c405913e18020ab1055387a9c134e15db0fed828ec3b76167b061d97e3e3e6208b127c7c76442f222670abc7c7ce42e0a0c4505249f63ab71f7839241c92e3e16761f3b0aed87f6c13b66666bec7c2ac43d265a8f0ec282e14136e156f05b7833bc2dde1e732f4799d5cb0a2618f843785f34fd1f67373bc457a3e3b5e0aad0f069da3e12722ccf0eb2891bc480a0c46ad47d3fdc187e17770aef828fcac1e0b1f228b9bedc155a6d0f2d878d7b4599e34cf064982a4c9c6e294f1967832bc2bb60cc71fdc9d6dc13b60c7b0fed8553c2b3e1f3b0bec8c07ab61f1df519cf82c3414be42670acf9d1dc3abe15cd3bb35b43ec34615e705f387f9c6bda15db0fed828ec3bea1dbb0bed825ec7e0a31b90eaf8297c2b9a7477193c9a79aac1f6757358a87dcc1516161b0fad9c03c2aca61a30af382f9c3fce3da10aed87f6c14761df50edd85f6c12f662670eaf87734eb21700f99cf8297c2f9a15ad2c0b877d42fea4a94a7fbc74748fee175d33fbc5434ecb947f7b0bb82bdc3dee1e73347b9145cdf6e1db705568783412727ef73a7b8588c152616e70f7387f6c10761f3b04b382b1c3c2216c320fbc33d414697ef7865885a4c7f7275b70bdb8989410ee74770b258792c5772157305b9827142b8a088b05ad87f2c3ce25dd905295d3ded94e3d790fb98c6343bd260771d415a3de3aaa6757358a87dcc1516174b0565822ac2c361f5b049c965dc17fa150d2dbb5eddee66e4ba6adbbc7b0c3cce156705ed820ec3f0e1e4732bb827343b9a17cd063b8f44410ed6577aa1d93154966e091cacbbd848473021e19042c9a29cf13161778a86874743d2646670fe18208c2cba1e530f1f879cc3e260ae70b7382f6c3fb61fa704b3824e4866216830f615b1de155a2ccea63bc24e4bc017477840082ba4631a1de91d418228cc0ee1f7304158963cd94d60778ba582b2c11566f9704325bede114a354915dc82d6c3eb608db18c6877a42ae61f7306798ea0c119617cb0ee587d2c534a318f0e9c5d6de2d263fb9375b8592c3c962bb90ab982dcc2b8a0b4b05ad8332c3c326d6705295bade1002151d3d3382ba4631a0b291d4187a0415ba17a1054c8232c19960acb0ab982dcc3ee615cb0f95820ac5b4a0864a25bcf6844cd978b78e8e87a4c3dfa09fd0fef879cc63da1f42a05bcd7b468017f3786228ae22be6f27e92b6b8fc129e6f7a5717ac5dcde641a) (ReplayFast.packedGroup 6 0x17cf0a9c8a34413a2a781065764106180209810ef0b1e042bb60b3b055d876ec142208b10f98855842ca21e510ee887ce4195e153953c0c74145b31c781865882ac418f6b38105b885dc43ce24ad94d0085f3c135a6014d9c0cf44c1961d3818f39be603270308e5044678e067e8a0ab0d1c0c242c145639f0c1c0c259c93961fdb0ae89d9fb3b031d67368d8f3835b0375673ebfbd4031b031e9305038779c2a320ad3046296b5b4b03097328cb85dcb0b037d1b32e57e606cfeee98177407660614326f7f060c7a6063a3a1e9360c087f0c3c1ab18185569b1dc15259181b6779e4dbc30309d114686860615221e70e0c0d08fc829d81818e8c970fbfd0315390f7c6fa063bea4086ef40cd9a460027e16f740fa405690209cd6d4063a063bb2f6818b498311534020a491bcc85ee42b8a1e19052987b4cc241da81d540a6a06b0a2086ef540c571414a5aa818e8e87a4d59021fc3041187c7c11261dcd10b485d7b85031d45123660a06180208b10f9887e4539030bd105c07b2062e0a7f36d640df19c3b9a339f2a3387e7b69039f01049c874743d26d8810fe18208c11a6e10136c576207210261a6cc40c5dcc3ee6a8818fad9cffb910316374440f420416adf08184778743da1031e3930d36420615621e930ec282e1419de086f05fb832b48dfd9f01a34089e7d1e02339f0fdb63c07ca02ab010f4b85b5c135e0a6f0477876bdb602f5010a86994f3b6037d7f0a869d59cca79ab01a633824e42a1abd011cd08270c3cae1637050f85b7d3202fd01bab39f5fb7a0345f11cd08270c3cae0a1f0b6f935a5ea03543b37a085e94573e6e96f280c77d5f2021daf0ffa994f3f2034c670ffa886c532036cef26b47a4063a3a1e936d0087f0c104608d3367787c4dc2030ce7352b85b9b82031df50ffa9925bfc0317a533ab6f8077402c6010a8699c4cbafe43ff33738246c3a36d6018ab987dcc18360a8b2d28718063fea08e535ff7e806ae6e5d7edd00c5fd4d481da01849cba8033403170536927a8069bfe09cd450072806e9d20c00c500f08049cfdf201bc718300364031d1d0f498594c3d66797f0f897080778021df524ff7f00617ee664ade00c2ac43d2646670b4287614170a1e970b6b85adc135e0a6f04b7823bcbafeb801540098dfb7003172d063799ffc17eea8018eb28311c148e16470f238576c17b61fdb041d8276c154e1efb0bfd8559c7f9260170a86987facfff09692b3885e94b2fd5bffafb382002d7ff43ff37a08de7ae7ff354934f354ffe15a64a91056650ffe3b5637f91be8577fe2ed651970fb5537fe47065eff0efa927fc3b5e34ef1ed089bd457e949ff8ffa994f4cc9551ffaba082b32c3ff48a70f61507fece260bf7236b57bfe9dfe08ef231853bfeadfe16d7233355bfed5fe4f7eb37fc28f43a2946ff9b6c875945d3260feb57fcdb64c1fe1fdb0f9d8259cb9fd42ff85499f35c11615cff8600874742a1a370f0f0885b0c3d861de1062182e0411ba15c90fee9c79ac1ff17fb0b738fac414326f7fa4d3874729eff457f26bf91dfc92fe7b7ea3bfc7a5c8ccd7b7fa0bf939fce6fe4b7f84b79199ae6ff5d7f333f98dfefafe437f85fb9199afaff7e9b0400575fe2ee677413b73535fe2f9a15cd0ed79519c123d457fa4bf9c5faf2ff163d0531565fed3ce641939f3525fe135e2a70b8bfd85fc3d2e5ea6b0bfdf9fc82ff168523335f9feacfe096f2de889c4a9cff1daf23335d9fe2f761f30ab3fd19fcccff16b72333519fe8cce0ab10f4987614170a1f8505fb87594b0be0c470aec8576c189e1f073bf1551fe3aaa090d343f511fe127216390a87561fe76e27396b43fdbefc3dee170f051f85bbc3fbe1e3f0f1c958dadf7f5abf061f85ddc16de15df0a8792efcc3460aad1af652efe2c720c010e8e82ab4b10234cf363b82a4c192632cf046382b1c2d8e0bdb041d828ec3df61fbb0403822c414321f410b1e858a2dd7f1fe5217353afe659e0c92bb5fc2864183266bf84e490b9a8d7f1f472e988331ab57f0c010e8e879ccae7e0b890bc4826dc3aee0af70f2e854dc3c7217e905fd85fec3ff60bdb0fed820ec3f4e09670f7387b0cc42e1e930b4185f4c155a0a92ab9fc74743d266e3f0f7e827f414ba090f0fa1878e42cce1e6704b38576c17b61fdb04ed87bec2ff60cc7050c82ab418020a350b1a898bca6a5613f85ea82054170216210f7a5b8fe3a3a1e93291f87f0c104608d30b2e8794c161e1e39299b9b62aa47f09392f00908fe155a605ebe1fcee143c095c3f84b4950fad87f090d150f530fe3e1a4086ba1fc2d443d01543f860087474af1e7adf05c485e24109209b70ebb85ddc15ee1d810f9b87bdcde3e49df0edb90f7c139a0cad0b96950ec10ee0c770bdb85c34bb3d43dfb8cf876943a0a0cb73f6f93b7c18ee08770ae69405ca8761df524cf5277e3aaa0aad2b3787414edbe0cb6bf6fd633c18ca0a651ecf53b7e10a25326bb6fc24e4f39e6aaf31d7991baf5bf1d1d0f499647cd6be1fc304118234c187e082f0f399d37c155a7d4eba6fc7c7ca1be543b367782e7c2e1a499f26b49b67ce1ad50df84e685f343b9a719f04498797c2ebe1d0504f3821442d5e0a3b0be88b27ad6bf785f05b78577c2f9e5e5f0ab29868c2bce0be70ff38576c3fb60a3b0edd85f6c12f67e5f058f8f684c8be62670ee68757afcbf0aad2d275797e9cbe1d553f275397e163e5a5f352f950ec933e4ed12c0b5697ec8be6a5f84e685f343b9a719f052f8757c3a0a08510bd1832bc2bc642d704585917ea876445f8b068567af0bf1e7327cf5617e3b5e5851043785f342a1a4d9eb02fc2ac43d261d8505c2855bcf19d4f9f8a8682ac43d267d9f0ec282e142ade439f0ed7961449b3e17cd043750e7e155a768ebecfdd9748ccd5d9fa4cf9b67e9da25016a6cfda4c4a876499eaacfc28d42c6a085510e45e67e2f3e09390b86924a2933f17f5319e5c67eceae6b150fb982a2c11560beb040d8586c3eb67c9eab4fc32c42d26543b238f821943c8a09450f388294c2dda))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfca0d088c7fd5b421c111df089199b0223085f214089c4b7c230c010e8e87a2417121789058b8755c3d6e15b70b3b855dc19ee1db7043baa845cbc2cc116d08e16042f6d9a118bfa975fde821aa118558854dc2fd27d970efd85fec3ff615db0fed820ec18f61f3b0fdd8784412221f310b788e3039823c6010ffabf403e8237d7f35206d04788225e0152089099d6bc1a411fc70bd78388230c010e8e856043cbad3e10edbacf8418ee15cd043bbc0473b0216c30f618290dd7c2bfe10aed8579cd196efe0dff0c2cec3e8e41f70f087bf863d260c270af382a3415a609a30519830cc15260ae73a3382f6cc95e0a273f9782e443c99ebe18f498740cc14e0ad379f0c2e44b595b3e1ffb0b6783a7c31dcd0be6831ddfec20876e1f0fe38418ed83e19768bf78611160a8b0ab987dcc2c961dab0bb98746d89c1f5e199cfad786fe9e1dcd0be687e7bcbc315a51768ae7841516f9e191fe9f5fb73c30ba53511767863d261f0d6370858d5bdc20b1541c0b73843d860c930a8182ed415c6091105698da441675dee185588251c2a8e0b470aed82f6c107615e70b9d82eec15ce1ebb717071b8615621f4704638331c158e15db05ed87f6c107615e70b5d87cec3f761ee77170cba141222c8c1045860b863a8e0cc7058a858d3b9c316e70f7387f6c10761f3b04b382b1c122245cf0f61653863bea1ff5346585edb89c37d7f60809a183f1c3092d7fb06e3862ee67d7f358a66386fafe74a6f470c9be4fafda8e18aed82f6c18f60bbb71c06c386620e08b0e870c311c2c8e15db0fed831ec2f76e380ffb0cc044d7ce0ce704f38576c14760c7b043db8e03eec31e930569918dc2c8620b6f3b0c5f94181a5496e3b0c20e536c1876185ec9569bf6c30a870ec382ce43c099b6197e483063d6c36b1f37336ad87fac20a5ee5b0c2a9c3d4e09a70aed87f6c14760b3b0b3d830ecae6d8361852087a03fac3a3c169d09099c3abe83a10b9282a94134a8c610a87a15843e6299216ae0bc584195d85618edd87eec10f615db041d828ec154e1ffb04f3b6603e2c30801045887cc43e221e514c90ae4842bb609db04dd831ec3e0e1f670af3b54845a9e0c9305498a39477c217cf0b318588db3020bfb0bfd82f6c3fb616bb0a8387cecae6e5d7f544087dcc3f160a4b0415858ad624217b90efc82764189208a90ec788e656f418c618eec857643b1e154f5fd082c7db7427d7f0f90875cc2ee65d7f05b987dcc3bea17f506058562c15161f5b18c0827843fb617bb0f9887944a251bfa184868c6043fb60cc70f5385b9c192632cf05496de86156216510f7885bc43f31a7a1b37f874738f430ab1061882c242a1215f4edd0f18057402159f0b0699c4cbafe597f0bd2bf283a74315cd2a338757bc7431df50ffa96e3c2b3d83a1a1338757c2b9a81a10edd85eec3f76087b2ba78576c3fb6083b051d85f3c13b60c7b05538579c3e761ffb04f3938dc195e15055de0825a52342090d506064686163efa013ebfbf804e01d81a1845887cc43e221e517010975fd51021f730af987e2c1496094b0ee5820ac2c561d1b5550a64842a1efca1058f82434699daaa1de508576c3e8e0ce75c908324c1526150f7e5082c7c121a32cefe50df5fd7141bca184ed826ec18f60c070f838211c3ece15e750e0832bd9e42150f5450b6285d1420b1f5c50d3b44b2fdd8a1bebf82c7dd143090d16676a28619260a93306785f3d01427d7f058f82434659e66d7066360286eb4e8181058f8763c121a32cf2dfd96cdb9e4308010a8e825a5aa420c9305499833c77c228e50b318588c2f9e15055890821643d8ae22140e0854643bf21d8f0f14822a419520c190f408217417f615e50ba482f6c2f7215410a838211417421798ea90c30043dce74e7041d87d043ff6f12105c06e4863bf60ce76cc06648618020aa716388576c12424b66f890c24841831b121860082ac43d26154f2ad382fec2ff60bdb0fed85d9c2c8eda2105c0830c42f023df90b1285424108a083312a685ee414c61d19066e87d23b4430c010b6082884124216d90b62878943bf217e30a9e82aa3c44308010600854743a3a08590f62877e43c520ca904548306410ba1e810bfd833742f020c410fed8237417022c790b238338c3da208451c686a086599eb18106498cb3c2d8e0a3b0403b6603c0431df506008f685a9820b1f0bfa87fd42b3e73a933a99e0e4866261b33b9b8324c5a9e0caf0b3185f3c2a0adbc15de0f66042a1ddbc184b49a5d4fafe17550eb985dcc16e61f730f7582a2c3eb651fed1e0c7b643cca42670eaf8573505825d7f21ffaa2043ee6162b0e8db5b0488fdd5c1dce0876ec10f615db051d8579c13ce4e36dce0c74743e62a1c10aed877ec19ce0c9305498278c100a08dd0b1e82063438309db063d9dcdb03830c9305498598c2c4609f90efc854e4195208a9062293b2c58f1d6c1e36082c7cfafe2b9f337371b06121aa0c10f98879442fb2154f7560d6204599e35ed1a67938dc19260caf2ed38598c3d8a09290efc60b063beaecc1223fa060418721d8ef660e0504163ea0c1045887cc41802d4c1c7a08260414421ed10558a23042bb60b3b055d8a53c1422644f6460c5bc42ca188c18558831ec16e216f114189afec1421a0c18edd87eec10f615db041d828ec154e0ac704f393afd63018f41860082ac5868215db059d876ec11621f3114a785a9c3d4e09a705ed87f6c147615bb0b3d830ec170277370ea0830c42a120a10e1a0c3004156209db04dd87b1c2f8e0aa70af382e0563026c7711208a39477c24e3706498cb3c118e0ac705ed820ec2b8e0b270fdd822c43e6208c10ac8830c47bba0b090a84829d488418141860082ac43fea159f223f830e42fb27d7f0ec78553c12e61d730bb9823cc2ae60b730fb9833cc119617cb0b958562c14560a8b0ba587d6c179635494820a91043b760bbb0bdd8576c17b61fdb04ed831ec3af61f3b05c087984142217e105b8856447ac9a441845887cc43e221e51642085c15ed020c4505248f2339083) (ReplayFast.packedGroup 6 0xcd718ad6b55c4187ea9910f2f755c74ae2e671233382c7b4ae346670ec78243414be1dd906228292582e2ea7168b88553c3fc267070f08745c612521ec515dc85ba342e3350d2951705c6195e17d1184287cc43b7617bb0aed87f6c96a5ce718ae885f842bda1e11044492a041675e6718fd982df4185a845125a58bb4374e30c850b82830bb34e3d3810fef7a9c62d26305f37008746c2b8a1f730fad99d6b24e31e9304599139b44e30ab10f49831942cca0a2506129535c15a60b710f369399b18e31f9104a67d1c6816eac90da38c7c3530e1d471b38b9f5fd7c01e4718616ba1c348e315cd04af8783476e23b29205b8d46330e34c8d225b7a1c61272a9d0d438c3004156208b10488875042de264fac838f4e043c7de07198dcaad8340e340876038c7c34123d8071d858b5ac42a460b237bd885b14180a1d876a1882e1bef63151d49d882d6c3eb615730fb98592c2e561d1b043282174108a16b90b74874a4166e3d990412b43843ac993b18b498294dfb620b370f21a12c3fb63151d42d8821945772172b0ab982d2c2d96091b042e874a42b0616e904ac829242c3185b18a8e829142d72b1b10b748592c2ae6091b212b8560c10b9b1b18658854743a521529042e8546c3a360b730fb98242c2b1616db054582b443ce216ed1bdd87ccbad630cb10b49be74412261f730b2d8796c2ab60a8b04e5822ac3eb61edb0ab982dcc19e609730ae58246c2c161fcb0aa5874e5316208650b228291414a61e7110ea87ccc3d0684b1059b9e15cbe4e338504c8612c6104a0c05046c8e6142f0d98b18b6287494180a1db90ec387c4460a9b0b1982f8584c12361d1b058d855cc3ee60cf30be585cac15161f5b05e5874e5d9021d37659882cdc104a0c050ec382e1c2bb60bdb0b338779c6802f7610e8187b0b96631693499887494178a35f1210c64cc6196208650522879c42fe217952b836f4c78862d631182f8246c2a361d1b0ab982dcc3ee6172b0f65828ac2db60a8b0ba587d6d98620cb10b49bc4c414a6164562e89b803e2630cb10f49824cc2b8a9a010432874dc108a0a450f3885bb43e661e83358d85b0cdc6e16670e81896b3ac63b2313b4d87b141252aa3104328aee42e5616e90ab9832e557a1aa31845c85ae43df260690b746c8c7f3a209130fb98596c1516174b04e5822ac3eb61573061587c34ad36cc31859b87b14b8ae9a010b0c750c62bb60bdb0edd829edc701c4318b498284c2ac60b630609aa0c507a20a52d418c547416b61f5b0ab987dcc17e6164b0be585dcc3a36b3d165e87ff463d261dd90aec874dc166e1f0d18c08c0443fb617bb71c0831ec14f615db05ed8241c110eebd105698740c7409ebd18f128d4db57a30c2b0f7c72f4612961d1b182f8b23b67a3085d0aa485ba4165208f919c285a8307a3151d0b22b57443ee6094b04158746c10ba1549261b823e42dd1d5d1865882a2c1156086562e8c271410da1e70fce8c746c12b6305f0489667463dee6f1f54486a74713a2150d60e8627463b661fb30ed285e943deea25167a8876db83a3c0d10b3282594de3e340106428579c3bce15db05ed876ec2d0e088759689066ca4ce1d35422882cdcfa4e16230f3c87cdc2e4608770456bcf841161b2d18eec857643a6e0b372b8d85d0cd63582d18a968c043f9a31d1b66486f34616b61f5b0ab987dcc2cb61d1b4648633463a46098d526887dcc13d676677c48693461962151d054587b6cd3ce1e710be287ccc13061e75042e85d34b92e151ae868c21442af21687547087a1b81a3ea510edb9066c3a6a569b059b857651ea2cf518556aa2431ea31ef706429f49c2c46169374a8856b410ee08ad5d28a76043e6e0b230a91be5459aa215730b958596c3a26305f0b6187b0c3a360a430fb9baf843eb61d37052982f153401cd518a8e85a4c12360b5b341b8217414a608bd05e287db46005f9518a8e85a4c3ac609631e0b7a54618ee17950596bb94410ee17230f9b982bcb5961e9317348a414118e0ad305ed85d147819ee51cec085b0c5cd2bfe105638576c10760c7b0fddb8e034ca30cb76328c5f443c0a2c450f986e946e976c2810428ac383d4a31d557e289066b94a30ab10edd85eec2bb61fdb063d87cecdd95a251845287a95d1c26756fe28e11443b661fb36628876dc3feabb90e628e7e4588a21ff556c0820dc186e1e370ad6a3c0388a3e291058f61147e0a21ff5058f876dc3b5e48cef428c5a4c2ac6675ae428c547545221692f828fbe45bf2280515dc8ab605ff22a791052b601474d220b1effc8eee453f22ad80efc8e3e44186d9f91cc488295bdf231e970b6bab6043b5d8f91d348aee454f22d3814c48878dd5b01a791864282df466aa09394dc86ee46162e1d5756c066e4610020cb172c887a843b4215ad05cbb8e4553221796f1c8c547455aab59105898744c3ac67037042e82d6c19ca09dd0ab9859ac1169b5918b498596c41aa095af2c8c20041962ad810e8885c442b5a1dd764c882f5d53237a577348726462a3a2ad557488758c10ba0ce5056a82d34123a0c1b0b0d855cc3ee60b5b381b9e91b5d2316930e898596c2ae616eb05ad8ed541199e6918a96a4a434d231db70acb8275c7f2ae29106428c17d0522091f049c856b43c3e42973d2ba4a464e8a8280f148f4e04113da29185b18558cffad82919a869bc1c56aa1d13060d8ab44e06dac919a6788bbb9923095b4648cc17c3a25f49185ad87d6c2ae61f730b2d8746df122305f34297e2462a3a1d1b328b9e91b3123d38104ab7a246fbae1d12d448c543568220c010e8ea1c44bc0215810f2e82ac43d26b3e17808a160505c21fdb0e9d87cec10ce09671840824443d861683047085f4c2de242fec388f044418021d1d0f4988ce43d120b890bc482c5c3aae1eb70adb859dc2aee0cf70eae876dd87c21d4d4c88854dc2fd21dfb0bfd87fec2bb61fdb041d87d9c2bce09670f739acdc2d860c930b5985f8b3223e5e1648885e952221c911c888ac4443fea5e9ad888d65fdf3c2a880c888e84453102)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2d0f1c8b514610a4632e194d11fd12528d29048f85b3c2b5ad7890f0f9be9ce72d8d29f4948273c165ed52992faaa1243bf617fb0aed87f6c13b615e704b39b75c4911e92985968b514df4eca88c494c283c3fee0b2d71c4744a6139a0bcd0fe6a38a4187e175f058785abc105e1e5f16a2878e44e8a3848c714e90a5e452ba297314b18a4141de6299b6ca18a58c53228559c4618a6139e7397134c6e8a63abe0a5f0a8785f3c5a8a6fa713a29805be4530c0105328799412721d5f052f85f3c195e228513a2b9a4410a217d10edd9a75c2bb60c350ec38cbd4142a59d705c0690a6163ed0810ffb610a74a92a02904e6830b4179a26990eaf85d7c123ec071049c8edc4765223a11a8c680a7d7921d550ffaa6f2488febbc970e4b9f245da2cfc9844582a2c2ae61f730b2d8746d8f91e7c99fca8d4358f9344b343e4c744ce06e0b12dde4c757c2ebe61a6cde4e66255b01ebc9cf64a2f2540e21d5ec5e4c56b5e392e1c964e4b77246a1a69e70fb987dac13d61e9b52e4777265da2088b064582a2c2ae60b730fb985a6c2cb61eeb0fb5a9726111a8ac90a8e8744d53921f7d0b9e8f8242e99a9c9ba1b854739393ad491768a7523e3931df5233382c7c7e1e0a5ef0e4c2d6c19b615730b798306c3d162ed115aa67b26187e175f0f8fac324161e1e397264bcb246a1a2b55060d855cc16b615ad0a8ea2b243a2615130b6e85eb4886d8ac9abad85a4be5930c8917688322c15161f0d05b987dcc3dd61f6b0ad68797c111a08ad1d94828d42e2ad4c904b18d823a9930ccd0f28aaa23c9931df53d2b99d4c143294f10600822b411621f4105c890becf1f6468d3f976c326d9de1f0d56a48bb44f4aeff490456a53c3fe9308b10f88856b43cbe2f59042887e454e9216af04179001c3bb20c45753869d265eb2085105c887e442d5e082f0bb194a8df9a2bcd10f2d87dcc16e6174b0565822ac3f96679747408576c2f1e0b3b2e7d67526c722305f41486b52615161e8b0fb985bcc3a367a477e688336ce06da5498e8e87a4c3a9aeb89662487f0c18460a230b2ebc524187d89498ffabc123e2936cef4e2487c7c3feaf0495124bf9242a5a94f0ff24f792529e1be498be887cc3bc9327454140bb5c417760bdb0aa38289d74922ed17678820bda1a21ec90428854541299ba49844582a2c3d1615730fb985bcc2cb61d1b066db492689660b1364288744b44930b0f422887c8419420c8905448b80338930b2d0f86bb8250b11cc49e7c4875543fea844905d28bb45fbc2f848d224c297d8893152d53c4611275b02f8498ad6911fd4f12152d30d38297b50931d1d1f5899afc1431f049f0248bb44dd2e3f952259781262a3a088b0545855cc3ee61dab0bb98746c4caa44b321b373e272f12a7890596824e4163dd789859690a5b2f139b890596a9e265a8a228537d39a47ddc12bff164c466e26c34e0b1ef5c4c2734185a1fcd16a288a154711b389849c9869c5cd21f1ef1c4c7835e8e1a389b48fbb824df4ebff146c4830fcd9de1f1f0f2f87c35f5e18d89e4c48577cf9dec68974c48267bcb131fdf0ad68eae418bd85898f089e95c3bc217e1543866626174a83e0f4c4ea6442b5a0c5ee4c4e86243ade0939634482ebd532215ad0fd768627dd12083f049cb1a243b3e15ad54c88597bdd13ce8923338337b9d13a68904ef824e58d121e9f54c8856b410bda689a333b8a238d130c010b86824459c129ef10f30a72043e61aa89bd2b87cc395139289050c830643e9e17d1507864a2763e235eef144c295c186e0b77040fb78243db2156505328799488fe16390bec830e42a9e1d8f52449519c147da4898fd9832155a121f39062282925e1120c2d0fe682c7d45e20a5ef844c32c42d26860943848297c2e467a470fb982a2c11561f5b4d008de64178a1dc506578294c3ce217d10b6985dc43e6225a1366b61c27cd221dbb0aed82a1c3b0e0b3941849d74d7a120caf0aad85f444a8a0cf30f148552c2dd1830985bea8bc4163dbd09a9518744c195e166339d36b4262a3a17cf78f882c7c16fa0c2d5c70bf7843ee62ed104558206c2c361f5b7e2895a7cfafe1f21057999c5cf13616f3052f953242e360851042e8dc0c3a5216e8ef04fb025e3e2a608f704c2cec42124b8ee704c276c610a15db05e88574416761dbb543869826163ee3a14ff86182619121fa50f92856945da2088b064582a2c3d16157305b987dcc2de6165b05158746c19b69c09223fb30242a1d9c09ae0bbb026147e61a32a33730261802151d0e8e825a5ffe20a3f25a5912cc7d5a0c19058f878a511e2aef10acfba1443bf2151351c087944164616c11842821741702153d1d2c7ffc6c3464266dff8c579c57d23150cff8c7ecc185acef10acfbefc563e297f156c0a1fc32fe315a505d28bb45fbc287f1b00b8543bf7e317cf0f82bcfc45da20a8b25a587dcc3a3644b2f9f8dbd046a1ab8f16b78bb3c48966e69113f48c044195e1d130edd82eec2fa216630aed82f6c150e1d870ebd82ce544e21604e2f8c22c43e621d910bc882f44ce3d99f1855887a4c18ca174505a29eb73e3e3090d10146c7c613b630850aed82f442ba21dbb1468822c3fde30b0d0bf291afc2c699ef18edd974c42f75aef18586899a39de3160d2dc763bc62cb6559704ad6dbc616fad470eb78e6bc43bea1ff55d78830fcd82e1f1efd78c9d14be6dbaf1b0d3929ec163d9af1e6b8a33c42b5aecf161789199c163e0a5f11428edc545e3090d107470bc6187e1e5f0f8f89d144fd24b8f167a7b3c6185a6f412259a85c319e380f116a29be9dc9e294f18ad68797bc9e388f15c78856b4181e33f50e976e3c6163e0a5f061685c8cde82350d2f33623c781e2150f065785f447d5a0c195078cc2144dddc0f18f868d83301e3ed717bb8888142a1e0caf1db88fab457aa274513777ddc6c34e0b1f0a878763c195e0c2d062285f44de82350d17ac912cc3b760b130e898576c2cc67d6705438761df6c21573059c87aa42e5616050aa785b14b655ed71861f93cdc2d5d) (ReplayFast.packedGroup 6 0xc8505beaad642d0adb598f37875bdd6b31f6f23336ad661002151d0b49a85642b8617c30fc9828dc3e3a169d1d96856b46386165b0f2d8556c3ab6157305b9833cc2de609730b0585e2c3f961fab0f859f5fc525a1dd50aea87eb415ca1e8104c882084ffa209e9055287764e501a15991c1bc14382b3ce596f2c605663d6e1677067baee43bcb3083f061b875bc19beff90e72ced665cb32d3810577bf143acb3bc59632c659663d6e1d6f69c082bbb8cb3d25904db875dc2eee0af70f7b854dcde3e1e395448856b4195a0876e92cf89642b5aa398f12ce41c5a7029a716f8c85bbcc34dbc598ff1a31643aae16d7041bb2204186d8c59f22c87adc2cee0cf75fccbbc63c8b3b859041f875bc16de0cdf46746e1673f32e8590f37bc163d0b388595fcc82f7dbf318859846fb0163e0b3df99602cafe642d0a1f6f6840877db80b30a6f0b6fb42042c1dbf99c90cbc3a3bf3309c3784067e67af3209c3047782f7c16be5dd15bccc28c58891d7998f49a1e6419a61e6f046fa33a30f33447f4dcc87dbc2dbef718cdcceae644706ef18d5ccc5a14c34dcb99841f830fc2bbe0a3f7038832b42b5a0a5ed1ccd7c1414bdc3998556b81c4c346090d1ed0776663bea1ff51ed0b1144c3460aad70387d6663fc68ce8daccf4e043dbdd59985ef9199c107de599e9c0858fb4b3309df62ccc777c8ccd8599e9c085f7bf3331fb3778c6e666187e15df53c4666661462a78904e682cb4113efc510ffa8569537919199861f8757dd93216890442bea65c0e2156530d18579c17ce1fe70aed87f6c14760b3b0bed825ed0d326c3f622861a66154246a6fd4cc27343a5afc50ed4cc28c5853209b70ebb85ddc15ee0c770f7b9bc7c2a6e1e390b96aa2438533cc99061f82dbc2bbe0a3f0eafbb2662e5aa788d64ceffc4c345cc99855887a4c88fe98990ec282e142ade0cef0b77831bc17ee1e730b9691bfb313388990aaf87f7c2e5ae588c44cec2643c7e61a6d84cc79cc3a3a1e93233387f0c1046175f0f8985cb442d1df19e9c0878e42e1def198ff1acfa5ee32177747747dc663a3a1e93049cbf7a54e31e719988685a4b4e33ee190f86b6c630e331f47352b8331b76330923254d76c676a328ce9063782cb45cd21f4706638576c3fb609db0f9d8b3d346331fbb041d82b1c5cd1fd198b4982a2c3d161f730b79bf344f48ef891066d8f8336a330c010e8e82e242f121f890424826dc15ee1581063b82cb53c3215370642aa7445da20a8b0f4587dcc2de61d1b7e689e91c19b616636428a99433c33096955087b86618021d1d590c82e242f1209b7063b876dc3feac2190a9b82fa43bf61ffb0aed820ec18f61fbb790c856b410edf2198a96b8e0364331e934d74a086324331ff545f4a25234433152d680c70866190a9bc8c10cf806519d20ab10f49876142f0a1daf063787fd55b023f951a86856b417ee44b30437854b5a032162f0582bb3c416260ccf0b1182145f9d2310704bc740677c9230f91eac7806615621e930ad28bb4411160a8b0ab987dcc2cb61d1b467482e142f0a1daf063787fd53792ba49225982fdc2c5e4b4b0e8985f44199e16633bf38581317d316893ab396ffb67d309cd0616858b43f9a1d1d0f49b77a5fbd3175d0669a33a3bbd3081d0600874759dd20b890bc487e24109209b70bbb82bdc2b020c77043b876ddbdd215370642878341272ffd160f487cdd7a620cb70be8b19442cc68070e0f4c2144e976fce90ea290b6bbdd31e390bf4bbba6fb2e0b9114a473ba7edd28ee985b7a33a3edd309395d746dba66db220190fa382b1c2bb6083b04ed87eed0501bae98f49aaba535d308d346747aba6142a8c70d574d39fc8cce086f063787c3579d25137100c87d1c2bb609db41407f3a610a208b0de74c76ec3f7615db041d82a9c158e5c36c674c28c586d215df52748557cf9dee988d274c2f35e1d21d1f4c74877d4f9de7850cc74e23a4121e1e396474c7c34f0a188e98642b2723e1d31ff544a4b87242b5ac0e93ab3bdda381d315a517688222c151615730fb98596c3a368ac922598744beed369e715aa8fe546a1ae7c90fb98306c143644b305828542c3ed609eb0ab982dcc111a0c6b0f35bc1a4126a8ac94f348784b86d384290ad2832143e0a0b0557d487fd4185a89491fca9d59c6a1a447f2259ba9a4187eda6970e49a79c56aa38d50fb98306c1436150b0fb5827ac2ae60b730635879ad50d2093545648784d3cd215ad0446679a610020cb10a8eae9a4138208d1060487a042e9a1f81052082a54116a09dd042e6e9a67c1208cced34c757c2b5aa448f534f89a42b5ab26930d3629a76d52152d40546c9a62ebe1e5f0a96bb5c3c4d369e71c6a87dcc3ed609eb30d385abc105e7a570ad682ac4111a1e5f0428854c413a2b06904ed85f6c2bb61fdb0b43859ecd91a21bcf434c2c3c8ccda8698f8abc1a527020ad4f834e2b24eba1b0698400830042a3a1e510ee882e042f021e810ae082b54199a0ce513db6bea71e521d4d4a54911fdf7520b0f0ffb87c35f801a7a98b498294c12c67366fdd4c30043a3a1e93675487f0c1446165d0f2987c7c2d5e082f40d487c344dead9a90efd82fec2ff61ffb0aed82f6c3fb6083b04ed831ec3d0e1fa70f9d87eed23021e110488825944082281eecd4d18cc143209db066487b242bb60b3b04a387d1ced4e1e11058a8e07c198581a9845682144fb2e463304ed8576c3b762f58e754d30fc2d9e092f5b54c3004156217ed12faaa1247ab21dfb05fd85fec3ff615db05ed87f6c107609db063d82a1c2bce1e870b238549cdbae77370b56821442a6209d10ee882dc417020b450f649df5b695308ad1fc2752a6115a587eca54c30fc163e150f0be7832bc88fef0a96c54c300418320a196794876a43d922800f854c77ec2ff615db0fed8276c18f61f3b361f602a6c89ecf290efd87fec2bb6083b0fdda87039e5376bf0e8e63ca7d6520c3f0eaf82c7c2a1e17cf065785f44165a2d4537d38c2142c726016f594f0ca42ebe1f1f058785abc2fa2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8870fe38229c134e91054082876bc14320c19458285a35310ae0850f1e833053c0a08dccc42c7475b15209c90428bf3a411ba15310a969aa5c1861e0858e8e8333d1e0a162f05d4823743c060cc30f0887dd4135a17b4c782c747574929b05046e82ef42b520cc3062782c0c191e09d9587cb53e3360b1e030661826b4b97ab6f8c582c5fb410de156d7900aebe43c2209113bf187785da0ab6f90adaa74163eea0cc2f682c74742fdad8a904e4858bc3cd20c63043e82ef44f5a09790ada87c4415ea0b6d05f6824743a9a399513e485b943a461dad1ba8644163e0a0b050667b62a42c5d81058e8ebe8143fcace05046e678162c520bbd05818330b9c0b1d1d0bf68306410fa0bbd051a8330c165a0ab505f682bd3f40b1d1d041aa001414320c190667821f45f318a05e1fc876bd8ff22c0d5102b3be4c02da20586008333d200a0b816c0282fec2ff61ffb040382f6c3fb6083b051d85aec3e761fbb0b6387844ec2e0a210b28854c3b00b0c010e8e8286418326a970b10823743c225bfb10f764016102a1e61400296fec122180058b499d85c2c6a086f059685c8c18dea88122f387dcc1836095b0ab98544c16b6b2f8e3fcc30043e0a0b050667858bc4bea60170efd82fec2bb60bdb0ec387a1d7572e3f98ed4877441809c3f99606a67e594020b3b0f9d8576c3fb61f070bfd9df8cc02e0a19060c8ff24189e0ccf13778323c13b2162f0622abbe333f30c010f8282c14199e162f300b9df9c2ff61fdb0f9d8784412221e6105c08588414420c04cf7cd265c896682f8d77cee925edf1cef98bfd87f6de5f1f6f9ae65b53e36df30c010b7d8271c2f6a1fb505818780c16821628dd7cc5dadac021f6acd7cc77ec2ff615db0fed8276de5f31f3b65006cbe612c62860e97cc5c8c188a15130bb19b29b85f3709720d360be6932ea58126cb9e65bb9f3499747789bb9c89660c1b05898744c2ae6f778ea7cc3114a546405322598e6541236151b0e8d855cc16e61f730b9587fac3eb6b778f87cfa2441625b0f98b2d8796c12b6157305b987dcc111617eb05ad877ac1156161b75b06bde62d26a9c90ab18a183eef31d235d8c6dde6d63e0864ebbcc76ac2cb61dd50ac682c4b8ef30a31463c8273506f21e89058b8755c3d6e09b70adb859dc3aee1777067b82bddaaf2c379849ca674306f3e5790b4287a5c2dae16b704d7829bc16de08ef6abcad5e7a70216eeeabcc7f8c179ab3e8f2bcf05e4107e0a57061b82ddc3ade081f066f8577d42f20a3f48bc85c1523321dcd599c645e7b53215cd51cc685e63fc682b8e0bcf99e43fc60c850f8282c14185a1fcd711cb44a418ae083704bb879bc11bec2b8f33ced665a07296594fc8a41c534e2e59969c0878dc2c3efc790ea6857343b9af139044faf1e574e215653227889a3f8f3ec796d4c6f1e6113eac795238bb1e733321f5ed63cf44e42b9ada98c63cc20041962e079054085a043f6208710eab85b5c106e0c37051b858dd90f2d3810f1b721e63fc60c8576ec82d5c3bea1e393325781e7f7721f97053b859dc14de0bef046f8337c2dbeb5990ff1832143e0a0b050b078573c2e5e1e396a94ae1642a3dfbb986008747541721df50ffab32e43fc60c850f8282c1488fe82b968dc82e242f12084904db875dc15ee1db70a9b832dc3e6e0be90efd82fec2ff69e190aed82f6c3fb608ad063d823ec2bce1e870bb38259d33e234010f3c8b1543d85d1b9cd5ca46e618020ab10f49876142f0a156f067782fdc199e162f6c54877ec17f617fb0aed82f6c3fb609db0f4387cec3c221de15d5cc2e043d922d2ecd5ceaae43cdeeb58d55ce2ae411ee682ac55cf8ae4810e09c30f2b8287d86d1e2b9862b87fbd85730bdf467460ae6107e0a5705bb85ddc3ade0b6f040fa33a39973d0394b2cba2e4107e0c3f052b85ddc16de081f0aef828fd66721705223fb7663d173ab39545cc26dc3aee0af70f7b876dcde3e0aad705cc24e55121a0b9860087475b072d639681ca59655a7217050e82acce556720b890bc482124136e1d77057b876043dee1db7378f87cdc196e0aad3b6f6ace720e29a71459cf4e042dde4666d99cc20fc187e0a570bbb82dbc103e15df051f82c7c2f9e0aad3f2fb81c35a73f939041f830fc14ae177705b78207c2bbe0a3f058f911fd8731f939c89ca41c534e2c45169c0b7c642ddeb4712a3f7c4e7a272177751cc744e7dc72913984db875dc15ee1ef70edb854dcde3e0aad0f1caa243dc7390714d38b4e0588a216ef5a548257bac731fe3064287c14160acbd9661c856b5c472edd904e1833dc11de0bdf041f8743c2e3e165f561c87f3bc47315b704d787fbc103e0a1f0f7785fdc159e15ef561cc78e5a951cc398b4287adc3cde1d6f0fb7877dc119e0a2f0ad7878e5aa51f83984008270411a1d8398eaaaa0e4190aa038d41cf40e581b215b7040fac0e7a702161ee81cc7a2416eed3810b7b680e63fc61f050582856b5cfb2c0d90f4485adc12ee0b77047b824dc3f6e173755ec822dbcfb315b704d787fbc103e0a1f0af785fdc3c5e0acf55ecc78e514d1cbd98f4485adc12ee0b7769ecc23dc8ccd93d98b4985d8c2a261ef90491baa03fbb3169305898744c12467496f6ecc30043a3ac0d9636c82e242f120b170eab826dc3aee1777057b856043cba1db7486c854dc3c72d1d9043b822b43e1aaa10e8ecc5a342fd21dfb05fd85fec100e15db05ed87f6c14761f0d0af38551c3e7609670b638d0052db30b150f088e07c2d85c6d9dd6c8295c186e8ee8dd6cc7a4d71b21e394a6cbcb6411a61e5746747cb663d26bcd906698315d19d1e2d9bf8399c1c44821e113b4399ba379b3b4d90ed7856b410de08ad0f869fc1c44824206da6cd98dc2b2e8ce8ca6cc5b5c106e163704eb856b569521dd6dc6cf836561b288d9486c85b5d91b308372333623663d2ef0d9862b9199b61b31e570b1ba436711d2ef18f06cc243c161e437ee06cc32c43aaa97590638829c4162e1e97062b8295c2cae1e577e28b42042e2d9759eb2ca056582b2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15db05ed87f6c3b761687062382e1c2cf65b8b06328309451a24dcae872c300470920b8105fd85e443d920bdb0f43855e3becb37d1056a67d962d26f49114306bd9610ca172b1568af313eecb7dd906586dd97570a0b12ebb2c5fd5cb4997658ea485ba42fba1dd9050161d97e922429b0406bf7643ad6167d0fb9be24396cb3603048d62d96ab4e1fe11dda8276ba6cb834560a264d963feac0d8f1b2c74743d26f96505ae85d743dfa09fd062b825dc2bbe9a710ff1b95943bea170d76ec8267bcacbc56552b2e33a4133dc565b02c9d46c1585f965f4b282c5c14ae99658f2b9199bd2cba465061f82ddc2eee0a5f2f8287f8dacca1d557b32a39942fca46bf67326f9963bf65d310bfd67996cea661b31da4828639ccb08ad0b1a63997eb32159efb32c77d4161aed84eb32c2c7d4cca160d7ac26999764ca0c857e2882df554ca1d5f0518854b57331aa65d888b7195514a7d7f33896c9962a1ef5850e9a9224d98ca1f05058285f3d3a4a0caeee32c5fd4932e4d9752c0b419398cb675330d9a1d858ec2154f55928763bc8cbd2590acf6919790cab8654232c74743eba9070dc32d199c3dee0877378f832b55121c8658ff1ac1943d12d3d8d832c59d5c0c9d065cf7c912cd0649e065d0d2bde942a1a9fa50e9ab1de54b4ae868cfd2f3e94161e4c97040773e96190a87a552d27de9618021d1d05c485e243f120849057bb86930f4b0c010e8e87a4dfb4a4c970fe18308c3cbe08ad30d99af5d940208550b9d82e0417b60a2775747f696992e1e5f0f8f986cd3de20b7d3c1cb56942ebe152d1f8275697514ab11172d2df5fc83fda5a58e8eaa6943eba0b9f586cbe6643fea1d4d4f646a6968cce0c010e8e82e242f121f890424b86962b02da44d0d2c25a5794a150d77527fa9618021d1d05a08b3e33d4b33b10e8e7ba971d4a664b467482e7b1d4b0c010e8e82e242f120af7043b85edd348a1ff50edb87fa43bf617fb04038576c3fb60a3b0af387cec12ce16c71a00878442d860cf50456828d3794b1d350b86ab29415eebe44d652ed29585f21e5f696285d7b694b1d1d0f4987534a636155d0f298754c3cbe87193e8d9d85d814a1f1ed452c25cc2ee60af30ab987dcc2de6165b0fad85c6d0f91c0a5a41c82cec2bb60c070f8385d1c2f8e1f275b9282c0d8f8a1ec2db92c5fb42f1e09196592bac943c861fe136e999c2c2c4a15551dd07ac96169eab2584eca0493964b1f050582b5493e64b1ecb0bcd98f43a64b17bb652887f6c2fc21f3b0f0860c961002ed250f8a82705a2899d25e712b62a3da4b17f52eff85db43e2a69e70446a4513aa4b170d529282c3cb295a5258e8e87a4d85f21fc305118797c105e16af0428a7bc4a2ba21bd0a98855e4168a1dd104e887b24c9f5812584d6a97156c4a1d770bbb82bdd7c8a17b6e712c2ac43bf6469b0bfd6d8970c4a090f05878203c2a1e170d19d061897ff8a0c3f0aef8567c14be160d2449830043a3a1e9330d999d4d3de2e691241c8757c1676173b0aed82f6c150e1d870613858ec2b8e0a270fd382a34c02e17cf059c83115404a16c50f62832bdc7f20b810f0a87e443cc2154d053a82b042c7a17d306416809610caf4c5156885cabff8b1d1d0f49a1f1416ba1efd04fe8254c16a6099f0b86b5f17cf8a17f55ca279f16c9260ac363e2c5995198987c5cde2877d5cb0a170d05cf66f163a3a1e9330d387f0c1846165d05cf8797cc366675336aea7bc49072173b05ed8289c18020a191f58b57141702162904909572bab8b0c010f0a87d042a99a5c58558826dc2ade0b6f0677875c417ee17af043785c35e38989c584e493f9be38b9af97562828641832a6c50667831157d8a4a970b176fb163a3a26ef05d48276c11ba15db0b0a8780c167616675b7ca74143c21a6c5b00b8276c3bb615db05ed876ec2b769884f562c2a9c134e15db051d82cec1876ca00e962c54b4b71d92c584008775415aa15c105ca60b162a5aeee905f46f316b99608650b95855cc1236d248e662ede643abd8cc584b29a46be98b08653c1985cac2ae6091b63e46931612d20c855c70bf785f8a21f7304558206c2c361f5b2b4fa0d14fafdb0c5860d8586c2ae61f73048d82d6c12b6ff45fc488c17dce31df458b49bd24414a609637e6887dcc3ad61edb04068760c3e65e7458a8e87df5668a1d3d04f587ccc3ee61edacda2c2d6c2eb6157305b985a6c3dd6b3458a8e87df5f2a2173d0a89826342e9983458b49825cc2ee60af3338b855cc3ee616f3042d8596c3eb6171b182f9e26c16261d1337eb8274c2d45b9458f49a251412a60b533e779c0ab928b0c855b7862517428a0c85223f9869ba28b8361056a645163ee609eb0fa6685161272ea44e0a2df5fce45181458b2d9c39c12b5be45860082ac43a3a0b890bc487e24109215816d2282fa43bf617fb0aed87f6c18f61f3b05069772bb48ba9d10a9b66917dbb217b6f522c2ac43d2661a705c285e142dae16b704d7829bd470a1d350506b7115788be58505fb7711612d2bf855222876bcfafe77890eec85765a88b0c8f06278790cf225a4458eaaa8115fa32b7850fb9bf345f12216630eb182d8c18de162f43c285f442c0a2b850fa36811610de7f070f309081bff0b0b0311d66fe1612e617730579855cc3ee616f3060d8596df709b7858b0d96943af0b0ab10f28be0e42a6217f113c061e16165ade80fdc2c7d6c2e36305f787c66e162fb6097b180f6ae17ce326516e5c2c77ec500a6216f9c2c2834d195b3858400832c411020a714ec268e162d0a1e970b5b826bc14de096f40c267617dbb21d96f6c2c2ddc19be09df636c8567beb0b0b7704efa33a42b3d95858f1cb0be3cb0b0ab10f499869c3b0a0b850bc287e142d6e09af04b7823bc2ae21d710aa985d4d6af21fe30fd9afa15030b17af6abcbb7637d0b1d354b4282734185a0bcd0fe6876bc18de086f0e86adba32d0b0c010e8e87f8c141a8a0504ed8776c187615db05ed828ec16761dbb0b7d877ec2d0e09470fa38271c3a4e166705b3856ec2bf6) (ReplayFast.packedGroup 6 0xe3b57eda878e5970a17e8f1dac5edd26ca1db75edabf6d61272f7a4dedac78e42fd20bfb0bfd8201c17b61fdb051d8551c3e7609670b63a5b634b6b9a712333716d63fc6e9b5047e855dc12de466704ef7a6d6146281b4d4dac74757cca4893235fa799418326ebf041a786d6136e156f5e2282dbb036b08016b5a83204162e1e97062b8295d7d02b3850b869325b6d6b95850b8b75ad70d6a15b704d787fbc8cce081ec35ae1b542eee0b6f0aefaaad43a6a8ce8d55ac567d53aa150f469a8df45a96aa2b56e5a8544b456b165b04ad855cc3ee6088b5bc2772d62e46acb50be77b2d77ccad8a8d65ad11fc2c1a675339d4986ccc02dd4b58a8eaecd5c16a09230409bdde5f2a215730eaf8306cfbae158d0fad87dcc3a36085d055eb7d952669e0b58a8e85a4dae6a091d0e99876b47a5a0a530ab987d6c2cb61f7305898746c65edd7358a8e8306c2c3615730fb98246c12b66436dd9ac5474163a1d230ed685a4d666a45e704b1889e3666b1d5f7e9aa4cd6163e0b2d11429be9c181a2668fe9ae6b9412fa16e50589a4b142cb6157304d5634d62d261e930efab77543aaa447f39d4a7bc57cca3da13c1c986cc90720b3b0b9d87cec2bb60bdb0fed826ec2f8e1f270ebd8249d9faa1d5f411ab68d42ae6088b0bb58246c16b627c92259bdde416261e5b05b982bad746ac8353a426e8d63b5a4a9aed1ac5cac18320a195dcab1d84c02e26ef0aa78763c2f9e0caf0f6282764da498235c1ea8596c3cb6157305b98222c2ed6091b05ad82bac4f921dad0a8e85a4c3d260a53049982b4d906a085d45b28553c2b06204ae41ac300419620ab10e9185b942f1a09ad05d687c443ce215310bf882f4416e20b8106629433b9fab16930bf6875342d5a1f313b9b87944195e17635d24876b507aa165b0ab98262c2dd60b5b0529ae75412661f6d0f418c184159a171563d060f562a261723300b85f3bbbab0c010e8e82c7c88fe46bf65b0af99418329e65041a820543fca08dd0bd4986cc1701b9d58b498294c3edaf76518016a756ce2eb0c50b06afb54163e9ae53ebf82df4ce26d779048e855cc7a59bed58eaab3b548bce1d5f0596ae6639dab1675214d820342ad61d6b0ab987dcc12360b5b7fa261b56127215ad7bcabfd5561aacad50bd79199b95ab0a0d055887a4cc34e0b850bc282fdd8d2a1daf4a6aa9113f9ab0c0143c282cb44d221f4706638576c3fb609db0f9d99a34170194d58b3aa1d948536080d0637855ac165aa3195f24855cc2c5e091b05ad8c17c892db0d58e8e87a4c3dfa09fd06698267c2e1ac564ffaac74743d2683550f7e827f42bfa0cd304a982d4c133e170d0600b0d543a3e0cc30b338799c12ce15db05ed87f6c13b617c70ae382c9c2ff60cc757f28dff4c27e0c18e1aae6b95cf898355855887a4dcb0a1df530d3876142f0a1f850aa985ebc3a3ad8550ed7a6b94581abb954d7c8313c14320c190f14bb95411ba1e030f1eb05542bb609db1377858bc3d8ae454e0aac2cec138e1d270b33878453a0a37fcf72ac74742a7a0ba905de858bc3d8ae45504ed8576c167616fb04838599c12221e117fc28330c19c20c8f7f52827643e72af6504a2ad1542ac698150ab98596c2a26ab950a8d82c6c16e60cf3051582f2dfd01b4558b498294c5932f324f22acd7bc7f920ccf06478311413b2af64ec2ac54743a3a1d551606859d535f2080d214d830642ad61573048d82d6d572a0b130a8982cf410ba0cdd57bc823741752162efbcac30043a3a0b890bc4826dc2f6ec3950b86b389417d1bb95c5b287f842ff66bfb0f086ae562a3a1d1d0b118748c2e46085d0667854f5138a08dce1cac30043a3a0b890bc487e24109209b70ebbb86939b2b1d1d0f4987d7413861fc304118308c14461f5304698795c11ee0a1f0eef859742aba1e530ea9830fd20e21fe360ca874d4d9de8194e0cac56b4173d81958506bfa56daba9ef15f329816548ca168d7f8a820bd252a0b0f338bbf465618a8695634ac7555928986958f8fb4c542ebe45e7568aa1d943a4609230bb6a7d95f2a20bad466864a562d260969060cb4b943c5216af404a87c7da62a175f0bb1aa2542a261d1354e48248d302a15730ab58306c2d3645e75c0a8203414a6176d4da26a2562cb6429b0ab9a05141116098b0ae5830ac16b61539580a602563aaab9e4ff8ac30043e721723518a85d7da62a1f1f4d72b2514161e483963e28286418320b3b0f6185b0c2bb60b030f21827ec2c5209810fa0879a42fa21530e98ad1afc165ace093f0b68c563a9ad515058799c5dfa32b0c522f3bdf955a2b87655bf2a7d9460be096365b27545614320c190624a7055542a16af467287aa4169ea915214dbc453522bf1150b2d8b615dc29f1158b498544c12c61dad052987d6c3ee66ca7697c821142f1e0b0335497b85610020cb10b2d8796c2ae60b7304b98572c3f961d390adc82ee4175a1d250b48879c4e87e5ce6d50ac32c42ec615130b2d8796c2ae60b730445830ac16b61fcb700a82eb42ea21e70ce0ac30042fda1d554d72920e58f8a1f3b0f6187f6c160609270b1485ab43e8208b0dc0ac7db42b8ae744cc0ac5a4c2b960c2b05ad854e5d5021ef8d80ac30643c52f7650f7c7805619620a19060c831243c5234450efc85ee4138aa180d7f2d567c1801cfe5bb0b822b47651f7e58eaab5d936fcb0801065885a4d3ecaf4910bb68264c12c6fdd905d6bf34519a2165b0f2d8556c3ce21f730ab982dcc19e617c50ec58766c109616eb048d8226c2a96df4553d4879d4130609750ba68ff347a3270cf0f4687a042d529764dcf2c3004156217ed28aea7bc548ca168d30d9920e4f0720b3b0f9d8576c3fb61e270493bbb942d5a614f269c7bb961562c5f15b72825e45a4a1530db72c3004156217910ec8824c417020b710f2ab39c43e121ecccd72c5fd5b9f1eae5864287c14160a0b0f041785abda5cb8ce56872b539413b61ddb0b32825942bb60bdb0b4382e1c12f2e1810b02633963b521dd13e1f8fac3a9cbd0e504ed8776c2fb6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97769ec674b6135e1fef050f8587c3ce62a70fa96c5434ecbae52d0b6bba533ca5b0939429687a5d32c9852d865882ac43d261e715b1687614170a0cef0b77879cc3aca0c470b238791c2bb61fdb041d82a9c2ff615670f6185b0c847e9ea50ed7bf78417edb62df316856b4173e61a6f316c74743d2665b50fe18208c3c7e1e7328f4668b611fa157704b78277c3bbe17df049c879cc5f268110f116c7f8d785a08fd0abb825bd4b31bc2d8658a5f34187e0a57061b82ddc2eee0b6f040f8577c3ce2fd19223f8222c19160a8b0f458543c2ae60b730fb985bcc2cb60a2b0ee58746c19b6f58559a6912cc163e0b0d5f32b4c5418321d5f54da878a4195e93d90bb19f05c2a7197cd8600832c42a3a1d1d0b49a3b343d120b890bc482c5c3aae09b70adb875dc15ee1e717e8c824e411160c8b054587a2c2a6e157305b987dcc2de60be904658596c2db61d1b066d877ec2ff6b34d0aed87f6c896615e70f9d8259c3b6e34010f86ad464610209110f6185b0c3a6e0ba105fe87a0c15321dad0f6e953b414a6f9510f9963b374a9a1675065882ac43d26b8cd0ec285e143d2e16b704d7855bc19de1e710a86bf4641272088b054587a2c17ee15730fb985bcc2cb61d1b066d856b5669a17af2259a6be5d58a0a190ed7aae541892fcd50a89831bc2ec66ca748dc6e33610020cb10f49b4d348cce1e57047b8287c3ca61d533677879c42a1afd1904458322c161e157305b99924c2fe608cb33a9856b4173ec7c50b6187b0c7d620a190f418790c17fa0b030f1483124169e178f054c947f4f195b34ddbb285473a69b0cb10e8e87a4c3dfa09fd062b825dc3fde095305a99f3bc3ce2fd190a868243cc9260ac30ad6b1f14133da54d8b6b820ddd299854dd4a6be5363aae16d7041b830ddd29b163723336a5379b2ab14d067b823bdab31b14de0a687a242d6e0977233382ddb829bc5b55fdab31d42eee0b6f040f8277c2bbe0a3f7d26877d50c9aa64d0eafac445b8e9a64d8b96ab26556c1864d8b06b9193f49bfc750e9abdc343db2156505328799556c2447f04b4a7c3414620aad0b9682c7c3abedba1046a85d5419aafde13ebf85f64187209730eb985dcc11e60af30aa78763c2ae60b730fb9833cc2de6164b0be585cac3e36090b0ac5828ac3dd60a9b0fad82f2c2e369e8d62c6832bdbfea17cf6dc6bd6343c5216e90f24a9e342bb609fb604669e3619ce1f1305d18568c3b5a3564edc6c54743a3a16930b3185b8d871a08dd066e821743a5209bd0ac18a183871b16930f4982a9c3d4e15db0fed876ec2cf60be76bc294ffbeb1ba58d0f898339c2bb6948d12c6696362c46c98ce2c6c547412521ec50b74a68043c9215395f8682173931b1d1d0b4987a4c2ef21d39764085f3c174615a3046e87a9c3fb60be73a4267a3619620ab10a8e85a4c3d26153d042e879256fea16e90be7878a412520caf04f1a52342bb6157b067387c4c2c4615a30bee85ff414a6093305698779c3fce0bad05ed828ec3ce20b8704bd85fc4120a616505b8824c4a4b9948d8600832c413b620e3141685dc42ac21d910f28877443ce20b810476877141212525d0670875ec651a0a10e046c300414d2098163c06fc363d8a1f630f7c67c36bafe0aad0b9682c7df9421d5efb86f69d4163e6d5d28ae938a4bb1a43314f788f684c346ab610b968757d1aeabe6563fa828642a3a1d1d0a87a6844fafeb11104b9875cc2ee608f30579823542eaa0cd539d49e0e49072157305b987dcc19e616f3059d85cec2c9617cb0b9587c6c1336158b051582a6c2f360a8b0fad82f2c2e3615db05ed827ec180e1f07054387d9c122e1d7b0aa38569c2ece980d0a9e8317410baf40d51068763c12321e495bfa85ba42f9e1e2937c6832bc1252154f0ff08550c19b1a20d8e8c87585381a1d450eb2994042b319c0d8be79e064114615490b699c4a3e81b15d90eec8553c3b1e15430eb09c15c18ca391d0fcc8220cf031980d8a8e8747411ba0cdd042ea7fd5bfea1d8f493a87c0c122aa7a1281c87c4c2cc6c0f4effac7765efe99ff58be7854e4df1a7df905d18e293efebf7654d006dfd63bb216e90451a6804734aec80e3fac31259aea150f4d089f5fd622209730eb982bcc2eaa0cd539d49e0e4907261b30ab982dcc2de60b3b0b9d8592c1536179b0b8d8576c17b609bb04fd8301c3e0e17c70f9387d9c122e1d7b0aa38571c164e1767790082ac43a3ab775527a83175ddea16e90aec877642a9e1d8f0ff08550c3ac2e2f4f77ac30041562eaf50614820a4123209810fa09be342a620caf0618824a42fc21d090fac8553bd5eb0ab10eb0bb3d4195e09290aa787f842a86e2f5866c85b643d3216991c8e8589414ea6b4b3c0c7b3d63d266f8d04f19259cf0321f130412ac8042fa68d80d27ac54743a3a08dd066e858f410ba1f130b31b03d42dd217290e94832bc2a9e08250ff09259c4f19c0f585b4857643bb209bd0aa78763c3d061f83382b824cc104a17e2dbbac30043a3a1e290b74857643bb2154f0ec787f843ac2c375046e858f4187a17c90f89829d417026fe90fd4a49c42fc5c3758e8e85fb410fa0bbd382b857d43c4a162505f6735d69126e574c6baf6e842a1e48935f32a55d61432e575860c8300415621d1d241c986cd772a0b3b0b9db1d84c02e26ef0aed82f6c137609fb0be387d9c2d76d675046e879a42c7a15c9049087c4c2a6217e30b2887bc524e1d67586008747418ba087d0bd482ef42c52c7a12629769d7d4ea61a3563a7a9d62bce0be70ff38576c3fb60a3b059da6e1324eb16930f4987c0c127a1ea33a427f1d62b3e93656e3af114587321565563ac2ab556c1cc7586008747510ea0b890bc4826dc2b6e15770ebb856043cba6f1f703a85edd26ca1db70f06b8ed310eb859969c0ac0e56af2a075703ac2835cf69a0758bcfa4d9588a21e0d73da6fed6162e9f90efdae3ed42b6e15770edba5d642f6d8fb5c2ccb4e056072c4514bac85e7bcf6ba5b506008747417121789058b856dc2aee1d770ac087974de3e) (ReplayFast.packedGroup 6 0x1fe30fd9b537416de15df052fa2b74163e08ad7ac285f94161a3b290b1a6ab7676520c0d0b1a62b77da3af09d0ff187ecc3aaaecdd0a87b5995e13a1fb30f6c830e5498a1d8ef66ec25a559bb447f768ebc2743fc61fb36b32753763d26a4dd0669ae57349bbb0dd04b4a23753eba0a3179ce87b643bb215d96a22b297311bbb95d786ef55743b5db0ddffae90dfc3c72ed1d5cae821bd01bba89d0ed77fd77beba0bf75cae77d763c72cf5ccfaefc2743f661d3549b273d7772ba0ab10f4987614170a1f8570da877d43fea17af69aeaad75772a0c4f56aebcd7356bbbb95062782765e6bb0c8f0eb09585ba6bb0aa70b538576c17b609070443bfe14efc60c8f0627827655abbed1d784e87f8c3f661d19409275577da3a156f0437824e55139c55d8f498234c187eb95d860087475da3af09d0fd9828c594ba0b890bc487e2410921d77057b8560410eeee5d0bdbb55e41272e364f72efc2758cba1db70616a59743c72e4710a9b65977da3af09d0fd9be5938cbbed1d784e87ecc1272e96505e6831dd093a7616e52ec74743d26ed1d422e87f0c10460c23051187d4c2cba155d0f298754c3cbeba9d0e9a9b3bde13a1fe30fd9b3f943e3e0c2d0b86bab95fd29845d8e8e87a4de13a1fe30fd99199c3dfa09fd0efe8254c16a67cef52b2bc2743a6aeb9d0e8f830b51f3a090f0506bc2743fc61fb36be263e77e13a09690642bce742e1a15d90eec938a4129e158f0ff088eb412ca45b4f5cec7435e13a1fe30fd9b9593e73bf09d0fd9830b5a6c9939d8b4485694174a2ed1044582a2c3d1615730fb985bcc1716164b0ed585dcc3a360cdb768ebe6743cbe0c5f043b9199bf33b1d1d4f4e82d742eba7cef784e87ecd91d21d1f0616b3f242abe152d4168bb824df4e2285348f8b5151b119e9d8e8ebc2743f66aa9d0fae9b3bd753a170d4f78b9a442ebe0bcd67e4b3f943e3dba9df84e87f8c3f66c36905cf6aa77e13a1fb3414eb02748cce1db7049c87c34103aad495a8c60a7688fe0c010e8ebc2743f6661a705c485e242a6e82c5063b82f359f921db7045687c353c31849d8fa382b1c2bb6083b063d87eede431a89d8f06822b5c5b20c00f84efb4757e3a1777052f828fc195a31b8e04ec755589c21e1d718e6fc771e3a1e3f0fef85bbc1272ed1d5c3263c77da3a1e73638e826dc3aee0af7498e821db8e3b1d1d0f49bb475e63ab31d0fe18208c11a61e5f065691c53e63bed1d33486cc77da3a9a81233364c76195ae0b8f18ec20042a3a7d7f5c708ae7d31c215e928ab877a3da3b168d548e827343f9a15cd0416be474187e177705b78577d4f121d5efc8ef6474103aab38ec8ec26dc3aee0af761bc6a47618021d1d660e876cc3f661da50bd287e95a072bfb54b2ca1874171217890eab826dc2b6e16770abb875dc2eee0cf7057b824e5ef4ad6ad0bf461877583ada1d42cc8277bb43bec1d041f830fc186e0b6f040f8337c147ee0710556b114544a2150f0b96b70759732445eee0ef2e65f2da159ef60ee11951671ac1dcd388577b983bb41d460ec5a143d6edb58da0ee10742cee0a6f046f8337d883b16df233361076180283ad04d285694164abe6d041f830fc14ae0c3705bb85ddc16de081f04ef8577d24da159f58b6828fd4ada150f0b8287414110a17cf0657acce54c9a1d554d088757db742b1110b0685d5411aa17690474833a4fafe1f2104b9875cc2ee608f30579855cc16e61f73067985bcc2f96172b0f8d8242c2b161eeb054d82a2c3eb60bcb0b8db55b42aca0a650f3285f641872a3c10aa78763d46daa76d45768576c13f60aa70af38245d291ac08d0a9e831a417021791437687c4c15ce09e705ed828ec3d0e087b04bc85fe42a6186ed865887a4c2b46c36d0569823443fe20933799262bb62d261e930abd8339c3e2616230ad182e8d31da74850600832c415621d1d05f387f9c3fb60a3b0f53825ec175a08dd0f38831a42fe20b8114689497416e198ed865882ac42a3a16930f49b26342a7a085d0bee85ff414a6093305698779c3fce0bad05ed828ec3ce20b8704bd85fc4140a616505b887ee4a4b9a76d84ed8776c2fb60c3b0aed82f6c3fb60a3b0edd8339c2a2e167b05f38269c3e26d78561b668db613c6db8ce1b6c74743d2617130ad182e8c15a608dd04998250c2b66153d05b698973aadb3da12ec69868cdf19a56d84b4a99342c1af96da23f9224c7b4243315f32b4c94bb1a6d5d30d1a55d362db0c850f8282c142a1e17cf0657911fc2c1aecb4df36c74743d26a66d0fae87f0c10460a230469a41c4190a0b0f0f1cbab934cdbbfad5636ae9b411fa4b7edd36e49b554da1fdf0b779e67b54db0c85223fb89b4c34e099f0b869e14324db1d3563bc789b615621e930ec282e142f0a156f05fbb1fe44daa9104d636c30043a3a0b890bc482124136e15770f7baeeb4190a0b050a9b832dc3c720ab10b8682fa43bf617fb0aed87f6c18f61d870f9d878445e920b710b84996bb7f5b0c010e8e87f8c3ce6d0395fdab4e04171217890eab826dc2b6e15770ebb833ddb75aa8b8ddd6f1de42f6ddbad8eaa824e5ef4a0be90efd85fec2bb61fdb0af38259d29c2dfb50b869885b075b0cb142a68322415121f250b5282e95535a09c30b2b828dc19ee08ef05ef820fc3ce2088b0ab98596c765a163f0f39918c3535b0c010e8eb88b5345adaad0f4482e242f120b170eab826dc2b6e1d770bbb82bdcde3e0939545cb97842a6e0be96b56c77ec2ff615db0fed8579c12ce15ad79c285edbb55b0cb14196830fc14ae0c3705bb82dbc103e15df051f879c411160c8b0545855cc16e61f730b2585f2c3b560a2b0bb98746d295a15ad222f652b7e15a15650bec911fc1872154f0ec7ae384163e0aad506087cc43ca2eac0f856cf684c3469b2d058f82ab4a8cea0c10eaf87cc411621e510f88ac604699e58811667aa0842c4617cf0649938dc2a1e17b90b31832bc3bf215691c2766cb63aaac4e10a87856b42b3e5d8d36ae90cc53de2be652449bffc52ae9832dce96bd4b42d6e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb73ce79ec5b5c135e08ef659e6dcf7b67a4667058b8755c2b6e0cf7419e61cf613861637050fb2cf3b67b0c57041b87fbc17be833ce59efc2756a7a0c2d719e826dc19def0dcf19ee0cf4162e0c574cb260cf77a7a167775ee6f4f7e13ab53d0b16a34f42dbe939d652e634f7d7ba08df23336d4f797b2f93d0adb826bc3fde081f050f9199bf27b8c1d768ebc2743fc61fb3611e820fc187e0a57061b85ddc16de0cdf04ef8577c14beabdd6b1e85694190af5855b1e82c7c115a17e5556e6d8f63aaaacdceb1efc2743fc61fb358ee8bb443d1616f3066dac8f488fef585451eb3f2599898a3d858f822b5fde1b23df68ebc2743f66ad4952248757b847bdc3d411ec23f42aee096f62cc770f7187a09c3067b823bc17be4666c61ee50f42cee0a6f046fb1073287bed1d784eaef743d2e16d704db855bc19de086f781e8321417ee1e3971367c0f7e13a1fb358ee82e945da2088b054587a2c127215730fb985bcc1716164b0ed585dcc3a360cdb406eb02759f92ba4905fb831bd4432162eddeefcf743cae163775eee4e7572b9abddf84e85a24150ab1dcf9eefc2743f6699dd0ad28321524daeddd6eee8315d6d6a1d96eeeeee574106e8880f6eec30043a3aed1d784e87ecc171217890fc482124162e1d570ebb8560410eeee5d5dd66677763ba89dd058b8755d273989dde46cbc3652739b1ddfca6b7b743d2e0c57052bbb475e13a1fb3049cbe593bdbbc55d676e826dd72ba1776e76efb475e13a) (ReplayFast.packedGroup 1 0x23075da3af09d5a9e830b4179acbd94f9e820fc14ae0c370bbb82dbc103e0cdf052f82c7c3abef09d0ff187ecd6a7a09cd1142b9d85eb099f3dc11eb3cf50e7a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| pos 109 ||| pos 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| pos 109 ||| pos 116) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| pos 109 ||| pos 116)) (b8 : f 8 = false) (b32 : f 32 = true) (b46 : f 46 = true) (b48 : f 48 = true) (b56 : f 56 = false) (b68 : f 68 = false) (b69 : f 69 = false) (b72 : f 72 = true) (b73 : f 73 = false) (b76 : f 76 = true) (b80 : f 80 = false) (b92 : f 92 = false) (b96 : f 96 = true) (b97 : f 97 = false) (b103 : f 103 = true) (b109 : f 109 = false) (b116 : f 116 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 93, 97, 112, 136, 138, 145, 146, 153, 160, 184, 193, 194, 207, 218, 232] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| pos 109 ||| pos 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 112 ||| 2 ^ 136 ||| 2 ^ 138 ||| 2 ^ 145 ||| 2 ^ 146 ||| 2 ^ 153 ||| 2 ^ 160 ||| 2 ^ 184 ||| 2 ^ 193 ||| 2 ^ 194 ||| 2 ^ 207 ||| 2 ^ 218 ||| 2 ^ 232).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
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
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h93, h97, h112, h136, h138, h145, h146, h153, h160, h184, h193, h194, h207, h218, h232]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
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

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R0.H2 := by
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
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b46 b48 b56 b68 b69 b72 b73 b76 b80 b92 b96 b97 b103 b109 b116


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  (Packed32Bank.R0.main Packed32Bank.L0Proof Packed32Bank.L1Proof)
