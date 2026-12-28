import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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


namespace Packed34Bank.R0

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(53,true,true),(35,false,false),(55,true,true),(15,false,false),(23,false,false),(31,false,true),(56,false,false),(3,false,false),(59,false,true),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(53,true,false),(35,false,false),(55,true,true),(15,false,false),(23,false,false),(31,false,true),(56,false,false),(3,false,false),(59,false,true),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (53 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R0

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 745539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210971) (leaf 4210947)))) (.fork (.fork (leaf 26) (leaf 2)) (.fork (leaf 11543470124) (.fork (leaf 11543207980) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4301323) (leaf 120899075936032527735685256)) (.fork (leaf 85221748859011) (.fork (leaf 85221614641283) (leaf 154)))) (.fork (.fork (leaf 130) (.fork (leaf 4489627) (leaf 4497955))) (.fork (leaf 4473219) (.fork (leaf 1015176725534081272640691126410) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112709673787525)) (.fork (leaf 113810124972175) (.fork (leaf 113809185431687) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 120900256599719085723467912) (leaf 129966536164050399005032590)) (.fork (leaf 96216999387271) (.fork (leaf 100617059360903) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4407723)) (.fork (leaf 4407683) (.fork (leaf 1193447346517305449837751713954) (leaf 136904835899561)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 4555235) (leaf 4424105))) (.fork (leaf 4563499) (.fork (leaf 4432411) (leaf 4538755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 91819355463811)) (.fork (leaf 136904835915945) (.fork (leaf 128152926073696271925018760) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 4424089) (leaf 86322065875085)) (.fork (leaf 87421443301511) (.fork (leaf 83022725570691) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4489617)) (.fork (leaf 4530727) (.fork (leaf 4506025) (leaf 4473257)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4407707) (leaf 99135754491495030974873608))) (.fork (leaf 62129453998121) (.fork (leaf 62128917192777) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 87420906365063)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 122609573945487) (leaf 127008828350631)))) (.fork (.fork (leaf 135805190037671) (leaf 125905424130181)) (.fork (leaf 90719172731011) (.fork (leaf 128154696997159993552978056) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4227401)) (.fork (leaf 4235779) (.fork (leaf 126945623549545180858433668) (leaf 128108474425509)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13422518344) (leaf 8255332411))) (.fork (leaf 8255332443) (.fork (leaf 122) (leaf 97926681115943859833552900)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 99135754527527676485877768)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 35737953542185) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 61029808365607)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 98) (leaf 64))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 118208171548823)) (.fork (leaf 4473315) (.fork (leaf 1794107) (leaf 1597499)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1204283) (leaf 1531963))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 67626341195803) (leaf 67626206978075)))))) (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 93089501971846011145191444)) (.fork (leaf 99517413531813) (.fork (leaf 1351717) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 4440453) (leaf 4465183)) (.fork (leaf 117108257235077) (.fork (leaf 95117487743109) (leaf 4456873))))) (.fork (.fork (.fork (leaf 86321931657349) (leaf 96217938927759)) (.fork (leaf 66528037642341) (.fork (leaf 66528037642343) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 11677425710) (leaf 96218610196615))) (.fork (leaf 61029808365639) (.fork (leaf 55531042054213) (leaf 99135754527527676485861384))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 4227441)) (.fork (leaf 59930162520133) (.fork (leaf 4358499) (leaf 4366867)))) (.fork (.fork (leaf 4342019) (leaf 114912858316945)) (.fork (leaf 62129856897071) (.fork (leaf 62129722662989) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 55530236715013)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 90671650296583557193433100) (leaf 37934023614467)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 37935634227203) (leaf 4227437))) (.fork (leaf 4227373) (.fork (leaf 4211043) (leaf 127004935774343)))))) (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 1368103)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 4260143) (leaf 4260111)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4243811) (leaf 4210991))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 1876069) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4210999) (leaf 118207768879239)) (.fork (leaf 106115691307167) (.fork (leaf 131407277777123) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 4440475) (.fork (leaf 95119232770189) (leaf 95118293082253))) (.fork (leaf 125905692598437) (.fork (leaf 62126769446957) (leaf 1105927))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 4506027)) (.fork (leaf 4522395) (.fork (leaf 128759233702949702855835786) (leaf 8246941245443)))) (.fork (.fork (leaf 39033669476355) (leaf 128108608643239)) (.fork (leaf 4227381) (.fork (leaf 93694038668630720082395158) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 127005875314855)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 64328745918563) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (.fork (leaf 95119098552453) (leaf 4260209))) (.fork (leaf 1089541) (.fork (leaf 81000833945388945089052676) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 469803011)) (.fork (leaf 127005338443943) (.fork (leaf 62129722466349) (leaf 62129722662957)))) (.fork (.fork (leaf 81923079708803) (leaf 62129856946281)) (.fork (leaf 11545744547843) (.fork (leaf 125906229469349) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454243913)) (.fork (leaf 1908841) (.fork (leaf 4243757) (leaf 4276553)))) (.fork (.fork (leaf 4292977) (.fork (leaf 99135754527527676485877828) (leaf 56631493189671))) (.fork (leaf 56628003266567) (.fork (leaf 129968307114532419996532878) (leaf 124527476834463938610626700))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 117877573070759544562450567)) (.fork (leaf 131405666967751) (.fork (leaf 4407687) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 4440493) (leaf 4456849)) (.fork (leaf 4473221) (.fork (leaf 4489645) (leaf 1171471))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131177380490088539141456018)) (.fork (leaf 119311441764505) (.fork (leaf 93696104730989123407855654) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 40133852209159) (leaf 84628054252200188107210760))) (.fork (leaf 40133852209157) (.fork (leaf 4440477) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 4260215)) (.fork (leaf 4260151) (.fork (leaf 4227425) (leaf 4227353)))) (.fork (.fork (leaf 66528037642313) (leaf 4440547)) (.fork (leaf 118208171532423) (.fork (leaf 4260191) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 4424109)) (.fork (leaf 37934560485379) (.fork (leaf 20342374440963) (leaf 30238247673863)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4292929) (leaf 4260161))) (.fork (leaf 4227393) (.fork (leaf 792320313167227029817276104736) (leaf 35737953558553)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 250) (leaf 106115557138589)))) (.fork (.fork (leaf 106115557138605) (leaf 1109271653573455062324326301856)) (.fork (leaf 106115691372719) (.fork (leaf 35737953542169) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4325697)) (.fork (leaf 4334095) (.fork (leaf 4309361) (leaf 1957999)))) (.fork (.fork (leaf 4489643) (.fork (leaf 99517145063557) (leaf 99135164195684672269221896))) (.fork (leaf 7147429601283) (.fork (leaf 4243725) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 88859811120682653817520134)) (.fork (leaf 4260135) (.fork (leaf 100616656707719) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 105785658223678075989245982) (leaf 53332287234073)) (.fork (leaf 53330676293657) (.fork (leaf 10201030680) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 86321394720901)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 152334099125940578019901624) (leaf 4489723)))) (.fork (.fork (leaf 4424185) (.fork (leaf 20341569134595) (leaf 4276521))) (.fork (leaf 22541666164741) (.fork (leaf 22541666164743) (leaf 112711552868493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 100615985504407)) (.fork (leaf 62129454227497) (.fork (leaf 139104933028069) (leaf 140204444672183)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 4555257) (.fork (leaf 4538777) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 99516071190661)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 4440501) (leaf 4456857)))) (.fork (.fork (leaf 4325729) (.fork (leaf 129363770408741611182047372) (leaf 89464347826477860678565896))) (.fork (leaf 21441080778755) (.fork (leaf 4292961) (leaf 4276601)))))) (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 62129454243881)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 4210987) (leaf 29140078370853)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 4342089) (leaf 4358441))) (.fork (leaf 40134925950983) (.fork (leaf 4227369) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4260137) (leaf 56629748359175)) (.fork (leaf 56627600613383) (.fork (leaf 52231030431771) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 68727060930605) (leaf 4358523))) (.fork (leaf 4276579) (.fork (leaf 4342043) (leaf 53330676293661)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 68725987057741)) (.fork (leaf 4292987) (.fork (leaf 69826572574767) (leaf 4211067)))) (.fork (.fork (leaf 68725987057693) (leaf 125132013540254747425161358)) (.fork (leaf 122609976598687) (.fork (leaf 53332287332377) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 24740957921293)) (.fork (leaf 24740152582149) (.fork (leaf 82209907429036952849055752) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4342033) (leaf 69825498701855))) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 59930162520101)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 117110136316053)) (.fork (leaf 52228882915351) (.fork (leaf 99516339658901) (leaf 17044108140551)))) (.fork (.fork (leaf 46730922074117) (leaf 46731190542357)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 4276483) (leaf 13745036271623)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541129293831)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 34638307680295) (leaf 68727060930661))) (.fork (leaf 59927477723173) (.fork (leaf 35737953443865) (leaf 51129237069845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727060930637) (leaf 40133315338247)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 115457138711701987074490430) (leaf 65427989127267)))) (.fork (.fork (leaf 68727732019293) (leaf 53332555702301)) (.fork (leaf 4456953) (.fork (leaf 140204444672215) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 139639713815581685712470158)) (.fork (leaf 1826911) (.fork (leaf 90068884532266470469812234) (leaf 4292907)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 12550602776) (leaf 4362575905))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 13691740236) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 2007157)) (.fork (leaf 12550848566) (.fork (leaf 12550832180) (leaf 12550783022)))) (.fork (.fork (leaf 1532019) (leaf 1531995)) (.fork (leaf 1531971) (.fork (leaf 1531939) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1531915) (leaf 152333840858011647692439736)) (.fork (leaf 131407143526567) (.fork (leaf 4489675) (leaf 4456911)))) (.fork (.fork (leaf 4440451) (.fork (leaf 138003407790235) (leaf 138003676356763))) (.fork (leaf 136903762043093) (.fork (leaf 132386453901671256282251414) (leaf 118209782210711)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 109962840309806)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 4243835) (leaf 4260207)))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 13690830915)) (.fork (leaf 1794115) (.fork (leaf 13423304776) (leaf 14698479688))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 14698512460)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 69823350956079) (leaf 136902151184537)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4440571) (leaf 4424129))) (.fork (leaf 4456887) (.fork (leaf 105181121517887267174711324) (leaf 4243805)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 55528894308389)) (.fork (leaf 109963242962996) (.fork (leaf 109963377180726) (leaf 109962437656616)))) (.fork (.fork (leaf 109961363914776) (leaf 136902151184565)) (.fork (leaf 136902151184567) (.fork (leaf 136902151184553) (leaf 1515577))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 2072701)) (.fork (leaf 130307497681061) (.fork (leaf 1974385) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 4522489) (leaf 140200686117039))) (.fork (leaf 136905641205973) (.fork (leaf 139104933028053) (leaf 4440525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 138001260044443)) (.fork (leaf 138001528610971) (.fork (leaf 140204444672231) (leaf 59930430972003)))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 130307497500845)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 4555259) (leaf 4538779))))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 154147487882384119948886206)) (.fork (leaf 4456863) (.fork (leaf 10201751576) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 85222151577731) (leaf 95509714816837451367415836))) (.fork (leaf 40134925950981) (.fork (leaf 136905775308983) (leaf 4440533)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 68723839311925)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 56628003282983) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 67624193450011) (leaf 67624059232283))) (.fork (leaf 94300641405253634983526424) (.fork (leaf 93696104730988573316399126) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 25841275035655)) (.fork (leaf 64328209031205) (.fork (leaf 132386453901671256282153110) (leaf 118209782161559)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 132386453901671256282251430) (leaf 131177380490087439629828242))) (.fork (leaf 4407731) (.fork (leaf 53332555767885) (leaf 140200686117047))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 4489647)) (.fork (leaf 30238650343447) (.fork (leaf 35738356211743) (leaf 745507)))) (.fork (.fork (leaf 483363) (leaf 54429248413699)) (.fork (leaf 54428443107331) (.fork (leaf 29139004497941) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 83418980732527781374738436)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 21442020302851) (leaf 59929625468997)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 4243821) (leaf 35738221977629))) (.fork (leaf 136905641074869) (.fork (leaf 84023517438318590189256710) (leaf 93696104730989123407855638)))))) (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 11677884462)) (.fork (leaf 4243773) (.fork (leaf 88255274378863047984037892) (leaf 4211039)))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 20341837570051)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 4309323) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4243787)) (.fork (leaf 33537051025421) (.fork (leaf 4227405) (leaf 4227389)))) (.fork (.fork (leaf 4227365) (.fork (leaf 12080537652) (leaf 11275231272))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 13422714952) (leaf 4260167))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4243789)) (.fork (leaf 4243749) (.fork (leaf 4211019) (leaf 4342113)))) (.fork (.fork (leaf 4260193) (leaf 1417261)) (.fork (leaf 11543666732) (.fork (leaf 93091568007182266614972436) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4211055) (leaf 4243715)) (.fork (leaf 1548349) (.fork (leaf 95118293049477) (leaf 52228882915343)))) (.fork (.fork (leaf 1302559) (.fork (leaf 93091568025198314593337380) (leaf 140202699514015))) (.fork (leaf 4407711) (.fork (leaf 1564735) (leaf 61027123585063)))))) (.fork (.fork (.fork (.fork (leaf 4309359) (leaf 4325727)) (.fork (leaf 21441483431939) (.fork (leaf 1482805) (leaf 4362592317)))) (.fork (.fork (leaf 2080612379) (leaf 88859811120685952352403462)) (.fork (leaf 4243733) (.fork (leaf 4210983) (leaf 4276551))))) (.fork (.fork (.fork (leaf 4292975) (leaf 35738356146207)) (.fork (leaf 139101174472877) (.fork (leaf 136905641205941) (leaf 136905775440055)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 113810124955783) (leaf 113811198828687))) (.fork (leaf 1286173) (.fork (leaf 4210967) (leaf 1744981)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732019261) (leaf 103972048106303450790821912)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 54428308889603) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 4260127) (leaf 112434676543674628493180980)) (.fork (leaf 28039358603267) (.fork (leaf 14844816416771) (leaf 112434676557187077582389332))))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 13422362643)) (.fork (leaf 100615582834823) (.fork (leaf 106115288719513) (leaf 12214255627)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1335307) (leaf 1204235))) (.fork (leaf 6913040483) (.fork (leaf 1275125763) (leaf 738254851)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 1253401)) (.fork (leaf 10200743955) (.fork (leaf 14844950634499) (leaf 13422362635)))) (.fork (.fork (leaf 10200743947) (leaf 1777753)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956063) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 8523849851)) (.fork (leaf 8523833459) (.fork (leaf 34638307581975) (leaf 2080595979)))) (.fork (.fork (leaf 942091) (.fork (leaf 136903762026649) (leaf 8389615731))) (.fork (leaf 7718346851) (.fork (leaf 1794163) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1204339)) (.fork (leaf 942099) (.fork (leaf 1138803) (leaf 67627683438643)))) (.fork (.fork (leaf 67627952005219) (leaf 67627817787491)) (.fork (leaf 7718363235) (.fork (leaf 85837127663781805736230924) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4424117) (leaf 131781917195880447467618452)) (.fork (leaf 106115288703129) (.fork (leaf 12080021523) (leaf 11543085075)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 1794067) (leaf 83418980840616371454885892))) (.fork (leaf 4276569) (.fork (leaf 4243829) (leaf 4243741)))))) (.fork (.fork (.fork (.fork (leaf 4211007) (leaf 34636696870935)) (.fork (leaf 4260159) (.fork (leaf 4260119) (leaf 4260121)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4309289) (leaf 942115))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 4407719) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 135804116164759) (leaf 100067638165556)) (.fork (leaf 35737953558569) (.fork (leaf 120900256599719085723467916) (leaf 4473301)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 125905692565637) (leaf 112711552835717))) (.fork (leaf 95669054717996) (.fork (leaf 112161863598126) (leaf 139035177109791426989293708))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131405666967755) (leaf 139035177109789777520525452)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 69827243728991) (leaf 68727732084829)))) (.fork (.fork (leaf 4227397) (leaf 4227449)) (.fork (leaf 4260169) (.fork (leaf 6778806339) (leaf 548923))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430456635395)) (.fork (leaf 8389615675) (.fork (leaf 3959660571) (leaf 4309357)))) (.fork (.fork (leaf 4325725) (.fork (leaf 4276549) (leaf 4292973))) (.fork (leaf 67623924949019) (.fork (leaf 30239992635415) (leaf 92487031319405306755432466)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 81605370723237347941498886)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 4276489) (leaf 69827243729007)))) (.fork (.fork (leaf 4210995) (leaf 4210975)) (.fork (leaf 4210959) (.fork (leaf 4424149) (leaf 106390194929471084095537232))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13423108168)) (.fork (leaf 13422362691) (.fork (leaf 55528088969221) (leaf 1335387)))) (.fork (.fork (leaf 1204315) (.fork (leaf 129363770408741611181998220) (leaf 4227357))) (.fork (leaf 1204291) (.fork (leaf 8523833403) (leaf 4362592289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 79187223900077411688054791)) (.fork (leaf 81605370723245044590043146) (.fork (leaf 1335363) (leaf 66528306044981)))) (.fork (.fork (leaf 69827109511223) (leaf 117111747289221)) (.fork (leaf 4227349) (.fork (leaf 4292957) (leaf 4407807))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 140200686117023)) (.fork (leaf 4489629) (.fork (leaf 68727731888189) (leaf 4227417)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 66528037642281) (leaf 1679437))) (.fork (leaf 139103053717661) (.fork (leaf 12953575613) (leaf 129968307114532419996565670)))))) (.fork (.fork (.fork (.fork (leaf 4522397) (leaf 4506029)) (.fork (leaf 11678277678) (.fork (leaf 1941613) (leaf 12953559225)))) (.fork (.fork (leaf 13691543628) (leaf 1335443)) (.fork (leaf 124806046703747) (.fork (leaf 124805778268291) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 1384489) (leaf 40133315338245)) (.fork (leaf 4358513) (.fork (leaf 134705544192165) (leaf 139104933028021)))) (.fork (.fork (leaf 59929625468941) (.fork (leaf 51129237069837) (leaf 12215017526))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 65428391780451) (leaf 125906229502117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 11275493416)) (.fork (leaf 4440485) (.fork (leaf 9866092675) (leaf 14698111123)))) (.fork (.fork (leaf 12550627475) (leaf 116008879808643)) (.fork (leaf 98416693764227) (.fork (leaf 13087432835) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 12645390409731)) (.fork (leaf 15944730714125) (.fork (leaf 15944059559941) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 68727732084845) (leaf 102158438020456222074355730))) (.fork (leaf 4243797) (.fork (leaf 4211027) (leaf 136903762043033)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 10201686040)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 4496449539) (leaf 2348965891)))) (.fork (.fork (leaf 2348851203) (leaf 54428711542787)) (.fork (leaf 134702322458773) (.fork (leaf 14698315828) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 131781917195880447467733156)) (.fork (leaf 13422362659) (.fork (leaf 11274838056) (leaf 42333143965709)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 81605370723245044522893318) (leaf 81000834017453136196747268))) (.fork (leaf 46734412161093) (.fork (leaf 113038991888536552793096246) (leaf 34636696870927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4211071)) (.fork (leaf 4211015) (.fork (leaf 2348867587) (leaf 4292881)))) (.fork (.fork (leaf 4260113) (leaf 17044242358287)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 53332555800657) (leaf 33538661834773))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 33538661720085)) (.fork (leaf 62128917192721) (.fork (leaf 4424165) (leaf 15944596496389)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 131403384938639) (leaf 152334099125940578825339064))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 12215148598) (leaf 142057860575698924233867414)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 13087703092)) (.fork (leaf 1597587) (.fork (leaf 1597579) (leaf 124808731320451)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 34638307680279) (leaf 4276531))) (.fork (leaf 4227445) (.fork (leaf 4456919) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 1335435)) (.fork (leaf 124806583574659) (.fork (leaf 12080930868) (leaf 139101174472885)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 139105067180253) (leaf 146289027247455171178430628))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 125906229436549) (leaf 117110136283269))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 127550160255335989672951942)) (.fork (leaf 109412615250051) (.fork (leaf 4440573) (leaf 4440549)))) (.fork (.fork (leaf 1335331) (leaf 2039929)) (.fork (leaf 66524816023577) (.fork (leaf 35738221912093) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4309347) (leaf 68723839311901)) (.fork (leaf 112434528969722038816768052) (.fork (leaf 139639713815582235803828366) (leaf 4407759)))) (.fork (.fork (leaf 42954826297) (.fork (leaf 5325441) (leaf 5407371))) (.fork (leaf 38119047188) (.fork (leaf 5489301) (leaf 117112149942421)))))) (.fork (.fork (.fork (.fork (leaf 5571231) (leaf 38924746820)) (.fork (leaf 5653161) (.fork (leaf 46981849669) (leaf 5735091)))) (.fork (.fork (leaf 39461732434) (leaf 47787254343)) (.fork (leaf 49935000141) (.fork (leaf 5915337) (leaf 49129595467))))) (.fork (.fork (.fork (leaf 49263829579) (leaf 5898951)) (.fork (leaf 6095583) (.fork (leaf 47653020231) (leaf 6177513)))) (.fork (.fork (leaf 5718705) (.fork (leaf 6259443) (leaf 5636775))) (.fork (leaf 6341373) (.fork (leaf 5554845) (leaf 6423303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5472915) (leaf 6505233)) (.fork (leaf 5390985) (.fork (leaf 6587163) (leaf 5309055)))) (.fork (.fork (leaf 6595163) (leaf 5227125)) (.fork (leaf 40401535092) (.fork (leaf 42149421623) (leaf 37984780302))))) (.fork (.fork (.fork (leaf 39058980934) (leaf 98531217821735768226848834)) (.fork (leaf 97926681115943860034904130) (.fork (leaf 4325715) (leaf 39327498320)))) (.fork (.fork (leaf 1613893) (.fork (leaf 109962706092076) (leaf 4292939))) (.fork (leaf 4210951) (.fork (leaf 118211393151111) (leaf 127008023109831)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 4964915)) (.fork (leaf 5046879) (.fork (leaf 37716295688) (leaf 14698332214)))) (.fork (.fork (leaf 14698217512) (leaf 11274616867)) (.fork (leaf 12953575609) (.fork (leaf 140202699579599) (leaf 147497805479605312215908520))))) (.fork (.fork (.fork (leaf 4473337) (leaf 134705812644067)) (.fork (leaf 4473267) (.fork (leaf 4424169) (leaf 4538839)))) (.fork (.fork (leaf 4555191) (.fork (leaf 128108608643271) (leaf 149311710749391465442230446))) (.fork (leaf 4456943) (.fork (leaf 13691150412) (leaf 1187857)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131405666967695) (leaf 103914386186381)) (.fork (leaf 51132995510293) (.fork (leaf 59927477723179) (leaf 4309321)))) (.fork (.fork (leaf 4522419) (leaf 4506083)) (.fork (leaf 4456959) (.fork (leaf 126945623585576176900653188) (leaf 4424101))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 39033266823171)) (.fork (leaf 106115288604825) (.fork (leaf 4292925) (leaf 40134926082057)))) (.fork (.fork (leaf 22542605918217) (.fork (leaf 93696104703966975552176150) (leaf 22541666230281))) (.fork (leaf 7718330403) (.fork (leaf 7718330435) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 1532067)) (.fork (leaf 138001260109979) (.fork (leaf 138001394393243) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 138003407855771) (leaf 138003542139035)) (.fork (leaf 91818818592899) (.fork (leaf 94568200896536) (leaf 99517816152213))))) (.fork (.fork (.fork (leaf 4522491) (leaf 14698086424)) (.fork (leaf 13087473688) (.fork (leaf 10939990040) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 6107144219) (leaf 10201292824))) (.fork (leaf 117110136348821) (.fork (leaf 112160387203096) (leaf 1597531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 13087563907)) (.fork (leaf 139104127590605) (.fork (leaf 112711552966797) (leaf 12214255651)))) (.fork (.fork (leaf 12080021539) (leaf 48929945346069)) (.fork (leaf 10200834072) (.fork (leaf 6913024035) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 1794083) (leaf 4292959)) (.fork (leaf 65427854876711) (.fork (leaf 4276597) (leaf 4276533)))) (.fork (.fork (leaf 4276519) (.fork (leaf 4276517) (leaf 4276503))) (.fork (leaf 1597627) (.fork (leaf 12550627467) (leaf 81000834017446539126980612)))))) (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 99517413499013)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 112162266251316)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4473269) (leaf 11543928876))) (.fork (leaf 13691412556) (.fork (leaf 11543863340) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 4555189)) (.fork (leaf 4538837) (.fork (leaf 14698250284) (leaf 1794243)))) (.fork (.fork (leaf 1794211) (.fork (leaf 1794195) (leaf 1794187))) (.fork (leaf 100615985488007) (.fork (leaf 139104127393965) (leaf 124807791796355)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131405532684431) (leaf 95667712540696)) (.fork (leaf 139104664461493) (.fork (leaf 2023543) (leaf 11544059948)))) (.fork (.fork (leaf 53332690051161) (leaf 4276501)) (.fork (leaf 112162400469046) (.fork (leaf 4473271) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 11678081070)) (.fork (leaf 13691347020) (.fork (leaf 4424093) (leaf 141303956283625)))) (.fork (.fork (leaf 118209782145159) (.fork (leaf 136617030250594996665729156) (leaf 4440517))) (.fork (leaf 108312969388163) (.fork (leaf 143871470702081848601313436) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 12214558774)) (.fork (leaf 12080341044) (.fork (leaf 6107389979) (leaf 25839664226311)))) (.fork (.fork (leaf 134702859460787) (leaf 135802505322675)) (.fork (leaf 40133852274697) (.fork (leaf 62126769446929) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 105015642841255) (leaf 128104447402149)) (.fork (leaf 139103053652125) (.fork (leaf 4424189) (leaf 14844413698051)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 4496384003) (leaf 11677319203))) (.fork (leaf 91277957943849737030778894) (.fork (leaf 1597475) (leaf 1204259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 12550766636)) (.fork (leaf 2089087) (.fork (leaf 108807751456828358694338600) (leaf 6913024067)))) (.fork (.fork (leaf 4276585) (leaf 1597507)) (.fork (leaf 1138755) (.fork (leaf 4362575929) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362543153) (leaf 13690830883)) (.fork (leaf 11543085091) (.fork (leaf 106115288703145) (leaf 106115288719529)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 4260223) (leaf 122606218076311))) (.fork (leaf 95668786282536) (.fork (leaf 94569274638376) (leaf 112161460944936)))))) (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 126945623585573977877397636)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 4227413) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 11275624488) (leaf 139035177055746581992079500)) (.fork (leaf 13087637548) (.fork (leaf 13691805772) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 4538769) (leaf 11275427880)) (.fork (leaf 14698111115) (.fork (leaf 13087367299) (leaf 10939883651)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 11678146606) (leaf 14698266670))) (.fork (leaf 4522433) (.fork (leaf 4506001) (leaf 92369177608216)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 4424173)) (.fork (leaf 140204310323415) (.fork (leaf 139101174472861) (leaf 4424069)))) (.fork (.fork (leaf 123318403314792081432674440) (leaf 4407791)) (.fork (leaf 4407755) (.fork (leaf 134705007206611) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 12550643867)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 10201096216) (leaf 11543273516)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 11274772520) (leaf 67623924883483))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 4309291) (leaf 62128917192781)))))) (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 131407143362735)) (.fork (leaf 126943852662114104741478532) (.fork (leaf 140203773255855) (leaf 53332690018385)))) (.fork (.fork (leaf 24740957888517) (leaf 1433647)) (.fork (leaf 17248559289) (.fork (leaf 140203773452495) (leaf 1499191))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 140204578824383)) (.fork (leaf 136905775554777) (.fork (leaf 136905641238745) (leaf 127007486173319)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4276537) (leaf 745491))) (.fork (leaf 745483) (.fork (leaf 483347) (leaf 68727597867093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 11677319187)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 69826975162423) (leaf 4211047)))) (.fork (.fork (leaf 105015105904807) (leaf 48933166964745)) (.fork (leaf 139104127590573) (.fork (leaf 4506089) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1138707)) (.fork (leaf 1204243) (.fork (leaf 114908697059469) (leaf 121506572230797)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 13087653934) (leaf 102762089264516544363790356))) (.fork (leaf 131404458746023) (.fork (leaf 135804653068439) (leaf 4292893)))))) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 65427854876743)) (.fork (leaf 13087604776) (.fork (leaf 4362575921) (leaf 1597451)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 64327672045637) (leaf 132384387839312852956790934))) (.fork (leaf 11543085067) (.fork (leaf 13690830859) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 1946378251)) (.fork (leaf 738238467) (.fork (leaf 1138699) (leaf 1275158531)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 1275109379) (leaf 11274616843))) (.fork (leaf 23641312026627) (.fork (leaf 112434676557187077582258228) (leaf 1946378259))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 113039213253971786519461942)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 45631544647683) (leaf 12644987756547)))) (.fork (.fork (leaf 83418980840614172431630340) (leaf 79790579942186610048679940)) (.fork (leaf 59928551661581) (.fork (leaf 1532043) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 105015105904783)) (.fork (leaf 1532051) (.fork (leaf 4362592305) (leaf 1138747)))) (.fork (.fork (leaf 483339) (.fork (leaf 11677687854) (leaf 13690953804))) (.fork (leaf 6107160603) (.fork (leaf 1138779) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 4227385) (leaf 6107127827)) (.fork (leaf 3959644179) (.fork (leaf 83417800140907063963435012) (leaf 31337759285257)))) (.fork (.fork (leaf 6107127819) (leaf 3959644171)) (.fork (leaf 14698373275) (.fork (leaf 942139) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 68723839311917)) (.fork (leaf 59926403964965) (.fork (leaf 4292927) (leaf 119691183188135269071143044)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 4424077) (leaf 286739))) (.fork (leaf 4496580611) (.fork (leaf 11677491246) (leaf 12550660251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 12080144436)) (.fork (leaf 53332555800609) (.fork (leaf 4496351235) (leaf 4496334851)))) (.fork (.fork (leaf 548883) (leaf 54430859288579)) (.fork (leaf 100066832859176) (.fork (leaf 98967321215016) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 286731) (leaf 134704470319253)) (.fork (leaf 141303956300021) (.fork (leaf 548875) (leaf 57730333745161)))) (.fork (.fork (leaf 4473321) (.fork (leaf 135805324288227) (leaf 4292895))) (.fork (leaf 4292879) (.fork (leaf 140204578889919) (leaf 141303956300009)))))) (.fork (.fork (.fork (.fork (leaf 114912858267791) (leaf 942147)) (.fork (leaf 6644326435) (.fork (leaf 942171) (leaf 12214362166)))) (.fork (.fork (leaf 141303956283609) (.fork (leaf 9866141827) (leaf 111225898279994892218925104))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 4227337)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 100344827939109294114947084) (leaf 4325755)))) (.fork (.fork (leaf 57730333745221) (.fork (leaf 100344827885064449117683724) (leaf 114852675792886373586534460))) (.fork (leaf 64328477483107) (.fork (leaf 111225898279995991999184976) (leaf 100344827939109294114947140)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 4227433)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 41233498071043) (leaf 4243837)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 107598678076773038304034852) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 42332338626565) (leaf 33538124849165)) (.fork (leaf 51132458639373) (.fork (leaf 68727329300565) (leaf 57731139264549)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 61026049810447) (leaf 4227453))) (.fork (leaf 4276599) (.fork (leaf 4276565) (leaf 4276563)))))) (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 48933166964805)) (.fork (leaf 130305886871749) (.fork (leaf 46847615557) (leaf 39193231434)))) (.fork (.fork (leaf 47518786119) (leaf 5800635)) (.fork (leaf 48189956681) (.fork (leaf 5882565) (leaf 48995361355))))) (.fork (.fork (.fork (leaf 6062811) (leaf 40133034092)) (.fork (leaf 6144741) (.fork (leaf 53156618839) (leaf 6226671)))) (.fork (.fork (leaf 6390531) (.fork (leaf 51814277715) (leaf 51680043603))) (.fork (leaf 39864483934) (.fork (leaf 6210285) (leaf 6128355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6046425) (leaf 48861127243)) (.fork (leaf 5866179) (.fork (leaf 5784249) (leaf 5702319)))) (.fork (.fork (leaf 5620389) (leaf 5538459)) (.fork (leaf 5456529) (.fork (leaf 6406917) (leaf 5374599))))) (.fork (.fork (.fork (leaf 6488847) (leaf 5292669)) (.fork (leaf 6570777) (.fork (leaf 5210739) (leaf 54633194075)))) (.fork (.fork (leaf 5128809) (.fork (leaf 5046837) (leaf 6677085))) (.fork (leaf 37850546188) (.fork (leaf 40535769206) (leaf 81000834017453136398098442)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 57729259970569)) (.fork (leaf 103915460059277) (.fork (leaf 61027123585067) (leaf 25840603750407)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 61026049810471) (leaf 46732801155093))) (.fork (leaf 30239724199943) (.fork (leaf 111225898279995991999184944) (leaf 48933166948361))))) (.fork (.fork (.fork (leaf 30238650327047) (leaf 4243813)) (.fork (leaf 53332690051105) (.fork (leaf 88255274414891845003001860) (leaf 1812094987)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 62129856913457) (leaf 4292941))) (.fork (leaf 40134926016521) (.fork (leaf 113811198697607) (leaf 16980598971)))))))))))) (leaf 698225385127853240133640929290))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), (sz.lift (by decide) (m.bitC 46 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 36, 54] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.bitC 53 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.scIncC 3 2 (by decide)), ⟨(sz.scPropC 4 2 (by decide)), (sz.scPropC 5 2 (by decide))⟩⟩, ⟨(sz.holeEC 3 (by decide)), ⟨(sz.scPropC 6 2 (by decide)), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 7 2 (by decide)), (sz.holeEC 9 (by decide))⟩, ⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scIncC 9 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 13 (by decide)), (sz.scIncC 10 3 (by decide))⟩, ⟨(sz.scIncC 13 4 (by decide)), ⟨(sz.scPropC 11 3 (by decide)), (sz.scIncC 12 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 12 4 (by decide)), (sz.scPropC 11 2 (by decide))⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scIncC 10 2 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 1 (by decide)), ⟨(sz.scPropC 15 4 (by decide)), (sz.scPropC 8 1 (by decide))⟩⟩, ⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scPropC 17 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 6 1 (by decide)), (sz.scPropC 18 4 (by decide))⟩, ⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scCapC 20 (by decide)), (sz.scPropC 3 1 (by decide))⟩, ⟨(sz.holeEC 20 (by decide)), ⟨(sz.scIncC 2 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 10 (by decide)), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.holeEC 12 (by decide))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.scInitC)⟩, ⟨(sz.scPropC 1 0 (by decide)), ⟨(sz.holeEC 0 (by decide)), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 63] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.scIncC 9 1 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 10 1 (by decide)), (sz.scPropC 10 1 (by decide))⟩, ⟨(sz.scIncC 11 1 (by decide)), ⟨(sz.scPropC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 13 2 (by decide)), (sz.holeEC 18 (by decide))⟩, ⟨(sz.scPropC 14 2 (by decide)), ⟨(sz.scIncC 18 3 (by decide)), (sz.scPropC 15 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 17 2 (by decide)), ⟨(sz.scIncC 16 3 (by decide)), (sz.scIncC 16 2 (by decide))⟩⟩, ⟨(sz.holeEC 16 (by decide)), ⟨(sz.scPropC 15 1 (by decide)), (sz.scPropC 14 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 13 1 (by decide)), (sz.scIncC 12 1 (by decide))⟩, ⟨(sz.scPropC 11 0 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scPropC 9 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 0 (by decide)), (sz.scPropC 7 0 (by decide))⟩, ⟨(sz.scPropC 6 0 (by decide)), ⟨(sz.scPropC 17 3 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 18 3 (by decide)), (sz.scPropC 4 0 (by decide))⟩, ⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scPropC 3 0 (by decide)), (sz.scIncC 20 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scStep1C 1 (by decide)), (sz.scCapC 21 (by decide))⟩⟩, ⟨(sz.holeEC 1 (by decide)), ⟨(sz.holeEC 21 (by decide)), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩

set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog :=
  (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4100c0825043e020681048080a0402a61be10780811440da2085080b1c2c441d420c410ea086c041282015a8081c01041b02016f00814055e1f0200c08081c740400820d8100bd82b440a420681055086c0412021ee1058086f8417c2010280cbc280406020e2102c882644032202d1031083d8415c20c6102e080b8438c21cd106688134411a20261006887d44032e0ec10dc087a843a820f81055086c040b020c5105a0806041ea2094100ab87c043fc20681020080a0402a607510da880c4402c501578500874040e220ea102008240416a209a101a883c043a22015680cbc23843d2201110ea8835420107055100414064e12a2015080c7c7244021d018b817082b82021f0e2100738043c0c410187808b87c02021f0a0107b082b840b8202e104e08738419c2010e8063c240439021e510ed086b8419c205c101708218415c200c700304060e1ca21b010328405fe3a0200c1052883e0415420b41012883c0400a21c5080bdc0c0400820b1103f0805de3e02017386c087e040f020b8080b3c0c043a020c410dc0875041f021b0102c0831441682018104a08057c3e02068100b3405be0182016b87c080d0202cf090101408054c37c20f0103208058e08a2085080afc3a8402b7016104804055e00a21f9080a9c740412020f910df0817841e01014f844883c4202970a010710870041ec2040100a18051e3922062080a1c1e4401cd013f87108039c0cc21b91003082e440722013b808087642026f06210099c17041ec1012f871081d841b2205c1017083d843622062100308288401cd012786b0832441e21008387108020c0b22099100c8818841ec20ae102e080b843e22076103088738419c201270095c3b040077003b008d4049e3c4208e100938028e3fc21ba102708028a024f0a010f10801040236008b01c083284024e0ba1024887a441b02011103f083a441c0200a107f0835843c220c91045081a441e2101278f1080e84152206e08041c7884008200ff0049838041fc200830091c046c07020c4105088009e004e008b8180874040682052105c083e043602078100608090416021f8100454046e06021d010dc0875041a820f810d80815040b020b4104a08050401171f010e20879040522008a8041c0c0400820ca10e48832443cc20083008d8238402460d81056087c0414c2004e8091c28041c42009102488188417420f6105708170405c21f1103b08738419c20d610ed083c44112204e0808dc0c041c420041008d836040122062107b0817043e22076106b083c440e221f0102c083e0400f6011f8dc083b0202370301002082b043b821f0107608045e0b0200ab87c086e020107030101a082e041f020781012087e043c8200e10f804021e05c21b108049c0c040082009300478021c162207e1025087c041b0200a102c083e0404821c410f2080c443a22008300554044e1a2205108041c788411c209110088878441c22008300f0817040c210087802080e0418820a11004383602021f1da1027080844382208208085c3c041822041102a082042011f03010e8080d040a420b8107c086c040f0200c1012082c043f02008e8045c068401150087802080044010d00ab822083b0201ff1d010f10801043fc2003b007f802ac07420fe105d08380437420681062083b04120207e10df082f84020e0f810120871040c820f0101f082c0415421b010f70814843bc20de106c04041e3a020b4100c08040e1e0205e10540403fe12821b0100e08038e13c21c408077c170403c100ab8055803bc01c500fb8f2080d0401ef0f810120403ce15421ee08077c0c041c42004104708210437421f610e2082e8404820f8101a0836041dc200eb83108039e0cc200610370821840b821ae08055c2b8405c21ce106708138401c608e10dd0802aa01c7007b07604037e1f020180801dc6e0400760f8105a04036e0c820f00806bc3b0401c208410f804034e3ec20d808067c28041ec20c6102e0871840ec209c10db0809843f42040105b080d8412c21d6106b081582017f0a01071087e84104200bf0065c1e840802096103104031e1c420a6100b08798417420e6103308188201870a61000f402fe1c421c0101308170438c209c10430831841042006103d0811840c4100bb805980182016f08610030402ce1c421fa1041083e84015f07a10310402ae3b420ba08053c6e841d8100a385d080e843b41009f87c08160201370e2106d0816840c41009784d083c02012703010e8086e043a820d4107c086c040a82058105a0825040282003b0047c71043c821f0100d083a8401170f010fa082402010f007b01c08010c3d420ea1035082a8405421ca08041c3284094208a10050401fe04020fc10f9083c840e41007b8e808010436420b210190874841a4204410ec0836040682052107c086c0404820b01003bc71043c820921009083c0200e71e21071081884144202210e10830840841006f80238208400421fc08035c08041f8207c10de08000200cf020105e080f04000100638020877041b81005f82e08270200b70301002087104048201c100a083e043602054102c087b040682094106a087c0407020ec1036082b043902090106c080b0439820cc102604015e3a021c8101408020411820f008029c0c04018202410140839043881004f82c081c041f021b010060809041602004b8e20879043a021c810140829043e820f008023c3d040e821b408021c0c040082003707c081604168203410f80800ec0702003f8ec0811041b01003b8180874043a820d410d8081504128201410e20879041c8206410480829041e01003781808090437021c4101c083104088208410019c7c04005f004102c087e041f0207810dc082e04005703810013c76041b010023818081604130201810f8087a041d02068105404007e06021d0101408720419020481000dc2204010200178f8083c040e0200138d8082c02001f03010e80834040a0209008005c04043c0100078100838040c0200008001c280404021c010600810041002) (ReplayFast.packedGroup 6 0x62107b0831840b821c6101848098408921d09039880ebe1092040081d5c01243be103a780558060207470201006880e7e3f1203508173c08041f820c010e0480b9c0001039b8f98828c2042f02170e2040e5e3802018901308170402021c6104308102418c202b68163c0b1c03110393870480c5c01a2070901c7c0dcc3961035b8f10838841f820f89017f817041de207d1043086dc4384200610f848288417e20789031083f440fe20e8901ad40e2e1c12036681c3c3e043602058105a08250400ae1f0081c1c00043be20ff10e3086fc20407020305004002e001607f081bfc19841812037b831086e243be1037785c480e2206e7020107e0830043812030f81878000206df0a010ec483624080100db806d87c0206d70a0102c48262408010367810083f043802018902e08040419a21e01020480c5c01a21cb10189c0c4c000102df82e080b7a06c703010e20879043d12022281afc3a241fa1035b8080810243be10357838480d4e0d121df081a7c00041512035081a5c2a843ae1034785008382406a21b5101448722408010343812882a843d41031f8668817041ec2022b018f40cfe020203d0819dc75041d810337866880dc4066705c1029883d8438120d31015b40cbe19121e408195c6d4409121cb08193c0c0407020ec10598832c43e010323844480222063f0e2107b880dc4020205310dd8834c438421b7100308288406371f09031040c5e1c120f09006840c4e0e12030f8d84877c206170b09018140c1e1402020107b081fc418c205c100808718406121e01013080c0e3a120d0902848242404f502ff85008388438020f610e0480adc05f70391008086ec436e21c21008487824080202f782f88188205e7022b015b40bbe1c1200d08175c1824141102e78104877c205c70b1101c040b7e10c202db80308724417e202d2816bc17041ec21c09015b40b4e1c420fc1033083024059f06210165c77c40fe202c780808102205870809006840afe04021e21000487fc4000102bb8600878041fe205c100808718410c207f10df880ade1c420fc100308724417e202b3831080abe07e21df08155c37c40561006f815881c82047f023f02e08724400dd023f8500808fc1c4102a782e083bc436e1006f85008388438020f610200818840de205f104f88708403e21af10170871843de20af10648801ba047f0ef1043086dc400e200610378828843922023e8151c6bc438c20af0814fc02c4008d029b8f1080bc439e2029307e840a5e3f220f008149c1f4417a205c1008083d843762022b003840a3e04de03908145c3f4405c21bd08143c04cc0fa1028382e080b8419e20d91013fc13c41ac1022b8710823c40455027b8000803c40801027780fb83d8204e71c310fc8409be02021f708135c04041ee10267803881dc436e10263802882dc204bf03710e584096e060202410eb8839c41f020aa103c0816041ae206710f80815c412e201710f384006e0602001b0e804095e380204008129c30c4005605b106d8831c4049f1c7100184092e388202478120839c41f0207810098819c403bd024385008388414e20271011fc18840802023b8630808de38c202608119c6c043b62002a8117c01043f02022f03c082e041b01022f8618816040e0201e307c086c0438e203b10ed8800c418e205b08115c11c40c4102278f208088e0d421f00810fc740438821e410438806841e01021b812087102042f09210780407fe384201ff00384084e0b8208608107c7ec43901020b80b080a02040f0a010f1081ac41fa207d105e88170402021c010dd88708404070fb103d88100203ff0bb10200407ee1402086101c88170402021c010dd88100417621c2080fbc170419a101f3807781f4203df09210e20407ae1d220b3100f3c36043ec21f0080f1c16040e020f810d8080ec43b6201df8015836c201ef00f70e204076e005605b080e1c26c41e0101ab871086b841ec2062100d887ac40dc100838f108388407820f41004183ac40d620ab10019806ac174201c300ebc26440322062100e9c3d8415c200c782e080b8419a20ed100e5c0ac4396101c3818087884008201c307e887f441c62011100508072c1c0201bb0250823841962091100178043c3e020ee107508360402de00c680e5c28041c421c9100978072c039f05c104e08218400c2066103108043c15c202e10258822c416a200b104104072e14020e2107b08052c038f0621009f82d843ac20d6080e1c28041c4207d105e8824c40b8201010298870041ec21d910698801840cc20621023087e84037f0b5103a88100203771d010f1087f441c62011100508128404620c410dc087a843a820f81055086c04168209810098809443c620c1100158714414621be100dbc7cc41e0101ab80cb8067c02c60a010f108388400820e0100d9831041d820ca10ee087244192201ab07e881f4437a20bd104988170405c20101029883d841e620d910ec8834c40c420d61003081e841e2207310eb086cc2035703010f10801041c6200a10598811041b020ad1029082e0415421b0103c087b8406621f810f4087c040d0201aa80d9c6e041f02098100c087a0402c201aa80d7c00ac146101ab8f1082a043bc206310e988044400c21fd100d3c34c41fa201a38298824c2033f1d010f10838840b22099100c883b040c421b810ea083d841f021b0102e082d04130201310f1881f441fa21fd1071880444014206310015828c404621c310f408066e1e0209a10083400ae186204310418800c2032f0a010f10823843d2201110fe883f440fa21bd105e88170405c201010e00807841b2203d10ec8838443ba2040103a880d441ba2069102e8835843f4201970700400ce3c42004101d083f8417420e0100b186e840922017b001983a8402b600c104a083e04360203410ea0800aa00271d01002086e0413a2038100e8871443da2005106c083c04002605208019c00cc0601018b80c583b4202c7016300cd831041d8207e102208040a033703010e8086e043a820f810d808160418a2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf8102188144a0a071d01000c87fa43e62050307804038e16820f008177c3fa405dd04b383f480ca437d20be8808fc30c40ce20e69008f4154e008205810fc08154c03c60f8103c0820c418d203b105c0812ca048f004101238248401c61c4103d483ea404820e71006983e040f020d810098819c4095502478e808010401c607a907d4813cc01a60f0106c0804843c9202470f20416be021203e90db4416ae3c2202f107e84076e3bd20f69031887a441bd20329039483e0415421b810568800fc0a4d05238dc0835040a460f8102a081ea402620ba900ed4169e00820581038087e041f021b0103c080ec43b620b810015800fc1b62055302d8831a4095d05a382a58022208cf046701d84167e0bd208a082cdc6da41fa1059782a587902044f0b0107804038e0b0600e301134164e00821b8101d880e04139207e1026b400fe007e004082c5c30c40682052107c086c0407621db100158162c006103cf8020809040b060f810ec081104079d058f82c087c02004f027104f4813a20087030100208010c070201e900134162e1c9205708113c0c0407be058301134029e014e03e682c3c74a43dd105838120839c41f0207810098819c403b5057f8f20815ee06960d7082bbc6c0412810573877481ba20adf02010f1083f0435d20ae907e8415ae0262003082b3c788405d208e90e744158e14e20ce902744157e3c4208e904504156e3862055784a8879c2079700e902d880f2c3ed105538618816040e020f810d8080ec43b62050f8018800ac0a1d054f87b48126a0a970241073883e040f02013103388151e0056057082a1c280436e2007103b8814fe0ed20400829dc080c36e2035b045486da20a6f02030db8414ce06021d0105b480da43ad20d688297c01040482014107c08150406820d4106c0814ae09220ec08293c7a441d810523802086e0409360f810f2480f3a0a3f02c106c0413ce00820b410580879a41f021b0103c080ec40a420e6902794146e3a0203410568814841f020aa10d80803040ad20b01027b83c040da20a08828bc25a4006101838180874040b020b410f8083c041d4201690e288060c3941051387d480ec40b61034381c080d0c38a1050f87d4816c20a170e4900184141e068200d307c0810c407620db08281c30c416821e6907c081e0407620e69025f819a209ff04f707804126e3702049b06a0413ee001e033b84a08128c36020491019d413de37c209008279c36040957002b0255413be19a204db826d8034209d7038b0273c080c063d04e387c087b0209bf0a6903f080e0406860268826dc38841f821b610e348131a09af1e4906c04047e0062002b0634836c20157004106c0802ac023e03408269c3e04026104278e80830c408d2086900348109c074f1ba1076080e9c150104cf80c8826440c4104cb855087ea2098f024902b04130e08ce1b808069c30c40682052107c086c0407621db10015800c41c920db08207c25040946040f0d8087d84067502e3802082d04160202e307c086c043702052101c083b040fc200d2825fc3ea4006104bb8fd882402096f0b4101718047e1f021ba1008f412ce0b6204af83d48360209571e4906d84129e1f0200c1022b4128e008200c104a083e04360203410ea0811fc1b01049f8dd4800c209370f8102a0804c4175201de824bc6c04128204568249c7024081205c1008083bc4031204868247c0ea43b51048b802083f041b52082906088117c38a20b710ef8816a4135201a88243c38843d521d29075481aa4155202a90e54832a4095202030e1086dc414e208a903104120e01620220823fc1f840701047780548334408ed047b8d88834c405c205310f9480dc408ef0f290390411ce0652046f839483e0415421b290594806ba0227011302b0411ae10c2043b02e080b9a08cf0f8101944118e3a5201210f2087e443ae20aa107a84117e3c420c090694814a208b71d010fd886f8412520f4907804115e02521e2907148030a05c7030105a082c041f021b010dc081c0405c504538364818a401860a288227c70243be1044b815f872c2088f1e2107e080e8400521cb103448110e04521df10e1480b841851043f8398810a2087708610698817040a620c0101b880afc01a103f381f9872c401a20a490404810de04020e2107e083984061f062103f8804043c0204090187410ce149203728217c05841051041f8f10800a4057e041f0030410ae3f920fc88213c104c0f92040a8211c170439a1041f81098300203ef01f70e584106e37c20f008209c740418621bc905e480f6c0825041785008388410c2039102e08040438020f610ec8810040c420b5104c8827c41041041381808010407020ec100bd82c440b921cc10f8080f2415421dc904a44103e060200c104a083e04360205810ea080b8a0157004100bd83604070200ab01a04102e06021e21002080fac3e02058101e481c041f020aa10d808030404821b8101d8877241b920381076080f9c1942017b02508238412220091016081724398201e304e486c8403921ec9076481b24159202c90e6483324099208c901d0803243c220901014087ec43e920f4903a480fdc07f60407835886d24057e0b490600879040b821d11030880d2207f70e2101fd820241cc20621016982b840fe202e10080833843a920d4903704100e1f820cf10d70870241a921df101ffc30240dc103fb81f981c8207ef054904a440fce1c420cd102e083d8407df0e61031040fae162203db01c040f9e07020ec10248805ea07b703010dc0875041f021b0102c08250407b503df82c081c043f020f810d8081e0407621db105c080f7a07c7009b00a483d8403ee00d081efc0104186201e30015879241c9205b106c0831c4006103db8f8083a84120102e3817187c0207af0f810d8086e040e02052101c080f4e3e020ac106c040f3e06820d8081e5c2a840c9103c787e0833440b821c0901d540e0e04020fc1040482924070503c38dd087c02077f00d101ddc09243be103b78e248312207670a010710826440322) (ReplayFast.packedGroup 6 0x1b11035541bce1ed20fc902b881c6437d106c38508836020dbf06df0f104197e0cbe024702c881b9c007e1b990fec81b0a0dbf0ef103e886d8436e20fd103c4815820d871d010f1081bac04821d7107c082a841682075903f4804c41ae206c300c9c17041fb20c0100f0805640326006b03ec83c04124206df030481b1c141200990dec8188c0192089880c9c08043a021e2101ac80b641e020121025f8026418320193036d812240452047b0030412fe186206c7030f87fa4097d06ef831881b1a03271e21060c87c620d870ef1030886d8436e20ca102b0873c40f120b9903618189c0e3201928375c0c043a021e410e2081a840242092104f08005a0dcf03010e8080d040a420b8107c086c040f020241058087e043c821c410490827840daf06d7078041b8e0c820bd9050441b7e1eb205e10f9882264013206db81ec835420d7703010e80801040aa606670f20871040d4201210f80819040d7502538020809041ce20f8103c080d04026206710015836c404a61dd906c041b5e03421f008369c3004018e01988197c74040182094107c086c04168201c1019783c0204971de907b48092a0d9f0dd906c041b2e146205d9001841afe3a2206be8363c77a41ed206270e20809041f0207e9019486fa41f9106c38e88822240d7f1ce905cc4197e0bae065e835dc3c0416820b010f3483e043602078101d8814841cd2065b8015816c40f520fa903514199e0082024107388160c1f02078103d483ea4068206a3808f836020cbf065f0351829240cce065b035bc01ac1802019902e080b841de208610e148102a0ccf1e2101ac8199c39b209d9060c83244140205e702e083bc4138208610e10801843a32022900ec83e64020200470f6c811be0162079882f3c28041db20159011480184362203910170804040db204590f2c86ec43b221c21056c82244016205e707cc4199e19220667032c41a8e04021e21035180b6408de06b38359871640d2e1c61002c83f420d6702010f1081c841be20fd103e88170403c206628237c28043c4205590e6c832440d5f06af02e083bc43b320cd10db88708436d2066302d78336409a202e1023782564080106af85008700403c201590331809641ee203710170804040a6204990dd8834c436d206ab8db88708400c203e9011481a9e13d204008331c08040e4204890f8c802640c4e06628309c27a40c2506a3832d81a6e0d2e0721034d80ac20d3f04d9020041a6e393208d902e0814c41de20861006c8102a0d2f0cd107b880dc40b82010102988056437620d310205c708400c21f5901144197e3732065f032d83d6419220659031f8102a00df0c0100cc8170405c20cd10768801ba08171d01033f83c0418620481020580f3e0c821c41012080f3c1f020fa903ac804c4006206938dac828220817008f020541a3e16b2068b8e74837441231065f81ac8197c0d0f1d01031f819fc1e01068382e0870020cff004100908790404820e7101e783e040f0207a907d480d041b02003f008f419ee3ab207208333c0c043a0200410fa88199c0cef1b9902d3818fc1e02005100908118c3c820d59012080504079e1f0107c0815040f52034106a083604007e1f6107604199e14021e210333819ce1fa207d105e8824c40b82010102988700402b21bb1069886dc4384200610114827a4080203e905cc808c4111206368333c28040ab2066b02e083bc40c221d9904e08708436d21d19031b8199c1f320959002380b8401621f9903cc419ae380201590335419be0f321b408335c28040cd602e100f886c4436e21c210030808a413d20401031b80fa411120b988335c796409321b69031b8199e140203010e80874440d420121072c83c040b5e0b01020086c043fc207010f804198e04020c31024487c6401321de907b4871040482054b07c083ea40fd203290098800c437d21fe907e44196e0cb6065f8648819620cb70a59032d414fe0de2053e832dc08043c420653032d8193e0e420cd1012c83dc438b205c101708040438c20c01062c8116410b21bb1002c801ac0d320fd102cc86c6405320b99032b86dc40c361b98832dc78841492006b0600806640b8202e10778876640fa209c106cc821843f320fd10030874640cb61b990db88193c3841065b87cc86d040f3202470ff08023e011e003e8329c194c37320643032d417de0bee1fa0832dc78840332006b032d83f443632061b05cc4196e0c9607d08329c192c0ca50657850082d84084106538500808043c4203990778876640fa20d99043086dc438420fd100308193c00d60a4902cc86c6408420b61014c81a640c8609988327c280403321e010f4c80b84020205310e14806241d320229034c827a408020b61054c816bc149202988325c17040c8f1c9901584190e05c20ed10158418fe16021b010290800fc05c5063b850082ec4193106378e808790404821d7107c082a8416820f51078086f843f2106338550875c43c81059b8f10807c4376202e100808126417a2059a8237c238413d20271044c802643bd20f690318837a408de04b28317c280438420bb10038418ae01320627844481c640c3d062386a887c6404e20f18830fc77a41ed205a2830dc22240e3203cf0f204185e36320fd08309c16bc0801060f82d983c020c171bd10303c0b84163205608301c0c641fa105ff8500817ec0b821c010600801ac149200d107b8804043b220b91041080d8416a2040082fdc270419a20b9102fbc746401a105f3868c810020bdf1e19028c417ae10a21f0081a5c35c40696008882f3c099c0de204210410873a4004209188133c099c140105e381b0810020bbf1e410e20825c40bb709e10f804175e0b22024682e9c23443aa104cf8267838820b9f026b01e84172e023203510fe8878620b8f0e1904504170e1c92096882ddc78843fa205ba82dfc7644172105bb8500808043c420e21030c8286404321c1900008306408320e1082dbc6c04103105b387b487cc43f920de88255c0c0400820381076081244374203d28289c0d0401a6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f090ef883f4400e20c290fac80b843852022883f3c7fe4099704cb052841f0e1f020e8483cfc08043c420fc1034283f6418020a85076c80a1403c20f610e04877c40f3e07cf0e588096406e21c590170814c438c21f290698801641e520061018c80d7a0f3f0a010100878841c420fc10068810ec04b20f710e2c80c7c0f3e006101708040438c206890e4283a24181203f10f2c81264190a1bb1002c818841fa21f0906888099c00e20485044282b64010a07c3016c86c640fc71f05031141f0e040200010db4870e41e0a0e5883e3c3ca401a104c78100878841c420fc1026381f2c058e1b4903e381c1416420321028281f0c0b8206110db0815843a521f09068882d64014208890f2081f7e0aee00c283e1c280438020f61029f81f0c072201010dd8876440a861c2103edc7e84104200b10151c2d84080107c38710801840f8601010d82815843e12046102a180a8c3f41053f829f828020f870e210dd882c143b2207c283ebc388401521f2901828170405c205310e00807c43a0a05430f8481582058f020107e080344396202c703e9c34140a0a056f079486f4405c21f288163c3f04058e05c10e04809240f9f02010f1083f043be20373034487ae4063201a7003040b1e1c4202c707e04044e1f8207bb02e080924022507bb8e04808041f8200d10e5880a3c3be207bb01734131e14020e2107e082414020a1e05070282e44138206050ec88170405c20101060082c641ee202bf0263803420f97031f03b481e9a02270e210db082814022507c7871080afc083e0c010f008170402020ef1010282704031207f103e1c150c3e120621051081e840c5e1fc105c841efe16c21fa08163c3bc436c208610030809240ac206890f84877c4058e054283ddc37c4380a070f0137c09bc0a21028f87e081a24180a00610147810120f4f0a01066880c7c0b8207a683dbc2014000a1ff883d9c0c04008200c1052883e041542058104c080d0404a21f0106088360437f20bf90534807420f5f0f8103d5c09043c8107a783788095a0f070301002081e8c1f02058104c080d0402621f0103b383fe40ff20c1106c0800ac37f20bf901fc829a403a20251072882a8436021d710324877e40f0507a3812081baa0f3f0cd103c380c7a0f370f2902e0802a20f2f1b6102b041e4e14c21fb106fc41e3e3c420c2102fc827e20f1705c10778870820f0f05c10e0080dba0f0706a103d4802240ae201f90f7c41dfe1242008883b3c3be4030206f907c841d5e1c421f090dc486dc40e16075f82e083bc208170a01071083f040492040b061c86be436e21df1038183bc208170e2107e08102c38420ef10dd882be40b82010102988300402b21c0907b880be43be20a79013c871e418f20879003c80b243f720fb903dc819e40ebe075703b980e8a0eaf1e210035827640451040b8710828843eb2040b0db881d5c1de1040b871083f043e1202cf053c809e438f20c79043c801e405921fb907dc8102c0ebf075f0f744102e14020201020581dec00020a490fc481d9c0ac2010903bf83464004e05190211803e20eff0a0102008700412b205c101708734419f2074e83b3c6d84163205c1017083f6401f21cf903b341dee14020c0100cc878040b8202e100808734419f204f900c48009c08020dd103a740b3e1c4202cf07e041dbe020207f08205c080405b20df1047c81d8c1c12040b03b980fba0ec71b5102e7872c20eaf05c100ac808a208170f290f9480b840815073f8500808041c4208610d8880e441a6205c10170804040a621c0107ec830041db200f907b0870243ef204590f2c87bc41ef203d10dd8876440ef21f7101b886dc43842007f061c832840e7e075703b1817bc0ed6076f03bbc7ba40ece0df10e5881dce15620f9883b3c0804000200270fc481d3a05ef1b790200822a405ed07638100822e40ec60ab903b381dcc035f1ec905bc80de40ac6071f0f04822a43af20d7902bc808c41112071904bc805e41ae20f810550804c43cf201ae83b9c1dac0edf03bb07e041dae140202010390837c40002002702008374415320e7883b3c38841f820a79013c871e418f20479043c801e405921fb907dc81ee40cf21bb902c38197a0ec70201071083f04396200d106f88158c0eb60a79013c871e418f20479043c801e405921fb907dc81ee43772075f82c382ee40cbd075b871080b9c0e3e00b90fd0824e20eaf0201071080ee43b720563018d41d4e0262064902a3415de0aee01c083a7c14641b721e18839fc78841f8205b904dc806e43d720eb9069481ae40e421cb1055c81cfc0bde073703a5c0ae415621cb8839bc38840e8e06210dc8817c40e6e072e82f7c280404020e39065c814640971072f8100800040e5e1f8902f741d1e14020201071081ce4017205e9056c810e41e7200b1068c80004008e0f090fc4814641071073f8500808041c4208b9039f81cae0c420ad9005c817a43e720f3900588011c0872072a839fc38840e721b9102f881cfc0d8f1b39059c8072406721d39069c81b1a0e870301002780a040182094107c086c04168201c1010fc7104043e05390f8041cfe0e6e073b849c81cba0e6f0a0101008008402721b410f1c82d8408021fc1071c818e4192207338e74810820e5f0a01010081004000203e90784828e40e35072b800083c24107107278500808043c420e21061c80c7c0e470621039083d8415c207f10630829240b8202e10080871841de21d9903e8808e43c0202610e1083f44000205af0200813641a321c38838fc28041c42086101c88170402020f610dd88188418721b70838dc10e4107107178fec83ca2052f1d010044809043ae20f81055082d041ea202968389c3884371206208387c78841f820bd1001c83f420e170e2107e0870243be2056f05e887c2402021bb10db841c1e1c420137036f41c0e0b821c0881f7c3884063e007f01f781bfe1f820f6103f881704020207d10204815bc0755040b8e14807c43622040a837dc304416e106f7850081b643cb2068e8355c280403e2) (ReplayFast.packedGroup 6 0x43b02e0814c40e120f0901c7c0dc4071d08a78748824441b010303850080804060e030b015b8702408121bf102e08040438c2030900c483fc40605030b85008080410c205c502e08718438020c0101854017e00be08208451c38841f82006101f881e843be2082101248764404d600d0826bc01040a2604d6844fc09241e5103af84e280eba0227011300684226e1c420fc1003083984009201f701f881e843be2070302fd407de1c420fc1031080b3c1ec2068900fb412be0b620db10160812ba112f01c5026d407be0e321e708445c0c0400821ec5076281b14158a0321062280b143b0a0883044540ace1cc2004901594222e0aa2098504498222c37c201ee8449c28041c42086101c88170402021c0107b086ec43b22053f0e1080a7c0c4205f10dc88100406c2004680f7c740400c20e610662801243a6202d30262805843bc201070f7083e041542024104e880f8404d20f010e62807ba111f026702004222e3a020c310030833141cc200490e9880b4c03a204c504e8823141f02054105a080604026200c50fa283d140bc21ba90780800c40242088783a287e421107074104c24136e368a05510263816440e820b450238823c409b5087f85a082c043cd20f810d8081e04076205210734821ba09b70667026d421ee1ec205c101844199e06021d0101a282da406d21d2903338022209b7000b026d821de3a520246826dc3884188a062107b0817043a8a0cd1041c8136a10e7000106a2837c41fa1000b87108200c06420c450ec281884001602be8033c38840b0a006700058188210df00410e948196a105f05450d80877e210071d29035d403ce1f2200f305944131e098e08030417421ae1bc20a1107c84219e128a0030842fc01440242085e8431c3f043be205610e048170436c1085f80a287e4210b7060907804145e186201310f228145a10af0e21041386dc4103e08538f8481e5a109f070f03d3420ae04021e210698811ec0a62093101b8820ac1fa107a781008788417a20e4507b883f440e4203190794420ee1f02056a8417c08041c42004107e0820bc0fae083b00308211c0ed207a7029f8700412b2018902e080b8402020645030881f4436c20ed10f008102410261ae9038282c8406420d050282824640ac21d29037383b841a2206eb06c0873a43c9200a1038c8152a10270fc1015f8204c10970fc1041f877c2108f098500c28125c10871d290375420fe04021e2107e083a240d120fd1023b820ae06320720841dc2804060208610d8880e440b8202e1008087004050a0f610e0487964376207790fb8814fc0782098500c287ec4092e083b065082ec408021fe1041587c040d420a450e5080a8415420a51022b420ae094e0580841dc28041c420071013381004010a083b0dc48188414e2038906548157c1a7206038254822243c81083b871083f043be2083b0301818840dd60a710415420ee1072043903758091410570d3906544180e10721c450375815e409510497824b807020faf07850622874a408a706eb00e086c04128204528417c28041c420fc1041781f5c120a01050f02838140b0a004704e0818143b2205c101708040418021c99058c83dc4057e05610409c26e404920813038741f5e1c420fc1018f81f5c00c20603039c8209c144205c10e1083004393201f1017082c640ac20505015f820aa0c47044504224180e04021e21071083f04103e07970f848344436e20ef100f88170405c20fd9060080784008a1e590f948180c00121ff10fc286d24057e0067038283e1402720b590ea8802840c461d29041bc189c022107d78f108218407220d3102e0804040a621c01060086ec43b2209310db8870840fae00090ff88019c0546029f038f41f5e1402056f040781f5c1067071f04c2822a41b0a04a90200815e413d202710654810bc14c207428407c28041c4200910dc8817c414e2040101f482d84008e09850654812a43f620d3904448790404821d7107c082a84068202510407420be14020e21059081e14030a031f03eb81ce40f16082702e0870043932082b02a1c0e4402021bb10ec88150a10570e2107e0801841056060a83ebc3884103e079703eb80a7c0c061f09015f86dc40ebf075f060040a7e10c2039102e08040438021bb10ec880a7a0c0702010f10838841f8200610f8481d5c36e20689074486ec40e420101079482f440c05082b812480fc4144207210e1086ec4020202ab03874209e1c420ef104308208e38420a21003041e2e1c4202bf020f830041442078a840fc3f0413720505040dc78841c420fc10dc4800e40492062107b082b840fe20c6102e080b8402021c610dc283bc40fa204f90f008098436e21c21015f8205e0ed60fd08409c0aac0e41080f8500838840082086101c88170402021c010dd88764436e21c21065086e440be2040101f482d84008e04a901188360414d20b848305c3f040c16079702b0815bc07e21b610405c1c0c3be108078170807c205470a01071082184072205c100808700418021bb10ec88019c0a8705430e1086e440be202a3002340a7e0a86029f0e104200e070a1d850e9481f7a0f070051078041e5e1c42062107b0817040f2d029f8500838841b0a00b9014f810020fbf07df0375418be36020941006141e7e3a0209a10dd483c0400a20a308263c08041f8204c70f9083c8410021e8503e582f02098f04c702c281e7a0ff70607012c41e7e14021e21071083f040f3e09b9028281fec0ffe00d1021d833441ee21c5900308170402021c61001c86e243a621c0107b086ec400b2062107e8802441442066107ac818bc08021fe104c280614085e0a610e9481d0c0f0507ff812483f02055702ab010041fee3c420fc1000481fde057e0c0100cc8170405c20249066883b440fe702b10f4241e7e3c420fc101e081e7c3fe2041f015f830041fe205c10e30802a419a21bf103f7c3ca43be207eb834487a120f3f02010f10838841f82079f02e083bc40fa200a9066886d8410c200d10e58801841e520561034480c640e72)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc910db4425be3cca0e1081cfc08041cca039e8271c2724098204e301d8425ae14021e2107e083f4438720d450e44810643be2040107d2816bc18920665016982b6212a7024901b94077e0652072907c082a8407620b2900ef40c1e3832094e84adc256c12c60307047bc334404b20f7101b88170405c2010102988700408ca0f61036c80f443b2200650e848342411ee0953010c8133a12a70a0101008788400020953053281d8c02320e31034886de211ef0a010100834140b960c65047b40c1e140202010e58803440c860d0502e583194060d0643810083f040746021901d283e14099e0643057040e8e040200010eac87424061202650e328170405c2010107ec80e8a12c70c0102e080c2401520cd10684822ec01a105cb810080b640b961cb1006882f141a1203090132871940b8202e1008083f64180203a3823280e8a0b9702010f10833441ee2037102e0804040a620fd901e8801941a12052502e54256e140202010f108388412b60619055280864054a0c6504af8334404b20f7101b88170405c20101029883f64180201e102328011438120865079880f443b2200650e848342412c60967816c82a240b950963810083f04000205bb0eac87e941f4a07990d9881e94374a0bf10ef882a441891095f810083f043962031701c98170406121d090eac80004033206d3017081a243d721ce1067081b841749095b810083f04060e01d381d283e1403a604ce81d1c1b643de203d10ec880e8a12af0ea902d340c4e099e0f61057081fc4089605c10170804040c8a1cd101028270419a20cf90fcc87804081200d1018980e8e140202010f108254c05b20a490fc480e8c02321fd10f0c822443c4a1fc10d984254e140202010f108000409121b51008c838c436f2089102e881e6436610313810083f04062e031284a7c20041782007f013b8133a060f020101d98133c1ec20ae103f880c1c0b8202e1008080c2401520cd10db083b443c020d0904a787564396207210010822ea129f020107e080004178a1da5039080ac4129709b902b041b3e39520da502674019e08e208f103a083e64397205a5049c8019a11ff0709047f41a8e02c207928499c08c4094209a48069c6d440746048900004044e3c4201a501ad8044a116f03010020824ec116e002b0218804c401a60f810dc0824ca12770301002080ec412760ba88471c05843d4908df84a1800ac11be08e3002080904076200db02d882c043cd20dd90ee286c040f0205210351408ce0e020233046f422de0b6208b703674251e3f021f008367c1b3c008109438098876c41cd20f810d8081e04048207010f348036a11c70f8105a080d0411c600db81808740438821e4104b88322401b508df8020816043f020f8103c080ec4170208df02d8424fe126e0ea48367c36c40b621e490367424de06020041049b8177c04820141049dc3e040a82034106a0824ca0bbf05df0180424de008205810fc083e040f0202410dc080ec417021e4101c083a440d4a0d810f24827221267038100f583b0211c70e7103c08238a08970f6103f88170402020cd10f008112a125f00250299809041ce20f8103c080d0411c503b78710806c4076d092b837483f42024f0a010710830e4154a02a500934108e14020201071087294194a0e39065c81884094a042307b04249e1f02054102c083504064d09238060825041f021b0102c080d043a8204aa848fc103c0185091b87b08170409dd00ab80b7800fa0a57052b005541b2e18621b810ea083e04360201310f18800ac0d95090b871083f0400c202490dc482c9401a2062107b883f140202090a848bc190c1851091382a882292121f0e2107e083d8438120357015b877c41ee207fb0e42804041a22090b8fb880292120f08610698817040a62037101c9423fe1c420fc1005d872c411fe03928481c2ee4055108ff82e08270410c21fa10410801841f4207a1034480b3a11f71f250154423ae01a2043b0668809641ee2006102e080b8402020f2507b0870243de207250ec886c9414020e2107e0802cc11d6062101f8877c400920b25009280c940ba21d24847bc280404020d25029281004124a01188479c08041f8206890eac80ac211df05c104e08218410421fa1003081e841f4201f68475c388408c20d1100924239e1f820249050080804079604d3843080e440b82010107ec80dcc07a21d91016c87e24104201190f12878620797020107e080184113606890ef887024185205c10170802a41da20f29016c80ac2049f0c310194804c4049e0fc8846bc0c043a020345071282da406d20625051280894384a0c25046b8047e01a21f5103e48047a11b704610fd04047e3c42011f071883e24004a0825046d800fc06820f81074281c6401d108db846d81c6407961e7100158134c02f108db80b880f2e0e3203ca808fc35a4023e00890120875c41ce20f81055081e040682042506b88236c118600250471c01040b0608df8ee2837640d4508db8f10800fc104a006306108009403df071900a84047e011202410eb8839c41f020aa103c080d041ae2011f0f10800fc104a0c210012808c403dd011f80208230c004a02310f3881f143f8a0d810ee28047a11871e210f088230a11af0e21066883dc406e205c10080814c41ec21c090ec8834c400c208d70dc48188411460184846bc38841f821df101f8807dc08c21fa100c24234e381207ce83ddc38840f7605c104308281400c205110202834441f8a01f68467c1e8410410113818f872c40f760113014781704104e03ee8465c78841f821c090201834a43be108c7825081f12118702530de2422fe1d0a1f6907c082a84026206490015836c40b6207a9026b422ee04020fc105e280f14113d034f834881002068f020101a380d3a1167020107e08034439620709078480dcc0b82030904308742411660060845bc771401a508b38eac81a24115f06d30000402ee19a20f7101b8817040202053107b0876441a6200ba828fc37140a3d035787e08034406ae1cb08455c21841a62) (ReplayFast.packedGroup 6 0x8d48013c280406020e210020803543eaa0f5506c087c041dc2071102008090c3ba200270311c08ac0c420a13003081984104e05c103aa81a140c45002787b082b840fe205c101708040439a20399077881f4409f20409001381462144703010100878841f820a2305248285c0e42022b0238815241ec20ae103f8804540b8202e10080814c439a20399077883664140e04d1076886d543c2a1cd902cc80d9436320e15015881a640a321f05025482d5413460c05014c80c440e3207110662835440db60355027187c0411c2042f026b821443f8a0c5104c186f9214470a010180804a414c21d550253808ac08e208f107b082b840fe2011502e080b84020205310e6880e641de2061103e8808140dca1ce1027c87e6408121e1506aa8155412aa0027050fc6c9402aa05190ee88100409c2071101bb87c04139e0c810254879540e320e55032a8295404aa1c55062a8115410aa00550fca83e540f2a1b9505ca80e543b2a0d9502ca82654032a1e95074a81a54152a02950e4a83254092a0895004a87c541e2a07150d8a82c54062904a78509801843a6204a7050dc740416821d1507808182409020d1484edc052413b50a17852481c841f820a130030801240d12075681bbc78843c720515048a80fa406ee0fd08509c2804072201010dd8870840a6e0a71013881c7c1b0a04008507c78841c420a4903908281c0b820f610323808ac0d72020707308282e14e206208503c78841f8207d107e887ae413ff004903ab427de0e3209a484f3c1f2413cd018b80c58262a13cf1e2907148279a0f7709b903dd4279e3c420fc104f3816e4137209f702d2827fc14070f89024d4139e10ca03b684ffc27fc19a205c10e008139c09370ca90e548261403ca1ee500c28141a13ff031704ff8154a0a0f0f6901ef8141c093604f282a9c32a43952098500f287b94030a055302918144c127509ff81008265c040609fb039087d443f1203190524827fc107f05c1041f41cfe11021fe50e50420fe3dca0185041f427fe1db20f61011580d6c13fe082b07ac81cfa13ff0fc10030827fc18120e8901f882b64040d073f839f820aa13ff0e2107e0801841d12060b03d387c2402021bb10133420fe06021e210e68818440fa208610372820fc0a320fd10030808ac08e20ae103f88045405c201010298833e408121e150f0c8266c3fc209bf04ef80f7c117e1f010254804a40e321fe5052281f9213f70a010100878841f821eb90344827ec0b821cd101cc83bc40fa2086107e88018406ca1b19070a808ac08e2051905708268c05c20891067c8786213f70a010100878841fb20f6101158018407220d310080814c407a21bb10498870841fa20365028c834643c3109f78f10805240c2a05a503ddc08043c420fc10089872c401a207bb0143c7ae40632009b014383f4202270fc1066883dc406e205c10080814c41ec21f7106988026c080a1c8500304276e168a04eb04ed8044a13e7090b0ef8427be3932098a84c9c78841f820149030a811ac01a209930165c0824059509e7850a83e6413cd04f381808010407a70381076082444196203d28493c0ec4124e0ba88307c2d040652060e84f3c0c043c42004102898279c042a0ec502f282794158a0f6507b48119c1bca0e3102a7813ca13cf09e704f5c079407be05230f72806141952093b802083da40a06093b04e481ea41b0209110760424ee3a0203b107c082d040fd20329078087f241f92093b0df44279e3c4205a502798278e1f121ca88279c13cc13be1fd904df8061439520997010180c7c07be0513045f8278c13af0f6906544278e19521ee504f141d5e1f821df10e04810240b82010103f8808ac104e075701674278e0a0604a901808740400820c31038c827240762064907c082a8416820759077c80ca402621c15060a83c0400561fc902d98278c135f04e3020a873043e020d81040a800543fca0fe503f286f9417ca09af04eb4278e1862054901f281c8400621f510ef2833143b5109df8180801041d8a05e504f282b141bca0f6507b48119a09d704eb018b4119e0a06071905f48119c139104f381808788400820cd9070c86c640ace04f300efc3b140bca09e5056283d941ed2050300ef82fa209e71d010654872a403ca1ee500c283da413a6099702898140c04120203018f810ae0e420549021587404008209c906d881ea402e2002b06c0813cc08e60b29078082a843f9205b30772873040981056787e080c5c19a2025902e080b84050a1c090f2c80e240ace1df08215c0ec41f020b4103f480ca41e021be902154276e040609978e00825640312026102e080b8402021c6103e88334410c20ed10f008102418c2022b04cb4275e139203b107c0804c40056051684e9c78841f821df10e04810240b8201010778818440fa206e500c486b941fa2020301c480ddc39d208a90f1c4273e3c420e190d8c873a413970519057283f42138f0f69001f80d040e320f8102c5810c4138703b102b8426fe06021d01002080b9439ca0ce502728239401ca071907b48272407620f8105a087b041e021fc90fb24153e060200410f6283b141eca054f03b2426ee3a020b4103ac828241e0109b78e8082d0406520f010f98837a213671b8106a083e040a82013105d4800ac36c909af85b2828221357064b04304269e1822026884d1c280408020421068c81992133f0699014c4266e3c420fc10ef8878e40d7203890e744265e00c2081304c5829240e41035387e0803443962020901a94264e0292009b048581eea131f031901af80b9a13170fc1034480ac2130f09870f104009e140202010f1083f043f120e1901b2875940e420fd1020087ae4004e1df1033282fc4084109878fe8838c413f1034f850086d4406a2092501a74260e1f020d6484b9c280404021e2107e0873641a8a1df1079486c2412d60a6504b98146201e700190079800aa12ff05650e8440dde0cca03770450425ee3c420419060c814641fa21e6500b28090c1c21097384b9825de12ca0165034f8199212e7)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc91032c801440c6d00c781008031c05b20a9f0e00825640b8202e10054833443f3200d1053783e640bf607168551c1f64142d00c7854f87004018e0958854fc14fc1f310a9b8780821c401110a93854987ba2152f1bb10ec881f6e36e21c2103ed828021527058705dc81aea151f1d3507cc4184e140202010f1080a2c065605c10e00805640be60101069a82f441ee2039107e8872c400c20489011486d4405f20531057c86dc40c261c2082f9c280407a21bb101a886d4436e21c2106e8817ca065702010e68833440655040b85008102c1517010100c480f44376203510da8870843aca05f28205c08043c420bd107b880e4401a20061018c8102c1fa109e78fea8279a150f07730f7442a0e3a0207d9052483c040e42092102f0826840a920a0884f3c1f6413cd077b8600817041de21b7103bd870820cbf065f0f74418ae3c420c2102fc818ac173105ff8dcc817fc14ff1ee9029a8298a14f70803053bc1b9c007d0a63853181f9a0a3f024100b58160e0082024100a0839c40b060f8102a081e0402620d410338800ac07020ec1028f836c214e71e2100618009c0c5e00c102078248c07020ec107c081964113208e102c0813cc013200c900f582e6405e21e1107e8807cc1aa101eb8180807ac008107e78f928200a0037001b0061829840fcd0a6f8500824d40f31039b8500804d43f8103638e808030c14c200c104a08013c1f021b0105a08745403820f010e2080d8c3e820d148111c3c0438821e4103208088a14c7003f0ec0811040682052105c083e04360207810060809043c6a1b81058087e0414c5021f810f80c02075f03af05004298e06021d010f928036c3c821c4100458010c01c206410720813fc1c6905ff8f10817fc14d71ea90fe8838c401320b9903b9829ac06b20f690531422be3fd200308531c298c124e071903e482722114f08a700204298e3a02003f01a082b440a420f81055086c0401821b2901d8818d416021db10780800ac148d0a6b8100829ac14c608ae8453c009c0c5e0381045383b020c5f062f0ea04298e3a020c3103ec81c6414c603270dc08750413660f810d80871c4168201310f18800c41e02002b0ef280e6a14d7003f01a082b440a420a3507c082a843602054101d881ca416021db1011a800ac040208af0e8081f641e0207c905074299e07ca09688531c740418620581038087e041f021b0103c086ca407620b010ed882e041e02002b001f87cc436ca0a538518871c43bca003082ffc17fc14a5034f868480d3c12fd0a57866883dc40b8201010e008300407a203468529c1dcc04020a4f052980a2c1f320a57052fc122439121cb1066883dc40b82010102328764414b7079904104295e140202010f1081d8c36a21d590e68873e407a202f902e080b84020205310d708119402b20b1905e883dc407221c3507e88034400c208210fd0808a40f321d19005881584186a1da08529c08041f3201bf05a88700412b205c1017087344138200a9066887e6401a21cb103cc812240bf60b910252810d41e510a4f810080004180201990525c170405c20cd1043083b4414461cb08523c7404186207c907b4815c41f520031076a87fa414620969041a87204006a09008145c08041be208f903b1406fe037e0a0082ffc080405b207d90fea8285c14020ab1049d83f54149200d1066883dc40bfe05c100808700407a21d9100df8178e14021b510fd0878940bc5093b8754824ea095f00410013800fc003e00c104a083e04360201310ea080754005604af0760424ee0f9205a7051387884116e05230289824ec09560b99004c822641c321b190e748032405161e58850bc279c0b220f990275c7404130a01e50f1487b94030a0e2902d2813ac02520a170e54832441487003f022082d5406820ad1029082e041f020aa10d8081e0401821dc903ea82c041b921f81078081d2409020609028d82402142f1e2107c48285a0a37030106d483a843e02051b07aa828fe0bc209450dea8252209d704eb051dc72a4144f003f0013c0d04132f0f8100608030a09d71e2107c4813ac132e020301ad81f24063e0b550fd882984004d0a378020836a413a20dd501d8828dc0ae201710239816cc14220a26851bc010418620da904ea83ea43daa0a1105ea816cc0e5203d5055081e0416521dd5001880f9409810a338020830c41b520b4101f082c043cd20f81055086c040f020dd501d881ca40baa0e690015815c40e3209d507d486fa43daa0031050887fa417d100278013828be1f020a2b806087202004f1d0102c082d040fd2032901a0804c41e02002b0240837e412821b0100ea8283c19520a1300138286e00c21d31050d4289e3daa1dc10f6882e1213070ed500184283e0d520a0e826bc78841f1200708271c3bc4376205c10080872641ee2039103908288e13160060802bc720400ae0a22850bc13ac132e0203018f8285a0db703010e4080a041d4208c10f804288e11021f008507c7cc43f9206f28307c183c3a010a1785248285c0e4209fb015880fbc134709a30e4c4279e13ce1ea9036a874043c420f9904c2807943c521ee500c2838a40b4a0ea9055481aa4395204a90654813ac132e0e190d8c8080c063e0a0f0243c04a4018600c107c082d041e0206090240826ec062205190e6880be40b82053107b082be40456048684c9c3aa415a907bb875480b5213b706a90e6a4279e3c4209e70fe883e6413b501e781808010407020ec103f082c4403cd09db83e48276c0b4a07bb00f2838a43c5209850fec87b94030a1e21071083f04395203df02898148c116e04ab01c0812a410520ca1070c86c6401920fd103e886f441262005902e080b840a621c610e4c879641ef20d310e2c80d2413e600610e3482c943c7109f386048262c05ce072083ddc3f04029207bb06688044c0b8202e7023583d84381203e304f941eee1f82014903dd8264a13b705a502758265c0406031f04ed8261403ca1e290f72806141c5203df02898009c144509a382e08209a14470cd505118281e09aa) (ReplayFast.packedGroup 6 0x2490794877c43c720c910744839640b350b2b810080dcc1be2070e8337c080405b2066f0597c00840b49066f82d28138c3f82066e8579c04e40b49035f8f1083f0417e20e1501af877c209c70a490271419ee04020d0904bf822ec0cf500c7850083884018e0c39030c808643832022104a9c2b2c12a5085f863a8217a16070cd1043082c0a16370c010f00817040202086103f882c1a018f00c7058d87aa43a52077b057182bca16370b1b03e482cba15c71e2107e0814141f0a0eb107c481c2a161f04750ed442cbe165e0b0f003a8761415921fb5057142c3e161e0b238d908348415fd0b0f8e808788418620af30610817e4161e03238de480ad41d4a1cd507b4877a4396a03230f6042c3e06020b0f043a82c8a161f1d01061882c3c16670469025a8332409920ad30ef480ca406470f81012080c8a165f077b059782ccc161e1e21019082cac1b690b338f1086c8416560b488597c78841a4209b50595c3e2415e50b238e808788418620b23003a86f24056a0d21057982c9e0bf21cd5058bc3da43bd20b170e5a42c8e3c420b230190822d43b0a0af30561c30840bf20ac28591c74043c420c31057186c8408d204b5056482bcc163f05f9007bc13243bd20ad3007b80ca216370b2101c28235c15e50b0f8f1082b8c3a421fb5057982c2e1f120c2102fc82afc0b690ae3857182c2c00fe0cd107b880dc40b820101029883d8437621d9106988018417821fa105878208216171e21057f82bcc184205f9058542c4e0ae2001906f44254e1f820ef10dd88170402020f7100688254c39610b0b858582aee07220d31021d804040a621f510ec880dc439620549055d87e8410420355006a82c4c0f1e0f690ef481304162f00f70f6042c4e0e32088903f2818ce0c661f688587c28041c4200bf01dfc1e8401620621005c8088216170fc1003082c2c1ec207f102258170402020689066881024077d0b0b8fec82acc160f08230581c034407961cb08411c33440e060ace8385c38840ade07d105e8824c40b820101029883d840e161bb106988208c0c410aff81e0820dc0ade07d105e88170402021c01054b420de3c420c2102fc820dc014100b380c5802ca15c71e2103bd82b8c15f70eb107c4815bc0fa20bd102e080404380205f28571c788415e60f890610822943b6a0719057142bce063e00d10579872c215c71fd905718334406e205c1029883d8438120d31015482b3e1c4208db056742b8e3c4200d10e5887d4415e60c2102fc876d4076a02a907b482b8c07970fc1012480f2a15c70201043080e440b820101060080dcc3b220001002487e8406b20fb501aa82b8c105f1c3103da802040fca082f0fc842b8e3a020f01051982b8c15ef08bf03f242bce1f8207ff03ab82bbe016e037283bdc7884376a007f07c480c7a018f02010f1080b641a0a0bb503ec8031c3d520f890610817e411ae07c9056581dec076a1db506da82d240b6a09b5045280c043a02004107b481c6415c60aeb857383e0416820759077c87b040c1e02eb0780807a43e621fc903048130414121cc10dec8205215cf1d0100bc80ec40ae209c9000c805c41466047304bc83c04194205b304708088215c703010e80801043fca02eb07c0827440762057104e48006402e204310015828cc08e6058b0594876c4036a0f01055086c040a821fc902d9815a40e02081107e4828443e021eb506c083a040d6a1ed106088282404d20549075a80cdc396102eb8180874040b020b4103ac8183c3e020f01036881ad43e6202ea83bdc74041862077b03e1c2ad4379202b50e6a83a941ed21de90e5a81c6411121ec103e1803a211d70f09047541dee3a020c310fec81dec15bf0cb50234812d415b704c9056bc33240e3208890f38805e41f0203290569c3da43bd20fc883bdc38841566077b066880dc411b605c1029883d8438120d310567c228c0c41077b8710803443962020901e5811ac0816073903bd42b2e1de21bb102e08040438120f7101c880d4c00c10ac781808740400821ec502f282794116a0f6506f281c641112015100bc835c415370f81055082d043ae20a9a8205c2a9c07e200610d8880e44087602e10080829241e121ef10dd88764408160aba8561c3d940c4e0de4855fc03940c4e08e4855dc78a41c520ab2855bc02d40c4e1f348559c12a40c4e0ca88205c28041c421fa1041087f0437220b61011041dee11b600d10e5883c240ef508db871083dc402021d91046d41dee14020e2101e58120e10c2039102e08040408ca1bb10ec887e84104200b9024181e62154f0e2100fb8188400c2021307b04031e1f82031f0068872c4041208d303ab802de0b820689005b417fe1c420fc1079a81cd414f202790e3c81f0437820c79023c821e400f202c90fdc83ee40f7206790ddc816e40bfe00c7055382ae40ef60aaf0f928102c3dd10aaf832f878820ef71e2103bd8197e1f12065e83bdc1b7c3e4a077b0f7441b7e0c26065f8f9287ba2154f0aa7032f87aa40dbe0586850bc1f643faa0a16832fc78841556065f0f7481b7e0ef607d9020587f5415620a1683bdc280404021e210000830043c02077b02e0804040dbe1cd10778876640fa20189064886dc438420fd102d786da408020965068c814620cbf08b9032f417ee1ed20a328553c080405b20aa70f1082a3c0bf60aab87c4818ac3dd1066380a281f920bf70613032f42a3e3d52061302c342a9e150e08b90e94818ac0cbd00c7810087404018e0ab9055380d6405b20a8f0f748161c1f32053f00108700412b205c10170802a419a204d10375818ac04820f8105a083c04024205fb0331837c40e410aa7855387ba404061b350e9a8062402021e010551801aa154f02010e808788411721d2907cc814fc004206f10e0082564031205c10170804040ec200a9066886d8419f204d10768878043a9206eb031583c6400d60241073881f641f02078105a081fa406520131033883c0400560a0f0158802640e421f19059a822ec06320a49006480cd404fe056082fdc7d441e52)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10105958213a0e0f02cf074481c1a16c70c810f8042d7e13f21e0900848090a168f03010020821d43d8a05e504f282b14116a0b470f5482d7c381a035b05ad801ce1b6a057906f242d7e14b20b5f05a9414ee3c421cd10e7c80f4405f205c10170804040a621c0107b08116409320bd101c881c3c15f20fd1003086dc40b5e053b003942d7e1172088a85a3c7884168e0de5061082d4c11720b5b0e068222e3fb20897044542d6e39e2077f0db84206e18020ff102e08718410c21bf1040d8018216af016106fc42d1e19b20b4705a9c36d41562098485a7c6f8438a10b47845c82d1c0f57092103d5415fe0402081f0384829c4104e07210e108170437620c01008082cac000107ab8e80822240f560f8105a083c043862057f03e242d1e168e034b8e1883224069607c485a3c2d1c0b470889038c8168a168f02010e808788418620c0d07b4839241eca05f9010d83e04168201310780800c406b209a9000081d5c0fc701990f0081ae405c20101067c8134435ca07e281afc08043c4202d903ec80d7c3d520f890610817e4168d0b4b8020830c40682013106c08103400610b478e80830c4165e077f05a3818ce156a02b504da83a940e3208890319803a2168f0b470563c2b14158d0b478e8082d1c05bf0225001286f140c4e0d6885a3c2a6c168e0b43016f83322168f1db5016fc1c6405bd0a9b83ba82d0c0b6902df8e80830c405be09a7865a812d416920cc90444815fc3ce102df85a1822943b6a03b5056bc2b9c3fca0a010180874041ed20ad707c080ec40ae209c9000c805c4005605fb0239876c41e0205b30d80823840e0202210f80804243fc20e8102008203405be1c00856bc280406020581030787c0411c21fe1074080884101a0109016d826ee08020683043042b9e3a020c3107b482b9c1f020b410f60804c43c8a060f0780800ac11c21f310fe4815c404420649065082a841ae209790ef2800c407ca096904dd8003409810b4385a182afc156e0a6704fc822240cde07a387c081e8a0cdf0c3102c0804c40cde05df0ef28142c0a95077f877886ec40b82010107b087024072202b685a1c2d0c16750b2f858981cdc158e0b2f01da81324016a09f9038c81dfa0e6f03010e8082da406d206250012835a435ea0231038c81cda165f1d01061882b1c165e0cb50234812d415ae0b488597c0c043a020041059787fd419ca08e502da81c64111209a7074282a6c3ed10b2f8597822941d6a1db5038c808c41ed20b468247c3fd4091d0b4784c78025c06021d01002082d1c1f02017901d8815c4139200190218800ac1466047302c5876c41e0205b30d80828440e020d810fe287b4412f202690ff2830441d021f0085a3c0c043a02058105a080d040262060f0780800ac3e621fc904db815c40c920aa106b8825e43fca1f01035a81824137509b78180801043f8a08f506c087c040fea01f504db42cbe14ce0b43038c83ea4165d0b43838c87cd214cf0f690ef4828da162703010e808010418620ab5015a86fd417ea03f50efa826d41d4a1cd506fa81c6404620889007483a143ed205f507c082a840f020581019480d040c9209f504bc87f1411ea0d810f80877640a7201f5058942cfe3a020c31059f82b6e196a0469025a82b6c16910b3f818087404167e0a67068087bd4016a1f35077a81c6404620f69004b82dc2167f03010e8082da40c4a00250de281bd435ea07190118879c402f20d71057a83e0415421b0100988192405ea002b0247871c40ae10a67853382b1e158e0db4851bc152c38810a678533828dc1677071907d481e3c11ca0b2f8e8083da43bd2087f078087cc404360a1787c081fa437d2024e843fc28cc10fd0a37851b81dfa0cf706270e7a41dfe3a020cf504fc808c41112066f07c08090402f21e7104a88175436020b0103bf83c020cdf1d0105a081fa41e020951049081cde06961e70851bc28dc0c4e04f484d3c0c0400821ce50472822243df10a3787b4874040a960a3701d8807541f021b0105a081fa4065201310f1883c0400561f310438828c41f9202310df4428de3a0209c902b8828cc00320171001583c0408e61db1043886c0401120fc902ea8222437d10a67818087404008205b5075a876d4076a0fb5011881c641ed2009704c78299c1f0203b104e4815c40bf600190218800ac1e02047302c5876c40b661fc9051b86c0414221bf90380836043e021fc507408269a14cf1d0105a081fa4065201310f2283c0400561f3105078192415420c1505338123e1862002b0247800c201e70301002083da4012e0b8505b887f1411ea098f0608803cc0e6e0e8100bb4263e1302081107c081504076201b502a341cde01ea00f2804bc274404a20f81055081d4a01e71d01030783e040762057104e4803cc0bf6009683c9c094415420a5103c94267e3eea0e7884e1c3e04138507438094820a403ca0a6100b081d0a156f1d0107ba82ada04b71d010618812d40eea0cc9026481c641ed21de904448096c011100df806f8030206bf031f01af8040403121b7501e882dd406ea1bb10eba82c143b22077903f8835d43ee21b710e108280404020e2107e087c240c42057504138288419d205f105388170400c2040106008316405fe1b11054c82d841ba202e10fbc821641632099f012480c640e6d099f8f10839e4122a099f02b040d7e17a2097501c88102400c2035f040d81704131d081b871083f041de208270db887c24103609b9074481a240e4e060a840dc3f0410361df084c7c263c1316072084c7c08043c42098f07e042bce140202010f108388418720619050c83b24383201750152831943cea0e75011083bc403e21bb10d788170405c201010e3081a1418020a850232870240db21e590f7887ca41ef21c6507b880e4415e200610579819bc0cea0f89070482ac40cf602d9050b419ee04020fc1000082cdc1656067b053a81c8404921df1074483024110a1c388337c08043c4208b90e94819bc00020b2f048c82cdc184205f9013a8189c38e90b3787e082cac0e42) (ReplayFast.packedGroup 6 0xf8102a080d0417520d810770806ac0b8207d102b7838c405fe00a081ebc0c040082013101eb876c2045f002b05dc808bc04a502ff8015837641ed21b6485a5c788400820c31076086e043d421d4106a083e0415421b0102a081604065203410098835c43c620141004182d6e3d1a0e8d05ad800ac06b61c710eec800c41b020b4b017f42d6e0142034f075882ee4043d034f8f1082ac40d1a0e3102b781f4417a2093102e0804040a621c0101e880194069d02ff8ef283a44134a0a8d051840d6e186209b30ee2800c43fd20a31014682fa201d71e2101c08149c1d82017305d08238419620911005080e8402f60e3102b7838040fa205c10e48806aa07a70301002082d0416020f810d8086e040e02052101e9406ae1c420f6100d5803aa04a70253010f405ce00820381076080c9c1d22091100b942d1e075e008283bdc6e0413660f8105a54033e019e05c10e4680c2412fd035f8dc08149a154f1e21006987f4411cd090b87e08242c121e1df1073080fc4154d070b866880dc40b82053106988243c00c108ef8710802ec396208ef01b94034e01a602008571c071415e7020107e08031c15720af3064686c8404320d21028283e1415c6070b041bc7aa4106d0af38f1082bcc06be00750564801fc0ef6031f0e94830840bf2048d03138223206bf1d01061880d7c168e0ab5015a80d6c136a1d2901008788405fe0ea5061082d6c063e081b000082dac0c160b2b8010878a20c170a0101008182c0e420df10d8482cac0eae1b710e108207c0e1e057f81f4817c402020189020040bfe19b202ff0429c73543bd207190444803a43ed20aa10eb8875a205ff02010f10817e4063e02ff040d8000418320b6b04298207c0afe0a7105958708210a70e2102cd86dc438420a71042940d6e04021e2107c480d6c063e081b000082dac0a750b478f1082d1c07de1ea907c4830840bf2067b0da282b5c1ad205b505a482294076a1db507b481c6404021d0102ad82afc00c60f8102c082d04068201310780800ac06b2057100008192405760aa1075a835c4046209b704bc4018e0602008d00bc83a143e1a03b102b8805c408620979003183c340e1a07e4855fc0c0400821c31055f83e0402f203b104bc815c4139200190218800ac3b820c91059dc11cc0b161db106c083ad436020a11047a81c041bd2030d0f8042afe06020c3102c087b040262002b02b88192415420d710d8687da412f20c9104c1c3ad411ea1fc50f8082c341eaa030d04c181f920ab71fe503da8018e06021d01017583e040762057104e480064005605fb0594876c41e020aa10d8087f240c12056903808282417b21f00856bc2b5c00c5098383a28260c09810063803181e3c378a00b50072822240e32066f8f20809043ae20f81055081fa40cde0d7102ad4018e156e0063055f877a40c3e0121059d8299a0c3f0c31030f802241f52024107388094c1f0207810e8681fa4065201310338822bc0de5006383138009201ef1de907b487d9215af1d01056f830c20cf702010e80830c40cf60a5903bf80aec00020359056b8118e08c60469025a803da08c70ab701808740408c60e2505b480da40c4a0c250de28009401121d71012982a84084a0d710031807ba08c71d01055f8118c13f21cf50ef483da410fe0f01004080484028a061f004480a5c1f52024107a28285a08c7046303138183208c70627044481c6408c607af03374118e01021c3100a28118a15af0d6902da82d24114a0fb501da876d41ed2071902db8051415ad05b78e80816dc1392057102fd805c400560f010098802040f6a0f81068687e420b6f1d0101d8819241f020aa105a083d441e02008101394151e0182094107c086c04026201d502a340b5e08f602d7023b419ee04020fc1033d80004180201990f0083fc40b8202e10080871841de20cd10db0821841da207f10df8801843a620cc501bf816dc0552002104c581c840492047682dbc0c043a0205b7039b82cfc0a021ef5077a81434016a090d03188037e0d4600df008640dfe1c42037f07e042cfe3a020b3f0f0680cba0b6f1d0107e0830c408d204b50434813240b6e07210344801ba0b6f0e2107e0809243be20561060487c24399202210569823841c1a05b70fa2419ee3a020c3101ac819ec15b60737004b8263e156e032e804bc16d4114a0fb501da876d41d6a02310154800841ed20719004b8263c3f6200f30430811ec0b8209a907b08213a04e707b50139419ee04b60d6902da82d24114a0fb501da876d41d6a1fb107b4808c40e32009704c7803cc10c205c107b080dcc1352084f82c58388400820cc50dc482e140c421fc50427403ce00c21d310662803cc16e207b500a2830443f2206a307a882a8414a1025b839b82adc3a020c310197811a4096a0f49026482b4c14c20329012d8014e1f0200528197c2afc065e04f50313833d2065f032f033d81832065f0a6105b18030c009e0941019786c0413f2071380e08087a07df0a01010083884063e02ff040d8000416d6053b01f781ffc0e420df103878040403121bb10ec881fc436e21c21038981d0e372205f10674829c408020b6101f48011c095202a90f72806141c520ca902bc81d0a07df07570d8481c843fb2060a85b5c78841c420fc105b580fbc1372072685b5c38840e72082702e082dac3c42020d03ff81d5c16cf0eb905b382dce07e20060829dc280404020e2107048182c0e421b090244837c40eae0b2b029d81c3c16df1b710e108146402020dd100c4828340fe202f68305c78841c42020d03ff81d5c08f60eb9003082cac0c161f090db842dae0e42004901b942d9e1c42086101c881c7c0b82010101f88219437620c4902ba8708214570bf90e504005e060200170e8042d8e16820b6307c083a8414550b63818082d0416020f810d80803040e020b63014041c9e1d721b090730818840e4e02a7815383d82109f009106c041c1e384208a901f48090a05ff0fc103bf80bfc36e205c10f0482184104e0061064882fc40e0d0b2b877886ec40b82))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d506e4876c43f02002b05c5825340e9200490427c2e3c0b820cd10427872c2171f1d0107e0830c4180201e10e04877c4089a003102ec828c40bc206310780871d40fb205ba8427c74040a920161040f8213c12010b8b8fd88056a14af1e2100208018410c203910698810ec0b8201010298870043b2203710e58810cc0ef608e787c48239c11ae04410ec0822cc037e0215002687e341d920f8d00ba8295c129908b3850083884120a010505c84235e3c520041022087604030a01e504c2838a43dca0129052bc009c1b0108e7856a83694037e1ca883bdc1ffc11a506078f108181c3d52014d0f26839341f120615071887f440ef600d10e588239c0b220061043080e440b82010102328764414ae1e2903e4872a411ae08b28219c2024086508b38020811043b0208b3018fc12a4130a0e290f72836040e32002702c5804a413520432852bc28041c42082102f18295c12c70c65073a81e6211cf08e7056a8369414ae1ca88473c239c042a0c45052b8261211cf08e700268193414ae1ee48473c239c1d9206c907148295e14ae09628473c7f54116608d7047380e8a11af1f8d03c28235c09ff031300c24239e02ea06290f148258e12c608e681d1c1f24130f03df0283822dc130d08e781898239a12c7090701c980bbc062e006102e087c440ec209c102778178c024e03128459c29341f1a08b300f24279e040202d904f3422ce0626006104838239a14af0a0107108295c116609630473831943cea0e7502e580e8a14af099100c88295a0ef70e21066883dc406e205c10080814c435c20f610ec8809341a62006102c8871a40ef61c4d02f1831320ef70a01071081dec042a06190552801343f1a0ec907c6805d415aa1c75013a81b84371a0727831887a4414a70c3100b986e043a820f810d8080ca402621e3100158294c06b5077b871080c4c0c42009100f2826141c5201850f1487b940d9e04a9065483da4114e0173009481dec089a03c685bfc279c0001060784db8181c0b0a01e504c2816941c5201850f1487b94012e1ca90754874043c4207c905bf8255c095e0591001f81c9c0252006101a0814840c120c9101d083e0436020b55021780304160204fe804bc025c063e044a85c3c3f0419a20f7102e08040438121f710ef8830140809031f8f1080694012e031f05c1c3d840fe205c10080873443c0200d285bfc3aa416f705a702898148c03ce0b55064882dde025204af8530812ba0e4f1d010f10816440882003f003080d0415a2052101d083f841f020aa10d80820a4085e0b550060877240faa0b0106e48207c120207490427c146c1e0100f3804d81012012f1e2100e28069404560af281afc0d7c116a077500348213439920ea90037c0584084d035f84c28079405160ea90e5440a2e39520129048f82d520c0f0a0103038285e180201990f008170405c201010e688081413820cd10195833e409a21f9900c480d4436a205e30068872c4142e03130119c7e84104205d10f1281002142f0a01071083f040c320a190152831943cea0e7503cc86cc4086a1fc101c187ae4180a029786a8878620c0f0a01071082afc0bc60607010a81864154a004d0fc683b241f1a01750152831943cea0e75052d80cbc15c607af83d782b5215c71e2100d282b8a0f5f0ea903d780a5c142e00d2814bc0a5c39a107af841086cc40b2207af006980d4436a20cd1070c80c440b8202750d708078404660b3e83d7c734439f203d102e080b8402021ef107b88034407260a490fe040cbe040200010195812240b821b51023280dcc39f203d103cc80b8402021b310f7883dc401a20393040487f0214b71cb103b1833441ee2031102e08040435c201e1023280f4406a20a5b02c881d0415aa09930100808cc065e000102dd81ebc05160a650e3a80ca40f1a0f8101af86e32065f0e19013a82cfe0f9208b68119c0f241542072903d78386404ea07c9011941ebe0402000102dd80a2c14ca1c7503c686e341ed206310f48837a214af1e2107468256a0c0f0e21030380c4c39621fa104108118414ad05e3850083884120a01050d984181e3c420e2107e080c4c3f420821003083f8408c20a5700688034c3a3202490303873e214af0a010668809641ee20a5702e080b8402021c010f7880f4406a205e302e887f02142f0cd1014bc170408ca0798812bc095c0627019104c880c4a04af0e2107e087e84104207a1012b81a240452015902e08734419a200d2812bc28041c421cb1022581d8c19a206210f128170412c20256855fc7644386a0101029883dc405f20abe80b3c0c04124600a70dc083e040b02015f0f8081a0437420901027b8059c17c20106843fc14fc14cd01ef847083b020de71f0507084299e1e820ae383a082b8a136f086101c8834c40b82010102988300407a20371055fc034c3961067b80df8034a152f0741029f82a5a03d70ec100f580e02132f099702c040fbe19a20a5702e0870040405053b83b0836440b8202e10e008300439f2070f810180d1a154702d905514207e02c204f68305c0304081e07bf87c080d04007d063b8500832640c7607be843dc280404020e2105c680e343b1a0621043d8112216d70e210400801fc04ef0277031041f6e1de209c103ed417ce040605f2840dc09840a7d07878f1087a340ade0af303c381f4204a7056f057980bfe0fa206838341814fa019f0f4101e04052e007e03c101a082b440a420b8107a082ac41f020aa10d8081e04370201790d94836340e520b010ed887e040056014b00508020c069f1e21074680d3a029703010e80830c402960c410598812843e020e010662832443cc200cf07a287fa43e6200310780877140b1a1da88067c30c414621de50018871c4061a0de880a5c0c043c4208e10658826343d221f0105d081c44074200e707108020c0d1a00eb0118838043922014b00678188201d70c31051887fa4031a00310ee28269216971e21002080f4c07820f4105a582384196209110f4882e84074203d7011783ac40d6200eb00d5c6e041a82) (ReplayFast.packedGroup 6 0xb71051883fd4115d0943831887c941286002b051886ca43c620f810d808160416820712863dc7aa40a6a0071056a40b1e0aa202c6863bc0c0400821ec5036280b14381a04c50fd8805840f2601d08639c2804382208848637c24a4379a0c6b830581a8a18cf1d01061883d1400a205d90780800c436b209688631c0c040b0201810f8086e841f210c5f84e8809441f020aa101a087a84007e0380862bc0c043a020b6901b481bd435ea0bcd0351815dc079902c7818087404058e0c570ee6837341eea05cd062d82734018e0c130f724316e001e086f806082504039a0f810d8081e040682013100ea800fc10dd02c7818087404068a0e2505b480da4044a1c250e94875a40f7e082500638304c03090c57862b80b1c07ea1df506fa824a43a521fb1062780b543c520c1300634315e116a077507a4821343a520c5300348031c18260e288629c7ec4189f060b053087202118f0cc90444879040af608c68163c0c04008202c70ffa87b341d9a06cd0fd8829840c071c81052882a843f520cc5056640b1e06020041016387b141d8a06c50162870343a521d010fd88180c18970c410dc087a843a820d4107c082a843602054105a08094412820141025d8714438821f4103c14180e059a00c7060982612058f1fd901638180c188f053501134180e0c0602238e948013a0c0700c70e948304c092f0497030140b1e3a521e21042f80714184202c705aa8131e098e01288163c1f2c058d085f81138013e06021d0107a687d3414c2001f05b18013c14a20941055086c041ea201c1042f8088a044f03010e808169c0f7e0803033f871043c82003f0350814843e021b0103208089a18870e210f848344439990c3f8500811241a121c1105d2415ce3e0a0572861dc784407110c378430834c40b82053101c7430ce1c420ccd0db0815841a2204610266430be1fd20c230068430ae06ce01bf060f40ace1c4202b307e041efe048207bf028f4307e00420c1f005d8306a184f003f02554127e18621c5105c2828c418220ff5024f4308e1c420fc1066880dc40b82053107b0870241a6202b300304242e01a2043b0668801840b820f610e048242a0daf0a77028f871043c8203010e808248413c203df036b4307e1fd2043b044d42bce038a0af2860dc3884396200d1038483c2411de037302e08270436c2086100308158406ae07390230830a4172202e10fcc829ba182f03010e8087204009e00c10f8083e04034200e28579c2bcc00420c1385cd821fa181f037f00304302e01c208cc842bc7884019a02bf0600878041fe205c10080871841de20cd10430806240fe21bf104018164400c202b70e9880dfc10ae1f4d03c5814fc025108578e8087f6410ae0f4d03a6829843f620b6305ab8294412820aa10d8083d440382085f0780874a406c61b4d0e204215e10ae04c705aa40c6e13161e8483c5c388436e2078b018d4215e0a7e085683b7c1dbc04550c0784908005a178702010f1083f0400020c1907e8823a43be20bc3023b42ffe031207f105ff4300e38020f6105ffc08ac05ad09738100878841f12022b0238823c41ec20ae103f8831840b8202e100808718439a20ef10ecc81f4401520239025882344169a1e010204809841fa200010101825ca17f70ab105df42fde15460b550f148061403ca0985071487b9417e70ea905f7c1f2407be052302898079a118f1d010618832d4096a084d04638332215471ca9016bc080c15e50beb810083f0417d602d702c880b6c10c2090702e0870243be20c09052b8083419220aa3023d4295e14ae060685f5c2ac4177e0bcb015d80b6c3962086101c88241c0b8201010e0080f4417cf01bf055340b5e05ae0be685bfc2dfc1e521cb10f9480b8404b10b7f83cd80dca17cf02010f1083f04392202d3030382f9c13b20d290ef886fc438c20ff105bf42f9e1c420bd305f3872c408960cd1019b8139e0c4205c1027382f8a17cf0be7015d801841786046a85f3c28041c420be305e182f7e03321e0101708040439c20ce103f8818843d620bde85f1c28041c420fc10ef880b3c18521eb101708738419c20bdf81a682f6e382204e085e9c08041c420fc1016c82f4c0b820cd10430872c405b60bd78eac86c243be202cf061487ac405c20ce101a642f4e1c420fc107b08702410ca03730310877c4396203b7019b40b5e1c420fc107048083413ce0bcf0e488324408ee02d702e083d8438120865031080edc3be10bcf8f10827641a52038301738170408ed0bc787e0830041fe205c10e308218437e20bc685e5c3f0419a2037102e0814c438120d3105e3c2e9c3be105eb81808160418a205ea85dfc2efc06250bc3810086c2416fd0bbf8267808ec037d03c78100878841f820209043940eae14020e21061c81864154a0a19002680eac176e05c78f1087aa43a9a0d4d0e3a809d40b761b1902e342ede1f820bb704dc82fc40a9a03c7048fc247c12990bb787e0877c4089a03ff0f1082edc177703a107f086e341746054c85dbc2ecc0a9a0b8f05d783244371a094d0013818bc132e04aa85c7c78841f821c850744830241aa20fd105d586e321767063f05d983024171d0bb385d782e3e171e1b8c85d7c78841a5206e081ffc7884029a1e4d071887f4404ea1c75039380ffc37190bab8e3a80bc40c621e910529809d2174f1e2101d08302400c10ba3831f82e3e014e1b810ea081b2c1f021b01000c804c43c620b8e81d5c164407560b9f85138253217271e2107e0826e4390a006107f081582075703ab05c94040e02060c4081d5c3f04075609b9060486e341326003f01a0814841f021b010d9482c043b62002b05c7832440a9903ab81d583f0217271e21003080e841fc20ea902208760417250b9b8100838841f821c0104ac806240b8202e100808270419a21b610fcc87804081200d10e58809243be21b090000829240ac20739023082e5e14de0b9085c9c0104042a004d0fc683b241f1a01750dc6815341b02060b031f80d0415a2052105c083e0415421b0103c086ca43b92)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8100bb82a843c920ee50f16432be0602034105c083e040f0202410fc0832ae3c821c4103508176a01f70b170e6a816ac1d4a093f0444803ec007d05ab82d587882194f02010f1083f041be20eb90390820243be10ca3843f82c4c0927018901308224c02021c6102494327e3a02092d064182d2217b70bdb050042f9e130a1d2906494305e390209410d80807043c821c4104f08305a192701e500908790403821b0104a08115c17ee04ea8641c7b94030a03878f1480e1a02af01570e8a42c4e3c420c2102fc82c4a04ef0087003040e1e1c5201e501c340d7e1242012c81c3c200c17ee0c0780948298402521d29010b8301c11021c80810bc74040182094107c086c04168201c1010b4301e06020c070e2080904070e01c085fbc6d1417ed0a2b871083f040c4202cf005b83d8217ef02a900f282614030a077f05fb80c04008208430e9481b9c0dd6024107c08160418a201310f808278419020851050883604147e0ee104ea8048414560c13825f819bc0f1d0843818083d543e02058107c08090410850bf78e80801040d420bf70faa874a40dce06eb06c0809043ae201c107c082a8436020b41015082504192e0c1300e142fde3a521d01037381bac04821d7100e083e0415421b0105a087b0402621e45015083d4412820c1303bdc3c0413621c810471c01041362090106608325c1b021e4904718152c3c5a0e2d0fc84325e192e00408609c1204192200c7848083a8416a9077f83bf82a8407c21ca9029a81b5a192f1dc10008872820eff1d710375814d4395104eb80c280794130a1ee507148200c05510a3f8180874041b52058105a081d640c5a1d15051687c041e02074907aa832040c120a3f0371428ae06021d010f0680484145604eb0f8087f8413c20f550640808b4048201c107c086c040bd60941047081dfc09ee0b5483bfc28040efe039700ff413ae0b02070107c086c040182024104e880cc40dd61cc502bc834e409520ca9027586f84192d04eb80208240402c2042f060880f6409d6041b85aa8106c169d0a2b8180807a40e22001504d8828ac385a02a107c082a8413021d710375834e4018e0aa78121832a214570a0105158728416aa0ca103bf80e5c111d00c78e62815e4095204eb00c1c2d5417f20a2b00c180a8418220aa105288207a11c70c3100b883d14185a09010e40800c4198200350216825a202ef0301002083d543eaa01768603c2784180d0a2b8750828aa083705a905b8413ae0efe02d78e78801c2009703810dc0875041a820f810d80815041682094100a08012a18570c2b055c82ac41c1202d70fea813ac3c520beb0da2826141d521ee507148106c030a01e505f78325e19220b54820dc740400821d8102208061403ca0d8102d380d0415a2052107c082a84360200c104e8820b43b9207d5058080cc41b920749064882d54091605c104308018400920e610169820a4085e081f04808146e1e020609028d4122e04021d010600833c435c21c0900008352406b20f010df0813dc00a2081f0f288122a0db71d010e4081b6c08350beb84c287b941c520129075480794030a04ae8451c23a43be104178e0082564031205c10170804040fa2086107688780408120813003040b5e05ae1ca88247c30c400620fa9024742c6e3802018901308170402021c6104308124e08120c610551c0acc00c102d78f108300c1f120bff016b817040202026103e88334410c21e0104ba8102438c20061063080acc1025033383e880ccc12610c2b87e08254c18560c2300248034439620a49061b801841922089b073081a2405a61df101c18102406b2010100c481fc415461e2900c287b943a0201e505aa826141c5208290249818fc1e02060b040f430ae185603370068872c4072e0b1b020b8228c030a1ee500f2826143c520e29009483aa4004e003f04cb818bc0956082903ff82faa114708a30e544105e06d60302858dc06fc11fe03cb058d8105a18570c2b05aa82614030a0c96819dc0cec11c50b07816383ad2192f0a6307c68325c058e05b4864bc30ac03c90a63853180134192e1ee50615c30ac17360b1b005f8105c0b820f6105834128e00821ea50060825041f021b010e8a80d043a82003f07608128c0b921cc100164325e058e08a48451c0b5c071608a28531c298c12860c97006387f64154e0e290609807143c52077a8275c080405b207d902758279a0ef7077b05fb801820ef708610698810ec0b82053101b88235c3962028b0f5481dea17ef1b8905fb82f2c11ae035e85fbc034416fe0353020480404031208d705fb4304e395208a38f108300c1f120bff02e0804040fa20cd104308102401a2006103ff8212a154f0b1b05cdc2e6c037d0b1b846d82c6c01a21cb101e582a9c067f033f01c84031e169209b507da8031c190f0ea906434325e1c420c97005f8170438020f610e0481884114600c78fe68031c182602a88451c2a8c082e01bf0451402fe19a20861005f4325e038a0c9705a483d241d521fb1013b402fe18fe00d0813bc29841c42060b0f528058439920457020b8018418fe0661013b80342082f0a01043080e44082e05c10080822440ea20f610ec8802fc0c0d0c97864b8034439620c83063f82184072205c10080870041802077b01e887aa4192609b505f3878a219270c9305f38321c1f690c7f87e08018404920c7e864bc388419a20f7101b881704020205310e0083d843b220d310310801840f420661064b824a4379a07bb064dc7ec414c20161030587a92192f0c8b07548323c19270c8700944323e037e08208645c3ed4101a0c6b8754831aa12870a010710830e40c320ec900ba819d4129a04d7056a8264c190d0a63850083884117202c7063dc30e40c320ec900ba8253418f60a6304a1422be0c7e08ae8643c182c01850c83845581c2400c20c7f843181c4e1f8209b9034481fec396108af8f9281b5a12871e21056a801c4184205f9013a871d404620c310fd88250c018600c1052883f341f020aa102a0826040262025103e6830440056) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40904c087dd418220aad06398228c00020e190d8c8337e1cf20fd101048337a11471e2107e0830641a860fd10d848228a0f2702010f1081e4c0fb20001060c8106402160df90f28810bc02fe0d1e8085c788401820a5107c082a841302034100988094418220aad008586dc41de21bb1057c805fc0b820101029881a1403c20bd1017c822141fa205190138825ba02171e210020830c4194203e9045482e1404860a6907fa8081c1b020031047480244089a02ce83c9c08043a021e210020830c40f26010b006083e041682098101a0804c41e020c1101ac800041c321b1904e583284170a0a6907fa83604006208ad0dac831a40a2d09cb8f1086dc403e21bb1057c80b84020205310f2c82f4405f209cb04504042e3a020df9035181204021508cb8f40826041f0200c1000f41a9e0d4e01290254832a403ca08cb05aa873c40536027f04148386405060203000f87004018205c107c083bc4033608e1026b40a0e14021b71014183bc416be0af88465c29643f62079305b883fd43a020c31000f82d8c01820f0107c080d640902018100988232c006208290656804320a6f0c010f008170402020ef100c4814dc040607068465c08043c4203d9068186c6411d200010465878040b82010107788062404061c2085abc2d5c15010b5f82e0814c4055a1c01017c810043ba2051885abc0434115a06f88353c74043c1a06a705ab409fe14021e210178873c40536027f05af80a0c1de201f100bf8170405c2068507988053c1109027f810181ec43802018902e0804043e2207610ea483c4404fd017f810083bc415f205c1029883004150a02f900008350c08321cad0da842d5e025204a906548079401020b57014d805fc16a90b578020830c41052042f05ab8030414a20f8105508060406820131060a80434115a0cad06c0800c418e2058d058741a9e060206a700948345c16a90d47860c816aa0d4f1be103534350e3c420c19020c870e20d4f004100948051439020a51055083d44084a02510fc88098c02d205a904664345e09520ca9004080a6c1052042f05ab8030414a20f81055083be403020425068b80434095a08ad00f481be202ff1be100bf8720216bf1c210db8873c416bd0d1f81ec870821a5f03010020821d43d8a05e5005680c84188a1d85003c834bc17721e21068f836d20b5f0a010f1083f0438421b710da8873440b821c010542870243be20eb907e8870e40b5e069e8107c2984041d0d3f8f9680acc083d00e383c483f421a3f06b1068f434de1c12070f069b41e4e3a0209d103c983e04090200e2869bc34dc14020d3f0101814dc384201090353434fe3c420fc10e00806240b82010103e8810241fa20d29069dc2fc43be10d37871081e2400e2053706748098438c20c6100a341c3e1de20af902e0814c438020c01017c81c3a03371d0105a08066a0de7028500f081bca111707d10de882f440b8202e100808700419e2028506c88796437620d328579c3d041a4e0af28433c740418620b4100988219c1e010d2f8f10834bc0d621b49006680afc1b6a0c010f0087a643a5205c10080814c41de2076103088062435ca0f2d0445815ee0af60d338500873c400e202670db881004010a0731066d83584071203d90278434be3c420d1f06da874a41a5e0c2102bdc37940e32057a8697c222c1a4e098482bdc22243c82057b00a8434ae14021e2107e0873c405e20fd103e886f4417a205c101708040438021e5907bc86ec436e2026702008021406920b250e48878e21a4f0f4101cb821fa0537029b0f104222e381a088b0691c3d0413090d1f8571826121a3703a903964345e02c20a808141c788439e202f10db883bc4050601f08689c74043f6206a30060805fc1f021e0d008340a6e019203d9014d4012e14c2004a8687c08041f821ae9057481c14365a0d0501d283e14010500978f10808ac1f120097032dc3184046f023701014055e02ae002c80b5c030402d6065a8685c3d040e820b2d0dcc82b54065a0bfa8571c3d043a6a0ae28683c3e641e8205fe8681c788407b200c90103433fe004e001f032dc01040182094100e683e04360207810098807540cb50cfb8754812ba0daf074106d283aa40dae0cf785f7874b219e707c90291433be15620ceb86968339e17720802836bc1f24095e0c9105144160e06020583036b8790438820b4104f083e043e021b810671c038407010cdf835c877c219b71cf104504305e3a020a6100618085c3c1a0081060b41f7e3fb20caf066781f7c03921ec9076481b24057e1e01015d804040fe20cd78267838a2199f0ccf0229c1b2408a50ccf86678334e1d9207de802bc015c06010ccf8e808788418620ccf02c88091c08d204b50f64838a40e8204cf00c880b4400d20f6103f8804540b8201010298824dc0c2207d10372810243c2a0cc901788320c3c421e410e20874443bd204c90f08816ac17e2099a8667c0e5c06660cc70665c07240fbd0cc78180874043c420c310530815dc08d204b50f648327c10fe08138034800fc126e0cc9064187904388206a104f0877a43e0204c902c0816ac1f0200c900608082c39910c838f108090403820f810d8080ca412820ad3010581324399200c902d54324e193e0c930641432ee058e00210f10832ec1e9202270fa6821fc3802095900c4809840b8202e10080871840fa20cd1043083b443c02040906308018406fe081307fc817e40dde060c865dc740418620a6102bb832d410d2084d0fd88720414a20aa101288331416e10577800f815dc0dd50ca38e80830c4156a1bc9015a82f24136a1e290651824a43a520b170e6a832ec19870df50fd882984197d0cab865580c02197f03010e408030414a2094107c082a84360205810fd4807040a5a1c4105228176a197703970199821fc124702d50f10832bc01f6003f006486f341246020b85308082a194703010e94832441bea0ca3065bc0b54195e003f065983e040b020cab80f3835040a8201410655432ce008202410dc08164c3c8201e703d481a840792) (ReplayFast.packedGroup 6 0xaa103c080ec41dca0e6903d98143a114702bf0f00804040fe204cf00f241bfe0dfe0ecd045180afc083e1e0107f880aec3a6201010e3081b340fe21bf101494228e11460d1a81afc740416821ec101af83c021a370c31063382d0407c21e6907c082a840f020e850772839a40f66003107d48346a11470cd101b880cdc0b820531036683d8438120d310030874c40527037f03b3c2db402af016105308055c041d06ff8611834fc3c420fc106188319c168203e10f3483e0415420781012083a141dca0e690e208790401ee031104448039411ca1e11002481bfc0c2f044d035c800c41f52072d0fa881c840d1200610430834c40b82053101b9824c40c2d06ff8f10838841f821df1037f87024185205c101708218409a20ed10030839840c420a2107e280db405560c1901c181c8218cf0c31003b809043ae20f81055087b0402621f690633800c40f670ed50724878b218cf1d0107d481cb43ea20745039083c040a92035e803bc01dc3a0107578180801043e020f550640827840bd604f70508828fa11171d2903738324400920227002083d34100606eb0120875c403820f81055086c0416820181009880944182a09410015833141cc2088b02e08218400c21d31016981d3402c2081f00a982404142207568445c74041c42004107e0830c41ec21c090310877c40122044d06c0800c40f521dc102ec876a4170a1d6d03abc3a84147d001382da87f340a360c91075a4270e1ed209c302834146e1d5209570305818fc17de06db0220800fc06820ad1029083e0415421b010ee481f5406620dc903a48146c1902048100b0835b402f60c1100094146e3a020901027b8146a16af0a010100878840ada0e39065c818e412da00ad0f64805b416f20f3901bc8302c138f04b9055880464094a1d350f54838c43fa21e6d06bc801b4138e098684e1c00fc0b16034102188270a18170c910ebc801243c420c3106d4828543a52080303378089c0dd60d790f36809043ae201c100a0839c418420f81055086c040a82078105a0806040262025104a0878c41cda067100158302c16ae07570226800c40bb20fa90518815c41eb20c0d0f2483da41cc200ef8f6a801b40cda1f1900778222a16af0fc10536833141cc2088b02e081a1419e21ae10e0482d5c09c20d490ef8801b408be06ef04364222e0c2208610372801843c721d3101698396439d2086d06508156402c201530518809b404d10b57871083f041ec21c6d0e04818843be202b30538831b408d90c0b87e0872c4113609cb8430817040d0a0cf10d7080784393204e106a480ac408be1eb90602809fe10da1f190377801b20cdf0889038c8189c0cdd0c2f8010830ba15471cd101e88170402020f610e0480e4415450277816c8262a0f2f056103cb8218c163203f1013b4098e02021fad0fb8814421697020107e081c14365a0fad068280e941f0a0b4b0596434fe1a7e02be837dc78841fc201a507a64093e0e120f090ef883ae400010d3f8f0083fc402021c6103f886fc41a7d049f85dc8189a12571e2103d686eb400fe0cd107b8871640b8201010e3087004175a0059043f824aa17ef0e210600878040b820101007181fc419d201468071c78841de207d10071801c2098f0ab903134337e132e002703178030c0182094107c086c04168201c1047d80c043c4200db010f871043c8204a906548784419be00d78e54800fc01ae0380866fc071419bd0c938f968240c192504938f108296409261ca902638308409520b6305fb804a216c709970fd88009c01860a6100608294412820fcd05b183e0415421b0102a0826040fd203ad0098809441ae201c103e6800ac093e00da8263c131c3e921f2d05b1804a408ae09970fd88009c01820a5104a083f341f020aa10d8081504130207e901d6804c404a20d7100e081f3400560cdf024f8093c0951049f8180801041862023105188127c11ea1fc50f80836043b5a06fb01318322412a21e7101e6877141b5a05ad0420800c4135a01ac837dc74041e02086702f083fd40df50cdf810f8036c19520cdf02544124e0c16045705fbc7cb412060bf68127c7404038a08cb06548131c3e921f2d05b1804a408ae1fb10060829441f9a0f81055081504130207e90098809440f9a1be900158098c1e021f310438828c40bb2024e8131c30c400a20a31031887fa41822003107fa8098a098f09030fec82fdc098d08cb8f568232c3e5a049306158240c05520bf785fb81aea11970af300948337e14c21e210371830ac0a6f0537066f82d5411961cf1017880a6c04fe042f041481f641c32001f04e58030404060f810e008041c0b8208e10778801c219bf0a590fd88337c06b21d01006182d8c01820a5107e683c041f020aa102a0801441302013107a88109404a20c1503e6800ac18150d3b8f1083f040b5606b9069d41b8e018600c10528825041f9a0f81055086c040a820b4103ac83be4130201810098879141ea20425012883054038207cd001581b8c3d020b57051883d6416aa1e2101788222c0b550b5787a280c0405520b55014d820a4085e0b5705408210417721c408371c740418621fb101548302c1e8a05d90028800c41e0204810dac81b8c18ce07b3065681d9a18cf0ead06348319a18171e2107e0830c41462049f07ac8328418160c11041482dc407b20ff5003880a4c00620ef107e8811340b8208e902274302e06021d0106188178437520f010018816341fea1da90fc8831c4181506a7835681b54398a0aa90354874a40d4e08a3015482bce1e820af3043f81f2c082d08a38f9680aa409270493043f41a9e18560ae303c9c7d243e5a079303534337e04021e2100008386436320cdf04e580fa4115202430e108081c1de201f1035c8170405c202e7079887de4133d0cdf8f1083f04040607b10e00806240b8201010f8886e140fa204090fba8337a0f2702010f1083f04025204a90654807940a6e08cb052c87ec40f26020303d88007c3802095900c4803040b8202e1008083e043e221b8503e8873840472)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa01010083f041bda07ed0d9c82ce403921ced019c817b43e7202b90e9482ee400920eed01b186e240c6e1d91008083dc4058702490f42418de1f82013f03f5c018404921e850668809640b8202e107b087bc416bd013f871082184362205c1017083f6403c20f610f78818843f82013f05c887bb4372207ea81b1c15243a0209ab003082fc43a6206ed01b18783400a2012100a2818da14471c9905114354e1aa60c2301614354e1aa60c2b03ff8254c058e033700684354e1402020102f6876e41aa61cb10668809641ee2037102e080b840202053107b087bc43b220d31003086e2416bd0d5386a98355e0c960cd086a9c3f04187f024900684352e04020fc106a582184362203910698817140b8202e10080814c438c2068507ec8300419e21ae10142807841ec21c09036c811643cb21f2907bc80f443b2203710584877c4187e059f82cf8354c396200d10794827b411a50d538f1081ac4057e0ded0d9c82ce403921ced019c83bb405721d2905dc8305a0b3f0a010100878841c42056d071c818e412da00ad0f64805b416f21fed079480344369207130f1c8167c1fd90c3f8da2830fa0f8f06ef0e9c430fe140202010f10838841cc20c910310878e4187e1ded06f6876340fda1b39059c8072439da033902f687ce413da1db903768117c3dda07c7035887e14369202b9048c874a417720f190337807b439d2034901c4818ec14e2036c83e3c38841f821cb1006887ae43a320b910fd081f24372207eb06a7c74d40a361bec83f5c0ae41e321d29037780db43a710c3f86a4830fc056702bf021d8234c39610c3f8500808041f82056d071c818e412da00ad0f64805b416f203790389803cc396200d105dc87ae411761d1905ab804fc187d07138f1081ac4369204b90e7480c6e3a520bb9018d4352e140202010f10801841a960713000487fc40d621b490621834fc18460e6102b6838e40c72096d005687b2402da0b79025c874a4177202b307b0817040c2206e503cbc78e4178f1ce9018dc19bc1af102b3871080acc0c421c09061481e840b8202e104e083b4406350c43871083f040fde0c43015f83004033202bb05e38170405c2079700548334438520739079481fac04510c438500808040ada0e39031c825b4015a1ec900b682de417da03ed025c874a4188602b783cb80adc381205c101028270416bd0c4387e0872443af20c4302e0870243be2037f0226821b4091e06a28621c18441886082385b1835e20fdf0fc107b081fc40b820101005483344081207ee8389c226c0e260f6103f881704020207d106688102410950713871083f0404ee1df1015b83a240d1203f1038981e9c3962046100808208c3db20b078ec882e5a04ef02010e04830a40b8202e10054833441da21cb10068809dc1e5102c7816382c1c0b6a0db506b48298a1a970a01010083f043bda0ded0d9c82ce403921ced019c817b43e7209ed0edc8352c3be21c090614810240b8202e10080819140c22020504e0802a419a20ed103f88353c113607c686a7c78841c4206b10da480ae412321d2906a780b3c16be07a1018dc2e443a32031a86a7c38841a220e610f84872441dda0349037682d8c03d90d4b87e0811340d1203f1060487bb41a960f6105708170405c209c10054833443f321e850794874640e150d4b8710818841cc21c91077681bb4091e0161053087ec43d49048f86188030414a20f810550804c4182a003102ec8123a1a2f1c8507e280b3a010701c5029a8020a161f0c5706b4408ce04660a008689c05841a25014f8e76805b43a421df500f2819ec0e0f096f02da42d7e1c4206210fe081e841721043787e08034439621c050602877c217270abf012b8181a1297094b07e0403ce14020201071c832e4094a04b88131c310403371b810f5083e041542019b012880144169d0c1b83d282e420fb70f6106308170438c2026103ed4243e14020bb103988358212170861003080d5c1852098b817083b441315070b83cc82e4209870301002087b141d8a05e507b2813143bd206310d768130c1881017f8f108388406be017f00a6801840e16090b04878306c0b821c9104e08281403ee0fc503d08098a02ff017f0e588112c19a2025907b88170405c201010e0482c643ee200f285c3c33841da21c290479876840451026385c882bb40149017f80bf803441ee2026305c3405fe1c420fc1038483c2406e605c104e0828140a220405017682bb4180a017e8079c3f0401e605110fd680bb417261df084b7c0c043c420041052687fd405ca1ecd0e72873b402da0f8d014981bfc07420fe100d2800a419da014d05b681b3409da053502a8825ba02ff02cf047682e420b7f0e210e588112c1ee206210080823b40b7d096f850a8143c042e01e504b78008402ae015b00768216c00ee1c410f2082d0407c21e690e88822241f020aa103c08239437021b29074280ec43b920ee50734800ac02fd02838e1c8105c0001017f8710830c402c207b30018826a40bb20fa90518815c40e5a0f6d0fa8825240eda0c410650805fc0e420283020b80dcc086e04d782e081ce40c2206e5008540a0e3eda01010eba835d41cc2010a80bfc096405c20e6100bf425be3fb2015704b78145e00ee085b812083e0410b5096f861882d0407c21e6907c082a840f0202410dc086ca41d0a03b10ee483b941cd21c410f20800ac3a2208890472805840f66003104d4817641f520a3102b881cb41eda1f5104a4803440eda025907308347e188202e10650805fe3cb20f790085c78e4069104178524839e206bf0a0107f481e9401a20cd1012c83dc40b8202e10080870041e4a07250ec886c9436da0b910fd080214126a04008287c04843c8201c10d8082504103d015780ab83b3210b70b41042d4055e3f620c3101058298402ae00c105288085c195a0f810550804c43f52050e842dc740410b6035e837fc74a43e4a06ff0149c3d0403c9050f8018816340a5906ff837f8228e0b2208a3061880794099e0f6102e08334418ce0b4101f0879a41f02) (ReplayFast.packedGroup 6 0x1bf05c94218e0c16086284a5c0c041296004083ddc0c043a021dcd06e6834040a02001d028681eec1de9094b8f6283b140d8a0d12841dc30c43bea0ecd05b681d9c04160cad041d8030210c70c2703fc4207e02c2081e81bdc0dec368a086304a5831dc0abd081f8e808182c103e0901078083a840bc201030dc081b2c1f020cad06314040e060200a7001f811043b020b81008181e0437420946863bc07243d920c7705a44157e0abe063786f682ce439da033903768165c37d9055f82af879b418ee1fcc82afc157c06c7096d0056805b416f21d7902cbc1f240a35055f863b81fae136a05b5045283ad40f920db5028d4252e06020041045c874a4129608238f6283b1413ca08b501fa80b3407870c4103e48057e37020d4107c08150416820141003b4059e06020b790436875e402ce060b001f811043b02034105c083e040f021b810fc08057c0786010284a5c252c029f0e1d03ba8213400d21cc901afc7c940505094b84b787404001e094b0df680d7a1297086f01af40a0e195e003f008bc32ac022e00a68437c0ce4115e06ec84b7c33943bea096e81afc740406be000f82e682734001e1f25043740d7e06be05bf85bc875e4115e1e6c81afc0d7c0b7e0cb382a481f24196602d5037d81d34048e02830375432ce3a020c31011380ad41bea0caf001f832cc013e0caa8141c090403820f810d80816041282015f03ab416fe14020201071083f043962044b0668809641ee2062102e080b8402020685060082a14050a1c09043281b643ef204590f2c83de4190a1d910ef8818ec3c7203f10624831b411da05bf030e80e241042036105ac8287418e6021d0e0e80a0a10c703010e8080d141c4a056d05b480da436721af505e6820941d5208630297c0f340482014107c08150406820d41001f80e040fc2052e8431c35a418ef0b9b07108181c1726005f80fb81e8400be0c0081bdc0dec18ed0d1381fa87034058a0d130262431de18ee0862864dc73241d520c9a8261c130c05990c77863b8170436c2094a863bc388438020c0107b0821940c4203f106248252c36120cc5058c86c1405c201010e7c8181404b20b750eba835d401a2063b05118231c18ee0b0f82b6820940cf60ea90587431de06021d01063b8053c18d70dcd068081404003a050d077a827340f770ea90251c2984094508c7810087b2400d20001033d83aa41e121f8905a4878e40f92034904634053e3a020c3100a7830ce18660bc906fa824a4379a02d503dd829843f6201610251430ce186603ed0436875e418d61e6c8619c19ec0f92080b0e948217a10170fb5067d87f320ba70a01020087f0413e20b908511c37b436720b3900e4873b406721eed0df683bb41d520c2681bdc3f040ac20863058c8301405c202590e584352e140202010f10838841f820d4b060680dec3b1a07ed0d9c82ce40392033902f687ce413da1db905118174c0ddf0d170030821841a6205c1029886b841ec21c0901b8818843be20c05022f831b439621eed0e9c81ac40d5202b90f9281bba0ba70e2107e0826e400920c438621801841f8a062102e982b8218870e21043086c4407220d3102e080b84020205310e4c83d843de21d9101b88188411da0b910fe081c240fe50a23871081ce41cc21b89013bc3f0404ee00610e42877c4185205d381708174a04ef0fc1043086c441a6205c10170814c438121f2901b8877c4180a1e85079483e840e15037b8500808043c42037b02b6838e419720639060e825b4015a1ec900b682de417da1fed01bc809dc0d621f850da4812e43a520a2303cb839840e2e0fc1003087244390a0c430405830ca0e2f0fc1043086c441a6205c10170814c438121f2901b8877c4180a07170f4241e5e1c420b73068b8018410c21b1103cb8170405c20f610f788188411da0b910fec87f021a2f0e21068b83f020f2f0e21043086c440b8202e107b0879641ef2062104768306c0f9207968511c3f0413720a230411802fe10c21b1101c88170405c2010100f083d84008a1e590dd883884017e0739020e83844177202270f3681fac066a055f02cb41fae1c421fa1005c86dc2017f0e210310815d41c22081c8411c38841f82006100248092437120fc501f6818841ec205c106688208c3d090277871083f04086e0061044d872141f8a02770dc482fc40c420133005f409de1f821df1016787024392205c10619809da086f0fc1043086c4407220d3102e080b84020205310e048796407a20371021b803cc39621d290602877c405861ce905dc8165e1af20889038c8165a06f7037b0515821841a62043b02e0814c40ffe025f84698097a14570e2100308226c1f8a02c7019b8724417e20a2b0e5840dee1c420fc1015f8107c3c020ff10e4283f1402021c6103f886fc406f50d4b8fec8352a0e17086101c881704020204650ec881c2a187f02d30030821840b821ae10e4c8117c056107fb819b81fea184f002703178265c184d060380ed813220dff0301002080b943d9a1ce50672877d40dfe05b484edc009c007e08a6800dc006c05aa1bcd04da8735413b601da800dc0c043a0207f705308006c1a02001d030141fde0c1a0ff90fa683ed43a5201da86a9c0f343e4a07be862bc78840d6202bf06b4878041fe21d290080871840fe21bf101bf8315a0ecf0301002080b943d9a0ecd03b381b32058f0953061580b1a182f1f25060b42dce1c420fc104e0876440b82010107b0870240722062105b9877c21a970a01010083f041a9609b906a9815b41c72063904b6802b43d92016d05bc82fb406f20a2303fb40b0e3c420fc10da48351401a107f78dc4801240fee03ec8511c3f0413821d9102e0804041ee20391051180b0a0fef0fc103fb830fc16bf0cd1012c80dc40b8202e1029883d843de20d3105af801820fef1e2107e081ac4369204b90e9482ee40fee07eb05e3c3f0436220d310170814c43cb203710f4287014178d07f784d58208e1f820b2505f8875e4144605c10308873a410450d538f1083f041aa60009035887e140fee)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f903e380ae20fdf0fc103f78092401a20f71009d82d7a172f0a01010087884172e056d071c832e4093a089d04b6802b43d92016d05bc80c0c09720f890fe8838c43cda006d06bc82a8c13b50c2f838c81f2413850aa38551830bc18460119034681f2416ad09db84ed80fb206071e210181817e41842006d024f835e2060703030f3641fbe0fde02b68181c788419ce0bb9001f8169c0682052107c086c0404820b01030d8087c1af21e11003642e5e1c420b970181801d41e3a03850ec282b243f6a007f05b5833441ee2037102e0804040a621c010ec8834c410fe0c8f803080cb40f420c8f02e186ed20607020107e080c0c058e1b21038286cb43a3a0b210190874841a420d0501d2814141f0a0a2b0525821fa14571e210596828ac3fa2011100a582d2a14570eb100418226e075e0a4b8e008292c12b102c78500878841c420fc1061580b1c1a4e0397019b80ebc01a21cb10fa881524121e0061044d828ac05b60cc5012481a2403ee07a1051082dcc3be20b910e04830a408120355009a8170405c20101020080274040a04d10d7287f84383a039b0485805fc06b205730f0882d8c0c06001b03ba8233e12de05b48301c130c1b69001b800d801a4169206030e6442d8e06021d010512835a43e4a0b170de24243e04020e21043086c44072208ab02e080b8402020685067886b841ec2043306c887bc43b22062101cd8174c17221b91048781e8409e2034d0eac82f6a058f02c7044d8308c10c2043b0e588170416c5030381818233c058e0c2300688307c396108cf8100838841f820d0501d2814141f0a01cb00308233c016609ef02e08270419a205f68181c08041f820303068280e940a0a0f8501e58072e10c20d3102e0814c43932037100e540f2e1c420061064882f4e016608cf8e58833441ee205c1008083d843b2208cf0310402ce0c8e05c104e0802a419a200d1005983ca206070fc101cb80c0c066e00d10e5882f4c079602490475823ba17a70a01071083f0410c21b1101c8822ac0b8202e1008081a1419e21ae107b0810cc1b221ef10ec8818840ba608210fd081e84372209f105b0875841ac20249027882f4c09c2034c85cbc38840e720b97046d801fc01a21cb10e48808041c420fc1060f80e941f0a04610fd08192c13810c1f860f82d8c0b820b0285cbc2e5c36420ac90e4880fcc058d0b978e4880c0400820b970ffa813943a421fb5061581bfa172f0b970430834c40b8205310e0080dc410fe007f0068872c416c61d1d059080c841a420b4685b1c10cc058d0b47810083f040e0a1b2d068280e941f0a0b47059642e5e3c420e2100308398408c20b9705b180b1c00ea03850ec28206c3e3a0ae30495c17e41842092a85b1c7884164203210690879841c02081b0571830841d620b63005042e5e3a3a0f1d01634206e04020fc1040d80b1c0e0a1b2d068280e941f0a0b2d05a38700412b205c10170827043f320b96840dc0804176a071d003f80cb419a205c10e00830041ec2081a86a5c08043c420fc1050a8352c00ea1f21079081eb41e3a1bad01c28761415921fb505da81c743d0a0cd107b880dc40b82010102988700418020f610ec8834c4015e000781d083f84034a0b1d000380cb40f0f0ea9040f402be1c4207cb003080cb41d52081b04108236c015d081b80df86ed4103608af00034206e1c420c910e4886c740c420661061382c721a9702010f1083f041a961b210d7482ba40e0a1b2d018e874741f5a0b210190874841a420d0501d283e1410360a5907f0808cc1d62078705968063c028f0fd103e8801640b821c610e2c8191c3961018f8f1087a34010507878710807140fb60787064887984031e01470341c38840d06006103d0828840546082080c7c38840ed206f1029f808fc12b203350f0480b84031e01fb80fd8188409a20ba1003083f141aa201610e98804440c6200c3006083e04130201810f408043210370e2107008206c04660eb10e94822bc165a07cb03ed80dec1cc208930310801840f420a21015182e4410421d19029f87a141316095881bdc79843fb204da8119c78840d620fd103e882f440b8201010e0080f443b2201bf01a8808cc36a1081b8f10806941d1a0b2d07548343a0fb70c6103ed87184103502a384e082bc40b821c610e0086bc40a7e1c208341c21840d0602a286a5c78841c420d4b01d083f84034a0e8d00148347419da037b039c81b2c03920e1d0f6481474116a07750426801a439920ea901af82e4c169106cb836586fb43cda04ed04e680b54104a02cd030382e4c3f9906078e9480fcc12270c170fa641b2e0d9608b90e9482e6c122505c385dc8089a17370301002087b141d8a06c504f282b1407ea02638e068098c0989091381808740412260d53871282da406d21c2506a941b2e0d960b9b02e182e4c0b6a0d6903034170e36721ced030342e6e0ada016d030341b2e167200ad05c9836d20c0f0e6107548181c0d9608a505cd41b2e0d960b9306f682e6a0d97096d05cd4181e06720b7905c9826d217371d0105cd81e0e101a0eb507da818fc0c16078285cdc061c02060b9385c98170419a200d103ff8111c173606068081c75e40c7e060b0e80821b407da0783825d8317e18be09a103c14317e06021d0103408268418be0f0080c3c0c043a021eed037683bb43f62063f0305824040d0209a107808014418bf0c5f05888061c02050c5f862f81b2c169d037b81bd826a40092083a8365c2474023a0c410ea081b2c360208310f1881e7a122703010e80825bc078703c30ee68173412260c5a81e1c0c04008202830f6283b1407ea03c28141c1f24044e0df5014186f3210770c31041d80b5400d21f4d037d81d3414c21fb100b087a9401820f81009887914005600310dd4832b41daa05c2841dc0c040f76083b01a2838940dea1af505e683aa414c21fb100b080cec01561ea4841dc20ec116a077507a48326c1099083b841d8252c1d5208630637837d210c7086307fc87874103f063f040f4218e10c600c285c9c70041802) (ReplayFast.packedGroup 6 0x7d90093809d41c321b190450818443cb205c1017086f4404b20fd10e58803443d7202e68093c7404167e0719001f8270c06820521051a8162c1f021b0102a0810c43bca0b9d0060805e436520b01011a828c41e02095101ce879c412660281048087f9414c21d9c84a9c22ac1a1e095302c88049c19a205c10d708078438120bb68093c788407260317017781704129a1f1103b08030c14c2005704cb8009c0c1601eb02a6809d405e2012684a9c3f0412a60061053181f7c06ae1cb1034482e1c08850c238f1080694184607fb87a08169218471e210611819d40ff607ef8f54817e418421c75024f809d20ff707fb0135c1d040b490c2385718169205e71e210178873c405e60d60869dc3d840fe205c1008081f4408120d3a8443c740418620ea10480826840f3e0f0100188014402d208868099c334402660c2283fdc254c00e10097804b830aa05e7076106c88170405c20f610e0486c4405e500e38f0081dbc0575024f8f108382407de05f30080878041b3a097502048093c01c607fb0135404ce0266022a85edc72443c420fc10f26827641a521df101678702418520ce902e080b841de21ce10670801c43842059d05ed81fba046f0e090630808dc068d08bb8f1083f0405e21cf1069d83f4417e20d610071877c411761eb900ce4038e04020fc10127806743d720df1027442fde04021e2106818032407b20e1505fb8038c0de7000102e0810640de50d438100878841f82099d070a877c400021b09020c8350c18e605ae83fdc1ae40555026b8f1081ac40be6026b00ce410fe087e0a00826dc136c1c01024f810087884049e0fc0844bc225c3a5907a787e0877c41d12068903d341fbe0cc20ce90f4e417ce031205f280dbc7404168201b70e8082d040eb20f010304812041411086b843580102160f0c0100f0816ea07570cd1012c80dc438b205c10170814c438c20c010d708078438121e59069880eaa197f0d0501d283e14010507df86688096438b205c101708718418021ae100f0870243cb203ab802c80eaa170f1c0906148170405c20cd1067083b44396202ab05c381b8214c7004905f88298a0887044307e04298e14c6054c8349c78841f820c0905e5877c401a21cb1061480e0c05c209d905c34219e18620031043381a4a125f0041050882f5410a107a383d1816020b0706e7001f80f7c0b050b7b8f108227c0d6207c905bd82dde3e5a0f4105bb42dee0026093906158164416f50013855882fca113f089f0da287cb4049607bf03758004a04970ab9047d82fce1546059104c880644099e0f61057081fc40b8202e10080873440fa200a906688738419c20ed10f008102417e5089f844f8092c144e0f410551813be15720a7704054289e144e01288125c0e1c1e82079b05514227e0b22089e8025c264403220bf101674227e070e0f4104c880644099e0f61057081fc40b8202e10080873440fa200a906688738419c20ed10f008102417e6079b855c81e6a070f02a9060b804a200af1b810ea083e043602058105a08250400ad034787b081fc418c205c100808718439a21e01013080d1a17cf02a905f380e1a1a8f0d470f10430ee3c421ccd061d80d221a1f07d1002c8170438c21c5901c94256e36421d1d07d68086406421e05074e8033c1d52095b02c880f041546007b855c82ac400f60eb084adc0f0412b60d0f0613c2ac419ce0eb08687c2a8c1322019102678318438c2026106874256e027202d105514343e3c420d0f0f4680ebc12b6091b875887c9407be06e702c142fce04021e2105f9821ee00121ff10358821ec1236000102b6825b4015a1ec905bc8339c0971091b86f686ce4167201c9019c8339c0571087b843d8080217e7020107e08034439621f5102a482fcc1e120fe9038480d5c123602cf0f5c86c24184e089f043dc73b402da0000844fc0804113e000106f686ce4167201c9019c821ec0095089f8500808040ada0e39065c825b4015a1ec905bc8012c1d52089f0125812e2113f068d008c4092e3e4a08df06bc8092c0b56006c8613c080437da1e6d00004012e140202010025876340fda0eed029483aa4184e1eec8025c280404020001079c80fb409c20ea90613818bc10da0ec1047080d3217e7020107e082fcc009609ed044f4012e04021d010f1083f0400961fed018c8082417f602cf027781f243d720fd10f54824bc0d3a0e1d028e822d40eea0f4903ef82d2200970fc10794826e404021d010f10830c40562037906f882fec078e1ea903e4824bc00a70469025a838740a3a08b503ba801a41e920b490530824dc19921e110264877a415a6005b002980ca2125f03010e808233c118708c301a287094125d08c381808010411861ec504f280fd4059a0db5002580b12119f04e504674230e3a020c31046180ad417921bf505fa824a405aa09b50530803ec197e1fb106fa4230e11b6079b0497c24bc11860532846dc273418b608a483cdc200c10150bf3810082924101202cf0d8483244122e000102b6825b4015a1ec900b682de43af20bf30f364245e1bda1b39059c8072439da03390df682fcc0dd90aa38500808043c420d4b0f5480534019a1e4d072682e5c3bda0ded0ec681fb4153a029d0d9c82ce403921ced019c817b43e7209ed0edc82a8a0e070fc10794877c40e0600a88551c38841546073907308245c0f360461046d41e6e1f8200d10e5882d5c0f3509ef8f1083e24184202b90337807b20f3700610dc481e6c13dd091787e083e8411b6070b8e5881c2c00c2035703448245a11b70cd107b88236c0b820101023282c1a15471e2107e082a8c1dda07ef0668809641ee2037103fd80cdc0b8202e10080814c41e4a0f610e0481b640e4a1d91069886c94159e0b5f0030831fc06fe0b2501928288c393a0c21064e41fbe3c4200d10e5881fbc187f0709061f87bb4184e1bed07c48305c057107ef815b81fbc00c102b787e082d5e362202e10f9483ca4137209aa8551c7884368a0c2300248324402771cb1037681f24187e1eed028d86fb41f12))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbc304ffc05ac01850bc3855481aa409520bc30654425ce194e0973039086c2413fd058f82c780dfc149a064d03c2831140d920629022d8369206ff0e290e5483aa4130a1e210f72806143c5201e50639c202c07e703a107f080fca0b1f0c57055881b2404c503438526819340f0a0c450364818a408b706d705c34098e17ce03ba81f9c0c04008201e501f987b141d8a06c5013140fce030a1ee50f1483aa40885085780ae8254a170f064d012e81e140c520b868295c78840d620029015c816d40cea0eb10dda836d418750c57862b82edc0a56085705bd87f341b4a0ad50f3686fb4165a03f2842bc08541672032106228215a0a571e2100d28233c042a0b39005680c84188a009706da4233e12b60a4d032681e143c0a062904594256e14020e2101a3830e40c320aa5050c80574009a1b9d0fc6808641f1a0c2380ba8308a176f1e21055c82ac4057204b9033a834b41d6209b506da82dec3f9a01a5058d81d0415e60d2707da87aa4184205f9075a876d4076a071907b48151c041d0b7b80e282dea18af1c1904008253c18ae1bb485bdc2dec176e031d0e8e82c843a420d2104ad809fe1d52003285dbc28043c420bb70f2e82e341bda1b390e7680ce417e6081f875480e841fc21eed040f81bb2176f0953042b82934176d08578f1082a8c17e6099100c88053417ce04238211812e216f71e21055880ae4114a05b5033a834b41d620d6904da83aa416f60c5f81d083f84101a0eb5031f8182c18be04bb02cb42ede0c9a025d03c2818a4176e04ca8009c2b8c0025053383df814ca18af0ab1055141e2e004203468351c79b40a6a0b7a806fc74043c420e5d0f08819743bd205fb0780804840c3d0c238152879d41cea0c22844fc72a41d52080a8331c1ed40cc504cb836b810fc18760b86821fc3d040b0906d7855c833bc1a5a0ab102c2433be0a6a0585053b833ba18770a010f108388400121ff1035887a343f0a1b49006681eec120a0105052e8193404ba07850364818a438ba0c5d0702834b4057e00030f008170402021f1103228184413820d99037286b943a520c3b02c18369218770c3b02c2828a40dae0b9100238324408ba043f014c430ee142a1d2902c281b5c17220ab90010824640cde0897042e82fc439e21e39061d41eee3a020c3103dd807140996089f0234821a43d9202bf0600878041fe200e302e08040438c2084d043081fc437e2022b069f8107c181e0f490e988732402c200de8265c740418620ab505e482de4057e0c010f0083fc401c605c10080871841bea086103f886fc404560d3f0607824a4198a1bcd053087ec400ba04cb03514227e113e02bf06008780401c605c1008083bc4031207f10115834fc083e078b029f87b9418ae02a9047d8215a113f0a010100815b41c720cb9031c825b409720a150e94824e400ce0347001082ae40cde0d7903758090403820f810d80804c41282089f028580b8409a21b11003083984009202d3068b809fa0a170c310f2c83de411421ce90454823243c72054b04d48142a113f00c301f641eee0f76056d04b687b2416f21e6d025c814d4113d07bb815f830043c020ff102e08040438c2086103f886fc40f760e1d028e801a416920535066b834fc05760f490141c314c109907bb83dd86fd417ea09b5016a814d43c5204cf060780aec050507bb83dd80aa43a5201850f728202e16f61ca883ddc2fcc099e0ab9069f80184057607bb0452835a4101507bb8e948315c0f7609cd042b41eee0f760b7a825bc7884149a016d03ba812dc0d6208ce858dc1d041636087e825bc12dc117208ce825bc16d41856042785fd80792077703bb003480d1c1c5103bb80e282fcc1c5105af80c2807940b5d0d2f81668220c1a5d0be7818087884008203a107f080694159e0c7f8f6283b140d8a09e50562822d4033703f5026280b34381a019b075483102159f0acf063f816d407e601e4863fc31fc17ce0b4901f9838a217cf0be701dd80fcc030a05ae863fc22943dca03f385fd82a8a07770d6904da80eea159f08b9056782a8c132205910e9480fcc09f60c7f03ba8233a18ff03010e80830c418fe0cb50434814743f3a0069042687324084e04df87a48137c096e052b022d81a043702034307c082c440b1d0c7f828f82f9e104a02d505f34147e06021d01014182da406d21c250f928147c079904fb818083734139a090d027d83bd2159f1ee50567831fc0b5e1df50639431fe3a021c25063942b3e0a3a07750714816be3c520b868639c233c030a0b8681a3c1d0415450b878f1080eec17ce0da500d281614116708b307e042f9e17ce0aa303f3c164417f6074103f387f3217cf1e2105f381f7e034a1ca885f3c72a4012e02a90e9482f9c14c70591047d81aea17cf08fb05f340eee038a0bb7075483f0416f605850459c1b5c116609c10ec88170402021c0907b880e44396200d1003081a24077506d782c881b5a176f1e2101d083f84029a0ea903d38110c1a96099102c882fec07e606928221c2d54103e08288349c0a0c1d6a080d07da8182c096e0c5f025d41e9e3a5a081f07ce4317e18be1d0084a9c28043c420e2103ce8085418720619055282864009a1b9d0fc683b241f1a01750152879d41cea0c2300d282b5412a60b37855c81ffa18470c23055c81ffc15aa0a15059b8138e0cea0ab102d242cde11721d2902d2808043c420fc1001081d040cde02750610801c41de201f10dd88170405c201010600870240db21e590f9483de41ee20391003082cdc05b21b19027182d64164a07a6859bc080400020919059b41ffe1d5205a50558829ec0ce90c23861182b5412a70ea9052b8254c0757067502c1c7c940b050a578f1080e841fc21b8d040f8153212a71e210fea8254c185f0e310fe8809d4185e1c7484a9c254c0f9205a700938295c160f0b3f0583809d214af0591052b80eac1f821cb1006881a240ffe0703838181a4c08850b078f1082fbc0a0e052302898153438ea04ab058386e340b8200c903e8816aa024f02010f1083f0405b2) (ReplayFast.packedGroup 6 0x5c10170804040c221c2900c4874a41f320f41046f8019c0a7e06ab033782e6211bf1b99001381efc007e1e41046f81afa17cf0803015c41c1e087e0c3a825bc788439da0f8d0e9087ed43f7204b7035881c1a096f078b025b434be06020041010a87b141d8a0b3904f282b1406420c4501fa834bc038a098507a082fcc18ae015f855c83aa402be0c4083c5c0c043c42004101d083f84034a0e8d068e833b40f16019b8f6283b140d8a09e505628066a0f17030103c5838940ada1b390fc682c840f0a082500c283d0418ae0be7042bc22e40a6a0ab9029941e2e04020fc103c581c14365a031d0e8e83eb404321e050e90834841a0a03a507c282cb407820f4100418315a0f17078b03fd8215a0f17078b06ae83694087e034283c5c0c043a02078b06e6837b40b9a096d0f7283d0418ae0be7046dc22e4157208da83c5c1e2c0b1f1ced019c86fb43dda0787037641e2e142a078b0754874a409761e6d02c7825be1e821ca883c5c1e2c09da01e507a0825bc16f5078b83c582de405aa0b87063982ae41e820be683c5c1e2c3cda093900b383d0416f5078b83c5872a41e8209e7004b82ae417fe0c2a83c5c2e1c08860ab907a08279a176f04b704718004c3dca1e2904054004e3a020f4100098279c176e0ab9049781e2c175e02d483c5c08043c42078b044582ebc100606eb0337832bc0b220241072e80e5c05760337019983e0405e20b4103ac81fa406520fd10df483d6415a6065d06a3803240002074d05418331c3e99078b8f10879340f16088b85d78200c009e05910da28222a0f171d0105d78200c0cde06eb006f824840b220e5d012087834066601b782d583e04036e065c8471c38a404c60f4100094124e3c4201c500d281f24092505af846787b943972093902d74124e140202010249837b4071a07ed00e4873b406721cb907a08315c05e706bb03d1874040cde06eb0657807b404821d7100e080bcc041f0f81055086c040dda0b410f60804c43c8a02a107a8825040db6020f03abc1d5c1d4206a1048080374090208e307804124e14020201025b8124c1c720cb9031c825b43d920b79079c87fb406f20939003383d040f160c570fea81bac03821b0104a08030c07da01330605412de03ca0f41025b4124e3c420493057183e243dca1e29071482854012e1fd50fa487cb402520bdb05aa8009c0e1e0cff02a3812a4008200c304658123e0182048f065483e040e7e1c710ff481ea40d8604b282a3c30c40e320231006183f340a8e048f02a087d741eba07cd051842f6e14b20bdb0387c164419fd0bdb8f1083f0418620bdb070481c3c0a7603ef069b8093c0be6010103ae8780436ba1d49069a8367417a20e450204813c41fa208bb04ce8350c09521df10654811341ed2001f00608151c1f021dc502b542f6e17b604a9038c833fc17ee066386548030c0e7f0f6902a342fde06021d010020836a43d5a0bf704fbc10bc1052099701058030414a2094102a383e0415421b0105ae82d040eb2098103f4804c405420d710fb480d743daa1e8104a887704002209f7039f8198c3bca1f01008383c041082086685edc336417b60d2b0217820a41eb20cff0020830c41b52020b04658008e01820a5104a0832a41f020aa10d808008c13020181009887ea406ba0a45044087a0410d6010d0f6a832b43da2003101d481eda09270263024986fd43c520f4103a08328a04c70e2907a08098a09271fd502498337c1e820a670467875741a4d0cdf8f7280aa419be0c93058dc164410050cdf809481aec0b220cde85edc34ac17e20bda8249c78843faa049307a08299c119e1d5d058d82bcc18ae0c2102fc82adc197504938f7282d540552080302c88124a17870f4103c5425ce3c42056d0d9c87e3416420785041280614034a0f4105338004c119e1d5d069382c6c0e6e0c2105794254e02ba021904a94012e3a0201c505c3815b4044a1b390fc682c84070a0a15008b8025c0a65011787a080612170f0baf0d90807243d920ec9036482b24142a03bb004b8098a07770f41071442ebe175e003f01dd83d0418e503bb81dd831ca175f1fd5063983d0418ae08b905d7832fe00ea06ba85d7c08041f820baf0d7482ba40e0a1b2d018e83eb404321e050690832fa175f085705d7835740c520cef05c342ebe3a021e2106188160c379202b5019c82de4127e0caf058b873543c220baf01d083f84022d0baf8f108328c099e019107b082b840fe205c10170804040fa20ce10ea481024175e00fb035c8012a175f1e2107e08045c03df0df506a48032419560fd102c0823a41f021df1016986e0403de0bae84f3c2f9c17e50c738f10878a40b4a1cb905e080f040b0a0c72808bc327c18ae03bb053dc29ec1bea01170de6430ae139a02d5040187f3209770ea90e9487f3217ff1d01029982ffc125f05cd046d414ce3a021c2502998209217ff030105ff8221e0df6074d016a87f340dd607a30120875c403820f81055086c0418a20b41009883d4412821e3100158221c3e0209e10340824bc09ee04bb051f42ffe007e03bb064fc78a4088503bb86578315a04c71d010f10830c40d3a0cb50234812d41c3a051d03ba82d243a520263055c80eec0b220c9f0601c069407f60068864fc327c1e920e2900108300a193f03fb003482c6c193d03fb8657800fa077703bb0037838a4163600690657832443c4200410426832ac0b0203c907c082a8404821b810d948164c0e520ee50f208029c08fe0ec105188157412ba0ad30e648360411c21cc10f16813240192009102a480fea00df1e2101d083f84034a1cc90426801a4014e1b8107c08160406820caa81ddc78841e920e2901dd80e841fc201a50e64801bc109903bb81dd8008417fe0c0386578333c19750bff83a0801a4195e0ccf01414025e3c4208b902c780714034a0f89004b81b2415c60e28804bc080418ae0585004b82ffc18060c2b011582ae41c12010102e08164418c21e0105e883dc4081209e70e308000404c2020304b982614096e1e290f72806140252)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8786c88021a06ff0c3b07b04032e14020e210fd08208401960acf8e00830ee0b820263843086b7211c71f2d0d6e4254e3c4209530d90807243d920ec9045a81b24159202c9047180e841fc201a500148098c18760acf055880dfa187703bb04a94098e3c4209530d90807243d920ec9045a81b24159202c90471800a404c508e384a986c8403921ec90764822d40d920ac901648238c12a61b2100e483b24116a0775056480b2407760c3a84a9c788412a60215059c82794015a0ac50190831143b0a007903c5834bc0d6202bf06da830043c020ff102e08040438c2086103f886fc43a520d23007180b3405760c0f826782612057702bb060782e6a01c7022b0071834fc181e094a84a9c0c0412a60add06e6837b412da004d0e8e819341e3a0c7903c582854096e0c3b004b822943a52049305db412de1e821ee484a9c254c09ca1df5025b4254e1c420fc104a983cd40e6a0a79013c871e40f821bc101dc811e410f20fb903c387f543c4207cb054bc7fc40d621b49006680afc3dd20c010f00817040202064507788184403120a010e9483e641e820a97055c800840bfe0591053b819bc37320b99029f81a2c36e10a97854b8160c373105ff855c81aea0f9707cb07ea87cb40bfe0a9382c882a4c13660d0b07cc426ce1d5209b30f1082fbc0f92051306798196412ae0507045b83b04095601f3004c426ce3c4200410fe8838c4130e009905cc83da402e61b810ea0826cc1f021b01016e83764065203410098878c41b02091101ad41e1e3c4203a107f0806941132065903c386e6212a71e2104a9814ac0052078b062b82f020a57052b0fa487cb41e82056500c2878a417fe01288295c14ac18ae0c2305e0872e4142a03c1049c8025c15450c238500838840f3a0c39030c82a941432015d0dce87e3404321c1906114254e117209530d9c87e341642078501c281e2c022e0c3b0e9480614072e01c502d782ae412e5039781cb8209212a70a150e9487f5412a60075019c82de402ea0d21031481e2c18e600830383c3d043c510083861d8124a18e71e2907a0830ec176d078b8f10800a40f1509538f108254c18e60f410041800a41116078a8041c020c12570583056a4020e0b061bed059680cb41876008284a9c78841c4201c500d28254c00121ff10fc286d24019a00670495813741aba1e05040081c1a12570a010710824ac0f76075f861c8186402ba1b9d010c801c40ebe02be83ddc2804040207bb01c681fb4153a1cb907a08352c157202f283ddc1eec3e5a0f41009482e1c068507bb810083f040f76070507d68141407820d4b05e182ae41006066f005080d1c09b61cf1011f81da439221b7104038094a068f1e610648838040f460caf0375809043ae201c107c082a8436020b410f60804c43c8a02a107a8825040ead025387bc878e40ded092b8e0c82f041e820d4b055c8200c0f460caf0375809043ae201c107c082a8436020b410f60804c43c8a02a107a8825040f961b1d03ab832440c0107cb853082ffa12a71e2104a981eb43832080105e081f2c1e821e4d0726824aa12a71e2104a98094c0bf20c2101a38161410ba1cdd07a08131c119d034781a38256c092503478e5c874e403da0f41026380d1a04a70a0101008094c171a0a9d02494094e04a603c102c28124a04a70f4103a08233c157200210129809743c0a080303d1832bc0dd602410eb8807041f020aa10d8082d043d8201310f2280a841ea209410667828a40eae0c910e9641d5e3a020757036d4333e368a0ccf044b4094e09260fad01294020e01060c738639872a201070a01010083d0401061e5d05c682a74053a1bed01cbc0e5c17e5008384458254c010606a3012e8132c1b4906a383518004a17ff1e210da282ffc3d5200cd0f2683934198e07ad0dd68706410020cdd05e083d0400fe0307066882e5c0b820ab90e00821fc19f70cfb01964331e198e031d010c878141d3a095b062b80f0212b71e21004180f0418420f4104ad822ce049600a08663c78841c420cc7026e8357404ba08dd0265836941f120c210696821740b0a0f4104598092e1572066e8663c2804198e1e5d01dc8092c18ae1cb88125c22e439720f410125816bc13df0ab904f74331e198e0953019b4331e1c420fc1013c871e4198d03378f1080cdc11720f89062b8202a066f0493019b8012a15470c57015442ffe17fe0a1505518341a03e70b99044c8238401920d5100f9816aa1a0f0d07062b82f0405521cb901e0816941272089e862bc3d0418ad089f810087884012e0f4102c28227c038a0493055481aa40d4e04a90654811c404560f61057081fc4022a0c61011b834ec12f705c10170804040a621c610f8887344370a0ef1030881f440dca04d10f008785404c2020304bd800041c3209cf0d8c80e7c06ee099e8683c38841f820f35013c871e4077204790f7483e641a0e0a738685816441d520a728551c38841f8208b90e9482a8c04f21c7901dc8331e1a0e033387cc816440e820a730dcc42a8e14020201055187974171a0a9d014e872e41e8204930125c092c17cd0aa383e580804154601c504a980ccc1f5a1e05068280e940782006707a08094a0667049302c283d04175e08ce8551c2a8c12a707fb04a942a8e0106004b055180cdc04ba04ca819bc202c1e82024a8041c08041f821ae9057481c14365a0fad0f0283414074a0f85004182cb20097004b0551c72a41b4a1e6d000941f2e04020fc10f9083c84375a1c19040082f041e82072104a781f2c1546032d01cbc2ae400950bff8f10800243fe206b10da482ffa11170583019642ebe1572057685ffc38841f820343055c82e1c13cf0f35039a829e438f203b9023c801ac18021e0102e0804040c22018902c383e641e820a970dcc8009c007e0997002b80e0403d60ca105ac82e62170f1f25029582dee1e82090281a1c237c0d56052b035fc3d04055106ab8e948305a17cf1bed0013800fc17cd08df871083f041e6a0735053c871e407720479033c816e43dd2006b0600806643c02) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33901dc817b43e7209ed0edc877c40ac609a9031083b843c1200b90454817a40dda0c7300f681c2404621b7903a780ae41112057903a987e8439710753802082ae40e32097902c5805e41ae20d8107c082a843c9207528395c78841f8205b904dc806e43d720eb9069481ae40e421cb1055c81cac0bde074b0710813c40e8e06210dc8817c40e66072e8395c280404020e21045c81cac1c4207390dc8817c40d8e04f1039d81cce140202010010804e436821e3905b0810043f820e39031c814f4010e073281adc2f0c18e604e9038480d6c0d2d07238500808043c420e21061c8038c0e45069b8100878841c421add043086c4407220d3102e080b8402020531062c8126410b21bb1049881a6436e20fd1005c822a417ba05990db44020e14021e21071083f040c420d85005c822a40bd21add0200834c404e200b102988011c12620fd106a28245408760c9d004180d6e06b608388343c0e4435b90bc387e083d8438120bc30ef8404de026e026282d7c202435ba010f02d740dfe1c420fc10071801fc06fe06210d6e82f0c10c21b1101c88170405c20101062c8702410b21bb1034c877c436e20809005c87f720d2f0201034b8064e1be21cb082ebc175c048e05910373800fc37321fd90e80878840dd6024107c082d040eb2013101318064a0baf05d7034381a6c14920197032981ada032f1e2101ac8065c39b209d9060c802640bce08e3043086c440b8202e106788364409e20c23031382e620bcf0c3b02f34065e032e0677032c41a6e04021e21034d80b640d660a010f108156439b20197035741a6e0ca6069a8343c788437320687032983d6439b2068f0035819640c7e1d01033f83c041862048101e78023c07d5006b847182184362205c101708300418b20859003581a64387a0ddc8347c28041fd20a4900358186c18020b9902e0819140c22068e8343c788406b20687032c8065c13b20c19044c8076c0131067781808740400821f51033b828043c42067302ac830ec0cd501978f108238c10c21b1101c8834c40b8202e10080814c4380201e1062c821643762093101b881a641fa20559017882e64032e1f51030d81c6411121b990db883284127a097905ee827d406aa078102fa81f92032f0a010100837740e420397049e8122408021b710f8c87f843732009900cb8022c007d06538f108194c0cb208e30430834c40b8205310600824c400d60e1507e84194e14b202010f108194c0c9e0a4900e7801aa047f02e104ac4136e00620fa902b84173e094a00d102e740d1e15120e19028a42f0e0ade022b00b140d0e0a460513025542e1e027a0d088179c388400820c31046481ea41f5200310098876c41f021b010dc081484007e0d810048818843c7a0e3d065080e021a971e210726830840a2a0c7283ddc043c1bb9094b84a58788218471e210e788308a06df036f0e844020e364a063c8087c043c36210197818080f7c032e09710f80431ce1f8208610d888170405c21c09051e825ce37ba1df080cbc77a4032d05af850083884120a0a5d0fee40e5e14021fdd0eb08377215470a01010080e34047a0ddc80cbc065c3ad100938100870f40a4a00928611c0bc40db90bff861e810f218af0e210310831341ec205c1041e40e9e10c201dc8209c7404186204690434801a4082603a68295c08ac0476036e81adc00f4087103e7871080f9c35b9044f87e082184087605c104048113a03e706890e584100e021e1fdc8203c101c396200d1052482024061d040787108334406e205c1029883d841a6203f7031040c3e04020e2107e080dcc0b820861018780fde03220fdc80ddc202401a201bb07ee4078e03221adc8209c104c0f9203ea81f3c1f7437b903eb818087884008203eb0f80816040792070107c082a84360200c1012086e0407621dc906e480e041d8203e70650805ec094208e1048880b040b921cc100f182724364201c90f6483b240d920ac9016487324199204c9046480e8401921e11048080a0401da1fb10fa483d240e9203f707148101c0d17068b04048342c080605c106cc8334410c20bdd0e5880f7435b90d0b87e081a6418b20e9902e0814c410c21ddd04d9c077418121df08345c00bc0e410a77834c8170418b105ff855083b920f970ddd008780962176f1f0101ef4124e06e20531069880772012f1e2107268736406d9094b84ce81b721a7f0acf01b740aee3c420f890091c30ec05f5009f804f87c0201c70cd102e083d840456019f80cf80dc2038f0b090e308171435b902fb85008388438020f610d6e80bea0287022b0d6e4073e18760c008095c280404c605c10e00810040de2016f8d6e86dc4072201010dd84043e05c208588017c334404b205c101708316410b2069906ee4028e014605dc80ddc34c40a6203708097c1a84394101d785008388408021c0101308170438c209dd077883184090a06210f0486dc20427021300ee4065e04820e7107c081e0402620671001583da41b6100338051807c2010f00870471403fe3c420e2101e083d0401fe0eb1035882ac40066019705d08075c06021e2100208058c1fa21fd10718804440142012f0700806ec094208e1065882444005e010f0f8083b841d420d8100b7804aa025f0a010710806cc025e01cf0500838841ec2014300e3406ce35ba078b043087b740b82014280b1c24c4033f0531069886b72032f019700cf8058c1c0201b300718310201270c990450403fe0aa200fe8697c30ec02850087804383b72014702e106c8404ae12021e510ed0830ec35c1014385008388438020f6102008050c0c421add03c580e44017201010ec882e44126a1fa0807fc388401fe059104c8806440c420f6105708170405c207610e708338409a2012b0f108238401461e2100208046c011603810650834bc1742049106c081f841c020fe1036e434be14021e21002080e843b4204e1049281b741c0207e10250836040142091106978044201ff1e210020803fc01260e0107f08048c01c70ca103c5434be3c220e1083c5c1b7435ba) (ReplayFast.packedGroup 6 0x7c900ef807941c521e2904c287b94030a1e210e5480f7c0a260523045b812ac095208290d8c803241fa207d10498801640b8205310e30872641a621c5900ee827ca051f0149014783344022605c10173811ac07c61adc8147c0524051e02ca80efc169403be0bff01018038c10e6098500f2878a43dca0185071480f7c0a260243066a8129c140d0243850080c041c420041006a87d541eaa0d810f8083b840e2204010121877440c460f6103f88170402021cd103e881b94367a040901a381462094f04a705248081c0e42022b07b081704031504a7850080c0402520a610eaa8129c04560471047883d8415c207f1008a8170405c201010298873441de2061103e8808140dca1b3d0e7087e6408121e1506aa8155412aa0347050f421ce029208728103c284c35b906478f10838841f820a4903908062c0b820f610323808ac137206b9015d8081c0d360a0a84f5c1f2413d5018b843086b7403ba022b00c5427ae3c520e2904f54126e1c52049a84f5c78841f8209eb02dc826e4050e05a5050180c5c01c6049a818bc0c5c0aa6020105ff8080c13f607210fa887e2406320a49041f83d8404561add0415c20ac1eb2072b041540a1e3c420149030a81694051f02010f1083f0402261cb1006880a3c050d087385a2821ca05971e2107e0805240c2a00d1004d80b2a13d70a1507cc80c043c4200410289827ac042a0ec502f282794158a0f6507b48119c1bca0e3102a78159a13d709eb0f108169413c6056782b38277c137e01850e548038c07be0513045f8275c19521ee50281426be1f821df10e04810240b820101043081fc4028505038281812a406021d010020830c40e3209c901d8819241f020aa105a081d641df203290e0a83c043f9205b304d7815240e42020901738170410c209730d6e811c4059d01df807180c5a0acf03010f108010419b20e190d8c8159c03be1d010654872a403ca1ee500c283da413a6051302818082401c6042a85ffc062404c201010e30831840456068684bbc76443f41097387108077403621adc8499c6e043d420f81055081fa41ae2095104994026e0292009b014740d1e04021e2107e087e2406ca0347039083f443d72097284b5c280404021e2107e0873641a8a1df1079486c2412d60a65028c825dc14021b790db4822441ba20bff044282cf403b901af8dc0806bc0b6101d380e9823cc11ee0a010100872c401a2064306828172c18ca03b28479c3004033205c1017080c2419a2086107688742411e61cb080e9c280404021e2107108074c18720619055280864054a0c6504af8334404b20f7101b88170405c20101029883f641802046507988364407a21d910032874241a12096701008788400021d59053281d8c0f320e4d0d9881e940dba1ba480e9c08041f8203b300e941d4e132203b38500808041f8203b3026783d8415c207f106308170405c201010e3080c2401520cd1043083b4438521e010130834240ea602d90eac803c4067a1cb103908100400420b870794807741372022883a9c080400020bc50390823ce11e601dc81adc3ac4376a02be8439c7884034a087280d7c3e040262002a817bc38843a7a06dc8419c28041c420c39055281b720eb7052501a840d5e1ec207f102e08040419a203a7020480d5a008f0d3d0dee40e3e101e1add0430834c4087605c1029882924071d080f87e0826e4089e1adc8423c1544169104d38500808041f8204d304dc8082435ba1b1101c8811ac05c20101024481b6407a21d91008c87e840ba21b788269c280404021add02694047e06021d0101a28389416d20369031282894044a1c2506128067c023d0873807180a3a0faf1cd101e88170402020f7101c9421de1f8209b900c94002e1f0201788333c6b740615027b862280b141106098501b7c6b74112507bb83dd86b72021f1add008782f720a570a010100814ac06de0d0905c38769404f505438da2815440a86059103a082d1408e208f103338002c10ee02010f10838841f8203210622876140c420f6103f881704020207d10ea2802a419a21e010204820e401a21cb103eb83ca410e507d781d3808241095054382a181f5c108e0acf029f4150e14020e2102a18203c120a010502c2817bc008d080f8d6e82184072205c100808700437621d910db8870841402080f03ad820ca0a870a01071081e14030a075b04138170438020543071080bdc00c1075b838f80a7c35b902f7851081bde3842077782b186ec20e371e2107e0826e40a0a1add043086c44072205c101708040438020c01076c80a1401f20f2507b080114381206d90fbc811640e4a1bb10ec881de43ee202bf0db88708401061cd9038d41c7e0e3e1adc8137c10ec35b901938100878841f820d450d6e834c408d60531049880dc403260fd083e7c11ac35b90263817086c4435b907d3810083f0401a21cb103e9808043c420fc1013181704381207cf04dc8351405ce1add06f88069a051f0c3b0e0483f0401a21cb10147809bc3be1076b850083884120a010505c8817be3b220563808081a1a0e9f01cf015f409be380a0687013741cae140202010710821843622039106988170405c201010298870041fb20c01076c833c4050a00f907b080114381206d90fbc811643cb21ef107bc80f4437621d9103bc87dc406e21b710e10801fc18720ca1039581d3c0ac605ef03b581ddc14020201071083f043be202e7010481c241be208f90e5881bdc0a320dd1017b4158e040208b902b182ae40eb601af038dc1dac0def0a010f10838841f821df1017d80b9c04121c0503848276418320389037b81c6c0e7200b9056c802c43682035a838dc38840c4206570dc8815d43682071a834fc1a7c1401075b871083f0414f202790e3c831e408f20879003c80b243f720fb903dc819e43772058702eb41a7e1a121d09054c81a7a0ac70201071083f04396200d106f88158c0eb60a79013c871e418f20479043c801e405921fb907dc81ee43772058705dc8175a0e9f0a010100838841f821ded059c8072439da))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf69038c816dc028a0ae6812dc08040c261d01061880d6404b60adb039b8263c0b6a08a507da80ed43b6a0eb50154800841ed207190fea87ec43a020fc106188298435ba1d55043086c441a62047b02e080b840a6209b904d483164008a0f3101b88162c0d32081d0fbe81c841efa077d0fa88701436fa0b7d032a80df43afa0d7d02be825f402fa1e7d073e819f414fa027d0e3e831f408fa087d003e87ef41f7a0d4b03de83b5400620131073483e040f020d0d0f3483c0404e50d4b802086ef4177a03bd0ede836f40b7a09bd00de829a43d7a0d81075e81af43eaa0abd015e872f4197a0155025e822f41129025b810686c2404b602a9001086b7414020e21043086c44072205c101708040408ca0f790dd88764418e60d4b039c817a4017a0221023786d0206ff0a010100838841f8200e300918073c0002082705b780dfc1372072b0390837c40d0e010100c48283437621d910f9e83cf40ef207f1039e87dc436e21c21004181d0a06ff09af0d8481c843fb20b528413c78841c420fc1041380dfc137207228413c28041c42073904138170438020c59034c8069c3c42020d0395826bc16cd0b6f8500808041c420e0905a981c840912077705ff81a1c16dd0b53810681cac08f61adc80d3c1a1c020207bb0dd886dc438420a9902f8810020e571e2107e0835140e5601a70d6e40a9e0f6a1e7082ffc17fc16510723875c86c240d360621039180a9a0bb701a102ed40d2e06020041043a87b140bca09e50562822d406961ea905a9870340576016f003942d4e16a608b9013d40d2e3c42034b06f28308416a608b900b78703404f71fd902a1809ea02df1cf100b740d2e19b20b53045c80d2c0f5506f7838d829c40ded034b81a58168c04021d010f10830c4181a0f69072483d940bf2021b07c082d0402620f01001880d641352000104d781f8a0d3f02010f1080b640fb2069f0f5483e24184205f90e80830c4165e0777031982b1c3a0202df054d8183c168609a706644183e3b6a09a7838c87404186209a705a1822943b6a03b50573c2b9c3fca0a010180874041ed2060f07c080ec40ae209c9000c805c4005605fb0239876c41e0205b30d80823840e0202210f80804243fc209ba8307c280406020581030787c0411c21fe101108042413771add04dd41a7e01c601c70fec878841f82068700808062416ea1bb10ec881de40fe20d750fb886dc43842069f0d6e8218436220d3102e080b840a620c01007c8702405f61f790498820ac0e42065704dc82454102d06578f10838841f821df1060287ae41fa21b19032b810e40bd20a38832bc195c053e0a3b041c4195e1c420621032b86e4414e21b4104fd820e210570201010680c6404120a49041542bfe14020aff0710402de14020e21005b82bfe1872061903bb80882016f00b7057f87aa43a520acb059182bba15ff0aff03e482b0a16471e2107e0814141f0a0eb107c482f0a15870ac30591801d43b0a0ac90fda82bea16470b230e808788418620aef0610817e4064603010585821d4163d0b0b8e80830c416160b328561c2b2c158600cb05858788406420b2706da4032e3c421b21059382d2215871e210690826d4164f0f89057742c7e3a021e21061882c7c00ea1bc9015a8348415de0b26858fc7884163e0321045a8761415de0ac2858fc74043c420c31057d86c8408d204b5056482bbc163d0aff859080e14023e0aee8585c788415f61d210fda82bbc16150afb857d82bfc00fe0cd107b880dc40b820101029883d8437621d9106988018417821fa100658208215ff1e21057f82bbc184205f90d6e82aea01970a0107108032c077d0bc382b781f440b820bc2857dc788415960afb0f1082bbc1f120c210452876d40e32082e8577c038c01a20aef0e58420be033e1e210068872c43ea20aef0610817e43b6a03b5015483da435ba0201043080e440b820101060080dcc3b220001040787e8406b20fb501aa820bc3a020f01051980bac15ed0aef87e0821dc135e0aee8565c038c00fd00b781008788405b20d0505da81f64016e1ea907c4830840bf2011f03e482b2c0f8603b50eda836d4169205b504da8229406021d01002083da40e320aeb0175c0c043a021fe5017583e040762057104e48006402e2002b0519811cc16521db1078082a8436021fc902d9815a40e021f01035a828240a920adf80cf872c20f871d01061881f0c3a020c31056f82acc033e0e2100688082435ba046b020581ce414020e210d6e8120a016f0fc1007180344396202090469826bc016d0a7f871083f041e6a0735053c809e438f207c10de0831e408f20879003c80b243f720fb903dc819e4377205b9053f82a7c0c560ab9032f82abc3e4a0a8b0f744197e3c42065f054381b7a0c57062b055587aa4127605868555c7884155605d70f74824ee150e07d9054587f5415620a3a8543c08040c2701cf000042a3e10c208e282ebc22e40bad062b810080b640c561e21054782aac0c2605d68315c18ac150d072b8f1083d6439b2072b0d6e418ae11721d2903158175a153f0acf054f429ae0fb20a3a8545c28040d0e0a8a84f5c7f540fb209ea82ebc175c3dd10a7f8dcc829fc3c420a6b049d81dcc04020a4f052183e6414be1b5105ffc158c07a10a4387cc8191e159e01be849dc080405b207d90fea828ec1562093b07ea8292404dd02078dd082a02147709eb02c883e64051f1d0104c2807943c521ee500c2838a40b4a028f051d804a4149202070e548191c148502078f1083e24040d0a3b851d878841f120bff010180aec0f9200e305aa87ec414c20a2f0e8081604168207e9019480d0402620f010015812041bf209410d8080754141e0ca905098090c1435020785ff8080c01c602068323c238c387a086104d1c29dc0f75020785248081c0e4209fb015880dfc1345028f8f1081854051d09eb84f587aa40daa1d010f1083e64130a01e50f1487b94030a0e2902d283aa4155206a90e54812a419520bff070c86c64040600e303238121a13d71e2104f587f441f32) (ReplayFast.packedGroup 6 0x1f1103b08333419a204d1046887cf40fe20ff10e5887544364a000102668122405121afd0788810f40bba0afd004b82f8c3c5201850f72838a40d9e01290654812a403ca0985045342f8e0d520ea9032e40ede1c4203b705f1872c408960cd100cf8139a17c70be300e780184142e046a85f1c28041c420be3050b82f7a076f0201071083f0405b203b702e08334410c21cb10d6e82f5a076f0e2107e083d843812086501b9818843be21cb101db8067a02e7014907048083413d60bcf85e780bfe140202010f1083f0405fe05c10e0083004150a1ae1062c80114381208650000877c4181201dd062486c440722047b0170804041b22085901e881a6402e60a650e7e81004187a0b5b05ee82d840ba205dd07268146202e70e210e1c80d340832057507d240bfe14020e2107e08366410c2047700ee86b741a160c09016980e0c3be202fd06148102417ba02e10080830f40472018902008722439fa1c3884d9c3f040fa2093102e0814c438120d3104d94026e04021e21004d80bfa07cf1bd1049880b840a620a3d069880f9c02e5009b80e78788418021e0102e0804040ec207d10668821840fe20fd1004d8077412e60cfd017b8315a142f02010d848285a17170a01071081e7418720619055282864009a02a50632839d41716093302e380ffe3c420c3101ff826a41296054d048f80e84371a02e302078029c37021d4107c086c0402621e310018800ac0f3e1ba901ed813dc12020a310dd0813f4020d091f8f108247c3c9a0e310fe8809d438ea02310250874043faa01e7031f81c9c371a1da10f288138406b20f010df082d3c1822098107c0803041201091f8fea816940d32091f010082024005e1fdd0214823f40eb503ff87e0877c4089a03ff0f1082eec1766054d00ee82e3a12671e2107e0824cc3be2044d05d386e3413260a530f1083f041746054d07f0801840b760e8906a883f4417550a53871887f4404ea07270e3a42e8e371a0ba28499c3f041372094b02a6824cc13261e210ea88294c029a1adc8529c294c35b901e784e8809441f020aa102c080d043d4201e68529c788407420d1d0dc68354438ea06310f4883da414a604b307c086e04014d09338f1081854080a0511007e8232404ea0d4d0250800f43d5a093301c042e2e0b220b8b05cf4252e3c420fe104a5416ee1f821c8507ee42e2e1f820c3104c9800fc0682052107c086c0407621db1001582e2c1492080902dd877c438ea07c9022683da409b50b8b85c581a64101e0c090dc680584007e034107c080304120200ed06ee4203e3c420fc10ef8808a40742080e85c5c788400c203a107f083aa408821d8105c54213e380205c1043083f7217170041010a801343f1a0ec907c6805d4371a054d06c08182c0c7e034105688148417020f81055086c040f021b290ee481f541b921db10fc0800ac1716094d03a4806ec109d08e78f108010400c2086101c8834c4087605c10080814c438021d9101b8872c4086608e70469c21dc11a509b78f10826dc3d52014d07c4838c43fa204930068872c406260591003082184072205c10080811943b2205e30f1481f243952011f0020811043b02032f018f4178e14020e2104108178c042609628189c0c4c15aa0da50109872a206270313010a83114042609848189c0c4c009a064d010987b9206270313076481b2404260e288189c0cbc023e031301d14047e3f1a0785008f813fa062701750314878a40427021301898134a0427021301c940cbe149a0f8d01978079213d70201016c827aa065f031300308241c09a50a1784f580002136f09b7050b8161403ca098502d2838a4030a1e290f728296c395207c90197816441fb90a5b852d8112c3c4201a5052d8038c1705032f8f1083aa40b4e05130291812ac105203a100ee4296e3c4201c500d2808ac15fd03d780b08104a142f0a01050b828041c420abf02f180f5c042a06190552801343f1a0ec907c6805d4054a0c650f3a839d414b6032f03d780d3e3c4201a501a740f5e06260fdc85adc28040e62013505ee40cae0b82032a809bc14fc01d501b3865081b7201d70f4101a7c1d04164502ff8000827641fa10a6b816c829aa12ff03af04bf415be0ade0aff017f4039e007e03c101a0814841e820ab107c086c04370201790d94876c4005600e70050803fc069d00e78f108039c18820ca10250838041fc2078a8073c788411c2098d0f4882e84074200e70710803ac04620e0100d9804da07a71e21002080f4c07820f4105ad82384196209110f4882e84074203d7011783ac40d62052700d542d6e3c420041061883b0437021ea10ea0835041f020aa10d80815040b02032901a0804c41ae21e3100a0803fc16b501738d6e825cc18ad05278f1080e040a4e0ec100b98328417420cb10488802840742017b0718815bc1c021bd10170836440db90bc381d7803fa01a71e21006987f441c6204d28591c071415ff020107e0802dc15720aff064686c8404320d21028283e1416460bc3041b42bfe15fe0acb0e80830c40d3e034b055a80ad4057609b50e94808043c42085307528308402de00e300e780004104e0b2b050082d4c0e421b0903bb826bc36e21c21038d81a1c0afd0853866c8214c04021e2102fc8038c024601cf0000830640dee0a0102cd86dc438420a71013881c7c1b0a09ba815dc08043c420f89015d8038c039e0001041382dba06971e2101a580dfc3d520e4d0f8e83e24184205f9012d86d1415ae0d6902da82d24114a03b50eda83da40e3202010e808156c1306006307c082d041e02035903094260e060200410e188260c1f02017901d8825e40ae209c90650800640862002b0ee08118c167509838180830c40b021ec10098800ac0ae206490550835c4361a1f6904bc8328413060463850081ddc11c6078b011082184362205c101708700419e20d9102788177413d20c3d02004155e04821d7107c082a840fd20d7102ab4096e04021d0106188096c14b2077700e78000406b2046306b4816d4169208a507da80ed43b6a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x327838c80c9c124e01ae832dc6ba415d207050d9680e941f0a00fe852dc788404560f89052d8196a069f0f410e9a80d3a0a470f9907a0829fa0aaf023102ab433ae0e820da50754833ac0a4603df067b4148e3c4203a107f083e743a5a00a70679433ae3c4206b1067540f7e3c4207c901ef8148c0a2604ab07ce822dc10ba0507025787374145200c902d5826cc37a2080902014114e08a60cd30e808788418620ccb02c88091c08d204b500e4838a40e8204cf003483d840fe205c10080824dc0ec207d10ea48332405e20c8300d9c0c043c421e410e2081a8413c21de90f80813240b0205ab07c080324006e04f100d94332e159e01630665815de06021d010f10830c414c205770234812d43d92077b009b8204a00870a1d04104115e0ef60457002142c8e16460f49011381f4c3e990b238e80830c414c20577065a811a4096a0869042687ec4390200c10528825040c160f81055086c0400d2058101948094403820b2303b482b4c38a205df065081e3c111e1adc8421c740418620ab50de480ad4179209b50f148210c12521d29058b8735419860acf00b1804dc1245084380cf80c043a52084306fa82c4c196d084385678058c11c609a3009b8218405aa05c10e048329c01f50b13858980dba0ef71d0104968010c169104eb84c2874a408ad05db818081efc007e1e410e2080f7c0bb5045780f2804843c8201c10d808250408ae077f02754010e3dca01850603c78a4180d008b81808186c007e04410ec0800ec0682008b002183e0403d21e35071a4301e1c5201e504018301c0eff1b4503bf4223e1402086101c88170402021c010dd88223a0eff02a900f282614030a077f059181dec060200410421874a40dce06eb012083e040b020c51009887c0413c20c810428828441b020a3f077082754024200a3060941dee3a020041035081dec3eaa1d29037381bac1b0202410eb8807041f020aa10d8082d0405420941064b8031c0385077b8e94874040dce06eb0120875c403820f81055086c0416821ec100988791405420f5104a081dec018f035902408268c018d00a38180874043c1a012100518106c3e021fe104f083d541902022d012083e040bd608e1050081ddc159e01fe820dc16040e020f810d8080304048209d1019881bac398a0579069c812a41952041b0df082d5405ae0a7100eb4106e0082090100b0810bc182203d9016b8106a0147030100f481c44002a09b10051870b405420f810550826043ae206eb069c8060c154d00a38500872841942077705678223a03071cc502bc812a405ae0182853bc6b74021e0a7704304268e040201cf04718000410c20a490e1e8268a03af07770e788099c03ad02d783bb80b5a03af0a010f108238c39e202f100eb86c440e6200a281c7c0e3c15720ab102b1807143faa028f0f1482fac368a0985075487b941c520a470f108061403ca03df02918261c17de0b3f028982d54095204ab047180bc410520d3100d18026a148f00410ec081104030a01e506c080d0415a20521051a83e0415421b0102a08030413a201790d94820b407620635058080cc43b62023500158291c16aa0c3b02454291e04021d010f108073c11c60001069880d640a620f0104988291c12a20ca90fe8830641fa205590178812a40e3202a682b1c72a40ac6090681c7c1ddc071e036700cf80344159e08ff01b5805cc030a1ee500f2826143c520e29009483aa4004e003f0f108265c0c5e04f30255832a410521fd1043b82efa02e701730e5440dae06d60666847fc06fc11fe00d281b3c0d9c16aa098500c280e2a0c8f085f075a40e2e18f60f8d01c58217c0b69038b81b38079218f70c7b002680e2c3dca036781b38191a0717085f0452405ce02e6038b011d431ee18f60943064387f640c8e0e290425807143c5208d68147c080405b207d90147827aa11af1add0430834c4087605c1029880dc411ae1cb1014587aa411a5084b8e54808ee3c4202ff07c48241c0b82010103e88334410c204090068801840476084a8323c191c01a7019f00e78034439621add006980cfa190f0b4904da83ed4190e1fcd03e980aa218f70a010710831ec10bf055101808740410be0c530ee6837341eea05cd062d827340fa61ee4842fc0c043a020345071282da406d202250e12874a43ad207bf041281f4c03090c5386298217c07ea1df506fa824a43a521fb1062780b540fa61e288629c22d40eea0f490426874a418a6006903e9838a210bf030100208217c3fea1ecd076681b343f620a610e408294415421fa9029687d4404dd085f81808010410be1ec5076281b14058a1c0d0e94874043f620c4b016681f4c1309085f8fec8217c188e02230e948125c0fa70acf009b4217e3a521e21042f8308401c607d2823bc3fa40177019f006840d9e06ce01bf0010802ec396200d1038483c2418760372850bc08043c420fc10000830641fa208e90ef88285c08ed090780c481fc4120d0a6b84ce86f7205ff1c0107b08241e04560172811dc78841f120a5b043b8080c0476022a84b5c08043c420f890115811c411e20f61057081fc418c205c101708040438c206450e6883bc40ec21d9903e8802a410c21ce1011c812c411a20b4d0f008102404c20fd100008080c12d50173810182bfa177f02010f1083f04177e017302c886b7410c2090702e0870243be20c0906948239c0292020d017f829ac08f502ff852480bfa11cf08e704db42efe15620bbf05e58073c35ba1cb1043080e44120e05c100808700407a201bf0069405ce3c42017304d9827ac16fe0fe905e781854071e0b4502d08026c05a61cd901db826da179f0a010100878841c420fc105e780dcc0b8207c906cc8218403ba1add04b98342c181202d301c1877c405fa047104ec812241852040905ee878a405c20101061e8134411a20189020087544012e0be3024d4025e3c421fd1037e80db216ff0201071083f0416fe090700ee86b7412e60c090169877c40b4202fd023881f743a7a1c0906148102437e205c101708040438c2) (ReplayFast.packedGroup 6 0x7ed011e86ce4167201c90e7680ce40bda1f39015c874a4177206e304d580acc0bde1add009f40ace1c420fc10d6e86c4407220d310170804040a6206d906c887964190a1bb10ec880dc412320edd0f4281bb4380a02b30fd0802e406921b7100f68186c37d902b3850e80acc03da0889038c87904093e055684d5c26ac35b90adf856f821dc01750adf8100876e415be0d570f1083f0401a20d45015586b72056708a901a44167e04020fc10d6e82184362203910698817140b8202e10080814c438c20fd9060086b8403c20465062c83d8438120865036c811641b221e59024c821643e520f79064280f443b22093101b882c243be2044d02cf8280404021e21071086d140566056d071c832e40c721dfd04b6802b43d92016d05bc83ce40c3e1f8503898312407e2062103cc878f4172107138710817f40e2606990fee802f43c71061f87e0830c4396200f302a487ae43a520bb90f8c801b43bd20f69030f81a84146e07a907d48257402ee003102ff804b2056702b30500808043c420e2107e0837b4071a1d8d03f6808f436720b3900e4873b4067205ed0f9c827b43b720aa305ee8117c3c7a1eed031080fc40c8e1cb1006b87ae41fa207c903e38353c3c42043d0178837f436f21d3501a84353e1c4206ed0db48353c104203510da886e443cca029683e3c0ae41e321d2903e38388406da0a710dc88010a0c8f1e210fc2817f41891085f842f8191c0b6a0db506b4831ea01ff01c5029a803fa0a2f1ced00b6874843bea01e5033d8095e052605b4855fc2afc04ae09b6810bc3f041372022907ee4143e1f82068907ee40a4e06021e210020829343fea02e50f668739439da016d07c680a4c114603a107f08069400520ced00a682db40d9a04ed029a81544142a050f010b807940a2e002100ab8056c01da085b003b871043c820b4101f0879a43a22088907c082a840f0208e50dc086ca41d0a03b10ee483b941cd2002b0710830c402c207b30018826a40bb20fa90518815c40e5a0f6d0fa8825243a62076d062083284005e072100858105c06e6030f026b4042e3ef21f6d01708040436221d7506ba80fdc021505178fec8145c18620b4101f0879a41f020aa103c08090437021b29074280ec43b920ee50734871043c82002b0e888222411ca016103d9800c4135205d907d4828c40ae2072d07b687d44129200d1021d874c40eda025901fb8347a11471d290f928228a0ccf0667056780eba1147029304518319c1d9a074f00cf8346a18cf1b4500cf82a3c3c420fc106188319c168203e10f3483e0415420781012083a143e1a0ee507348790401ee088900908039411ca1e11022b8185c1f821df1061d8702208af1e2107e080234137209a90404823a41e1a1add0639823240e5905db8e9481b9c0bb60457011383d34100606eb0120875c41f020aa1009880944182a002b002083f0418621add04308170418b21c09034c877c4089a003107d4817640a961e4906c0819b43b820b850ed4803b43ea207ba82edc280406021d0104718058c13460861053b80d640b8204010e0487f84194e05db0375819bc04820e5d07c0816ac0b020b410098819743e020f0100d0812fa0bb7030103df8176c007e011b0f208338c002d051b850080c0404021e2102da87f340a360ea904ab83ad411c6016304d18218436220391016c8170405c201010542833c418b20f610e048364410b209fd07bc828f43b2206990653829dc08021fe10f80829ac1fa205590178876d40e3208b70ff282cc4007e0979000580d0214d71e210726829ac05e60b5b061b429de06c20c3d053b429ae3c420e210404829ac3fba08c9005e8270c0a2a1e1101da40bce14020fc101b9877c40e42044d01798270c076a01fd0e1c873f4042204f10da0814f41db90b5b850082d6c3dfa04010fee87074382204330e1c4271e140202010f10815b41c720cb9031c825b4015a1ec900b682de417da0f390ff680de4138e008b8045875e408ae1e210618836a4142a1d290401819bc044e06eb06bc879b404821d7100e0805041ce20c2107c082a843602054103c082d04030201310128825043c620e6d0338800ac1396077f04d781134006205d907d4828c40ae20f590606879241ed2069b007741dfe3dfa06278d6e829dc36220429017083cc213970fc10e5886b741395008b8f108296411c61b110170879643a5208030045879b40c4e066f06bc80bc419b506278f10817e41842006d0313835e208ef0021023b4115e04020fc104dc8202435ba0721043086c440b8202e1062c872641e620859034c80ac40f760397016c810a20dc7080903dd40aae10c20d3102e0814c439320931015583f4214d70a6b0f104035e1402020101c687634089103d3810083f040e0a1b2d07d680f4a043f06210f0481e2a07a703a507c280f4c16590a8f815f830040b820a8e8019c38840cc21f59067e818843c1206dd0019801c201b70fc1060083fc40b821c61043086fc43be20c09077e409ee3c420ef103e88218404f600708317c265c004e062f00618030412820f810d8082d04038208fb01808788401b6021f0e208790409520ca90f088035c038a06e28481c7cb4120604568371c087c01b60ca90371812a20a6f1ead029b87cb406de038f048180aa40efe06ba829bc06bc025206e38530878840dc6038f029b40a6e3c420fc10e7880a6c0b5604f1035c8252c3be10793835681b54398a0aa90354874a40f2601af015441e4e071e034f03c940f7e06020041043a87b140bca00ad0190831143b0a007901ef82ee43c42092706da409ee1fa2099d013d4249e0d620926813dc782405a60efc81efc788407be06b10da480334057e0db50600878043d321d2902e0804040a620ef103b08184403121ae50796809ec0af503df80d78261204cf0a010f10873c405e20fd103e886f4417a205c101708040438020d910dd886dc404ce0401039881772035f0f4103e9409ee381a027b06914249e069e09848193c78841c621fd1025480c9c1951065b81008196c1f81))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d91000387e821357020107e0830ec074a0f8504d5430ee18760d1680f1c74041f8201e3034e86c841c3a051d045a81dd41592038f05a48211c10be1add00cf8101c03e6044e8423c067c02c60acf0d6e80344396203af043081704108e04330657815dc1e9101e3810083f0403c61add043086c4407220d3102e080b84020205310e00811941e620d910ec880dc4026e03af00df801fc01a21cb10451829bc0e0a1b2d0e8e82c8406420d2105e1429be04020e210219829bc17220007805c825840bba0bc507884228e060200410ffa813943a4208a280f1c0c04008201e30ffa813943a421fb501c78228a03c701e30430834c40b8205310e0080dc4026e007f0068872c41a2e1d1d059080c841a420006868bc10cc10bd0007810083f040e0a1b2d05e1c0e941f0a0bc305964167e04021e2107e0828540b3e00750f9083c840f5a0f1d0dd680e143b0a0ac90fda82ed40e3a1e850668817041802019f00034167e04021e2107e08167c36421ae9057481c14365a031d0e8e83eb4164203210e90834841a0a03a507c28345c14b20fe1011983ac40fb60b2d00a3878843d1a00fe84bbc388435ba078b01c8802e40202097683edc38840fb608930f30814fc043e0682829fc38840ed206f1029f804ac12b203350f0480b841a5e01fa8449c224c11c50d1787008345c04660eb10e94822bc165a036f0f3087f640a850d178f10806941d1a0b2d07548196a0b3f1e2107108167c07420fe100d283a3400520d1d06768345c0e720ee10081807241c3a1ec9028e822d40eea084d0034873241d52035f010b82d22020701030df6879b409da09cd016a82094059a06fb03a681b9c042e1fcc8373c74a43e4a0041061881b9c1b021e4904898101c3a620803037582844048201c102a583e0436021d0d07d482d040302013104a0878c40062079f00a94040e020608b90e9482e6c06021d0101e18354a0207010302cb82a8c042e05b506b48061a15471b390e768061a0b2f056d00b68061a02070b3900568085c1b69018780c386d14020609b5075a822940b2d01038500808041f8201030551838e4197200f302e78734407a2080902e08040438120f7101c8877c43962068901fb42a8e1546040702e08334401a2080902234040e1bda033902cb81bb2030f0ea900c38040c114a07828081c040c042e0ded03c14040e12da078280c3c0ce416f2021704da41e0e3a02078300c38040c042f0aa302e08334410c202170223826dc109e01be810bc3f0413720217055f870a4047e01be868bc345c135201bb041d40f0e06021d01014980f0a157f0a01010082afc19720379007981d8c05621cd102e087262157f0abf055180cac0da50aa38e0083004037e0abe80ddc280404020e210404806ec01a20cd1012c83dc40b8202e1008087004050a01e107b083cc408b21e59042c83de4147a1d91031082a8c37ba07a107e28288410420b91060d800bc06c20515021487fb40126040101c48707406d907cb840481f2c01a10d17868b86d140a5e0823031b807243d92005f05a4418de0c6e03630f368017c3f99036381b181fac00bf005f07e04208e060200410e948208c029e02930e808003c10de1bed02df421be10de05be8149c33943bea029282dfc7404001e05bf0659838841f821cb102258334406e2062102e0814c438120d310ef880fc41fb9052f818087404068a0e2502b682da406d21b390d7a82f34104a0ea9029783f041ad2005f802f806fc0312084f0080807dc081202ae802fc3884136e0abf002f4345e1f820d17028b821843622039106988170405c2010102988700418021c09022c879641ef203d10ec880dc43be2063b0068872c436120a23046382c3c06020041063587b141d8a06c504f28344a18d703010635874020a2f0a01071083f040a2e02cf0ef887024185204090df883f740b8202e10080871843a6207a104ee873440732061101028270419a204d100c486b941fe20a2305c8820840c7600d10e5880e6c026a0435057680d24161e0767070e822d40eea0f490426801a41935076783b3803cc0cf605b506da822943f9a0c8b075a41d9e140203010e80822e43a520a1d03b383ce4383a1f050f8c8130c182e0d010280800740a1a0ef5025182732182f0c1706fa831bc05a90c17860b81fda0a2f051702e0833440a1e1cb0828bc38841ec20865031080fc40a1e0c488635c31ac3a020c31028b830ca1a2f0d1707ee83f0410c20d3102e0814c4381203710ef8830143961059f8500808043c420e2107e08167c181a041f0ef680e343b1a07ed011e86ce4167201c90e7680ce40bda1f3904f6876e404ee06ef071083f04137206e30621409de3c420e2107e081ce4086e027704dc86b7436220d310170814c4147a037101618011c15be06b10f4680ae43a520bb904d580aca086f1e3d00874107e140202010f1083f04083e056d071c832e40c72096d005687b2402da0b7905f683ce43fda0437035887a343f0a1b49025c874a40bde0797038b8067c03c61e3d043086c44072205c101708040438121e5904fe83de4190a1d910ef887e84180a0a1d0f4283fa40c4e0cdb0f0483fb41c7907178d6e81c5a0bdf0fc104dc817bc35ba00be821bc6b74086d041f820f86b7410c20d31021d817040a620877012f4107e3c420fc100048107c390a07ce82cfc7f640b3d004783848011a11470301002080b9439ca0ce50efa8228c0b69085f83bb80e3c10bd059f8500808043c420fc102cf826e4027e056d071c832e40c72096d005687b2402da0b7905f680de40bde1add043086c4407220d3102e080b840202053100f0872643cb203d101b882f1c05860c730e02873a41af20aa9018d872c40d6207c90337812e206370fc10639870140bfa1ce9018d803ca18e71e210068831cc0d621f8501fe812e43e320d790e948127c00d90bc785e3820240fe50bc785e382d7c13561cb085e3c78840d621b49025c874a4177209ab0d6e82f1a027f1e21056f800243fe206b10f4687e14369207cf050080804071a) (ReplayFast.packedGroup 6 0x302e0821840b0a0ceb0d6e41f7e0fbe050b013187b240edd050b85bc81dba04c7026303b7c1dbc057d02638500808040ada0e39031c825b409720a150e94824e400ce07e7001082ae40cde0d790375809041f02013101318142a0fbf07df02b6825b43d920b790f36812e40a6a0c0701d7824e20fbf02bf0f00804040fe207df066b8073a0fbf07df00e5878a20fbf01cb0154828543a5201850f728101e16ee1ca880e5c133c039d04278f108293402da0775021381ac4039507d383a081f4a084f0427045c8072a084f05b501c78109a07bf03df003481f9c1c5103df80e2821ec1c5100b780c280794016d088381668220c07bd0c7f818087884008203a107f08069418fe0d3f869f8101c0b6a0bfb00f24101e080e07df05a482fec1c5107df83ef82cdc17f60185005b4101e114a1ee505fdc2fec0f950b3786b4826d4166d0d3f845c834fc0f96099102c882ff43a520407027d8147c0eea01ca828fc0c043a020c31028f832d410d2051d0fce801a4109a1cc902098137a0a3f051f03efc209405aa07de869fc7b941a7e08fb005b877d414c508fb8e808709414c50d3f828e81dd41c5200b78f1481a4a14c701cb00c281a4a0fcf074103e541a4e14021e21071082cdc0fbe0905052e83694034a069283efc1f7c0f9607e683efc78840fbe1ca9052d80aa43a520a63005b834fc11f604ea859bc07140f4e0a150754828041c420b770482829740d27058503b5c1dac19d70591067541e9e3c4203a107f0805341d5207a702218167c1322059105fe82fec080e0692852bc28043c420e2103ce8085418720619055282864009a1b9d0fc683b241f1a01750152831941cea052b00d282b5414ae0b368295c14ac157207ff056a8138c3a5205a50f1081d040cde0275061081dda0a57052b056a8295e1d520a5701d587884185e08ab03e48169c024e0b0702c88239c17160fc10e58803440d1201930381422ae115607d7068786b740b2203930668809640b8202e1034286b8403c20c590e0483cc41b22085901ff40e4e3c420393017781704129a076100618298400ae099700138182c03d6054d013a80bc41065052b8f10806940ff61e210295819d40fde07770135414ae069e05a480a1c788405e21cf100a18358205370f6103f8817040202076103e8875240812029a8309c184c0a56022a83bbc1ddc00e10a5b852d80e3a0287076106c88170405c20f610d888050a0edf1e0103b78073a00670033077e4340e04021e2106818032407b2099d070a8036c04f606f28699c788405e20d3280b5c3d840fe20115063081704020205310e3083bc40ec206110ea48785404c20d3282a1c150c1c01052b87b081fc418c205c100808718406121e010130814aa0c270d3f057f425fe0a861d2c85c5c334404b20f7101b8871640b8202e10080814c438c20685060086b8403c20c5900ac8011438120f3106c88796410b203d10fb8834c41715005381d283e1401fd0b8b802c82e2a025f0b110dfc82914025d03af87a080eba16ef1fd505bb4071e038e0acf05008080400a6097f0e4680cf408020d25030941d4e3aba075285bbc7884180e06b103e482ddc0f7e093901c7816440b4e016b019382cfc17de0b54859fc2cfc01860128859fc7884167e05130679827ac095204ab0178820a4013609b3040480f9a0f7f0ab1043d4301e180e1b450f9680e1c0f7e003b043d8008406b6059102678064407ba0f6103f88170402020d99043086d5403ba06990fee8202405a60ce704068169c0685035b80e78067c159e06eb025c80d6c0a35003b8154824e400761e410e2082edc151e04ea85dbc0c040b220ec101c08210401c20bb681c3c2ae411f6087b83e58164413220191026783d8415c207f102e080b840202076103e8802a419a208610768878040812087a8603c301c070e0a2707a081f2c09dd038781c383d040f3607ca8603c1644070e0f4104c880644099e0f61057081fc40b8202e1008081d840fa200a90668821841da21e010204821ec0f350397840481a64072d04eb8154813ac180d0c278120805041f02054102c080d041a8204aa8067c6c843a3a0fad010c80c843c0a0e9d006783aa4184e059101e081f2c00f50c2781e08309c0f96099100c88133c18c21c6101308196a075f0139016881f2a0cb71e21032d87a34075e01d3048d421ee04021e21043d8034439621f5102a480d5c1402020100fb80f1c071a07ed04f683ca405860edd048b40f1e078e035301d34014e075e0d0881e3c3f041e5209b90100874043c420c31015880de41be20bfb01e387aa40f920053018087404118601cb82728072a03ef080900fb807720f970a010100878840b3e1ea900a6803343c9a0e4d00f1837b4071a1d8d03f6808f4153a029d0d9c82ce403921ced019c87ce413da1db9071081f2c0e72043703858067c1f8200d10e5882d5c35b9070b87e083e84033e070a83e5c1f2c1dda019f0f108034439620c3f0d6e80ada0f971e210da28067c0f960087009d4078e140202010f108078c0ada0e39065c81274113a096d005687b2402da0b790181812e41f121fd10718879b400da0d7904ed82ffc08ee019f008c81a340f9209c680f1c388403c60433003a83c74070a1d85056487ed400fe0b6b066883dc406e205c10080814c438021d910698804dc191d0433810083f0408660c3b0d9081c14365a1d1d059080c843a420d2101d283e1411360a4b009b4226e3c420b2d044d87f44022200e701e94226e1d6200ff044d430ee18760acf00cf80ebc01a21cb1048786b720397029302da410ce086601cb061dc067c01a20c3b0e584072e04020fc101d283e1403961adc8219c08041f820433068280e940a0a0f8500e58388400c208e305e9410ce159e019f0068872c435ba0a010710821843622039104558170405c2010107b0810cc1b221ef10ec8818840ba61fa105b0875840bb901e38100838841f82073900f18067c00fe00d10e58826ac12ee1add0d96821843622039101858170405c20101021983cc41b22)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30102c7838940ada1b390fc682c840f0a082500c283d04180e0c7f042b4163e04020fc102c781c14365a031d0e8e83eb404321e050e9083484074a0f85059680f041e8200ff06034163e0b1e07fb02114163e0b1e0d5d06d2810fc18bd058f8180874040b1e0dcd06f68173412da1ee507a08301c18fe08da82c7c163c142a04430754874a409761e6d01d7825ba088704430276807941e82029305bb4110e08860b79016a800fc07e60ab907a0831fa088704430f36824e402ce0f4105bb4110e08861ca907a0829ec14b60ab90443830aa0887003f022182ae41e820a7a83d3c109c028607bf0f72878a4142a040683dfc74041e8207bf053d81e9c1572092f006f832fc05a900df8100878843faa00df0027832fc100606eb0337832bc0b220241072e82b3c039e019f00b183e0405e20b4103ac81fa406520fd10df483d6415a6065d06a3803240002074d0541815dc3e9900df8f108793401be004f865f8200c009e059100cf82b3c0bb500df8e80832fc1006066f03758037c12420591072e809043c1a016300db4050e1c520bfb07a081efa01d71e2100e2806940f9200ea805bc09fc3dca1cb9049c802da01d70a010100803ac1bda038d03f68072439da03390e5c83d04180e06bb835d81e8c3a02066f0375832bc03da02410eb8807040286020e8075c2804040204270075838e41972063904b687b2416f20bed079c87fb406f20939003383d040ede0c070fea81bac03821b0104a08030c07da00e300454109e03ca0f410213403ae3c4200eb01a783e243dca1e2907148285414b61fd50fa487cb40252016b05aa8009c0e1e0cff02a3812a4008200c3029b8123a02d70a590387805ac09520719067f8198c06021d010020836a43d5a0d0304fb405ae19b2016b0133810bc10520f59067f8010418620da90105814dc004500eb85fd803ac37ea1e2907a081d0410850bfb871483d0417f500eb8fea803ac3dca02a903178240c1635062f809481aec0b22062e80b5c788405e2026700b5800cc10c21b1101c88170405c201010e00833c4050a0d910f2c86ec41a65075387a081dba035f1e2102b686ce43f1a0785041280614034a00eb87a0803ac04fe1d5d00d74295e02ba0219052b414ce3a0201c5001f815b4044a1b390fc682c84070a0a15008b8296c0a65003f865f86c8403921ec9076481b2415920a1501dd8296c17f50cbf850a832fc007e075307a080fca0ea7075301f9432fe3faa03f307a08301c11720cbf010083f04127e1ae9057481c14365a031d07d6808643c0a0d210029424fe0846093f06ae818a419de0692849fc74043c420c3102c186f24056a033905bc824fc195e0b170e6a87844099e03a107f08327a099f03010f108210c099e019107b082b840fe205c10170804040ec207d1067087524081201ef007d80bc401921bcd02788309c0dba1e410e20832840d4209e1004f800da03df1e2107e08327c03dd0a7b863f821ea07e71e210f148169439720bc101e08161407e50c9f864f8301c0ea60a7a8443c74040a66092f01808221c007e0c9f03a9c32bc180d0bfb8e80878841862069d065a811a4096a0869070e814740eea1ffd05a4874a417f60ab903a9816441806030101fd83d2415fe003f071480d0415a20b8107c082a840f021c2d0f7087e04164606670426804bc038e1f010e6483ff4040d0aff803482bfc1c5207fd059140fee07f60069030981f4c0ef5075383a986d1400de03df0714878840fa600690657824dc199201e701788268c099e019101ee83d840fe205c1008081d840fa20d9904308752436aa01dd034c806cc3fba0c27040480b4c399109a3850082b3c13460163053b810041a8e1fe10264877a400b501e78f10801041b52084d00f3832ac0b0203c907c082a8404821b810d94820b40b260729077287904014e047f0760828c40aba095d05698732403520d810470873043c5a04c9006482dc40a9200ed034541d4e3c420f49071481d4c07420fe100d28732407ae084c83a9c0f7c0ea61fd50591c32bc08a60b2283a9c1d040ea6006906578114c05050a5b8f10822e4075e01c500d283e2414b606c901a7838a214b7020106038161414b60907017f80e3c04560ab90704804040b82059106308780417a21b550dfe83dc4081206450e68827ac38c2000101308080c3faa0ca704c28109c3c521ee500c2804a413fe0aa90354812a4142e0ca88653c08043c420ca707e8825ac0e421b090244826bc0a3208e901cb86de2075f03af066b829340c9a0785062281b240c5206d706d24335e1c521ca90754826143c421ee500c2878a403ca03f3820380fca075f0c07055881b2417f50c5f8526819340f0a0c450364818a40daf06d7034942fee18fe03de8211c057414ad06938326809740f0a062903494207e3c4206b1001480ae40b6a0675075886ed41b6a00028603c301c0f4e081f021182ddc3f9a0da5056a879b437da0b2d05fd4108e042a0b390190831140845081f8f108069404fe0215059c802b406420c45052d836d204ff0a0107108033c149a0905052e819340f0a1e05031481daa019f0a01071081f9c1872061905528286402ba004d0dce87e3404320f8d0295c05d40a5507a78f1082ac4057204b9033a834b41b6a0b770fe6806940e8201ae85bbc071416ed0c078e0c82004129e0c070dda42dde16ee07a7018e8747416421d2106908033c04fd07a78500878840f4e1e5d05c6837b436721ced019c821ec103d07a7852b8108c149a07a68211c78840f96087b04c880644029a0c7f021142dde3c420139055880ae4114a05b5033a834b41d620d6904da83aa416ee0c5e83d3c193404ba0785031481e9c19d507bf81a781efa180f0ab103e541dbe004207e68131c79b40a6a0a1505bb414ae054a0c65073a814aa0a171ca907548101a0c2701c503094266e10c21b1102e080b84050a1c090f2c83de413350ceb836b810fc0d2600038500878841c4200090ff881ac43d1a1b49006681f7c120a0a5d0326809740f0a06c903148717418ba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1b4900668019c0ade04dd06ae878141002043e82b7c28041c42056f03af82804040207df01c681fb439720f4102cf82ae40d7507df83ef87cb41e82012905bd8237a0fbf020107e081f7c365a0fad01e08167c0ea60ab9033780284112605430e7881e2a112708930f30415be0f5a1bad0e0c82f040ff608930d8e41fee14c209e684a7c253c3c4207fb02b7817e4184207e702c28217439ba0f410263809fa0fcf07e70067803aa0fcf1cb90e9c807b41e8204c703f3415be1402020102b782e34153a00ea82b7c15bc078205850075415be14021e21071083d040e82027f055c800840ade0905052e809743c0a1c5d07028200c0cde085d03d1832bc0dd602410eb8807041f020aa10d8082d043d8201310f2280a841ea209410229828a40b5e097f03ab874b411c602f1008786c441fa21c3d01708266c0db2091884bfc24c40a620d3104714114e368a045304bf415be01d60fad02b7403fe01fe03f381f9872a201ff0a01010083d0401fe1e5d05c682a74053a1bed0355c1aac10f500ff844581fec01fe0263012e833ac1b490263813181efa13cf1e210da28279c3d5200cd0f2683934066607ad0dd68706410020cdd05e083d0400fe030706688078c0b820ab90e00804dc19f50333819980c7404321e05074e8033c180e03c08067c788401fe03c1061083d04019e08b28199c28043c420e2101998241414ba04dd06ae8097411ba0ceb06d283e2418420d2d042e816141e82076b012540cce140203330f2e80ee4070e0c070e5c40e1e11721cb907a080e1c016e09ee8199c0ccc0ff607ca8199c38841f8202790e3c80cca0f971e21050a81f2c11720f8906038101a0f9700eb03e5814ca01c70c0701544279e13ce0a1500718148c180e0bc10154872e4078205a5049c8142a180f0f4106034142e04021e21052d83d040b0a050b00e2803ac155206a903c9812a419520471011583d8415c207f1008a83184046e029b04bd4148e1c420fc1079a809e438f203b9023c87ba41f32052305394038e1c420fc1045c874a401c602790e3c80ee40667052301994038e14020201007187974171a0a9d014e872e41e8200eb01c3c0e1c17cd00e384a78080401c601c503fd82ebc1f5a1e05068280e940782006707a0815ba175f00eb02c283d04175e027e8071c038c0ff707fb052b4038e01fe0533007181f2c04ba0cea83e5c101c1e820386807fc08041f821ae9057481c14365a0fad0f0280e941f0a00ff0596414ce0a6600e38e54836943cda07be84a7c08041f821f2107908706410020bc107a081c84129e00e303e580cb40d570ab902994279e3c4200090ff881ac436920e2107e08237c157209e705bdc7c94103e0b7a846fc237c0d56081f035f410fe087e00028213c788439da0f8d0e9087ed43f72042703588095a084f019b02134220e06020041010a87b141d8a0b3904f282b1406420c4501fa8220c038a098507a0821ec180e015e80cdc0c043c42004101d083f84034a0e8d068e833b40336) (ReplayFast.packedGroup 4 0x4a7c7884129e1b2100e487b241d9208b5036482b240592014301d083f84034a002905fd80eec1a7e0ab100a48335a077703bb04a742fee3c42094f0d90807243d920ec9045a81b24159202c900a1800a417f5014384a786c8403921ec90764822d40d920ac901648050c129e1b2100e483b24116a0775056480b240776000284a7c253c042a0b39005680c84188a1d85003c8066c110602bf0600878040b820101043081fc41a461add06074253e0602094f056e837341bda096d0026874740c9a0f1d063c8066c142a04b700018296c114a1d29007581e9a129f094f0272877d4084d094f871083f04129e0f35039a829e404f21c7903e086f0407720479043c83ee40f0e1fd50f1082a5c0ff60fd50f96829fc1525094f8f108253c103e002900cd8301c1781081f840f87d243e5a0f4102b2806143c5209e700944207e103e0c07029582f0439720a1501e0824e414b600e28295c28041c42079d061c81864154a0a1900ae86e743f1a02190e0c814aa129f08b904a786ce43f1a0b2103c280e14033601170001874a4030a06ab00e2806ba0d5706ab04124253e142a1d290fea8253c00ea033905bc805d41a42062900cd80fcc0e0e0003007540fce3c520f41000181e9a03371e2100148066a129f1e2104a780fcc1e82092b00148222c0335092b84958160c37da0b2d01968000c01fd094f8f1083884038a01a504a7800243fe2)))))))

private def bank4 : ReplayFast.Store4 := ReplayFast.fromStore2 bank
private def certifiedSet : List Nat := [0x204040000a08102000100010002010100022402004040000000000000000000, 0x204040000a08102000100010002010100021402004040000000000000000000]
private def outputSlots : List Nat := [1193, 1191]

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem checkOutputs :
    List.map (ReplayFast.get4 (ReplayFast.runProg 8 (ReplayFast.evenMask 8)
      (bank4, ReplayFast.get4 bank4 0) pr).1) outputSlots = certifiedSet := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem certifiedValid {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    ∀ c ∈ certifiedSet, Valid (CertH5.Sinz.extAssign p w) c := by
  intro c hc
  have hg : ReplayFast.Good4 (CertH5.Sinz.extAssign p w) bank4 :=
    ReplayFast.good4_fromStore2 (Replay.init (bankLink m sz extraU0 extraU1))
  have hs := (ReplayFast.runProg_sound (st := (bank4, ReplayFast.get4 bank4 0))
    8 8 hg (hg 0) pr).1
  rw [← checkOutputs] at hc
  rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
  exact hs i
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = true) (b56 : f 56 = true) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b80 : f 80 = false) (b88 : f 88 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b121 : f 121 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 109, 113, 128, 136, 145, 160, 176, 193, 200, 207, 213, 215, 234, 242, 249] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 78 : Nat) ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 109 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 160 ||| 2 ^ 176 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 234 ||| 2 ^ 242 ||| 2 ^ 249).testBit k = false
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h109 : (2 ^ 109 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h160 : (2 ^ 160 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h176 : (2 ^ 176 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h234 : (2 ^ 234 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h242 : (2 ^ 242 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h78, h86, h97, h106, h109, h113, h128, h136, h145, h160, h176, h193, h200, h207, h213, h215, h234, h242, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 160/2=80 by decide, show 160%2=0 by decide] at ek; simp [b80] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
  · rw [show 242/2=121 by decide, show 242%2=0 by decide] at ek; simp [b121] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L0Data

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
theorem Packed34Bank.L0Proof : Packed34Bank.R0.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result : Valid (CertH5.Sinz.extAssign p w) (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124) :=
    Packed34Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b80 : CertH5.Sinz.extAssign p w 80 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (80 : Nat) = CertH5.slot 15 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, false, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, false, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b121 : CertH5.Sinz.extAssign p w 121 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (121 : Nat) = CertH5.slot 56 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (56, false, false) (by decide)).mp ⟨i, (coord (q i) 56 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b54 b56 b64 b68 b72 b80 b88 b96 b100 b103 b106 b107 b117 b121 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b80 : f 80 = false) (b88 : f 88 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b121 : f 121 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 108, 113, 128, 136, 145, 160, 176, 193, 200, 207, 213, 215, 234, 242, 249] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 78 : Nat) ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 108 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 160 ||| 2 ^ 176 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 234 ||| 2 ^ 242 ||| 2 ^ 249).testBit k = false
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h108 : (2 ^ 108 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h160 : (2 ^ 160 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h176 : (2 ^ 176 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h234 : (2 ^ 234 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h242 : (2 ^ 242 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h78, h86, h97, h106, h108, h113, h128, h136, h145, h160, h176, h193, h200, h207, h213, h215, h234, h242, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 160/2=80 by decide, show 160%2=0 by decide] at ek; simp [b80] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
  · rw [show 242/2=121 by decide, show 242%2=0 by decide] at ek; simp [b121] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R0.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result : Valid (CertH5.Sinz.extAssign p w) (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 68 ||| neg 72 ||| pos 80 ||| pos 88 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 121 ||| neg 124) :=
    Packed34Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b80 : CertH5.Sinz.extAssign p w 80 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (80 : Nat) = CertH5.slot 15 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, false, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, false, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b121 : CertH5.Sinz.extAssign p w 121 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (121 : Nat) = CertH5.slot 56 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (56, false, false) (by decide)).mp ⟨i, (coord (q i) 56 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b54 b56 b64 b68 b72 b80 b88 b96 b100 b103 b106 b107 b117 b121 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof Packed34Bank.L1Proof)
